"""Add the optional ANNS IV/V proofs to a fresh v7 verification workspace."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import prepare


# Keep the smaller two-1 verification independent of the suspension snapshot.
MARKED = {
    "CenterProjection", "ChartPull", "FlatSystem", "LiftChart", "MarkedModel",
    "MarkedType", "SheetGlue", "SquarePeriods", "UedaPotential", "StripMarking",
    "MarkedApplication", "MarkedMotion", "MarkedBasis", "MarkedAudit",
    "JointQuadratic", "PeriodChange", "FamilyGerm", "FamilyLift", "FamilyWindow",
    "FamilyQuotient", "FamilyCoordinates", "FamilySlice", "FamilyCharts",
    "FamilyFiber", "FamilyProjection", "FamilyApplication", "FamilyAudit",
    "DiskAtlas", "DiskBlend", "DiskRoot", "DiskSmooth", "DiskRadius", "DiskSeam",
    "DiskCoordinates", "ClosedFamily", "DiskInteriors", "TubeNormal", "GammaExample",
    "TubeAudit",
    "StripTest", "StripIndices", "Invariance", "HedgehogOrbit", "Recurrence",
    "StripPull", "StripBounds", "PuncturedDisc", "CylinderMaximum", "LeafCylinder",
    "Propagate", "CurveFiniteness", "KOExample", "KOAudit",
    "AffineCylinder", "AffineLeaf", "CyclePair", "CycleExit", "CycleTrap",
    "CycleChoice", "SmallCycles", "TranscendentalCycle", "CycleSegments",
    "CycleBound", "ForumFiniteness", "CycleExample", "CycleAudit",
}


def modules(marked):
    return [p for p in HERE.glob("*.lean") if marked or p.stem not in MARKED]


def additional(anns, ueda, growth, cross=None):
    base = prepare.sources(anns, anns, anns, ueda)
    roots = {"ANNSUeda": growth, "ANNS": anns, "Oka": anns,
             **{lib: ueda / "LeanProjects" / lib for lib in prepare.UEDA_LIBS}}
    if cross is not None:
        roots["ANNSUedaBridge"] = growth
    queue = [p.read_text(encoding="utf-8") for p in modules(cross is not None)]
    extra = {}
    while queue:
        for module in prepare.IMPORT.findall(queue.pop()):
            lib = module.split(".")[0]
            if lib not in roots or module in base or module in extra:
                continue
            root = roots[lib].resolve()
            rel = Path(*module.split(".")).with_suffix(".lean")
            if lib == "ANNS" and cross is not None:
                # Definitions present in the base have already been skipped.
                # Use the bridge files before consulting the Chapter III snapshot.
                choices = [growth, anns, growth / "inputs" / "delta", cross]
                root = next((p.resolve() for p in choices if (p / rel).is_file()), root)
            path = root / rel
            if not path.resolve().is_relative_to(root):
                raise ValueError(f"Outside source root: {path}")
            extra[module] = path.read_text(encoding="utf-8-sig")
            queue.append(extra[module])
    return extra


def fingerprint(extra):
    result = {}
    for lib in sorted({m.split(".")[0] for m in extra}):
        group = sorted(m for m in extra if m.startswith(lib + "."))
        digest = hashlib.sha256()
        for m in group:
            digest.update(m.encode() + b"\0" + extra[m].rstrip().encode() + b"\0")
        result[lib] = {"modules": len(group), "sha256": digest.hexdigest()}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("anns", "ueda", "growth", "dest"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--cross", type=Path,
                        help="Chapter III cross-1 source root for annular-preview-1")
    args = parser.parse_args()
    dest = args.dest.resolve()
    if dest.is_relative_to(args.growth.resolve()):
        raise SystemExit("Choose a new destination outside the growth input.")
    marked = args.cross is not None
    if marked and dest.is_relative_to(args.cross.resolve()):
        raise SystemExit("Choose a new destination outside the Chapter III input.")
    extra = additional(args.anns, args.ueda, args.growth, args.cross)
    manifest = "sources-marked.json" if marked else "sources.json"
    if fingerprint(extra) != json.loads((HERE / manifest).read_text(encoding="utf-8")):
        raise SystemExit("Additional dependency snapshot differs from the verified sources.")
    subprocess.run([sys.executable, "-B", str(HERE.parent / "prepare.py"),
                    "--anns", str(args.anns), "--ueda", str(args.ueda),
                    "--dest", str(dest)], check=True)
    for name, value in extra.items():
        lib = name.split(".")[0]
        root = dest / "LeanProjects" / lib if lib in prepare.UEDA_LIBS else dest
        path = root.joinpath(*name.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("x", encoding="utf-8") as f:
            f.write(value)
    out = dest / "Bridges" / HERE.name
    out.mkdir()
    for p in modules(marked):
        (out / p.name).write_bytes(p.read_bytes())
    with (dest / "lakefile.toml").open("a", encoding="utf-8") as f:
        f.write('\n[[lean_lib]]\nname = "ANNSUeda"\n')
        if marked:
            f.write('\n[[lean_lib]]\nname = "ANNSUedaBridge"\n')
    targets = ["MarkedAudit", "FamilyAudit", "TubeAudit", "KOAudit", "CycleAudit"] if marked else ["Audit"]
    for target in targets:
        print(f"Also run lake build Bridges.Normalized.{target} in the new workspace.")


if __name__ == "__main__":
    main()
