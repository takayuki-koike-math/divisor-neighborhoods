"""Stage the v7 cross-library proofs in a new, independent Lake workspace.

Inputs are source-only. This script never invokes Lake in an input tree.
Run with Python 3.10+ on Linux or WSL. See README.md for exact editions.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBS = ("ANNS", "Oka", "UedaTypeLinearization", "SiegelMajorant")
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)", re.M)
REV = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
UEDA_LIBS = ("UedaTypeLinearization", "SiegelMajorant")


def stage_ueda(dest, manifest):
    """Preserve the original Lake package names and Lean options at round 84."""
    for lib in UEDA_LIBS:
        pkg = dest / "LeanProjects" / lib
        pkg.mkdir(parents=True)
        req = ('name = "SiegelMajorant"\npath = "../SiegelMajorant"'
               if lib == "UedaTypeLinearization" else
               'name = "mathlib"\nscope = "leanprover-community"\nrev = "v4.37.0-rc1"')
        config = f"""name = "{lib}"
version = "0.1.0"
defaultTargets = ["{lib}"]

[leanOptions]
pp.unicode.fun = true
relaxedAutoImplicit = false
weak.linter.mathlibStandardSet = true
maxSynthPendingDepth = 3

[[require]]
{req}

[[lean_lib]]
name = "{lib}"
"""
        (pkg / "lakefile.toml").write_text(config, encoding="utf-8")
        manifest["packages"].insert(0, {
            "type": "path", "scope": "", "name": lib, "manifestFile": "lake-manifest.json",
            "inherited": lib == "SiegelMajorant", "dir": f"LeanProjects/{lib}",
            "copy": False, "configFile": "lakefile.toml",
        })


def proofs(unitary):
    yield from (ROOT / "Bridges").glob("*.lean")
    if unitary is not None:
        yield from (ROOT / "Bridges/Compact").glob("*.lean")


def sources(anns, third, oka, ueda, unitary=None):
    roots = {"ANNS": anns, "Oka": oka,
             "SiegelMajorant": ueda / "LeanProjects/SiegelMajorant",
             "UedaTypeLinearization": ueda / "LeanProjects/UedaTypeLinearization"}
    result = {}
    queue = [p.read_text(encoding="utf-8") for p in proofs(unitary)]
    while queue:
        for module in IMPORT.findall(queue.pop()):
            top = module.split(".")[0]
            if top not in roots or module in result:
                continue
            folder = third if module.startswith("ANNS.ChapterIII.") else roots[top]
            if unitary is not None and module in {
                "ANNS.ChapterIII.UnitaryLineExtension", "ANNS.ChapterIII.UnitaryLineDescent",
                "ANNS.ChapterIII.UnitaryScalarCocycle", "ANNS.ChapterIII.UnitaryTraceExtension",
            }:
                folder = unitary
            path = folder.joinpath(*module.split(".")).with_suffix(".lean")
            if not path.resolve().is_relative_to(folder.resolve()):
                raise ValueError(f"outside source root: {path}")
            s = path.read_text(encoding="utf-8-sig")
            result[module] = s
            queue.append(s)
    return result


def fingerprint(src):
    result = {}
    for top in (*LIBS, "ANNS.ChapterIII"):
        subset = {k: v for k, v in src.items()
                  if k.startswith(top + ".") and
                  not (top == "ANNS" and k.startswith("ANNS.ChapterIII."))}
        h = hashlib.sha256()
        for k, value in sorted(subset.items()):
            h.update(k.encode() + b"\0" + value.rstrip().encode() + b"\0")
        result[top] = {"modules": len(subset), "sha256": h.hexdigest()}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("anns", "ueda", "dest"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--third", type=Path, help="Chapter III source root (defaults to --anns)")
    parser.add_argument("--oka", type=Path, help="Oka source root (defaults to --anns)")
    parser.add_argument("--unitary", type=Path,
                        help="Include Bridges.Compact using the ANNS line extension source root")
    args = parser.parse_args()
    if args.third is None:
        args.third = args.anns
    if args.oka is None:
        args.oka = args.anns
    src = sources(args.anns, args.third, args.oka, args.ueda, args.unitary)
    actual = fingerprint(src)
    print(json.dumps(actual, indent=2))
    expected = json.loads((ROOT / "Bridges/sources.json").read_text())
    if args.unitary is not None:
        expected.update(json.loads((ROOT / "Bridges/Compact/sources.json").read_text()))
    if actual != expected:
        raise SystemExit("Dependency snapshot differs from the verified sources.")
    dest = args.dest.resolve()
    for path in (ROOT, args.anns, args.third, args.oka, args.ueda, args.unitary):
        if path is None:
            continue
        if dest.is_relative_to(path.resolve()):
            raise SystemExit("Choose an empty location outside every input tree.")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    if not any(p["name"] == "mathlib" and p["rev"] == REV for p in manifest["packages"]):
        raise SystemExit("Unexpected mathlib revision.")
    dest.mkdir(parents=True, exist_ok=False)
    stage_ueda(dest, manifest)
    for name, value in src.items():
        lib = name.split(".")[0]
        root = dest / "LeanProjects" / lib if lib in UEDA_LIBS else dest
        path = root.joinpath(*name.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(value, encoding="utf-8")
    for path in [*(ROOT / "DivisorNeighborhoods").glob("*.lean"), *proofs(args.unitary)]:
        out = dest / path.relative_to(ROOT)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(path.read_bytes())
    for name in ("lean-toolchain", "DivisorNeighborhoods.lean", "Audit.lean"):
        (dest / name).write_bytes((ROOT / name).read_bytes())
    (dest / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    config = (ROOT / "lakefile.toml").read_text()
    config += '\n[[require]]\nname = "UedaTypeLinearization"\npath = "LeanProjects/UedaTypeLinearization"\n'
    for name in ("ANNS", "Oka", "Bridges"):
        config += f'\n[[lean_lib]]\nname = "{name}"\n'
    (dest / "lakefile.toml").write_text(config, encoding="utf-8")
    extra = " Bridges.Compact.Audit" if args.unitary is not None else ""
    print(f"Prepared {dest}. Run lake build Bridges.Audit{extra} there.")


if __name__ == "__main__":
    main()
