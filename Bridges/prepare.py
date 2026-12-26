"""Stage the manifold proofs in an independent Lake workspace.

Use Python 3.10+ on Linux or WSL. The ANNS checkout is read only.
"""
import argparse
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBS = ("ANNS", "Oka", "UedaTypeLinearization", "ANNSUeda", "ANNSUedaBridge")
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)", re.M)
REV = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"


def sources(anns):
    """Follow the imports of the local proofs, including the ANNS curve libraries."""
    result = {}
    queue = [p.read_text(encoding="utf-8") for p in (ROOT / "Bridges").rglob("*.lean")]
    while queue:
        for module in IMPORT.findall(queue.pop()):
            top = module.split(".")[0]
            if top not in LIBS or module in result:
                continue
            path = anns.joinpath(*module.split(".")).with_suffix(".lean")
            if not path.resolve().is_relative_to(anns.resolve()):
                raise ValueError(f"outside source root: {path}")
            s = path.read_text(encoding="utf-8-sig")
            result[module] = s
            queue.append(s)
    return result


def paper_sources():
    for name in ("DivisorNeighborhoods", "Bridges"):
        yield from (ROOT / name).rglob("*.lean")
    yield ROOT / "DivisorNeighborhoods.lean"
    yield ROOT / "Audit.lean"


def check_imports(src, paper):
    """Check the explicit imports in this snapshot before staging the build."""
    graph = TopologicalSorter()
    for files, allowed in ((src, src.keys()), (paper, src.keys() | paper.keys())):
        for name, text in files.items():
            imports = IMPORT.findall(text)
            for dep in imports:
                if dep not in allowed and dep.split(".")[0] not in ("Mathlib", "Init"):
                    raise SystemExit(f"Unexpected dependency: {name} imports {dep}")
            graph.add(name, *imports)
    graph.prepare()  # Raises CycleError for a cycle in the import graph.
    print(f"Checked imports of {len(src)} ANNS and {len(paper)} paper modules.")


def fingerprint(src):
    result = {}
    for top in (*LIBS, "ANNS.ChapterIII"):
        subset = {k: v for k, v in src.items()
                  if (k == top or k.startswith(top + ".")) and
                  not (top == "ANNS" and k.startswith("ANNS.ChapterIII."))}
        h = hashlib.sha256()
        for k, value in sorted(subset.items()):
            h.update(k.encode() + b"\0" + value.rstrip().encode() + b"\0")
        result[top] = {"modules": len(subset), "sha256": h.hexdigest()}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anns", required=True, type=Path, help="ANNS v0.89.0 source root")
    parser.add_argument("--dest", required=True, type=Path, help="new workspace outside the source trees")
    args = parser.parse_args()
    src = sources(args.anns)
    actual = fingerprint(src)
    print(json.dumps(actual, indent=2))
    if actual != json.loads((ROOT / "Bridges/sources.json").read_text()):
        raise SystemExit("Dependency snapshot differs from the verified sources.")
    paper = {".".join(p.relative_to(ROOT).with_suffix("").parts): p.read_bytes()
             for p in paper_sources()}
    check_imports(src, {k: b.decode("utf-8-sig") for k, b in paper.items()})
    dest = args.dest.resolve()
    for path in (ROOT, args.anns):
        if dest.is_relative_to(path.resolve()):
            raise SystemExit("Choose an empty location outside every input tree.")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    if not any(p["name"] == "mathlib" and p["rev"] == REV for p in manifest["packages"]):
        raise SystemExit("Unexpected mathlib revision.")
    dest.mkdir(parents=True, exist_ok=False)
    for name, value in src.items():
        path = dest.joinpath(*name.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(value, encoding="utf-8")
    for name, contents in paper.items():
        out = dest.joinpath(*name.split(".")).with_suffix(".lean")
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(contents)
    for name in ("lean-toolchain", "lake-manifest.json"):
        (dest / name).write_bytes((ROOT / name).read_bytes())
    config = (ROOT / "lakefile.toml").read_text()
    # Preserve the library layout and per-library options of ANNS v0.89.0.
    for name in (*LIBS, "Bridges"):
        config += f'\n[[lean_lib]]\nname = "{name}"\n'
        if name in ("UedaTypeLinearization", "ANNSUeda", "ANNSUedaBridge"):
            config += f'globs = ["{name}.+"]\n'
        if name == "UedaTypeLinearization":
            config += ('leanOptions = { autoImplicit = true, relaxedAutoImplicit = false, '
                       'maxSynthPendingDepth = 3, pp.unicode.fun = true }\n')
    (dest / "lakefile.toml").write_text(config, encoding="utf-8")
    print(f"Prepared {dest}. See {ROOT / 'Bridges/README.md'} for the build and audit commands.")


if __name__ == "__main__":
    main()
