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


def additional(anns, ueda, growth):
    base = prepare.sources(anns, anns, anns, ueda)
    roots = {"ANNSUeda": growth, "ANNS": anns, "Oka": anns,
             **{lib: ueda / "LeanProjects" / lib for lib in prepare.UEDA_LIBS}}
    queue = [p.read_text(encoding="utf-8") for p in HERE.glob("*.lean")]
    extra = {}
    while queue:
        for module in prepare.IMPORT.findall(queue.pop()):
            lib = module.split(".")[0]
            if lib not in roots or module in base or module in extra:
                continue
            root = roots[lib].resolve()
            path = root.joinpath(*module.split(".")).with_suffix(".lean")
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
    args = parser.parse_args()
    dest = args.dest.resolve()
    if dest.is_relative_to(args.growth.resolve()):
        raise SystemExit("Choose a new destination outside the growth input.")
    extra = additional(args.anns, args.ueda, args.growth)
    if fingerprint(extra) != json.loads((HERE / "sources.json").read_text()):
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
    for p in HERE.glob("*.lean"):
        (out / p.name).write_bytes(p.read_bytes())
    with (dest / "lakefile.toml").open("a", encoding="utf-8") as f:
        f.write('\n[[lean_lib]]\nname = "ANNSUeda"\n')
    print("Also run lake build Bridges.Normalized.Audit in the new workspace.")


if __name__ == "__main__":
    main()
