"""Reproduce both Lean audits and the two independent numerical checks."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def run(argv, directory, environment):
    result = subprocess.run(argv, cwd=directory, env=environment, check=True,
                            capture_output=True, text=True, encoding="utf-8")
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    return result.stdout.strip()


def audit_axioms(output, expected):
    lines = output.splitlines()
    if len(lines) != expected:
        raise RuntimeError(f"Expected {expected} axiom reports, found {len(lines)}.")
    permitted = {"propext", "Classical.choice", "Quot.sound"}
    seen = set()
    for line in lines:
        match = re.fullmatch(r"'(Nonmixed\.[^']+)' depends on axioms: \[([^]]+)\]", line)
        if not match or match[1] in seen or not set(match[2].split(", ")) <= permitted:
            raise RuntimeError(line)
        seen.add(match[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if lean is None:
        raise SystemExit("Lean 4.19.0 was not found. Supply its path with --lean.")
    lean = Path(lean).resolve()
    root = Path(__file__).resolve().parent
    environment = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "PYTHONOPTIMIZE"):
        environment.pop(key, None)
    with tempfile.TemporaryDirectory() as directory:
        stage = Path(directory)
        for name in ("Rigidity.lean", "FiniteRing.lean", "lean-toolchain"):
            shutil.copyfile(root / name, stage / name)
        environment["LEAN_PATH"] = str(stage)
        version = run([lean, "--version"], stage, environment)
        if "version 4.19.0," not in version:
            raise RuntimeError(f"Unexpected toolchain: {version}")
        print(version)
        for name, count in (("Rigidity", 16), ("FiniteRing", 9)):
            source = name + ".lean"
            digest = hashlib.sha256((stage / source).read_bytes()).hexdigest()
            print(f"\nSHA-256 {source} {digest}")
            flags = ["--trust=0", "-DwarningAsError=true", "-o", name + ".olean", source]
            print("$ lean", *flags)
            log = run([lean, *flags], stage, environment)
            audit_axioms(log, count)
            print(log)
    print("\n$ python check.py")
    print(run([sys.executable, "check.py"], root, environment))
    print("\n$ python literal_audit.py")
    observed = json.loads(run([sys.executable, "literal_audit.py"], root, environment))
    expected = json.loads((root / "literal-results.json").read_text(encoding="utf-8"))
    if observed != expected:
        raise RuntimeError("The literal enumeration differs from the archived results.")
    print(json.dumps(observed, ensure_ascii=False, indent=2))
    print("\nAll four checks passed.")


if __name__ == "__main__":
    main()
