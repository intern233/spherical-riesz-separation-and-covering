"""Build the project, check the named results, then replay every logical declaration."""

from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ["lake", "env", "lean", "-DwarningAsError=true"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXTRA = ["RieszCheck.exists_comparable", "RieszCheck.sharp"]


def check_queries(targets, filename, source=None):
    result = subprocess.run(
        [*LEAN, filename], cwd=ROOT, input=source, stdout=subprocess.PIPE,
        encoding="utf-8",
    )
    if result.returncode:
        sys.stderr.write(result.stdout)
        raise SystemExit(result.returncode)
    lines = result.stdout.splitlines()
    if len(lines) != len(targets):
        sys.stderr.write(result.stdout)
        raise SystemExit(f"Expected {len(targets)} axiom reports, got {len(lines)}")
    for name, line in zip(targets, lines):
        report = re.fullmatch(r"'(.+)' depends on axioms: \[([^\]]+)\]", line)
        if not report or report[1] != name:
            raise SystemExit(f"Expected the report for {name}, got {line}")
        unexpected = {a.strip() for a in report[2].split(",")} - ALLOWED
        if unexpected:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(unexpected)}")
    print(f"Passed {len(targets)} axiom checks from {filename}", flush=True)


def main():
    entry = (ROOT / "Main.lean").read_text(encoding="utf-8")
    targets = re.findall(r"^#print axioms (\S+)$", entry, re.MULTILINE)
    if len(targets) != 1085 or len(set(targets)) != 1085:
        raise SystemExit("Expected 1,085 distinct axiom queries in Main.lean")
    subprocess.run(["lake", "build", "Riesz"], cwd=ROOT, check=True)
    check_queries(targets, "Main.lean")
    source = "import Riesz\n" + "".join(f"#print axioms {name}\n" for name in EXTRA)
    check_queries(EXTRA, "--stdin", source)
    subprocess.run([*LEAN, "--run", "tools/Replay.lean"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
