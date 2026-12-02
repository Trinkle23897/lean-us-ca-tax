#!/usr/bin/env python3
"""Run seven pinned CraneQ entry points against the compiled US tax rules."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

REVISION = "59fa4f59fd331b738f4eca1cff2b6bed1e6dd592"
SOURCES = {
    "CraneQ/Framework.lean": "e329e81f3e08969c4f2ad3970f142beda3ff5cdebe3b9aa3d8f835a301ab91db",
    "CraneQ/US/IRC/Section7703.lean": "7235a6ac021001a3ba31d3f509b4121e9bd346111fa7c3ca9887d5ede997eae6",
    "CraneQ/US/IRC/Section63.lean": "4b8d52b614851d5ee71cd3cf24bb29309cca5f357a29ce0437d7823f9369e01a",
    "CraneQ/US/IRC/Section1001.lean": "05274ee42738db7f4c08c136db71557fc992ced8b5aa4bb9c15ce4c301bfad71",
    "CraneQ/US/IRC/PropertyBasis.lean": "8c0e9aaf9d784e403a9f187acf923868646218c823940e2c5abc9841dbfe9171",
    "CraneQ/US/Forms/Form8949.lean": "13b173f6d4e3ec33359833180e4d13149e9dc90f0b4f05abd7f34657059500da",
    "coverage/rules.json": "6d443ea05e6e35776d459e53761b195aeff9b79cbfba4361bbc660b8abce3659",
}


def check(project, craneq, work, lean):
    for name, digest in SOURCES.items():
        if hashlib.sha256((craneq / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"{name} differs from craneq-io/engine at {REVISION}")
    entries = json.loads((craneq / "coverage/rules.json").read_text())["entries"]
    lib = project / ".lake/build/lib/lean"
    if not lib.is_dir():
        raise SystemExit("Build the TaxLaw modules in --project first")
    if not lean:
        pinned = project / ".lake/toolchain/bin/lean"
        lean = pinned if pinned.is_file() else shutil.which("lean")
    if not lean:
        raise SystemExit("Set --lean to the project's compiler")
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="craneq-", dir=work) as temp:
        env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_PATH": os.pathsep.join([temp, str(lib)])}

        def execute(*args):
            return subprocess.check_output([lean, *args], cwd=project, env=env, text=True)

        version = execute("--version").strip()
        if "version 4.35.0," not in version:
            raise SystemExit(f"Expected Lean 4.35.0, got {version}")
        for name in SOURCES:
            if not name.endswith(".lean"):
                continue
            dest = (Path(temp) / name).with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            execute("--trust=0", f"--root={craneq}", "-o", dest, craneq / name)
        adapter = Path(__file__).resolve().with_name("CraneQCompare.lean")
        output = execute("--trust=0", f"--root={adapter.parent}", "--run", adapter)
        *diagnostics, result_line = output.splitlines()
        for line in diagnostics:
            print(line, file=sys.stderr)
        result = json.loads(result_line)
        names = {e["entryPoint"].split(".", 3)[-1] for e in entries}
        if names != set(result["shared"]):
            raise SystemExit("The comparison did not cover the registered entry points")
        print(json.dumps({"craneq": REVISION, "lean": version, **result}, indent=2, sort_keys=True))


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--project", required=True, type=Path, help="built Lean project")
    args.add_argument("--craneq", required=True, type=Path, help=f"engine checkout at {REVISION}")
    args.add_argument("--work", required=True, type=Path, help="temporary build parent")
    args.add_argument("--lean", type=Path, help="path to a Lean 4.35.0 executable")
    opt = args.parse_args()
    try:
        check(opt.project.resolve(), opt.craneq.resolve(), opt.work.resolve(),
              opt.lean.absolute() if opt.lean else None)
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.output or str(error)) from error
