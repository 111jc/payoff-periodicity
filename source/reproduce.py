"""Rebuild and audit this package with Lean 4.19.0 and Python 3.10+."""
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    env = os.environ.copy()
    if not shutil.which("lean") and os.name == "nt" and "LOCALAPPDATA" in env:
        cached = Path(env["LOCALAPPDATA"]) / "codex-math-tools" / "lean-4.19.0-windows" / "bin"
        if (cached / "lean.exe").is_file():
            env["PATH"] = str(cached) + os.pathsep + env.get("PATH", "")
    def run(args):
        display = [Path(args[0]).stem.lower(), *args[1:]]
        print("$", " ".join(display), flush=True)
        result = subprocess.run(args, cwd=root, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, check=False)
        log = result.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
        print(log, end="" if log.endswith("\n") else "\n", flush=True)
        result.check_returncode()
        return log
    lean = shutil.which("lean", path=env["PATH"])
    lake = shutil.which("lake", path=env["PATH"])
    if not (lean and lake):
        raise SystemExit("Install the Lean toolchain named by lean-toolchain and put Lake and Lean on PATH.")
    print(f"Python {platform.python_version()} | {platform.system()} {platform.machine()}", flush=True)
    version = run([lean, "--version"])
    if "version 4.19.0," not in version and "version 4.19.0 " not in version:
        raise SystemExit("Expected Lean 4.19.0 for this versioned reproduction.")
    run([lake, "build"])
    run([lake, "env", "lean", "--trust=0", "-DwarningAsError=true", "Audit.lean"])
    run([lake, "env", "lean", "--run", "Replay.lean"])
    run([sys.executable, "check.py"])
    run([sys.executable, "audit.py"])
    print("All requested checks passed.", flush=True)


if __name__ == "__main__":
    main()
