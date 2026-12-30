"""Offline integrity and finite checks. For kernel replay see lean/README.md."""
from pathlib import Path
from hashlib import sha256
import sys
import subprocess

root = Path(__file__).resolve().parent
if __name__ == "__main__":
    files = (root / "SHA256SUMS").read_text(encoding="utf8").splitlines()
    for entry in files:
        expected, name = entry.split("  ", 1)
        item = (root / name).resolve()
        if not item.is_relative_to(root) or not item.is_file():
            raise RuntimeError(f"Invalid entry {name}")
        if sha256(item.read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"Checksum mismatch for {name}")
    print(f"Verified {len(files)} release files.", flush=True)
    for program in ("exact.py", "diagnostics.py", "menu.py", "lean/verify.py"):
        path = root / program
        subprocess.run([sys.executable, "-B", path.name], cwd=path.parent, check=True)
    print("Integrity and finite checks passed. Run Lean or Nanoda separately for proof checking.")
