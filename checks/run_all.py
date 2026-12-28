"""Runs every check in its own process and stops at the first failure."""
import subprocess
import sys
import time
from pathlib import Path

STEPS = [("bicircular matroids: formulas of Section 2 and the examples", "bicircular.py"),
         ("positroids of rank three: matrices, polynomials and zeros of Section 3", "positroid.py"),
         ("principal extensions and the matroid 666333, Section 4", "extension.py")]

if __name__ == "__main__":
    for title, program in STEPS:
        start = time.time()
        print(title, flush=True)
        if subprocess.run([sys.executable, str(Path(__file__).parent / program)]).returncode != 0:
            sys.exit("CHECK FAILED: " + program)
        print("  (%.1f s)" % (time.time() - start), flush=True)
    print("ALL CHECKS PASSED")
