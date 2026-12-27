"""Replay the pinned Nine-Squares-Checks.zip without extracting it by hand."""
from pathlib import Path
import hashlib, subprocess, sys, tempfile, zipfile
if not __debug__:
    raise RuntimeError('Enable Python assertions')
archive=Path(__file__).resolve().with_name('Nine-Squares-Checks.zip')
expected="6bc61d31a9405be0514cf3b42334ea2b45d81169354d4c95785762db47d9288d"
if hashlib.sha256(archive.read_bytes()).hexdigest()!=expected:
    raise RuntimeError('Verification archive mismatch')
with tempfile.TemporaryDirectory() as tmp:
    with zipfile.ZipFile(archive) as z:
        z.extractall(tmp)
    subprocess.run([sys.executable,'-B','verify.py',*sys.argv[1:]],
                   cwd=Path(tmp)/'NineSquares',check=True)
