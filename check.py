"""Check the published examples and optionally audit the v1.0.0 release archives.

Python 3.10+, standard library only. This does not build Lean, validate the
large extension trees or run any GPU search.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
ARCHIVES = {
    "Grid7-Upper81-verification.tar.xz": "verification",
    "Grid7-Odd11-EN.zip": "Grid7-Odd11",
    "Grid7-Energy75-EN.zip": "Grid7-Energy75",
}


def run(folder, script, *args):
    print("\n>", script, *args, flush=True)
    subprocess.run(
        [sys.executable, "-I", "-B", "-X", "utf8", "-u", script, *args],
        cwd=folder, check=True,
    )


def check_examples():
    # Reuse the same strict Lean literal parser for the independent geometry
    # checks and the site comparison. Do not execute JavaScript.
    four = runpy.run_path(str(ROOT / "checks/four_layers.py"))
    four["main"]()
    source = (ROOT / "site/points.js").read_text(encoding="utf-8")
    match = re.fullmatch(
        r"\s*(?://[^\n]*\n\s*)*window\.GRID7\s*=\s*(\[.*\])\s*;\s*", source, re.S
    )
    if not match:
        raise ValueError("Expected a single window.GRID7 assignment in site/points.js")
    examples = json.loads(match[1])
    original = [(four["EARLY"] / "Witness.lean", "nishida74")]
    original.extend((four["MIDDLE"] / "FourLower.lean", f"witness{i}") for i in range(5))
    if not isinstance(examples, list) or len(examples) != len(original):
        raise ValueError("Expected six examples in site/points.js")
    for points, (path, name) in zip(examples, original):
        expected = four["read_list"](
            path, name, "Point", r"⟨\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*⟩"
        )
        # JSON comparison also distinguishes true from 1 and 0.0 from 0.
        if json.dumps(points) != json.dumps(expected):
            raise ValueError(f"site/points.js differs from {path.name}, {name}")
    print("Matched all six site examples to the Lean declarations.", flush=True)


def manifest(path):
    hashes = {}
    for row in path.read_text(encoding="ascii").splitlines():
        digest, name = row.split("  ", 1)
        if name in hashes or name not in ARCHIVES or not re.fullmatch("[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid manifest entry in {path}: {row!r}")
        hashes[name] = digest
    if hashes.keys() != ARCHIVES.keys():
        raise ValueError(f"Incomplete release manifest: {path}")
    return hashes


def write_member(folder, prefix, name, reader):
    # The published archives contain only regular files, all beneath one
    # named directory. Create fresh files and discard all archive metadata.
    parts = name.split("/")
    if len(parts) < 2 or parts[0] != prefix or any(
        not re.fullmatch(r"[A-Za-z0-9_+.,-]+", part) or part.endswith(".")
        for part in parts
    ):
        raise ValueError(f"Unexpected archive path: {name!r}")
    target = folder.joinpath(*parts)
    if target.is_reserved() or folder not in target.resolve().parents:
        raise ValueError(f"Unsafe archive path: {name!r}")
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("xb") as out:
        shutil.copyfileobj(reader, out, 1 << 20)


def unpack(path, digest, folder):
    prefix = ARCHIVES[path.name]
    with path.open("rb") as stream:
        sha = hashlib.sha256()
        for block in iter(lambda: stream.read(1 << 20), b""):
            sha.update(block)
        if sha.hexdigest() != digest:
            raise ValueError(f"SHA-256 mismatch for {path.name}")
        print(f"Verified SHA-256 for {path.name}. Extracting...", flush=True)
        stream.seek(0)
        if path.suffix == ".zip":
            with zipfile.ZipFile(stream) as archive:
                for item in archive.infolist():
                    if item.is_dir() or not stat.S_ISREG(item.external_attr >> 16):
                        raise ValueError(f"Unexpected ZIP member: {item.filename}")
                    with archive.open(item) as reader:
                        write_member(folder, prefix, item.filename, reader)
        else:
            with tarfile.open(fileobj=stream, mode="r|xz") as archive:
                for item in archive:
                    if not item.isfile():
                        raise ValueError(f"Unexpected tar member: {item.name}")
                    with archive.extractfile(item) as reader:
                        write_member(folder, prefix, item.name, reader)
    return folder / prefix


def check_release(directory):
    expected = manifest(ROOT / "SHA256SUMS")
    if manifest(directory / "SHA256SUMS") != expected:
        raise ValueError("Release manifest differs from this repository's SHA256SUMS")
    for name, prefix in ARCHIVES.items():
        print(f"\nChecking {name}", flush=True)
        with tempfile.TemporaryDirectory(prefix="grid7-") as tmp:
            folder = unpack(directory / name, expected[name], Path(tmp).resolve())
            if prefix == "verification":
                run(folder, "verify.py", "--hashes")
                run(folder / "early", "../checks/check_early.py")
                run(folder / "checks", "check_statements.py")
                run(folder / "checks", "check_middle.py")
                run(folder / "final", "check_annotations.py")
                run(folder / "final", "Replay82.py")
            else:
                run(folder, "check_annotations.py")
                verifier = "verify_odd11.py" if prefix == "Grid7-Odd11" else "verify_energy.py"
                run(folder, verifier, "--quick")


def main():
    if sys.version_info < (3, 10) or not __debug__:
        raise SystemExit("Use Python 3.10 or later with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--assets", type=Path, metavar="PATH",
                        help="directory containing SHA256SUMS and all three release archives")
    args = parser.parse_args()
    check_examples()
    run(ROOT / "checks", "odd_masks.py")
    run(ROOT / "lean/Energy75", "check_annotations.py")
    run(ROOT / "lean/Energy75", "verify_energy.py", "--quick")
    if args.assets is not None:
        check_release(args.assets)
    print("\nPASS. All requested quick checks completed.")
    print("No Lean rebuild, full tree verification or GPU search was performed.")


if __name__ == "__main__":
    main()
