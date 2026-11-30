"""Recompute the counterexample twice, checking both tables independently."""
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

folder = Path(__file__).resolve().parent
expected = [
    4, 1, 48, 322, 1517, 3476, 45998, 405818, 591216, 43220379,
    172187609, 2477402378, 11890646440, 5591723860,
]
with TemporaryDirectory() as build:
    for name in ("factors", "widths"):
        executable = Path(build) / name
        run(["c++", "-std=c++17", "-O3", str(folder / f"{name}.cpp"),
             "-o", str(executable)], check=True)
        output = check_output([executable], text=True)
        rows = [tuple(map(int, line.split())) for line in output.splitlines()]
        if rows != list(enumerate(expected, 1)):
            raise ValueError(f"{name} returned an unexpected table: {rows!r}")
        print(f"{name} verified all 14 entries", flush=True)
print(f"a(13) = {expected[12]:,} > a(14) = {expected[13]:,}")
