"""Build the independent verifier, rerun its tests and compare all transcripts."""
import concurrent.futures
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def coverage(lines):
    """Check all extent choices using only the bounds and budgets that ran."""
    index = int(lines[0].split()[2])
    populations = list(map(int, lines[1].split()[2:]))
    jobs = [row.split("|")[0].split() for row in lines if row.startswith("job ")]
    if len(populations) != 3 or int(lines[-1].split()[1]) != len(jobs):
        raise RuntimeError("incomplete case list")
    for region, count in enumerate(populations):
        if count == 0:
            continue
        parts = [[], []]
        for job in jobs:
            if int(job[1]) != region:
                continue
            bounds = [int(z) if z != "*" else 30 for z in job[2:6]]
            keep = list(map(int, job[6:10]))
            caps = list(map(int, job[10:12]))
            if any(z != "*" and int(z) >= 30 for z in job[2:6]) or max(keep) > 25:
                raise RuntimeError("unexpected cutoff")
            for axis in (0, 1):
                parts[axis].append((bounds[axis], bounds[axis+2], keep[axis],
                                    keep[axis+2], 8 - caps[axis]))

        def charge(m, retained):
            if m >= 19 and retained <= m - 5:
                return 4
            if index == 28 and m == 18 and retained <= 14:
                return 3
            return 0

        def allowed(axis):
            # 0 includes negative maxima. 30 includes every larger maximum.
            for plus in range(31):
                for minus in range(31):
                    mask = 0
                    for j, (p, m, kp, km, need) in enumerate(parts[axis]):
                        paid = charge(plus, kp)
                        if region != axis + 1:
                            paid += charge(minus, km)
                        if plus <= p and minus <= m and paid >= need:
                            mask |= 1 << j
                    yield (mask, max(plus, minus) == 30)

        horizontal, vertical = set(allowed(0)), set(allowed(1))
        for x_jobs, x_far in horizontal:
            for y_jobs, y_far in vertical:
                if (x_far and y_far) or (region == 1 and y_far) or (region == 2 and x_far):
                    continue
                if not x_jobs & y_jobs:
                    raise RuntimeError(f"uncovered extent combination in region {region}")


def check(command, log_name):
    run = subprocess.run(command, stdout=subprocess.PIPE, text=True)
    if run.returncode:
        raise RuntimeError(f"{log_name} returned {run.returncode}\n{run.stdout[-1000:]}")
    expected = (HERE / log_name).read_text().splitlines()
    actual = run.stdout.splitlines()
    if actual != expected:
        for i, (x, y) in enumerate(zip(actual, expected), 1):
            if x != y:
                raise RuntimeError(f"{log_name} differs at line {i}\nGot {x}\nExpected {y}")
        raise RuntimeError(f"{log_name} line count {len(actual)}, expected {len(expected)}")
    if actual[-1].startswith("PASS "):
        coverage(actual)
    print(log_name, actual[-1], flush=True)


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 verify.py DIRECTORY_CONTAINING_9f.dat_AND_9g.dat")
    data = Path(sys.argv[1]).resolve()
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        for program in ("toy", "check"):
            subprocess.run(compiler + ["-std=c++17", "-O3", str(HERE / (program + ".cpp")),
                                       "-o", str(out / program)], check=True)
        check([str(out / "toy")], "toy.log")
        def solve(board, j, diagnostic=False):
            command = [str(out / "check"), str(data / (board + ".dat")), str(j)]
            if diagnostic:
                command.append("--west-18")
            check(command, f"{board}-{j}" + ("-west" if diagnostic else "") + ".log")

        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            runs = [pool.submit(solve, board, j) for j in (0, 28) for board in ("9g", "9f")]
            runs += [pool.submit(solve, "9g", j, True) for j in (0, 28)]
            for job in runs:
                job.result()


if __name__ == "__main__":
    main()
