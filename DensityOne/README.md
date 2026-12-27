# Density-one escape for two covering seeds of Langton’s ant

**Working paper · 27 December 2026 · Computer-assisted proof for independent review**

[Read the paper](Ant-Density-One.pdf) · [Download the verification package](Ant-Review-Checks.zip?raw=true)

Start with the 13-square or the 15-square configuration specified on page 2. Pick one initially white site uniformly in the centered lattice square of radius R and turn it black. We give a computer-assisted argument that the probability of eventually following a permanent 104-step highway tends to one as R grows.

Of the roughly 4R² choices, only order R avoid that highway. The number that preserve complete coverage is also of order R. The exact set of exceptions remains open.

## Reproduce the calculation

Extract the ZIP and enter the `Ant-Review-Checks` directory. Use Python 3.9 or later and a C++17 compiler with assertions enabled.

```sh
python3 -B review.py --independent
```

This runs the second verifier and the checks on coverage-preserving rays. For both implementations and all supplementary tests, use `python3 -B review.py --all` with a POSIX shell and recent Node.js. The archive includes all 1,524 certificates, source code, tests, logs and the internal review.

## Help check the proof

Does the ordered crossing argument in §5.1 preserve the order of visits at every site under arbitrary insertions? See `pump/Review.md` in the archive. A smaller test in `regression.cpp` illustrates why checking just the endpoints of a scan can fail. [Please share reviews or counterexamples in the discussion](https://github.com/nasqret/langton/issues/1).

Payden Miller initiated this project. OpenAI Codex performed the research, programming, writing and internal checks. The second verifier was written from the mathematical descriptions and shared certificate data without consulting the earlier source. The theorem awaits independent human review and a complete Lean formalization.
