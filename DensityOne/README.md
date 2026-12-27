# Density-one escape for two covering seeds of Langton’s ant

**Working paper · 27 December 2026 · Lean 4.19.0 proof and full replay available for review**

[Read the paper](Ant-Density-One.pdf) · [Original verification package](Ant-Review-Checks.zip?raw=true)

Start with the 13-square or the 15-square configuration specified on page 2. Pick one initially white site uniformly in the centered lattice square of radius R and turn it black. We give a computer-assisted argument that the probability of eventually following a permanent 104-step highway tends to one as R grows.

Of the roughly 4R² choices, only order R avoid that highway. The number that preserve complete coverage is also of order R. The exact set of exceptions remains open.

## Read the definitions and theorem statements

[Definitions.lean](Definitions.lean) contains the seven requested definitions, both starting boards and the supporting definitions, including the highway count `H`. The last two `#check` commands show the propositions proved by [`both` and `fromMillion`](DensityOne.lean). You can inspect the entire chain from the ant’s moves to those propositions here on GitHub.

- `Covers` means every lattice site is visited at some time. `Misses` means the modified walk never enters the specified translating highway. An exception to highway escape need not be classified as a complete cover.
- `E` counts initially white sites in the centered box. Of these, `H` produce a highway, `N` avoid it and `C` preserve coverage. Thus `H + N = E` and `C ≤ N`.
- `DensityOne` says that for each positive integer k, the fraction H/E eventually exceeds 1 − 1/k and stays above it. `Million` says that H/E exceeds 624/625 (99.84%) for every integer radius of at least one million.

Run `lean Definitions.lean` with Lean 4.19.0 to type-check this standalone reading copy. The full proof replay uses the unchanged archive below.

## Replay the Lean proof

[Full Lean source and inputs](Ant-Density-One-Lean.zip?raw=true) · [Replay evidence and separate C checker](Ant-Density-Replay.zip?raw=true) · [Checksums](SHA256SUMS) · [Theorem statements](DensityOne.lean) · [Full replay log](full-replay.log)

The archive contains all 272 modules and the input words. The copy of `DensityOne.lean` here is for reading. Build the version inside the archive with its dependencies. Use Python 3.9 or later, Lean 4.19.0 with its matching headers, and a C compiler. The proof needs no mathlib. With both ZIPs and SHA256SUMS in one directory, run

```sh
shasum -a 256 -c SHA256SUMS
unzip Ant-Density-One-Lean.zip
cd Ant-Density-One-Lean
python3 -B check.py
```

Look for `FULL REPLAY PASSED` and a zero exit status. The runner uses two parallel processes by default. Use `-j 1` to reduce peak memory. The short `--smoke` test covers only a sample.

| Initial marks | Ordinary cases | Triangular scans | Total |
|---|---:|---:|---:|
| 13 | 766 | 0 | 766 |
| 15 | 742 | 16 | 758 |
| Both | 1,508 | 16 | 1,524 |

Each case covers every pair of nonnegative enlargement indices. The final results include the density-one limit, the bounds on exceptional sites and a highway probability above 99.84% at every radius of at least one million for either seed. The minimum size of a covering seed remains a separate question.

### Verification record

A fresh build on the same Mac checked 293 dependency reports in 272 modules. Its 12 final reports matched the archived audit. A separately written C simulator checked all 1,524 representative walks, totaling 1,138,452,864 moves. Lean supplies the extension to all enlargements. The replay archive retains its original pre-release wording and contains the logs, simulator, per-case results and control tests.

Finite decisions use `native_decide` and depend on `Lean.ofReduceBool`, so the compiler and runtime are trusted. We welcome a full replay on another machine and independent review of the theorem statements.

## Reproduce the original calculation

Extract the ZIP and enter the `Ant-Review-Checks` directory. Use Python 3.9 or later and a C++17 compiler with assertions enabled.

```sh
python3 -B review.py --independent
```

This runs the second verifier and the checks on coverage-preserving rays. For both implementations and all supplementary tests, use `python3 -B review.py --all` with a POSIX shell and recent Node.js. The archive includes all 1,524 certificates, source code, tests, logs and the internal review.

## Help check the proof

Does the ordered crossing argument in §5.1 preserve the order of visits at every site under arbitrary insertions? See `pump/Review.md` in the archive. A smaller test in `regression.cpp` illustrates why checking just the endpoints of a scan can fail. [Please share reviews or counterexamples in the discussion](https://github.com/nasqret/langton/issues/1).

Payden Miller initiated this project. OpenAI Codex performed the research, programming, writing and internal checks. The second verifier was written from the mathematical descriptions and shared certificate data without consulting the earlier source. OpenAI Codex also wrote the formalization and performed the clean replay. Independent human review remains welcome.
