# Independent detours in Langton’s ant

**A Lean 4.37.1 proof for every number of binary choices**  
28 December 2026 · Payden Miller and OpenAI Codex

[Main theorem](Independent.lean) · [Proof guide](Proof.md) · [Verification](Verification.md) · [Audit](Audit.lean) · [Checksums](SHA256SUMS)

For each nonnegative integer k, we construct a collection of **2ᵏ different starting boards, each with exactly 13 + 3k black squares**. Every ant starts at the origin facing north and visits every point of the integer plane, between one and twelve times per point. From a common time onward their positions, headings, colors read and turns agree forever, step for step, on the same clock.

The boards themselves remain distinguishable. From the common cutoff onward, each has exactly **3k** color differences from the 13-square reference. These sites are never read again. The complete history of turns still distinguishes every choice.

## How large is the collection?

| Choices k | Black squares per board | Distinct boards | First common cutoff, in completed moves |
| ---: | ---: | ---: | ---: |
| 0 | 13 | 1 | 0 |
| 1 | 16 | 2 | 51,525 |
| 10 | 43 | 1,024 | 75,837 |
| 50 | 163 | 1,125,899,906,842,624 | 138,285 |
| 100 | 313 | 1,267,650,600,228,229,401,496,703,205,376 | 190,157 |
| 300 | 913 | 2³⁰⁰ > 10⁹⁰ | 355,677 |

For k > 0 take the smallest n ≥ 0 for which (n+1)(n+2) ≥ 2k. The earliest common cutoff for the specified layout is

    T(k) = 51,525 + 7,336n + 256n².

This is the exact cutoff even if the observer records only turns. The proof also gives T(k) ≤ 51,525 + 7,592k. These claims concern the constructed collections. We do not claim a maximum number of possible boards, an optimal use of black squares or the shortest cutoff across other constructions.

## Three places to start

1. Read **Sync.Multi.exponential** in [Independent.lean](Independent.lean) for the statement in the underlying walk model. It quantifies over actual lists of initial lattice sites and every future step.
2. Read **Sync.Multi.independent_detours** and **independent_bits** in the same file for the explicit family, exact cutoff and recovery of the original choices from specific earlier turns. **Sync.Multi.pair_clock** in [PairClock.lean](PairClock.lean) gives the criterion for a particular pair.
3. For a full source replay, install Python 3.9+ and Lean 4.37.1 with Std. Run the following in this directory. The nine computational strips can take considerable time.

```sh
python3 replay.py --workers 2
```

The verifier checks the source manifest, builds in a clean temporary directory and checks 42 dependency reports. The recorded local run reused nine trusted, previously compiled base modules. See [Verification.md](Verification.md) for the distinction and an optional finite simulation.

## Related work and scope

Several earlier constructions give the ant a way to carry information or rejoin a known walk.

- In [*Two smaller seeds for the expanding spiral of Langton’s ant*](https://hexagonmath.org/2612.04807v1), Ryo Morihara and Codex use a finite check of the sites where boards differ to prove eventual agreement with Gundersen’s spiral in the turns, after explicit delays.
- Maren Ellwood’s [*Wall memory in a Langton’s ant spiral* (2026)](https://github.com/hggy6frdch-hue/langton-wall-memory) proves that all 16 patterns written into four slots during a run rejoin the reference walk and leave permanent differences on cells that the ant never visits again. The same project studies a separate copying mechanism with arbitrarily many slots and a readout delay that depends on how many bits are set.
- [Aether-254](https://github.com/Aether-254/langtonsant) proves results on repeating bits in the turns, writing strings into a wall during a run and [encoding arbitrary finite messages in the initial board](https://github.com/Aether-254/langtonsant/blob/main/JointMessage.lean) through the spacing of pairs of marks.

Here both choices at each slot cost exactly three initial black squares. The [composition proof](Composition.lean) shows why each detour works in the presence of all the others. One can read each bit at a specified earlier turn. Every choice preserves full coverage with at most twelve visits per site. All walks then agree at the same absolute times, with a provably earliest common cutoff for this layout. The information survives on the grid even after the turns stop revealing it.

We found no earlier statement of this combination in the sources checked on 28 December 2026, including [Bartosz Naskręcki’s results table](https://nasqret.github.io/langton/), the [project discussion](https://github.com/nasqret/langton/issues/1), the work above and searches of arXiv and the public web. We welcome pointers to closer results.

## Provenance

Payden Miller initiated this research and requested the independent-detour theorem. OpenAI Codex developed the formalization, programs and exposition. This extends the [published single-detour proof at commit 562e411](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/562e4119970331bf6f1191223df153544aaae9d6/Late-Observations/Same-Time). The reference seed and its [13-square kernel proof](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/47e00a2fb5e28f385fc1a156ed9de21a2cede631/Thirteen-Kernel) build on offroad-ant’s Langton11_15. See the parent notes for further background on local modifications. This package makes no claim of priority or independent external review.

[MIT license](LICENSE)
