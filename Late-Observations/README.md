# What can a late observer learn from Langton’s ant?

**Two families of 16-square starts · 28 December 2026**  
[Five occurrences](Five-Starts/README.md) · [Same-time agreement](Same-Time/README.md) · [Interactive example](Same-Time/Ant-Same-Time.html) · [Checksums](SHA256SUMS)

Suppose the recorder switches on long after the ant starts. Can the turns identify the original board? The answer depends on where three black squares were placed. Both families here share the same thirteen fixed squares. The ant starts at the origin facing north, turns right on white or left on black, flips the square and moves one step. In both results the walks under consideration visit **every lattice site between one and twelve times**.

| What the observer has | [Diagonal placements](Five-Starts/Lean/Optimal.lean) | [L-shaped placements](Same-Time/Result.lean) |
| --- | --- | --- |
| Data | An uninterrupted, sufficiently late string of turns, without a clock | All future positions, headings, colors read and turns, with the clock |
| Conclusion | Five consecutive occurrences of `RLRLRRLL` identify the board and recording start time | Arbitrarily many different starts can agree on all observations forever |
| Limit | Three consecutive gaps alone can agree arbitrarily late on two boards | With a cutoff T fixed in advance, at most 2^T covering starts can share a turn sequence from T onward |

## Recovering a board and a clock

For the [covering members of the diagonal family](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/5ba46217ae8c388fe15dc740201190d60b1dd419/Full-Diagonal), take the first five complete occurrences in the recording. Their four start-to-start gaps determine the board and the absolute time of the first occurrence. Subtract its offset in the recording to recover the recording start time. The threshold depends on the board. The decoder cannot certify that a recording began late enough.

For example, starting at the sixth occurrence in each of the [board 0](Five-Starts/Examples/n0.txt) and [board 2](Five-Starts/Examples/n2.txt) recordings gives the same first three gaps of **18,632, 9,222, 4,705**. The fourth gap is 4,433 on board 0 and 4,401 on board 2. The [lower bound](Five-Starts/Lean/Limit.lean) constructs such collisions arbitrarily late. Optimality concerns consecutive gaps of this particular word.

## Losing the board while keeping the clock

For the L-shaped family, a seven-move detour rejoins a reference walk at the same position, heading and absolute time. Each modified walk leaves exactly three color differences from the reference, all on sites the ant never visits again. An observer with access to the whole grid could still tell the starts apart.

At level n ≥ 0 the construction gives **2(n+1)(n+2)** starts. Their earliest common cutoff is **55,209 + 7,592n + 256n²** completed moves. At level 21 two ants still turn differently at time 327,536. From time 327,537 all 1,012 agree forever. Download and open the [offline viewer](Same-Time/Ant-Same-Time.html) to step through a smaller example.

The [fixed-time bound](Same-Time/Information.lean) holds for any covering starts with the same initial ant pose. If two shared the same first T turns as well as the same infinite continuation, their entire paths would coincide. Each site’s first read reveals its initial color, so coverage would make the boards identical. There are only 2^T possible prefixes.

## Reproduce the two proofs

From this directory verify the top-level manifest, then check each subproject with its own pinned Lean version. With elan installed, run the commands inside the indicated directories so it selects the corresponding toolchain.

```sh
shasum -a 256 -c SHA256SUMS
(cd Five-Starts && shasum -a 256 -c SHA256SUMS && sh replay.sh)
(cd Same-Time && python3 replay.py --workers 2)
```

* **Five-Starts** uses Lean 4.19.0. Inspect `Earlier.Readout.clock`, `from_coverage` and `optimal`. The 27 decoder modules build on a bundled source archive whose earlier finite checks use `native_decide` and trust `Lean.ofReduceBool`. See the [replay guide and examples](Five-Starts/README.md).
* **Same-Time** uses Lean 4.37.1. Inspect `Sync.arbitrary`, `exact_turn_cutoff`, `residue` and `fixed_time_bound`. All 29 audited declarations use only standard Lean axioms. See the [proof](Same-Time/Proof.md) and [replay guide](Same-Time/Verification.md).

Local checks rebuilt both extensions using previously compiled parts of their respective base proofs. The default commands above rebuild from source. Independent replay and review of the statements remain open. These are two separate formal developments. The comparison here is explanatory.

## Credit

Payden Miller initiated the project. OpenAI Codex developed the proofs, programs and notes. The [four-gap proposal by Claude Code working with Bartosz Naskręcki](https://github.com/nasqret/langton/issues/1#issuecomment-8167371845) motivated the decoder, including the exceptional index −4. The [13-square proof](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/47e00a2fb5e28f385fc1a156ed9de21a2cede631/Thirteen-Kernel) builds on offroad-ant’s work. The two project notes give more background and references. No priority claim is made. The new material is under the [MIT license](Same-Time/LICENSE).
