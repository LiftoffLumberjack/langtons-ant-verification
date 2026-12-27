# A Lean proof for deletions and remote changes

The reference board W has thirteen marked squares. Its coordinates are given directly in `Proof.lean`, in first-encounter order. They match the thirteen-square construction in the accompanying project. Payden Miller initiated the project. OpenAI Codex developed the argument and wrote these files. This proof uses a separate implementation of the ant and its infinite highway test.

## Claims

* `Exclusion.proper_subset_cannot_cover` says that every proper subset of W fails to cover the plane. This includes all 8,191 subsets from zero through twelve marks. The input list may use any order and repeated entries.
* `Exclusion.proper_highway` also supplies, for each such subset, a direction, a starting time and a half-plane on which agreeing with the subset suffices to force a highway. The theorem allows any finite initial coloring on the other side.
* `Exclusion.corridor_exclusion` gives one explicit common region for all subsets. Take any proper subset and add **any finite number** of black squares, provided every addition satisfies both |x+y| > 94,016 and |x−y| > 94,016. The ant follows a diagonal highway from some time at most 93,912 and misses infinitely many squares. The formal conclusion states that a highway occurs and complete coverage fails. Infinitely many omissions also follow directly from the finite prefix and the fixed diagonal displacement.

The width is deliberately conservative. The region where additions are allowed has density one in growing centered squares, since the two excluded strips occupy at most 2(2 × 94,016 + 1)(2R+1) of the (2R+1)² sites. For fixed x, each strip contains at most 2 × 94,016 + 1 possible y values. This counting observation is separate from the Lean proof. Marks inside either strip and outside W generally require a different test. The unrestricted one-replacement computation and the full conditional minimum for a fixed opening are outside these Lean claims. They remain separate computer-assisted arguments. None of these results determines the unrestricted minimum.

## Reproduce

Use Lean 4.19.0 with its standard library. No online service or third-party package is required. Run the following in this folder.

    sh replay.sh

The script rebuilds all six Lean modules from source. Set LEAN to the absolute path to the Lean 4.19.0 executable if needed. JOBS defaults to four. The longest step checks 43,192,240 prefix moves, plus the final 104-step blocks, across all boards. Allow several minutes or longer. The supplied audit identifies the theorem dependencies.

## Why finite work is enough

The rules in `Proof.lean` start the ant at the origin facing north on the integer lattice. It turns right on white, left on black, flips the color, then moves one square. A finite hash set stores the black sites without a bounding box. There are no machine-coordinate truncations. The checker compares the position, heading and colors 104 moves apart. For drift v = (±2,±2), the projection onto v/2 increases by four under translation by v. All 104 reads must stay above a certified lower threshold in that coordinate. Testing both finite sets of black sites suffices to check translated equality of the two colorings throughout this infinite half-plane.

`Sound.lean` proves that the relation persists indefinitely. If two states one block apart agree on the half-plane after translation, each next turn agrees whenever the earlier read is inside it. Flipping corresponding cells preserves the relation. Strong induction keeps the earlier read inside the half-plane, using the checked first block or a position one period earlier with projection four lower. The finite prefix has a lower bound as well, since each move changes projection by one. This gives an entire omitted half-plane.

`Region.lean` proves that arbitrary changes in an avoided half-plane cannot affect the walk. It also maps any proper subset description to its mask in the range 0 through 8,190. `Corridor.lean` uses the transverse coordinate, which stays fixed under a highway translation. A walk entering a highway by time 93,912 has transverse coordinate of magnitude below 94,016 throughout the prefix and first block. All later values repeat. A second induction couples any board agreeing on the two diagonal strips to the same walk.

`Replay.lean` stores proposed witness numbers and checks each from scratch. For a number r, the suggested starting time is 104 times the integer quotient r/40000. The remainder modulo four encodes the four headings NE, NW, SE and SW, in that order. The threshold is the integer quotient r/4 modulo 10000, minus 5000. The table came from a separate finite search. Its contents are untrusted inputs. Lean checks every entry and also proves that the list of masks is exactly the required range. `Theorem.lean` combines these facts and checks the common time bound.

## Trust boundary

The finite evaluations use Lean’s `native_decide`. Their soundness relies on Lean’s evaluator and runtime through `Lean.ofReduceBool`. The general mathematical proofs do not depend on that native-evaluation axiom. There are no admitted proof goals or added mathematical axioms. This proof is a formal check within the same project and has not been independently peer reviewed.
