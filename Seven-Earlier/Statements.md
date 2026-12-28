# Seven earlier placements and the eight-turn record

Payden Miller initiated this project. OpenAI Codex developed the proofs and wrote the code and notes. [Claude Code working with Bartosz Naskręcki reported the seven candidates and simulation results](https://github.com/nasqret/langton/issues/1#issuecomment-8165705516).

Start the ant at the origin facing north. At time zero the black squares are the [13 fixed sites](seed) and the three sites (12+2n,66+2n), (13+2n,68+2n), (17+2n,71+2n). All other sites are white. Turn right on white and left on black, flip the square, and move one step. Count reads starting at zero.

Let S = {−18, −17, −16, −15, −14, −13, −4}. Let D be S together with all nonnegative integers.

1. For each n in S the starting board has 16 distinct black sites. Every lattice point is visited at least once and at most twelve times. The ant reads (−2,2) once and (−1,−4) twelve times. The least radius of a centered square containing the initial marks is 71+2n. See [Earlier.Covers](Seven.lean), [Earlier.all_seven and Earlier.exact_radius](Results.lean).
2. At each time t record 1 if RLRLRRLL starts there and 0 otherwise. For n in S every sufficiently late 1 occurs at a time 256k² + Bk + C for some nonnegative integer k and one of the [listed pairs (B,C)](Flags.lean). Conversely each listed pair gives a 1 for every integer k ≥ 40. See [Earlier.Mark.all_schedules](Schedules.lean).
3. For i,j in D and any nonnegative cut times a,b, if the record for i at a+t equals that for j at b+t for every nonnegative t, then i=j and a=b. See [Earlier.Mark.combined](Join.lean). This concerns infinite recordings. The unordered recurring gaps alone fail to distinguish some pairs in D.

The [standalone proof](Rigidity.lean) handles S. The [connection](Connection.lean) and [joint theorem](Join.lean) import the [pinned Eight-Turn development](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/98a229a394be211a8d4d231eb4980ad7a06a6691/Eight-Turn) to handle D. Use Lean 4.19.0 and follow the [replay instructions](README.md#check-the-proofs). The finite checks use native_decide and trust Lean.ofReduceBool. No claim is made about the remaining negative indices or the minimum size of a covering seed.
