# Eight turns identify the starting board

Use the 13 fixed black squares in [Test.lean](Test.lean). At time zero add
(12+2n,66+2n), (13+2n,68+2n) and (17+2n,71+2n) for any integer n ≥ 0. The ant starts at the origin facing north, with white turning right and black left. Count the initial read as turn zero. A start at t means that the eight turns beginning there read **RLRLRRLL**.

For i ≥ 0 let G(2i) = 88+32i and G(2i+1) = 196+32i. These statements hold for every n.

* Every square is visited between 1 and 12 times, inclusive. Both bounds are attained.
* The positive distances between two starts that occur arbitrarily late are exactly 44, G(n)−44 and G(n). For consecutive starts only the first two occur arbitrarily late. They coincide when n = 0.
* Look for starts at t and t+44 with t ≥ 44 and no start at t−44. Such opportunities occur arbitrarily late. Beyond a threshold depending on n, the next start s strictly after t+44 satisfies s−t = G(n). This determines n. An early reading can give a wrong answer.
* If two infinite yes/no records of starts agree after independent cuts, the two indices and both cut times are equal.

The relevant declarations are Ant.statement and Ant.attained in [Family.lean](Family.lean), Ant.Mark.gaps in [WordSpectrum.lean](WordSpectrum.lean), Ant.Mark.decoder and Ant.Mark.identify_from_reading in [WordDecode.lean](WordDecode.lean), and Ant.Mark.rigid_flags in [WordResult.lean](WordResult.lean). [WordAudit.lean](WordAudit.lean) prints the definitions and checks the statements. The finite computations use native_decide and trust Lean.ofReduceBool. See [README.md](README.md) for the replay commands and [Word.md](Word.md) for the argument.
