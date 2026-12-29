# Related work and scope

Review date 28 December 2026. The question here is whether anyone had classified **every integer height** for this particular thirteen-site board and the additions (−5,y), (−4,y+2), (0,y+5). I found no earlier public proof of that classification in the sources checked. This is a bounded literature search. Priority and independent verification remain open.

## The starting configuration

The fixed board descends from offroad-ant’s Langton11_15. The [thirteen-site paper](https://projectdiderot.com/papers/d50cd855-a8d3-4615-bc1b-a2b18d627329) proves coverage for the base and gives its visit schedule. [Complete coverage and one-cell steering](https://projectdiderot.com/papers/81a84fab-8908-4a5d-8168-65761587f607) treats a different base and one added site. The distinction between complete coverage and avoiding a highway matters here. A proof that an expanding spiral never becomes periodic need not establish a visit to every site.

The [research discussion](https://github.com/nasqret/langton/issues/1) and [Bartosz Naskręcki’s registry](https://nasqret.github.io/langton/) document the rapid sequence of finite spiral discoveries beginning with Benjamin Gundersen. We credit the earlier classification work and the simulations by Bartosz Naskręcki’s agent documented in [Full-Diagonal](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/5ba46217ae8c388fe15dc740201190d60b1dd419/Full-Diagonal). That theorem translates the same shape along y = x + 54. It intersects this column only at (−5,49), where both classifications give escape. None of the three covering heights lies on that diagonal.

## Coupled trajectories

[Aether-254’s WallMemory](https://github.com/Aether-254/langtonsant/blob/16fa61424ab47da054113529a3523a26758ece2d/WallMemory.lean) and [Maren Ellwood’s wall-memory results](https://github.com/hggy6frdch-hue/langton-wall-memory) provide earlier work on persistent differences and coupled walks. Ellwood distinguishes marks left behind from defects copied on later laps. [Independent-Detours](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/8c71647/Independent-Detours) addresses families with eventual agreement at equal clock times. Here the three specific covering walks align after different elapsed times. The Lean proof gives their first possible pairwise alignments and sharp visit extrema.

## Highway certificates and long delays

Hao Ke’s [one-black-cell theorem](https://www.kehao.me/papers/langtons-ant-one-black/) handles unbounded placements by reducing a different initial condition to finitely many families. His [Counting Defects](https://www.kehao.me/papers/langtons-ant-defect-synthesis/) characterizes placements for a prescribed finite number of departures. His [Four-Cell Ports and Composable Highway Scattering](https://www.kehao.me/papers/langtons-ant-four-cell-port/) constructs controlled collisions and arbitrarily long excursions. These are important precedents for symbolic families and delayed highway behavior. We make no priority claim for interrupting a long run of repeated blocks. Temporary highways and rearrangements of the triple are outside this release.

For this column the proof combines 36 infinite arithmetic progressions with exact finite checks. It proves both the coverage and escape alternatives, and identifies all positive eventual turn periods. Searches of the research discussion, related GitHub repositories, Diderot listings, arXiv literature results and indexed papers covered finite starts, translated perturbations, complete coverage, eventual alignment, highway scattering and the three exceptional heights. Indexing can lag new work. Corrections and additional references are welcome.
