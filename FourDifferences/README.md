# Four differences at a Langton’s ant join

[Download the verification package](Four-Differences.zip?raw=1) · [Read the mathematical argument](Findings.md) · 27 December 2026

Payden Miller initiated the project. OpenAI Codex did the research, wrote the programs and drafted the text. The results are computer-assisted. Independent review and Lean formalization remain open.

A candidate with at most eight initial black squares that follows the exact future turns of reference 9, 9b, 9c, 9d, 9e, 9f or 9g from any reference index through 400 must differ from the reference on **at least four squares at the aligned join**. The candidate can take any finite number of moves to reach the join. The reference and candidate then occupy the same position and heading after translating and rotating coordinates. A disagreement can persist only on a site that neither walk will read again.

This is a necessary condition. The question of whether any such eight-square candidate exists remains open. This result concerns the seven nine-square reference walks. It does not extend the separate 13-square opening theorem.

## What to verify

Start with [Findings.md](Findings.md) for the mathematics, including two bounds for the location of a necessary difference on 9f and 9g. The Gap-Checks subdirectory contains the previous results used in the reduction.

Use Python 3.9 or newer, Node.js 20 or newer and a C++17 compiler named c++ on a 64-bit machine. Extract the archive and run each command inside its Four-Differences folder with assertions enabled. Set the CXX environment variable to a compiler path if needed. No network or third-party packages are required.

| Command | Coverage |
| --- | --- |
| `python3 replay.py --audit` | Inspect saved receipts, counts and coverage without rerunning searches |
| `node location.js` | Check visit charts, geometry and location bounds, plus reference inputs for all seven boards |
| `python3 replay.py` | Regenerate inputs, compile both triple searches and the two-gap extension, rerun all new checks and compare receipts |
| `(cd Gap-Checks && sh run.sh)` | Separately replay the earlier package, including additional results outside this question |

The December 27 rerun rebuilt all new programs with assertions enabled. The primary 28 outputs matched the saved logs, and the alternative search completed all seven boards with zero failed families. The four two-gap outputs matched their saved receipts. The location checker ran again, and the earlier package passed its receipt audit. The older package's entire computation was not repeated. The replay script combines these steps for the next reviewer.

The two searches share some code and the chart construction. A useful external review would rebuild the translated-tail test independently, check the 26 returning families on 9b, and examine the proof that the moment change on an outermost line rules out the relevant histories. A second run of the same code can show reproducibility but cannot catch every shared mathematical or implementation mistake.

## Where to look

| Files | Purpose |
| --- | --- |
| main/ and expected/ | Primary C++ checker, joint parity test and the original 28 numerical receipts |
| path/ | Different order of visiting candidate placements, a height test for the return cases and seven new logs |
| second/ | Two-gap extension on 9d, 9e and 9g with proofs and receipts |
| ant.js and Gap-Checks/ | Reference chart generator and earlier proofs, inputs and search programs |
| location.js and location.log | Standalone location checker and reproduced output |
| openings.js and openings.csv | List of candidate prefix changes for the next question |

## Next question

Could a join through index 400 differ on exactly four squares? There are only two remaining types. The two-gap checks exclude all cases with two or fewer permanent differences and four or fewer total differences.

1. **Three permanent gaps and one prefix-only site.** Each reference has 13 sites read before index 400 and never again. The CSV gives all 91 board and site combinations, their last reference reads and the forced change of color at 400. The earliest possible join listed is one turn after that site's last read. It is a necessary timing condition only. These 91 choices each leave a potentially infinite set of triples to test. They have not been eliminated.
2. **Four permanent gaps.** This reduces to turn zero by reversing the shared prefix. No bound on the distances of the four gaps is justified. A search limited to four nearby marks would leave an infinite remainder.

Before index 28 only the second type can occur on any of the seven boards. On 9, 9b and 9c that remains true through index 144. A result excluding both types by index 400 would raise the required difference count to five. Even then the global minimum would still be open.

## Attribution and reuse

The code uses the [MIT license](../LICENSE). The accompanying research notes are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See Findings.md for project and seed credits.

## Archive SHA-256

`875c88ce759fa71888cee2f740fd008bd28b3538fb330e3444bef376b9d34b87`
