# Verification record

27 December 2026 · Lean 4.37.1 · x86_64 macOS · local verification by OpenAI Codex for Payden Miller

## Inputs

- The published 4.19.0 file matches the copy in the archive of LiftoffLumberjack/langtons-ant-verification at `aa6bf286d17e9c37ecbc6d77f5c0ee8aa4978a42`. Its SHA-256 is `dc55cc2e2dc02f20e3b7d1004fd10b9fce2daf509453d092b8107f8e3424809b`.
- The locally built library used the pinned dependency revisions, resolved to local source directories. Basic and Period match the upstream archive at `65e153eec86a8445a20a1c31489d842840d091c0`. VisitSchedules matches the module submitted in PR #2. The verifier checks their SHA-256 digests.
- The optional Python comparison found the same starting squares, seven theorem statements and all 24,088 event records across 5,392 lists. Repacking produced a byte-identical Data.lean. The kernel proof requires none of these comparisons.

## Procedure

The staged build compiled Core, Data, Tiles, all nine Strip modules, Checked, Original, Bridge, Consequences and Result. Each Strip file has 72 kernel-reduced Boolean equations. Each equation checks 16 residue pairs. The nine combination theorems supply the hypotheses of the single exhaustive region check. Lean checked all theorem bodies, including the computation proofs.

A separate temporary build used the verifier's library setup. Lake built the two target imports and their dependencies. Core, Data, Tiles, Bridge and Consequences were compiled again with warnings treated as errors. Three sample tiles and the origin check passed there. The separate build sampled the expensive computations. The staged build checked all 648 tiles.

Controls.lean passed in the main environment. A missing origin row fails the initial check. The unmodified origin passes the local check. A one-tick change to the second visit passes the initial check and fails the local check.

## Audit

After compilation, fresh Lean processes imported the two theorem families. AuditCore.log and Audit.log contain 19 and 18 declaration reports. These include the intermediate strip theorems and imported schedule results. The verifier rejects any dependency outside the three standard axioms and checks that every requested declaration is present. All source files were scanned for unfinished proofs, new axioms and native reduction.

This is a local build and dependency audit. It does not certify the Lean implementation, amount to independent peer review, or change the trust assumptions of earlier published files. The separate density-one formalization is outside this package.
