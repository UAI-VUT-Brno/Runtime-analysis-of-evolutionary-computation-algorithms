---
line: repository
order: 6
---

# History: Repository events

Merge, verification, cleanup and tooling events that belong to no single research line.

## Current merged mathematical checkpoint (25 October 2026)

The main branch's original 158 public modules are preserved byte-for-byte and
389 independently certified public modules are added, producing a 547-module
Lean root library. The root aggregator imports the complete consolidated proof
graph, eight modules transitively rather than directly; the development instructions, `.claude` configuration, `lakefile.toml`
and unrelated main-branch files remain unchanged. The sole script adjustment is
`scripts/audit.lean`, whose explicit public-facade list now covers the merged
formalization.

The principal additions include exact adaptive LeadingOnes runtime and policy
optimality, sharp RLS/coupon random-initialization results, fixed-target/fixed-budget
runtime theory, and conditional static-unary/OneMax bounds. A historically false
unrestricted mutation-rate claim was replaced in the new Lean library by a
certified theorem assuming `0 ≤ p ≤ 1`. The source checkpoint closed its active
approved research queue; full source-paper formalization is not asserted.

See [the verified-paper audit](../current/README.md#paper-by-paper-coverage) for coverage percentages,
certified Lean declarations, and the important missing theorems. The original
stage history below is retained as a record of earlier development; its old
"current" milestones do not supersede this checkpoint. The main branch's
historical verification scripts are deliberately preserved except for the
minimal reachability-list update in `scripts/audit.lean`.

## Provenance of the merged modules — no per-stage record

The merged modules entered `main` as one bulk merge (pull request #1, merge commit
`f363b04`), not through the stage workflow recorded below. This file therefore has
no candidate, fix or promotion entries for them, and none will be reconstructed. The
merged branch's own traces remain in git:

- commits `55391b7` (21 October), `e3ad5cc` (23 October) and `a20e19f`
  (25 October 2026);
- the source checkpoint's chronology documents `docs/RESEARCH.md`,
  `docs/OPEN_PROBLEMS.md` and `docs/CONSOLIDATION.md`, deleted in `a20e19f` and
  readable as `git show a20e19f^:docs/<file>`. They record source stages 107–166 up
  to the 23 October checkpoint, not the final 547-module state;
- the source checkpoint's promotion registry (316 promoted entries, two
  retired-invalid) was not imported; `docs/VERIFIED_PAPERS.md` summarizes it.

The 389 added modules include the Stage 80 candidate
`StaticUnaryUnbiasedEventWeightedRightLoss`, which `main` held with `sorry`
(`2ae28ba`) and the merged branch completed. Stage numbers cited in the merged
modules' doc comments (up to 460) belong to the source checkpoint's own sequence: they
overlap this file's numbering from 80 onward and do not continue it. Stages
on `main` therefore resume at 461. Status words in
those comments ("open", "proposed") are the source's labels when written, not the
current status; `docs/VERIFIED_PAPERS.md` is authoritative.

Deliberately deferred: a full-gate `scripts/verify.ps1` record for the merged state,
statement pins and axiom tests for the merged facades, and regeneration of
`docs/graphs` to include them.

Lean modules: [`StaticUnaryUnbiasedEventWeightedRightLoss`](../../ECRuntime/StaticUnaryUnbiasedEventWeightedRightLoss.lean)

## Merge verification — full gate green (26 October 2026)

The first build of the merged state in this checkout. Before it, the local build tree
held only the 159 pre-merge modules; the merged modules' compilation certificate
belonged to the source checkpoint alone.
`pwsh -File scripts/verify.ps1 -Stage merge-547`, run on a clean tree at `c30f035`:

```
root_aggregator=0  hygiene=0  cache_get=0  focused_build=0  full_build=0
test_build=0  diagnostics_clean=0  graphs=0  export=0  overall=0
```

- The full build (9203 jobs) and the test build (8830 jobs) have zero `error:` and
  zero `warning:` lines. `focused_build` was vacuous: the merge has no single new
  module, so the run passed no `-Focus`.
- `scripts/audit.lean strict`: 2951 declarations, 0 errors, 289 warnings — 280 missing
  doc comments, 8 unused signature binders, and the one remaining grandfathered orphan.
  No declaration depends on `sorry` or a non-standard axiom.
- Fifteen of the sixteen grandfathered orphans became reachable from the merged
  facades and were removed from `orphanAllowlist` (`c30f035`).
- The graphs gate regenerated `docs/graphs` for 547 modules and 3391 proof edges
  (`9666e8f`). The export gate wrote the local repository archive.

Deliberately deferred: statement pins and axiom tests for the merged facades; six
`ring` calls that close only through the `ring_nf` fallback (reported as `info:`, not
a gate failure); `familyOf` prefixes for the merged families, without which the
architecture view files most merged modules under "Generic runtime theory"; the
missing doc comments and unused binders listed above.

## Pins for the paper-audit citations (26 October 2026)

`ECRuntimeTest/VerifiedPapersAxiomAudit.lean` and `VerifiedPapersStatementPins.lean`
pin the 50 theorems that `docs/VERIFIED_PAPERS.md` cites and the original pins did not
already cover. Both files are generated from compiler output; all 50 depend on exactly
`propext`, `Classical.choice` and `Quot.sound`. Altering one expected statement or
axiom list in a scratch copy fails compilation at that entry. The full build passes
with zero errors and warnings.

Deliberately deferred: pins for the merged facades the audit does not cite (133 of
147), and non-vacuity witnesses for the merged theorems.

## Generated facade index (26 October 2026)

`scripts/facade_index.ps1` generates `docs/FACADE_INDEX.md` from the facade lists in
`audit.lean json`: for each of the 153 public facades its `VERIFIED_PAPERS.md` section,
the paper label from its own doc comment (unaudited), its theorems, its pins and a
one-sentence summary from the first theorem doc comment. Regeneration is deterministic
and is not part of the `verify.ps1` gate.

Open, not deferred as cosmetic: merged module doc comments record two kinds of source
state. Build states ("pending promotion", "provisional", "candidate until checked") are
outdated, since the modules compile without `sorry` in the gate-green library.
Statement-approval states ("unapproved", "NOT APPROVED", "awaiting statement approval",
"new proposal") cannot be checked: the source registry was not imported, and git
history holds no approval record. 52 modules carry such a state, 18 of them public
facades, and two are cited by `docs/VERIFIED_PAPERS.md`
(`RLSAllDimensionPaperCenteredExact`, `RLSStrictMonotoneFixedTargetExact`). Their
statements have no recorded human approval on `main`; the phrases stay until they do.

Lean modules: [`RLSAllDimensionPaperCenteredExact`](../../ECRuntime/RLSAllDimensionPaperCenteredExact.lean), [`RLSStrictMonotoneFixedTargetExact`](../../ECRuntime/RLSStrictMonotoneFixedTargetExact.lean)

## Merge cleanup — full gate green (26 October 2026)

Two items deferred by the merge verification are resolved. The six `ring` calls that
closed only through the `ring_nf` fallback now call `ring_nf` directly; the build has
no `info:` lines left, and every statement pin is unchanged. `familyOf` in
`scripts/audit.lean` now recognises the merged families (`AdaptiveLeadingOnes*`,
`StaticUnary*`, `UnaryOneMax*`, `Jump*` and a new "RLS & coupon collector" family), so
the architecture view no longer files 370 modules under "Generic runtime theory"
(now 129). `verify.ps1 -Stage merge-547-cleanup`: every gate 0.

## Literature-roadmap snapshot: verified baseline at Stage 79

> The "Current verified baseline" section of the literature roadmap, moved verbatim on 2026-10-26. It describes the state before the merge.

### Generic stochastic/runtime infrastructure

The repository covers finite/infinite trajectories, hitting times, additive and multiplicative drift, fitness levels, stochastic domination, geometric waiting-time comparisons, and high-probability tails. This infrastructure is intended for reuse across EC algorithms.

### LeadingOnes

The completed LeadingOnes line formalizes exact entry/residence/occupation structure and exact expected runtime. The public façade is `LeadingOnesMainResults.lean`.

A useful modern reference for the broader fitness-level context is:

- Benjamin Doerr and Timo Kötzing, *Lower Bounds from Fitness Levels Made Easy*, Algorithmica 86 (2024), 367--395, DOI 10.1007/s00453-022-00952-w.

### Linear functions and Witt's theorem

The main linear-function line follows:

- Carsten Witt, *Tight Bounds on the Optimization Time of a Randomized Search Heuristic on Linear Functions*, Combinatorics, Probability and Computing 22(2) (2013), 294--318, DOI 10.1017/S0963548312000600.

The repository formalizes a Witt-style potential for positive nonincreasing linear weights, the C2/C3 decomposition, exact-singleton-rate multiplicative drift, finite expectation/tail bounds, the scaled rate `p=c/n`, and fixed-scale singleton-rate asymptotics with normalized factor `exp(c)/c`.

**Stage 66 fix 6 closes the finite C3 interval exactly:**

```text
0 <= c <= log 3,    n >= 4.
```

**Stage 67 is compiler promoted.** It factors the C3-based expectation/tail consequences into `WittMutationCertifiedRuntime.lean`, exposes the final `0 < c <= log 3` runtime/tail adapter, and removes superseded numerical endpoint modules. The finite-boundary Witt branch is now frozen.

The maintained modules on this line are `WittMutationPotential.lean`,
`WittMutationDrift.lean`, `WittMutationCaseC3.lean`, `WittMutationC3Envelope.lean`,
`WittMutationStrictTail.lean`, `WittMutationCertifiedRuntime.lean`,
`WittMutationC3LogThreeRegime.lean`, `WittMutationLogThreeRuntime.lean`,
`WittMutationRateAsymptotics.lean`, and `WittMutationSharpRuntimeAsymptotics.lean`.

`WittMutationC3ExtendedRegime.lean` and `WittMutationExtendedRuntime.lean` remain only as
the older `21/20` compatibility/public API layer used by existing asymptotic presentation
modules.

## Literature-roadmap snapshot: merged results (26 October 2026)

> The "Merged results" section of the literature roadmap, moved verbatim on 2026-10-26.

The merge certified results outside the stage workflow; [`docs/current/papers/`](../current/papers) lists, paper by paper, the declarations and the missing headline families for each. Relative to this roadmap:

- **Priority A, ingredient 10** is closed under `NonincreasingLinearWeights`: `StaticUnaryUnbiasedEventWeightedRightLoss`, `StaticUnaryUnbiasedPivotDrift`, `StaticUnaryUnbiasedGlobalDrift`, `StaticUnaryUnbiasedCorrectedRuntime` and `StaticUnaryUnbiasedSharpMomentUpper`. The sharp upper envelope needs a uniform factorial-moment ratio bound; no mean-only estimate and no lower bound are claimed.
- **LeadingOnes:** the optimal static rate (frontier B1) is certified as an exact characterization; the adaptive exact runtime and optimal schedule are certified, while the `~0.68 n²` asymptotic of B2 is not.
- **New lines** not planned here: the random-initial-stake coupon collector and RLS on monotone functions, fixed-target and fixed-budget RLS results, Jump plateau escape, and OneMax lower bounds. Their open headline results are frontier Tier M.

## P01/P07/P10 continuation merge — full gate green (11 December 2026)

Branch `P01,P07,P10-continuation`, a single commit `01682f3` ("Continuation on
P01,P07,P10", Jakub Kudela, 10 December 2026), was fast-forwarded onto `main` at
`a0e34dc`. Like the 547-module merge it entered outside the stage workflow: this file
has no candidate, fix or promotion entries for it, **no stage numbers were assigned**,
and stages on `main` still resume at 461. Stage numbers in the merged modules' doc
comments are the branch author's own labels.

**Statements: no recorded approval.** No maintainer approved the new statements before
the merge, and none is recorded here. The branch's own coverage wording in
`docs/current/` ("verified within stated domains") is the author's assessment and has
not been audited against the papers.

Content:

- 46 new modules (593 in the root library, up from 547). `scripts/audit.lean` registers
  47 further public facades (19 in `facades`, 28 in `mergedPublicFacades`): 45 of the
  new modules plus the existing `GenericDriftLowerFiniteHorizonResearch` and
  `WittMutationRuntimeTail`. The new `IndependentBitFactorialMoment` is not a facade.
  Principal families: fixed-target LeadingOnes/OneMax laws (standard, resampling,
  shifted and fast mutation), full-history fitness-level and drift bounds, the
  `(μ+1)` population kernel, graph-connectivity (MST) mutation, the history-mutation
  chain for Witt (2013), and adaptive LeadingOnes asymptotics.
- 18 existing modules modified. Where a promoted theorem was generalized (interior
  schedule `0 < rate j < 1` replaced by admissibility plus positive exit mass), the
  generalization carries a new name (`…_of_pos_exitMass`) and the previous statement is
  kept as a wrapper with an unchanged type; the existing statement pins pass. Four
  `private` helpers became public: `leadingOnes_uniform_formula_geometric`,
  `oneMaxUnary_progress_mass_lower_bound`, `stage260_sum_by_zeroCount` and
  `adaptiveFirstCrossing_fixedInitial_tsum_one` (the last also gained the `hexit`
  hypothesis).
- Tests: `ECRuntimeTest/P01`, `P07` and `P10` `StatementPins.lean` / `AxiomAudit.lean`,
  imported from `ECRuntimeTest.lean`. They compile, so their expected messages match the
  current elaborated types; that they were generated from compiler output rather than
  written by hand is the author's statement, not checked here.
- `scripts/audit.lean`: `isGenerated` additionally treats `ctorIdx`, `congr_simp` and
  `*.mk.inj` as compiler-generated. This removes exactly 60 doc-comment warnings
  (54 `congr_simp`, 3 `ctorIdx`, 3 `mk.inj`) and no warning on a written declaration.
- No `sorry`, `axiom`, `native_decide`, `admit` or `set_option` in the added lines.

Verification. The first run (`verify.ps1 -Stage merge-p01-p07-p10`) failed `hygiene`
only: the gate runs `audit.lean` before the build, and the branch's modules were not yet
compiled (`unknown module prefix 'ECRuntime'`); every other gate passed. The second run,
`verify.ps1 -Stage merge-p01-p07-p10-r2` at `01682f3`:

```
root_aggregator=0  hygiene=0  cache_get=0  focused_build=0  full_build=0
test_build=0  diagnostics_clean=0  graphs=0  export=0  overall=0
```

- The full build (9249 jobs) and the test build (9065 jobs) have zero `error:` and
  zero `warning:` lines. `focused_build` used `ECRuntime.WittAllFixedScaleUpper`.
- `scripts/audit.lean strict`: 3231 declarations, 0 errors, 229 warnings — 220 missing
  doc comments, 8 unused signature binders, the one grandfathered orphan. None is new
  relative to the previous `.github/audit-baseline.txt`.
- `docs_index.ps1 -Check` passed.

The follow-up commit regenerates the artifacts the branch did not: `docs/current/graphs/`
(593 modules, 3807 proof edges), `docs/current/facades.md` (200 facades, up from 153) and
`.github/audit-baseline.txt` (229 entries, down from 289: exactly the 60 above removed,
none added).

Deliberately deferred: statement approval for the new theorems; an adversarial audit of
the new statements against Böttcher–Doerr–Neumann (2010), Buzdalov et al. (2020) and
Witt (2013), including the rewritten P01, P07 and P10 coverage rows; entries in
`ECRuntimeTest/NonVacuity.lean` (the P-modules' own witnesses were not reviewed);
the facade index's classification, which files the 47 newly registered facades as "original" or
"from the 547-module merge" because it follows the two `audit.lean` lists; and the
facade and pin counts in `CLAUDE.md`, which predate this merge.

Correction: the merge commit message of `b341ec8` and the first version of this entry
said the branch adds 47 modules. It adds 46; 47 is the number of newly registered
facades.

## P01/P07/P10 continuation — audit and documentation correction (11 December 2026)

Three read-only `lean-auditor` reviews, one per paper, checked the merged statements
against the claims in `docs/current/`. Compilation and axioms were taken from the gate
above. No paper text is on file — the roadmap files quote no numbered result of any of
the three papers — so fidelity to the papers themselves could not be checked.

**Mathematics.** No defect was found in the statements read. Checked and found sound:

- P01: the exact fixed-rate and adaptive means, the `e/4` limit and the finite bounds
  `e(n²∓n)/4`, optimality over all stationary score-dependent schedules, and the
  `…_of_pos_exitMass` generalizations with the old statements preserved.
- P07: full-history conditioning built on Mathlib's conditional expectation, filtrations
  and hitting times, so the Lemma-9 rule holds; T1, T3–T6, T8, T10, T11, T13, T14, T16
  and C1 match their table rows.
- P10: the trajectory is an Ionescu–Tulcea construction, with the avoidance recursion
  proved rather than assumed; C6.6 at fixed scale in both directions; leading-order
  optimality of `p = 1/n`.
- The witnesses in the three pin modules instantiate the cited theorems nontrivially,
  with strictly positive lower bounds where it matters. P07's pin module was sampled
  (about 15 witnesses), and the 10,000-line `GraphConnectivityMutation` was read only
  at its definitions and headline theorems.

Low-severity statement observations, left as they are: two P01 score-fiber runtime
theorems require a positive exit hazard at levels a run never visits; P07's T7
"evaluation" bound is the iteration bound plus `μ`; P07's T9 theorems assume a bound
`habs` on the conditional step size.

**Documentation.** The merged pages and coverage rows claimed more than is approved or
recorded. Corrected in this change:

- `docs/current/README.md`: the P01, P07 and P10 rows had replaced their estimates with
  "verified within stated domains", outside the three-level status vocabulary. They
  return to the 26 October estimates (~85%, ~40%, ~35%), and the merged counterparts
  are listed as unapproved and not counted. The P10 row also contradicted its paper page.
- The three paper pages: the pre-merge certified lists, dropped by the rewrite, are
  restored. The merged content moves to a separate section, "Unapproved counterparts,
  merged 11 December 2026 (not counted)", which says that source numbering is the
  branch author's attribution.
- Claimed errors in the papers become reports pending evidence: P01's 16/16.1% and
  `0.77201` figures; the T2, T12 and unrestricted-T15 counterexamples, which the pages
  called "recorded" though no construction exists in the repository; and the "printed
  proof needs repair" remark on C4.3, whose failing step is not recorded.
- P01: `leadingOnes_fixedRate_unique_optimum` is described as stated (a global
  minimizer that is the unique stationary root in `(1,2)`), and the attribution of the
  finite enclosure to source Theorems 5–6 is marked unsettled, as its doc comment says.
- P07: the MST `m ≥ 2` claim now cites the `m ≥ 2` optimum-tree theorems; the threshold
  theorems need `m ≥ 4`. T7 and T9 qualifications added. The roadmap pointer to the
  "not yet verified" families resolves again.
- P10: "no remaining principal mathematical gap" removed; the T6.2 comparator is named
  with `historyMutationAvoidance_minimumCountPolicy`.
- `frontier.toml`: the B1, B2, A2, A3 and M4 notes say that unapproved counterparts
  exist and that the next step is statement approval, so that `/stage` does not redo
  them. Statuses are unchanged.
- `CLAUDE.md`: the linear-function item now records `onePlusOne_affine_normalization`
  (all-nonzero weights only; older results not transferred); the facade and pin counts
  are updated (200 facades, 65 with a pinned theorem, 54 fully pinned).

The skill `/review-merge` (`.claude/skills/review-merge/`) records the procedure of this
merge for the next one, and stops at a merge gate for the maintainer.

Still open, and not this repository's to close without the papers or the maintainer:
verbatim quotations of the three papers in `docs/roadmap/papers/`; the T2, T12 and T15
constructions and the C4.3 failing step, from the branch author; statement approval;
P07 coverage beyond the sampled witnesses; `NonVacuity.lean` entries; and the facade
index's origin classification.

## P01/P07/P10 continuation — statement approval and coverage estimates (15 December 2026)

Statements approved by Jiri Kovar on 2026-12-15.

The approval was given in the review of the merge pull request and covers every Lean
statement the P01/P07/P10 continuation merge added or generalized. No quotation of the
three papers was on file at the time of approval; fidelity to the papers and the source
numbering T1–T16, C1, T3.1–L6.7 rest on the approver's judgment, informed by the
audit above. The approval does not cover the claimed errors in the papers — the T2, T12
and unrestricted-T15 counterexamples, the C4.3 repair, and P01's 16/16.1% and `0.77201`
discrepancies — for which no Lean statement or recorded argument exists; they remain
reports pending evidence.

Fresh coverage estimates, by the rule in
[`current/README.md`](../current/README.md#meaning-of-the-coverage-estimates): credit 1
for a counterpart of the published claim, 0.5 for a restricted, corrected or
stronger-hypothesis counterpart, 0 for an open family. The inventories are the paper
pages' lists, which replace the six-family inventories of 26 October.

| Paper | Inventory | Score | Estimate | Was |
|---|---|---:|---:|---:|
| P01 | six core families | 6/6 | ~95% | ~85% (5/6) |
| P07 | T1–T16 and C1 | 10/17 | ~60% | ~40% (2.5/6) |
| P10 | T3.1, T4.1, C4.2, C4.3, T5.1, L6.1, T6.2–T6.5, C6.6, L6.7 | 12/12 | ~95% | ~35% (2/6) |

P07 in detail: credit 1 for T4, T6, T7, T14 and T16; 0.5 for T1 and T3 (corrected
statements), T5 (corrected odd-dimensional convention), T8–T11, T13 and C1
(full-history drift hypotheses) and T15 (subfamilies only); 0 for T2 and T12. A
complete score caps the estimate at ~95%, as for P02, because no row claims a
completely certified paper.

Updated with this entry: the P01, P07 and P10 rows and denominators in
`docs/current/README.md`; the three paper pages, whose merged counterparts are no
longer marked unapproved and now carry status levels; the B2, A2 and A3 targets in
`frontier.toml`, now `merged`, whose status definition is widened to cover this
merge; and the linear-function item in `CLAUDE.md`.

Deliberately deferred: verbatim quotations of the three papers, which would let the
estimates be checked rather than taken from the branch author's inventory; the
counterexample constructions and the C4.3 failing step; `NonVacuity.lean` entries; M4,
which stays open because T5 is only partly covered.
