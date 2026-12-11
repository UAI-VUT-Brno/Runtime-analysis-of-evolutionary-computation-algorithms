---
name: review-merge
description: Review a maintainer branch that would enter ECRuntime main outside the stage workflow - a bulk continuation, an imported checkpoint, several modules at once - by diff inspection, the full verification gate, a baseline comparison and parallel adversarial audits per paper, then stop at the merge gate and, on the maintainer's decision, merge locally and record a repository event. Use when the user invokes /review-merge, asks to merge or review a branch into main, or a hook reports an unaudited merge.
---

# Review a branch merge (outside the stage workflow)

Read `CLAUDE.md`, `SOUL.md` and `DEVELOPMENT.md` first, and the precedent in
`docs/history/repository.md` ("Provenance of the merged modules — no per-stage record").

**When this applies.** A contributor's single-module pull request goes through
`/review-implementation`; a new stage goes through `/stage`. This skill is for everything else
that would add theorems to `main` in bulk. Such a merge **bypasses the statement and promotion
gates**, and this review does not replace them. It establishes what the build cannot, and it
records the bypass honestly.

**Input**: a branch ref that already exists locally. This skill never fetches, pulls, pushes or
posts (`SOUL.md` §1). If the ref may be stale, tell the user to run `git fetch` themselves.

**Agents change no files.** They return text; you apply every change after the user approves.

## 1. Inspect the diff

```bash
git merge-base main <branch>
git log --oneline main..<branch>          # also <branch>..main: is a fast-forward possible?
git diff --name-status main...<branch>
```

- **Forbidden constructs** in added lines: `sorry`, `admit`, `axiom `, `native_decide`,
  `set_option`, `implemented_by`, `extern`, `unsafe`. A match in a comment is not a finding;
  say which it is.
- **Existing modules.** For every modified file in `ECRuntime/`, list the removed `theorem`
  and `def` lines. A promoted theorem whose type changed is the most serious finding there is.
  A generalization under a **new name**, with the old statement kept verbatim, is acceptable;
  check that the old name still exists (`git grep`) and that its pin still passes (step 2).
  A `private` declaration made public widens the public surface: list them all.
- **Gate changes.** Any diff to `scripts/audit.lean`, `scripts/verify.ps1`,
  `scripts/hooks/`, `.claude/`, `ECRuntimeTest/` pins of *existing* theorems, or
  `.github/audit-baseline.txt` changes the gate itself. Show it in full and explain its
  effect; such a change needs the maintainer's explicit approval.
- **Counts.** Count new modules from the tree, not from the facade lists:
  `git ls-tree --name-only <ref> ECRuntime/ | wc -l` before and after. Newly registered
  facades, new modules and modified modules are three different numbers.
- **Process traces.** Note whether the branch has `docs/history/` entries, stage numbers
  (461 and up on `main`) and `Statements approved by` lines. Usually it has none.

## 2. Full gate on the branch

Check out the branch commit **detached**, so `main` stays untouched:

```bash
git switch --detach <branch>
pwsh -File scripts/verify.ps1 -Stage merge-<label> -Focus ECRuntime.<a new module>
```

The run takes up to ~12 minutes cold; run it in the background and wait for completion.
`hygiene` runs `audit.lean` *before* the build: with new modules not yet compiled, it fails
with `unknown module prefix 'ECRuntime'`. Report that failure, then re-run as
`merge-<label>-r2` on the built tree. **Only a run with every gate 0 counts.** Report both
gate tables as they are.

The `graphs` gate may regenerate `docs/current/graphs/*.mmd`; note it, keep the files for
step 6.

## 3. Baseline and documentation checks

```bash
# the CI recipe, scripts/public/ci.yml
lake env lean --run scripts/audit.lean strict > audit.log
grep '^warning:' audit.log | LC_ALL=C sort -u > audit-current.txt
LC_ALL=C comm -13 .github/audit-baseline.txt audit-current.txt   # new warnings: findings
LC_ALL=C comm -23 .github/audit-baseline.txt audit-current.txt   # vanished: classify them
pwsh -File scripts/docs_index.ps1 -Check
```

A warning that vanished because the audit was relaxed is a gate change (step 1), not progress.
Write `audit.log` to the scratchpad, not the repository.

## 4. Adversarial audit — `lean-auditor`, one per paper

Group the new and modified modules by paper: the imports of the branch's
`ECRuntimeTest/*StatementPins.lean`, and the changed files in `docs/current/papers/`. Launch
one `lean-auditor` per paper **in parallel**, in a single message. Each brief names:

- the commit range, the paper key and title, its modules, its pin and axiom-test files;
- the claims to test: `docs/current/papers/<key>.md`, its row in `docs/current/README.md`,
  and the quotes in `docs/roadmap/papers/<key>.md`. The auditor has no access to the paper
  and downloads nothing; it states where that limits it;
- that compilation and axioms are already established by step 2, so it spends its effort on
  statement-versus-claim fidelity, vacuity and non-vacuity witnesses, unused or
  conclusion-smuggling hypotheses, conditioning measures (the Lemma-9 rule), the
  `NonincreasingLinearWeights` restriction for linear functions, and the status level claimed;
- the required report: findings ranked by severity with `file:line`, a concrete reason, and
  CONFIRMED / PLAUSIBLE; what matched; what it could not check or only sampled.

Do not anchor the auditors on your own conclusions; give them the code and the claims.
Relay their findings; do not soften or upgrade them.

## ▲ MERGE GATE — the maintainer's decision

Present: the diff summary, both gate tables verbatim, the baseline comparison, every gate
change, the auditors' findings, and the process gaps (no stage, no approval, no history).
Recommend **merge**, **merge after changes** (list them; the branch author makes them), or
**do not merge**. **Stop and wait.**

If the maintainer wants to approve the statements, the approval must be in their own words,
in this session, with the name to record. Never write a `Statements approved by` line on
their behalf.

## 5. On "merge": merge locally

```bash
git switch main
git merge --ff-only <branch>     # or a merge commit if the maintainer prefers; never rebase
```

The files regenerated in step 2 carry over if the branch did not touch them.

## 6. Regenerate and record

- `docs/current/graphs/` (from step 2), `pwsh -File scripts/facade_index.ps1`, and
  `.github/audit-baseline.txt` by the CI recipe in step 3 — only if no warning is new.
- A **dated repository event** in `docs/history/repository.md`, modelled on the 547-module
  merge entry: provenance (branch, commit, author, date), **no stage numbers**, the approval
  state stated plainly, content with exact counts, every gate change, both gate tables, the
  regenerated artifacts, and a *Deliberately deferred* paragraph naming the auditors' open
  findings. `lean-scribe` may draft it.
- `pwsh -File scripts/docs_index.ps1 -Check`.
- A final `verify.ps1 -Stage merge-<label>-final` on the merged tree; report it.

Propose a commit message; commit only when asked. **Never push**: tell the user that
`main` is ahead of `origin/main` and that pushing is theirs.
