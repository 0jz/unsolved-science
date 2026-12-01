# Retraction Policy

## Principle: Reversible, Transparent, Never Silent

Unsolved Science never silently deletes merged submissions, proof files, or audit
records. Scientific integrity requires that mistakes, overstated claims, and
invalidated results remain traceable in Git history.

## When a Submission Is Retracted

A merged submission may be marked retracted when:
1. The original contributor requests retraction.
2. Independent review demonstrates that the formal proof or verifier output is
   vacuous, relies on a loophole/exploit, or fails to reproduce under the pinned
   environment.
3. Attribution is found to be fraudulent or misappropriated.

## How a Retraction Is Recorded

1. The submission JSON remains in place; maintainers add:
   ```json
   "triage": {
     "status": "retracted",
     "label": "Retracted",
     "reason": "<neutral, factual explanation>",
     "source": "<PR, audit section, or issue URL>"
   }
   ```
2. On the evidence ladder (`tools/submission_lib.py`), `triage.status = "retracted"`
   maps to `claimed_unverified` (removed from `machine_checked_solution` and
   ineligible for `solved` status).
3. A dated, neutral entry is appended to `CORRECTIONS.md`.
4. Contributors are never publicly shamed or named disparagingly in retraction notes.

## Appealing a Retraction or Triage Label

Anyone may open a pull request or issue citing the submission path, concrete
evidence (e.g., an independent statement review or corrected proof), and a
proposed status update.
