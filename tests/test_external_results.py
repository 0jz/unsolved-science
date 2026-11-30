"""web/data/external_results.json: external Lean results annotated on catalog problems.

These entries are prior-art annotations. They never count as Unsolved verifications, never carry
credit, and never flip a catalog problem to solved on their own.
"""
import glob
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
STATUSES = {"external_verified_full_statement", "external_conditional_partial", "external_partial",
            "external_partial_known_case"}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

entries = json.loads((ROOT / "web/data/external_results.json").read_text(encoding="utf-8"))
catalog = {}
for f in glob.glob(str(ROOT / "web/data/shards/*.json")):
    for p in json.loads(pathlib.Path(f).read_text(encoding="utf-8")):
        catalog[p["id"]] = p

errors = []
ids = [e["id"] for e in entries]
if len(ids) != len(set(ids)):
    errors.append("duplicate ids")
for e in entries:
    tag = e.get("id", "?")
    if e.get("problem_id") not in catalog:
        errors.append(f"{tag}: unknown problem_id {e.get('problem_id')}")
    if not tag.startswith(f"{e.get('problem_id')}.EXT"):
        errors.append(f"{tag}: id must be <problem_id>.EXT<n>")
    if e.get("kind") != "external_lean_result":
        errors.append(f"{tag}: kind must be external_lean_result")
    if e.get("status") not in STATUSES:
        errors.append(f"{tag}: bad status {e.get('status')}")
    if e.get("counts_as_unsolved_verification") is not False:
        errors.append(f"{tag}: must declare counts_as_unsolved_verification: false")
    if not e.get("sources") or not all(u.startswith("https://") for u in e["sources"]):
        errors.append(f"{tag}: sources must be non-empty https URLs")
    for k in ("title", "scope", "independent_checks", "reviewed_on"):
        if not e.get(k):
            errors.append(f"{tag}: missing {k}")
    if e.get("status") == "external_verified_full_statement" and set(e.get("axioms", [])) - STANDARD:
        errors.append(f"{tag}: full-statement entries may only list the standard axioms")

# Problems marked solved by an external result: credited outside, never as platform solves.
by_problem = {e["problem_id"]: e for e in entries}
solved_ext = []
for pid, p in catalog.items():
    r = p.get("resolution")
    if r is None:
        continue
    solved_ext.append(pid)
    if p.get("status") != "solved" or r.get("type") != "external":
        errors.append(f"{pid}: resolution present but status/type is not solved/external")
    if r.get("solved_on_unsolved") is not False or r.get("counts_for_leaderboard") is not False:
        errors.append(f"{pid}: external resolutions must set solved_on_unsolved and counts_for_leaderboard to false")
    for k in ("by", "date", "method", "caveat"):
        if not r.get(k):
            errors.append(f"{pid}: resolution missing {k}")
    if not r.get("certification") or not all(u.startswith("https://") for u in r["certification"]):
        errors.append(f"{pid}: resolution needs https certification links")
    e = by_problem.get(pid)
    if not e or e["id"] != r.get("external_result_id") or e["status"] != "external_verified_full_statement":
        errors.append(f"{pid}: needs a matching external_verified_full_statement entry in external_results.json")
for e in entries:
    if e["status"] == "external_verified_full_statement" and e["problem_id"] not in solved_ext:
        errors.append(f"{e['id']}: full-statement result but problem is not marked solved externally")

# /verified and the leaderboard must not list externally solved problems as platform results.
verified = json.loads((ROOT / "web/data/verified.json").read_text(encoding="utf-8"))
for v in verified.get("entries", []):
    if v.get("problem_id") in solved_ext:
        errors.append(f"verified.json lists {v.get('problem_id')}, which was solved externally")
for pid in solved_ext:
    if list((ROOT / "submissions/solutions" / pid).glob("*.json")):
        errors.append(f"{pid}: has platform solution files although it was solved externally")

if errors:
    print("\n".join(errors))
    sys.exit(1)
print(f"external_results.json OK: {len(entries)} entries, {len(solved_ext)} problems solved externally")
