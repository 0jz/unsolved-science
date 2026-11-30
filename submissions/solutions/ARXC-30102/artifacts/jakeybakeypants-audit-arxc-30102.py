"""ARXC-30102 spec audit: lint the catalog entry for checkable content."""
import json, re
d = json.load(open("web/data/shards/formal-sciences.json"))
def find(o):
    if isinstance(o, dict):
        if o.get("id") == "ARXC-30102": return o
        for v in o.values():
            r = find(v)
            if r: return r
    elif isinstance(o, list):
        for v in o:
            r = find(v)
            if r: return r
e = find(d); s = e["statement"]
res = {
 "statement_words": len(s.split()),
 "digits_in_statement": len(re.findall(r"\d", s)),
 "question_marks": s.count("?"),
 "truncated_with_ellipsis": s.rstrip().endswith("..."),
 "claims_with_quantifier_or_bound": len(re.findall(r"\b(all|every|exists|at most|at least|bound|theorem|prove)\b", s, re.I)),
 "adapter": e["verification"]["adapter"],
 "title_says_survey": "Survey" in e["title"],
}
print(json.dumps(res, indent=1))
