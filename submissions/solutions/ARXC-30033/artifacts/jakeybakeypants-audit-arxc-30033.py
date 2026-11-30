"""ARXC-30033 spec audit: lint the catalog entry for checkable content."""
import json, re
d = json.load(open("web/data/shards/formal-sciences.json"))
def find(o):
    if isinstance(o, dict):
        if o.get("id") == "ARXC-30033": return o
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
 "truncated_with_ellipsis": s.rstrip().endswith("..."),
 "quantifier_or_bound_terms": len(re.findall(r"\b(all|every|exists|at most|at least|bound|theorem|prove|metric|benchmark)\b", s, re.I)),
 "undefined_terms_present": [t for t in ("forget","suppress","safety","alignment") if t in s.lower()],
 "adapter": e["verification"]["adapter"],
}
print(json.dumps(res, indent=1))
