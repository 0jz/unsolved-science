"""GEO-10011 spec audit: lint the catalog entry for checkable content."""
import json, re
d = json.load(open("web/data/shards/physical-sciences.json"))
def find(o):
    if isinstance(o, dict):
        if o.get("id") == "GEO-10011": return o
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
 "questions": s.count("?"),
 "numbers_in_statement": re.findall(r"\d+(?:\.\d+)?\s*\w*", s),
 "units_for_rheology_given": bool(re.search(r"Pa|viscosity|GPa|K\b", s)),
 "acceptance_threshold_terms": len(re.findall(r"\b(within|at most|at least|error|uncertainty|tolerance|%)\b", s, re.I)),
 "polar_drift_defined": "true polar wander" in s.lower(),
 "tier": e["verification"]["tier"], "adapter": e["verification"]["adapter"],
}
print(json.dumps(res, indent=1))
