"""Compare presence in PubMed's serial list with current MEDLINE status."""
import hashlib
import json
import re
import time
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

LIST = "https://ftp.ncbi.nlm.nih.gov/pubmed/J_Medline.txt"
EUTILS = "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/"
BANDS = {"lower_JrId": (1, 14999), "middle_JrId": (15000, 39999), "higher_JrId": (40000, 99999)}
SAMPLE = 40
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-soc-20478.json")


def read(url):
    request = Request(url, headers={"User-Agent": "UnsolvedScience/1.0 (public research replication)"})
    with urlopen(request, timeout=50) as response:
        return response.read()


def api(method, **params):
    time.sleep(0.4)  # Stay below the unkeyed E-utilities request limit.
    url = EUTILS + method + "?" + urlencode({"db": "nlmcatalog", "retmode": "json", **params})
    result = json.loads(read(url))
    if "error" in result or "errorlist" in result.get("esearchresult", {}):
        raise ValueError(f"NLM Catalog query failed: {method}")
    return result


def list_records(raw):
    records = {}
    for entry in re.split(r"(?m)^-+\s*$", raw.decode("utf-8-sig")):
        fields = dict(line.split(": ", 1) for line in entry.splitlines() if ": " in line)
        if not fields.get("NlmId") or not fields.get("JrId"):
            continue
        nlm_id, jr_id = fields["NlmId"].strip(), int(fields["JrId"])
        if not nlm_id.isalnum() or nlm_id in records:
            raise ValueError(f"Invalid or duplicate NLM serial identifier: {nlm_id}")
        records[nlm_id] = jr_id
    if not records:
        raise ValueError("No records in the PubMed journal file")
    return records


def sample(records, first, last):
    eligible = [id_ for id_, jrid in records.items() if first <= jrid <= last]
    order = sorted(eligible, key=lambda id_: hashlib.sha256(f"SOC-20478-B1|{id_}".encode()).digest())
    if len(order) < SAMPLE:
        raise ValueError(f"Insufficient eligible serials in JrId band {first}:{last}")
    return order[:SAMPLE], len(order)


def catalog_states(nlm_ids):
    term = "(" + " OR ".join(f'"{id_}"[NLM Unique ID]' for id_ in nlm_ids) + ")"
    search = api("esearch.fcgi", term=term, retmax=len(nlm_ids) * 2)["esearchresult"]
    uids = search["idlist"]
    if not uids or int(search["count"]) != len(uids):
        raise ValueError("Missing or truncated NLM search results")
    result = api("esummary.fcgi", id=",".join(uids))["result"]
    states = {}
    for uid in result["uids"]:
        row = result[uid]
        key, status = row["nlmuniqueid"], row["currentindexingstatus"]
        if key not in nlm_ids or key in states:
            raise ValueError(f"Unexpected NLM Catalog summary identifier: {key}")
        if status not in {"Y", "N", ""}:
            raise ValueError(f"Unknown current indexing status: {status}")
        states[key] = {"Y": "confirmed_current", "N": "not_current", "": "unresolved"}[status]
    return [[id_, states.get(id_, "unresolved")] for id_ in nlm_ids]


def main():
    raw = read(LIST)
    records = list_records(raw)
    measures, panels = {}, {}
    for name, (first, last) in BANDS.items():
        ids, eligible = sample(records, first, last)
        statuses = catalog_states(ids)
        current = sum(status == "confirmed_current" for _, status in statuses)
        not_current = sum(status == "not_current" for _, status in statuses)
        unresolved = SAMPLE - current - not_current
        measures[name] = {
            "journal_list_records_in_band": eligible,
            "sample": SAMPLE,
            "confirmed_current_medline": current,
            "explicitly_not_current_medline": not_current,
            "unresolved_current_status": unresolved,
            "list_membership_only_false_current_claims": not_current,
            "list_membership_only_unsupported_current_claims": not_current + unresolved,
        }
        panels[name] = statuses
    report = {
        "problem_id": "SOC-20478",
        "sources": {"PubMed_journal_list": LIST, "NLM_catalog_api": EUTILS},
        "sampling": "40 lowest SHA-256(SOC-20478-B1|NlmId) within each fixed JrId band.",
        "JrId_bands": BANDS,
        "key_numbers": measures,
        "sampled_serial_statuses": panels,
        "sample_sha256": hashlib.sha256(
            json.dumps(panels, separators=(",", ":")).encode()
        ).hexdigest(),
    }
    OUTPUT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(OUTPUT)


if __name__ == "__main__":
    main()
