"""HLTH-20039 dead end: registration-time ClinicalTrials.gov features vs the HLTH-20039-B1 clinical baseline.

Reproduce (Python 3.10+, numpy, scipy, scikit-learn):
  python hlth20039_temporal_holdout_registry_features.py fetch p3_onc.jsonl   # live snapshot
  python hlth20039_temporal_holdout_registry_features.py run   p3_onc.jsonl   [--terminated-only]
Snapshot used (2026-11-30): 5,394 resolved Phase III (incl. Phase II/III) interventional drug/biological
oncology trials, sha256 of sorted-key JSON lines = 618300de814d8a51bb50b44ef2604f0712c49a5277d25fd73a8d9cf7e45a6497.

Recorded results (seed 20039; test = first submitted 2013-2016, n = 906, prevalence 22.4%):
  baseline (L2 logistic, phase + tumour type + modality + biomarker): PR-AUC 0.2816, Brier 0.1725, ROC-AUC 0.5753
  full (gradient boosting, + 25 registration-time design/sponsor/endpoint/eligibility features,
        selected on the 2011-2012 validation split):                  PR-AUC 0.2966, Brier 0.1798, ROC-AUC 0.6078
  delta PR-AUC +0.015 (bootstrap 95% CI -0.036..+0.063); Brier skill vs baseline -4.2% (-9.2%..+0.5%)
  -> fails the B1 bar (delta PR-AUC >= +0.15 and Brier skill >= +10%).
  Sensitivity, TERMINATED vs COMPLETED only (n_test 864, prevalence 18.6%): delta PR-AUC +0.023
  (-0.023..+0.067), Brier skill -4.7% (-9.5%..+0.1%).
  whyStopped of trials terminated 2013-2016 (n = 170): accrual 39%, sponsor/business/funding 22%,
  efficacy/futility 16%, safety 8%, none given 14%.
"""

import hashlib, json, sys, time, urllib.parse, urllib.request
import json, re, sys
from datetime import date
import numpy as np
from scipy.sparse import hstack, csr_matrix
from sklearn.feature_extraction import DictVectorizer
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.linear_model import LogisticRegression
from sklearn.ensemble import HistGradientBoostingClassifier
from sklearn.metrics import average_precision_score, brier_score_loss, roc_auc_score

SEED = 20039


def fetch(OUT):

    BASE = "https://clinicaltrials.gov/api/v2/studies"
    params = {
        "query.cond": "cancer OR neoplasm OR tumor OR carcinoma OR lymphoma OR leukemia OR myeloma OR sarcoma OR melanoma OR glioma",
        "filter.overallStatus": "COMPLETED,TERMINATED,WITHDRAWN",
        "filter.advanced": "AREA[Phase]PHASE3 AND AREA[StudyType]INTERVENTIONAL AND AREA[InterventionType](DRUG OR BIOLOGICAL)",
        "fields": "protocolSection",
        "pageSize": "1000",
        "format": "json",
    }
    token, n = None, 0
    h = hashlib.sha256()
    with open(OUT, "w") as f:
        while True:
            q = dict(params, **({"pageToken": token} if token else {}))
            url = BASE + "?" + urllib.parse.urlencode(q)
            for attempt in range(5):
                try:
                    with urllib.request.urlopen(url, timeout=120) as r:
                        page = json.load(r)
                    break
                except Exception as e:
                    print("retry", attempt, e, file=sys.stderr)
                    time.sleep(5 * (attempt + 1))
            else:
                sys.exit("fetch failed")
            for s in page["studies"]:
                line = json.dumps(s["protocolSection"], sort_keys=True)
                f.write(line + "\n")
                h.update(line.encode())
                n += 1
            token = page.get("nextPageToken")
            print(n, file=sys.stderr)
            if not token:
                break
    print(json.dumps({"n": n, "sha256": h.hexdigest()}))


def run(DATA, SENS):


    def pdate(s):
        if not s: return None
        p = [int(x) for x in s.split("-")]
        return date(p[0], p[1] if len(p) > 1 else 6, p[2] if len(p) > 2 else 15)

    TUMOR = [("breast", r"breast"), ("lung", r"lung|nsclc|sclc|mesothelioma"),
             ("colorectal", r"colo|rectal|bowel"), ("prostate", r"prostat"),
             ("heme_lymphoma", r"lymphoma|hodgkin"), ("heme_leukemia", r"leuk|myelodysplas|mds\b"),
             ("heme_myeloma", r"myeloma"), ("gastroesoph", r"gastr|stomach|esophag|oesophag"),
             ("pancreas", r"pancrea"), ("gyn", r"ovar|cervi|endometri|uter|fallopian|peritoneal"),
             ("head_neck", r"head and neck|nasophar|oropha|laryn|oral|thyroid"),
             ("melanoma_skin", r"melanoma|skin|merkel|basal cell"), ("brain", r"glio|brain|astrocyt|medullo"),
             ("gu", r"renal|kidney|bladder|urothel|testic|germ cell"), ("liver_biliary", r"hepato|liver|biliar|cholangio"),
             ("sarcoma", r"sarcoma|gist|stromal"), ("supportive", r"nausea|vomit|mucositis|neutropenia|anemia|pain|fatigue|cachexia")]
    BIOMARKER = r"her2|her-2|erbb2|egfr|alk\b|ros1|kras|braf|pd-l1|pdl1|brca|hormone receptor|estrogen receptor|er-positive|er positive|\bmutation|mutant|amplif|express|positive|biomarker|fusion|translocation|bcr-abl|flt3|idh"
    CLASSES = [("mab", r"mab\b|antibody"), ("nib", r"nib\b|inhibitor"), ("immuno", r"vaccine|interferon|interleukin|car-t|pembro|nivol|ipilim|atezol|durval"),
               ("hormone", r"tamox|letroz|anastroz|exemest|fulvest|leupro|goserel|bicalut|enzalut|abirater|degarel"),
               ("cytotoxic", r"platin|taxel|rubicin|cyclophos|fluorouracil|5-fu|capecit|gemcit|irinot|etopos|vincr|vinorel|pemetrex|methotrex|cytarab|temozol|oxali|docet|paclit"),
               ("supportive_agent", r"antiemet|ondansetron|filgrastim|pegfilgr|epoetin|darbepo|zoledron|denosum|dexameth")]

    def rec(d):
        s, idn, des = d["statusModule"], d["identificationModule"], d.get("designModule", {})
        sub, start, comp = pdate(s.get("studyFirstSubmitDate")), pdate(s.get("startDateStruct", {}).get("date")), pdate(s.get("completionDateStruct", {}).get("date") or s.get("primaryCompletionDateStruct", {}).get("date"))
        st = s["overallStatus"]
        if SENS and st == "WITHDRAWN": return None
        if not sub or (start and (sub - start).days > 365) or (comp and comp < sub): return None
        conds = " ".join(d.get("conditionsModule", {}).get("conditions", [])).lower()
        ints = d.get("armsInterventionsModule", {}).get("interventions", [])
        arms = d.get("armsInterventionsModule", {}).get("armGroups", [])
        iname = " ".join((i.get("name", "") + " " + " ".join(i.get("otherNames", []))) for i in ints).lower()
        itypes = {i.get("type", "") for i in ints}
        elig = d.get("eligibilityModule", {})
        etext = (elig.get("eligibilityCriteria") or "").lower()
        title = (idn.get("briefTitle") or "").lower()
        outm = d.get("outcomesModule", {})
        prim = " ".join(o.get("measure", "") for o in outm.get("primaryOutcomes", [])).lower()
        di = des.get("designInfo", {})
        sp = d.get("sponsorCollaboratorsModule", {})
        base = {"phase": "+".join(des.get("phases", [])),
                "bio": int(bool(re.search(BIOMARKER, etext + " " + title + " " + conds)))}
        tum = [k for k, r in TUMOR if re.search(r, conds + " " + title)] or ["other"]
        for t in tum: base["tumor=" + t] = 1
        for t in itypes: base["itype=" + t] = 1
        for k, r in CLASSES:
            if re.search(r, iname): base["class=" + k] = 1
        full = dict(base)
        def mins(a):
            m = re.match(r"(\d+)\s*(year|month|week|day)", a or "")
            return 0 if not m else int(m.group(1)) * {"year": 1, "month": 1 / 12, "week": 1 / 52, "day": 1 / 365}[m.group(2)]
        full.update({
            "sponsor=" + sp.get("leadSponsor", {}).get("class", "NA"): 1,
            "n_collab": min(len(sp.get("collaborators", [])), 5),
            "n_arms": min(len(arms), 6), "n_int": min(len(ints), 8), "n_cond": min(len(d.get("conditionsModule", {}).get("conditions", [])), 6),
            "alloc=" + di.get("allocation", "NA"): 1, "mask=" + di.get("maskingInfo", {}).get("masking", "NA"): 1,
            "purpose=" + di.get("primaryPurpose", "NA"): 1, "model=" + di.get("interventionModel", "NA"): 1,
            "placebo": int("placebo" in iname or any(a.get("type") == "PLACEBO_COMPARATOR" for a in arms)),
            "active_comp": int(any(a.get("type") == "ACTIVE_COMPARATOR" for a in arms)),
            "dmc=" + str(d.get("oversightModule", {}).get("oversightHasDmc", "NA")): 1,
            "n_prim": min(len(outm.get("primaryOutcomes", [])), 5), "n_sec": min(len(outm.get("secondaryOutcomes", [])), 20),
            "ep_os": int(bool(re.search(r"overall survival|\bos\b", prim))), "ep_pfs": int(bool(re.search(r"progression|\bpfs\b|event-free|disease-free|\bdfs\b|recurrence", prim))),
            "ep_resp": int(bool(re.search(r"response|remission", prim))), "ep_tox": int(bool(re.search(r"toxic|adverse|safety|tolerab", prim))),
            "ep_qol": int(bool(re.search(r"quality of life|qol|symptom", prim))),
            "elig_len": np.log1p(len(etext)), "min_age": mins(elig.get("minimumAge")), "max_age": min(mins(elig.get("maximumAge")) or 120, 120),
            "sex=" + elig.get("sex", "NA"): 1, "acronym": int(bool(idn.get("acronym"))),
            "radiation": int("RADIATION" in itypes), "surgery": int("PROCEDURE" in itypes),
        })
        text = title + " " + conds + " " + iname
        return {"y": int(st != "COMPLETED"), "sub": sub, "base": base, "full": full, "text": text, "nct": idn["nctId"]}

    rows = [r for r in (rec(json.loads(l)) for l in open(DATA)) if r]
    def split(a, b): return [r for r in rows if date(a, 1, 1) <= r["sub"] <= date(b, 12, 31)]
    tr, va, te = split(2005, 2010), split(2011, 2012), split(2013, 2016)
    print(json.dumps({"n_train": len(tr), "n_val": len(va), "n_test": len(te),
                      "prev_train": round(np.mean([r["y"] for r in tr]), 4), "prev_val": round(np.mean([r["y"] for r in va]), 4),
                      "prev_test": round(np.mean([r["y"] for r in te]), 4)}))

    def fit_predict(kind, model, train, test, C=1.0):
        dv = DictVectorizer()
        Xtr = dv.fit_transform([r[kind] for r in train]); Xte = dv.transform([r[kind] for r in test])
        if model == "lr_text":
            tv = TfidfVectorizer(ngram_range=(1, 2), min_df=3, sublinear_tf=True)
            Xtr = hstack([Xtr, tv.fit_transform([r["text"] for r in train])]).tocsr(); Xte = hstack([Xte, tv.transform([r["text"] for r in test])]).tocsr()
        ytr = np.array([r["y"] for r in train])
        if model == "hgb":
            m = HistGradientBoostingClassifier(max_iter=300, learning_rate=0.05, max_leaf_nodes=15, l2_regularization=1.0, random_state=SEED)
            m.fit(Xtr.toarray(), ytr); return m.predict_proba(Xte.toarray())[:, 1]
        from sklearn.preprocessing import MaxAbsScaler
        sc = MaxAbsScaler(); Xtr = sc.fit_transform(Xtr); Xte = sc.transform(Xte)
        m = LogisticRegression(C=C, max_iter=5000, random_state=SEED); m.fit(Xtr, ytr)
        return m.predict_proba(Xte)[:, 1]

    yva = np.array([r["y"] for r in va])
    # model selection on validation only
    cands = {"base": [("base", "lr", C) for C in (0.1, 0.3, 1.0, 3.0)],
             "full": [("full", "lr", C) for C in (0.1, 0.3, 1.0, 3.0)] + [("full", "lr_text", C) for C in (0.1, 0.3, 1.0)] + [("full", "hgb", None)]}
    best = {}
    for g, cs in cands.items():
        scores = []
        for kind, model, C in cs:
            p = fit_predict(kind, model, tr, va, C or 1.0)
            scores.append((average_precision_score(yva, p), kind, model, C))
            print(json.dumps({"val": g, "model": model, "C": C, "pr_auc": round(scores[-1][0], 4), "roc_auc": round(roc_auc_score(yva, p), 4)}))
        best[g] = max(scores)
    print(json.dumps({"selected": {g: b[1:] for g, b in best.items()}}))

    # single test evaluation after refit on train+validation
    trva = tr + va
    yte = np.array([r["y"] for r in te])
    pb = fit_predict(*best["base"][1:3], trva, te, best["base"][3] or 1.0)
    pf = fit_predict(*best["full"][1:3], trva, te, best["full"][3] or 1.0)
    def metrics(p): return average_precision_score(yte, p), brier_score_loss(yte, p), roc_auc_score(yte, p)
    mb, mf = metrics(pb), metrics(pf)
    rng = np.random.default_rng(SEED)
    d_pr, bss = [], []
    for _ in range(2000):
        i = rng.integers(0, len(yte), len(yte))
        if yte[i].min() == yte[i].max(): continue
        d_pr.append(average_precision_score(yte[i], pf[i]) - average_precision_score(yte[i], pb[i]))
        bss.append(1 - brier_score_loss(yte[i], pf[i]) / brier_score_loss(yte[i], pb[i]))
    ci = lambda a: [round(float(np.percentile(a, 2.5)), 4), round(float(np.percentile(a, 97.5)), 4)]
    res = {"test_prevalence": round(float(yte.mean()), 4),
           "baseline": {"pr_auc": round(mb[0], 4), "brier": round(mb[1], 4), "roc_auc": round(mb[2], 4)},
           "full": {"pr_auc": round(mf[0], 4), "brier": round(mf[1], 4), "roc_auc": round(mf[2], 4)},
           "delta_pr_auc": round(mf[0] - mb[0], 4), "delta_pr_auc_ci95": ci(d_pr),
           "brier_skill_vs_baseline": round(1 - mf[1] / mb[1], 4), "bss_ci95": ci(bss),
           "pass": bool(mf[0] - mb[0] >= 0.15 and 1 - mf[1] / mb[1] >= 0.10)}
    print(json.dumps(res))


if __name__ == "__main__":
    if sys.argv[1] == "fetch":
        fetch(sys.argv[2])
    else:
        run(sys.argv[2], "--terminated-only" in sys.argv)
