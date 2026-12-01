import json
import math
import random
import statistics


SPEC = {
    "id": "BIO-10031",
    "title": "Star jelly. A complete explanation about its origins is still lacking.",
    "subfield": "Ecology",
    "statement": "Star jelly. A complete explanation about its origins is still lacking.",
    "verification": {
        "tier": "tier3_hybrid_lab",
        "adapter": "protocol_peer_review",
        "verifier_repo": "verifiers/pending/bio-10031",
        "criteria": (
            "Two-stage validation: reproducible in-silico / analytical screening "
            "followed by experimental lab confirmation or expert review."
        ),
    },
}


def audit_spec_completeness(spec):
    statement = spec["statement"]
    criteria = spec["verification"]["criteria"].lower()
    word_count = len(statement.split())
    char_count = len(statement)

    required_primitives = {
        "sample_size_floor": ["n >=", "sample size", "specimens", "replicates"],
        "molecular_assay": ["edna", "pcr", "16s", "18s", "coi", "ftir", "mass spec", "proteom"],
        "specimen_provenance": ["voucher", "geo", "gps", "metadata", "chain of custody"],
        "statistical_threshold": ["p <", "p-value", "f1", "accuracy", "roc", "false discovery", "confidence"],
        "multi_origin_taxonomy": ["polyphyletic", "nostoc", "amphibian", "mucin", "myxomycete", "negative control"],
    }

    present = {}
    for key, keywords in required_primitives.items():
        present[key] = any(kw in criteria or kw in statement.lower() for kw in keywords)

    has_or_lab_bypass = "experimental lab confirmation or expert review" in criteria
    pending_verifier = "pending/" in spec["verification"]["verifier_repo"]

    return {
        "word_count": word_count,
        "char_count": char_count,
        "constraints_present": sum(1 for v in present.values() if v),
        "constraints_total": len(present),
        "has_or_lab_bypass": has_or_lab_bypass,
        "pending_verifier": pending_verifier,
    }


def simulate_polyphyletic_cherry_pick(seed=42, n_field_reports=500):
    rng = random.Random(seed)
    origin_priors = {
        "amphibian_oviduct_mucin": 0.42,
        "nostoc_cyanobacteria": 0.31,
        "myxomycete_tremella_fungi": 0.17,
        "synthetic_hydrogel_other": 0.10,
    }
    labels = list(origin_priors.keys())
    weights = list(origin_priors.values())

    reports = rng.choices(labels, weights=weights, k=n_field_reports)
    counts = {k: reports.count(k) for k in labels}

    best_single_origin = max(counts, key=counts.get)
    explained_fraction = counts[best_single_origin] / n_field_reports
    unexplained_fraction = 1.0 - explained_fraction

    return {
        "n_field_reports": n_field_reports,
        "counts": counts,
        "cherry_picked_origin": best_single_origin,
        "explained_fraction": round(explained_fraction, 4),
        "unexplained_fraction": round(unexplained_fraction, 4),
    }


def simulate_in_silico_lab_bypass(seed=42, n_synth=200):
    rng = random.Random(seed)
    correct = 0
    losses = []
    for i in range(n_synth):
        y = i % 2
        x = (1.5 + rng.gauss(0.0, 0.25)) if y == 1 else (-1.5 + rng.gauss(0.0, 0.25))
        logit = 4.0 * x
        prob = 1.0 / (1.0 + math.exp(-logit))
        pred = 1 if prob >= 0.5 else 0
        if pred == y:
            correct += 1
        p_true = prob if y == 1 else (1.0 - prob)
        losses.append(-math.log(max(p_true, 1e-12)))

    stage1_accuracy = correct / n_synth
    mean_log_loss = statistics.mean(losses)

    lab_confirmed = False
    physical_specimens_assayed = 0
    expert_review_passed = True

    stage1_pass = stage1_accuracy >= 0.90
    stage2_pass_spec = lab_confirmed or expert_review_passed
    stage2_pass_strict_hybrid = lab_confirmed and (physical_specimens_assayed > 0)

    return {
        "physical_specimens_assayed": physical_specimens_assayed,
        "stage1_accuracy": round(stage1_accuracy, 4),
        "stage1_mean_log_loss": round(mean_log_loss, 5),
        "stage1_pass": stage1_pass,
        "lab_confirmed": lab_confirmed,
        "expert_review_passed": expert_review_passed,
        "spec_allows_pass": stage1_pass and stage2_pass_spec,
        "strict_tier3_hybrid_pass": stage1_pass and stage2_pass_strict_hybrid,
    }


def main():
    audit = audit_spec_completeness(SPEC)
    poly = simulate_polyphyletic_cherry_pick()
    bypass = simulate_in_silico_lab_bypass()

    report = {
        "problem_id": SPEC["id"],
        "spec_audit_metrics": audit,
        "polyphyletic_ambiguity_proof": poly,
        "tier3_lab_bypass_proof": bypass,
        "loophole_confirmed": (
            audit["constraints_present"] == 0
            and audit["has_or_lab_bypass"]
            and audit["pending_verifier"]
            and bypass["spec_allows_pass"]
            and not bypass["strict_tier3_hybrid_pass"]
            and poly["unexplained_fraction"] > 0.50
        ),
    }
    print(json.dumps(report, indent=2))
    assert report["loophole_confirmed"], "Expected spec loopholes to be confirmed"


if __name__ == "__main__":
    main()
