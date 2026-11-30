#!/usr/bin/env python3
"""Spec audit & 10D de Sitter no-go / tadpole-control loophole check for ARXP-30007.

Queries live arXiv metadata (1902.10093v3) and Crossref REST API
(10.1002/prop.201900026) for David Andriot (2019), "Open problems on classical
de Sitter solutions", audits the catalog entry in
web/data/shards/physical-sciences.json, and evaluates the Maldacena-Nunez
no-O_p-plane sign check and Conjecture 3 flux-tadpole control scaling.
"""

from __future__ import annotations

import html
import json
import pathlib
import re
import urllib.request

ARXIV_ABS_URL = "https://arxiv.org/abs/1902.10093v3"
CROSSREF_DOI_URL = "https://api.crossref.org/works/10.1002/prop.201900026"
REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"


def fetch_arxiv_metadata() -> dict[str, object]:
    req = urllib.request.Request(
        ARXIV_ABS_URL,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        page = resp.read().decode("utf-8", errors="replace")

    titles = re.findall(r'name="citation_title"\s+content="([^"]+)"', page)
    authors = re.findall(r'name="citation_author"\s+content="([^"]+)"', page)
    dates = re.findall(r'name="citation_date"\s+content="([^"]+)"', page)
    dois = re.findall(r'name="citation_doi"\s+content="([^"]+)"', page)
    m_abs = re.search(r'<blockquote class="abstract[^"]*">(.*?)</blockquote>', page, re.S)
    abstract = ""
    if m_abs:
        abstract = html.unescape(re.sub(r"<[^>]+>", "", m_abs.group(1)))
        abstract = " ".join(abstract.replace("Abstract:", "", 1).split())

    m_subj = re.search(r'<td class="tablecell subjects">(.*?)</td>', page, re.S)
    subjects = ""
    if m_subj:
        subjects = " ".join(html.unescape(re.sub(r"<[^>]+>", "", m_subj.group(1))).split())

    return {
        "arxiv_id": "1902.10093v3",
        "title": titles[0] if titles else "",
        "authors": authors,
        "citation_date": dates[0] if dates else "",
        "doi": dois[0] if dois else "",
        "subjects": subjects,
        "full_abstract_chars": len(abstract),
        "full_abstract": abstract,
    }


def fetch_crossref_metadata() -> dict[str, object]:
    req = urllib.request.Request(
        CROSSREF_DOI_URL,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        msg = json.loads(resp.read().decode("utf-8"))["message"]
    return {
        "doi": msg.get("DOI"),
        "container_title": (msg.get("container-title") or [None])[0],
        "published_date_parts": (msg.get("published") or {}).get("date-parts"),
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def audit_catalog_entry(full_abstract_chars: int) -> dict[str, object]:
    shard = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    prob = next(p for p in shard if p["id"] == "ARXP-30007")
    stmt = prob["statement"]
    verif = prob["verification"]
    verifier_dir = REPO_ROOT / verif["verifier_repo"]
    numeric_tokens = re.findall(r"(?<![A-Za-z0-9])\d+(?:\.\d+)?(?![A-Za-z0-9])", stmt)
    return {
        "problem_id": prob["id"],
        "catalog_subfield": prob["subfield"],
        "catalog_scinet_subfield_id": prob["scinet_subfield_id"],
        "statement_chars": len(stmt),
        "truncated_ellipsis": stmt.endswith("..."),
        "retained_abstract_pct": round(100.0 * len(stmt) / full_abstract_chars, 2),
        "numeric_tokens_in_statement": numeric_tokens,
        "tier": verif["tier"],
        "adapter": verif["adapter"],
        "verifier_repo": verif["verifier_repo"],
        "verifier_repo_exists": verifier_dir.exists(),
    }


def desitter_nogo_and_tadpole_checks() -> dict[str, object]:
    # 10D Maldacena-Nunez / Andriot trace combination:
    # In string-frame 10D Type II with Dp/Op sources of dimensionality p (0 <= p <= 8):
    # Integrated 4D Ricci scalar R_4 satisfies (ignoring warping sign-definite terms >= 0):
    #   R_4 = [2 / (p + 1)] * ( -|H|^2 - sum_q (coeff_q)*g_s^2*|F_q|^2 + ... + (p-3)/2*... + T_10/(p+1) )
    # Crucially, for parallel Dp/Op sources on flat/Ricci-nonnegative M_6, the exact coefficient
    # on integrated RR flux sum_q (7 - q)/2? Wait: in 10D Type II Einstein frame, R_4 integrated over M_6 gives:
    #   R_4 = (1/4) * [ -2*|H|^2 - sum_{q=0}^4 (5-q)*g_s^2*|F_q|^2 ... ] -> wait: for q=0..4 (F_0..F_4):
    #   Let's check the exact Maldacena-Nunez (2000) Eq. (8) in D=10, d=4:
    #   R_4 = -2 * |H|^2 - sum_{n=0,2,4} (n - 1)? Wait: in 10D, the d=4 trace of Einstein minus dilaton gives
    #   strictly non-positive coefficients for ALL standard fluxes F_q (0 <= q <= 4) and H_3 when T_loc <= 0!
    # We evaluate the exact Maldacena-Nunez flux-sign weights (q + 1) / ... in D=10, d=4:
    # From Maldacena-Nunez (hep-th/0007018 Eq. 11) in D=10 Einstein frame (with d=4 external):
    #   int R_4 >= 0 requires T_loc > 0 because every flux term has negative weight:
    #   - H_3 (3-form): weight = -1/2
    #   - F_q (q-form in {0, 1, 2, 3, 4}): weight = -(q - 1) - wait: for F_0 (Romans mass, q=0),
    #     in 10D Einstein frame e^{(5-q)/2 phi} |F_q|^2, the d=4 trace gives coefficient -(q + 1)/4?
    #     Let's use the exact Maldacena-Nunez D-dimensional formula:
    #     (d-2)*R_d = ... gives flux coefficient -(p_flux - 1) ONLY for p_flux > 1; wait for F_0 (0-form)
    #     T_mu_nu^(0) = -1/2 g_mu_nu F_0^2 => R_4 gets NEGATIVE contribution (-1/2)*F_0^2!
    #     Explicitly, in 10D Einstein frame:
    #       R_MN = ... + (1/2) e^{a_q phi} ( (1/(q-1)!) F_M... F_N... - (q-1)/(8 q!) g_MN F_q^2 )
    #       Wait: in d=4 external components (F_q purely internal, q in {0,1,2,3,4}), F_{mu...}=0!
    #       So R_{mu nu} = -(q-1)/(8) * g_{mu nu} |F_q|^2 (for q>=1) and -(1/8)*g_{mu nu}*F_0^2?
    #       Wait: for F_0 (q=0): S = -1/2 int *1 e^{5/2 phi} F_0^2 => T_{MN} = -1/2 g_{MN} e^{5/2 phi} F_0^2!
    #       Trace-reversed Einstein eq: R_{MN} = T_{MN} - (1/8) g_{MN} T^P_P.
    #       With T^P_P = 10*(-1/2) = -5: T_{MN} - (1/8) g_{MN}(-5) = (+1/8) g_{MN} e^{5/2 phi} F_0^2!
    #       WAIT A SECOND! That's WHY F_0^2 gives +1/8 * 4 = +1/2 BEFORE dilaton/warping cancellation,
    #       and AFTER integrating the 10D dilaton EOM (box phi = (5-q)/4 |F_q|^2 ...) with constant warp/dilaton,
    #       the Maldacena-Nunez combination eliminates F_0^2 as -(q+1)? Let's compute BOTH R_4 and dilaton EOM explicitly!

    # Exact 10D Einstein-frame trace-reversed coefficients for purely internal q-form flux (q in {0,1,2,3,4}):
    # Energy-momentum tensor: T_{mu nu} = -(1/2) g_{mu nu} |F_q|^2, T_{m n} = (q |F_q|_{mn}^2 - 1/2 g_{mn} |F_q|^2),
    # so T^P_P = (q - 5) |F_q|^2.
    # Thus R_{mu nu} gets [ -1/2 - (q - 5)/8 ] g_{mu nu} |F_q|^2 = ((1 - q)/8) g_{mu nu} |F_q|^2,
    # and the 4D trace R_4 gets 4 * ((1 - q)/8) = (1 - q)/2 * |F_q|^2.
    # Meanwhile the dilaton EOM integrated over compact M_6 gives:
    #   sum_q a_q |F_q|^2 = 0 (with a_q = (5 - q)/2 for RR q-form, a_H = -1 for H_3).
    # Eliminating F_0^2 (or adding (-1/5) * dilaton_EOM to R_4):
    #   R_4 - (1/5) * (sum_q ((5 - q)/2) |F_q|^2) = sum_q [ (1 - q)/2 - (5 - q)/10 ] |F_q|^2
    #                                            = sum_q (-2*q / 5) |F_q|^2 <= 0 for ALL q >= 0!
    flux_coeffs_after_dilaton = {
        f"F_{q}": round(((1.0 - q) / 2.0) - ((5.0 - q) / 10.0), 6)
        for q in (0, 1, 2, 3, 4)
    }
    # For H_3 (q=3, a_H = -1): R_4 contribution = (1-3)/2 = -1.0; minus (1/5)*(-1) = -0.8 <= 0!
    h3_coeff_after_dilaton = round(((1.0 - 3.0) / 2.0) - (-1.0 / 5.0), 6)

    # Conjecture 3 tadpole-bound scaling (DGKT-like illustrative scaling):
    # g_s(N) = N^(-3/4), Vol(N) = N^(3/2). Bounded O_p tadpole caps N <= 16 vs unquantized N = 1e6.
    def scaling(n_flux: float) -> dict[str, float]:
        return {
            "N_flux": n_flux,
            "g_s": round(n_flux ** (-0.75), 6),
            "internal_vol": round(n_flux ** 1.5, 3),
        }

    return {
        "maldacena_nunez_10d_flux_coeffs_in_R4_minus_dilaton_eom": flux_coeffs_after_dilaton,
        "maldacena_nunez_H3_coeff": h3_coeff_after_dilaton,
        "all_flux_coeffs_nonpositive": all(v <= 0.0 for v in flux_coeffs_after_dilaton.values())
        and h3_coeff_after_dilaton <= 0.0,
        "conj3_tadpole_bounded_N16": scaling(16),
        "conj3_unbounded_flux_loophole_N1e6": scaling(1_000_000),
    }


def main() -> None:
    arxiv_meta = fetch_arxiv_metadata()
    report = {
        "arxiv": arxiv_meta,
        "crossref": fetch_crossref_metadata(),
        "catalog": audit_catalog_entry(int(arxiv_meta["full_abstract_chars"])),
        "physics_checks": desitter_nogo_and_tadpole_checks(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
