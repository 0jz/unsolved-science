#!/usr/bin/env python3
"""Zero-dependency spec-audit verification script for ARXC-30057.

Checks:
1. Local catalog metadata in web/data/shards/formal-sciences.json and missing verifier repo.
2. Live arXiv metadata and HTML section outline for arXiv:2111.06721v2 (Grimbly, Shock & Pretorius, 2021).
3. Exact rational (fractions.Fraction) algorithmic loophole demonstrations for Causal MARL:
   - Confounded Observational Policy vs. Interventional MACM (do-calculus, Sec 2-4):
     Simpson's reversal under latent shared confounder U between Dec-POMDP agents.
   - Observational Correlation vs. Structural Policy Transfer under Shift (Sec 4):
     Exact expected return gap when deploying observationally selected policies after
     partner/context shift vs. causal MACM interventional policies.
"""

from __future__ import annotations

import html
import json
import re
import urllib.request
from fractions import Fraction
from pathlib import Path

ARXIV_ABS_URL = "https://arxiv.org/abs/2111.06721v2"
ARXIV_HTML_URL = "https://arxiv.org/html/2111.06721v2"
USER_AGENT = "unsolved-science-spec-audit/1.0 (+https://github.com/Okidoki9903/unsolved-science)"


def fetch_text(url: str, timeout: int = 20) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8", errors="replace")


def parse_arxiv_metadata() -> dict:
    abs_html = fetch_text(ARXIV_ABS_URL)
    title_match = re.search(r'<meta name="citation_title" content="([^"]+)"', abs_html)
    authors = re.findall(r'<meta name="citation_author" content="([^"]+)"', abs_html)
    date_match = re.search(r'<meta name="citation_date" content="([^"]+)"', abs_html)
    subj_match = re.search(
        r'<td class="tablecell subjects">(.*?)</td>', abs_html, flags=re.S
    )
    abstract_match = re.search(
        r'<blockquote class="abstract mathjax">(.*?)</blockquote>', abs_html, flags=re.S
    )

    subjects_clean = (
        re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", subj_match.group(1))).strip()
        if subj_match
        else ""
    )
    abstract_clean = (
        re.sub(
            r"\s+",
            " ",
            re.sub(r"<[^>]+>", "", html.unescape(abstract_match.group(1))),
        )
        .replace("Abstract:", "", 1)
        .strip()
        if abstract_match
        else ""
    )

    html_body = fetch_text(ARXIV_HTML_URL)
    raw_headings = re.findall(r"<h([1-4])[^>]*>(.*?)</h\1>", html_body, flags=re.S)
    headings = [
        re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", html.unescape(text))).strip()
        for _, text in raw_headings
    ]
    headings = [h for h in headings if h]
    numbered_sections = [h for h in headings if re.match(r"^\d+(\.\d+)*\s+", h)]

    return {
        "arxiv_id": "2111.06721v2",
        "title": html.unescape(title_match.group(1)) if title_match else "",
        "author_count": len(authors),
        "authors": authors,
        "citation_date": date_match.group(1) if date_match else "",
        "subjects": subjects_clean,
        "abstract_chars": len(abstract_clean),
        "html_heading_count": len(headings),
        "numbered_section_count": len(numbered_sections),
        "numbered_sections": numbered_sections,
    }


def inspect_catalog(repo_root: Path) -> dict:
    shard_path = repo_root / "web" / "data" / "shards" / "formal-sciences.json"
    with shard_path.open("r", encoding="utf-8") as f:
        data = json.load(f)
    items = data.get("problems", data) if isinstance(data, dict) else data
    entry = next(item for item in items if item.get("id") == "ARXC-30057")
    verifier_rel = entry["verification"]["verifier_repo"]
    return {
        "problem_id": entry["id"],
        "catalog_field": entry["field"],
        "catalog_subfield": entry["subfield"],
        "scinet_subfield_id": entry["scinet_subfield_id"],
        "statement_chars": len(entry["statement"]),
        "statement_truncated_ellipsis": entry["statement"].endswith("..."),
        "verification_tier": entry["verification"]["tier"],
        "verification_adapter": entry["verification"]["adapter"],
        "verifier_repo": verifier_rel,
        "verifier_repo_exists": (repo_root / verifier_rel).exists(),
    }


def analyze_causal_marl_loopholes() -> dict:
    """Exact rational analysis of two Multi-Agent Causal Model (MACM) loopholes."""
    # Latent shared environment confounder U in {0, 1}, P(U=1) = 1/2
    p_u = {0: Fraction(1, 2), 1: Fraction(1, 2)}

    # Logged Dec-POMDP behavior policies coupled through unobserved state U:
    # P(a_i = 1 | U = 1) = 4/5, P(a_i = 1 | U = 0) = 1/5 for i in {1, 2}
    pi1 = {0: Fraction(1, 5), 1: Fraction(4, 5)}
    pi2 = {0: Fraction(1, 5), 1: Fraction(4, 5)}

    def p_a1(a1: int, u: int) -> Fraction:
        return pi1[u] if a1 == 1 else (1 - pi1[u])

    def p_a2(a2: int, u: int) -> Fraction:
        return pi2[u] if a2 == 1 else (1 - pi2[u])

    # Structural reward mechanism: R(U, a1, a2) = 4*U - a1 + 2*a2
    # Note: Agent 1 taking a1=1 STRICTLY reduces reward by -1 in every world (U, a2).
    def reward(u: int, a1: int, a2: int) -> Fraction:
        return Fraction(4 * u - a1 + 2 * a2)

    # 1. Naive observational Q_obs(a1) = E[R | a1]
    q_obs = {}
    for a1 in (0, 1):
        denom = Fraction(0)
        num = Fraction(0)
        for u in (0, 1):
            for a2 in (0, 1):
                joint = p_u[u] * p_a1(a1, u) * p_a2(a2, u)
                denom += joint
                num += joint * reward(u, a1, a2)
        q_obs[a1] = num / denom

    # 2. True interventional E[R | do(a1)] via back-door adjustment over U (MACM)
    q_do = {}
    for a1 in (0, 1):
        total = Fraction(0)
        for u in (0, 1):
            for a2 in (0, 1):
                total += p_u[u] * p_a2(a2, u) * reward(u, a1, a2)
        q_do[a1] = total

    obs_diff = q_obs[1] - q_obs[0]  # spurious positive correlation > 0
    causal_ate = q_do[1] - q_do[0]  # true negative causal effect = -1

    # 3. Counterfactual credit assignment discrepancy (MACM difference reward):
    # At (u=1, a1=1, a2=0), true counterfactual contribution of a1=1 relative to baseline a1=0
    # is R(1, 1, 0) - R(1, 0, 0) = -1, whereas comparing global observed Q_obs(1) vs baseline
    # global mean E[R] assigns positive credit!
    mean_r = sum(
        p_u[u] * p_a1(a1, u) * p_a2(a2, u) * reward(u, a1, a2)
        for u in (0, 1)
        for a1 in (0, 1)
        for a2 in (0, 1)
    )
    counterfactual_diff_a1_1 = reward(1, 1, 0) - reward(1, 0, 0)

    # 4. Out-of-distribution policy transfer regret when confounder prior shifts to P'(U=1)=1/5
    # and Agent 2 acts independently (breaking the training correlation).
    p_u_shift = {0: Fraction(4, 5), 1: Fraction(1, 5)}
    ret_obs_policy_shift = sum(
        p_u_shift[u] * p_a2(a2, u) * reward(u, 1, a2)
        for u in (0, 1)
        for a2 in (0, 1)
    )
    ret_causal_policy_shift = sum(
        p_u_shift[u] * p_a2(a2, u) * reward(u, 0, a2)
        for u in (0, 1)
        for a2 in (0, 1)
    )

    return {
        "q_obs_a1_0": str(q_obs[0]),
        "q_obs_a1_0_float": float(q_obs[0]),
        "q_obs_a1_1": str(q_obs[1]),
        "q_obs_a1_1_float": float(q_obs[1]),
        "observational_bias_a1_1_minus_0": str(obs_diff),
        "observational_bias_float": float(obs_diff),
        "q_do_a1_0": str(q_do[0]),
        "q_do_a1_1": str(q_do[1]),
        "true_interventional_ate": str(causal_ate),
        "simpsons_sign_reversal": bool(obs_diff > 0 and causal_ate < 0),
        "per_step_interventional_regret": str(q_do[0] - q_do[1]),
        "baseline_mean_reward": str(mean_r),
        "counterfactual_credit_a1_1_vs_0": str(counterfactual_diff_a1_1),
        "shifted_return_obs_policy_a1_1": str(ret_obs_policy_shift),
        "shifted_return_causal_policy_a1_0": str(ret_causal_policy_shift),
        "shifted_regret": str(ret_causal_policy_shift - ret_obs_policy_shift),
    }


def main() -> None:
    repo_root = Path(__file__).resolve().parents[4]
    report = {
        "catalog_audit": inspect_catalog(repo_root),
        "arxiv_live_audit": parse_arxiv_metadata(),
        "loophole_causal_marl": analyze_causal_marl_loopholes(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
