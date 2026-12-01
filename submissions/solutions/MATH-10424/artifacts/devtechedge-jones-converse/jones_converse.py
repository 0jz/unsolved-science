#!/usr/bin/env python3
"""
jones_converse.py - exact scanner for the converse of Wolstenholme's theorem.

Problem MATH-10424: "Does the converse of Wolstenholme's theorem hold for all
natural numbers?"  The precise statement (usually called Jones' Conjecture) is

    for every integer n >= 5:
        w_n = C(2n-1, n-1) = 1 (mod n^3)   <=>   n is prime.

Wolstenholme (1862) proved the forward direction for primes p >= 5.  The converse
is open.  This script searches for a counterexample exactly: it never uses floating
point, never approximates, and never solves a congruence by trial.

    python jones_converse.py --self-test
    python jones_converse.py --scan 200000
    python jones_converse.py --check 16843
    python jones_converse.py --compare-oeis 200000
    python jones_converse.py --scan-published
    python jones_converse.py --verify-payload payload.json

How the search is made cheap
----------------------------
A composite n can only satisfy w_n = 1 (mod n^3) if it also satisfies w_n = 1
(mod p) for every prime p dividing n, so p must not divide w_n.  Kummer's theorem
counts the p-adic valuation of C(2n-1, n-1) as the number of carries when adding
(n-1) and n in base p.  Write n = p^a * m with p not dividing m.  The low a digits
of n are zero and the low a digits of n-1 are p-1, so they carry nothing, and the
carries come from (m-1) + m alone.  Writing m = sum e_i p^i with e_0 != 0, the
digits of m-1 are (e_0 - 1, e_1, ...).  Digit 0 carries iff 2*e_0 - 1 >= p and
digit i >= 1 carries iff 2*e_i >= p.  So

    v_p(w_n) = 0   <=>   every base-p digit of m is at most (p-1)/2.

That predicate is a cheap exact filter: it removes about 97% of all composites
before any large-integer arithmetic happens.

For the composites that survive, the congruence is then tested one prime power at a
time.  w_n = 1 (mod n^3) holds exactly when w_n = 1 (mod p^(3a)) for every prime
power p^a that divides n, so no Chinese remainder step is needed and no full
binomial coefficient is ever formed.  Each residue is computed through p-adic unit
factorials, in exact integer arithmetic, modulo p^L for any exponent L.

Four independent checks are built in:

  --self-test      the p-adic routine against math.comb (an unrelated implementation),
                   and the carry predicate against Legendre's formula
  --compare-oeis   the computed residues and the list of composites with
                   w_n = 1 (mod n) against OEIS A099907 and OEIS A082180
  --scan-published every composite listed in OEIS A082180, tested against the n^3
                   congruence; a counterexample has to satisfy the mod n congruence,
                   so that list is a superset of the counterexamples
  --verify-payload reads a JSON claim and prints a JSON report, so this file can
                   be dropped in as verifiers/math-10424/verify.py

References
----------
Wolstenholme (1862), Quart. J. Math. 5, 35-39.
McIntosh (1995), "On the converse of Wolstenholme's Theorem", Acta Arith. 71, 381-389.
Helou & Terjanian (2008), J. Number Theory 128(3), 475-499.
Trevisan & Weber (2001), "Testing the converse of Wolstenholme's Theorem",
    Mat. Contemp. 21, 275-286.
Hussein (2018), "A note on the converse of Wolstenholme's Theorem", Integers 18, A94.
OEIS A099907 (C(2n-1, n-1) mod n^3), OEIS A082180 (composites k with
C(2k, k) = 2 mod k), OEIS A088164 (Wolstenholme primes).
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
import urllib.request

PROBLEM_ID = "MATH-10424"

# The converse is known to hold for every integer up to 10^9 (Trevisan & Weber 2001).
PUBLISHED_BOUND = 10**9

# The block table holds p^(L-1) entries, so it is only precomputed when the walk it
# replaces would be at least that long, and never when the table would be huge.
TABLE_HARD_LIMIT = 200_000


# --------------------------------------------------------------------------
# exact binomial residues
# --------------------------------------------------------------------------

def w_exact(n: int) -> int:
    """C(2n-1, n-1) as an exact integer."""
    return math.comb(2 * n - 1, n - 1)


def w_mod_n3(n: int) -> int:
    """C(2n-1, n-1) mod n^3, exactly."""
    return w_exact(n) % (n ** 3)


def vp_factorial(m: int, p: int) -> int:
    total = 0
    while m:
        m //= p
        total += m
    return total


def vp_binomial(n: int, p: int) -> int:
    """v_p(C(2n-1, n-1)) by Legendre's formula."""
    return vp_factorial(2 * n - 1, p) - vp_factorial(n - 1, p) - vp_factorial(n, p)


def zero_carry(m: int, p: int) -> bool:
    """True when v_p(C(2n-1, n-1)) = 0 for n = p^a * m.

    See the module docstring for the derivation.  For p = 2 the digit 0 condition
    is automatic and every higher digit must vanish, so m must be 1.
    """
    if p == 2:
        return m == 1
    half = (p - 1) // 2
    while m:
        if m % p > half:
            return False
        m //= p
    return True


# --------------------------------------------------------------------------
# p-adic residue of C(2n-1, n-1) modulo p^L
# --------------------------------------------------------------------------

def _p_context(p: int, L: int) -> dict:
    """Per-prime data for the p-adic residue computation modulo p^L.

    The block of p consecutive integers starting at t*p contributes
        B(t) = prod_{j=1..p-1} (t*p + j)
    to the product of the integers up to m that are not divisible by p.  Expanding
    each factor as (t*p) * (1 + j^(-1)) gives
        B(t) = (p-1)! * sum_{k=0..L-1} (t*p)^k * e_k   (mod p^L),
    where e_k is the k-th elementary symmetric polynomial of the reciprocals
    1/1, ..., 1/(p-1).  Terms with k >= L vanish modulo p^L because (t*p)^k
    carries p^k.  The term with k = 1 needs t modulo p^(L-1), so B repeats with
    period p^(L-1).

    For p = 2 the block is a single integer, B(t) = 2t + 1, and 2 has no inverse
    modulo 2^L, so that case gets its own treatment.
    """
    mod = p ** L
    context = {"p": p, "L": L, "mod": mod, "table": None, "prefix": None}
    if p == 2:
        context["fact"] = 1
        context["coeffs"] = [1]
        return context
    fact = 1
    for j in range(1, p):
        fact = fact * j % mod
    # elementary symmetric polynomials of 1/1, ..., 1/(p-1), by plain recursion,
    # so that no division by a possibly p-divisible number is needed
    coeffs = [0] * L
    coeffs[0] = 1
    for j in range(1, p):
        inverse = pow(j, -1, mod)
        for k in range(L - 1, 0, -1):
            coeffs[k] = (coeffs[k] + inverse * coeffs[k - 1]) % mod
    context["fact"] = fact
    context["coeffs"] = coeffs
    context["h1"] = coeffs[1]
    context["s2"] = coeffs[2] if L > 2 else 0
    return context


def _block(context: dict, t: int) -> int:
    p = context["p"]
    mod = context["mod"]
    if p == 2:
        return (2 * t + 1) % mod
    if context["L"] == 3:
        tp = t * p
        return context["fact"] * (
            1 + tp * context["h1"] + tp * tp * context["s2"]
        ) % mod
    total = 0
    tp = t * p
    power = 1
    for coefficient in context["coeffs"]:
        total = (total + power * coefficient) % mod
        power = power * tp % mod
    return context["fact"] * total % mod


def _ensure_table(context: dict, blocks: int) -> None:
    """Precompute B(0..p^(L-1)-1) and its prefix products when that is cheaper.

    The table holds p^(L-1) entries and replaces a walk over "blocks" blocks, so it
    pays for itself once the walk would be a fair share of that.  The hard limit
    keeps the memory use and the build time bounded; for a prime above it the walk
    is short anyway, because the number of blocks is at most n / p^2.
    """
    if context["prefix"] is not None:
        return
    period = context["p"] ** (context["L"] - 1)
    if period > TABLE_HARD_LIMIT or blocks * 8 < period:
        return
    table = [_block(context, r) for r in range(period)]
    prefix = [1] * (len(table) + 1)
    for index, block in enumerate(table):
        prefix[index + 1] = prefix[index] * block % context["mod"]
    context["table"] = table
    context["prefix"] = prefix


def _unit_factorial(m: int, context: dict) -> int:
    """prod_{i=1..m} i / p^{v_p(i)}  mod p^L.

    F(m) = F(m//p) * G(m), where G(m) = prod of the i <= m not divisible by p.
    G(m) splits into blocks of p consecutive integers, and the block product B(t)
    repeats with period p^(L-1), so the blocks are counted by residue instead of
    walked one by one.  With q full blocks, each residue class occurs base times
    and the first extra residues occur once more, so the whole product is
    (prod B)^base times the prefix product of the first extra blocks.
    """
    if m <= 0:
        return 1
    p = context["p"]
    mod = context["mod"]
    q, r = divmod(m, p)
    if q:
        _ensure_table(context, q)
    g = 1
    if q:
        if context["prefix"] is not None:
            period = p ** (context["L"] - 1)
            base, extra = divmod(q, period)
            if base:
                g = pow(context["prefix"][-1], base, mod)
            if extra:
                g = g * context["prefix"][extra] % mod
        else:
            for t in range(q):
                g = g * _block(context, t) % mod
    tail = 1
    offset = q * p
    for j in range(1, r + 1):
        tail = tail * (offset + j) % mod
    return g * tail % mod * _unit_factorial(q, context) % mod


def w_mod_pL(n: int, p: int, L: int, context: dict = None) -> int:
    """C(2n-1, n-1) mod p^L, exactly, through p-adic unit factorials."""
    if context is None:
        context = _p_context(p, L)
    valuation = vp_binomial(n, p)
    if valuation >= L:
        return 0
    num = _unit_factorial(2 * n - 1, context)
    den = _unit_factorial(n - 1, context) * _unit_factorial(n, context) % context["mod"]
    unit = num * pow(den, -1, context["mod"]) % context["mod"]
    return pow(p, valuation, context["mod"]) * unit % context["mod"]


# --------------------------------------------------------------------------
# search
# --------------------------------------------------------------------------

def smallest_prime_factors(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    i = 2
    while i * i <= limit:
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_powers(n: int, spf: list[int]) -> list[tuple[int, int]]:
    """The prime powers p^a that divide n, as (p, a) pairs."""
    out = []
    rest = n
    while rest > 1:
        p = spf[rest]
        a = 0
        while rest % p == 0:
            rest //= p
            a += 1
        out.append((p, a))
    return out


def scan(limit: int) -> dict:
    started = time.time()
    spf = smallest_prime_factors(limit)

    composites = 0
    candidates: list[int] = []
    for n in range(4, limit + 1):
        if spf[n] == n:
            continue
        composites += 1
        survives = True
        for p, a in prime_powers(n, spf):
            if not zero_carry(n // (p ** a), p):
                survives = False
                break
        if survives:
            candidates.append(n)

    contexts: dict[tuple[int, int], dict] = {}
    survivors: list[int] = []
    for n in candidates:
        ok = True
        for p, a in prime_powers(n, spf):
            key = (p, 3 * a)
            if key not in contexts:
                contexts[key] = _p_context(p, 3 * a)
            if w_mod_pL(n, p, 3 * a, contexts[key]) != 1:
                ok = False
                break
        if ok:
            survivors.append(n)

    return {
        "problem_id": PROBLEM_ID,
        "scan_bound": limit,
        "composites_checked": composites,
        "candidates_after_carry_reduction": len(candidates),
        "candidates_passing_every_prime_power": len(survivors),
        "counterexamples": survivors,
        "converse_holds_up_to_bound": not survivors,
        "published_best_known_bound": PUBLISHED_BOUND,
        "exceeds_published_bound": limit > PUBLISHED_BOUND,
        "method": (
            "exact arbitrary-precision integer arithmetic; the carry reduction of "
            "Kummer's theorem removes every composite n with p | C(2n-1, n-1) for "
            "some prime p | n, and every remaining candidate is tested prime power "
            "by prime power with an exact p-adic residue modulo p^(3a)"
        ),
        "wall_clock_seconds": round(time.time() - started, 2),
        "python": sys.version.split()[0],
    }


def primes_up_to(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(2, limit + 1) if sieve[i]]


def factorize(n: int, primes: list[int]) -> list[tuple[int, int]]:
    """The prime powers p^a dividing n, as (p, a) pairs, by trial division."""
    out = []
    for p in primes:
        if p * p > n:
            break
        if n % p == 0:
            a = 0
            while n % p == 0:
                n //= p
                a += 1
            out.append((p, a))
    if n > 1:
        out.append((n, 1))
    return out


def scan_published(limit: int | None = None) -> dict:
    """Test every composite listed in OEIS A082180 against the n^3 congruence.

    A082180 lists the composite k with C(2k, k) = 2 (mod k).  For odd k that is
    exactly C(2k-1, k-1) = 1 (mod k), and a counterexample to the converse has to
    satisfy that, so the published list is a superset of the counterexamples below
    its last term.  Testing the list is therefore a complete check of the converse
    up to that bound, at the cost of one exact residue per listed composite.
    """
    started = time.time()
    terms = _fetch_oeis("A082180")
    if limit is not None:
        terms = [(index, value) for index, value in terms if value <= limit]
    largest = max(value for _, value in terms)
    primes = primes_up_to(int(largest ** 0.5) + 1)
    counterexamples = []
    checked = 0
    odd_terms = 0
    for _, value in terms:
        if value % 2 == 1:
            odd_terms += 1
        checked += 1
        ok = True
        for p, a in factorize(value, primes):
            if w_mod_pL(value, p, 3 * a) != 1:
                ok = False
                break
        if ok:
            counterexamples.append(value)
    return {
        "problem_id": PROBLEM_ID,
        "source": "OEIS A082180 (composite k with C(2k, k) = 2 (mod k))",
        "terms_tested": checked,
        "odd_terms_tested": odd_terms,
        "largest_term_tested": largest,
        "counterexamples": counterexamples,
        "converse_holds_over_the_published_list": not counterexamples,
        "published_best_known_bound": PUBLISHED_BOUND,
        "wall_clock_seconds": round(time.time() - started, 2),
        "python": sys.version.split()[0],
    }


def check_one(n: int) -> dict:
    exact = w_exact(n)
    return {
        "problem_id": PROBLEM_ID,
        "n": n,
        "is_prime": is_prime(n),
        "w_mod_n": exact % n,
        "w_mod_n2": exact % (n ** 2),
        "w_mod_n3": exact % (n ** 3),
        "satisfies_mod_n3": exact % (n ** 3) == 1,
    }


# --------------------------------------------------------------------------
# self test and external cross-checks
# --------------------------------------------------------------------------

def self_test(sample: int = 3000) -> dict:
    """Check the p-adic routine against math.comb and the carry predicate against Legendre."""
    start = time.time()
    residues_checked = 0
    residue_mismatches = []
    primes = [p for p in range(3, 120) if is_prime(p)]
    for p in primes:
        context = _p_context(p, 3)
        for n in range(p, min(sample, 1500) + 1):
            got = w_mod_pL(n, p, 3, context)
            want = w_exact(n) % (p ** 3)
            residues_checked += 1
            if got != want:
                residue_mismatches.append({"n": n, "p": p, "got": got, "want": want})
                if len(residue_mismatches) >= 5:
                    break
        if len(residue_mismatches) >= 5:
            break

    # higher exponents, where a full binomial coefficient is still cheap
    higher_checked = 0
    for p in [3, 5, 7, 11, 13]:
        for L in (4, 5, 6):
            context = _p_context(p, L)
            for n in range(p, 400):
                got = w_mod_pL(n, p, L, context)
                want = w_exact(n) % (p ** L)
                higher_checked += 1
                if got != want:
                    residue_mismatches.append({"n": n, "p": p, "L": L, "got": got, "want": want})
                if len(residue_mismatches) >= 5:
                    break

    predicate_checked = 0
    predicate_mismatches = []
    spf = smallest_prime_factors(sample)
    for n in range(4, sample + 1):
        p = spf[n]
        if p == n:
            continue
        a = 0
        rest = n
        while rest % p == 0:
            rest //= p
            a += 1
        valuation = vp_binomial(n, p)
        predicate = zero_carry(n // (p ** a), p)
        predicate_checked += 1
        if (valuation == 0) != predicate:
            predicate_mismatches.append({"n": n, "p": p, "v_p": valuation})
            if len(predicate_mismatches) >= 5:
                break

    return {
        "problem_id": PROBLEM_ID,
        "residues_checked_against_math_comb": residues_checked + higher_checked,
        "residue_mismatches": residue_mismatches,
        "predicate_checked_against_legendre": predicate_checked,
        "predicate_mismatches": predicate_mismatches,
        "passed": not residue_mismatches and not predicate_mismatches,
        "wall_clock_seconds": round(time.time() - start, 2),
    }


def _fetch_oeis(seq: str) -> list[tuple[int, int]]:
    url = f"https://oeis.org/{seq}/b{seq[1:]}.txt"
    request = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(request, timeout=60) as handle:
        body = handle.read().decode("utf-8")
    terms = []
    for line in body.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) >= 2:
            terms.append((int(parts[0]), int(parts[1])))
    return terms


def compare_oeis(limit: int) -> dict:
    """Compare against the published OEIS sequences.

    A099907 gives C(2n-1, n-1) mod n^3 for n = 1 .. 10000, and is compared term by
    term.  A082180 gives the composite k with C(2k, k) = 2 (mod k).  For odd k that
    is the same condition as C(2k-1, k-1) = 1 (mod k), because C(2k, k) is twice
    C(2k-1, k-1) and 2 is invertible modulo an odd k, but for even k the two
    conditions differ, so the two halves are checked separately.
    """
    start = time.time()
    published_residues = _fetch_oeis("A099907")
    residue_mismatches = []
    checked = 0
    for index, value in published_residues:
        n = index
        if n > limit:
            break
        checked += 1
        got = w_mod_n3(n)
        if got != value:
            residue_mismatches.append({"n": n, "computed": got, "published": value})

    published_composites = _fetch_oeis("A082180")
    spf = smallest_prime_factors(limit)

    # odd composites with C(2n-1, n-1) = 1 (mod n), against the odd terms of A082180
    computed_odd = []
    for n in range(9, limit + 1, 2):
        if spf[n] == n:
            continue
        survives = True
        for p, a in prime_powers(n, spf):
            if not zero_carry(n // (p ** a), p):
                survives = False
                break
        if survives and w_exact(n) % n == 1:
            computed_odd.append(n)
    published_odd = [value for _, value in published_composites if value % 2 == 1 and value <= limit]

    # every published term, odd or even, satisfies C(2k, k) = 2 (mod k)
    term_failures = []
    terms_checked = 0
    for _, value in published_composites:
        if value > limit:
            break
        terms_checked += 1
        if math.comb(2 * value, value) % value != 2:
            term_failures.append(value)

    return {
        "problem_id": PROBLEM_ID,
        "residues_compared_with_A099907": checked,
        "residue_mismatches": residue_mismatches[:10],
        "residues_match_A099907": not residue_mismatches,
        "odd_composites_computed_up_to_limit": len(computed_odd),
        "odd_composites_published_up_to_limit": len(published_odd),
        "odd_composite_list_matches_A082180": computed_odd == published_odd,
        "A082180_terms_checked": terms_checked,
        "A082180_terms_failing_C_2k_k_equals_2": term_failures[:10],
        "A082180_terms_all_confirmed": not term_failures,
        "wall_clock_seconds": round(time.time() - start, 2),
    }


# --------------------------------------------------------------------------
# verifier mode (drop this file in as verifiers/math-10424/verify.py)
# --------------------------------------------------------------------------

def verify_payload(payload: dict) -> tuple[bool, dict]:
    claim = payload.get("claim")
    if claim == "counterexample":
        n = int(payload["n"])
        residue = w_mod_n3(n)
        holds = residue == 1
        prime = is_prime(n)
        report = {
            "problem_id": PROBLEM_ID,
            "adapter": "exact_numeric_verifier",
            "claim_type": "counterexample",
            "n": n,
            "n_is_prime": prime,
            "residue_mod_n3": residue,
            "congruence_holds": holds,
            "exact_check_passed": holds and not prime,
        }
        if not holds:
            report["record_status"] = "no_counterexample"
            return False, report
        if prime:
            report["record_status"] = "no_counterexample"
            report["error"] = "n is prime: this is the forward direction, not a counterexample"
            return False, report
        report["record_status"] = "new_record"
        return True, report
    if claim == "residue":
        n = int(payload["n"])
        expected = int(payload["expected_mod_n3"])
        residue = w_mod_n3(n)
        report = {
            "problem_id": PROBLEM_ID,
            "adapter": "exact_numeric_verifier",
            "claim_type": "residue",
            "n": n,
            "residue_mod_n3": residue,
            "expected_mod_n3": expected,
            "exact_check_passed": residue == expected,
        }
        report["record_status"] = "matches_best_known" if residue == expected else "mismatch"
        return residue == expected, report
    if claim == "bound_scan":
        limit = int(payload["limit"])
        report = scan(limit)
        report["adapter"] = "exact_numeric_verifier"
        report["claim_type"] = "bound_scan"
        report["exact_check_passed"] = not report["counterexamples"]
        report["record_status"] = "new_record" if limit > PUBLISHED_BOUND else "matches_best_known"
        return not report["counterexamples"], report
    if claim == "sieve_check":
        limit = int(payload["limit"])
        report = self_test(limit)
        report["adapter"] = "exact_numeric_verifier"
        report["claim_type"] = "sieve_check"
        report["exact_check_passed"] = report["passed"]
        report["record_status"] = "matches_best_known" if report["passed"] else "reduction_broken"
        return report["passed"], report
    return False, {
        "problem_id": PROBLEM_ID,
        "error": "payload needs a 'claim' field: counterexample, residue, bound_scan or sieve_check",
        "exact_check_passed": False,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--scan", type=int, metavar="LIMIT", help="search for a counterexample with n <= LIMIT")
    parser.add_argument("--check", type=int, metavar="N", help="print the exact residues for one n")
    parser.add_argument("--self-test", action="store_true", help="check the p-adic routine and the carry predicate")
    parser.add_argument("--compare-oeis", type=int, metavar="LIMIT", help="compare against OEIS A099907 and A082180")
    parser.add_argument("--scan-published", type=int, nargs="?", const=0, metavar="LIMIT",
                        help="test every composite in OEIS A082180 against the n^3 congruence")
    parser.add_argument("--verify-payload", metavar="FILE", help="verify a JSON claim and print a JSON report")
    args = parser.parse_args()

    if args.verify_payload:
        with open(args.verify_payload, encoding="utf-8") as handle:
            payload = json.load(handle)
        ok, report = verify_payload(payload)
        print(json.dumps(report, indent=2, ensure_ascii=False))
        return 0 if ok else 1
    if args.self_test:
        report = self_test()
        print(json.dumps(report, indent=2, ensure_ascii=False))
        return 0 if report["passed"] else 1
    if args.compare_oeis:
        report = compare_oeis(args.compare_oeis)
        print(json.dumps(report, indent=2, ensure_ascii=False))
        return 0 if report["residues_match_A099907"] else 1
    if args.scan_published is not None:
        report = scan_published(args.scan_published or None)
        print(json.dumps(report, indent=2, ensure_ascii=False))
        return 0 if not report["counterexamples"] else 1
    if args.check:
        print(json.dumps(check_one(args.check), indent=2, ensure_ascii=False))
        return 0
    if args.scan:
        report = scan(args.scan)
        print(json.dumps(report, indent=2, ensure_ascii=False))
        return 0 if not report["counterexamples"] else 1
    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
