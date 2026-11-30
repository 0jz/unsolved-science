"""Independent certificate for MATH-10507 (non-terminating Beggar-My-Neighbour).

The catalog problem asks whether a starting deal of the deterministic two-player
card game Beggar-My-Neighbour can continue forever.  Since there are finitely
many game states, it suffices to exhibit a deal whose play revisits a state.

This artifact implements the 1911 rules from scratch and checks the published
certificate of Casella et al. (arXiv:2403.13855):

  * A/K/Q/J require 4/3/2/1 ordinary response cards.
  * All other cards are ordinary and are written "-"; the rules never
    distinguish rank or suit among ordinary cards.
  * If the responding player turns a new court card before paying the full
    penalty, the obligation switches to the other player for that new card.
  * When a penalty is completed, the player who played the most recent court
    card takes the whole central pile and leads the next trick.

Starting deal (player 1 leads, top of hand at the left):

    P1 = ---K---Q-KQAJ-----AAJ--J--
    P2 = ----------Q----KQ-J-----KA

After 4 tricks the game reaches the first repeating state printed in Appendix D
of the paper, with player 2 to lead.  After 62 further tricks it returns to
exactly that state.  Every one of the 62 generated states is also checked
against the paper's Appendix D trace (up to the paper's stated rotation), and
all 62 cycle states are distinct, so the period is minimal.

Run from anywhere:

    python -X utf8 artifacts/0jz-math-10507-bmn-nonterminating.py
"""

from __future__ import annotations

import hashlib
import json
from collections import Counter, deque
from pathlib import Path

PENALTY = {"J": 1, "Q": 2, "K": 3, "A": 4}

START_P1 = "---K---Q-KQAJ-----AAJ--J--"
START_P2 = "----------Q----KQ-J-----KA"

# Appendix D of arXiv:2403.13855v1.  "turn" is 0 for player 1 and 1 for
# player 2, converted from the paper's (1)/(2) notation.
PUBLISHED_TRACE = [
    {
        "n": 1,
        "p1": "--K---A----AAJ--J--------K---------Q-Q-K---Q-KAQJ-",
        "p2": "J-",
        "turn": 0
    },
    {
        "n": 2,
        "p1": "K---A----AAJ--J--------K---------Q-Q-K---Q-KAQJ-",
        "p2": "--J-",
        "turn": 1
    },
    {
        "n": 3,
        "p1": "--A----AAJ--J--------K---------Q-Q-K---Q-KAQJ-",
        "p2": "--K-J-",
        "turn": 1
    },
    {
        "n": 4,
        "p1": "---AAJ--J--------K---------Q-Q-K---Q-KAQJ-",
        "p2": "-----KA-J-",
        "turn": 1
    },
    {
        "n": 5,
        "p1": "--J--------K---------Q-Q-K---Q-KAQJ--------A-KAAJ-",
        "p2": "J-",
        "turn": 0
    },
    {
        "n": 6,
        "p1": "J--------K---------Q-Q-K---Q-KAQJ--------A-KAAJ-",
        "p2": "--J-",
        "turn": 1
    },
    {
        "n": 7,
        "p1": "--------K---------Q-Q-K---Q-KAQJ--------A-KAAJ--J-",
        "p2": "J-",
        "turn": 0
    },
    {
        "n": 8,
        "p1": "------K---------Q-Q-K---Q-KAQJ--------A-KAAJ--J-",
        "p2": "--J-",
        "turn": 1
    },
    {
        "n": 9,
        "p1": "---K---------Q-Q-K---Q-KAQJ--------A-KAAJ--J-",
        "p2": "-----J-",
        "turn": 1
    },
    {
        "n": 10,
        "p1": "--------Q-Q-K---Q-KAQJ--------A-KAAJ--J-",
        "p2": "--------K-J-",
        "turn": 1
    },
    {
        "n": 11,
        "p1": "Q-K---Q-KAQJ--------A-KAAJ--J-",
        "p2": "-----------------KQ-J-",
        "turn": 1
    },
    {
        "n": 12,
        "p1": "-K---Q-KAQJ--------A-KAAJ--J--Q--",
        "p2": "--------------KQ-J-",
        "turn": 0
    },
    {
        "n": 13,
        "p1": "---Q-KAQJ--------A-KAAJ--J--Q----K---",
        "p2": "----------KQ-J-",
        "turn": 0
    },
    {
        "n": 14,
        "p1": "-KAQJ--------A-KAAJ--J--Q----K---------Q--",
        "p2": "-----KQ-J-",
        "turn": 0
    },
    {
        "n": 15,
        "p1": "AQJ--------A-KAAJ--J--Q----K---------Q----K---",
        "p2": "-KQ-J-",
        "turn": 0
    },
    {
        "n": 16,
        "p1": "--------A-KAAJ--J--Q----K---------Q----K---A-KQQJ-",
        "p2": "J-",
        "turn": 0
    },
    {
        "n": 17,
        "p1": "------A-KAAJ--J--Q----K---------Q----K---A-KQQJ-",
        "p2": "--J-",
        "turn": 1
    },
    {
        "n": 18,
        "p1": "---A-KAAJ--J--Q----K---------Q----K---A-KQQJ-",
        "p2": "-----J-",
        "turn": 1
    },
    {
        "n": 19,
        "p1": "KAAJ--J--Q----K---------Q----K---A-KQQJ-",
        "p2": "--------A-J-",
        "turn": 1
    },
    {
        "n": 20,
        "p1": "AAJ--J--Q----K---------Q----K---A-KQQJ--K---",
        "p2": "----A-J-",
        "turn": 0
    },
    {
        "n": 21,
        "p1": "AJ--J--Q----K---------Q----K---A-KQQJ--K---A----",
        "p2": "A-J-",
        "turn": 0
    },
    {
        "n": 22,
        "p1": "--J--Q----K---------Q----K---A-KQQJ--K---A----AAJ-",
        "p2": "J-",
        "turn": 0
    },
    {
        "n": 23,
        "p1": "J--Q----K---------Q----K---A-KQQJ--K---A----AAJ-",
        "p2": "--J-",
        "turn": 1
    },
    {
        "n": 24,
        "p1": "--Q----K---------Q----K---A-KQQJ--K---A----AAJ--J-",
        "p2": "J-",
        "turn": 0
    },
    {
        "n": 25,
        "p1": "Q----K---------Q----K---A-KQQJ--K---A----AAJ--J-",
        "p2": "--J-",
        "turn": 1
    },
    {
        "n": 26,
        "p1": "---K---------Q----K---A-KQQJ--K---A----AAJ--J-",
        "p2": "--Q-J-",
        "turn": 1
    },
    {
        "n": 27,
        "p1": "--------Q----K---A-KQQJ--K---A----AAJ--J-",
        "p2": "-----Q-K-J-",
        "turn": 1
    },
    {
        "n": 28,
        "p1": "-Q----K---A-KQQJ--K---A----AAJ--J-",
        "p2": "-K-J-----------Q--",
        "turn": 1
    },
    {
        "n": 29,
        "p1": "---K---A-KQQJ--K---A----AAJ--J-",
        "p2": "-----------Q----KQ-J-",
        "turn": 1
    },
    {
        "n": 30,
        "p1": "---A-KQQJ--K---A----AAJ--J--------K---",
        "p2": "----Q----KQ-J-",
        "turn": 0
    },
    {
        "n": 31,
        "p1": "QQJ--K---A----AAJ--J--------K---------A-Q-K---",
        "p2": "-KQ-J-",
        "turn": 0
    },
    {
        "n": 32,
        "p1": "--K---A----AAJ--J--------K---------A-Q-K---Q-KQQJ-",
        "p2": "J-",
        "turn": 0
    },
    {
        "n": 33,
        "p1": "K---A----AAJ--J--------K---------A-Q-K---Q-KQQJ-",
        "p2": "--J-",
        "turn": 1
    },
    {
        "n": 34,
        "p1": "--A----AAJ--J--------K---------A-Q-K---Q-KQQJ-",
        "p2": "--K-J-",
        "turn": 1
    },
    {
        "n": 35,
        "p1": "---AAJ--J--------K---------A-Q-K---Q-KQQJ-",
        "p2": "-----KA-J-",
        "turn": 1
    },
    {
        "n": 36,
        "p1": "--J--------K---------A-Q-K---Q-KQQJ--------A-KAAJ-",
        "p2": "J-",
        "turn": 0
    },
    {
        "n": 37,
        "p1": "J--------K---------A-Q-K---Q-KQQJ--------A-KAAJ-",
        "p2": "--J-",
        "turn": 1
    },
    {
        "n": 38,
        "p1": "--------K---------A-Q-K---Q-KQQJ--------A-KAAJ--J-",
        "p2": "J-",
        "turn": 0
    },
    {
        "n": 39,
        "p1": "------K---------A-Q-K---Q-KQQJ--------A-KAAJ--J-",
        "p2": "--J-",
        "turn": 1
    },
    {
        "n": 40,
        "p1": "---K---------A-Q-K---Q-KQQJ--------A-KAAJ--J-",
        "p2": "-----J-",
        "turn": 1
    },
    {
        "n": 41,
        "p1": "--------A-Q-K---Q-KQQJ--------A-KAAJ--J-",
        "p2": "--------K-J-",
        "turn": 1
    },
    {
        "n": 42,
        "p1": "Q-K---Q-KQQJ--------A-KAAJ--J-",
        "p2": "-----------------KA-J-",
        "turn": 1
    },
    {
        "n": 43,
        "p1": "-K---Q-KQQJ--------A-KAAJ--J--Q--",
        "p2": "--------------KA-J-",
        "turn": 0
    },
    {
        "n": 44,
        "p1": "---Q-KQQJ--------A-KAAJ--J--Q----K---",
        "p2": "----------KA-J-",
        "turn": 0
    },
    {
        "n": 45,
        "p1": "-KQQJ--------A-KAAJ--J--Q----K---------Q--",
        "p2": "-----KA-J-",
        "turn": 0
    },
    {
        "n": 46,
        "p1": "QQJ--------A-KAAJ--J--Q----K---------Q----K---",
        "p2": "-KA-J-",
        "turn": 0
    },
    {
        "n": 47,
        "p1": "--------A-KAAJ--J--Q----K---------Q----K---Q-KQAJ-",
        "p2": "J-",
        "turn": 0
    },
    {
        "n": 48,
        "p1": "------A-KAAJ--J--Q----K---------Q----K---Q-KQAJ-",
        "p2": "--J-",
        "turn": 1
    },
    {
        "n": 49,
        "p1": "---A-KAAJ--J--Q----K---------Q----K---Q-KQAJ-",
        "p2": "-----J-",
        "turn": 1
    },
    {
        "n": 50,
        "p1": "KAAJ--J--Q----K---------Q----K---Q-KQAJ-",
        "p2": "--------A-J-",
        "turn": 1
    },
    {
        "n": 51,
        "p1": "AAJ--J--Q----K---------Q----K---Q-KQAJ--K---",
        "p2": "----A-J-",
        "turn": 0
    },
    {
        "n": 52,
        "p1": "AJ--J--Q----K---------Q----K---Q-KQAJ--K---A----",
        "p2": "A-J-",
        "turn": 0
    },
    {
        "n": 53,
        "p1": "--J--Q----K---------Q----K---Q-KQAJ--K---A----AAJ-",
        "p2": "J-",
        "turn": 0
    },
    {
        "n": 54,
        "p1": "J--Q----K---------Q----K---Q-KQAJ--K---A----AAJ-",
        "p2": "--J-",
        "turn": 1
    },
    {
        "n": 55,
        "p1": "--Q----K---------Q----K---Q-KQAJ--K---A----AAJ--J-",
        "p2": "J-",
        "turn": 0
    },
    {
        "n": 56,
        "p1": "Q----K---------Q----K---Q-KQAJ--K---A----AAJ--J-",
        "p2": "--J-",
        "turn": 1
    },
    {
        "n": 57,
        "p1": "---K---------Q----K---Q-KQAJ--K---A----AAJ--J-",
        "p2": "--Q-J-",
        "turn": 1
    },
    {
        "n": 58,
        "p1": "--------Q----K---Q-KQAJ--K---A----AAJ--J-",
        "p2": "-----Q-K-J-",
        "turn": 1
    },
    {
        "n": 59,
        "p1": "-Q----K---Q-KQAJ--K---A----AAJ--J-",
        "p2": "-K-J-----------Q--",
        "turn": 1
    },
    {
        "n": 60,
        "p1": "---K---Q-KQAJ--K---A----AAJ--J-",
        "p2": "-----------Q----KQ-J-",
        "turn": 1
    },
    {
        "n": 61,
        "p1": "---Q-KQAJ--K---A----AAJ--J--------K---",
        "p2": "----Q----KQ-J-",
        "turn": 0
    },
    {
        "n": 62,
        "p1": "QAJ--K---A----AAJ--J--------K---------Q-Q-K---",
        "p2": "-KQ-J-",
        "turn": 0
    }
]

REPORT_NAME = "0jz-math-10507-bmn-report.json"


def play_trick(p1: str, p2: str, turn: int) -> tuple[str, str, int] | None:
    """Play exactly one trick; return the next state, or None if a player runs out."""
    hands = [deque(p1), deque(p2)]
    pile: list[str] = []
    player = turn

    # Lead phase: cards are laid alternately until a court card appears.
    while True:
        if not hands[player]:
            return None
        card = hands[player].popleft()
        pile.append(card)
        if card in PENALTY:
            face_player = player
            payer = 1 - player
            need = PENALTY[card]
            break
        player = 1 - player

    # Penalty phase: the payer must supply 'need' ordinary cards.  A fresh
    # court card interrupts the current obligation and starts a new one.
    while need > 0:
        if not hands[payer]:
            return None
        card = hands[payer].popleft()
        pile.append(card)
        if card in PENALTY:
            face_player = payer
            payer = 1 - payer
            need = PENALTY[card]
        else:
            need -= 1

    winner = face_player
    hands[winner].extend(pile)
    return "".join(hands[0]), "".join(hands[1]), winner


def state_key(state: tuple[str, str, int]) -> str:
    return json.dumps(list(state), separators=(",", ":"))


def canonical_hash(obj: object) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def verify() -> dict:
    published = [(r["p1"], r["p2"], r["turn"]) for r in PUBLISHED_TRACE]
    assert len(published) == 62, "paper trace must contain 62 states"

    # The starting deal must be a standard 52-card deck under the abstraction.
    assert len(START_P1) == 26 and len(START_P2) == 26
    expected_counts = Counter({"-": 36, "J": 4, "Q": 4, "K": 4, "A": 4})
    assert Counter(START_P1 + START_P2) == expected_counts
    for p1, p2, _ in published:
        assert Counter(p1 + p2) == expected_counts

    # Preperiod: the balanced deal reaches the published first repeating state.
    state: tuple[str, str, int] = (START_P1, START_P2, 0)
    for _ in range(4):
        nxt = play_trick(*state)
        assert nxt is not None, "game terminated during the 4-trick preperiod"
        state = nxt

    first_repeat = published[3]
    assert state == first_repeat, "deal did not reach the published first repeating state"

    # Cycle: replay 62 tricks, checking every state against the paper trace.
    cycle_states: list[tuple[str, str, int]] = []
    seen: set[str] = set()
    s = first_repeat
    for _ in range(62):
        key = state_key(s)
        assert key not in seen, "a shorter repeat occurs before 62 tricks"
        seen.add(key)
        cycle_states.append(s)
        nxt = play_trick(*s)
        assert nxt is not None, "a player ran out of cards inside the claimed cycle"
        s = nxt
    assert s == first_repeat, "62 tricks did not return to the first repeating state"

    offset = next(i for i, st in enumerate(published) if st == first_repeat)
    assert offset == 3, "unexpected rotation relative to Appendix D"
    for j, st in enumerate(cycle_states):
        assert st == published[(offset + j) % 62], f"state {j + 1} differs from Appendix D"

    trace_json = [{"p1": p1, "p2": p2, "turn": turn} for p1, p2, turn in cycle_states]
    return {
        "problem_id": "MATH-10507",
        "github_handle": "0jz",
        "result": "solution_by_explicit_certificate",
        "rules": {
            "court_cards": ["A", "K", "Q", "J"],
            "ordinary_card_symbol": "-",
            "penalty_ordinary_cards": PENALTY,
            "state": "ordered hands (top at left) plus the player to lead",
            "trick_winner": "player who played the most recent court card once all penalties are paid",
        },
        "starting_deal": {
            "player1": START_P1,
            "player2": START_P2,
            "player1_leads": True,
            "card_counts": dict(sorted(expected_counts.items())),
        },
        "preperiod_tricks": 4,
        "first_repeating_state": {
            "player1": first_repeat[0],
            "player2": first_repeat[1],
            "player_to_lead": first_repeat[2] + 1,
        },
        "cycle_length_tricks": 62,
        "cycle_states_distinct": True,
        "all_62_states_match_paper_trace": True,
        "terminates_during_certified_play": False,
        "cycle_trace": trace_json,
        "cycle_trace_sha256": canonical_hash(trace_json),
        "conclusion": (
            "The state after 4 tricks recurs after 62 more tricks. Because the game "
            "transition is deterministic, the same 62-state cycle repeats forever."
        ),
    }


def main() -> None:
    report = verify()
    out_path = Path(__file__).with_name(REPORT_NAME)
    out_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "ok": True,
        "report": str(out_path),
        "preperiod_tricks": report["preperiod_tricks"],
        "cycle_length_tricks": report["cycle_length_tricks"],
        "cycle_trace_sha256": report["cycle_trace_sha256"],
    }, indent=2))


if __name__ == "__main__":
    main()
