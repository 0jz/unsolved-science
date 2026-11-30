#!/usr/bin/env python3
"""Exact replay of a standard Beggar-My-Neighbour deal.

Rules are the 1911 Encyclopaedia Britannica rules quoted by Casella et al.,
arXiv:2403.13855 (Amer. Math. Monthly, 2025):

- Two hands are queues. The left character is the next card played.
- Plain cards are written "-". Court cards cost a penalty of
  J=1, Q=2, K=3, A=4 cards from the opponent.
- If a court card appears during a penalty, the previous penalty is
  cancelled and the other player owes the new penalty.
- When a penalty is paid in full, the player who laid that court card
  takes the tabled cards in the order played and puts them at the
  bottom of their hand (the right-hand end), then leads the next trick.
- Suits do not affect play. Distinct plain cards are interchangeable.
  A repeated full state (both hands, empty table, no penalty, whose
  turn) is therefore a cycle, and the game does not terminate.

The deal and the repeating position are the ones printed in that paper.
This script does not search for a deal. It replays one published witness
with integer arithmetic only.
"""

from __future__ import annotations

import json
import sys
from collections import deque
from pathlib import Path

PAY = {"J": 1, "Q": 2, "K": 3, "A": 4}
STANDARD = {"A": 4, "K": 4, "Q": 4, "J": 4, "-": 36}

# Casella et al., starting player is player 1, top of hand at the left.
DEAL_P1 = "---K---Q-KQAJ-----AAJ--J--"
DEAL_P2 = "----------Q----KQ-J-----KA"
# First repeating state in the paper: player 2 to move, table empty.
CYCLE_P1 = "---AAJ--J--------K---------Q-Q-K---Q-KAQJ-"
CYCLE_P2 = "-----KA-J-"


def bag(text: str) -> dict[str, int]:
    return {c: text.count(c) for c in "AKQJ-"}


def simulate(p1: str, p2: str, max_steps: int = 20000) -> dict:
    """Play until a full state repeats, a player cannot move, or the cap."""
    hands = [deque(p1), deque(p2)]
    pile: list[str] = []
    turn = 0
    pay_left = 0
    payor: int | None = None
    seen: dict[tuple, int] = {}
    tricks_at: dict[int, int] = {}
    plays: list[str] = []
    steps = 0
    tricks = 0

    while steps < max_steps:
        if not hands[0] or not hands[1]:
            return {
                "outcome": "terminal",
                "steps": steps,
                "tricks": tricks,
                "winner": 1 if hands[0] else 2,
            }
        state = (turn, pay_left, payor, "".join(hands[0]), "".join(hands[1]), "".join(pile))
        if state in seen:
            first = seen[state]
            return {
                "outcome": "cycle",
                "steps_before_cycle": first,
                "tricks_before_cycle": tricks_at[first],
                "card_plays_in_cycle": steps - first,
                "tricks_in_cycle": tricks - tricks_at[first],
                "player_to_move": turn + 1,
                "pay_left": pay_left,
                "pile": "".join(pile),
                "p1": "".join(hands[0]),
                "p2": "".join(hands[1]),
                "cycle_plays": "".join(plays[first:]),
            }
        seen[state] = steps
        tricks_at[steps] = tricks

        card = hands[turn].popleft()
        pile.append(card)
        plays.append(card)
        steps += 1
        held = "".join(hands[0]) + "".join(hands[1]) + "".join(pile)
        if bag(held) != STANDARD and len(p1) + len(p2) == 52:
            raise SystemExit(f"deck multiset changed after {steps} cards")

        if card in PAY:
            pay_left = PAY[card]
            payor = 1 - turn
            turn = payor
            continue
        if pay_left:
            pay_left -= 1
            if pay_left == 0:
                hands[1 - payor].extend(pile)
                turn = 1 - payor
                pile = []
                payor = None
                tricks += 1
        else:
            turn = 1 - turn

    return {"outcome": "cap", "steps": steps, "tricks": tricks}


def expect_cycle(label: str, p1: str, p2: str) -> dict:
    report = simulate(p1, p2)
    if report["outcome"] != "cycle":
        raise SystemExit(f"{label}: expected a cycle, got {report}")
    return report


def self_test() -> None:
    """Rules checks that do not depend on the 52-card witness."""
    tiny = simulate("J--", "-J-", max_steps=100)
    if tiny["outcome"] != "cycle":
        raise SystemExit(f"6-card J--/-J- should cycle, got {tiny}")
    end = simulate("-", "-", max_steps=10)
    if end["outcome"] != "terminal":
        raise SystemExit(f"two plain cards should end, got {end}")


def main() -> int:
    self_test()
    deal = DEAL_P1 + DEAL_P2
    if len(DEAL_P1) != 26 or len(DEAL_P2) != 26 or bag(deal) != STANDARD:
        raise SystemExit(f"deal is not a standard deck: lens {(len(DEAL_P1), len(DEAL_P2))} bag {bag(deal)}")
    if bag(CYCLE_P1 + CYCLE_P2) != STANDARD:
        raise SystemExit("published cycle position is not a standard deck")

    report = expect_cycle("Casella deal", DEAL_P1, DEAL_P2)
    checks = {
        "same_hands_as_paper": report["p1"] == CYCLE_P1 and report["p2"] == CYCLE_P2,
        "player_2_to_move": report["player_to_move"] == 2,
        "empty_table": report["pile"] == "" and report["pay_left"] == 0,
        "four_tricks_to_enter": report["tricks_before_cycle"] == 4,
        "sixty_two_trick_cycle": report["tricks_in_cycle"] == 62,
        "thirty_four_cards_to_enter": report["steps_before_cycle"] == 34,
        "four_hundred_forty_card_cycle": report["card_plays_in_cycle"] == 440,
    }
    if not all(checks.values()):
        raise SystemExit("witness did not match the published cycle:\n" + json.dumps({**checks, **report}, indent=2))

    # Replaying the recorded cycle cards from the repeating position must return.
    hands = [deque(report["p1"]), deque(report["p2"])]
    turn = report["player_to_move"] - 1
    pay_left = 0
    payor = None
    pile = []
    for card in report["cycle_plays"]:
        if not hands[turn] or hands[turn][0] != card:
            raise SystemExit("recorded cycle does not replay from the repeating position")
        hands[turn].popleft()
        pile.append(card)
        if card in PAY:
            pay_left = PAY[card]
            payor = 1 - turn
            turn = payor
            continue
        if pay_left:
            pay_left -= 1
            if pay_left == 0:
                hands[1 - payor].extend(pile)
                turn = 1 - payor
                pile = []
                payor = None
        else:
            turn = 1 - turn
    if (
        "".join(hands[0]) != CYCLE_P1
        or "".join(hands[1]) != CYCLE_P2
        or turn != 1
        or pile
        or pay_left
    ):
        raise SystemExit("replaying the cycle cards did not recover the repeating position")

    result = {
        "problem_id": "MATH-10507",
        "claim": "exists_nonterminating_standard_deal",
        "discovery": "Casella et al., arXiv:2403.13855; this file only replays that witness",
        "rules": {
            "source": "Encyclopaedia Britannica 1911, as quoted in arXiv:2403.13855",
            "penalty": PAY,
            "pile_order": "append in the order played, to the bottom of the taker's hand",
            "taker_leads": True,
            "plain_cards_identical": True,
        },
        "deal": {"player_1": DEAL_P1, "player_2": DEAL_P2, "starter": 1},
        "deck": {"A": 4, "K": 4, "Q": 4, "J": 4, "plain": 36, "cards": 52, "hand_size": 26},
        "cycle": {
            "player_1": report["p1"],
            "player_2": report["p2"],
            "player_to_move": 2,
            "pile": "",
            "tricks_before_cycle": report["tricks_before_cycle"],
            "tricks_in_cycle": report["tricks_in_cycle"],
            "card_plays_before_cycle": report["steps_before_cycle"],
            "card_plays_in_cycle": report["card_plays_in_cycle"],
            "cards_played_in_cycle": report["cycle_plays"],
        },
        "checks": checks,
        "verdict": "cycle",
    }
    out = Path(__file__).resolve().parent / "result.json"
    out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"verdict": "cycle", "checks": checks, "wrote": str(out)}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
