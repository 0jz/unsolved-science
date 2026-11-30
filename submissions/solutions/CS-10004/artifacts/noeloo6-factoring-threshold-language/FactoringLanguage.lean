import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.Encoding
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Defs

namespace FactoringLanguage

def hasSmallFactor (n k : ℕ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ d < n ∧ d ≤ k ∧ d ∣ n

/-- The input is the canonical binary encoding of a polynomial-size pair. -/
def encode (n k : ℕ) : List Bool := Computability.encodeNat (Nat.pair n k)

def member (w : List Bool) : Prop :=
  let p := Computability.decodeNat w
  w = Computability.encodeNat p ∧ hasSmallFactor p.unpair.1 p.unpair.2

theorem member_encode (n k : ℕ) : member (encode n k) ↔ hasSmallFactor n k := by
  simp [member, encode, Computability.decode_encodeNat, Nat.unpair_pair]

theorem threshold (n k : ℕ) (hn : 2 ≤ n) :
    hasSmallFactor n k ↔ n.minFac < n ∧ n.minFac ≤ k := by
  constructor
  · rintro ⟨d, hd, hdn, hdk, hdiv⟩
    have h := Nat.minFac_le_of_dvd hd hdiv
    exact ⟨lt_of_le_of_lt h hdn, le_trans h hdk⟩
  · rintro ⟨hnf, hk⟩
    exact ⟨n.minFac, (Nat.minFac_prime (by omega : n ≠ 1)).two_le,
      hnf, hk, Nat.minFac_dvd n⟩

abbrev Alphabet := Option Bool
abbrev Machine (q : ℕ) := Turing.TM0.Machine Alphabet (Fin (q+1))
abbrev Config (q : ℕ) := Turing.TM0.Cfg Alphabet (Fin (q+1))

/-- Exactly t ordinary transitions. Further steps past halting produce none. -/
def run {q : ℕ} (machine : Machine q) : ℕ → Config q → Option (Config q)
  | 0, c => some c
  | t+1, c => (Turing.TM0.step machine c).bind (run machine t)

/-- The classical polynomial-time decision question. Every machine is a single
finite table on q+1 states and three symbols. It acts on bit strings of every length. -/
def FactoringDecisionInP : Prop :=
  ∃ q K degree : ℕ, ∃ machine : Machine q, ∀ w : List Bool,
    ∃ t : ℕ, ∃ c : Config q,
      t ≤ K * (w.length+1)^degree ∧
      run machine t (Turing.TM0.init (w.map some)) = some c ∧
      Turing.TM0.step machine c = none ∧
      (c.Tape.1 = some true ↔ member w)

end FactoringLanguage
