import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.Encoding
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Defs

namespace PrimeFieldSearch

/-- The powers with canonical exponents enumerate the nonzero residues exactly once. -/
def primitive (p g : ℕ) : Prop :=
  ∀ y : Fin (p-1), ∃! x : Fin (p-1), g ^ (x : ℕ) % p = y.val + 1

def promise (p g h : ℕ) : Prop :=
  Nat.Prime p ∧ 0 < g ∧ g < p ∧ primitive p g ∧ 0 < h ∧ h < p

def answer (p g h x : ℕ) : Prop := x < p-1 ∧ g ^ x % p = h

theorem unique_answer {p g h : ℕ} (hv : promise p g h) :
    ∃! x : ℕ, answer p g h x := by
  obtain ⟨_, _, _, gen, hpos, hlt⟩ := hv
  let y : Fin (p-1) := ⟨h-1, by omega⟩
  have hy : y.val + 1 = h := by dsimp [y]; omega
  obtain ⟨x, hx, hu⟩ := gen y
  refine ⟨x.val, ⟨x.isLt, hx.trans hy⟩, ?_⟩
  rintro z ⟨hz, he⟩
  exact congrArg Fin.val (hu ⟨z, hz⟩ (he.trans hy.symm))

def encode (p g h : ℕ) : List Bool :=
  Computability.encodeNat (Nat.pair p (Nat.pair g h))

def decode (w : List Bool) : ℕ × (ℕ × ℕ) :=
  let t := (Computability.decodeNat w).unpair
  (t.1, t.2.unpair)

theorem decode_encode (p g h : ℕ) : decode (encode p g h) = (p, g, h) := by
  simp [decode, encode, Computability.decode_encodeNat, Nat.unpair_pair]

abbrev Machine (q : ℕ) := Turing.TM0.Machine (Option Bool) (Fin (q+1))
abbrev Config (q : ℕ) := Turing.TM0.Cfg (Option Bool) (Fin (q+1))

def run {q : ℕ} (m : Machine q) : ℕ → Config q → Option (Config q)
  | 0, c => some c
  | t+1, c => (Turing.TM0.step m c).bind (run m t)

/-- Read the head and all cells to its right with Mathlib's blank-tail convention. -/
def writes {q : ℕ} (c : Config q) (x : ℕ) : Prop :=
  c.Tape.right₀ =
    (Turing.TM0.init (Λ := Fin (q+1)) ((Computability.encodeNat x).map some)).Tape.right₀

/-- A single deterministic transducer, running in polynomial time on every bit
string, must output the unique canonical exponent on every promised encoding. -/
def PrimeFieldDLogInFP : Prop :=
  ∃ q K degree : ℕ, ∃ m : Machine q, ∀ w : List Bool,
    ∃ t : ℕ, ∃ c : Config q,
      t ≤ K * (w.length+1)^degree ∧
      run m t (Turing.TM0.init (w.map some)) = some c ∧
      Turing.TM0.step m c = none ∧
      ∀ p g h : ℕ, w = encode p g h → promise p g h →
        ∃ x : ℕ, answer p g h x ∧ writes c x

example : answer 7 3 1 0 := by unfold answer; decide
example : answer 7 3 5 5 := by unfold answer; decide
example : ¬ answer 7 3 5 11 := by unfold answer; decide
example : answer 2 1 1 0 := by unfold answer; decide

end PrimeFieldSearch
