import Init

namespace Chem10006B2

-- Cents, Wh/kg, efficiency in parts per thousand, and peak-sun hours.
theorem lifetimeThreshold (costCents lhvWh targetCents etaPermille hours n : Int)
    (hBudget : costCents * lhvWh ≤ (targetCents * etaPermille) * hours)
    (hNonneg : 0 ≤ targetCents * etaPermille)
    (hCut : (targetCents * etaPermille) * (n - 1) < costCents * lhvWh) :
    n ≤ hours := by
  by_cases h : n ≤ hours
  · exact h
  exfalso
  have hLe : hours ≤ n - 1 := by omega
  have hMul := Int.mul_le_mul_of_nonneg_left hLe hNonneg
  have hBoth := Int.le_trans hBudget hMul
  omega

theorem thousandHoursFail (costCents etaPermille : Int)
    (hCost : 1500 ≤ costCents) (hEta : etaPermille ≤ 200) :
    200 * etaPermille * 1000 < costCents * 33322 := by
  have hC := Int.mul_le_mul_of_nonneg_right hCost (by decide : (0 : Int) ≤ 33322)
  have hE := Int.mul_le_mul_of_nonneg_left hEta (by decide : (0 : Int) ≤ 200)
  have hOut := Int.mul_le_mul_of_nonneg_right hE (by decide : (0 : Int) ≤ 1000)
  omega

-- Positive hydrogen quantity; molar energy in J/mol.
theorem hhvInflation (amount : Int) (hPos : 0 < amount) :
    1205 * (237141 * amount) < 1000 * (285830 * amount) := by
  have h := Int.mul_lt_mul_of_pos_right
    (by decide : (1205 : Int) * 237141 < 1000 * 285830) hPos
  simpa only [Int.mul_assoc] using h

-- micro-eV per one-electron step. eta must render each of these steps downhill.
theorem oerScaling (step1 step2 eta : Int)
    (hScaling : 3200000 ≤ step1 + step2)
    (h1 : step1 ≤ 1228897 + eta) (h2 : step2 ≤ 1228897 + eta) :
    371103 ≤ eta := by
  omega

-- Voltage units are 1 μV. pH slope is 59159 units per pH.
-- Energy-equivalent solar credit and bias are compared at the same charge.
theorem phCredit (charge credit : Int) (hCharge : 0 < charge)
    (hLedger : credit + (59159 * 14) * charge ≤ 1228897 * charge) :
    670 * (1228897 * charge) < 1000 * ((59159 * 14) * charge) ∧
      credit ≤ 400671 * charge := by
  constructor
  · have h := Int.mul_lt_mul_of_pos_right
      (by decide : (670 : Int) * 1228897 < 1000 * (59159 * 14)) hCharge
    simpa only [Int.mul_assoc] using h
  · change credit + 828226 * charge ≤ 1228897 * charge at hLedger
    omega

theorem seriesClosure (j j1 j2 v1 v2 reversible losses : Int)
    (hTop : j ≤ j1) (hBottom : j ≤ j2) (hLoad : 0 ≤ v1 + v2 - reversible - losses) :
    j ≤ min j1 j2 ∧ reversible + losses ≤ v1 + v2 := by
  exact ⟨Int.le_min.mpr ⟨hTop, hBottom⟩, by omega⟩

-- All gas quantities in the same mole unit. Positive excess H₂ is excluded.
theorem gasClosure (credited h2 o2 : Int) (hHydrogen : credited ≤ h2)
    (hOxygen : credited ≤ 2 * o2) (hExcess : 2 * o2 < h2) :
    credited ≤ min h2 (2 * o2) ∧ credited < h2 := by
  exact ⟨Int.le_min.mpr ⟨hHydrogen, hOxygen⟩, by omega⟩

-- Natural units encode positive rational rates and scaled exact cost and mass.
-- The first inequality includes the discount denominator from the annuity.
theorem discountedLcohInfeasible (target annualMass capex p q N : Nat)
    (hp : 0 < p) (hq : 0 < q) (hc : 0 < capex) (hN : 1 ≤ N)
    (hFloor : target * annualMass * q ≤ capex * p) :
    target * annualMass * q * ((q + p)^N - q^N) < capex * p * (q + p)^N ∧
      target * annualMass * ((q + p)^N - q^N) < capex * p * (q + p)^N := by
  have hpowers (n : Nat) : 0 < q^n ∧ q^n ≤ (q + p)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Nat.pow_succ]
      exact ⟨Nat.mul_pos ih.1 hq, Nat.mul_le_mul ih.2 (by omega)⟩
  have hstrict : q^N < (q + p)^N := by
    cases N with
    | zero => omega
    | succ n =>
      simp only [Nat.pow_succ]
      exact Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left (by omega : q < q + p) (hpowers n).1)
        (Nat.mul_le_mul_right (q + p) (hpowers n).2)
  have hDifference : (q + p)^N - q^N < (q + p)^N := by
    have hPositive := (hpowers N).1
    omega
  have hStrong := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right ((q + p)^N - q^N) hFloor)
    (Nat.mul_lt_mul_of_pos_left hDifference (Nat.mul_pos hc hp))
  have hWeak := Nat.mul_le_mul_right ((q + p)^N - q^N)
    (show target * annualMass ≤ target * annualMass * q from by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left (target * annualMass) (show 1 ≤ q by omega))
  exact ⟨hStrong, Nat.lt_of_le_of_lt hWeak hStrong⟩

theorem radiativeZeroCurrent (J : Int → Int) (vOc vLoad : Int)
    (hAntitone : ∀ a b, a ≤ b → J b ≤ J a)
    (hLoad : vOc < vLoad) (hOc : J vOc ≤ 0) :
    J vLoad ≤ 0 := by
  exact Int.le_trans (hAntitone vOc vLoad (Int.le_of_lt hLoad)) hOc

end Chem10006B2
