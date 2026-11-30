import Std

namespace AutoGraphiXEnergy

def scale : Int := 1000000

def referenceResidual : List Int :=
  [1, 0, -17, 0, 103, 0, -263, 0, 246, 0, -16]

def witnessResidual : List Int :=
  [1, 0, -23, 0, 215, 0, -1051, 0, 2878, 0, -4378, 0, 3406, 0, -1080, 0, 64]

def referenceBrackets : List Int :=
  [264878, 1524098, 1695123, 2316100, 2523727]

def witnessBrackets : List Int :=
  [275006, 784929, 1239163, 1494186, 1700539, 2097760, 2289920, 2450299]

/-- The numerator of the polynomial value at a rational grid point, after
    multiplying by the scale raised to the degree of the polynomial. -/
def scaledValue (coefficients : List Int) (gridPoint : Int) : Int :=
  (coefficients.foldl
    (fun (acc, power) a => (acc * gridPoint + a * power, power * scale))
    (0, 1)).1

def changesSign (coefficients : List Int) (left : Int) : Bool :=
  decide (scaledValue coefficients left * scaledValue coefficients (left + 1) < 0)

/-- The exact arithmetic hypotheses for the disjoint reference root brackets. -/
theorem reference_bracket_checks :
    referenceBrackets.Pairwise (fun a b => a + 1 ≤ b) ∧
    referenceBrackets.all (fun a => decide (0 < a) && changesSign referenceResidual a) =
      true ∧
    2 * referenceBrackets.length = referenceResidual.length - 1 := by decide

/-- The exact arithmetic hypotheses for the disjoint counterexample root brackets. -/
theorem witness_bracket_checks :
    witnessBrackets.Pairwise (fun a b => a + 1 ≤ b) ∧
    witnessBrackets.all (fun a => decide (0 < a) && changesSign witnessResidual a) =
      true ∧
    2 * witnessBrackets.length = witnessResidual.length - 1 := by decide

/-- The sign brackets certify a strict energy gap after adding the exact ±1 and ±2
    factors and doubling the sum of the positive residual roots. -/
theorem scaled_energy_endpoints :
    30 * scale + 2 * referenceBrackets.sum = 46647852 ∧
    30 * scale + 2 * (referenceBrackets.map (· + 1)).sum = 46647862 ∧
    22 * scale + 2 * witnessBrackets.sum = 46663604 ∧
    22 * scale + 2 * (witnessBrackets.map (· + 1)).sum = 46663620 ∧
    (46647862 : Int) < 46663604 := by decide

end AutoGraphiXEnergy
