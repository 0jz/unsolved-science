import Init

namespace SemigroupCover

universe u

def GRB (S : Type u) [Mul S] : Prop :=
  (∀ a b : S, (a*b)*(a*b) = a*b) ∧
  (∀ a b c d e f : S, (a*b)*(c*d)*(e*f) = (a*b)*(e*f))

def InI (S : Type u) [Mul S] : Prop :=
  GRB S ∧ ∀ x y z u w : S, x*y*z = x*y*w*z ∨ x*y*z = x*u*y*z

def InA (S : Type u) [Mul S] : Prop :=
  GRB S ∧ ∀ x y : S, x*y*y = x*y ∨ y*y*x = y*x

-- Lemma 2.2 of Araújo, Araújo and Kinyon.
theorem paired {S : Type u} [Mul S]
    (assoc : ∀ a b c : S, (a*b)*c = a*(b*c)) (h : InI S)
    (x y z : S) : x*y*y = x*y ∨ z*z*x = z*x := by
  rcases h with ⟨⟨idem, square⟩, incl⟩
  have drop (a b c d e : S) : a*b*c*d*e = a*b*d*e := by
    calc
      a*b*c*d*e = (a*b)*(c*(d*e)) := by simp only [assoc]
      _ = (a*b)*((c*(d*e))*(d*e)) := by rw [assoc c (d*e) (d*e), idem d e]
      _ = (a*b)*(c*(d*e))*(d*e) := (assoc _ _ _).symm
      _ = (a*b)*(d*e) := square a b c (d*e) d e
      _ = a*b*d*e := by simp only [assoc]
  have grb (a b c : S) : a*b*c*a*b = a*b := by
    rw [drop]
    simpa only [assoc] using idem a b
  have dup (a b c : S) : a*b*b*c = a*b*c := by
    calc
      a*b*b*c = (a*b)*(a*b)*(b*c) := by rw [idem]; simp only [assoc]
      _ = a*b*a*(b*b*c) := by simp only [assoc]
      _ = a*b*c*a*(b*b*c) := (drop a b c a (b*b*c)).symm
      _ = a*(b*c*(a*b)*b*c) := by simp only [assoc]
      _ = a*b*c := by rw [grb b c (a*b), assoc]
  have disj (a b c d v w : S) :
      a*b*c*d = a*c*d ∨ v*c*w*d = v*c*d := by
    by_cases e : a*b*c*d = a*c*d
    · exact Or.inl e
    · have h₁ (t : S) : a*c*t*d = a*c*d :=
        ((incl a c d b t).resolve_right (Ne.symm e)).symm
      right
      calc
        v*c*w*d = v*c*c*w*d := congrArg (fun k => k*d) (dup v c w).symm
        _ = v*c*a*c*w*d := (congrArg (fun k => k*d) (drop v c a c w)).symm
        _ = (v*c)*(a*c*w*d) := by simp only [assoc]
        _ = (v*c)*(a*c*d) := by rw [h₁ w]
        _ = v*c*a*c*d := by simp only [assoc]
        _ = v*c*c*d := drop v c a c d
        _ = v*c*d := dup v c d
  have first (v w : S) : z*x = z*z*x ∨ v*z*w*x = v*z*x := by
    have q := disj z x z x v w
    have q₁ : z*x*z*x = z*x := by simpa only [assoc] using idem z x
    rwa [q₁] at q
  have second (s t u : S) : s*u*y*t = s*y*t ∨ x*y*y = x*y := by
    have q := disj s u y y x x
    have q₁ : x*y*x*y = x*y := by simpa only [assoc] using idem x y
    rcases q with q | q
    · left
      calc
        s*u*y*t = s*u*y*y*t := (dup (s*u) y t).symm
        _ = s*y*y*t := congrArg (fun k => k*t) q
        _ = s*y*t := dup s y t
    · exact Or.inr (by rwa [q₁, eq_comm] at q)
  by_cases hx : x*y*y = x*y
  · exact Or.inl hx
  right
  by_cases hz : z*z*x = z*x
  · exact hz
  exfalso
  have mix (s : S) : s*y*x = s*z*x :=
    ((second s x z).resolve_right hx).symm.trans
      ((first s y).resolve_left (Ne.symm hz))
  apply hz
  calc
    z*z*x = z*y*x := (mix z).symm
    _ = z*x*y*x := ((second z x x).resolve_right hx).symm
    _ = z*x*z*x := mix (z*x)
    _ = z*x := by simpa only [assoc] using idem z x

theorem inclusion {S : Type u} [Mul S]
    (assoc : ∀ a b c : S, (a*b)*c = a*(b*c)) (h : InI S) : InA S :=
  ⟨h.1, fun x y => paired assoc h x y y⟩

#print axioms inclusion
end SemigroupCover
