import Mathlib.Tactic

namespace Cuboid

def Square (s : ℕ) : Prop := ∃ r : ℕ, s = r^2

structure Brick (a b c : ℕ) : Prop where
  pos : 0 < a ∧ 0 < b ∧ 0 < c
  ab : Square (a^2 + b^2)
  ac : Square (a^2 + c^2)
  bc : Square (b^2 + c^2)

structure Perfect (a b c : ℕ) : Prop extends Brick a b c where
  space : Square (a^2 + b^2 + c^2)

def SomeEdge (d a b c : ℕ) : Prop := d ∣ a ∨ d ∣ b ∨ d ∣ c

def TwoEdges (d a b c : ℕ) : Prop :=
  (d ∣ a ∧ d ∣ b) ∨ (d ∣ a ∧ d ∣ c) ∨ (d ∣ b ∧ d ∣ c)

private def res (n x : ℕ) [NeZero n] : Fin n :=
  ⟨x % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

private def qr (n x : ℕ) := ∃ k : Fin n, k.val^2 % n = x % n

private instance (n x : ℕ) : Decidable (qr n x) := by unfold qr; infer_instance

private theorem face {a b : ℕ} (n : ℕ) [NeZero n] (h : Square (a^2+b^2)) :
    qr n ((res n a).val^2 + (res n b).val^2) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨res n r, ?_⟩
  simpa [res, Nat.pow_mod, Nat.add_mod] using (congrArg (· % n) hr.symm)

private theorem body {a b c : ℕ} (n : ℕ) [NeZero n] (h : Square (a^2+b^2+c^2)) :
    qr n ((res n a).val^2 + (res n b).val^2 + (res n c).val^2) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨res n r, ?_⟩
  simpa [res, Nat.pow_mod, Nat.add_mod] using (congrArg (· % n) hr.symm)

private theorem pair {a b : ℕ} (h : Square (a^2+b^2)) (d : ℕ) (hd : d = 3 ∨ d = 4) :
    d ∣ a ∨ d ∣ b := by
  rcases hd with rfl | rfl
  · have tab : ∀ x y : Fin 3, qr 3 (x.val^2+y.val^2) → x.val = 0 ∨ y.val = 0 := by decide
    simpa [res, Nat.dvd_iff_mod_eq_zero] using tab _ _ (face 3 h)
  · have tab : ∀ x y : Fin 16, qr 16 (x.val^2+y.val^2) → x.val % 4 = 0 ∨ y.val % 4 = 0 := by decide
    simpa [res, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 16)] using
      tab _ _ (face 16 h)

private theorem scalePair {a b d : ℕ} (h : Square (a^2+b^2)) (hd : d = 3 ∨ d = 4)
    (ha : d ∣ a) (hb : d ∣ b) : d*d ∣ a ∨ d*d ∣ b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  obtain ⟨r, hr⟩ := h
  have divsq : d^2 ∣ r^2 := ⟨x^2+y^2, by rw [← hr]; ring⟩
  have dr : d ∣ r := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp divsq
  obtain ⟨z, rfl⟩ := dr
  have eq : d^2 * (x^2+y^2) = d^2 * z^2 := by simpa [mul_pow, Nat.mul_add] using hr
  have pos : 0 < d^2 := by rcases hd with rfl | rfl <;> decide
  have p := pair (a := x) (b := y) ⟨z, Nat.eq_of_mul_eq_mul_left pos eq⟩ d hd
  exact p.imp (Nat.mul_dvd_mul_left d) (Nat.mul_dvd_mul_left d)

theorem primePowers {a b c : ℕ} (h : Brick a b c) (d : ℕ) (hd : d = 3 ∨ d = 4) :
    TwoEdges d a b c ∧ SomeEdge (d*d) a b c := by
  have hab := pair h.ab d hd
  have hac := pair h.ac d hd
  have hbc := pair h.bc d hd
  have two : TwoEdges d a b c := by unfold TwoEdges; tauto
  refine ⟨two, ?_⟩
  rcases two with ⟨pa,pb⟩ | ⟨pa,pc⟩ | ⟨pb,pc⟩
  · have := scalePair h.ab hd pa pb
    unfold SomeEdge
    tauto
  · have := scalePair h.ac hd pa pc
    unfold SomeEdge
    tauto
  · have := scalePair h.bc hd pb pc
    unfold SomeEdge
    tauto

theorem edge5 {a b c : ℕ} (h : Brick a b c) : SomeEdge 5 a b c := by
  have tab : ∀ x y z : Fin 5,
    qr 5 (x.val^2+y.val^2) → qr 5 (x.val^2+z.val^2) → qr 5 (y.val^2+z.val^2) →
    x.val = 0 ∨ y.val = 0 ∨ z.val = 0 := by decide
  simpa [SomeEdge, res, Nat.dvd_iff_mod_eq_zero] using
    tab _ _ _ (face 5 h.ab) (face 5 h.ac) (face 5 h.bc)

theorem edge11 {a b c : ℕ} (h : Brick a b c) : SomeEdge 11 a b c := by
  have tab : ∀ x y z : Fin 11,
    qr 11 (x.val^2+y.val^2) → qr 11 (x.val^2+z.val^2) → qr 11 (y.val^2+z.val^2) →
    x.val = 0 ∨ y.val = 0 ∨ z.val = 0 := by decide
  simpa [SomeEdge, res, Nat.dvd_iff_mod_eq_zero] using
    tab _ _ _ (face 11 h.ab) (face 11 h.ac) (face 11 h.bc)

theorem edge7 {a b c : ℕ} (h : Perfect a b c) : SomeEdge 7 a b c := by
  have tab : ∀ x y z : Fin 7,
    qr 7 (x.val^2+y.val^2) → qr 7 (x.val^2+z.val^2) → qr 7 (y.val^2+z.val^2) →
    qr 7 (x.val^2+y.val^2+z.val^2) → x.val = 0 ∨ y.val = 0 ∨ z.val = 0 := by decide
  simpa [SomeEdge, res, Nat.dvd_iff_mod_eq_zero] using
    tab _ _ _ (face 7 h.ab) (face 7 h.ac) (face 7 h.bc) (body 7 h.space)

theorem edge19 {a b c : ℕ} (h : Perfect a b c) : SomeEdge 19 a b c := by
  have tab : ∀ x y z : Fin 19,
    qr 19 (x.val^2+y.val^2) → qr 19 (x.val^2+z.val^2) → qr 19 (y.val^2+z.val^2) →
    qr 19 (x.val^2+y.val^2+z.val^2) → x.val = 0 ∨ y.val = 0 ∨ z.val = 0 := by decide
  simpa [SomeEdge, res, Nat.dvd_iff_mod_eq_zero] using
    tab _ _ _ (face 19 h.ab) (face 19 h.ac) (face 19 h.bc) (body 19 h.space)

theorem twoEven {a b c : ℕ} (h : Brick a b c) : TwoEdges 2 a b c := by
  have two := (primePowers h 4 (Or.inr rfl)).1
  have even {x : ℕ} (hx : 4 ∣ x) : 2 ∣ x := dvd_trans (by decide : 2 ∣ 4) hx
  rcases two with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩
  · exact Or.inl ⟨even u, even v⟩
  · exact Or.inr (Or.inl ⟨even u, even v⟩)
  · exact Or.inr (Or.inr ⟨even u, even v⟩)

theorem faceOnlyExample : Brick 44 117 240 ∧
    ¬ SomeEdge 7 44 117 240 ∧ ¬ SomeEdge 19 44 117 240 := by
  refine ⟨⟨by decide, ⟨125, by decide⟩, ⟨244, by decide⟩, ⟨267, by decide⟩⟩, ?_⟩
  unfold SomeEdge
  decide

end Cuboid
