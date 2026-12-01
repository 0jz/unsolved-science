import Mathlib

/-!
# Dittert's conjecture for n = 3 (inequality)

With `s` the sum of the nine entries and `φ = ∏ rows + ∏ columns - per`, the exact identity
`972 * s * (16/243 * s^3 - φ) = ∑_{i ≤ j} xᵢ xⱼ qᵢⱼ(x)` holds, where the `qᵢⱼ` are positive
semidefinite quadratic forms vanishing on constant vectors; up to the symmetries of the problem
(row/column permutations and transpose) there are three of them, `q00`, `q01`, `q04`.
-/

namespace Dittert3

/-- Quadratic form of the certificate. -/
def q00 (a b c d e f g h i : ℝ) : ℝ :=
  64*a^2 - 4*a*b - 4*a*c - 4*a*d - 28*a*e - 28*a*f - 4*a*g - 28*a*h - 28*a*i + 127*b^2 - 194*b*c + 10*b*d + 198*b*e - 236*b*f + 10*b*g + 198*b*h - 236*b*i + 127*c^2 + 10*c*d - 236*c*e + 198*c*f + 10*c*g - 236*c*h + 198*c*i + 127*d^2 + 198*d*e + 198*d*f - 194*d*g - 236*d*h - 236*d*i + 394*e^2 - 298*e*f - 236*e*g - 298*e*h - 88*e*i + 394*f^2 - 236*f*g - 88*f*h - 298*f*i + 127*g^2 + 198*g*h + 198*g*i + 394*h^2 - 298*h*i + 394*i^2

lemma q00_nonneg (a b c d e f g h i : ℝ) : 0 ≤ q00 a b c d e f g h i := by
  have key : q00 a b c d e f g h i =
      (64) * ((1)*a + (-1/32)*b + (-1/32)*c + (-1/32)*d + (-7/32)*e + (-7/32)*f + (-1/32)*g + (-7/32)*h + (-7/32)*i)^2 +
      (2031/16) * ((1)*b + (-1553/2031)*c + (79/2031)*d + (1577/2031)*e + (-1895/2031)*f + (79/2031)*g + (1577/2031)*h + (-1895/2031)*i)^2 +
      (107072/2031) * ((1)*c + (79/478)*d + (-12497/15296)*e + (2321/15296)*f + (79/478)*g + (-12497/15296)*h + (2321/15296)*i)^2 +
      (29948/239) * ((1)*d + (48683/59896)*e + (48683/59896)*f + (-5897/7487)*g + (-55043/59896)*h + (-55043/59896)*i)^2 +
      (94125995/479168) * ((1)*e + (-65332131/94125995)*f + (-3347904/18825199)*g + (-81548541/94125995)*h + (69494197/94125995)*i)^2 +
      (38328232217/376503980) * ((1)*f + (-2092440/3599233)*g + (10129812307/38328232217)*h + (-26175650964/38328232217)*i)^2 +
      (25020240/3599233) * ((1)*g + (-1/2)*h + (-1/2)*i)^2 +
      (182088/10649) * ((1)*h + (-1)*i)^2 := by
    unfold q00; ring
  rw [key]; positivity

/-- Quadratic form of the certificate. -/
def q01 (a b c d e f g h i : ℝ) : ℝ :=
  260*a^2 + 130*a*b - 10*a*c + 346*a*d - 336*a*e - 330*a*f + 346*a*g - 336*a*h - 330*a*i + 260*b^2 - 10*b*c - 336*b*d + 346*b*e - 330*b*f - 336*b*g + 346*b*h - 330*b*i + 10*c^2 - 8*c*d - 8*c*e + 16*c*f - 8*c*g - 8*c*h + 16*c*i + 818*d^2 + 326*d*e + 564*d*f - 320*d*g - 1624*d*h - 584*d*i + 818*e^2 + 564*e*f - 1624*e*g - 320*e*h - 584*e*i + 462*f^2 - 584*f*g - 584*f*h - 240*f*i + 818*g^2 + 326*g*h + 564*g*i + 818*h^2 + 564*h*i + 462*i^2

lemma q01_nonneg (a b c d e f g h i : ℝ) : 0 ≤ q01 a b c d e f g h i := by
  have key : q01 a b c d e f g h i =
      (260) * ((1)*a + (1/4)*b + (-1/52)*c + (173/260)*d + (-42/65)*e + (-33/52)*f + (173/260)*g + (-42/65)*h + (-33/52)*i)^2 +
      (975/4) * ((1)*b + (-1/65)*c + (-13/15)*d + (172/195)*e + (-33/65)*f + (-13/15)*g + (172/195)*h + (-33/65)*i)^2 +
      (128/13) * ((1)*c + (-51/128)*d + (-51/128)*e + (19/64)*f + (-51/128)*g + (-51/128)*h + (19/64)*i)^2 +
      (12935321/24960) * ((1)*d + (11470489/12935321)*e + (7131150/12935321)*f + (-11475559/12935321)*g + (-12865511/12935321)*h + (-7195890/12935321)*i)^2 +
      (1432308152/12935321) * ((1)*e + (18285/62579)*f + (-1393799733/1432308152)*g + (-34709011/1432308152)*h + (-18451/62579)*i)^2 +
      (7924640/62579) * ((1)*f + (-209741/7924640)*g + (-209741/7924640)*h + (-3752579/3962320)*i)^2 +
      (122996042381/22672395040) * ((1)*g + (-9561392059/122996042381)*h + (-113434650322/122996042381)*i)^2 +
      (1326424155609/245992084762) * ((1)*h + (-1)*i)^2 := by
    unfold q01; ring
  rw [key]; positivity

/-- Quadratic form of the certificate. -/
def q04 (a b c d e f g h i : ℝ) : ℝ :=
  284*a^2 + 88*a*b + 104*a*c + 88*a*d - 404*a*e - 184*a*f + 104*a*g - 184*a*h - 180*a*i + 66*b^2 - 44*b*c + 116*b*d + 88*b*e - 48*b*f - 48*b*g - 44*b*h - 240*b*i + 258*c^2 - 48*c*d - 184*c*e + 184*c*f - 148*c*g - 468*c*h + 88*c*i + 66*d^2 + 88*d*e - 44*d*f - 44*d*g - 48*d*h - 240*d*i + 284*e^2 + 104*e*f - 184*e*g + 104*e*h - 180*e*i + 258*f^2 - 468*f*g - 148*f*h + 88*f*i + 258*g^2 + 184*g*h + 88*g*i + 258*h^2 + 88*h*i + 244*i^2

lemma q04_nonneg (a b c d e f g h i : ℝ) : 0 ≤ q04 a b c d e f g h i := by
  have key : q04 a b c d e f g h i =
      (284) * ((1)*a + (11/71)*b + (13/71)*c + (11/71)*d + (-101/142)*e + (-23/71)*f + (13/71)*g + (-23/71)*h + (-45/142)*i)^2 +
      (4202/71) * ((1)*b + (-97/191)*c + (1817/2101)*d + (243/191)*e + (-346/2101)*f + (-1138/2101)*g + (-25/191)*h + (-3765/2101)*i)^2 +
      (44544/191) * ((1)*c + (-193/7424)*d + (-267/3712)*e + (4961/11136)*f + (-3177/7424)*g + (-3519/3712)*h + (79/2784)*i)^2 +
      (602721/40832) * ((1)*d + (6314/9567)*e + (138154/602721)*f + (-67069/200907)*g + (-119702/200907)*h + (-578344/602721)*i)^2 +
      (39217/1063) * ((1)*e + (40214/352953)*f + (-57902/117651)*g + (-43624/117651)*h + (-88589/352953)*i)^2 +
      (49153478/274519) * ((1)*f + (-23989568/24576739)*g + (-413239/24576739)*h + (-236/33347)*i)^2 +
      (177606298/24576739) * ((1)*g + (-31579521/88803149)*h + (-57223628/88803149)*i)^2 +
      (560589680/88803149) * ((1)*h + (-1)*i)^2 := by
    unfold q04; ring
  rw [key]; positivity

lemma certificate (a b c d e f g h i : ℝ) :
    972 * (a+b+c+d+e+f+g+h+i) * (16/243 * (a+b+c+d+e+f+g+h+i)^3 - ((a+b+c)*(d+e+f)*(g+h+i) + (a+d+g)*(b+e+h)*(c+f+i)
      - (a*e*i + a*f*h + b*d*i + b*f*g + c*d*h + c*e*g))) =
      a*a * q00 a b c d e f g h i +
      a*b * q01 a b c d e f g h i +
      a*c * q01 a c b d f e g i h +
      a*d * q01 a d g b e h c f i +
      a*e * q04 a b c d e f g h i +
      a*f * q04 a c b d f e g i h +
      a*g * q01 a g d b h e c i f +
      a*h * q04 a g d b h e c i f +
      a*i * q04 a c b g i h d f e +
      b*b * q00 b a c e d f h g i +
      b*c * q01 b c a e f d h i g +
      b*d * q04 b a c e d f h g i +
      b*e * q01 b e h a d g c f i +
      b*f * q04 b c a e f d h i g +
      b*g * q04 g a d h b e i c f +
      b*h * q01 b h e a g d c i f +
      b*i * q04 b c a h i g e f d +
      c*c * q00 c a b f d e i g h +
      c*d * q04 c a b f d e i g h +
      c*e * q04 c b a f e d i h g +
      c*f * q01 c f i a d g b e h +
      c*g * q04 c a b i g h f d e +
      c*h * q04 c b a i h g f e d +
      c*i * q01 c i f a g d b h e +
      d*d * q00 d a g e b h f c i +
      d*e * q01 d e f a b c g h i +
      d*f * q01 d f e a c b g i h +
      d*g * q01 d g a e h b f i c +
      d*h * q04 d g a e h b f i c +
      d*i * q04 d g a f i c e h b +
      e*e * q00 e d f b a c h g i +
      e*f * q01 e f d b c a h i g +
      e*g * q04 g d a h e b i f c +
      e*h * q01 e h b d g a f i c +
      e*i * q04 e f d h i g b c a +
      f*f * q00 f d e c a b i g h +
      f*g * q04 g d a i f c h e b +
      f*h * q04 f e d i h g c b a +
      f*i * q01 f i c d g a e h b +
      g*g * q00 g a d h b e i c f +
      g*h * q01 g h i a b c d e f +
      g*i * q01 g i h a c b d f e +
      h*h * q00 h b e g a d i c f +
      h*i * q01 h i g b c a e f d +
      i*i * q00 i g h c a b f d e := by
  unfold q00 q01 q04; ring

/-- Dittert, n = 3: `∏ rows + ∏ columns - per ≤ 16/9` for nonnegative entries of total 3. -/
theorem dittert_three (a b c d e f g h i : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i)
    (hs : a + b + c + d + e + f + g + h + i = 3) :
    (a+b+c)*(d+e+f)*(g+h+i) + (a+d+g)*(b+e+h)*(c+f+i)
      - (a*e*i + a*f*h + b*d*i + b*f*g + c*d*h + c*e*g) ≤ 16/9 := by
  have key := certificate a b c d e f g h i
  have h0 := mul_nonneg (mul_nonneg ha ha) (q00_nonneg a b c d e f g h i)
  have h1 := mul_nonneg (mul_nonneg ha hb) (q01_nonneg a b c d e f g h i)
  have h2 := mul_nonneg (mul_nonneg ha hc) (q01_nonneg a c b d f e g i h)
  have h3 := mul_nonneg (mul_nonneg ha hd) (q01_nonneg a d g b e h c f i)
  have h4 := mul_nonneg (mul_nonneg ha he) (q04_nonneg a b c d e f g h i)
  have h5 := mul_nonneg (mul_nonneg ha hf) (q04_nonneg a c b d f e g i h)
  have h6 := mul_nonneg (mul_nonneg ha hg) (q01_nonneg a g d b h e c i f)
  have h7 := mul_nonneg (mul_nonneg ha hh) (q04_nonneg a g d b h e c i f)
  have h8 := mul_nonneg (mul_nonneg ha hi) (q04_nonneg a c b g i h d f e)
  have h9 := mul_nonneg (mul_nonneg hb hb) (q00_nonneg b a c e d f h g i)
  have h10 := mul_nonneg (mul_nonneg hb hc) (q01_nonneg b c a e f d h i g)
  have h11 := mul_nonneg (mul_nonneg hb hd) (q04_nonneg b a c e d f h g i)
  have h12 := mul_nonneg (mul_nonneg hb he) (q01_nonneg b e h a d g c f i)
  have h13 := mul_nonneg (mul_nonneg hb hf) (q04_nonneg b c a e f d h i g)
  have h14 := mul_nonneg (mul_nonneg hb hg) (q04_nonneg g a d h b e i c f)
  have h15 := mul_nonneg (mul_nonneg hb hh) (q01_nonneg b h e a g d c i f)
  have h16 := mul_nonneg (mul_nonneg hb hi) (q04_nonneg b c a h i g e f d)
  have h17 := mul_nonneg (mul_nonneg hc hc) (q00_nonneg c a b f d e i g h)
  have h18 := mul_nonneg (mul_nonneg hc hd) (q04_nonneg c a b f d e i g h)
  have h19 := mul_nonneg (mul_nonneg hc he) (q04_nonneg c b a f e d i h g)
  have h20 := mul_nonneg (mul_nonneg hc hf) (q01_nonneg c f i a d g b e h)
  have h21 := mul_nonneg (mul_nonneg hc hg) (q04_nonneg c a b i g h f d e)
  have h22 := mul_nonneg (mul_nonneg hc hh) (q04_nonneg c b a i h g f e d)
  have h23 := mul_nonneg (mul_nonneg hc hi) (q01_nonneg c i f a g d b h e)
  have h24 := mul_nonneg (mul_nonneg hd hd) (q00_nonneg d a g e b h f c i)
  have h25 := mul_nonneg (mul_nonneg hd he) (q01_nonneg d e f a b c g h i)
  have h26 := mul_nonneg (mul_nonneg hd hf) (q01_nonneg d f e a c b g i h)
  have h27 := mul_nonneg (mul_nonneg hd hg) (q01_nonneg d g a e h b f i c)
  have h28 := mul_nonneg (mul_nonneg hd hh) (q04_nonneg d g a e h b f i c)
  have h29 := mul_nonneg (mul_nonneg hd hi) (q04_nonneg d g a f i c e h b)
  have h30 := mul_nonneg (mul_nonneg he he) (q00_nonneg e d f b a c h g i)
  have h31 := mul_nonneg (mul_nonneg he hf) (q01_nonneg e f d b c a h i g)
  have h32 := mul_nonneg (mul_nonneg he hg) (q04_nonneg g d a h e b i f c)
  have h33 := mul_nonneg (mul_nonneg he hh) (q01_nonneg e h b d g a f i c)
  have h34 := mul_nonneg (mul_nonneg he hi) (q04_nonneg e f d h i g b c a)
  have h35 := mul_nonneg (mul_nonneg hf hf) (q00_nonneg f d e c a b i g h)
  have h36 := mul_nonneg (mul_nonneg hf hg) (q04_nonneg g d a i f c h e b)
  have h37 := mul_nonneg (mul_nonneg hf hh) (q04_nonneg f e d i h g c b a)
  have h38 := mul_nonneg (mul_nonneg hf hi) (q01_nonneg f i c d g a e h b)
  have h39 := mul_nonneg (mul_nonneg hg hg) (q00_nonneg g a d h b e i c f)
  have h40 := mul_nonneg (mul_nonneg hg hh) (q01_nonneg g h i a b c d e f)
  have h41 := mul_nonneg (mul_nonneg hg hi) (q01_nonneg g i h a c b d f e)
  have h42 := mul_nonneg (mul_nonneg hh hh) (q00_nonneg h b e g a d i c f)
  have h43 := mul_nonneg (mul_nonneg hh hi) (q01_nonneg h i g b c a e f d)
  have h44 := mul_nonneg (mul_nonneg hi hi) (q00_nonneg i g h c a b f d e)
  rw [hs] at key
  linarith

open scoped BigOperators

lemma permanent_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.permanent = A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 2 * A 2 1 + A 0 1 * A 1 0 * A 2 2
      + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 + A 0 2 * A 1 1 * A 2 0 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  unfold Matrix.permanent
  rw [hu]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three]
  have e1 : (Equiv.swap (0:Fin 3) 1) 0 = 1 := by decide
  have e2 : (Equiv.swap (0:Fin 3) 1) 1 = 0 := by decide
  have e3 : (Equiv.swap (0:Fin 3) 1) 2 = 2 := by decide
  have e4 : (Equiv.swap (0:Fin 3) 2) 0 = 2 := by decide
  have e5 : (Equiv.swap (0:Fin 3) 2) 1 = 1 := by decide
  have e6 : (Equiv.swap (0:Fin 3) 2) 2 = 0 := by decide
  have e7 : (Equiv.swap (1:Fin 3) 2) 0 = 0 := by decide
  have e8 : (Equiv.swap (1:Fin 3) 2) 1 = 2 := by decide
  have e9 : (Equiv.swap (1:Fin 3) 2) 2 = 1 := by decide
  simp only [Equiv.Perm.coe_mul, Function.comp, Equiv.Perm.coe_one, id, e1, e2, e3, e4, e5, e6,
    e7, e8, e9]
  ring

/-- Matrix form with Mathlib's `Matrix.permanent`. -/
theorem dittert_three_matrix (A : Matrix (Fin 3) (Fin 3) ℝ) (h0 : ∀ i j, 0 ≤ A i j)
    (hs : ∑ i, ∑ j, A i j = 3) :
    (∏ i, ∑ j, A i j) + (∏ j, ∑ i, A i j) - A.permanent ≤ 2 - 6 / 27 := by
  simp only [Fin.sum_univ_three, Fin.prod_univ_three] at hs ⊢
  rw [permanent_fin_three]
  have := dittert_three (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)
    (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _)
    (by linarith)
  linarith

end Dittert3
