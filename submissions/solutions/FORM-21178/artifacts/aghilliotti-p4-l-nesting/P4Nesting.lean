import Lean

/-!
# L-nesting of path designs at the eight orders in Problem 48

The two edge multisets of each certificate are the edge sets of
`3 K_n` and `4 K_n`, respectively, with vertices numbered from 0.
-/

namespace P4Nesting

abbrev Edge := Nat × Nat

structure Block where
  center : Nat
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat

def Block.vertices (b : Block) : List Nat :=
  [b.center, b.first, b.second, b.third, b.fourth]

def edge (x y : Nat) : Edge := (min x y, max x y)

def Block.pathEdges (b : Block) : List Edge :=
  [edge b.first b.second, edge b.second b.third, edge b.third b.fourth]

def Block.starEdges (b : Block) : List Edge :=
  [edge b.center b.first, edge b.center b.second,
   edge b.center b.third, edge b.center b.fourth]

def completeEdges (n multiplicity : Nat) : List Edge :=
  (List.range n).flatMap fun x =>
    (List.range n).flatMap fun y =>
      if x < y then List.replicate multiplicity (x, y) else []

/-- Each valid block pairs a path with the star on its four vertices,
with center outside the path. The two decompositions use all edge copies. -/
def IsNesting (n : Nat) (blocks : List Block) : Prop :=
  (∀ b ∈ blocks, (∀ v ∈ b.vertices, v < n) ∧ b.vertices.Nodup) ∧
  (blocks.flatMap Block.pathEdges).Perm (completeEdges n 3) ∧
  (blocks.flatMap Block.starEdges).Perm (completeEdges n 4)

def shift (n d t x : Nat) : Nat :=
  if x < n / d * d then x / d * d + (x % d + t) % d else x

def Block.shift (b : Block) (n d t : Nat) : Block :=
  let f := P4Nesting.shift n d t
  ⟨f b.center, f b.first, f b.second, f b.third, f b.fourth⟩

def develop (n d : Nat) (baseBlocks : List Block) : List Block :=
  baseBlocks.flatMap fun b => (List.range d).map fun t => b.shift n d t

/-- Radix sorting with a fixed number of bits. The order is immaterial
to soundness: the output is a permutation at every bit width. -/
def radixSort (key : Edge → Nat) : Nat → List Edge → List Edge
  | 0, edges => edges
  | k + 1, edges =>
    let low := fun e => !(key e).testBit k
    radixSort key k (edges.filter low) ++ radixSort key k (edges.filter (! low ·))

theorem radixSort_perm (key : Edge → Nat) (bits : Nat) (edges : List Edge) :
    (radixSort key bits edges).Perm edges := by
  induction bits generalizing edges with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

def sortEdges (n : Nat) (edges : List Edge) : List Edge :=
  radixSort (fun e => e.1 * n + e.2) 11 edges

theorem sortEdges_perm (n : Nat) (edges : List Edge) : (sortEdges n edges).Perm edges :=
  radixSort_perm _ _ _

def blockOK (n : Nat) (b : Block) : Bool :=
  b.vertices.all (fun v => decide (v < n)) && decide b.vertices.Nodup

def check (n : Nat) (blocks : List Block) : Bool :=
  blocks.all (blockOK n) &&
    (sortEdges n (blocks.flatMap Block.pathEdges) == completeEdges n 3) &&
    (sortEdges n (blocks.flatMap Block.starEdges) == completeEdges n 4)

theorem check_sound {n : Nat} {blocks : List Block}
    (h : check n blocks = true) : IsNesting n blocks := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hBlocks, hPaths⟩, hStars⟩ := h
  constructor
  · intro b hb
    have hBlock := List.all_eq_true.mp hBlocks b hb
    simp only [blockOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hBlock
    exact hBlock
  · constructor
    · exact (sortEdges_perm n (blocks.flatMap Block.pathEdges)).symm.trans
        (List.Perm.of_eq hPaths)
    · exact (sortEdges_perm n (blocks.flatMap Block.starEdges)).symm.trans
        (List.Perm.of_eq hStars)

set_option maxRecDepth 16000
set_option maxHeartbeats 40000000

def base10 : List Block := [
  ⟨0, 1, 5, 8, 2⟩,
  ⟨5, 6, 4, 3, 7⟩,
  ⟨0, 2, 8, 7, 5⟩,
  ⟨5, 2, 1, 8, 4⟩,
  ⟨0, 2, 1, 9, 6⟩,
  ⟨5, 0, 7, 6, 3⟩,
  ⟨5, 1, 3, 9, 4⟩,
  ⟨5, 1, 6, 7, 2⟩,
  ⟨0, 1, 4, 2, 5⟩]

theorem nesting10 : ∃ blocks, IsNesting 10 blocks := by
  exact ⟨develop 10 5 base10, check_sound (by decide)⟩

def base12 : List Block := [
  ⟨3, 4, 2, 11, 9⟩,
  ⟨6, 2, 3, 4, 11⟩,
  ⟨9, 3, 5, 2, 7⟩,
  ⟨6, 4, 0, 1, 11⟩,
  ⟨3, 5, 7, 11, 10⟩,
  ⟨9, 5, 10, 3, 11⟩,
  ⟨0, 3, 5, 2, 10⟩,
  ⟨9, 4, 7, 1, 10⟩,
  ⟨0, 5, 7, 11, 9⟩,
  ⟨0, 8, 2, 3, 9⟩,
  ⟨6, 7, 10, 8, 9⟩,
  ⟨3, 0, 11, 2, 10⟩,
  ⟨6, 3, 1, 7, 10⟩,
  ⟨3, 0, 7, 8, 5⟩,
  ⟨0, 10, 5, 6, 11⟩,
  ⟨3, 2, 7, 6, 5⟩,
  ⟨0, 1, 2, 9, 6⟩,
  ⟨9, 0, 2, 6, 3⟩,
  ⟨9, 6, 11, 1, 8⟩,
  ⟨6, 0, 3, 9, 5⟩,
  ⟨0, 4, 8, 7, 5⟩,
  ⟨6, 7, 2, 4, 10⟩]

theorem nesting12 : ∃ blocks, IsNesting 12 blocks := by
  exact ⟨develop 12 3 base12, check_sound (by decide)⟩

def base14 : List Block := [
  ⟨7, 9, 1, 5, 11⟩,
  ⟨0, 7, 2, 12, 11⟩,
  ⟨0, 1, 5, 11, 7⟩,
  ⟨0, 9, 8, 4, 12⟩,
  ⟨0, 1, 2, 9, 4⟩,
  ⟨7, 9, 11, 3, 12⟩,
  ⟨7, 4, 6, 13, 9⟩,
  ⟨7, 3, 4, 13, 8⟩,
  ⟨7, 1, 0, 2, 13⟩,
  ⟨0, 1, 8, 2, 7⟩,
  ⟨0, 3, 12, 10, 13⟩,
  ⟨0, 8, 4, 6, 9⟩,
  ⟨7, 4, 1, 11, 10⟩]

theorem nesting14 : ∃ blocks, IsNesting 14 blocks := by
  exact ⟨develop 14 7 base14, check_sound (by decide)⟩

def base16 : List Block := [
  ⟨0, 12, 8, 13, 1⟩,
  ⟨6, 12, 10, 15, 7⟩,
  ⟨10, 4, 7, 13, 5⟩,
  ⟨8, 2, 10, 7, 4⟩,
  ⟨5, 7, 1, 8, 13⟩,
  ⟨4, 10, 8, 11, 1⟩,
  ⟨2, 14, 15, 6, 11⟩,
  ⟨0, 8, 4, 7, 5⟩,
  ⟨15, 2, 7, 14, 1⟩,
  ⟨13, 14, 4, 9, 2⟩,
  ⟨13, 5, 11, 9, 6⟩,
  ⟨5, 10, 4, 15, 3⟩,
  ⟨9, 14, 1, 10, 11⟩,
  ⟨8, 13, 12, 6, 5⟩,
  ⟨3, 13, 9, 4, 12⟩,
  ⟨0, 2, 4, 1, 9⟩,
  ⟨9, 2, 1, 6, 15⟩,
  ⟨0, 4, 5, 2, 13⟩,
  ⟨11, 7, 1, 15, 4⟩,
  ⟨8, 1, 3, 5, 9⟩,
  ⟨12, 13, 4, 9, 0⟩,
  ⟨3, 7, 14, 10, 0⟩,
  ⟨5, 4, 2, 14, 12⟩,
  ⟨6, 2, 1, 12, 9⟩,
  ⟨9, 7, 2, 5, 1⟩,
  ⟨3, 13, 1, 12, 11⟩,
  ⟨0, 10, 6, 8, 3⟩,
  ⟨11, 6, 7, 9, 14⟩,
  ⟨0, 14, 12, 9, 5⟩,
  ⟨9, 4, 0, 13, 3⟩,
  ⟨15, 3, 12, 5, 9⟩,
  ⟨9, 10, 12, 7, 1⟩,
  ⟨6, 12, 15, 9, 0⟩,
  ⟨13, 0, 15, 11, 7⟩,
  ⟨15, 6, 2, 10, 4⟩,
  ⟨14, 6, 10, 9, 12⟩,
  ⟨6, 5, 13, 4, 3⟩,
  ⟨14, 12, 15, 1, 0⟩,
  ⟨6, 14, 8, 4, 0⟩,
  ⟨12, 5, 7, 8, 1⟩]

theorem nesting16 : ∃ blocks, IsNesting 16 blocks := by
  exact ⟨develop 16 3 base16, check_sound (by decide)⟩

def base20 : List Block := [
  ⟨10, 8, 4, 2, 18⟩,
  ⟨6, 17, 19, 11, 16⟩,
  ⟨3, 8, 16, 13, 14⟩,
  ⟨18, 6, 13, 9, 3⟩,
  ⟨2, 1, 8, 16, 9⟩,
  ⟨5, 0, 17, 7, 8⟩,
  ⟨19, 16, 4, 6, 17⟩,
  ⟨3, 4, 17, 19, 13⟩,
  ⟨18, 12, 9, 7, 1⟩,
  ⟨3, 11, 12, 10, 1⟩,
  ⟨12, 5, 4, 7, 8⟩,
  ⟨12, 15, 7, 2, 11⟩,
  ⟨6, 16, 1, 17, 13⟩,
  ⟨14, 4, 12, 0, 11⟩,
  ⟨8, 7, 13, 9, 18⟩,
  ⟨14, 19, 16, 7, 18⟩,
  ⟨8, 2, 12, 11, 4⟩,
  ⟨0, 11, 8, 5, 3⟩,
  ⟨10, 15, 12, 17, 3⟩,
  ⟨4, 8, 11, 17, 7⟩,
  ⟨12, 9, 11, 16, 6⟩,
  ⟨13, 18, 14, 4, 10⟩,
  ⟨19, 7, 5, 10, 2⟩,
  ⟨4, 16, 1, 0, 15⟩,
  ⟨17, 3, 11, 2, 1⟩,
  ⟨6, 15, 14, 2, 7⟩,
  ⟨17, 7, 18, 19, 0⟩,
  ⟨14, 6, 3, 0, 16⟩,
  ⟨2, 17, 16, 3, 6⟩,
  ⟨17, 16, 15, 13, 10⟩,
  ⟨12, 6, 15, 11, 18⟩,
  ⟨18, 7, 2, 0, 17⟩,
  ⟨5, 17, 4, 18, 11⟩,
  ⟨1, 8, 13, 7, 19⟩,
  ⟨7, 11, 0, 4, 8⟩,
  ⟨19, 18, 6, 13, 11⟩,
  ⟨5, 11, 7, 8, 14⟩,
  ⟨3, 6, 11, 1, 5⟩]

theorem nesting20 : ∃ blocks, IsNesting 20 blocks := by
  exact ⟨develop 20 5 base20, check_sound (by decide)⟩

def base22 : List Block := [
  ⟨11, 9, 18, 12, 6⟩,
  ⟨0, 19, 5, 10, 12⟩,
  ⟨0, 1, 5, 16, 13⟩,
  ⟨11, 15, 19, 17, 3⟩,
  ⟨0, 16, 8, 1, 2⟩,
  ⟨11, 4, 12, 0, 17⟩,
  ⟨11, 20, 1, 19, 10⟩,
  ⟨11, 12, 2, 5, 17⟩,
  ⟨11, 0, 5, 7, 2⟩,
  ⟨0, 21, 19, 14, 15⟩,
  ⟨0, 13, 21, 9, 20⟩,
  ⟨0, 7, 6, 9, 15⟩,
  ⟨11, 8, 12, 15, 13⟩,
  ⟨0, 12, 7, 14, 4⟩,
  ⟨11, 5, 4, 1, 14⟩,
  ⟨0, 11, 7, 5, 3⟩,
  ⟨0, 19, 10, 15, 14⟩,
  ⟨11, 19, 18, 2, 20⟩,
  ⟨0, 9, 12, 18, 8⟩,
  ⟨11, 5, 9, 20, 16⟩,
  ⟨0, 16, 3, 18, 11⟩]

theorem nesting22 : ∃ blocks, IsNesting 22 blocks := by
  exact ⟨develop 22 11 base22, check_sound (by decide)⟩

def base28 : List Block := [
  ⟨19, 14, 15, 20, 18⟩,
  ⟨24, 14, 1, 7, 3⟩,
  ⟨14, 26, 21, 6, 17⟩,
  ⟨6, 7, 15, 19, 12⟩,
  ⟨2, 17, 10, 12, 0⟩,
  ⟨26, 12, 9, 1, 5⟩,
  ⟨0, 10, 9, 4, 14⟩,
  ⟨18, 8, 12, 5, 6⟩,
  ⟨16, 10, 26, 6, 2⟩,
  ⟨8, 26, 2, 9, 23⟩,
  ⟨11, 16, 15, 18, 12⟩,
  ⟨19, 0, 13, 21, 14⟩,
  ⟨15, 25, 26, 13, 11⟩,
  ⟨14, 9, 22, 15, 21⟩,
  ⟨3, 23, 24, 10, 6⟩,
  ⟨25, 1, 10, 16, 27⟩,
  ⟨0, 13, 24, 8, 18⟩,
  ⟨22, 5, 4, 16, 21⟩,
  ⟨4, 17, 6, 8, 15⟩,
  ⟨5, 10, 19, 13, 24⟩,
  ⟨19, 10, 9, 2, 18⟩,
  ⟨21, 16, 24, 3, 6⟩,
  ⟨15, 23, 4, 6, 5⟩,
  ⟨26, 0, 11, 3, 14⟩,
  ⟨13, 8, 16, 26, 14⟩,
  ⟨26, 21, 13, 25, 0⟩,
  ⟨11, 22, 24, 10, 19⟩,
  ⟨11, 2, 25, 13, 0⟩,
  ⟨13, 17, 4, 20, 10⟩,
  ⟨9, 14, 11, 15, 17⟩,
  ⟨8, 27, 23, 3, 26⟩,
  ⟨25, 21, 5, 8, 3⟩,
  ⟨14, 27, 19, 16, 22⟩,
  ⟨12, 8, 0, 9, 26⟩,
  ⟨15, 22, 24, 13, 8⟩,
  ⟨6, 18, 13, 3, 20⟩,
  ⟨9, 6, 23, 11, 21⟩,
  ⟨12, 16, 15, 1, 23⟩,
  ⟨27, 22, 25, 4, 21⟩,
  ⟨5, 11, 12, 17, 23⟩,
  ⟨1, 3, 21, 16, 25⟩,
  ⟨3, 16, 7, 4, 6⟩,
  ⟨10, 26, 22, 7, 19⟩,
  ⟨3, 2, 4, 14, 10⟩,
  ⟨0, 16, 1, 22, 12⟩,
  ⟨19, 22, 2, 15, 26⟩,
  ⟨11, 10, 23, 1, 27⟩,
  ⟨24, 4, 16, 1, 20⟩,
  ⟨19, 25, 24, 15, 11⟩,
  ⟨26, 5, 20, 4, 23⟩,
  ⟨1, 16, 27, 17, 3⟩,
  ⟨25, 9, 12, 21, 14⟩,
  ⟨26, 15, 25, 17, 9⟩,
  ⟨7, 14, 23, 5, 19⟩]

theorem nesting28 : ∃ blocks, IsNesting 28 blocks := by
  exact ⟨develop 28 7 base28, check_sound (by decide)⟩

def base34 : List Block := [
  ⟨26, 15, 24, 12, 18⟩,
  ⟨15, 18, 13, 3, 29⟩,
  ⟨33, 11, 8, 4, 15⟩,
  ⟨27, 9, 30, 8, 25⟩,
  ⟨0, 31, 22, 23, 16⟩,
  ⟨5, 3, 2, 25, 16⟩,
  ⟨27, 7, 12, 22, 23⟩,
  ⟨14, 29, 32, 20, 24⟩,
  ⟨7, 23, 24, 14, 1⟩,
  ⟨13, 19, 3, 17, 5⟩,
  ⟨33, 27, 9, 17, 4⟩,
  ⟨12, 29, 6, 25, 22⟩,
  ⟨33, 9, 3, 23, 2⟩,
  ⟨15, 4, 19, 11, 18⟩,
  ⟨19, 12, 23, 31, 20⟩,
  ⟨25, 4, 24, 31, 0⟩,
  ⟨11, 4, 13, 10, 29⟩,
  ⟨30, 21, 14, 11, 6⟩,
  ⟨27, 8, 20, 2, 12⟩,
  ⟨25, 23, 13, 28, 14⟩,
  ⟨11, 12, 17, 16, 14⟩,
  ⟨18, 32, 23, 30, 17⟩,
  ⟨20, 7, 24, 3, 11⟩,
  ⟨2, 10, 21, 18, 7⟩,
  ⟨2, 15, 18, 28, 17⟩,
  ⟨13, 10, 1, 16, 14⟩,
  ⟨13, 22, 6, 11, 4⟩,
  ⟨20, 29, 27, 33, 31⟩,
  ⟨19, 9, 15, 2, 21⟩,
  ⟨26, 33, 16, 15, 14⟩,
  ⟨20, 31, 15, 23, 28⟩,
  ⟨16, 12, 25, 21, 8⟩,
  ⟨15, 23, 28, 26, 11⟩]

theorem nesting34 : ∃ blocks, IsNesting 34 blocks := by
  exact ⟨develop 34 17 base34, check_sound (by decide)⟩

theorem problem48 :
    (∃ blocks, IsNesting 10 blocks) ∧
    (∃ blocks, IsNesting 12 blocks) ∧
    (∃ blocks, IsNesting 14 blocks) ∧
    (∃ blocks, IsNesting 16 blocks) ∧
    (∃ blocks, IsNesting 20 blocks) ∧
    (∃ blocks, IsNesting 22 blocks) ∧
    (∃ blocks, IsNesting 28 blocks) ∧
    (∃ blocks, IsNesting 34 blocks) :=
  ⟨nesting10, nesting12, nesting14, nesting16, nesting20, nesting22, nesting28, nesting34⟩

end P4Nesting
