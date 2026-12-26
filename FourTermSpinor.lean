import Std

/-!
# The four-term spinor and its degree-two kernel

Check with `lean +leanprover/lean4:v4.36.0 FourTermSpinor.lean`.

For the kernel calculation we order the basis by blocks A = (0,1,6,7)
and B = (2,3,4,5), with A before B. In the action on forms we instead
list letters in numerical order. In both calculations a true sign bit
denotes a minus sign.
-/

namespace FourTermSpinor
open Lean.Grind

abbrev Word := List Nat
abbrev Block := Fin 4 → Nat

def A : Block
  | 0 => 0 | 1 => 1 | 2 => 6 | 3 => 7

def B : Block
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5

def top (s : Block) : Word := [s 0, s 1, s 2, s 3]

def pair (s : Block) : Fin 6 → Word
  | 0 => [s 0, s 1] | 1 => [s 0, s 2] | 2 => [s 0, s 3]
  | 3 => [s 1, s 2] | 4 => [s 1, s 3] | 5 => [s 2, s 3]

def triple (s : Block) : Fin 4 → Word
  | 0 => [s 0, s 1, s 2] | 1 => [s 0, s 1, s 3]
  | 2 => [s 0, s 2, s 3] | 3 => [s 1, s 2, s 3]

def mixed (i j : Fin 4) : Word := [A i, B j]
def outA (k : Fin 6) : Word := top A ++ pair B k
def outMixed (i j : Fin 4) : Word := triple A i ++ triple B j
def outB (k : Fin 6) : Word := pair A k ++ top B

/-- All length-k subsequences in the given basis order. -/
def choose : Nat → Word → List Word
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

def basis (k : Nat) := choose k (top A ++ top B)

def blocks (left : Fin 6 → Word) (middle : Fin 4 → Fin 4 → Word)
    (right : Fin 6 → Word) : List Word :=
  (List.finRange 6).map left ++
  (List.finRange 4).flatMap (fun i => (List.finRange 4).map (middle i)) ++
  (List.finRange 6).map right

theorem input_basis : (basis 2).Perm (blocks (pair A) mixed (pair B)) := by decide
theorem output_basis : (basis 6).Perm (blocks outA outMixed outB) := by decide

def spinor : List Word :=
  [[0,1,2,3], [0,1,4,5], [2,3,6,7], [4,5,6,7]]

/-- To read the coefficient of a target in a left wedge, move each
    required letter to the front and remove it. Its zero-based position
    counts the transpositions. The Boolean records an odd total. -/
def strip : Word → Word → Option (Bool × Word)
  | [], w => some (false, w)
  | i :: is, w =>
    if i ∈ w then
      (strip is (w.erase i)).map fun (odd, rest) =>
        (odd ^^ (w.idxOf i % 2 == 1), rest)
    else none

/- On forms letters 0,...,3 denote x and 4,...,7 denote y. A vector
   contracts the corresponding x. A covector wedges its y on the left,
   crossing exactly the letters smaller than its index. -/
def actLetter (i : Nat) (w : Word) : Option (Bool × Word) :=
  if i < 4 then strip [i] w
  else if i ∈ w then none
  else
    let smaller := w.takeWhile (· < i)
    some (smaller.length % 2 == 1, smaller ++ i :: w.drop smaller.length)

def act : Word → Word → Option (Bool × Word)
  | [], w => some (false, w)
  | i :: is, w => do
    let (s, u) ← act is w
    let (t, v) ← actLetter i u
    return (s ^^ t, v)

/-- In spinor order the four images of the volume form are 1, -Q, -P, PQ.
    In the last term moving 6,7 past 2,3,4,5 makes eight transpositions. -/
theorem realization : spinor.map (fun t => act t [0,1,2,3]) =
    [some (false, []), some (true, top B), some (true, top A),
      some (false, [0,1,2,3,4,5,6,7])] := by decide

def contributors (w : Word) : List (Bool × Word) :=
  spinor.filterMap (fun term => strip term w)

/- A rank certificate for each nontrivial degree. Delete zero and
   repeated rows of the signed matrix. If the remaining rows use
   disjoint sets of input words, any one entry per row gives a
   diagonal minor with entries ±1. -/
def rows (k : Nat) : List (List (Bool × Word)) :=
  ((basis (k + 4)).map contributors).eraseDups.filter (!·.isEmpty)

def supports (k : Nat) : List Word :=
  (rows k).flatten.map Prod.snd

theorem rank_certificate :
    (List.range 5).map (fun k => (rows k).length) = [1,8,18,8,1] ∧
    ∀ k : Fin 5, (supports k).Nodup ∧ (∀ u ∈ supports k, u ∈ basis k) := by
  decide

def perm (i : Fin 4) : Fin 4 := i + 2

theorem involution : ∀ i, perm (perm i) = i := by decide

theorem signed_A : ∀ k, contributors (outA k) =
    if k = 0 ∨ k = 5 then [(false, pair A 5), (false, pair A 0)] else [] := by decide

theorem signed_mixed : ∀ i j, contributors (outMixed i j) =
    [(false, mixed (perm i) (perm j))] := by decide

theorem signed_B : ∀ k, contributors (outB k) =
    if k = 0 ∨ k = 5 then [(false, pair B 5), (false, pair B 0)] else [] := by decide

variable {R : Type} [AddCommGroup R]

/-- Only the values of c on the degree-two basis are used. -/
def wedge (c : Word → R) (w : Word) : R :=
  (contributors w).foldr (fun (odd, u) acc => (if odd then -c u else c u) + acc) 0

def internal (c : Word → R) (s : Block) : R := c (pair s 0) + c (pair s 5)

theorem wedge_A (c : Word → R) (k : Fin 6) :
    wedge c (outA k) = if k = 0 ∨ k = 5 then internal c A else 0 := by
  unfold wedge
  rw [signed_A]
  split <;> simp [internal, AddCommMonoid.add_zero]
  exact AddCommMonoid.add_comm _ _

theorem wedge_mixed (c : Word → R) (i j : Fin 4) :
    wedge c (outMixed i j) = c (mixed (perm i) (perm j)) := by
  simp [wedge, signed_mixed, AddCommMonoid.add_zero]

theorem wedge_B (c : Word → R) (k : Fin 6) :
    wedge c (outB k) = if k = 0 ∨ k = 5 then internal c B else 0 := by
  unfold wedge
  rw [signed_B]
  split <;> simp [internal, AddCommMonoid.add_zero]
  exact AddCommMonoid.add_comm _ _

theorem kernel_iff (c : Word → R) :
    (∀ w ∈ basis 6, wedge c w = 0) ↔
    internal c A = 0 ∧ (∀ i j, c (mixed i j) = 0) ∧ internal c B = 0 := by
  have h : ∀ w, w ∈ basis 6 ↔ w ∈ blocks outA outMixed outB :=
    fun _ => output_basis.mem_iff
  simp only [h, blocks, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, List.mem_finRange, true_implies,
    wedge_A, wedge_mixed, wedge_B]
  constructor
  · rintro ⟨⟨ha, hm⟩, hb⟩
    refine ⟨by simpa using ha 0, ?_, by simpa using hb 0⟩
    intro i j
    simpa only [involution] using hm (perm i) (perm j)
  · rintro ⟨ha, hm, hb⟩
    exact ⟨⟨fun k => by simp [ha], fun i j => hm _ _⟩, fun k => by simp [hb]⟩

#print axioms rank_certificate
#print axioms realization
#print axioms kernel_iff
end FourTermSpinor
