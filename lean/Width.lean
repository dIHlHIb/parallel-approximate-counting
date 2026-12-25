import Semantics
import Two

-- Part I, Section 1. A free-clock machine with one finite register.
namespace Width
open Counting Two

def pack {b} (u : State b) : Fin (4*(3*b+1)) :=
  ⟨4*u.2.val+u.1.val,by omega⟩
def unpack {b} (i : Fin (4*(3*b+1))) : State b :=
  (⟨i.val%4,by omega⟩,⟨i.val/4,by omega⟩)
theorem roundtrip {b} (u : State b) : unpack (pack u) = u := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [unpack,pack] <;> omega

def machine (b : Nat) : Machine (4*(3*b+1)) where
  start := pack (Two.start b)
  gate t i x := pack (
    if t < 3*b then left b (unpack i) (x 0,x 1)
    else if t = 3*b then switch b (unpack i) (x 0,x 1)
    else right b (unpack i) (x 0,x 1))

def Tracks (b t : Nat) (u : State b) (cs : Nat → Counting.Pair) : Prop :=
  (t ≤ 3*b → u.2.val = (cs 0).a) ∧
  (3*b < t →
    u.1.val*b ≤ (cs 0).a ∧ (cs 0).a ≤ u.1.val*b+b+(t-3*b) ∧
    u.2.val ≤ (cs 1).a ∧ (cs 1).a ≤ u.2.val+3*b ∧ u.2.val ≤ t-3*b)

theorem track {b t i cs} (h : Runs (machine b) t i cs) (ht : t ≤ 6*b) :
    Tracks b t (unpack i) cs := by
  induction h with
  | base =>
    simp only [machine,roundtrip]
    unfold Tracks Two.start initial
    simp
  | @step t i cs h x ih =>
    obtain ⟨l,r⟩ := ih (by omega)
    have l0 := length_eq h 0
    have l1 := length_eq h 1
    unfold Counting.Pair.h at l0 l1
    simp only [machine,roundtrip]
    have step (j : Nat) : (cs j).a ≤ (extended cs x j).a ∧
        (extended cs x j).a ≤ (cs j).a + 1 := by
      unfold extended addBit; split <;> simp
    have add (j : Nat) : (extended cs x j).a = (cs j).a + (x j).toNat := by
      unfold extended addBit; cases x j <;> simp
    have := step 0
    have := step 1
    unfold Tracks
    by_cases a : t < 3*b
    · rw [if_pos a]; have := l (by omega)
      simp only [left,inc,add]
      have := bit (x 0)
      omega
    rw [if_neg a]
    by_cases e : t = 3*b
    · rw [if_pos e]; have u := l (by omega)
      have := rounded b (unpack i).2.val (by omega)
      simp only [switch,inc,add 1]
      have := bit (x 1)
      omega
    rw [if_neg e]
    obtain ⟨a1,a2,a3,a4,a5⟩ := r (by omega)
    simp only [right,inc,add 1]
    have := bit (x 1)
    omega

def Accurate {w} (P : Machine w) (n : Nat) (read : Fin w → Nat × Nat) :=
  ∀ i cs, Runs P n i cs →
    let z := read i
    (3*z.1 ≤ 6*(cs 0).a + 2*n ∧ 6*(cs 0).a ≤ 3*z.1 + 2*n) ∧
    (3*z.2 ≤ 6*(cs 1).a + 2*n ∧ 6*(cs 1).a ≤ 3*z.2 + 2*n)

theorem twoStream (b : Nat) (hb : 0 < b) :
    Accurate (machine b) (6*b) (fun i => decode b (unpack i)) := by
  intro i cs run
  have h := (track run (by omega)).2 (by omega)
  dsimp only [decode]
  omega

-- For every reciprocal constant 1/q there are arbitrarily long
-- streams on which the width is strictly below (n/q)^2.
theorem noQuadratic (q N : Nat) :
    ∃ n w, N < n ∧ w*(q*q) < n*n ∧
      ∃ P : Machine w, ∃ read, Accurate P n read := by
  let b := q*q+N+1
  have bpos : 0 < b := by unfold b; omega
  refine ⟨6*b,4*(3*b+1),by unfold b; omega,?_,_,_,twoStream b bpos⟩
  have h := Nat.mul_le_mul_left (4*(3*b+1)) (show q*q ≤ b by unfold b; omega)
  apply Nat.lt_of_le_of_lt h
  rw [show 6*b*(6*b) = (36*b)*b by
        rw [← Nat.mul_assoc, Nat.mul_right_comm 6 b 6, Nat.mul_assoc 6 6 b]]
  exact Nat.mul_lt_mul_of_pos_right (by omega) bpos
#print axioms roundtrip
#print axioms track
#print axioms twoStream
#print axioms noQuadratic
end Width
