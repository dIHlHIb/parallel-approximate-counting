import Width
import Packing
import Grid
import Upper
import Extensions

-- The number of ones in coordinate j among the first t vectors of x.
namespace Width
open Counting Two
def count (x : Nat → Word) (j : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => count x j t + (x t j).toNat

-- Every input has a run, and the first entry of its pair is the true count.
theorem covers {w} (P : Machine w) (x : Nat → Word) (t : Nat) :
    ∃ q cs, Runs P t q cs ∧ ∀ j, (cs j).a = count x j t := by
  induction t with
  | zero => exact ⟨_,_,.base,fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨q,cs,h,e⟩ := ih
    refine ⟨_,_,h.step (x t),fun j => ?_⟩
    simp only [count,← e j,extended,addBit]
    cases x t j <;> simp

-- The error n/3 = 2b is attained by this machine. After 12 rounds of
-- zeros (b = 2) it answers 4 for the first stream, whose count is 0.
def zeros : Nat → Word := fun _ _ => false
def state : Nat → Fin (4*(3*2+1))
  | 0 => (machine 2).start
  | t+1 => (machine 2).gate t (state t) (zeros t)
theorem extreme : (decode 2 (unpack (state 12))).1 = 2*4 ∧ count zeros 0 12 = 0 := by
  decide
end Width

-- Reports for the results not reported in their own file.
#print axioms Width.covers
#print axioms Width.extreme
#print axioms Counting.sum_le
#print axioms Counting.sum_add
#print axioms Counting.sum_const
#print axioms Counting.sub_step
#print axioms Counting.least
#print axioms Counting.ranked
#print axioms Counting.dominates
#print axioms Counting.recombine
#print axioms Counting.score_split
#print axioms Counting.prefix_floor
#print axioms Counting.traced
#print axioms Counting.Extensions.path_mono
#print axioms Counting.FiniteGrid.scaled
#print axioms Counting.FiniteGrid.mono
#print axioms Counting.FiniteGrid.mult
#print axioms Counting.FiniteGrid.plus
#print axioms Counting.FiniteGrid.term
#print axioms Counting.round_le
#print axioms Counting.round_bounds
#print axioms Counting.charge_count
#print axioms Counting.interval_bound
#print axioms Counting.active_bound
#print axioms Counting.count_span
#print axioms Counting.length_eq
#print axioms Counting.attain_some
#print axioms Counting.witness
#print axioms Counting.minimal
#print axioms Counting.hasState
#print axioms Counting.live_pad
#print axioms Counting.unchanged
#print axioms Counting.faithful
#print axioms Two.bit
#print axioms Two.bounded
#print axioms Two.leftRun
#print axioms Two.rightRun
#print axioms Two.rounded
#print axioms Upper.extremes
#print axioms Upper.loss
