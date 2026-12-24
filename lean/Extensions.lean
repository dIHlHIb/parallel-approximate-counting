import Packing
import Upper

namespace Counting.Extensions
noncomputable section
/-- Bounds on signed changes from a reset, even if an original label falls. -/
theorem reset (P : Path) (base now : Pair) :
    let F := rank P (sub now base)
    let D := F + base.h - now.h
    now.h + D = F + base.h ∧
    (sub now base).h + D ≥ F ∧
    now.a ≤ (P.pt F).a + base.a ∧ (P.pt F).a + base.a ≤ now.a + D := by
  have h := (ranked P (sub now base)).1
  have s := P.size (rank P (sub now base))
  dsimp only
  unfold Fits at h
  unfold Pair.h at *
  simp only [sub] at *
  omega

theorem path_mono (P : Path) {i j} (h : i ≤ j) : Fits (P.pt i) (P.pt j) := by
  induction h with
  | refl => simp [Fits]
  | @step j _ ih =>
    rw [P.walk]
    cases q : P.bit j <;> simp [Fits, addBit] at * <;> omega

/-- A forced positive sign at the balance boundary raises at most to this cap. -/
theorem forced (P : Path) (x y : Pair) (cap : Nat)
    (step : Fits y (addBit x true)) (a : x.a + 1 ≤ (P.pt cap).a) :
    rank P y ≤ max (rank P x) cap := by
  have h := (ranked P x).1
  have l := path_mono P (Nat.le_max_left (rank P x) cap)
  have r := path_mono P (Nat.le_max_right (rank P x) cap)
  apply (ranked P y).2
  simp [Fits, addBit] at *
  omega

/-- The unweighted part of the last-boundary argument for strict streams. -/
theorem last_low (F hit : Nat → Nat) (n s loss : Nat) (lt : s < n)
    (initial : 2*F s ≤ s+loss) (first : F (s+1) ≤ F s + 1)
    (later : ∀ j, s < j → j<n → F (j+1) ≤ F j + hit j)
    (finish : 2*n ≤ 3*F n) :
    4*n ≤ 3*s + 3*loss + 6 + 6 * total (n-(s+1)) (fun j => hit (s+1+j)) := by
  have aux : ∀ b, s+1+b ≤ n → F (s+1+b) ≤ F (s+1)+total b (fun j => hit (s+1+j)) := by
    intro b
    induction b with
    | zero => simp [total]
    | succ b ih =>
      intro h
      have q := ih (by omega)
      have e := later (s+1+b) (by omega) (by omega)
      simp only [total]
      rw [show s+1+b.succ=s+1+b+1 by omega]
      omega
  have hh := aux (n-(s+1)) (by omega)
  rw [show s+1+(n-(s+1))=n by omega] at hh
  omega

/-- Two relative rounding errors in shifted coordinates, plus all ignored updates. -/
theorem strict_diameter {n a r first extra omitted : Nat}
    (boundary : 2*n < 3*a+3) (pos : 0<r) (fits : a+2*r ≤ n)
    (skips : omitted ≤ 2*(n-a-2*r)) :
    let z := Upper.rounded r (Upper.rounded r first+extra)
    let actual := first + extra + omitted
    z ≤ actual ∧ 3*actual ≤ 3*z + 2*n := by
  have := Upper.loss pos first
  have h := Upper.loss pos (Upper.rounded r first+extra)
  dsimp only
  omega

/-- Surplus is measured in thirds. The previous surplus absorbs three losses. -/
theorem track_prefix {t P r h used : Nat}
    (reserve : t + 3*P ≤ 3*h)
    (small : 9*r ≤ 2*P) (during : used ≤ P) :
    t+used ≤ 3*(h-3*r) := by
  omega

theorem signed_midpoint (n x lo : Nat) (a : lo ≤ x) (b : 3*x ≤ 3*lo+2*n) :
    let truth : Int := (x:Int) - n
    let tripleEstimate : Int := 3*((lo:Int)-n)+n
    (-(n:Int) ≤ tripleEstimate-3*truth ∧ tripleEstimate-3*truth ≤ (n:Int)) := by
  dsimp only
  omega

#print axioms reset
#print axioms forced
#print axioms last_low
#print axioms strict_diameter
#print axioms track_prefix
#print axioms signed_midpoint
end
end Counting.Extensions
