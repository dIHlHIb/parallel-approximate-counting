import Core
/-! Rational slopes, the two interval estimates and counting steps up to a stop. -/
namespace Counting
noncomputable section

def point (p d j : Nat) : Pair := ⟨p*j/d, j - p*j/d⟩

theorem round_le {p d j : Nat} (l : p < d) : p*j/d ≤ j := by
  have a := Nat.mul_le_mul_right j (Nat.le_of_lt l)
  rw [Nat.mul_comm d] at a
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).2
  rw [Nat.succ_mul]
  omega

theorem round_bounds {p d j : Nat} (l : p < d) :
    (p*j/d)*d ≤ p*j ∧ p*j < (p*j/d)*d+d := by
  have a := Nat.div_add_mod (p*j) d
  rw [Nat.mul_comm d] at a
  have := Nat.mod_lt (p*j) (by omega : 0 < d)
  omega

def digital (p d : Nat) (u : 0 < p) (v : p < d) : Path where
  pt := point p d
  bit j := decide (p*j/d < p*(j+1)/d)
  size j := by
    have := round_le (j:=j) v
    simp only [Pair.h,point]
    omega
  walk j := by
    have a := round_le (j:=j) v
    have b := round_bounds (j:=j) v
    have c := round_bounds (j:=j+1) v
    rw [Nat.mul_succ p j] at c
    have i : p*j/d ≤ p*(j+1)/d := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).2
      rw [Nat.mul_succ]
      omega
    have h : p*(j+1)/d ≤ p*j/d+1 := by
      apply Nat.le_of_not_gt
      intro bad
      have e := Nat.mul_le_mul_right d (show p*j/d+2 ≤ p*(j+1)/d by omega)
      rw [Nat.add_mul,Nat.two_mul] at e
      rw [Nat.mul_succ p j] at e
      omega
    by_cases e : p*j/d < p*(j+1)/d
    · simp [e,addBit,point]; omega
    simp [e,addBit,point]; omega
  cover x := by
    refine ⟨d*x.h,?_⟩
    have a : p*(d*x.h)/d=p*x.h := by
      rw [Nat.mul_left_comm,Nat.mul_div_cancel_left _ (by omega : 0 < d)]
    have b := Nat.mul_le_mul_right x.h u
    have c := Nat.mul_le_mul_right x.h v
    rw [Nat.one_mul] at b
    rw [Nat.succ_mul] at c
    simp only [Fits,point,a]
    unfold Pair.h at *
    omega

variable {p d : Nat} {u : 0 < p} {v : p < d}

theorem tight_interval {x : Pair} (h : x = (digital p d u v).pt x.h) :
    x.a*d ≤ p*x.h ∧ p*x.h < x.a*d+d := by
  have e : x.a = p*x.h/d := congrArg Pair.a h
  have b := round_bounds (j:=x.h) v
  rw [← e] at b
  exact b

theorem loose_interval {x : Pair} {B : Nat}
    (h : rank (digital p d u v) x - x.h ≤ B) :
    x.a*d ≤ p*x.h+(B+1)*d ∧ p*x.h ≤ x.a*d+(B+1)*d := by
  let P := digital p d u v
  let j := rank P x
  have a : x.a ≤ p*j/d ∧ x.z ≤ j-p*j/d := (ranked P x).1
  have b := round_bounds (j:=j) v
  have c : x.h ≤ j := dominates P x
  have e : j ≤ x.h+B := by change j-x.h ≤ B at h; omega
  have i := Nat.mul_le_mul_left p e
  rw [Nat.mul_add] at i
  have l := Nat.mul_le_mul_right B (Nat.le_of_lt v)
  rw [Nat.mul_comm d B] at l
  have m := Nat.mul_le_mul_left p c
  have r := Nat.mul_le_mul_right d a.1
  have q := round_le (j:=j) v
  have t := Nat.mul_le_mul_right d (show p*j/d ≤ x.a+B by unfold Pair.h at *; omega)
  rw [Nat.add_mul] at t
  rw [Nat.succ_mul]
  omega

theorem charge_count {f : Nat → Nat} {k} (h : ∀ i, i < k → f i ≤ 1) :
    total k f ≤ k := by
  have := sum_le (k:=k) (f:=f) (g:=fun _ => 1) h
  simpa [sum_const] using this

def hits (a : Nat → Nat) (m t : Nat) := if m < a t then 1 else 0

theorem interval_bound {u a : Nat → Nat} {k}
    (rise : ∀ t, u (t+1) ≤ u t + a t) (cap : ∀ t, a t ≤ k) (b l m : Nat) :
    u (b+l) ≤ u b + m*l + k*total l (fun j => hits a m (b+j)) := by
  induction l with
  | zero => simp [total]
  | succ l ih =>
    rw [Nat.add_succ, Nat.mul_succ m, total,Nat.mul_add]
    have := rise (b+l)
    have := cap (b+l)
    unfold hits at ih ⊢
    split <;> simp <;> omega

variable {w : Nat}

theorem active_bound (P : Program w) (f : Nat → Path) (k s t) :
    active P f k s t ≤ k := by
  apply charge_count
  intro i _
  unfold charge
  split <;> omega

-- Every crossing pays for many exceptional steps. The interval terminates
-- just before the first hit when T is chosen as that hitting time.
theorem hit_cost (P : Program w) (f : Nat → Path) {k s T m X}
    (stop : m*T+X ≤ potential P f k s T) :
    X ≤ k * total T (hits (active P f k s) m) := by
  have h := interval_bound (growth P f k s) (active_bound P f k s) 0 T m
  have z (i) : rank (f i) (val P f 0 i) ≤ 0 := by
    apply (ranked _ _).2
    simp [val,trace,P.init,Fits]
  have a := sum_le (k:=k) (f:=fun i => rank (f i) (val P f 0 i) - s)
    (g:=fun _ => 0) fun i _ => by simp only; have := z i; omega
  rw [sum_const,Nat.mul_zero] at a
  change potential P f k s 0 ≤ 0 at a
  simp only [Nat.zero_add] at h
  change potential P f k s T ≤ potential P f k s 0 + m*T +
    k*total T (hits (active P f k s) m) at h
  omega

theorem before_stop (P : Program w) (f : Nat → Path) {k s t m X Y}
    (floor : m*t ≤ score P k t (trace P f t)+Y)
    (pre : potential P f k s t ≤ m*t+X) :
    total k (fun i => rank (f i) (val P f t i) - (val P f t i).h) ≤ X+k*s+Y := by
  have := packing_budget P f k s t
  omega

theorem late_cost (P : Program w) (f : Nat → Path) {k s b l m X Y}
    (pre : potential P f k s b ≤ (m+1)*b+X)
    (goal : (m+1)*(b+l) ≤ score P k (b+l) (trace P f (b+l))+Y) :
    l ≤ X+k*s+Y+k*total l (fun j => hits (active P f k s) m (b+j)) := by
  have := interval_bound (growth P f k s) (active_bound P f k s) b l m
  have := packing_budget P f k s (b+l)
  rw [Nat.mul_add, Nat.succ_mul m l] at goal
  omega

-- If the images of all accepted indices under multiplication by h
-- differ by at most L, then counting their cardinality costs at most L+h.
theorem count_span {f : Nat → Nat} {n h L : Nat}
    (bits : ∀ i, i<n → f i ≤ 1)
    (bound : ∀ i j, i<n → j<n → f i=1 → f j=1 → i*h ≤ j*h+L) :
    total n f*h ≤ L+h := by
  by_cases ex : ∃ i, i<n ∧ f i=1
  · obtain ⟨a,⟨ha,one⟩,low⟩ := least ex
    have lowcount (t) (ht : t≤n) : total t f + a ≤ t ∨ total t f = 0 := by
      induction t with
      | zero => right; rfl
      | succ t ih =>
        have p := bits t ht
        have b := ih (by omega)
        rw [total]
        by_cases e : f t = 1
        · have := low t ⟨ht,e⟩; omega
        omega
    suffices k : ∀ t, t≤n → total t f*h ≤ L+h from k n (by omega)
    intro t ht
    induction t with
    | zero => simp [total]
    | succ t ih =>
      have p := bits t ht
      have b := ih (by omega)
      by_cases e : f t=1
      · have c := bound t a ht ha e one
        have l : total t f + a ≤ t := by
          have := lowcount t (by omega)
          have := low t ⟨ht,e⟩
          omega
        have r := Nat.mul_le_mul_right h l
        rw [Nat.add_mul] at r
        rw [total,e,Nat.succ_mul]
        omega
      rw [total,show f t = 0 by omega,Nat.add_zero]
      exact b
  · have z := sum_le (k:=n) (f:=f) (g:=fun _ => 0) fun i hi => by
      have a := bits i hi
      have b : f i ≠ 1 := fun e => ex ⟨i,hi,e⟩
      simp only
      omega
    rw [sum_const,Nat.mul_zero] at z
    rw [show total n f=0 by omega,Nat.zero_mul]
    omega

-- Sample p = (n+i)/(4n) for 0 <= i < 2n. These cardinality bounds
-- are respectively 3/h and 5(B+1)/h after dividing by 2n.
theorem tight_count {x : Pair} {n : Nat} (le : x.h ≤ n) {f : Nat → Nat}
    (bits : ∀ i, i<2*n → f i ≤ 1)
    (onPath : ∀ i, i<2*n → f i=1 → x=point (n+i) (4*n) x.h) :
    total (2*n) f*x.h ≤ 3*(2*n) := by
  have int (i) (hi : i<2*n) (e : f i=1) :
      x.a*(4*n) ≤ (n+i)*x.h ∧ (n+i)*x.h < x.a*(4*n)+4*n :=
    tight_interval (p:=n+i) (d:=4*n) (u:=by omega) (v:=by omega) (onPath i hi e)
  refine Nat.le_trans (show total (2*n) f*x.h ≤ 4*n+x.h from ?_) (by omega)
  apply count_span bits
  intro i j hi hj a b
  have r := int i hi a
  have l := int j hj b
  rw [Nat.add_mul] at r l
  omega

theorem loose_count {x : Pair} {n B : Nat} (le : x.h ≤ n) {f : Nat → Nat}
    (bits : ∀ i, i<2*n → f i ≤ 1)
    (close : ∀ i, (hi : i<2*n) → f i=1 →
      rank (digital (n+i) (4*n) (by omega) (by omega)) x - x.h ≤ B) :
    total (2*n) f*x.h ≤ 5*((B+1)*(2*n)) := by
  refine Nat.le_trans (show total (2*n) f*x.h ≤ 2*((B+1)*(4*n))+x.h from ?_) ?_
  · apply count_span bits
    intro i j hi hj a b
    have r := loose_interval (close i hi a)
    have l := loose_interval (close j hj b)
    rw [Nat.add_mul n i] at r
    rw [Nat.add_mul n j] at l
    omega
  rw [Nat.succ_mul B, Nat.succ_mul B, Nat.mul_left_comm B 4, Nat.mul_left_comm B 2]
  omega

end
#print axioms tight_count
#print axioms loose_count
#print axioms digital
#print axioms tight_interval
#print axioms loose_interval
#print axioms before_stop
#print axioms hit_cost
#print axioms late_cost
end Counting
