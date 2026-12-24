import Core
/- Finite product counting. All inequalities use integer mass before division. -/
namespace Counting
namespace FiniteGrid
abbrev V := Nat → Nat

def put (a : Nat) (x : V) : V
  | 0 => a
  | j+1 => x j

def mass (d : Nat) : Nat → (V → Nat) → Nat
  | 0, f => f (fun _ => 0)
  | k+1, f => total d fun a => mass d k (fun x => f (put a x))

def product : Nat → V → Nat
  | 0, _ => 1
  | k+1, f => f 0 * product k (fun j => f (j+1))

theorem scaled (c n : Nat) (f : Nat → Nat) :
    total n (fun j => c * f j) = c * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.mul_add]

theorem mono {k d} {f g : V → Nat}
    (h : ∀ x, (∀ i, i < k → x i < d) → f x ≤ g x) :
    mass d k f ≤ mass d k g := by
  induction k generalizing f g with
  | zero => exact h _ (by intro i hi; omega)
  | succ k ih =>
    simp only [mass]
    apply sum_le
    intro a ha
    apply ih
    intro x hx
    apply h
    intro i hi
    cases i with
    | zero => exact ha
    | succ j => exact hx j (by omega)

theorem mult (k d c : Nat) (f : V → Nat) :
    mass d k (fun x => c * f x) = c * mass d k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [mass]
    rw [← scaled]
    apply congrArg (total d)
    funext a
    exact ih (fun x => f (put a x))

theorem plus (d k : Nat) (f g : V → Nat) :
    mass d k (fun x => f x + g x) = mass d k f + mass d k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [mass]
    rw [← sum_add]
    apply congrArg (total d)
    funext a
    exact ih (fun x => f (put a x)) (fun x => g (put a x))

theorem exchange (d k w : Nat) (f : V → Nat → Nat) :
    mass d k (fun x => total w (f x)) = total w (fun j => mass d k (fun x => f x j)) := by
  induction w with
  | zero =>
    simp only [total]
    induction k with
    | zero => rfl
    | succ k ih => simp only [mass,ih,sum_const,Nat.mul_zero]
  | succ w ih =>
    simp only [total]
    rw [plus,ih]

theorem factor (k d : Nat) (f : Nat → Nat → Nat) :
    mass d k (fun x => product k (fun i => f i (x i))) =
    product k (fun i => total d (f i)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [mass,product,put]
    conv =>
      lhs
      arg 2
      ext a
      rw [mult,ih (fun i => f (i+1)),Nat.mul_comm]
    rw [scaled,Nat.mul_comm]

theorem term (w i : Nat) (h : i<w) (f : V) : f i ≤ total w f := by
  induction w with
  | zero => omega
  | succ w ih =>
    simp only [total]
    by_cases e : i=w
    · rw [e]; omega
    have := ih (by omega)
    omega

/-- A state or subset may be selected adversarially after seeing all slopes. -/
theorem selection (k d w : Nat) (choose : V → Fin w)
    (f : Nat → Nat → Nat → Nat) :
    mass d k (fun x => product k (fun i => f (choose x).val i (x i))) ≤
      total w (fun j => product k (fun i => total d (f j i))) := by
  have hh : ∀ x : V, product k (fun i => f (choose x).val i (x i)) ≤
      total w (fun j => product k (fun i => f j i (x i))) :=
    fun x => term w (choose x).val (choose x).isLt
      (fun j => product k (fun i => f j i (x i)))
  apply Nat.le_trans (mono (d:=d) (k:=k) (fun x _ => hh x))
  rw [exchange d k w (fun x j => product k (fun i => f j i (x i)))]
  apply sum_le
  intro j _
  exact Nat.le_of_eq (factor k d (f j))

/-- If a crossing requires c pre-stop events, bound the mass of crossings. -/
theorem crossing (k d n c : Nat) (hit : V → Nat) (events : V → Nat → Nat)
    (bound : V)
    (need : ∀ x, (∀ i, i < k → x i < d) → c * hit x ≤ total n (events x))
    (localBound : ∀ t, t<n → mass d k (fun x => events x t) ≤ bound t) :
    c * mass d k hit ≤ total n bound := by
  rw [← mult]
  apply Nat.le_trans (mono need)
  rw [exchange]
  exact sum_le localBound

#print axioms factor
#print axioms selection
#print axioms exchange
#print axioms crossing
end FiniteGrid
end Counting
