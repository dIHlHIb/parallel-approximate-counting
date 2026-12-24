import Std
/-!
The path adversary and the extremal-prefix argument.
Time runs forward. A label is a pair of lower bounds on ones and zeros.
The suffix construction is valid even for labels that are not exact.
-/
namespace Counting

def total : (k : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | k+1, f => total k f + f k

theorem sum_le {f g : Nat → Nat} {k} (h : ∀ i, i < k → f i ≤ g i) :
    total k f ≤ total k g := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [total]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h k (by omega))

theorem sum_add (k) (f g : Nat → Nat) :
    total k (fun i => f i + g i) = total k f + total k g := by
  induction k <;> simp only [total, *] <;> omega

theorem sum_const (k a) : total k (fun _ => a) = k*a := by
  induction k <;> simp [total, Nat.succ_mul, *]

structure Pair where
  a : Nat
  z : Nat
  deriving DecidableEq

def Pair.h (p : Pair) := p.a + p.z

def Fits (p q : Pair) : Prop := p.a ≤ q.a ∧ p.z ≤ q.z

def addBit (q : Pair) (b : Bool) : Pair :=
  if b then ⟨q.a+1,q.z⟩ else ⟨q.a,q.z+1⟩

def sub (q p : Pair) : Pair := ⟨q.a-p.a,q.z-p.z⟩

theorem sub_step {x y : Pair} {b} (h : Fits y (addBit x b)) (p : Pair) :
    Fits (sub y p) (addBit (sub x p) b) := by
  cases b <;> simp [Fits, addBit, sub] at * <;> omega

structure Path where
  pt : Nat → Pair
  bit : Nat → Bool
  size : ∀ j, (pt j).h = j
  walk : ∀ j, pt (j+1) = addBit (pt j) (bit j)
  cover : ∀ p, ∃ j, Fits p (pt j)

open Classical
noncomputable section

-- A least witness using only the well ordering of the naturals.
theorem least {P : Nat → Prop} (h : ∃ j, P j) :
    ∃ j, P j ∧ ∀ l, P l → j ≤ l := by
  obtain ⟨j,hj⟩ := h
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases b : ∃ l, l < j ∧ P l
    · obtain ⟨l,lt,pl⟩ := b
      exact ih l lt pl
    exact ⟨j,hj,fun l pl => Nat.le_of_not_gt fun lt => b ⟨l,lt,pl⟩⟩

def rank (P : Path) (p : Pair) := Classical.choose (least (P.cover p))

theorem ranked (P : Path) (p : Pair) :
    Fits p (P.pt (rank P p)) ∧ ∀ j, Fits p (P.pt j) → rank P p ≤ j :=
  Classical.choose_spec (least (P.cover p))

theorem dominates (P : Path) (p : Pair) : p.h ≤ rank P p := by
  have h := (ranked P p).1
  have e := P.size (rank P p)
  unfold Fits at h
  unfold Pair.h at *
  omega

def play (P : Path) (p : Pair) : Bool :=
  if p = P.pt (rank P p) then P.bit (rank P p)
  else decide (p.a < (P.pt (rank P p)).a)

def charge (P : Path) (p : Pair) (s : Nat) : Nat :=
  if p = P.pt p.h ∧ s ≤ p.h then 1 else 0

theorem drift {P : Path} {x y : Pair} (s)
    (h : Fits y (addBit x (play P x))) :
    rank P y - s ≤ rank P x - s + charge P x s := by
  have r := (ranked P x).1
  have u := (ranked P y).2
  unfold play at h
  unfold charge
  by_cases e : x = P.pt (rank P x)
  · rw [if_pos e] at h
    have eq : x.h = rank P x := (congrArg Pair.h e).trans (P.size _)
    have a := u (rank P x + 1) (by
      rw [P.walk]
      exact (congrArg (fun z => Fits y (addBit z (P.bit (rank P x)))) e).mp h)
    rw [eq]
    by_cases small : s ≤ rank P x
    · rw [if_pos ⟨e,small⟩]; omega
    rw [if_neg (fun h => small h.2)]; omega
  · rw [if_neg e] at h
    have ne : x.a ≠ (P.pt (rank P x)).a ∨ x.z ≠ (P.pt (rank P x)).z := by
      generalize P.pt (rank P x) = y at *
      cases x
      cases y
      simp_all only [Pair.mk.injEq]
      omega
    have a := u (rank P x) (by
      unfold Fits at *
      by_cases b : x.a < (P.pt (rank P x)).a
      · simp [b,addBit] at h; omega
      simp [b,addBit] at h; omega)
    omega

abbrev Word := Nat → Bool

structure Program (w : Nat) where
  start : Fin w
  gate : Nat → Fin w → Word → Fin w
  label : Nat → Fin w → Nat → Pair
  init : ∀ i, label 0 start i = ⟨0,0⟩
  step : ∀ t q b i, Fits (label (t+1) (gate t q b) i) (addBit (label t q i) (b i))

variable {w : Nat}

inductive Reach (P : Program w) : Nat → Fin w → Prop where
  | start : Reach P 0 P.start
  | next {t q} (r : Reach P t q) (b : Word) : Reach P (t+1) (P.gate t q b)

def score (P : Program w) (k t) (q : Fin w) := total k fun i => (P.label t q i).h

def residual (P : Program w) (t : Nat) (q : Fin w) : Program w where
  start := q
  gate j := P.gate (t+j)
  label j u i := sub (P.label (t+j) u i) (P.label t q i)
  init i := by simp [sub]
  step j u b i := sub_step (P.step (t+j) u b i) _

theorem recombine {P : Program w} {q u t j}
    (r : Reach P t q) (v : Reach (residual P t q) j u) :
    Reach P (t+j) u := by
  induction v with
  | start => exact r
  | next _ b ih => exact .next ih b

theorem score_split (P : Program w) (k t j q u) :
    score P k (t+j) u ≤ score P k t q + score (residual P t q) k j u := by
  unfold score
  rw [← sum_add]
  apply sum_le
  intro i _
  simp only [residual, sub, Pair.h]
  omega

def Universal (w k m n B : Nat) : Prop :=
  ∀ (P : Program w) j, j ≤ n → ∃ u, Reach P j u ∧ score P k j u ≤ m*j+B

theorem prefix_floor {P : Program w} {n k m B T G t q}
    (cap : Universal w k m n B) (le : T ≤ n)
    (goal : ∀ u, Reach P T u → G ≤ score P k T u)
    (r : Reach P t q) (len : t ≤ T) :
    G ≤ score P k t q + (m*(T-t)+B) := by
  obtain ⟨u,v,a⟩ := cap (residual P t q) (T-t) (by omega)
  have c := goal u (by simpa [Nat.add_sub_of_le len] using recombine r v)
  have d := score_split P k t (T-t) q u
  rw [Nat.add_sub_of_le len] at d
  omega

theorem extremal_floor {P : Program w} {n k m B T t q}
    (cap : Universal w k m n B) (le : T ≤ n)
    (goal : ∀ u, Reach P T u → m*T+B ≤ score P k T u)
    (r : Reach P t q) (len : t ≤ T) : m*t ≤ score P k t q := by
  have h := prefix_floor cap le goal r len
  rw [Nat.mul_sub] at h
  have := Nat.mul_le_mul_left m len
  omega

def trace (P : Program w) (f : Nat → Path) : Nat → Fin w
  | 0 => P.start
  | j+1 => P.gate j (trace P f j) fun i => play (f i) (P.label j (trace P f j) i)

theorem traced (P : Program w) (f : Nat → Path) (t) : Reach P t (trace P f t) := by
  induction t with
  | zero => exact .start
  | succ t ih => exact .next ih _

def val (P : Program w) (f : Nat → Path) (t i) := P.label t (trace P f t) i

def potential (P : Program w) (f : Nat → Path) (k s t) :=
  total k fun i => rank (f i) (val P f t i) - s

def active (P : Program w) (f : Nat → Path) (k s t) :=
  total k fun i => charge (f i) (val P f t i) s

theorem growth (P : Program w) (f : Nat → Path) (k s t) :
    potential P f k s (t+1) ≤ potential P f k s t + active P f k s t := by
  unfold potential active
  rw [← sum_add]
  apply sum_le
  intro i _
  apply drift
  exact P.step t (trace P f t) (fun j => play (f j) (val P f t j)) i

theorem packing_budget (P : Program w) (f : Nat → Path) (k s t) :
    score P k t (trace P f t) +
      total k (fun i => rank (f i) (val P f t i) - (val P f t i).h)
      ≤ potential P f k s t + k*s := by
  unfold potential score
  rw [← sum_const, ← sum_add, ← sum_add]
  apply sum_le
  intro i _
  have := dominates (f i) (val P f t i)
  unfold val at *
  omega

theorem terminal (P : Program w) (f : Nat → Path) (k s t) :
    score P k t (trace P f t) ≤ total t (active P f k s) + k*s := by
  suffices potential P f k s t ≤ total t (active P f k s) by
    have := packing_budget P f k s t
    omega
  induction t with
  | zero =>
    unfold potential
    rw [total]
    have z (i) : rank (f i) (val P f 0 i) ≤ 0 := by
      apply (ranked _ _).2
      simp [val,trace,P.init,Fits]
    have h := sum_le (k:=k) (f:=fun i => rank (f i) (val P f 0 i) - s)
      (g:=fun _ => 0) fun i _ => by simp only; have := z i; omega
    simpa [sum_const] using h
  | succ t ih =>
    rw [total]
    have := growth P f k s t
    omega

end
#print axioms drift
#print axioms extremal_floor
#print axioms growth
#print axioms packing_budget
#print axioms terminal
end Counting
