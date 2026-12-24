import Core

/-! From arbitrary machines and actual words to the abstract transition inequality.
The stream alphabet can supply an infinite row. A k-coordinate machine extends by
ignoring the tail, and only the first k coordinates enter the score.
-/
namespace Counting
open Classical
noncomputable section
structure Machine (w : Nat) where
  start : Fin w
  gate : Nat → Fin w → Word → Fin w

variable {w : Nat}
def initial : Nat → Pair := fun _ => ⟨0,0⟩
def extended (cs : Nat → Pair) (x : Word) : Nat → Pair :=
  fun i => addBit (cs i) (x i)

inductive Runs (M : Machine w) : Nat → Fin w → (Nat → Pair) → Prop where
  | base : Runs M 0 M.start initial
  | step {t q cs} (h : Runs M t q cs) (x : Word) :
    Runs M (t+1) (M.gate t q x) (extended cs x)

variable {M : Machine w} {t : Nat} {q : Fin w} {cs : Nat → Pair}

theorem length_eq (h : Runs M t q cs) (i) : (cs i).h = t := by
  induction h with
  | base => rfl
  | step _ x ih =>
    cases e : x i <;> simp [Pair.h,extended,addBit,e] at * <;> omega

def Live (M : Machine w) t q := ∃ cs, Runs M t q cs
def Attains (M : Machine w) t q (i : Nat) (f : Pair → Nat) (v : Nat) :=
  ∃ cs, Runs M t q cs ∧ f (cs i)=v

theorem attain_some (h : Live M t q) (i f) : ∃ v, Attains M t q i f v := by
  obtain ⟨cs,g⟩ := h
  exact ⟨_,cs,g,rfl⟩

def lo (M : Machine w) t q i f :=
  if h : Live M t q then Classical.choose (least (attain_some h i f)) else 0

theorem witness (h : Live M t q) (i f) : Attains M t q i f (lo M t q i f) := by
  unfold lo
  rw [dif_pos h]
  exact (Classical.choose_spec (least (attain_some h i f))).1

theorem minimal (h : Runs M t q cs) (i f) : lo M t q i f ≤ f (cs i) := by
  have l : Live M t q := ⟨_,h⟩
  unfold lo
  rw [dif_pos l]
  exact (Classical.choose_spec (least (attain_some l i f))).2 _ ⟨_,h,rfl⟩

def labelOf (M : Machine w) (t : Nat) (q : Fin w) (i : Nat) : Pair :=
  ⟨lo M t q i Pair.a, lo M t q i Pair.z⟩
theorem hasState (M : Machine w) (t : Nat) : ∃ q, Live M t q := by
  induction t with
  | zero => exact ⟨_,_,.base⟩
  | succ t ih =>
    obtain ⟨q,cs,h⟩ := ih
    exact ⟨_,_,h.step (fun _ => false)⟩

-- Unreachable states are padded by copying a reachable state.
def pad (M : Machine w) t q :=
  if Live M t q then q else Classical.choose (hasState M t)

theorem live_pad (M : Machine w) t q : Live M t (pad M t q) := by
  unfold pad
  split
  · assumption
  exact Classical.choose_spec (hasState M t)

theorem unchanged (l : Live M t q) : pad M t q = q := if_pos l

def annotate (M : Machine w) : Program w where
  start := M.start
  gate t q := M.gate t (pad M t q)
  label t q i := labelOf M t (pad M t q) i
  init i := by
    rw [unchanged (show Live M 0 M.start from ⟨_,.base⟩)]
    have a := minimal (M:=M) .base i Pair.a
    have z := minimal (M:=M) .base i Pair.z
    simp [initial] at a z
    simp [labelOf,a,z]
  step t q b i := by
    have l := live_pad M t q
    obtain ⟨xs,hx,a⟩ := witness l i Pair.a
    obtain ⟨ys,hy,z⟩ := witness l i Pair.z
    have m : Live M (t+1) (M.gate t (pad M t q) b) := ⟨_,hx.step b⟩
    have e := minimal (hx.step b) i Pair.a
    have f := minimal (hy.step b) i Pair.z
    rw [unchanged m]
    cases eq : b i <;> simp [Fits,extended,labelOf,addBit,eq] at e f ⊢ <;> omega

theorem faithful (h : Reach (annotate M) t q) : Live M t q := by
  induction h with
  | start => exact ⟨_,.base⟩
  | @next t q _ b ih =>
    change Live M (t+1) (M.gate t (pad M t q) b)
    rw [unchanged ih]
    obtain ⟨cs',g⟩ := ih
    exact ⟨_,g.step b⟩

def Diameter (M : Machine w) (k n : Nat) (g : Nat → Nat) :=
  ∀ q xs ys, Runs M n q xs → Runs M n q ys →
    ∀ i, i<k → (ys i).a + g i ≤ (xs i).a + n

theorem geometric {k n : Nat} {g : Nat → Nat} (h : Diameter M k n g)
    (r : Reach (annotate M) n q) (i : Nat) (lt : i<k) :
    g i ≤ ((annotate M).label n q i).h := by
  have l := faithful r
  obtain ⟨xs,hx,a⟩ := witness l i Pair.a
  obtain ⟨ys,hy,z⟩ := witness l i Pair.z
  have d := h _ _ _ hx hy i lt
  have e := length_eq hy i
  simp only [annotate,unchanged l,labelOf,Pair.h] at e ⊢
  omega

theorem machine_to_path {k n : Nat} {g : Nat → Nat} (h : Diameter M k n g)
    (f : Nat → Path) (s : Nat) :
    total k g ≤ total n (active (annotate M) f k s) + k*s :=
  Nat.le_trans (sum_le fun i hi => geometric h (traced _ _ _) i hi)
    (terminal (annotate M) f k s n)

theorem machine_prefix {k n m B : Nat} {g : Nat → Nat} (h : Diameter M k n g)
    (cap : Universal w k m n B) (r : Reach (annotate M) t q) (le : t ≤ n) :
    total k g ≤ score (annotate M) k t q + (m*(n-t)+B) :=
  prefix_floor cap (Nat.le_refl _) (fun _ a => sum_le (geometric h a)) r le

end
#print axioms annotate
#print axioms geometric
#print axioms machine_to_path
#print axioms machine_prefix
end Counting
