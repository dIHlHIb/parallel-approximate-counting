import Std
/-! A width 4(3b+1) program for n = 6b. Only the transitions know the clock.
    The output is encoded in units of one half. -/
namespace Two
abbrev Letter := Bool × Bool
abbrev State (b : Nat) := Fin 4 × Fin (3*b+1)

def inc (b x : Nat) (v : Bool) : Fin (3*b+1) :=
  ⟨min (x + v.toNat) (3*b), by omega⟩

def bucket (b x : Nat) : Fin 4 :=
  if x < b then 0 else if x < 2*b then 1 else if x < 3*b then 2 else 3

def left (b : Nat) (q : State b) (x : Letter) : State b := (0, inc b q.2 x.1)

def switch (b : Nat) (q : State b) (x : Letter) : State b :=
  (bucket b q.2, inc b 0 x.2)

def right (b : Nat) (q : State b) (x : Letter) : State b := (q.1, inc b q.2 x.2)

def start (b : Nat) : State b := (0,⟨0,by omega⟩)

def ones (f : Letter → Bool) (xs : List Letter) :=
  (xs.map fun x => (f x).toNat).sum

theorem bit (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide

theorem bounded (f) (xs : List Letter) : ones f xs ≤ xs.length := by
  induction xs with
  | nil => simp [ones]
  | cons x xs ih =>
    have := bit (f x)
    unfold ones at *
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem leftRun {b : Nat} (xs : List Letter) (q : State b)
    (ok : q.2.val + xs.length ≤ 3*b) :
    (xs.foldl (left b) q).2.val = q.2.val + ones Prod.fst xs := by
  induction xs generalizing q with
  | nil => simp [ones]
  | cons x xs ih =>
    simp only [List.length_cons] at ok
    have := bit x.1
    rw [List.foldl_cons, ih (left b q x) (by simp [left,inc]; omega)]
    simp [left,inc,ones]
    omega

theorem rightRun {b : Nat} (xs : List Letter) (q : State b)
    (ok : q.2.val + xs.length ≤ 3*b) :
    (xs.foldl (right b) q).1 = q.1 ∧
    (xs.foldl (right b) q).2.val = q.2.val + ones Prod.snd xs := by
  induction xs generalizing q with
  | nil => simp [ones]
  | cons x xs ih =>
    simp only [List.length_cons] at ok
    have := bit x.2
    rw [List.foldl_cons]
    obtain ⟨a,c⟩ := ih (right b q x) (by simp [right,inc]; omega)
    exact ⟨a, by rw [c]; simp [right,inc,ones]; omega⟩

def readBoth (b : Nat) (xs : List Letter) (y : Letter) (ys : List Letter) :=
  ys.foldl (right b) (switch b (xs.foldl (left b) (start b)) y)

def decode (b : Nat) (q : State b) : Nat × Nat :=
  (2*(q.1.val*b)+4*b, 2*q.2.val+3*b)

def good (b d c : Nat) := d ≤ 2*c+4*b ∧ 2*c ≤ d+4*b

theorem rounded (b x : Nat) (le : x ≤ 3*b) :
    (bucket b x).val*b ≤ x ∧ x ≤ (bucket b x).val*b + b := by
  unfold bucket
  repeat' split
  all_goals simp only [Fin.val_zero, Fin.val_one, Nat.zero_mul, Nat.one_mul,
      show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl] <;> omega

theorem correct (b : Nat) (xs : List Letter) (y : Letter) (ys : List Letter)
    (l : xs.length = 3*b) (r : ys.length + 1 = 3*b) :
    let d := decode b (readBoth b xs y ys)
    good b d.1 (ones Prod.fst xs + ones Prod.fst (y::ys)) ∧
    good b d.2 (ones Prod.snd xs + ones Prod.snd (y::ys)) := by
  have h := leftRun xs (start b) (by simp [start,l])
  simp only [start,Nat.zero_add] at h
  have u := bit y.2
  have v := rightRun ys (switch b (xs.foldl (left b) (start b)) y)
    (by simp [switch,inc]; omega)
  have a := bounded Prod.fst xs
  have c := bounded Prod.snd xs
  have d := bounded Prod.fst (y::ys)
  rw [List.length_cons] at d
  have e := rounded b (ones Prod.fst xs) (by omega)
  have f : ones Prod.snd (y::ys) = y.2.toNat + ones Prod.snd ys := by simp [ones]
  simp only [decode,readBoth,v.1,v.2,good,f]
  simp only [switch,inc,Nat.zero_add]
  unfold start
  rw [h]
  omega

#print axioms correct
end Two
