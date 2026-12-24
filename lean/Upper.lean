import Std
/-! The simultaneous prefix test and rounding guarantees, on aggregate counts. -/
namespace Upper

structure Block (T : Nat) where
  d : Nat
  ones : Nat
  threshold : d ≤ T
  valid : ones ≤ 2*T

variable {T : Nat}

def passes (x : Block T) : Bool := decide (x.d ≤ x.ones)
def tests (xs : List (Block T)) := (xs.map Block.d).sum
def count (xs : List (Block T)) := (xs.map Block.ones).sum
def size (xs : List (Block T)) := xs.length * (2*T)

theorem extremes (xs : List (Block T)) :
    count xs ≤ size xs ∧
    (xs.all passes = true → tests xs ≤ count xs) ∧
    (xs.all passes = false → count xs + T ≤ size xs) := by
  induction xs with
  | nil => simp [size,count,tests]
  | cons b xs ih =>
    have ht := b.threshold
    have hb := b.valid
    have sz : size (b::xs) = 2*T + size xs := by
      unfold size
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    have co : count (b::xs) = b.ones + count xs := by simp [count]
    have te : tests (b::xs) = b.d + tests xs := by simp [tests]
    rw [sz,co,te,List.all_cons]
    by_cases h : b.d ≤ b.ones
    · simp only [passes,h,decide_true,Bool.true_and]
      exact ⟨by omega,fun h => by have := ih.2.1 h; omega,
        fun h => by have := ih.2.2 h; omega⟩
    simp [passes,h]
    omega

def saved (xs : List (Block T)) := if xs.all passes then T else 0

theorem weak (xs : List (Block T)) (mass : T ≤ tests xs) :
    saved xs ≤ count xs ∧ count xs + T ≤ saved xs + size xs := by
  have h := extremes xs
  unfold saved
  cases e : xs.all passes
  · have := h.2.2 e; simp; omega
  have := h.2.1 e
  simp
  omega

def rounded (r x : Nat) := (x/r)*r
theorem loss {r : Nat} (pos : 0<r) (x : Nat) :
    rounded r x ≤ x ∧ x < rounded r x + r := by
  have h := Nat.div_add_mod x r
  rw [Nat.mul_comm r] at h
  have := Nat.mod_lt x pos
  unfold rounded
  omega

-- Empty pieces are allowed. An additional rounding of a multiple of r is inert.
theorem schedule {n P a v c x y skipped omitted b g r : Nat}
    (pos : 0<r) (prefixBound : v ≤ c ∧ c+a ≤ v+P)
    (suffixSize : P+b+skipped = n) (valid : omitted ≤ skipped)
    (budget : g+3*r ≤ a+b) :
    let z := rounded r (rounded r (rounded r v + x) + y)
    let actual := c+x+y+omitted
    z ≤ actual ∧ actual + g ≤ z + n := by
  have l := loss pos v
  have m := loss pos (rounded r v+x)
  have u := loss pos (rounded r (rounded r v+x)+y)
  dsimp only
  omega

theorem midpoint {n g v c : Nat} (le : g ≤ n) (h : v ≤ c ∧ c+g ≤ v+n) :
    let estimate2 := 2*v+(n-g)
    estimate2 ≤ 2*c+(n-g) ∧ 2*c ≤ estimate2+(n-g) := by
  dsimp only
  omega

-- For H_J = h/d, rounding T/(j H_J) up gives the hypothesis on c.
theorem block_budget {j J c h d : Nat} (pos : 1 ≤ T*j) (last : j ≤ J)
    (roundUp : j*c*h ≤ T*d+j*h) :
    (2*T*j+1)*(c+2)*h ≤ 3*T*T*d+9*T*J*h := by
  have small : 2*T*j+1 ≤ 3*(T*j) := by rw [Nat.mul_assoc]; omega
  have cst := Nat.mul_le_mul_right h (Nat.mul_le_mul_right (c+2) small)
  have t : j*(c+2)*h ≤ T*d+3*(J*h) := by
    have := Nat.mul_le_mul_right h last
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_comm j 2,Nat.mul_assoc 2]
    omega
  have goal := Nat.mul_le_mul_left (3*T) t
  rw [Nat.mul_add (3*T),← Nat.mul_assoc (3*T) T d,← Nat.mul_assoc (3*T) 3 (J*h)] at goal
  rw [show 3*T*3=9*T by omega,← Nat.mul_assoc (9*T) J h] at goal
  apply Nat.le_trans cst
  rw [← Nat.mul_assoc 3 T j,Nat.mul_assoc (3*T) j (c+2),Nat.mul_assoc (3*T)]
  exact goal

#print axioms weak
#print axioms schedule
#print axioms midpoint
#print axioms block_budget
end Upper
