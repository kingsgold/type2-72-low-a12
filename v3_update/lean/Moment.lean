import Init

/- For an edge selector on twelve fixed labels and a test support of size k,
   exactly k(12-k) pairs cross the support. This file verifies the arithmetic
   cases and the integer dual bound, not the construction of the incidence matrix. -/
namespace Moment

theorem pair_moment (k : Nat) (lo : 0 < k) (hi : k < 12) (parity : k % 4 = 2) :
    k * (12-k) + (if k = 2 ∨ k = 10 then 16 else 0) = 36 := by
  have e : k = 2 ∨ k = 6 ∨ k = 10 := by omega
  rcases e with rfl|rfl|rfl <;> decide

theorem zero_moment (k : Nat) (lo : 0 < k) (hi : k < 12) (parity : k % 4 = 0) :
    k * (12-k) = 32 := by
  have e : k = 4 ∨ k = 8 := by omega
  rcases e with rfl|rfl <;> decide

structure Term where
  cost : Int
  price : Int
  chosen : Bool

def spent (r : Term) := if r.chosen then r.cost else 0
def valued (r : Term) := if r.chosen then r.price else 0
def correction (r : Term) := min 0 (r.cost - r.price)

theorem single (r : Term) : valued r + correction r ≤ spent r := by
  cases hr : r.chosen <;> simp only [spent, valued, correction, hr, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem box (rows : List Term) :
    (rows.map valued).sum + (rows.map correction).sum ≤ (rows.map spent).sum := by
  induction rows with
  | nil => simp
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have := single r
    omega

-- The equality between the price sum and y*b is the moment identity
-- multiplied by the proposed signed multipliers; no floating point premise.
theorem lower (rows : List Term) (fixed price total : Int)
    (mom : (rows.map valued).sum = price)
    (score : total = fixed + (rows.map spent).sum) :
    fixed + price + (rows.map correction).sum ≤ total := by
  have := box rows
  omega

theorem exclude_sub66 (degree : Nat) (den num : Int) (pos : 0 < den)
    (cert : 60 * den < num) (valid : num ≤ (6 * (degree : Int))*den) : 66 ≤ 6 * degree := by
  by_cases h : 66 ≤ 6 * degree
  · exact h
  · have h' : 6 * (degree : Int) ≤ 60 := by omega
    have := Int.mul_le_mul_of_nonneg_right h' (Int.le_of_lt pos)
    omega

end Moment

#print axioms Moment.pair_moment
#print axioms Moment.zero_moment
#print axioms Moment.single
#print axioms Moment.box
#print axioms Moment.lower
#print axioms Moment.exclude_sub66
