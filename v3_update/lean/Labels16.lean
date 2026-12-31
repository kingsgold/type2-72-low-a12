import Init

/- Label counts for the fixed projection of a 5^14 1^2 action. The geometric
   argument and injectivity of the constructions require separate arguments. -/
namespace Labels16

def count : Nat → Nat
  | 0 => 1
  | n+1 => (2^n+1)*count n

theorem count_step (n totals smaller : Nat)
    (pairs : totals*(2^(n+1)-1) = (2^n+1)*smaller*(2^(n+1)-1)) :
    totals = (2^n+1)*smaller := by
  have h : 0 < 2^n := Nat.pow_pos (by decide)
  have factor : 0 < 2^(n+1)-1 := by rw [Nat.pow_succ]; omega
  exact Nat.eq_of_mul_eq_mul_right factor pairs

theorem all_labels : count 7 = 9845550 := by decide

def pairing : Nat → Nat
  | 0 => 1
  | n+1 => (2*n+1)*pairing n

theorem d16 : pairing 8 * 2 = 4054050 := by decide

theorem affine8 : 30 * (8*7*6*4) = 40320 := by decide

theorem e8e8 : 6435 * 30 * 30 = 5791500 := by decide

theorem coverage : 2*4922775 = pairing 8 * 2 + 6435*30*30 ∧
    pairing 8 * 2 + 6435*30*30 = count 7 := by decide

-- A permutation fixing two distinguished positions setwise cannot fix a
-- doubly even self-dual code if it swaps just those two. For different bits,
-- the sum of the word and its image would have weight two.
theorem swap_difference (x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (ne : x ≠ y) :
    (2*((x+y)%2))%4 = 2 := by omega

end Labels16

#print axioms Labels16.count_step
#print axioms Labels16.all_labels
#print axioms Labels16.d16
#print axioms Labels16.affine8
#print axioms Labels16.e8e8
#print axioms Labels16.coverage
#print axioms Labels16.swap_difference
