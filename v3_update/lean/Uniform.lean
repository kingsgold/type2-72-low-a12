import Init

/- Pair-harmonic enumerator of a binary Type II [72,36,>=12] code.
   The Fourier transform and polynomial substitution are separate hypotheses.
   Here the triangular elimination, top coefficients and final incidence
   identity are checked over the integers. -/
namespace Uniform

theorem sign (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (-1:Int)^a - (-1:Int)^b = -2*((a:Int)-b) := by
  have ea : a = 0 ∨ a = 1 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  rcases ea with rfl|rfl <;> rcases eb with rfl|rfl <;> decide

theorem weights (w : Nat) (lo : 12 ≤ w) (hi : w ≤ 60) (d : w % 4 = 0) :
    ∃ i : Nat, i ≤ 12 ∧ w - 1 = 11 + 4*i := by
  exact ⟨(w-12)/4, by omega, by omega⟩

theorem nonzero (k : Nat) : (8:Int)^k ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

-- In the basis (1-s)^k, s=((1-t)/(1+t))^4, the k-th diagonal
-- coefficient in the t expansion is 8^k. A zero prefix stays zero.
theorem triangular (b g : Nat → Int)
    (diag : ∀ k, k ≤ 11 → (∀ i, i < k → b i = 0) → g k = (8:Int)^k * b k)
    (gap : ∀ k, k < 11 → g k = 0) :
    (∀ k, k < 11 → b k = 0) ∧ g 11 = (8:Int)^11 * b 11 := by
  have zero : ∀ k, k < 11 → b k = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have h := diag k (by omega) (fun i hi => ih i hi (by omega))
      rw [gap k hk] at h
      exact (Int.mul_eq_zero.mp h.symm).resolve_left (nonzero k)
  exact ⟨zero,diag 11 (by omega) zero⟩

-- P(0)=a, [s^12]P=-a and g_11=-2^35 a. The two possible
-- leading coefficients have opposite signs unless a=0.
theorem cancellation (a u v g : Int) (constant : a = u + v) (top : v = -a)
    (diagonal : g = (8:Int)^11*u) (dual : g = -((2:Int)^35)*a) : a = 0 := by
  change g = 8589934592*u at diagonal
  change g = -34359738368*a at dual
  omega

theorem same_degree (i j : Nat) (b g : Nat → Int)
    (diag : ∀ k, k ≤ 11 → (∀ l, l < k → b l = 0) → g k = (8:Int)^k * b k)
    (gap : ∀ k, k < 11 → g k = 0)
    (constant : (∀ k, k < 11 → b k = 0) → (i:Int)-j = b 11 + b 12)
    (top : b 12 = -((i:Int)-j))
    (dual : g 11 = -((2:Int)^35)*((i:Int)-j)) : i = j := by
  have h := triangular b g diag gap
  have := cancellation _ _ _ _ (constant h.1) top h.2 dual
  omega

theorem incidence (a r : Nat) (count : 12*a = 72*r) : a = 6*r := by omega

end Uniform

#print axioms Uniform.sign
#print axioms Uniform.weights
#print axioms Uniform.nonzero
#print axioms Uniform.triangular
#print axioms Uniform.cancellation
#print axioms Uniform.same_degree
#print axioms Uniform.incidence
