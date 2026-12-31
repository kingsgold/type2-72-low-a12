import Init

/- Arithmetic for the 10-dimensional even quotient. Orthogonal splitting,
   faithful permutation action and the lift formula lie outside the arithmetic check. -/
namespace FrameCount

def zeros (s : Nat) := 2^(2*s-1) - 2^(s-1)
def group : Nat → Nat
  | 0 => 1
  | 1 => 6
  | s+2 => (zeros (s+2) - 1) * 2^(2*(s+2)-2) * group (s+1)

theorem initial : zeros 5 = 1 + 495 := by decide

-- Adding a hyperbolic plane makes three new singular extensions per
-- singular vector and one per nonsingular vector.
theorem split (s : Nat) (range : 2 ≤ s ∧ s ≤ 5) :
    zeros s = 2*zeros (s-1) + 2^(2*s-2) := by
  have h : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide

theorem partners (n s : Nat) (range : 2 ≤ s ∧ s ≤ 5)
    (halves : 2*n = 2^(2*s-1)) : n = 2^(2*s-2) := by
  have h : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> simp at * <;> omega

theorem count : group 5 = 104448 * 479001600 := by decide

theorem quotient (frames : Nat) (action : frames * 479001600 = group 5) :
    frames = 104448 := by rw [count] at action; omega

theorem mask_flip (w h overlap : Nat) (norm : h % 4 = 2)
    (odd : overlap % 2 = 1) (ok : 2*overlap ≤ w+h) :
    (w+h-2*overlap) % 4 = w % 4 := by omega

-- Complementing an odd support in twelve coordinates changes its weight
-- by 2 modulo 4. The bit l below chooses between a vector and its complement.
theorem lift_bit (w j l : Nat) (even : w % 2 = 0) (choice : l ≤ 1)
    (typeII : (1 + w - 2*j + 2*l) % 4 = 3) :
    l = (1 + w/2 + j) % 2 := by omega

theorem forced_short (h : Nat) (typeII : (5+h) % 4 = 0)
    (distance : 12 ≤ 5+h) (width : h ≤ 12) : h = 7 ∨ h = 11 := by omega

end FrameCount

#print axioms FrameCount.initial
#print axioms FrameCount.split
#print axioms FrameCount.partners
#print axioms FrameCount.count
#print axioms FrameCount.quotient
#print axioms FrameCount.mask_flip
#print axioms FrameCount.lift_bit
#print axioms FrameCount.forced_short
