import Init

/- Counting lemma for a 5^12 1^12 action. Assumptions are explicit: the fixed
   dodecad is the unique fixed weight-12 word and each coordinate has degree r.
   A free orbit meets the fixed dodecad in h=0,2,4,6 points per word. Toggling
   the fixed dodecad pairs the orbits with h=6. The two incidence equations
   below concern words, not residues or individual orbit representatives. -/
namespace FixedSlice

theorem allowed_support (h : Nat) (even : h % 2 = 0)
    (toggle : 12 + 2*h ≤ 24) : h = 0 ∨ h = 2 ∨ h = 4 ∨ h = 6 := by
  omega

structure Slice where
  a : Nat
  degree : Nat
  z : Nat   -- free orbits avoiding the fixed points
  u : Nat   -- free orbits meeting two fixed points
  v : Nat   -- free orbits meeting four fixed points
  w : Nat   -- pairs of free orbits meeting six fixed points
  uniform : a = 6 * degree
  orbitCount : a = 1 + 5 * (z + u + v + 2*w)
  fixedIncidence : 12 * degree = 12 + 5 * (2*u + 4*v + 12*w)

-- The support excess over size two must be paid for by disjoint orbits.
theorem excess (s : Slice) : s.z = 1 + s.v + 4*s.w := by
  have := s.uniform
  have := s.orbitCount
  have := s.fixedIncidence
  omega

theorem necessary (s : Slice) : s.z ≥ 1 ∧ s.a % 30 = 6 := by
  have := excess s
  have := s.orbitCount
  have := s.uniform
  omega

theorem small (s : Slice) (cut : s.a < 66) :
    (s.a = 6 ∧ s.z = 1 ∧ s.u = 0 ∧ s.v = 0 ∧ s.w = 0) ∨
    (s.a = 36 ∧ ((s.w = 0 ∧ s.z = 1 + s.v ∧ s.u + 2*s.v = 6) ∨
      (s.w = 1 ∧ s.z = 5 ∧ s.u = 0 ∧ s.v = 0))) := by
  have := necessary s
  have := excess s
  have := s.orbitCount
  omega

theorem block_sub66 (s : Slice) (many : s.z ≥ 6) : 66 ≤ s.a := by
  by_cases h : s.a < 66
  · have := small s h
    omega
  · omega

-- If the constituent supplies only one disjoint orbit, all other orbits
-- have fixed support of size two, with their number determined by a.
theorem one_disjoint (s : Slice) (hz : s.z = 1) :
    s.v = 0 ∧ s.w = 0 ∧ s.a = 6 + 5*s.u := by
  have := excess s
  have := s.orbitCount
  omega

/- The fixed dodecad can coexist with b further invariant words, each
   comprising two full 5-cycles and two fixed points. The b terms cancel.
   Each fixed point is used by at most (degree-1)/5 free orbits since it
   already lies in the fixed dodecad. Summing this over the 12 points is
   precisely the capacity hypothesis; no restriction on b modulo 5 is used. -/
structure WithPairs where
  a : Nat
  degree : Nat
  b : Nat
  z : Nat
  u : Nat
  v : Nat
  w : Nat
  uniform : a = 6 * degree
  orbitCount : a = 1 + b + 5 * (z + u + v + 2*w)
  fixedIncidence : 12 * degree = 12 + 2*b + 5 * (2*u + 4*v + 12*w)
  capacity : 2*u + 4*v + 12*w ≤ 12 * ((degree - 1) / 5)

theorem capacity_at_point (degree paired free : Nat)
    (localDegree : degree = 1 + paired + 5*free) : free ≤ (degree - 1) / 5 := by
  omega

theorem all_pairs_excess (s : WithPairs) : s.z = 1 + s.v + 4*s.w := by
  have := s.uniform
  have := s.orbitCount
  have := s.fixedIncidence
  omega

theorem integral_capacity (s : WithPairs) : s.a ≥ 6 + 30 * ((s.z + 2) / 4) := by
  have := s.uniform
  have := s.orbitCount
  have := s.capacity
  have := all_pairs_excess s
  omega

theorem all_pairs_block_sub66 (s : WithPairs) (many : s.z ≥ 6) : 66 ≤ s.a := by
  have := integral_capacity s
  omega

end FixedSlice

#print axioms FixedSlice.allowed_support
#print axioms FixedSlice.excess
#print axioms FixedSlice.necessary
#print axioms FixedSlice.small
#print axioms FixedSlice.block_sub66
#print axioms FixedSlice.one_disjoint
#print axioms FixedSlice.capacity_at_point
#print axioms FixedSlice.all_pairs_excess
#print axioms FixedSlice.integral_capacity
#print axioms FixedSlice.all_pairs_block_sub66
