import Init

/- Conditional arithmetic only.  In E take the 5-cycle action and the
   auxiliary commuting rotation of each triple.  On a nonzero orbit of
   weight twelve, the 5-part acts freely.  An orbit fixed under the
   3-part contributes 5 words, any other orbit 15. -/
namespace OrbitCount
theorem totalPairs : 325 * (2 + 2 * 4369 + 70161) = (25642825 : Nat) := by decide
theorem fullSlice (r b e : Nat)
    (allWords : 6*r = 12+b+e) (fixedHits : 12*r = 84+2*b) :
    e = 30 := by omega
theorem disjointPairs (e k : Nat) (triple : e = 20 + 15*k) : e ≠ 30 := by omega
theorem twoOrbits (e k : Nat) (triple : e = 15*k) (small : e = 30) : k = 2 := by omega
theorem blockHits (a b : Nat) (hits : 15*a+15*b = 6*15) : a+b=6 := by omega

/- Upper bounds for the reduced implementation.  The input sums count
   disjoint subsets, after the A4/A8 validity checks. -/
theorem prefixCost (u v w t : Nat) (cap : u+v+w+t ≤ 270) : u+v+w ≤ 270 := by omega
theorem pairCost (b d k : Int) (choose : d ≤ k) : b+d ≤ b+k := by omega
theorem tripleCost (f h s : Nat) (inF : s ≤ f)
    (inH : s ≤ h) (bound : 3*f + 2*h ≤ 12 + 4*s) : f ≤ 12 := by omega
theorem octad (h s : Nat) (g : h = 8 ∨ h ≥ 12) (inF : s ≤ 8)
    (bound : 24 + 2*h ≤ 12 + 4*s) : h=8 ∧ (s=7 ∨ s=8) := by omega
theorem dodecad (h s : Nat) (inF : s ≤ 12) (inH : s ≤ h)
    (bound : 36 + 2*h ≤ 12 + 4*s) : s=12 ∧ h=12 := by omega
end OrbitCount

#print axioms OrbitCount.totalPairs
#print axioms OrbitCount.fullSlice
#print axioms OrbitCount.disjointPairs
#print axioms OrbitCount.twoOrbits
#print axioms OrbitCount.blockHits
#print axioms OrbitCount.prefixCost
#print axioms OrbitCount.pairCost
#print axioms OrbitCount.tripleCost
#print axioms OrbitCount.octad
#print axioms OrbitCount.dodecad
