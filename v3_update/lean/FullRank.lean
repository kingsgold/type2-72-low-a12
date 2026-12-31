import Init

/- 5^12 1^12, F the graph of an invertible 12-by-12 matrix M.
   These lemmas check the weight, capacity and incidence deductions, conditional
   on the linear-algebra and orbit hypotheses in the statements below.
   In particular they do not assume that the frame library is exhaustive. -/
namespace FullRank

theorem row_choices (h : Nat) (width : h ≤ 12) (div : (5 + h) % 4 = 0)
    (distance : 12 ≤ 5 + h) : h = 7 ∨ h = 11 := by omega

-- The exceptional row misses only j. Every other odd row meets it evenly,
-- hence contains j. Each weight-seven row covers j by itself; each other
-- weight-eleven row covers j when added to the exceptional row.
theorem contains_hole (h bit : Nat) (odd : h % 2 = 1) (bin : bit ≤ 1)
    (inRow : bit ≤ h) (orth : (h - bit) % 2 = 0) : bit = 1 := by omega

theorem exceptional_pair (overlap : Nat) (ortho : overlap % 2 = 0)
    (width : 22 ≤ 12 + overlap) (le : overlap ≤ 11) :
    10 + (22 - 2*overlap) = 12 := by omega

theorem rows_seven (h r n7 n11 : Nat) (choice : h = 7 ∨ h = 11)
    (small : 6*r < 66) (others : n7 + n11 = 11)
    (hole : h = 11 → n7 + n11 ≤ r) : h = 7 := by omega

-- Inverse = transpose. A unit fixed coordinate with q activated cycles
-- lifts to weight 5*q+1. Every incident row already contributes to r.
theorem col_cap (q r : Nat) (div : (5*q + 1) % 4 = 0)
    (incident : q ≤ r) (small : 6*r < 66) : q ≤ 7 := by omega

theorem sum_cap (xs : List Nat) (cap : ∀ q ∈ xs, q ≤ 7) :
    xs.sum ≤ 7 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := cap x (by simp)
    have t := ih (fun q hq => cap q (by simp [hq]))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem all_seven (xs : List Nat) (cap : ∀ q ∈ xs, q ≤ 7)
    (mass : xs.sum = 7 * xs.length) : ∀ q ∈ xs, q = 7 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := cap x (by simp)
    have rest : ∀ q ∈ xs, q ≤ 7 := fun q hq => cap q (by simp [hq])
    have := sum_cap xs rest
    simp only [List.sum_cons, List.length_cons] at mass
    intro q hq
    rcases List.mem_cons.mp hq with hqx | hqx
    · omega
    · exact ih rest (by omega) q hqx

theorem free_avoids (r q free : Nat) (col : q = 7) (small : 6*r < 66)
    (contribution : q + 5*free ≤ r) : free = 0 := by omega

-- b counts invariant words made from two entire cycles and two fixed points.
-- All words avoiding the fixed set lie in E because M has trivial kernel.
theorem pure_thirty (r b pure : Nat) (uniform : 6*r = 12 + b + pure)
    (incidence : 12*r = 12*7 + 2*b) : pure = 30 := by omega

theorem exclude (r b pure : Nat) (wrong : pure ≠ 30)
    (counts : 6*r < 66 → 6*r = 12 + b + pure ∧ 12*r = 12*7 + 2*b) :
    66 ≤ 6*r := by
  by_cases h : 6*r < 66
  · exact False.elim (wrong (pure_thirty r b pure (counts h).1 (counts h).2))
  · omega

-- With no free orbit meeting the fixed set, the fixed-side pair graph
-- has degree d=r-7. The edge correspondence preserves adjacency because
-- M is an isometry. Both graphs are unions of cliques. In the cycle graph
-- a nonisolated vertex has degree g determined by its edge-neighbour count.
theorem edge_degree (d g : Nat) (pos : 0 < g) (occupied : 0 < d)
    (same : 2*(g-1) = 2*(d-1)) : g = d := by omega

theorem no_isolate (d n : Nat) (pos : 0 < d)
    (edge_sum : n*d = 12*d) : n = 12 := by
  exact Nat.eq_of_mul_eq_mul_right pos edge_sum

theorem pure_degree (r d e : Nat) (fixed : r = 7 + d)
    (cycle : r = 1 + d + e) : e = 6 ∧ 5*e = 30 := by omega

end FullRank

#print axioms FullRank.row_choices
#print axioms FullRank.contains_hole
#print axioms FullRank.exceptional_pair
#print axioms FullRank.rows_seven
#print axioms FullRank.col_cap
#print axioms FullRank.sum_cap
#print axioms FullRank.all_seven
#print axioms FullRank.free_avoids
#print axioms FullRank.pure_thirty
#print axioms FullRank.exclude
#print axioms FullRank.edge_degree
#print axioms FullRank.no_isolate
#print axioms FullRank.pure_degree
