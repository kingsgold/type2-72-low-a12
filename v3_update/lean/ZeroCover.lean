import Init

/- Arithmetic and clique proof rules for the last rank-11 cost vectors.
   The finite coloring traces and the costs themselves are checked separately. -/
namespace ZeroCover

theorem zero_of_capacity (r switched regular : Nat) (small : 6*r < 66)
    (cap : 1 + switched ≤ r) (gap : switched = regular ∨ regular + 10 ≤ switched) :
    switched = regular := by omega

theorem pigeonhole (n : Nat) (f : Nat → Nat) (bound : ∀ i, i < n+1 → f i < n)
    (inj : ∀ i j, i < n+1 → j < n+1 → f i = f j → i = j) : False := by
  induction n generalizing f with
  | zero => have := bound 0 (by omega); omega
  | succ n ih =>
    have diff : ∀ i, i < n+1 → f i ≠ f (n+1) := by
      intro i hi eq
      have := inj i (n+1) (by omega) (by omega) eq
      omega
    let g := fun i => if f i = n then f (n+1) else f i
    refine ih g ?_ ?_
    · intro i hi
      have := diff i hi
      have h1 := bound i (by omega)
      have h2 := bound (n+1) (by omega)
      unfold g
      split <;> omega
    · intro i j hi hj eq
      have h1 := diff i hi
      have h2 := diff j hj
      apply inj i j (by omega) (by omega)
      unfold g at eq
      split at eq <;> split at eq <;> omega

def Clique (edge : Nat → Nat → Prop) (p : Nat → Prop) (size : Nat) :=
  ∃ x : Nat → Nat, (∀ i, i < size → p (x i)) ∧
    (∀ i j, i < size → j < size → i ≠ j → edge (x i) (x j))

theorem color_leaf (edge : Nat → Nat → Prop) (p : Nat → Prop) (k : Nat)
    (c : Nat → Nat) (small : ∀ x, p x → c x < k)
    (proper : ∀ x y, p x → p y → edge x y → c x ≠ c y) : ¬Clique edge p (k+1) := by
  rintro ⟨x, inside, pair⟩
  apply pigeonhole k (fun i => c (x i)) (fun i h => small _ (inside i h))
  intro i j hi hj same
  by_cases h : i = j
  · exact h
  · exact False.elim (proper _ _ (inside i hi) (inside j hj) (pair i j hi hj h) same)

-- Branch on v before removing it. The remaining candidates for a clique
-- containing v must all be distinct from v and adjacent to v.
theorem branch (edge : Nat → Nat → Prop) (p : Nat → Prop) (v k : Nat)
    (simple : ∀ x, ¬edge x x)
    (take : ¬Clique edge (fun x => p x ∧ x ≠ v ∧ edge v x) k)
    (skip : ¬Clique edge (fun x => p x ∧ x ≠ v) (k+1)) : ¬Clique edge p (k+1) := by
  rintro ⟨x, inside, pair⟩
  by_cases has : ∃ i, i < k+1 ∧ x i = v
  · obtain ⟨i, hi, rfl⟩ := has
    let f := fun j => if j = i then k else j
    have lt : ∀ j, j < k → f j < k+1 := by
      intro j hj; unfold f; split <;> omega
    have ne : ∀ j, j < k → i ≠ f j := by
      intro j hj; unfold f; split <;> omega
    apply take
    refine ⟨fun j => x (f j), ?_, ?_⟩
    · intro j hj
      have e := pair i (f j) hi (lt j hj) (ne j hj)
      refine ⟨inside _ (lt j hj), ?_, e⟩
      intro eq
      change x (f j) = x i at eq
      rw [eq] at e
      exact simple _ e
    · intro a b ha hb ab
      apply pair _ _ (lt a ha) (lt b hb)
      unfold f
      split <;> split <;> omega
  · exact skip ⟨x, fun i hi => ⟨inside i hi, fun h => has ⟨i,hi,h⟩⟩, pair⟩

theorem anchor_bound (r : Nat) (z : Nat → Prop) (p : Nat → Nat)
    (anchor : 6*r < 66 → ∀ i, i < 11 → z (p i))
    (cross : 6*r < 66 → ∀ i j, i < 11 → j < 11 → i ≠ j → z (p i ^^^ p j))
    (cover : ¬Clique (fun a b => z (a ^^^ b)) z 11) : 66 ≤ 6*r := by
  by_cases h : 6*r < 66
  · exact False.elim (cover ⟨p,anchor h,cross h⟩)
  · omega

end ZeroCover

#print axioms ZeroCover.zero_of_capacity
#print axioms ZeroCover.pigeonhole
#print axioms ZeroCover.color_leaf
#print axioms ZeroCover.branch
#print axioms ZeroCover.anchor_bound
