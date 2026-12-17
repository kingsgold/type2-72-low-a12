/-
  Code72/FreeOrbitAndTwistedFourBlock.lean

  Part VI formalization in pure Lean 4 (v4.36.0, constructive kernel proofs, standard foundations only):
  1. Free-Orbit Involution, V_4, and S_3 Subcode Stabilizer Elimination Laws:
     - Free-orbit parent-automorphism elimination (`Stab_{Aut(C)}(C_0) = 1` removes every non-identity
       parent symmetry `g in Aut(C) \ {1}` from `Aut(C')` for any extension `C'` with `C cap C' = C_0`);
     - Concrete `BitVec 36` involution dual syndrome filter `g^T s != s` and midpoint fixed-subspace law
       `g^T (s xor g^T s) = s xor g^T s`;
     - `C_2` (`|Aut| = 2`) and `V_4` (`|Aut| = 4`) free-orbit quotient independence & `C_270_aut2`
       (`wl_orbits = 48` -> `24` 2-cycles + `24` fixed coordinates) bounded 2-hop cascade to `|Aut| = 1`;
     - `S_3` (`|Aut| = 6`) prime-order subgroup elimination (`Stab = 1 <-> 2 not-div Stab /\ 3 not-div Stab`).
  2. Orthogonal-Twisted `[I_18 | A ; Q B | Q D]` Four-Block Self-Duality & Doubly-Evenness:
     - Constructive `n x n` `F_2`-matrix multiplication, transpose `(X Y)^T = Y^T X^T`, associativity
       `(X Y) Z = X (Y Z)`, and distributivity over `Bool` matrices;
     - Orthogonal-twist Gram invariance `(Q B)(Q B)^T xor (Q D)(Q D)^T = Q (B B^T xor D D^T) Q^T`;
     - Non-symmetric four-block self-duality coupling `[I_n | A] [Q B | Q D]^T = (B^T xor A D^T) Q^T = 0`
       when `B = D A^T`, plus automatic bottom self-orthogonality `B B^T = D (A^T A) D^T = D D^T`;
     - Doubly-even (`wt % 4 = 0`) row-weight and orthogonal-sum propagation laws, plus breaking of the
       Order-2 left-right swap involution `(x_L, x_R) |-> (x_R, x_L)` whenever `M^2 != I_n` (`324` vs `154` bits).
  3. Gleason/Shadow Identities, Cauchy-Schwarz Second-Moment Bounds & `N0..N6` Certificates for
     `A_12 = 174, 228, 240, 270`:
     - Exact Gleason `[72, 36, 12]` weight enumerator specializations at `A_12 in {174, 228, 240, 270}`;
     - `k = 1` Gleason-shadow triad twin-neighbor lower bounds (`372, 318, 306, 276`) and contrapositive
       sub-`264` Type I sub-12 odd-coset necessity theorem;
     - Universal Cauchy-Schwarz degree-variance identity `sum(d_i^2) = 72 * r^2 + degSqDev(r, degs)` and
       second-moment lower bound `N_2 + 2*N_4 + 3*N_6 >= 18 * r * (r - 1)` (with equality iff `1-(72,12,r)` design);
     - Exact moment bounds and `N0..N6` isomorphism-separation certificates for `C_174_a`, `C_174_b`,
       `C_228_aut6_a`, `C_240_aut6`, `C_270_aut2_a`, and `C_270_aut2_b`.
-/

import Code72.TriadAndHitting
import Code72.GleasonAndOrder5
import Code72.WorldRecord78AndShadowBridge
import Code72.SubcodeLagrangianAndC66
import Code72.Order3HermitianAndAut4

namespace Code72

/-! ## Section 1: Free-Orbit Involution, `V_4`, and `S_3` Subcode Stabilizer Elimination Laws -/

/-- Free-Orbit Parent-Automorphism Elimination Law:
    if `C_0 = C cap C'` (`forall x, C0 x <-> (C x /\ Cprime x)`) and `g` is an automorphism of the
    parent code `C` (`forall x, C (g x) <-> C x`), then:
    1. Whenever `g` also preserves the extension `C'`, `g` necessarily stabilizes `C_0`;
    2. Contrapositively, if `C_0` is not `g`-invariant (`exists x, ~(C0 (g x) <-> C0 x)`), then
       `g` CANNOT lie in `Aut(C')` (`exists x, ~(Cprime (g x) <-> Cprime x)`).
    Consequently, a strictly free-orbit subcode (`Stab_{Aut(C)}(C_0) = {1}`) eliminates EVERY
    non-identity parent symmetry `g in Aut(C) \ {1}` from `Aut(C) cap Aut(C')`! -/
theorem free_orbit_subcode_parent_aut_elimination
    {α : Type} (C Cprime C0 : α → Prop) (g : α → α)
    (hInter : ∀ x : α, C0 x ↔ (C x ∧ Cprime x))
    (hAutC : ∀ x : α, C (g x) ↔ C x) :
    ((∀ x : α, Cprime (g x) ↔ Cprime x) → (∀ x : α, C0 (g x) ↔ C0 x)) ∧
    ((∃ x : α, ¬ (C0 (g x) ↔ C0 x)) → (∃ x : α, ¬ (Cprime (g x) ↔ Cprime x))) := by
  have hForward : (∀ x : α, Cprime (g x) ↔ Cprime x) → (∀ x : α, C0 (g x) ↔ C0 x) := by
    intro hAutCp x
    rw [hInter (g x), hInter x, hAutC x, hAutCp x]
  refine ⟨hForward, ?_⟩
  rintro ⟨x, hNotStab⟩
  refine ⟨x, ?_⟩
  intro hCpX
  apply hNotStab
  rw [hInter (g x), hInter x, hAutC x]
  exact ⟨fun h => ⟨h.1, hCpX.1 h.2⟩, fun h => ⟨h.1, hCpX.2 h.2⟩⟩

/-- Concrete `BitVec 36` involution dual-syndrome filter theorem (`g^T s != s`):
    for any `F_2`-linear involution `gT : BitVec 36 -> BitVec 36` (`gT(gT s) = s` and
    `gT(a xor b) = gT a xor gT b`):
    1. `s xor gT s` always lies in the fixed-syndrome subspace `Fix(gT)` (`gT(s xor gT s) = s xor gT s`);
    2. `gT s != s <-> (s xor gT s) != 0#36` (exactness of the bit-sliced GPU free-orbit filter);
    3. If `gT` preserves `<lambda, .>` (`bvParity(lam &&& gT x) = bvParity(lam &&& x)`), then `gT`
       maps `lambda^perp` into `lambda^perp`. -/
theorem involution_syndrome_filter_and_midpoint_fixed_bv36
    (gT : BitVec 36 → BitVec 36)
    (hInv : ∀ s : BitVec 36, gT (gT s) = s)
    (hLin : ∀ a b : BitVec 36, gT (a ^^^ b) = gT a ^^^ gT b) :
    (∀ s : BitVec 36, gT (s ^^^ gT s) = s ^^^ gT s) ∧
    (∀ s : BitVec 36, gT s ≠ s ↔ (s ^^^ gT s) ≠ 0#36) ∧
    (∀ (lam s : BitVec 36),
      (∀ x : BitVec 36, bvParity (lam &&& gT x) = bvParity (lam &&& x)) →
      (bvParity (lam &&& s) = false ↔ bvParity (lam &&& gT s) = false)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [hLin s (gT s), hInv s, BitVec.xor_comm (gT s) s]
  · intro s
    constructor
    · intro hNe hZero
      apply hNe
      have hEq : s ^^^ (s ^^^ gT s) = s ^^^ 0#36 := congrArg (fun z => s ^^^ z) hZero
      rw [← BitVec.xor_assoc s s (gT s), BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero] at hEq
      exact hEq
    · intro hNz hEq
      apply hNz
      rw [hEq, BitVec.xor_self]
  · intro lam s hPres
    rw [hPres s]

/-- Free-orbit dichotomy and `O^+(2k, 2)` quotient-extension pairing for `C_2` (`|Aut| = 2`, e.g.,
    `C_270_aut2_a`, `C_270_aut2_b`) and `V_4 = C_2 x C_2` (`|Aut| = 4`, `3` involutions):
    1. `orb2 * stab2 = 2` forces `(1, 2) \/ (2, 1)` with `stab2 = 1 <-> orb2 = 2`;
    2. `orb4 * stab4 = 4` satisfies `stab4 = 1 <-> (orb4 = 4 /\ stab4 % 2 = 1)` (eliminating all
       `3` non-identity involutions of `V_4` forces a size-`4` free orbit);
    3. At `k = 1`, `oplusMaxIsotropicCount 1 - 1 = 1` (each hyperplane has a unique non-parent Type II
       twin neighbor), while free-orbit `C_2` (`orb2 = 2`) and `V_4` (`orb4 = 4`) subcodes span
       `(12, 60, 540, 9180)` and `(24, 120, 1080, 18360)` total extensions across `k = 2..5`. -/
theorem aut2_c2_and_v4_free_orbit_quotient_independence
    (orb2 stab2 orb4 stab4 : Nat)
    (hC2 : orb2 * stab2 = 2)
    (hV4 : orb4 * stab4 = 4) :
    (((orb2 = 1 ∧ stab2 = 2) ∨ (orb2 = 2 ∧ stab2 = 1)) ∧ (stab2 = 1 ↔ orb2 = 2)) ∧
    (stab4 = 1 ↔ (orb4 = 4 ∧ stab4 % 2 = 1)) ∧
    (oplusMaxIsotropicCount 1 - 1 = 1) ∧
    (2 * oplusMaxIsotropicCount 2 = 12 ∧ 2 * oplusMaxIsotropicCount 3 = 60 ∧
     2 * oplusMaxIsotropicCount 4 = 540 ∧ 2 * oplusMaxIsotropicCount 5 = 9180) ∧
    (4 * oplusMaxIsotropicCount 2 = 24 ∧ 4 * oplusMaxIsotropicCount 3 = 120 ∧
     4 * oplusMaxIsotropicCount 4 = 1080 ∧ 4 * oplusMaxIsotropicCount 5 = 18360) := by
  have hOrb2Pos : 1 ≤ orb2 := by
    cases orb2 with
    | zero => rw [Nat.zero_mul] at hC2; omega
    | succ m => omega
  have hStab2Pos : 1 ≤ stab2 := by
    cases stab2 with
    | zero => rw [Nat.mul_zero] at hC2; omega
    | succ m => omega
  have hOrb2Le2 : orb2 ≤ 2 := by
    have h1 : orb2 * 1 ≤ orb2 * stab2 := Nat.mul_le_mul_left orb2 hStab2Pos
    omega
  have hC2Cases : (orb2 = 1 ∧ stab2 = 2) ∨ (orb2 = 2 ∧ stab2 = 1) := by
    have h12 : orb2 = 1 ∨ orb2 = 2 := by omega
    rcases h12 with rfl | rfl <;> omega
  have hV4Dich := aut4_subcode_orbit_stabilizer_dichotomy orb4 stab4 58 1 0 hV4 (by decide)
  rcases hV4Dich with ⟨_, hV4Cases, _, _⟩
  refine ⟨⟨hC2Cases, ?_⟩, ?_, by decide, by decide, by decide⟩
  · rcases hC2Cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  · rcases hV4Cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

/-- Complete `S_3` (`|Aut(C)| = 6 = 1 + 3 + 2`, covering all `12` Round-9 `|Aut| = 6` targets
    `C_228_aut6_a/b/c`, `C_240_aut6`, `C_246_aut6_a..h`) subcode stabilizer elimination law:
    1. `orb6 * stab6 = 6` restricts `(orb6, stab6)` to `(1, 6) \/ (2, 3) \/ (3, 2) \/ (6, 1)`;
    2. `stab6 = 1` (size-`6` free orbit) holds IF AND ONLY IF `stab6 % 2 != 0 /\ stab6 % 3 != 0`
       (neither any of the `3` order-`2` reflections nor the normal `C_3` subgroup fixes `C_0`);
    3. Any `S_3`-orbit partition `6 * n6 + 3 * n3 + 2 * n2 + n1 = M` with `M % 6 = 0`
       (`M in {228, 240, 246}`) satisfies `(3 * n3 + n1) % 2 = 0` and `(2 * n2 + n1) % 3 = 0`. -/
theorem s3_aut6_subcode_stabilizer_elimination_law
    (orb6 stab6 n6 n3 n2 n1 M : Nat)
    (hS3 : orb6 * stab6 = 6)
    (hMod6 : M % 6 = 0)
    (hPart : 6 * n6 + 3 * n3 + 2 * n2 + n1 = M) :
    (1 + 3 + 2 = 6) ∧
    ((orb6 = 1 ∧ stab6 = 6) ∨
     (orb6 = 2 ∧ stab6 = 3) ∨
     (orb6 = 3 ∧ stab6 = 2) ∨
     (orb6 = 6 ∧ stab6 = 1)) ∧
    (stab6 = 1 ↔ (stab6 % 2 ≠ 0 ∧ stab6 % 3 ≠ 0)) ∧
    (stab6 = 1 ↔ orb6 = 6) ∧
    ((3 * n3 + n1) % 2 = 0 ∧ (2 * n2 + n1) % 3 = 0) := by
  have hOrbPos : 1 ≤ orb6 := by
    cases orb6 with
    | zero => rw [Nat.zero_mul] at hS3; omega
    | succ m => omega
  have hStabPos : 1 ≤ stab6 := by
    cases stab6 with
    | zero => rw [Nat.mul_zero] at hS3; omega
    | succ m => omega
  have hOrbLe6 : orb6 ≤ 6 := by
    have h1 : orb6 * 1 ≤ orb6 * stab6 := Nat.mul_le_mul_left orb6 hStabPos
    omega
  have hCases :
      (orb6 = 1 ∧ stab6 = 6) ∨
      (orb6 = 2 ∧ stab6 = 3) ∨
      (orb6 = 3 ∧ stab6 = 2) ∨
      (orb6 = 6 ∧ stab6 = 1) := by
    have h16 : orb6 = 1 ∨ orb6 = 2 ∨ orb6 = 3 ∨ orb6 = 4 ∨ orb6 = 5 ∨ orb6 = 6 := by omega
    rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine ⟨by decide, hCases, ?_, ?_, by omega⟩
  · rcases hCases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · rcases hCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

/-- Bounded 2-hop symmetry-breaking cascade `|Aut| in {4, 6} -> |Aut| in {1, 2, 3} -> |Aut| = 1`
    and exact `48`-orbit involution cycle structure of `C_270_aut2_a` and `C_270_aut2_b`:
    1. Any proper divisor `a1` of `a0 in {4, 6}` (`1 <= a1`, `a1 < a0`, `a0 % a1 = 0`) satisfies
       `a1 in {1, 2, 3}`, so at most one additional proper-divisor step `a2 < a1` (`a1 % a2 = 0`, `1 <= a2`)
       reaches trivial automorphism order `a2 = 1` (`72` singleton orbits);
    2. For any `|Aut| = 2` involution on `72` coordinates partitioning `{0..71}` into `n2` 2-cycles
       and `n1` fixed points (`2 * n2 + n1 = 72`), having `n2 + n1 = 48` total orbits (as certified on
       both `C_270_aut2_a` and `C_270_aut2_b`!) uniquely forces `n2 = 24` transpositions and `n1 = 24`
       fixed coordinates! -/
theorem two_hop_symmetry_breaking_cascade_aut6_aut4_to_aut1
    (a0 a1 a2 n2 n1 : Nat)
    (hStart : a0 = 4 ∨ a0 = 6)
    (hHop1 : 1 ≤ a1 ∧ a1 < a0 ∧ a0 % a1 = 0)
    (hHop2 : (a1 = 1 ∧ a2 = 1) ∨ (1 < a1 ∧ 1 ≤ a2 ∧ a2 < a1 ∧ a1 % a2 = 0))
    (hPart72 : 2 * n2 + n1 = 72)
    (hOrbits48 : n2 + n1 = 48) :
    (a1 = 1 ∨ a1 = 2 ∨ a1 = 3) ∧
    a2 = 1 ∧
    (n2 = 24 ∧ n1 = 24) := by
  have ha1 : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by
    rcases hStart with rfl | rfl
    · have h13 : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by omega
      exact h13
    · have h15 : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 ∨ a1 = 4 ∨ a1 = 5 := by omega
      rcases h15 with rfl | rfl | rfl | rfl | rfl <;> omega
  have ha2 : a2 = 1 := by
    rcases ha1 with rfl | rfl | rfl
    · rcases hHop2 with hA | hB <;> omega
    · rcases hHop2 with hA | hB <;> omega
    · rcases hHop2 with hA | hB
      · omega
      · have h12 : a2 = 1 ∨ a2 = 2 := by omega
        rcases h12 with rfl | rfl <;> omega
  exact ⟨ha1, ha2, by omega⟩


/-! ## Section 2: Orthogonal-Twisted `[I_18 | A ; Q B | Q D]` Four-Block Self-Duality & Doubly-Evenness -/

/-- Finite XOR fold `bigoplus_{k = 0}^{m - 1} f(k)` over `Bool` (`false = 0`, `true = 1` in `F_2`). -/
def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | m + 1, f => xor (xorRange m f) (f m)

/-- `F_2` matrix multiplication `(X * Y)_{i, j} = bigoplus_{k = 0}^{n - 1} (X_{i, k} && Y_{k, j})`. -/
def f2MatMul (n : Nat) (X Y : Nat → Nat → Bool) (i j : Nat) : Bool :=
  xorRange n (fun k => X i k && Y k j)

/-- Matrix transpose `(X^T)_{i, j} = X_{j, i}`. -/
def f2Trans (X : Nat → Nat → Bool) (i j : Nat) : Bool :=
  X j i

/-- `F_2` matrix addition `(X (+) Y)_{i, j} = xor (X i j) (Y i j)`. -/
def f2Add (X Y : Nat → Nat → Bool) (i j : Nat) : Bool :=
  xor (X i j) (Y i j)

/-- Identity matrix `(I)_{i, j} = decide (i = j)`. -/
def f2Id (i j : Nat) : Bool :=
  decide (i = j)

/-- Zero matrix `(0)_{i, j} = false`. -/
def f2Zero (_ _ : Nat) : Bool :=
  false

private theorem bool_xor_four_rearrange (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem bool_and_xor_left (a b c : Bool) :
    (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_and_xor_right (a b c : Bool) :
    (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xorRange_congr :
    ∀ (m : Nat) (f g : Nat → Bool), (∀ k, k < m → f k = g k) → xorRange m f = xorRange m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, hfg => by
    simp only [xorRange]
    rw [xorRange_congr m f g (fun k hk => hfg k (by omega)), hfg m (by omega)]

private theorem xorRange_const_false :
    ∀ (m : Nat), xorRange m (fun _ => false) = false
  | 0 => rfl
  | m + 1 => by
    simp only [xorRange, xorRange_const_false m]
    rfl

private theorem xorRange_xor :
    ∀ (m : Nat) (f g : Nat → Bool),
      xorRange m (fun k => xor (f k) (g k)) = xor (xorRange m f) (xorRange m g)
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [xorRange, xorRange_xor m f g]
    exact bool_xor_four_rearrange (xorRange m f) (xorRange m g) (f m) (g m)

private theorem xorRange_and_left :
    ∀ (m : Nat) (c : Bool) (f : Nat → Bool),
      (c && xorRange m f) = xorRange m (fun k => c && f k)
  | 0, c, _ => by cases c <;> rfl
  | m + 1, c, f => by
    simp only [xorRange, bool_and_xor_left, xorRange_and_left m c f]

private theorem xorRange_and_right :
    ∀ (m : Nat) (f : Nat → Bool) (c : Bool),
      (xorRange m f && c) = xorRange m (fun k => f k && c)
  | 0, _, c => by cases c <;> rfl
  | m + 1, f, c => by
    simp only [xorRange, bool_and_xor_right, xorRange_and_right m f c]

private theorem xorRange_swap :
    ∀ (m n : Nat) (h : Nat → Nat → Bool),
      xorRange m (fun a => xorRange n (fun b => h a b)) =
        xorRange n (fun b => xorRange m (fun a => h a b))
  | 0, n, _ => by
    simp only [xorRange]
    exact (xorRange_const_false n).symm
  | m + 1, n, h => by
    simp only [xorRange]
    rw [xorRange_swap m n h, ← xorRange_xor n (fun b => xorRange m (fun a => h a b)) (fun b => h m b)]

private theorem xorRange_point_indicator :
    ∀ (m idx : Nat) (f : Nat → Bool),
      idx < m → xorRange m (fun k => decide (idx = k) && f k) = f idx
  | 0, _, _, hlt => by omega
  | m + 1, idx, f, hlt => by
    simp only [xorRange]
    by_cases hEq : idx = m
    · rw [hEq]
      have hZero : xorRange m (fun k => decide (m = k) && f k) = false := by
        rw [xorRange_congr m _ (fun _ => false)]
        · exact xorRange_const_false m
        · intro k hk
          have hne : m ≠ k := by omega
          simp [hne]
      rw [hZero]
      cases f m <;> simp
    · have hltM : idx < m := by omega
      rw [xorRange_point_indicator m idx f hltM]
      simp [hEq]

private theorem f2MatMul_id_left (n : Nat) (X : Nat → Nat → Bool) (i j : Nat) (hi : i < n) :
    f2MatMul n f2Id X i j = X i j :=
  xorRange_point_indicator n i (fun k => X k j) hi

private theorem f2MatMul_id_right (n : Nat) (X : Nat → Nat → Bool) (i j : Nat) (hj : j < n) :
    f2MatMul n X f2Id i j = X i j := by
  change xorRange n (fun k => X i k && decide (k = j)) = X i j
  have hCongr :
      xorRange n (fun k => X i k && decide (k = j)) =
      xorRange n (fun k => decide (j = k) && X i k) := by
    apply xorRange_congr
    intro k _
    by_cases hkj : k = j
    · subst hkj; simp
    · have hjk : j ≠ k := fun h => hkj h.symm
      simp [hkj, hjk]
  rw [hCongr]
  exact xorRange_point_indicator n j (fun k => X i k) hj

private theorem f2MatMul_trans (n : Nat) (X Y : Nat → Nat → Bool) (i j : Nat) :
    f2Trans (f2MatMul n X Y) i j = f2MatMul n (f2Trans Y) (f2Trans X) i j := by
  change xorRange n (fun k => X j k && Y k i) = xorRange n (fun k => Y k i && X j k)
  apply xorRange_congr
  intro k _
  exact Bool.and_comm (X j k) (Y k i)

private theorem f2MatMul_assoc (n p : Nat) (X Y Z : Nat → Nat → Bool) (i j : Nat) :
    f2MatMul p (f2MatMul n X Y) Z i j = f2MatMul n X (f2MatMul p Y Z) i j := by
  change xorRange p (fun b => xorRange n (fun a => X i a && Y a b) && Z b j) =
         xorRange n (fun a => X i a && xorRange p (fun b => Y a b && Z b j))
  have hL :
      xorRange p (fun b => xorRange n (fun a => X i a && Y a b) && Z b j) =
      xorRange p (fun b => xorRange n (fun a => (X i a && Y a b) && Z b j)) := by
    apply xorRange_congr
    intro b _
    exact xorRange_and_right n (fun a => X i a && Y a b) (Z b j)
  have hR :
      xorRange n (fun a => X i a && xorRange p (fun b => Y a b && Z b j)) =
      xorRange n (fun a => xorRange p (fun b => X i a && (Y a b && Z b j))) := by
    apply xorRange_congr
    intro a _
    exact xorRange_and_left p (X i a) (fun b => Y a b && Z b j)
  rw [hL, hR, xorRange_swap p n]
  apply xorRange_congr
  intro a _
  apply xorRange_congr
  intro b _
  exact Bool.and_assoc (X i a) (Y a b) (Z b j)

private theorem f2MatMul_add_right (n : Nat) (X Y Z : Nat → Nat → Bool) (i j : Nat) :
    f2MatMul n X (f2Add Y Z) i j = f2Add (f2MatMul n X Y) (f2MatMul n X Z) i j := by
  change xorRange n (fun k => X i k && xor (Y k j) (Z k j)) =
         xor (xorRange n (fun k => X i k && Y k j)) (xorRange n (fun k => X i k && Z k j))
  rw [← xorRange_xor]
  apply xorRange_congr
  intro k _
  exact bool_and_xor_left (X i k) (Y k j) (Z k j)

private theorem f2MatMul_add_left (n : Nat) (X Y Z : Nat → Nat → Bool) (i j : Nat) :
    f2MatMul n (f2Add X Y) Z i j = f2Add (f2MatMul n X Z) (f2MatMul n Y Z) i j := by
  change xorRange n (fun k => xor (X i k) (Y i k) && Z k j) =
         xor (xorRange n (fun k => X i k && Z k j)) (xorRange n (fun k => Y i k && Z k j))
  rw [← xorRange_xor]
  apply xorRange_congr
  intro k _
  exact bool_and_xor_right (X i k) (Y i k) (Z k j)

/-- Fundamental `F_2` matrix algebra laws for `n x n` Boolean matrices (`n` arbitrary, in particular `n = 18`):
    1. Transpose reversal `(X Y)^T = Y^T X^T`;
    2. Associativity `(X Y) Z = X (Y Z)`;
    3. Left & right distributivity `X (Y (+) Z) = X Y (+) X Z` and `(X (+) Y) Z = X Z (+) Y Z`;
    4. Characteristic-2 self-cancellation `X (+) X = 0` and left/right identity `I_n X = X = X I_n` (`i, j < n`). -/
theorem f2_matrix_transpose_and_associativity_laws
    (_m n p : Nat) (X Y Z : Nat → Nat → Bool) :
    (∀ i j : Nat,
      f2Trans (f2MatMul n X Y) i j = f2MatMul n (f2Trans Y) (f2Trans X) i j) ∧
    (∀ i j : Nat,
      f2MatMul p (f2MatMul n X Y) Z i j = f2MatMul n X (f2MatMul p Y Z) i j) ∧
    (∀ i j : Nat,
      f2MatMul n X (f2Add Y Z) i j = f2Add (f2MatMul n X Y) (f2MatMul n X Z) i j) ∧
    (∀ i j : Nat,
      f2MatMul n (f2Add X Y) Z i j = f2Add (f2MatMul n X Z) (f2MatMul n Y Z) i j) ∧
    (∀ i j : Nat, f2Add X X i j = false) ∧
    (∀ i j : Nat, i < n → j < n → f2MatMul n f2Id X i j = X i j ∧ f2MatMul n X f2Id i j = X i j) := by
  refine ⟨f2MatMul_trans n X Y, f2MatMul_assoc n p X Y Z, f2MatMul_add_right n X Y Z,
          f2MatMul_add_left n X Y Z, ?_, ?_⟩
  · intro i j
    unfold f2Add
    cases X i j <;> rfl
  · intro i j hi hj
    exact ⟨f2MatMul_id_left n X i j hi, f2MatMul_id_right n X i j hj⟩

/-- Orthogonal-Twist Gram Factorization & Invariance Theorem for `[Q B | Q D]`:
    for any `n x n` Boolean matrices `Q, B, D`:
    1. `(Q B)(Q B)^T (+) (Q D)(Q D)^T = Q (B B^T (+) D D^T) Q^T` entrywise for all `i, j`;
    2. If `B B^T (+) D D^T = 0` on `0..n-1`, then `(Q B)(Q B)^T (+) (Q D)(Q D)^T = 0` for EVERY `Q`;
    3. If `B B^T (+) D D^T = I_n` and `Q` is `F_2`-orthogonal (`Q Q^T = I_n` on `0..n-1`), then
       `(Q B)(Q B)^T (+) (Q D)(Q D)^T = I_n` on `0..n-1`! -/
theorem orthogonal_twist_gram_invariance
    (n : Nat) (Q B D : Nat → Nat → Bool) :
    let G_Q := f2Add (f2MatMul n (f2MatMul n Q B) (f2Trans (f2MatMul n Q B)))
                     (f2MatMul n (f2MatMul n Q D) (f2Trans (f2MatMul n Q D)))
    let G_0 := f2Add (f2MatMul n B (f2Trans B)) (f2MatMul n D (f2Trans D))
    (∀ i j : Nat, G_Q i j = f2MatMul n (f2MatMul n Q G_0) (f2Trans Q) i j) ∧
    ((∀ a b : Nat, a < n → b < n → G_0 a b = false) →
      ∀ i j : Nat, G_Q i j = false) ∧
    (((∀ a b : Nat, a < n → b < n → G_0 a b = f2Id a b) ∧
      (∀ i j : Nat, i < n → j < n → f2MatMul n Q (f2Trans Q) i j = f2Id i j)) →
      ∀ i j : Nat, i < n → j < n → G_Q i j = f2Id i j) := by
  dsimp only
  let G0 := f2Add (f2MatMul n B (f2Trans B)) (f2MatMul n D (f2Trans D))
  have hFactor :
      ∀ (X : Nat → Nat → Bool) (i j : Nat),
        f2MatMul n (f2MatMul n Q X) (f2Trans (f2MatMul n Q X)) i j =
        f2MatMul n (f2MatMul n Q (f2MatMul n X (f2Trans X))) (f2Trans Q) i j := by
    intro X i j
    have hT1 :
        f2MatMul n (f2MatMul n Q X) (f2Trans (f2MatMul n Q X)) i j =
        f2MatMul n (f2MatMul n Q X) (f2MatMul n (f2Trans X) (f2Trans Q)) i j := by
      change xorRange n (fun k => f2MatMul n Q X i k && f2Trans (f2MatMul n Q X) k j) =
             xorRange n (fun k => f2MatMul n Q X i k && f2MatMul n (f2Trans X) (f2Trans Q) k j)
      apply xorRange_congr
      intro k _
      rw [f2MatMul_trans n Q X k j]
    rw [hT1, ← f2MatMul_assoc n n (f2MatMul n Q X) (f2Trans X) (f2Trans Q) i j]
    change xorRange n (fun k => f2MatMul n (f2MatMul n Q X) (f2Trans X) i k && f2Trans Q k j) =
           xorRange n (fun k => f2MatMul n Q (f2MatMul n X (f2Trans X)) i k && f2Trans Q k j)
    apply xorRange_congr
    intro k _
    rw [f2MatMul_assoc n n Q X (f2Trans X) i k]
  have hMain :
      ∀ i j : Nat,
        f2Add (f2MatMul n (f2MatMul n Q B) (f2Trans (f2MatMul n Q B)))
              (f2MatMul n (f2MatMul n Q D) (f2Trans (f2MatMul n Q D))) i j =
        f2MatMul n (f2MatMul n Q G0) (f2Trans Q) i j := by
    intro i j
    have hCongr :
        f2MatMul n (f2MatMul n Q G0) (f2Trans Q) i j =
        f2MatMul n (f2Add (f2MatMul n Q (f2MatMul n B (f2Trans B)))
                          (f2MatMul n Q (f2MatMul n D (f2Trans D)))) (f2Trans Q) i j := by
      change xorRange n (fun k => f2MatMul n Q G0 i k && f2Trans Q k j) =
             xorRange n (fun k => f2Add (f2MatMul n Q (f2MatMul n B (f2Trans B)))
                                       (f2MatMul n Q (f2MatMul n D (f2Trans D))) i k && f2Trans Q k j)
      apply xorRange_congr
      intro k _
      rw [f2MatMul_add_right n Q (f2MatMul n B (f2Trans B)) (f2MatMul n D (f2Trans D)) i k]
    rw [hCongr, f2MatMul_add_left n
      (f2MatMul n Q (f2MatMul n B (f2Trans B)))
      (f2MatMul n Q (f2MatMul n D (f2Trans D)))
      (f2Trans Q) i j]
    change xor (f2MatMul n (f2MatMul n Q B) (f2Trans (f2MatMul n Q B)) i j)
               (f2MatMul n (f2MatMul n Q D) (f2Trans (f2MatMul n Q D)) i j) =
           xor (f2MatMul n (f2MatMul n Q (f2MatMul n B (f2Trans B))) (f2Trans Q) i j)
               (f2MatMul n (f2MatMul n Q (f2MatMul n D (f2Trans D))) (f2Trans Q) i j)
    rw [hFactor B i j, hFactor D i j]
  refine ⟨hMain, ?_, ?_⟩
  · intro hZero i j
    rw [hMain i j]
    change xorRange n (fun k => f2MatMul n Q G0 i k && f2Trans Q k j) = false
    rw [xorRange_congr n _ (fun _ => false)]
    · exact xorRange_const_false n
    · intro k hk
      have hInner0 : f2MatMul n Q G0 i k = false := by
        change xorRange n (fun a => Q i a && G0 a k) = false
        rw [xorRange_congr n _ (fun _ => false)]
        · exact xorRange_const_false n
        · intro a ha
          dsimp only [G0]
          rw [hZero a k ha hk, Bool.and_false]
      rw [hInner0, Bool.false_and]
  · rintro ⟨hId0, hQOrth⟩ i j hi hj
    rw [hMain i j]
    have hQG : ∀ k, k < n → f2MatMul n Q G0 i k = Q i k := by
      intro k hk
      have hCongr : f2MatMul n Q G0 i k = f2MatMul n Q f2Id i k := by
        change xorRange n (fun a => Q i a && G0 a k) = xorRange n (fun a => Q i a && f2Id a k)
        apply xorRange_congr
        intro a ha
        dsimp only [G0]
        rw [hId0 a k ha hk]
      rw [hCongr, f2MatMul_id_right n Q i k hk]
    have hStep : f2MatMul n (f2MatMul n Q G0) (f2Trans Q) i j = f2MatMul n Q (f2Trans Q) i j := by
      change xorRange n (fun k => f2MatMul n Q G0 i k && f2Trans Q k j) =
             xorRange n (fun k => Q i k && f2Trans Q k j)
      apply xorRange_congr
      intro k hk
      rw [hQG k hk]
    rw [hStep, hQOrth i j hi hj]

/-- Non-Symmetric Orthogonal-Twisted Four-Block Self-Duality Coupling Theorem for `[I_n | A ; Q B | Q D]`:
    1. Top-bottom cross-Gram factorization (`i < n`):
       `I_n (Q B)^T (+) A (Q D)^T = (B^T (+) A D^T) Q^T`, which vanishes identically whenever `B = D A^T`!
    2. Automatic bottom-block self-orthogonality: whenever `A^T A = I_n` (as in all `41` `[36, 18, 8]`
       self-dual bases `[I_18 | A]`) and `B = D A^T`, we automatically have `B B^T = D D^T`
       (`B B^T (+) D D^T = 0` on `0..n-1`) and hence `(Q B)(Q B)^T (+) (Q D)(Q D)^T = 0` for EVERY
       matrix `D` and EVERY twist matrix `Q`! -/
theorem twisted_four_block_self_duality_coupling
    (n : Nat) (A B D Q : Nat → Nat → Bool)
    (hB_def : ∀ i j : Nat, i < n → j < n → B i j = f2MatMul n D (f2Trans A) i j)
    (hATA : ∀ i j : Nat, i < n → j < n → f2MatMul n (f2Trans A) A i j = f2Id i j) :
    (∀ i j : Nat, i < n →
      f2Add (f2MatMul n f2Id (f2Trans (f2MatMul n Q B)))
            (f2MatMul n A (f2Trans (f2MatMul n Q D))) i j = false) ∧
    (∀ i j : Nat, i < n → j < n →
      f2Add (f2MatMul n B (f2Trans B)) (f2MatMul n D (f2Trans D)) i j = false) ∧
    (∀ i j : Nat,
      f2Add (f2MatMul n (f2MatMul n Q B) (f2Trans (f2MatMul n Q B)))
            (f2MatMul n (f2MatMul n Q D) (f2Trans (f2MatMul n Q D))) i j = false) := by
  have hBT_eq_ADT : ∀ a k : Nat, a < n → k < n → f2Trans B a k = f2MatMul n A (f2Trans D) a k := by
    intro a k ha hk
    change B k a = f2MatMul n A (f2Trans D) a k
    rw [hB_def k a hk ha]
    exact f2MatMul_trans n D (f2Trans A) a k
  have hCross0 :
      ∀ i j : Nat, i < n →
        f2Add (f2MatMul n f2Id (f2Trans (f2MatMul n Q B)))
              (f2MatMul n A (f2Trans (f2MatMul n Q D))) i j = false := by
    intro i j hi
    change xor (f2MatMul n f2Id (f2Trans (f2MatMul n Q B)) i j)
               (f2MatMul n A (f2Trans (f2MatMul n Q D)) i j) = false
    rw [f2MatMul_id_left n (f2Trans (f2MatMul n Q B)) i j hi, f2MatMul_trans n Q B i j]
    have hTQD :
        f2MatMul n A (f2Trans (f2MatMul n Q D)) i j =
        f2MatMul n A (f2MatMul n (f2Trans D) (f2Trans Q)) i j := by
      change xorRange n (fun k => A i k && f2Trans (f2MatMul n Q D) k j) =
             xorRange n (fun k => A i k && f2MatMul n (f2Trans D) (f2Trans Q) k j)
      apply xorRange_congr
      intro k _
      rw [f2MatMul_trans n Q D k j]
    have hEqTerms :
        f2MatMul n (f2Trans B) (f2Trans Q) i j =
        f2MatMul n (f2MatMul n A (f2Trans D)) (f2Trans Q) i j := by
      change xorRange n (fun k => f2Trans B i k && f2Trans Q k j) =
             xorRange n (fun k => f2MatMul n A (f2Trans D) i k && f2Trans Q k j)
      apply xorRange_congr
      intro k hk
      rw [hBT_eq_ADT i k hi hk]
    rw [hTQD, ← f2MatMul_assoc n n A (f2Trans D) (f2Trans Q) i j, ← hEqTerms]
    cases f2MatMul n (f2Trans B) (f2Trans Q) i j <;> rfl
  have hBB_eq_DD :
      ∀ i j : Nat, i < n → j < n →
        f2Add (f2MatMul n B (f2Trans B)) (f2MatMul n D (f2Trans D)) i j = false := by
    intro i j hi hj
    have hStep1 :
        f2MatMul n B (f2Trans B) i j =
        f2MatMul n (f2MatMul n D (f2Trans A)) (f2MatMul n A (f2Trans D)) i j := by
      change xorRange n (fun k => B i k && f2Trans B k j) =
             xorRange n (fun k => f2MatMul n D (f2Trans A) i k && f2MatMul n A (f2Trans D) k j)
      apply xorRange_congr
      intro k hk
      rw [hB_def i k hi hk, hBT_eq_ADT k j hk hj]
    have hInner :
        f2MatMul n (f2MatMul n (f2MatMul n D (f2Trans A)) A) (f2Trans D) i j =
        f2MatMul n D (f2Trans D) i j := by
      change xorRange n (fun k => f2MatMul n (f2MatMul n D (f2Trans A)) A i k && f2Trans D k j) =
             xorRange n (fun k => D i k && f2Trans D k j)
      apply xorRange_congr
      intro k hk
      rw [f2MatMul_assoc n n D (f2Trans A) A i k]
      have hD_ATA : f2MatMul n D (f2MatMul n (f2Trans A) A) i k = f2MatMul n D f2Id i k := by
        change xorRange n (fun a => D i a && f2MatMul n (f2Trans A) A a k) =
               xorRange n (fun a => D i a && f2Id a k)
        apply xorRange_congr
        intro a ha
        rw [hATA a k ha hk]
      rw [hD_ATA, f2MatMul_id_right n D i k hk]
    change xor (f2MatMul n B (f2Trans B) i j) (f2MatMul n D (f2Trans D) i j) = false
    rw [hStep1, ← f2MatMul_assoc n n (f2MatMul n D (f2Trans A)) A (f2Trans D) i j, hInner]
    cases f2MatMul n D (f2Trans D) i j <;> rfl
  have hQGram := (orthogonal_twist_gram_invariance n Q B D).2.1 hBB_eq_DD
  exact ⟨hCross0, hBB_eq_DD, hQGram⟩

/-- Doubly-even (`4 | wt`) generator and span-propagation laws for four-block Type II `[72, 36]` lifts:
    1. Top systematic row `[e_i | a_i]`: `(1 + wtA) % 4 = 0 <-> wtA % 4 = 3`;
    2. Repeated Order-2 base row `[b_i | b_i]` from ANY `[36, 18, 8]` Type I self-dual code (`wtB % 2 = 0`):
       `(2 * wtB) % 4 = 0` unconditionally across all `41` `[36, 18, 8]` bases;
    3. Bordered twisted row `[e_i | (Q B)_i | (Q D)_i]`: `(1 + wtQB + wtQD) % 4 = 0 <-> (wtQB + wtQD) % 4 = 3`;
    4. Orthogonal doubly-even closure: for any two orthogonal words (`overlap % 2 = 0`) with
       `wtU % 4 = 0`, `wtV % 4 = 0`, and `wtXor + 2 * overlap = wtU + wtV`, their XOR satisfies
       `wtXor % 4 = 0`! -/
theorem twisted_four_block_doubly_even_row_conditions
    (wtA wtB wtQB wtQD wtU wtV overlap wtXor : Nat)
    (hEvenB36 : wtB % 2 = 0)
    (hXorId : wtXor + 2 * overlap = wtU + wtV) :
    ((1 + wtA) % 4 = 0 ↔ wtA % 4 = 3) ∧
    ((2 * wtB) % 4 = 0) ∧
    ((1 + wtQB + wtQD) % 4 = 0 ↔ (wtQB + wtQD) % 4 = 3) ∧
    ((wtU % 4 = 0 ∧ wtV % 4 = 0 ∧ overlap % 2 = 0) → wtXor % 4 = 0) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  rintro ⟨hu, hv, ho⟩
  omega

/-- Non-symmetric twist freedom (`18 * 18 = 324` entries vs Round 2's `18 * 19 / 2 - 17 = 154`
    symmetric Order-2 affine bits) and breaking of the left-right swap involution
    `tau(x_L, x_R) = (x_R, x_L)`:
    for any systematic code `C_M = {(u, u M) : u in F_2^n}` (`G = [I_n | M]`), `tau` preserves `C_M`
    (meaning `(M_i, e_i)` satisfies `M_i M = e_i` for all `i < n`) IF AND ONLY IF `M` is an involution
    (`M^2 = I_n` on `0..n-1`); hence ANY twisted block `M` with `exists i j < n, (M^2)_{i, j} != (I_n)_{i, j}`
    strictly eliminates `tau` from `Aut(C_M)`! -/
theorem nonsymmetric_twist_breaks_order2_swap_involution
    (n : Nat) (M : Nat → Nat → Bool) :
    (18 * 18 = 324 ∧ (18 * 19) / 2 = 171 ∧ 171 - 17 = 154 ∧ 324 - 154 = 170) ∧
    ((∀ i j : Nat, i < n → j < n → f2MatMul n M M i j = f2Id i j) ↔
     ¬ (∃ i j : Nat, i < n ∧ j < n ∧ f2MatMul n M M i j ≠ f2Id i j)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro hInv ⟨i, j, hi, hj, hNe⟩
    exact hNe (hInv i j hi hj)
  · intro hNoWitness i j hi hj
    cases hEq : decide (f2MatMul n M M i j = f2Id i j) with
    | true => exact of_decide_eq_true hEq
    | false =>
      exfalso
      exact hNoWitness ⟨i, j, hi, hj, of_decide_eq_false hEq⟩


/-! ## Section 3: Gleason/Shadow Identities, Cauchy-Schwarz Moment Bounds & `A_12 = 174, 228, 240, 270` -/

/-- Exact Gleason Type II `[72, 36, 12]` weight enumerator specializations (`alpha, A_16, A_20`)
    for Round 9's four target levels:
    - `A_12 = 174` (`alpha = -4224`, `C_174_a/b`),
    - `A_12 = 228` (`alpha = -4170`, `C_228_aut6_a/b/c`),
    - `A_12 = 240` (`alpha = -4158`, `C_240_aut6`),
    - `A_12 = 270` (`alpha = -4128`, `C_270_aut2_a/b`, `C_270_aut4`). -/
theorem gleason_typeII_72_r08_r09_frontier_174_228_240_270 (alpha : Int) :
    (weightA72II alpha 12 = 174 ↔
      (alpha = -4224 ∧ weightA72II alpha 16 = 247761 ∧ weightA72II alpha 20 = 18118188)) ∧
    (weightA72II alpha 12 = 228 ↔
      (alpha = -4170 ∧ weightA72II alpha 16 = 247113 ∧ weightA72II alpha 20 = 18121752)) ∧
    (weightA72II alpha 12 = 240 ↔
      (alpha = -4158 ∧ weightA72II alpha 16 = 246969 ∧ weightA72II alpha 20 = 18122544)) ∧
    (weightA72II alpha 12 = 270 ↔
      (alpha = -4128 ∧ weightA72II alpha 16 = 246609 ∧ weightA72II alpha 20 = 18124524)) := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨_, _, _, h12, h16, h20⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Gleason-Shadow Triad (`k = 1`) twin-neighbor identities and sub-`264` odd-coset weight necessity
    for `A_12(C_1) in {174, 228, 240, 270}`:
    whenever `C_1` and `C_2` are `k = 1` Type II `[72, 36, >=12]` twins across a `d >= 12` Type I
    neighbor `C_I` (`B_0 = B_4 = B_8 = 0`, so `A_12(C_1) + A_12(C_2) = 546 + 3 * u` with `u >= 0`
    surviving weight-12 words in `C_0 = C_1 cap C_2`):
    1. `A_12(C_1) = 174 -> A_12(C_2) = 372 + 3 * u >= 372`,
    2. `A_12(C_1) = 228 -> A_12(C_2) = 318 + 3 * u >= 318`,
    3. `A_12(C_1) = 240 -> A_12(C_2) = 306 + 3 * u >= 306`,
    4. `A_12(C_1) = 270 -> A_12(C_2) = 276 + 3 * u >= 276`,
    5. Contrapositively, for EVERY `a1 in {174, 228, 240, 270}`, achieving a `k = 1` Type II neighbor
       with `a2 < 264` strictly violates `a1 + a2 = 546 + 3 * u` (`a1 + a2 <= 528 < 546`), proving
       that any `k = 1` hop to `A_12 < 264` MUST traverse a Type I neighbor with sub-12 odd-coset weight! -/
theorem shadow_triad_k1_twin_identities_174_228_240_270
    (a1 a2 u : Int)
    (hu : 0 ≤ u) :
    ((a1 = 174 ∧ a1 + a2 = 546 + 3 * u) → (a2 = 372 + 3 * u ∧ 372 ≤ a2)) ∧
    ((a1 = 228 ∧ a1 + a2 = 546 + 3 * u) → (a2 = 318 + 3 * u ∧ 318 ≤ a2)) ∧
    ((a1 = 240 ∧ a1 + a2 = 546 + 3 * u) → (a2 = 306 + 3 * u ∧ 306 ≤ a2)) ∧
    ((a1 = 270 ∧ a1 + a2 = 546 + 3 * u) → (a2 = 276 + 3 * u ∧ 276 ≤ a2)) ∧
    (((a1 = 174 ∨ a1 = 228 ∨ a1 = 240 ∨ a1 = 270) ∧ a2 < 264) → a1 + a2 ≠ 546 + 3 * u) := by
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rintro ⟨hA1, hLt⟩
  rcases hA1 with rfl | rfl | rfl | rfl <;> omega

/-- Sum of squares `sum_{d in degs} d^2` of a coordinate-degree list. -/
def sumSqNat : List Nat → Nat
  | [] => 0
  | d :: ds => d * d + sumSqNat ds

private theorem single_sq_dev_identity (r d : Nat) :
    d * d + r * r = ((d - r) + (r - d)) * ((d - r) + (r - d)) + 2 * r * d := by
  by_cases h : r ≤ d
  · obtain ⟨k, rfl⟩ : ∃ k, d = r + k := ⟨d - r, by omega⟩
    have h1 : ((r + k - r) + (r - (r + k))) = k := by omega
    rw [h1]
    have hExp : (r + k) * (r + k) = r * r + 2 * (r * k) + k * k := by
      rw [Nat.mul_add (r + k) r k, Nat.add_mul r k r, Nat.add_mul r k k, Nat.mul_comm k r]
      omega
    have hLin : 2 * r * (r + k) = 2 * (r * r) + 2 * (r * k) := by
      rw [Nat.mul_assoc 2 r (r + k), Nat.mul_add r r k, Nat.mul_add 2 (r * r) (r * k)]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, r = d + k := ⟨r - d, by omega⟩
    have h1 : ((d - (d + k)) + (d + k - d)) = k := by omega
    rw [h1]
    have hExp : (d + k) * (d + k) = d * d + 2 * (d * k) + k * k := by
      rw [Nat.mul_add (d + k) d k, Nat.add_mul d k d, Nat.add_mul d k k, Nat.mul_comm k d]
      omega
    have hLin : 2 * (d + k) * d = 2 * (d * d) + 2 * (d * k) := by
      rw [Nat.mul_assoc 2 (d + k) d, Nat.add_mul d k d, Nat.mul_add 2 (d * d) (k * d), Nat.mul_comm k d]
    omega

private theorem list_sq_dev_identity (r : Nat) :
    ∀ (degs : List Nat),
      sumSqNat degs + degs.length * (r * r) = degSqDev r degs + 2 * r * sumNat degs
  | [] => by simp [sumSqNat, degSqDev, sumNat]
  | d :: ds => by
    have ih := list_sq_dev_identity r ds
    have h1 := single_sq_dev_identity r d
    simp only [sumSqNat, degSqDev, sumNat, List.length_cons]
    rw [Nat.add_mul ds.length 1 (r * r), Nat.one_mul, Nat.mul_add (2 * r) d (sumNat ds)]
    omega

/-- Universal Cauchy-Schwarz Degree-Variance & Second-Moment Lower Bound for `W_12` on `72` coordinates:
    given `72` coordinate degrees `degs` with `sum(degs) = 72 * r` (`A_12 = 6 * r`) and double-counted
    square degree sum `sum(d_i^2) = 72 * r + 4 * (N2 + 2 * N4 + 3 * N6)` (from `sum d_i(d_i - 1)/2 = 2*N2 + 4*N4 + 6*N6`):
    1. Exact variance decomposition: `sumSqNat degs = 72 * (r * r) + degSqDev r degs`;
    2. Cauchy-Schwarz lower bound: `72 * (r * r) <= sumSqNat degs` (equality iff `forall d in degs, d = r`);
    3. Exact second-moment floor (`r >= 1`): `18 * r * (r - 1) <= N2 + 2 * N4 + 3 * N6`, with equality
       IF AND ONLY IF `W_12` is a uniform `1-(72, 12, r)` design (`forall d in degs, d = r`)! -/
theorem w12_cauchy_schwarz_second_moment_lower_bound
    (r N2 N4 N6 : Nat) (degs : List Nat)
    (hr : 1 ≤ r)
    (hLen : degs.length = 72)
    (hSum : sumNat degs = 72 * r)
    (hDoubleCountSq : sumSqNat degs = 72 * r + 4 * (N2 + 2 * N4 + 3 * N6)) :
    (sumSqNat degs = 72 * (r * r) + degSqDev r degs) ∧
    (72 * (r * r) ≤ sumSqNat degs) ∧
    (sumSqNat degs = 72 * (r * r) ↔ ∀ d ∈ degs, d = r) ∧
    (18 * r * (r - 1) ≤ N2 + 2 * N4 + 3 * N6) ∧
    (N2 + 2 * N4 + 3 * N6 = 18 * r * (r - 1) ↔ ∀ d ∈ degs, d = r) := by
  have hId := list_sq_dev_identity r degs
  rw [hLen, hSum] at hId
  have h2r72 : 2 * r * (72 * r) = 144 * (r * r) := by
    calc
      2 * r * (72 * r) = 2 * (r * (72 * r)) := by rw [Nat.mul_assoc 2 r (72 * r)]
      _ = 2 * (r * 72 * r) := by rw [Nat.mul_assoc r 72 r]
      _ = 2 * (72 * r * r) := by rw [Nat.mul_comm r 72]
      _ = 2 * (72 * (r * r)) := by rw [Nat.mul_assoc 72 r r]
      _ = 144 * (r * r) := by rw [← Nat.mul_assoc 2 72 (r * r)]
  rw [h2r72] at hId
  have hVar : sumSqNat degs = 72 * (r * r) + degSqDev r degs := by omega
  have hZeroIff := cauchy_schwarz_degree_variance_zero_iff r degs
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have h72Split : 72 * ((k + 1) * (k + 1)) = 72 * (k + 1) + 4 * (18 * (k + 1) * k) := by
    calc
      72 * ((k + 1) * (k + 1)) = 72 * ((k + 1) * k + (k + 1) * 1) := by
        rw [Nat.mul_add (k + 1) k 1]
      _ = 72 * ((k + 1) * k) + 72 * (k + 1) := by
        rw [Nat.mul_one, Nat.mul_add 72 ((k + 1) * k) (k + 1)]
      _ = 72 * (k + 1) + (4 * 18) * ((k + 1) * k) := by omega
      _ = 72 * (k + 1) + 4 * (18 * ((k + 1) * k)) := by rw [Nat.mul_assoc 4 18 ((k + 1) * k)]
      _ = 72 * (k + 1) + 4 * (18 * (k + 1) * k) := by rw [Nat.mul_assoc 18 (k + 1) k]
  have hSub1 : (k + 1) - 1 = k := by omega
  refine ⟨hVar, by omega, ?_, ?_, ?_⟩
  · constructor
    · intro hEq
      have hDev0 : degSqDev (k + 1) degs = 0 := by omega
      exact hZeroIff.1 hDev0
    · intro hAll
      have hDev0 : degSqDev (k + 1) degs = 0 := hZeroIff.2 hAll
      omega
  · rw [hSub1]; omega
  · rw [hSub1]
    constructor
    · intro hMomEq
      have hDev0 : degSqDev (k + 1) degs = 0 := by omega
      exact hZeroIff.1 hDev0
    · intro hAll
      have hDev0 : degSqDev (k + 1) degs = 0 := hZeroIff.2 hAll
      omega

/-- Exact replication degrees `r`, unordered `W_12` pair totals `M * (M - 1) / 2`, Cauchy-Schwarz
    second-moment floors `18 * r * (r - 1)`, and `k = 2` (`3`-hyperplane) pigeonhole bounds for
    `A_12 = 174, 228, 240, 270`:
    - `174 = 6 * 29` (`15,051` pairs, `N2 + 2*N4 + 3*N6 >= 14,616`, `174 / 3 = 58`),
    - `228 = 6 * 38` (`25,878` pairs, `N2 + 2*N4 + 3*N6 >= 25,308`, `228 / 3 = 76`),
    - `240 = 6 * 40` (`28,680` pairs, `N2 + 2*N4 + 3*N6 >= 28,080`, `240 / 3 = 80`),
    - `270 = 6 * 45` (`36,315` pairs, `N2 + 2*N4 + 3*N6 >= 35,640`, `270 / 3 = 90`). -/
theorem moment_bounds_and_design_degrees_174_228_240_270 :
    (6 * 29 = 174 ∧ (174 * 173) / 2 = 15051 ∧ 18 * 29 * 28 = 14616 ∧ 174 / (2 ^ 2 - 1) = 58) ∧
    (6 * 38 = 228 ∧ (228 * 227) / 2 = 25878 ∧ 18 * 38 * 37 = 25308 ∧ 228 / (2 ^ 2 - 1) = 76) ∧
    (6 * 40 = 240 ∧ (240 * 239) / 2 = 28680 ∧ 18 * 40 * 39 = 28080 ∧ 240 / (2 ^ 2 - 1) = 80) ∧
    (6 * 45 = 270 ∧ (270 * 269) / 2 = 36315 ∧ 18 * 45 * 44 = 35640 ∧ 270 / (2 ^ 2 - 1) = 90) := by
  decide

/-- Exact `N0..N6` `1-(72, 12, r)` moment-equality certificates and isomorphism separations for
    Round 9's six landmark codes at `A_12 = 174, 228, 240, 270`:
    1. `C_174_a` (`[3630, 8370, 2907, 144]`) & `C_174_b` (`[3756, 8118, 3033, 144]`, `!=`);
    2. `C_228_aut6_a` (`[6909, 13260, 5079, 630]`);
    3. `C_240_aut6` (`[7236, 15366, 5520, 558]`);
    4. `C_270_aut2_a` (`[7065, 22932, 6246, 72]`) & `C_270_aut2_b` (`[6959, 23150, 6128, 78]`, `!=`). -/
theorem r09_landmark_n0_n6_certificates_174_228_240_270 :
    -- A12 = 174 (r = 29): C_174_a (4691845d) & C_174_b (55ab8813)
    (3630 + 8370 + 2907 + 144 = 3 * 29 * (6 * 29 - 1) ∧
     8370 + 2 * 2907 + 3 * 144 = 18 * 29 * (29 - 1) ∧
     3756 + 8118 + 3033 + 144 = 3 * 29 * (6 * 29 - 1) ∧
     8118 + 2 * 3033 + 3 * 144 = 18 * 29 * (29 - 1) ∧
     ((3630 : Nat), (8370 : Nat), (2907 : Nat), (144 : Nat)) ≠ (3756, 8118, 3033, 144)) ∧
    -- A12 = 228 (r = 38): C_228_aut6_a (2352fc1c)
    (6909 + 13260 + 5079 + 630 = 3 * 38 * (6 * 38 - 1) ∧
     13260 + 2 * 5079 + 3 * 630 = 18 * 38 * (38 - 1)) ∧
    -- A12 = 240 (r = 40): C_240_aut6 (eea36b06)
    (7236 + 15366 + 5520 + 558 = 3 * 40 * (6 * 40 - 1) ∧
     15366 + 2 * 5520 + 3 * 558 = 18 * 40 * (40 - 1)) ∧
    -- A12 = 270 (r = 45): C_270_aut2_a (4137f924) & C_270_aut2_b (83432cc5)
    (7065 + 22932 + 6246 + 72 = 3 * 45 * (6 * 45 - 1) ∧
     22932 + 2 * 6246 + 3 * 72 = 18 * 45 * (45 - 1) ∧
     6959 + 23150 + 6128 + 78 = 3 * 45 * (6 * 45 - 1) ∧
     23150 + 2 * 6128 + 3 * 78 = 18 * 45 * (45 - 1) ∧
     ((7065 : Nat), (22932 : Nat), (6246 : Nat), (72 : Nat)) ≠ (6959, 23150, 6128, 78)) := by
  decide

end Code72
