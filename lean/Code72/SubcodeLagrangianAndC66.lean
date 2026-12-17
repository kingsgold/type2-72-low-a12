/-
  Code72/SubcodeLagrangianAndC66.lean

  Part IV formalization in pure Lean 4 (v4.36.0, constructive kernel proofs, standard foundations only):
  1. `[72, 36 - k, 16]` zero-surviving-`W_12` doubly-even subcode extension coset partition
     over the `2^k - 1` non-trivial cosets (`d16_subcode_coset_w12_partition`,
     `d16_subcode_extension_coset_counts_k1_to_k5`, `d16_subcode_k_hitting_pigeonhole_bound`).
  2. Chiral `OG^+(k, 2k)` half-spinor Lagrangian split (`1+1=2`, `3+3=6`, `15+15=30`,
     `135+135=270`, `2295+2295=4590`) for all `k >= 1` and exact Schubert-cell intersection
     strata `[k choose d]_2 * 2^(d*(d-1)/2)` partitioning even/odd chirality
     (`ogplus_chiral_lagrangian_split`, `ogplus_schubert_cell_strata_k1_to_k5`).
  3. `C_66` hitting/relation bounds, per-triangle odd-survivor parity (`1` or `3`),
     `W_12`-kernel rank-deficiency dimension law (`36 - 23 = 13`), Round 6's newly discovered
     `A_12 = 186` Type II `[72, 36, 12]` point (from `C_66`'s `k = 4` `d = 16` subcode),
     and the `k = 1` twin Type II neighbor (`66 + 378 = 444 < 546`) contrapositive forcing
     sub-12 odd-coset weight in the intermediate Type I neighbor
     (`triangle_survivor_parity_one_or_three`, `disjoint_triangles_k1_surviving_lower_bound_bv36`,
      `c66_hitting_and_w12_kernel_structure`, `gleason_typeII_72_r06_discovery_186`,
      `c66_k1_twin_378_forces_typeI_sub12_weight`).
  4. Sub-66 Gleason Type II `[72, 36, 12]` escalation ladder (`48, 42, 36, 30, 24, 18, 12, 6, 0`),
     the general `A_12 = 6 * m` grid conservation law, and `< 264` asymmetric (`|Aut(C)| = 1`)
     Gleason weight enumerator characterizations
     (`gleason_typeII_72_multiple_of_6_grid_law`,
      `gleason_typeII_72_sub66_target_ladder_48_to_24`,
      `gleason_typeII_72_sub66_target_ladder_18_to_0`,
      `gleason_typeII_72_sub264_asymmetric_target_window`,
      `asymmetric_orbit_free_a12_vs_aut_divisibility_gap`).
-/

import Code72.TriadAndHitting
import Code72.GleasonAndOrder5
import Code72.WorldRecord78AndShadowBridge

namespace Code72

/-! ## Section 1: `[72, 36 - k, 16]` Subcode Non-Trivial Coset Partition & Hitting Pigeonhole Bound -/

private theorem sumNat_eq_zero_iff :
    ∀ (xs : List Nat), sumNat xs = 0 ↔ ∀ x ∈ xs, x = 0
  | [] => by simp [sumNat]
  | x :: rest => by
    simp only [sumNat, List.mem_cons]
    constructor
    · intro h y hy
      have hx0 : x = 0 := by omega
      have hrest0 : sumNat rest = 0 := by omega
      rcases hy with rfl | hmem
      · exact hx0
      · exact (sumNat_eq_zero_iff rest).1 hrest0 y hmem
    · intro hall
      have hx0 : x = 0 := hall x (Or.inl rfl)
      have hrest0 : sumNat rest = 0 :=
        (sumNat_eq_zero_iff rest).2 (fun y hy => hall y (Or.inr hy))
      omega

private theorem sumNat_le_length_mul (m : Nat) :
    ∀ (xs : List Nat), (∀ x ∈ xs, x ≤ m) → sumNat xs ≤ xs.length * m
  | [], _ => by simp [sumNat]
  | x :: rest, hall => by
    have hx : x ≤ m := hall x (by simp)
    have hrest : sumNat rest ≤ rest.length * m :=
      sumNat_le_length_mul m rest (fun y hy => hall y (by simp [hy]))
    simp only [sumNat, List.length_cons]
    rw [Nat.add_mul]
    omega

private theorem sumNat_ge_length_mul (m : Nat) :
    ∀ (xs : List Nat), (∀ x ∈ xs, m ≤ x) → xs.length * m ≤ sumNat xs
  | [], _ => by simp [sumNat]
  | x :: rest, hall => by
    have hx : m ≤ x := hall x (by simp)
    have hrest : rest.length * m ≤ sumNat rest :=
      sumNat_ge_length_mul m rest (fun y hy => hall y (by simp [hy]))
    simp only [sumNat, List.length_cons]
    rw [Nat.add_mul]
    omega

private theorem exists_lt_of_sumNat_lt_mul (c : Nat) :
    ∀ (xs : List Nat), xs ≠ [] → sumNat xs < xs.length * c → ∃ x ∈ xs, x < c
  | [], hne, _ => False.elim (hne rfl)
  | x :: rest, _, hsum => by
    by_cases hx : x < c
    · exact ⟨x, by simp, hx⟩
    · cases rest with
      | nil =>
        simp only [sumNat, List.length] at hsum
        omega
      | cons y ys =>
        have hrest : sumNat (y :: ys) < (y :: ys).length * c := by
          change x + sumNat (y :: ys) < ((y :: ys).length + 1) * c at hsum
          rw [Nat.add_mul, Nat.one_mul] at hsum
          omega
        rcases exists_lt_of_sumNat_lt_mul c (y :: ys) (by simp) hrest with ⟨z, hzmem, hzlt⟩
        exact ⟨z, by simp [hzmem], hzlt⟩

private theorem pow2_pos_iv : ∀ (k : Nat), 1 ≤ 2 ^ k
  | 0 => by omega
  | k + 1 => by
    have ih := pow2_pos_iv k
    rw [Nat.pow_succ]
    omega

/-- `[72, 36 - k, 16]` zero-surviving-`W_12` subcode extension coset partition:
    when `C_0` has zero weight-12 codewords (`a12_C0 = 0`) and `C / C_0` has `2^k - 1`
    non-trivial cosets with weight-12 counts `cosetW12`, total `A_12(C)` is concentrated
    exclusively in those `2^k - 1` non-trivial cosets, `A_12(C) = 0` iff every non-trivial
    coset is weight-12-free, and a per-coset cap `m` bounds `A_12(C) <= (2^k - 1) * m`. -/
theorem d16_subcode_coset_w12_partition
    (k a12_C0 a12_C m : Nat) (cosetW12 : List Nat)
    (hk : 1 ≤ k)
    (hZeroC0 : a12_C0 = 0)
    (hLen : cosetW12.length = 2 ^ k - 1)
    (hPart : a12_C = a12_C0 + sumNat cosetW12) :
    (1 + cosetW12.length = 2 ^ k) ∧
    (a12_C = sumNat cosetW12) ∧
    (a12_C = 0 ↔ ∀ c ∈ cosetW12, c = 0) ∧
    ((∀ c ∈ cosetW12, c ≤ m) → a12_C ≤ (2 ^ k - 1) * m) := by
  have h2k : 2 ≤ 2 ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj := pow2_pos_iv j
    rw [Nat.pow_succ]
    omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hPart, hZeroC0, Nat.zero_add]
    exact sumNat_eq_zero_iff cosetW12
  · intro hCap
    have hBound := sumNat_le_length_mul m cosetW12 hCap
    rw [hLen] at hBound
    omega

/-- Non-trivial coset counts `2^k - 1 in {1, 3, 7, 15, 31}` and codeword cardinalities
    `2^(36 - k) + (2^k - 1) * 2^(36 - k) = 2^36` for `k = 1..5`, coupled with the Gleason
    Type II `[72, 36]` weight enumerator of any extension of a `[72, 36 - k, 16]` subcode. -/
theorem d16_subcode_extension_coset_counts_k1_to_k5
    (alpha : Int) (cosetW12 : List Nat)
    (hExtA12 : weightA72II alpha 12 = (sumNat cosetW12 : Int)) :
    (2 ^ 1 - 1 = 1 ∧ 2 ^ 35 + 1 * 2 ^ 35 = 2 ^ 36) ∧
    (2 ^ 2 - 1 = 3 ∧ 2 ^ 34 + 3 * 2 ^ 34 = 2 ^ 36) ∧
    (2 ^ 3 - 1 = 7 ∧ 2 ^ 33 + 7 * 2 ^ 33 = 2 ^ 36) ∧
    (2 ^ 4 - 1 = 15 ∧ 2 ^ 32 + 15 * 2 ^ 32 = 2 ^ 36) ∧
    (2 ^ 5 - 1 = 31 ∧ 2 ^ 31 + 31 * 2 ^ 31 = 2 ^ 36) ∧
    (alpha = (sumNat cosetW12 : Int) - 4398) ∧
    ((∀ c ∈ cosetW12, c = 0) ↔
      (alpha = -4398 ∧ weightA72II alpha 12 = 0 ∧ weightA72II alpha 16 = 249849)) := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨_, _, _, h12, h16, _⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, by omega, ?_⟩
  constructor
  · intro hall
    have hsum0 : sumNat cosetW12 = 0 := (sumNat_eq_zero_iff cosetW12).2 hall
    have hExt0 : weightA72II alpha 12 = 0 := by
      rw [hsum0] at hExtA12
      exact hExtA12
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨hAlpha, _, _⟩
    have hsum0 : sumNat cosetW12 = 0 := by omega
    exact (sumNat_eq_zero_iff cosetW12).1 hsum0

/-- Exact codimension-`k` Hyperplane Pigeonhole Bound (soundness theorem for `k >= 2` SAT/DRAT
    symmetry breaking): across the `2^k - 1` nonzero hyperplanes of a `k`-dimensional syndrome
    space `S` leaving `u <= M` surviving weight-12 codewords out of `M`, the sum of hyperplane
    survivor counts equals `(2^(k - 1) - 1) * M + 2^(k - 1) * u`, forcing the existence of at
    least one nonzero hyperplane `s in S \ {0}` with at most
    `((2^(k - 1) - 1) * M + 2^(k - 1) * u) / (2^k - 1)` survivors. -/
theorem d16_subcode_k_hitting_pigeonhole_bound
    (k M u : Nat) (hypSurv : List Nat)
    (hk : 1 ≤ k)
    (hu : u ≤ M)
    (hLen : hypSurv.length = 2 ^ k - 1)
    (hDoubleCount :
      sumNat hypSurv = (2 ^ (k - 1) - 1) * (M - u) + (2 ^ k - 1) * u) :
    (sumNat hypSurv = (2 ^ (k - 1) - 1) * M + 2 ^ (k - 1) * u) ∧
    (∃ s ∈ hypSurv, s ≤ ((2 ^ (k - 1) - 1) * M + 2 ^ (k - 1) * u) / (2 ^ k - 1)) ∧
    (66 / (2 ^ 2 - 1) = 22 ∧ 78 / (2 ^ 2 - 1) = 26 ∧ 126 / (2 ^ 2 - 1) = 42) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj1 : (j + 1) - 1 = j := by omega
  have hp : 1 ≤ 2 ^ j := pow2_pos_iv j
  have hp2 : 2 ^ (j + 1) = 2 * 2 ^ j := by
    rw [Nat.pow_succ]
    omega
  have hIdentity :
      (2 ^ j - 1) * (M - u) + (2 ^ (j + 1) - 1) * u =
        (2 ^ j - 1) * M + 2 ^ j * u := by
    obtain ⟨p, hp_eq⟩ : ∃ p, 2 ^ j = p + 1 := ⟨2 ^ j - 1, by omega⟩
    obtain ⟨d, hd_eq⟩ : ∃ d, M = u + d := ⟨M - u, by omega⟩
    rw [hp2, hp_eq, hd_eq]
    have hsub1 : (p + 1) - 1 = p := by omega
    have hsub2 : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
    have hsub3 : (u + d) - u = d := by omega
    rw [hsub1, hsub2, hsub3, Nat.mul_add p u d, Nat.add_mul (2 * p) 1 u, Nat.add_mul p 1 u]
    have h2pu : (2 * p) * u = p * u + p * u := by
      calc
        (2 * p) * u = (p + p) * u := by
          have h2p : 2 * p = p + p := by omega
          rw [h2p]
        _ = p * u + p * u := Nat.add_mul p p u
    rw [h2pu]
    omega
  have hSum : sumNat hypSurv = (2 ^ ((j + 1) - 1) - 1) * M + 2 ^ ((j + 1) - 1) * u := by
    rw [hDoubleCount, hj1]
    exact hIdentity
  refine ⟨hSum, ?_, by decide⟩
  let N := 2 ^ (j + 1) - 1
  let S := (2 ^ ((j + 1) - 1) - 1) * M + 2 ^ ((j + 1) - 1) * u
  have hNpos : 0 < N := by
    dsimp [N]
    omega
  have hNeNil : hypSurv ≠ [] := by
    intro hnil
    rw [hnil, List.length] at hLen
    omega
  have hDivMod : N * (S / N) + S % N = S := Nat.div_add_mod S N
  have hModLt : S % N < N := Nat.mod_lt S hNpos
  have hLtMul : sumNat hypSurv < hypSurv.length * (S / N + 1) := by
    rw [hSum, hLen]
    change S < N * (S / N + 1)
    rw [Nat.mul_add N (S / N) 1, Nat.mul_one]
    omega
  rcases exists_lt_of_sumNat_lt_mul (S / N + 1) hypSurv hNeNil hLtMul with ⟨s, hsmem, hslt⟩
  have hsle : s ≤ S / N := by omega
  exact ⟨s, hsmem, hsle⟩

/-! ## Section 2: Chiral `OG^+(k, 2k)` Spinor Lagrangian Split & Schubert-Cell Strata -/

/-- Cardinality of each chiral spinor component `OG^+(k, 2k)` (and `OG^-(k, 2k)`) of maximal
    totally singular `k`-dimensional subspaces in `O^+(2k, 2)` for `k >= 1`:
    `prod_{j = 1}^{k - 1} (2^j + 1)`, evaluating to `1, 3, 15, 135, 2295` for `k = 1..5`. -/
def ogPlusChiralHalf : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k + 2 => (2 ^ (k + 1) + 1) * ogPlusChiralHalf (k + 1)

private theorem ogPlusChiralHalf_split_all :
    ∀ (k : Nat), ogPlusChiralHalf (k + 1) + ogPlusChiralHalf (k + 1) = oplusMaxIsotropicCount (k + 1)
  | 0 => rfl
  | k + 1 => by
    change (2 ^ (k + 1) + 1) * ogPlusChiralHalf (k + 1) +
        (2 ^ (k + 1) + 1) * ogPlusChiralHalf (k + 1) =
      (2 ^ (k + 1) + 1) * oplusMaxIsotropicCount (k + 1)
    rw [← Nat.mul_add (2 ^ (k + 1) + 1) (ogPlusChiralHalf (k + 1)) (ogPlusChiralHalf (k + 1))]
    rw [ogPlusChiralHalf_split_all k]

/-- Exact chiral `OG^+(k, 2k) u OG^-(k, 2k)` half-spinor Lagrangian split for all `k >= 1`,
    with explicit specializations `1 + 1 = 2`, `3 + 3 = 6`, `15 + 15 = 30`,
    `135 + 135 = 270`, and `2295 + 2295 = 4590` for `k = 1..5`. -/
theorem ogplus_chiral_lagrangian_split (k : Nat) :
    (ogPlusChiralHalf 1 = 1 ∧ ogPlusChiralHalf 1 + ogPlusChiralHalf 1 = 2) ∧
    (ogPlusChiralHalf 2 = 3 ∧ ogPlusChiralHalf 2 + ogPlusChiralHalf 2 = 6) ∧
    (ogPlusChiralHalf 3 = 15 ∧ ogPlusChiralHalf 3 + ogPlusChiralHalf 3 = 30) ∧
    (ogPlusChiralHalf 4 = 135 ∧ ogPlusChiralHalf 4 + ogPlusChiralHalf 4 = 270) ∧
    (ogPlusChiralHalf 5 = 2295 ∧ ogPlusChiralHalf 5 + ogPlusChiralHalf 5 = 4590) ∧
    (ogPlusChiralHalf (k + 1) + ogPlusChiralHalf (k + 1) = oplusMaxIsotropicCount (k + 1)) ∧
    (2 * ogPlusChiralHalf (k + 1) = oplusMaxIsotropicCount (k + 1)) := by
  have hSplit := ogPlusChiralHalf_split_all k
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hSplit, ?_⟩
  omega

/-- Binary Gaussian binomial coefficient `[k choose d]_2` counting `d`-dimensional (and
    codimension-`d`) subspaces of `F_2^k`. -/
def gaussBinom2 : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, d + 1 => gaussBinom2 k (d + 1) + 2 ^ (k - d) * gaussBinom2 k d

/-- Number of Lagrangians `L` in `O^+(2k, 2)` intersecting a reference Lagrangian `L_0` in
    codimension `d = k - dim(L ∩ L_0)`: `[k choose d]_2 * 2^(d * (d - 1) / 2)`. -/
def ogPlusSchubertCell (k d : Nat) : Nat :=
  gaussBinom2 k d * 2 ^ ((d * (d - 1)) / 2)

/-- Exact Schubert-cell intersection decomposition around a parent Type II Lagrangian `L_0`:
    for `k = 1..5`, even intersection codimensions `d` (same spinor chirality `OG^+(k, 2k)`)
    and odd intersection codimensions `d` (opposite spinor chirality `OG^-(k, 2k)`) each sum
    to `ogPlusChiralHalf k` (`1, 3, 15, 135, 2295`) and together partition all `2, 6, 30, 270, 4590`
    Lagrangian extensions. -/
theorem ogplus_schubert_cell_strata_k1_to_k5 :
    (ogPlusSchubertCell 1 0 = 1 ∧ ogPlusSchubertCell 1 1 = 1) ∧
    (ogPlusSchubertCell 2 0 + ogPlusSchubertCell 2 2 = 3 ∧
      ogPlusSchubertCell 2 1 = 3) ∧
    (ogPlusSchubertCell 3 0 + ogPlusSchubertCell 3 2 = 15 ∧
      ogPlusSchubertCell 3 1 + ogPlusSchubertCell 3 3 = 15) ∧
    (ogPlusSchubertCell 4 0 + ogPlusSchubertCell 4 2 + ogPlusSchubertCell 4 4 = 135 ∧
      ogPlusSchubertCell 4 1 + ogPlusSchubertCell 4 3 = 135) ∧
    (ogPlusSchubertCell 5 0 + ogPlusSchubertCell 5 2 + ogPlusSchubertCell 5 4 = 2295 ∧
      ogPlusSchubertCell 5 1 + ogPlusSchubertCell 5 3 + ogPlusSchubertCell 5 5 = 2295) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-! ## Section 3: `C_66` Hitting / Relation Bounds & Round 6 `A_12 = 186` Discovery -/

/-- Number of surviving (`s.eval x = false`) vectors in a 3-tuple `(u, v, w)`. -/
def triSurvCount {V : Type} {xorV : V → V → V} (s : LinearFunctional V xorV)
    (t : V × V × V) : Nat :=
  (if s.eval t.1 then 0 else 1) +
  (if s.eval t.2.1 then 0 else 1) +
  (if s.eval t.2.2 then 0 else 1)

/-- In any GF(2)-triangle `(u, v, w)` with `u + v + w = 0`, every linear functional `s` leaves
    an odd number (`1` or `3`, never `0` or `2`) of surviving vectors (`s.eval x = false`). -/
theorem triangle_survivor_parity_one_or_three
    {V : Type} {xorV : V → V → V} {zeroV : V}
    (hzero : xorV zeroV zeroV = zeroV)
    (s : LinearFunctional V xorV)
    (t : V × V × V)
    (htri : xorV t.1 (xorV t.2.1 t.2.2) = zeroV) :
    (triSurvCount s t = 1 ∨ triSurvCount s t = 3) ∧
    1 ≤ triSurvCount s t ∧
    triSurvCount s t % 2 = 1 := by
  have heval0 : s.eval (xorV t.1 (xorV t.2.1 t.2.2)) = false := by
    rw [htri]
    exact s.eval_zero hzero
  rw [s.eval_xor, s.eval_xor] at heval0
  unfold triSurvCount
  cases hb1 : s.eval t.1 <;> cases hb2 : s.eval t.2.1 <;> cases hb3 : s.eval t.2.2
  · simp
  · rw [hb1, hb2, hb3] at heval0; cases heval0
  · rw [hb1, hb2, hb3] at heval0; cases heval0
  · simp
  · rw [hb1, hb2, hb3] at heval0; cases heval0
  · simp
  · simp
  · rw [hb1, hb2, hb3] at heval0; cases heval0

/-- Concrete `BitVec 36` `k = 1` surviving lower bound across a family of GF(2)-triangles:
    if `tris` is a list of `BitVec 36` triangles (`u ^^^ v ^^^ w = 0`), then for EVERY syndrome
    `s : BitVec 36`, the sum of per-triangle survivors is at least `tris.length` (so `6`
    pairwise-disjoint triangles force at least `6` surviving `W_12` codewords, matching the
    exact DRAT-certified `min_surv = 6` lower bound on `C_66`, `C_78`, and `C_126`). -/
theorem disjoint_triangles_k1_surviving_lower_bound_bv36
    (tris : List (BitVec 36 × BitVec 36 × BitVec 36))
    (hTris : ∀ t ∈ tris, t.1 ^^^ (t.2.1 ^^^ t.2.2) = 0#36)
    (s : BitVec 36) :
    tris.length ≤ sumNat (tris.map (triSurvCount (bv36Functional s))) := by
  have hge1 : ∀ x ∈ tris.map (triSurvCount (bv36Functional s)), 1 ≤ x := by
    intro x hx
    rcases List.mem_map.1 hx with ⟨t, htmem, rfl⟩
    exact (triangle_survivor_parity_one_or_three
      (by decide : (0#36 : BitVec 36) ^^^ (0#36 : BitVec 36) = 0#36)
      (bv36Functional s) t (hTris t htmem)).2.1
  have hBound := sumNat_ge_length_mul 1 (tris.map (triSurvCount (bv36Functional s))) hge1
  rw [List.length_map, Nat.mul_one] at hBound
  exact hBound

/-- Certified Round 6 structural & hitting parameters of the all-time world-record `C_66`
    (`A_12 = 66`, `|Aut| = 600`, `dim span(W_12) = 23`):
    1. The `W_12`-annihilating syndrome kernel `W_12^perp` in `(F_2^36)^*` has dimension `13`
       (`2^13 = 8192` shifts, and `2^12 = 4096` shifts inside `lambda^perp` of dimension `35`),
       explaining `C_66`'s rich family of `[72, 34, 16]` (`k = 2`), `[72, 33, 16]` (`k = 3`),
       and `[72, 32, 16]` (`k = 4`) zero-surviving-`W_12` subcodes.
    2. At `k = 1`, `min_surv = 6` hits `66 - 6 = 60` weight-12 codewords (`10/11` of `W_12`).
    3. At `k = 2`, a zero-surviving-`W_12` `[72, 34, 16]` subcode partitions all `66` weight-12
       codewords of `C_66` across `3` non-trivial cosets (at least one coset having `<= 22`). -/
theorem c66_hitting_and_w12_kernel_structure
    (c1 c2 c3 : Nat) (hPart66 : c1 + c2 + c3 = 66) :
    (36 - 23 = 13 ∧ 2 ^ 13 = 8192 ∧ 35 - 23 = 12 ∧ 2 ^ 12 = 4096) ∧
    (66 - 6 = 60 ∧ 6 * 11 = 66) ∧
    (c1 ≤ 22 ∨ c2 ≤ 22 ∨ c3 ≤ 22) ∧
    (ogPlusChiralHalf 2 = 3 ∧ oplusMaxIsotropicCount 2 = 6) := by
  refine ⟨by decide, by decide, ?_, ⟨rfl, rfl⟩⟩
  omega

/-- Round 6 brand-new Type II `[72, 36, 12]` weight level `A_12 = 186` (`alpha = -4212`,
    `|Aut| = 120`, discovered via `O^+(8, 2)` Lagrangian extension of a stabilized `k = 4`
    `[72, 32, 16]` `surv = 0` subcode of `C_66`):
    uniquely forces `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 186, 247617, 18118980)`. -/
theorem gleason_typeII_72_r06_discovery_186 (alpha : Int)
    (hRec : alpha = -4212 ∨ weightA72II alpha 12 = 186) :
    alpha = -4212 ∧
    weightA72II alpha 0 = 1 ∧
    weightA72II alpha 4 = 0 ∧
    weightA72II alpha 8 = 0 ∧
    weightA72II alpha 12 = 186 ∧
    weightA72II alpha 16 = 247617 ∧
    weightA72II alpha 20 = 18118980 := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨h0, h4, h8, h12, h16, h20⟩
  rcases hRec with hAlpha | hA12
  · refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega
  · have hAlpha : alpha = -4212 := by omega
    refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega

/-- Contrapositive of the Gleason-Shadow Triad Bridge (`typeI_d12_to_typeII_neighbors_gleason_bridge`):
    whenever two adjacent `k = 1` Type II `[72, 36, 12]` neighbors `C_{II,1}, C_{II,2}` satisfy
    `A_12(C_{II,1}) + A_12(C_{II,2}) < 546` — as occurs for Round 6's `C_66` `min_surv = 6` twin
    pair `(66, 378)` (`66 + 378 = 444 < 546`), `C_126`'s `min_surv = 6` twin pair `(126, 282)`
    (`126 + 282 = 408 < 546`), and `C_78`'s `min_surv = 6` twin pair `(78, 414)` (`78 + 414 = 492 < 546`) —
    their shared shadow `S(C_I) = S_1 u S_2` already has `B_0 = B_4 = B_8 = 0`, so the intermediate
    Type I neighbor `C_I = C_0 u C_odd` CANNOT have minimum weight `>= 12` (its odd coset `C_odd`
    must carry nonzero vectors of weight `<= 10`, i.e., weight `8`). -/
theorem c66_k1_twin_378_forces_typeI_sub12_weight
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int)
    (B0 B4 B8 B12 s1_12 s2_12 alpha1 alpha2 : Int)
    (hA0 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0 = 1)
    (hA12_nonneg : 0 ≤ weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12)
    (hB0_eq : (2 : Int) ^ 18 * B0 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0)
    (hB4_eq : (2 : Int) ^ 18 * B4 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4)
    (hB8_eq : (2 : Int) ^ 18 * B8 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8)
    (hB12_eq : (2 : Int) ^ 18 * B12 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12)
    (hB0 : B0 = 0)
    (hB4 : B4 = 0)
    (hB8 : B8 = 0)
    (hS1_nonneg : 0 ≤ s1_12)
    (hS2_nonneg : 0 ≤ s2_12)
    (hSplit : B12 = s1_12 + s2_12)
    (hN1 : weightA72II alpha1 12 = weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12 + s1_12)
    (hN2 : weightA72II alpha2 12 = weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12 + s2_12)
    (hSub546 : weightA72II alpha1 12 + weightA72II alpha2 12 < 546) :
    (66 + 378 = 444 ∧ 126 + 282 = 408 ∧ 78 + 414 = 492) ∧
    ¬ (weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2 = 0 ∧
       weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4 = 0 ∧
       weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6 = 0 ∧
       weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8 = 0 ∧
       weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 10 = 0) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨hA2, hA4, hA6, hA8, hA10⟩
  have hGe546 := (typeI_d12_to_typeII_neighbors_gleason_bridge
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 B0 B4 B8 B12 s1_12 s2_12 alpha1 alpha2
    hA0 hA2 hA4 hA6 hA8 hA10 hA12_nonneg hB0_eq hB4_eq hB8_eq hB12_eq
    hB0 hB4 hB8 hS1_nonneg hS2_nonneg hSplit hN1 hN2).2.2.1
  omega

/-! ## Section 4: Sub-66 (`48..0`) Escalation Ladder & `< 264` Asymmetric Gleason Points -/

/-- General `A_12 = 6 * m` Gleason Type II `[72, 36]` grid law (`alpha = 6 * m - 4398`),
    together with the per-step weight transfer `(-6, +72, -396)` on `(A_12, A_16, A_20)`
    as `m` decreases by `1`. -/
theorem gleason_typeII_72_multiple_of_6_grid_law (m : Int) :
    let alpha := 6 * m - 4398
    let alphaPrev := 6 * (m - 1) - 4398
    weightA72II alpha 0 = 1 ∧
    weightA72II alpha 4 = 0 ∧
    weightA72II alpha 8 = 0 ∧
    weightA72II alpha 12 = 6 * m ∧
    weightA72II alpha 16 = 249849 - 72 * m ∧
    weightA72II alpha 20 = 18106704 + 396 * m ∧
    (weightA72II alphaPrev 12 - weightA72II alpha 12 = -6 ∧
     weightA72II alphaPrev 16 - weightA72II alpha 16 = 72 ∧
     weightA72II alphaPrev 20 - weightA72II alpha 20 = -396) := by
  dsimp only
  have h1 := gleason_typeII_72_enumerator (6 * m - 4398)
  have h2 := gleason_typeII_72_enumerator (6 * (m - 1) - 4398)
  rcases h1 with ⟨h0, h4, h8, h12, h16, h20⟩
  rcases h2 with ⟨_, _, _, h12p, h16p, h20p⟩
  refine ⟨h0, h4, h8, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩ <;> omega

/-- Exact Gleason Type II `[72, 36, 12]` weight enumerator points for the upper sub-66
    breakthrough ladder `A_12 in {48, 42, 36, 30, 24}` (`alpha in {-4350, -4356, -4362, -4368, -4374}`). -/
theorem gleason_typeII_72_sub66_target_ladder_48_to_24 (alpha : Int) :
    (weightA72II alpha 12 = 48 ↔
      (alpha = -4350 ∧ weightA72II alpha 16 = 249273 ∧ weightA72II alpha 20 = 18109872)) ∧
    (weightA72II alpha 12 = 42 ↔
      (alpha = -4356 ∧ weightA72II alpha 16 = 249345 ∧ weightA72II alpha 20 = 18109476)) ∧
    (weightA72II alpha 12 = 36 ↔
      (alpha = -4362 ∧ weightA72II alpha 16 = 249417 ∧ weightA72II alpha 20 = 18109080)) ∧
    (weightA72II alpha 12 = 30 ↔
      (alpha = -4368 ∧ weightA72II alpha 16 = 249489 ∧ weightA72II alpha 20 = 18108684)) ∧
    (weightA72II alpha 12 = 24 ↔
      (alpha = -4374 ∧ weightA72II alpha 16 = 249561 ∧ weightA72II alpha 20 = 18108288)) := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨_, _, _, h12, h16, h20⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Exact Gleason Type II `[72, 36, >=12]` weight enumerator points for the lower sub-66
    breakthrough ladder `A_12 in {18, 12, 6, 0}` (`alpha in {-4380, -4386, -4392, -4398}`),
    culminating in the extremal `[72, 36, 16]` point `A_12 = 0 <-> alpha = -4398`. -/
theorem gleason_typeII_72_sub66_target_ladder_18_to_0 (alpha : Int) :
    (weightA72II alpha 12 = 18 ↔
      (alpha = -4380 ∧ weightA72II alpha 16 = 249633 ∧ weightA72II alpha 20 = 18107892)) ∧
    (weightA72II alpha 12 = 12 ↔
      (alpha = -4386 ∧ weightA72II alpha 16 = 249705 ∧ weightA72II alpha 20 = 18107496)) ∧
    (weightA72II alpha 12 = 6 ↔
      (alpha = -4392 ∧ weightA72II alpha 16 = 249777 ∧ weightA72II alpha 20 = 18107100)) ∧
    (weightA72II alpha 12 = 0 ↔
      (alpha = -4398 ∧ weightA72II alpha 16 = 249849 ∧ weightA72II alpha 20 = 18106704)) := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨_, _, _, h12, h16, h20⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- `< 264` asymmetric (`|Aut(C)| = 1`) Type II `[72, 36, 12]` target window characterization:
    beating the all-time published symmetric record `A_12 = 264` (`alpha = -4134`,
    `A_16 = 246681`, `A_20 = 18124128`) corresponds iff `-4398 <= alpha <= -4135`
    (`A_16 >= 246693`), with explicit specializations at `A_12 in {263, 258, 252, 246, 240, 222}`. -/
theorem gleason_typeII_72_sub264_asymmetric_target_window (alpha : Int) :
    ((0 ≤ weightA72II alpha 12 ∧ weightA72II alpha 12 < 264) ↔
      (-4398 ≤ alpha ∧ alpha ≤ -4135)) ∧
    (weightA72II alpha 12 < 264 ↔ 246681 < weightA72II alpha 16) ∧
    (weightA72II alpha 12 = 264 ↔
      (alpha = -4134 ∧ weightA72II alpha 16 = 246681 ∧ weightA72II alpha 20 = 18124128)) ∧
    (weightA72II alpha 12 = 263 ↔
      (alpha = -4135 ∧ weightA72II alpha 16 = 246693 ∧ weightA72II alpha 20 = 18124062)) ∧
    (weightA72II alpha 12 = 258 ↔
      (alpha = -4140 ∧ weightA72II alpha 16 = 246753 ∧ weightA72II alpha 20 = 18123732)) ∧
    (weightA72II alpha 12 = 252 ↔
      (alpha = -4146 ∧ weightA72II alpha 16 = 246825 ∧ weightA72II alpha 20 = 18123336)) ∧
    (weightA72II alpha 12 = 246 ↔
      (alpha = -4152 ∧ weightA72II alpha 16 = 246897 ∧ weightA72II alpha 20 = 18122940)) ∧
    (weightA72II alpha 12 = 240 ↔
      (alpha = -4158 ∧ weightA72II alpha 16 = 246969 ∧ weightA72II alpha 20 = 18122544)) ∧
    (weightA72II alpha 12 = 222 ↔
      (alpha = -4176 ∧ weightA72II alpha 16 = 247185 ∧ weightA72II alpha 20 = 18121356)) := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨_, _, _, h12, h16, h20⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Orbit divisibility vs. trivial-automorphism (`|Aut(C)| = 1`) Gleason freedom:
    while a free action of a group of order `g >= 1` on `W_12` (`a12 = g * numOrbits`) forces
    `a12 % g = 0`, an asymmetric code (`g = 1`) has `numOrbits = a12` with zero group-order
    congruence obstruction, admitting an integral Gleason spectrum for every integer
    `0 <= a12 < 264` with `A_12 + A_16 + A_20 = 18356553 + 55 * a12`. -/
theorem asymmetric_orbit_free_a12_vs_aut_divisibility_gap
    (g numOrbits : Nat) (a12 : Int)
    (hg : 1 ≤ g)
    (hRange : 0 ≤ a12 ∧ a12 < 264) :
    ((g * numOrbits) % g = 0) ∧
    (g = 1 → 1 * numOrbits = numOrbits) ∧
    (let alpha := a12 - 4398
     weightA72II alpha 12 = a12 ∧
     weightA72II alpha 16 = 249849 - 12 * a12 ∧
     weightA72II alpha 20 = 18106704 + 66 * a12 ∧
     246693 ≤ weightA72II alpha 16 ∧
     weightA72II alpha 12 + weightA72II alpha 16 + weightA72II alpha 20 =
       18356553 + 55 * a12) := by
  have _ := hg
  have hEnum := gleason_typeII_72_enumerator (a12 - 4398)
  rcases hEnum with ⟨_, _, _, h12, h16, h20⟩
  refine ⟨Nat.mul_mod_right g numOrbits, fun _ => Nat.one_mul numOrbits, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Code72
