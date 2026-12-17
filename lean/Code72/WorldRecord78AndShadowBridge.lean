/-
  Code72/WorldRecord78AndShadowBridge.lean

  Part III formalization in pure Lean 4 (v4.36.0, constructive kernel proofs, standard foundations only):
  1. Exact Gleason Type II [72, 36, 12] weight enumerator specializations at Round 5 frontier points:
     - `gleason_typeII_72_world_record_66`: `alpha = -4332` iff `A_12 = 66`,
       forcing `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 66, 249057, 18111060)`;
     - `gleason_typeII_72_world_record_78`: `alpha = -4320` iff `A_12 = 78`,
       forcing `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 78, 248913, 18111852)`;
     - `gleason_typeII_72_groupring_114`: `alpha = -4284` iff `A_12 = 114` (`F_2[A_4 x C_3]`),
       forcing `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 114, 248481, 18114228)`;
     - `gleason_typeII_72_subcode_ext_126`: `alpha = -4272` iff `A_12 = 126`,
       forcing `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 126, 248337, 18115020)`;
     - `gleason_typeII_72_nonagon_192`: `alpha = -4206` iff `A_12 = 192`,
       forcing `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 192, 247545, 18119376)`;
     - `gleason_typeII_72_asym_record_366`: `alpha = -4032` iff `A_12 = 366` (`|Aut| = 1`),
       forcing `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 366, 245457, 18130860)`;
     - `gleason_typeII_72_asym_relink_372`: `alpha = -4026` iff `A_12 = 372` (`|Aut| = 1`),
       forcing `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 372, 245385, 18131256)`.
  2. Finite incidence double-counting for uniform `1-(72, 12, r)` designs
     (`uniform_1_design_72_12_double_counting` and `uniform_1_design_72_12_gleason_instantiations`):
     `72 * r = 12 * A_12` iff `A_12 = 6 * r`, instantiated at `r = 11 <-> A_12 = 66` (`C_66`),
     `r = 13 <-> A_12 = 78` (`C_78`), `r = 19 <-> A_12 = 114` (`C_114`),
     `r = 21 <-> A_12 = 126` (`C_126`), `r = 32 <-> A_12 = 192` (`C_192`), and `r = 33 <-> A_12 = 198`.
  3. General odd-cardinality GF(2)-dependent set `k = 1` hyperplane-hitting obstruction
     (`linearFunctional_eval_listXor`, `odd_dependent_set_blocks_k1_neighbor`,
      `odd_dependent_set_blocks_k1_neighbor_bv36`, `nonagon_blocks_k1_neighbor_bv36`):
     uniformly covers 3-word triangles (`length = 3`) and `C_192`'s triangle-free
     9-word nonagon (`length = 9`).
  4. Hyperbolic `O^+(2k, 2)` maximal totally singular (Type II) extension counts
     (`oplus_maximal_isotropic_extension_counts`: `k = 1..5 |-> 2, 6, 30, 270, 4590`, plus
      general `O^+(2k, 2)` singular/nonsingular partition and double-counting recurrence for all `k`)
     and the Type II <-> Type I shadow triad cardinality split & Gleason-shadow bridge
     (`shadow_triad_cardinality_and_w12_split`, `typeI_d12_to_typeII_neighbors_gleason_bridge`).
-/

import Code72.TriadAndHitting
import Code72.GleasonAndOrder5

namespace Code72

/-! ## Section 1: Gleason Type II `[72, 36, 12]` Frontier Weight Enumerator Specializations -/

/-- Round 5 all-time world-record Type II `[72, 36, 12]` point (`alpha = -4332` iff `A_12 = 66`,
    obtained as an `O^+(4, 2)` extension of `C_192`'s `[72, 34, 16]` `surv = 0` subcode):
    uniquely forces `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 66, 249057, 18111060)`. -/
theorem gleason_typeII_72_world_record_66 (alpha : Int)
    (hRec : alpha = -4332 ∨ weightA72II alpha 12 = 66) :
    alpha = -4332 ∧
    weightA72II alpha 0 = 1 ∧
    weightA72II alpha 4 = 0 ∧
    weightA72II alpha 8 = 0 ∧
    weightA72II alpha 12 = 66 ∧
    weightA72II alpha 16 = 249057 ∧
    weightA72II alpha 20 = 18111060 := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨h0, h4, h8, h12, h16, h20⟩
  rcases hRec with hAlpha | hA12
  · refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega
  · have hAlpha : alpha = -4332 := by omega
    refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega

/-- Round 5 transitive `1-(72, 12, 13)` Type II `[72, 36, 12]` point (`alpha = -4320` iff `A_12 = 78`):
    uniquely forces `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 78, 248913, 18111852)`. -/
theorem gleason_typeII_72_world_record_78 (alpha : Int)
    (hRec : alpha = -4320 ∨ weightA72II alpha 12 = 78) :
    alpha = -4320 ∧
    weightA72II alpha 0 = 1 ∧
    weightA72II alpha 4 = 0 ∧
    weightA72II alpha 8 = 0 ∧
    weightA72II alpha 12 = 78 ∧
    weightA72II alpha 16 = 248913 ∧
    weightA72II alpha 20 = 18111852 := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨h0, h4, h8, h12, h16, h20⟩
  rcases hRec with hAlpha | hA12
  · refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega
  · have hAlpha : alpha = -4320 := by omega
    refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega

/-- Round 5 `F_2[A_4 x C_3]` group-ring Type II `[72, 36, 12]` point (`alpha = -4284` iff `A_12 = 114`):
    uniquely forces `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 114, 248481, 18114228)`. -/
theorem gleason_typeII_72_groupring_114 (alpha : Int)
    (hRec : alpha = -4284 ∨ weightA72II alpha 12 = 114) :
    alpha = -4284 ∧
    weightA72II alpha 0 = 1 ∧
    weightA72II alpha 4 = 0 ∧
    weightA72II alpha 8 = 0 ∧
    weightA72II alpha 12 = 114 ∧
    weightA72II alpha 16 = 248481 ∧
    weightA72II alpha 20 = 18114228 := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨h0, h4, h8, h12, h16, h20⟩
  rcases hRec with hAlpha | hA12
  · refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega
  · have hAlpha : alpha = -4284 := by omega
    refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega

/-- Round 5 `O^+(4, 2)` subcode-extension Type II `[72, 36, 12]` point (`alpha = -4272` iff `A_12 = 126`):
    uniquely forces `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 126, 248337, 18115020)`. -/
theorem gleason_typeII_72_subcode_ext_126 (alpha : Int)
    (hRec : alpha = -4272 ∨ weightA72II alpha 12 = 126) :
    alpha = -4272 ∧
    weightA72II alpha 0 = 1 ∧
    weightA72II alpha 4 = 0 ∧
    weightA72II alpha 8 = 0 ∧
    weightA72II alpha 12 = 126 ∧
    weightA72II alpha 16 = 248337 ∧
    weightA72II alpha 20 = 18115020 := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨h0, h4, h8, h12, h16, h20⟩
  rcases hRec with hAlpha | hA12
  · refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega
  · have hAlpha : alpha = -4272 := by omega
    refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega

/-- Round 5 triangle-free nonagon Type II `[72, 36, 12]` point (`alpha = -4206` iff `A_12 = 192`):
    uniquely forces `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 192, 247545, 18119376)`. -/
theorem gleason_typeII_72_nonagon_192 (alpha : Int)
    (hRec : alpha = -4206 ∨ weightA72II alpha 12 = 192) :
    alpha = -4206 ∧
    weightA72II alpha 0 = 1 ∧
    weightA72II alpha 4 = 0 ∧
    weightA72II alpha 8 = 0 ∧
    weightA72II alpha 12 = 192 ∧
    weightA72II alpha 16 = 247545 ∧
    weightA72II alpha 20 = 18119376 := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨h0, h4, h8, h12, h16, h20⟩
  rcases hRec with hAlpha | hA12
  · refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega
  · have hAlpha : alpha = -4206 := by omega
    refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega

/-- Round 5 certified asymmetric `|Aut| = 1` Type II `[72, 36, 12]` record (`alpha = -4032` iff `A_12 = 366`):
    uniquely forces `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 366, 245457, 18130860)`. -/
theorem gleason_typeII_72_asym_record_366 (alpha : Int)
    (hRec : alpha = -4032 ∨ weightA72II alpha 12 = 366) :
    alpha = -4032 ∧
    weightA72II alpha 0 = 1 ∧
    weightA72II alpha 4 = 0 ∧
    weightA72II alpha 8 = 0 ∧
    weightA72II alpha 12 = 366 ∧
    weightA72II alpha 16 = 245457 ∧
    weightA72II alpha 20 = 18130860 := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨h0, h4, h8, h12, h16, h20⟩
  rcases hRec with hAlpha | hA12
  · refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega
  · have hAlpha : alpha = -4032 := by omega
    refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega

/-- Round 5 relinked asymmetric `|Aut| = 1` Type II `[72, 36, 12]` witness (`alpha = -4026` iff `A_12 = 372`):
    uniquely forces `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 372, 245385, 18131256)`. -/
theorem gleason_typeII_72_asym_relink_372 (alpha : Int)
    (hRec : alpha = -4026 ∨ weightA72II alpha 12 = 372) :
    alpha = -4026 ∧
    weightA72II alpha 0 = 1 ∧
    weightA72II alpha 4 = 0 ∧
    weightA72II alpha 8 = 0 ∧
    weightA72II alpha 12 = 372 ∧
    weightA72II alpha 16 = 245385 ∧
    weightA72II alpha 20 = 18131256 := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨h0, h4, h8, h12, h16, h20⟩
  rcases hRec with hAlpha | hA12
  · refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega
  · have hAlpha : alpha = -4026 := by omega
    refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega

/-! ## Section 2: Uniform `1-(72, 12, r)` Design Double-Counting & Transitive Degree Law -/

/-- Sum of a list of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Point replication degree of `p` across `blks` under boolean incidence `inc`. -/
def ptReplication {α β : Type} (inc : α → β → Bool) (blks : List β) (p : α) : Nat :=
  sumNat (blks.map (fun b => if inc p b then 1 else 0))

/-- Block size of `b` across `pts` under boolean incidence `inc`. -/
def blkWeight {α β : Type} (inc : α → β → Bool) (pts : List α) (b : β) : Nat :=
  sumNat (pts.map (fun p => if inc p b then 1 else 0))

private theorem sumNat_map_zero {β : Type} :
    ∀ (blks : List β), sumNat (blks.map (fun _ => 0)) = 0
  | [] => rfl
  | _ :: bs => by
    simp only [List.map, sumNat, sumNat_map_zero bs]

private theorem sumNat_map_add {β : Type} (f g : β → Nat) :
    ∀ (blks : List β), sumNat (blks.map (fun b => f b + g b)) = sumNat (blks.map f) + sumNat (blks.map g)
  | [] => rfl
  | b :: bs => by
    simp only [List.map, sumNat, sumNat_map_add f g bs]
    omega

private theorem incidence_double_count {α β : Type} (inc : α → β → Bool) :
    ∀ (pts : List α) (blks : List β),
      sumNat (pts.map (ptReplication inc blks)) = sumNat (blks.map (blkWeight inc pts))
  | [], blks => by
    simp only [List.map, sumNat]
    exact (sumNat_map_zero blks).symm
  | p :: ps, blks => by
    simp only [List.map, sumNat, incidence_double_count inc ps blks]
    have hsplit :
        blks.map (blkWeight inc (p :: ps)) =
          blks.map (fun b => (if inc p b then 1 else 0) + blkWeight inc ps b) := by
      rfl
    rw [hsplit, sumNat_map_add (fun b => if inc p b then 1 else 0) (blkWeight inc ps) blks]
    rfl

private theorem sumNat_const {α : Type} (f : α → Nat) (c : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = c) → sumNat (xs.map f) = xs.length * c
  | [], _ => by simp [sumNat]
  | x :: rest, h => by
    have hx : f x = c := h x (by simp)
    have hrest : ∀ y ∈ rest, f y = c := fun y hy => h y (by simp [hy])
    simp only [List.map, sumNat, hx, sumNat_const f c rest hrest, List.length_cons]
    rw [Nat.add_mul]
    omega

/-- Constructive finite incidence double-counting for any uniform `1-(72, 12, r)` design:
    if `pts` has `72` coordinates, every block in `blks` has weight `12`, and every coordinate
    lies in `r` blocks, then `72 * r = 12 * blks.length` and `blks.length = 6 * r`. -/
theorem uniform_1_design_72_12_double_counting
    {α β : Type} (inc : α → β → Bool) (pts : List α) (blks : List β) (r : Nat)
    (hPts : pts.length = 72)
    (hBlk : ∀ b ∈ blks, blkWeight inc pts b = 12)
    (hDeg : ∀ p ∈ pts, ptReplication inc blks p = r) :
    72 * r = 12 * blks.length ∧ blks.length = 6 * r := by
  have hL : sumNat (pts.map (ptReplication inc blks)) = pts.length * r :=
    sumNat_const (ptReplication inc blks) r pts hDeg
  have hR : sumNat (blks.map (blkWeight inc pts)) = blks.length * 12 :=
    sumNat_const (blkWeight inc pts) 12 blks hBlk
  have hEq : pts.length * r = blks.length * 12 := by
    rw [← hL, ← hR]
    exact incidence_double_count inc pts blks
  rw [hPts] at hEq
  omega

/-- Uniform `1-(72, 12, r)` design degree law coupled to the Gleason Type II `[72, 36, 12]`
    weight enumerator, with exact instantiations for `C_66` (`r = 11`), `C_78` (`r = 13`),
    `C_114` (`r = 19`), `C_126` (`r = 21`), `C_192` (`r = 32`), and `C_198` (`r = 33`). -/
theorem uniform_1_design_72_12_gleason_instantiations (alpha r A12 : Int) :
    ((72 : Int) * r = 12 * A12 ↔ A12 = 6 * r) ∧
    (weightA72II alpha 12 = 6 * r ↔ alpha = 6 * r - 4398) ∧
    ((r = 11 ∧ weightA72II alpha 12 = 6 * r) ↔ (r = 11 ∧ weightA72II alpha 12 = 66 ∧ alpha = -4332)) ∧
    ((r = 13 ∧ weightA72II alpha 12 = 6 * r) ↔ (r = 13 ∧ weightA72II alpha 12 = 78 ∧ alpha = -4320)) ∧
    ((r = 19 ∧ weightA72II alpha 12 = 6 * r) ↔ (r = 19 ∧ weightA72II alpha 12 = 114 ∧ alpha = -4284)) ∧
    ((r = 21 ∧ weightA72II alpha 12 = 6 * r) ↔ (r = 21 ∧ weightA72II alpha 12 = 126 ∧ alpha = -4272)) ∧
    ((r = 32 ∧ weightA72II alpha 12 = 6 * r) ↔ (r = 32 ∧ weightA72II alpha 12 = 192 ∧ alpha = -4206)) ∧
    ((r = 33 ∧ weightA72II alpha 12 = 6 * r) ↔ (r = 33 ∧ weightA72II alpha 12 = 198 ∧ alpha = -4200)) := by
  have h12 := (gleason_typeII_72_enumerator alpha).2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## Section 3: General Odd-Cardinality GF(2)-Dependent Set `k = 1` Hitting Obstruction -/

/-- Right-folded XOR sum of a list of vectors in `(V, xorV, zeroV)`. -/
def listXor {V : Type} (xorV : V → V → V) (zeroV : V) : List V → V
  | [] => zeroV
  | w :: ws => xorV w (listXor xorV zeroV ws)

/-- Evaluating any GF(2) linear functional `s` on `listXor` equals the Boolean XOR fold of `s.eval`. -/
theorem linearFunctional_eval_listXor
    {V : Type} {xorV : V → V → V} {zeroV : V}
    (hzero : xorV zeroV zeroV = zeroV)
    (s : LinearFunctional V xorV)
    (ws : List V) :
    s.eval (listXor xorV zeroV ws) = ws.foldr (fun w acc => xor (s.eval w) acc) false := by
  induction ws with
  | nil =>
    exact s.eval_zero hzero
  | cons w rest ih =>
    simp only [listXor, List.foldr, s.eval_xor, ih]

private theorem foldr_xor_all_true {V : Type} (f : V → Bool) (ws : List V)
    (hall : ∀ w ∈ ws, f w = true) :
    ws.foldr (fun w acc => xor (f w) acc) false = (ws.length % 2 == 1) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hw : f w = true := hall w (by simp)
    have hrest : ∀ u ∈ rest, f u = true := fun u hu => hall u (by simp [hu])
    simp only [List.foldr, hw, ih hrest, List.length_cons]
    by_cases hpar : rest.length % 2 = 1
    · have h0 : (rest.length + 1) % 2 = 0 := by omega
      rw [hpar, h0]
      rfl
    · have hpar0 : rest.length % 2 = 0 := by omega
      have h1 : (rest.length + 1) % 2 = 1 := by omega
      rw [hpar0, h1]
      rfl

/-- General odd-cardinality GF(2)-dependent set `k = 1` hyperplane-hitting obstruction:
    if `ws` has odd length (`ws.length % 2 = 1`) and XOR-sums to `zeroV`, then NO single
    GF(2) linear functional `s` can evaluate to `true` on every element of `ws`. -/
theorem odd_dependent_set_blocks_k1_neighbor
    {V : Type} {xorV : V → V → V} {zeroV : V}
    (hzero : xorV zeroV zeroV = zeroV)
    (ws : List V)
    (hodd : ws.length % 2 = 1)
    (hsum : listXor xorV zeroV ws = zeroV)
    (s : LinearFunctional V xorV) :
    ¬ (∀ w ∈ ws, s.eval w = true) := by
  intro hall
  have heval : s.eval (listXor xorV zeroV ws) = false := by
    rw [hsum]
    exact s.eval_zero hzero
  rw [linearFunctional_eval_listXor hzero s ws, foldr_xor_all_true s.eval ws hall, hodd] at heval
  cases heval

/-- Concrete `BitVec 36` `dotMod2` instantiation of the general odd-cardinality `k = 1`
    hyperplane-hitting obstruction. -/
theorem odd_dependent_set_blocks_k1_neighbor_bv36
    (ws : List (BitVec 36))
    (hodd : ws.length % 2 = 1)
    (hsum : listXor (· ^^^ ·) 0#36 ws = 0#36)
    (s : BitVec 36) :
    ¬ (∀ w ∈ ws, dotMod2 s w = true) :=
  odd_dependent_set_blocks_k1_neighbor
    (by decide : (0#36 : BitVec 36) ^^^ (0#36 : BitVec 36) = 0#36)
    ws hodd hsum (bv36Functional s)

/-- Uniform `BitVec 36` instantiation covering both 3-word triangles (`length = 3`) and
    `C_192`'s triangle-free 9-word nonagon (`length = 9`, `w_1 ^ ... ^ w_9 = 0`) via
    `odd_dependent_set_blocks_k1_neighbor_bv36`. -/
theorem nonagon_blocks_k1_neighbor_bv36
    (t1 t2 t3 w1 w2 w3 w4 w5 w6 w7 w8 w9 s : BitVec 36)
    (htri : listXor (· ^^^ ·) 0#36 [t1, t2, t3] = 0#36)
    (hnon : listXor (· ^^^ ·) 0#36 [w1, w2, w3, w4, w5, w6, w7, w8, w9] = 0#36) :
    (¬ (∀ w ∈ [t1, t2, t3], dotMod2 s w = true)) ∧
    (¬ (∀ w ∈ [w1, w2, w3, w4, w5, w6, w7, w8, w9], dotMod2 s w = true)) :=
  ⟨odd_dependent_set_blocks_k1_neighbor_bv36 [t1, t2, t3] (by simp) htri s,
   odd_dependent_set_blocks_k1_neighbor_bv36 [w1, w2, w3, w4, w5, w6, w7, w8, w9] (by simp) hnon s⟩

/-! ## Section 4: `O^+(2k, 2)` Maximal Isotropic Extensions & Hyperbolic Shadow Triad Bridge -/

/-- Number of maximal totally singular `k`-dimensional subspaces (Type II self-dual extensions
    of a codimension-`k` doubly-even self-orthogonal subcode containing `1_72`) in `O^+(2k, 2)`. -/
def oplusMaxIsotropicCount : Nat → Nat
  | 0 => 1
  | k + 1 => (2 ^ k + 1) * oplusMaxIsotropicCount k

/-- Total singular (doubly-even) cosets in `O^+(2k, 2)` for `k >= 1`: `2^(2k - 1) + 2^(k - 1)`. -/
def oplusSingularCount (k : Nat) : Nat :=
  2 ^ (2 * k - 1) + 2 ^ (k - 1)

/-- Total nonsingular (singly-even, `wt ≡ 2 mod 4`) cosets in `O^+(2k, 2)` for `k >= 1`:
    `2^(2k - 1) - 2^(k - 1)`. -/
def oplusNonsingularCount (k : Nat) : Nat :=
  2 ^ (2 * k - 1) - 2 ^ (k - 1)

private theorem pow2_ge_one : ∀ (k : Nat), 1 ≤ 2 ^ k
  | 0 => by omega
  | k + 1 => by
    have ih := pow2_ge_one k
    rw [Nat.pow_succ]
    omega

private theorem quad_step (m : Nat) : (2 * (m * m)) * 4 = 2 * ((m * 2) * (m * 2)) := by
  calc
    (2 * (m * m)) * 4 = 8 * (m * m) := by omega
    _ = 2 * (4 * (m * m)) := by omega
    _ = 2 * ((m * 2) * (m * 2)) := by
      have h4 : 4 * (m * m) = (m * 2) * (m * 2) := by
        calc
          4 * (m * m) = (m * m) * 4 := Nat.mul_comm 4 (m * m)
          _ = m * (m * 4) := Nat.mul_assoc m m 4
          _ = m * (2 * (m * 2)) := by
            have hm4 : m * 4 = 2 * (m * 2) := by omega
            rw [hm4]
          _ = (m * 2) * (m * 2) := (Nat.mul_assoc m 2 (m * 2)).symm
      rw [h4]

private theorem pow2_two_k_plus_one : ∀ (k : Nat), 2 ^ (2 * k + 1) = 2 * (2 ^ k * 2 ^ k)
  | 0 => rfl
  | k + 1 => by
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hexp, Nat.pow_add, pow2_two_k_plus_one k, Nat.pow_succ]
    exact quad_step (2 ^ k)

private theorem oplus_factor_nat (m : Nat) (hm : 1 ≤ m) :
    (2 * m - 1) * (m + 1) = 2 * (m * m) + m - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  have h2 : (n + 1) + 1 = n + 2 := by omega
  have hexp1 : (2 * n + 1) * (n + 2) = 2 * (n * n) + 5 * n + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h2n : (2 * n) * n = 2 * (n * n) := Nat.mul_assoc 2 n n
    rw [h2n]
    omega
  have hexp2 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    rw [Nat.add_mul, Nat.mul_add]
    omega
  rw [h1, h2, hexp1, hexp2]
  omega

/-- Exact `O^+(2k, 2)` maximal totally singular (Type II) extension counts for `k = 1..5`
    (`2, 6, 30, 270, 4590`), together with the general `O^+(2(k+1), 2)` coset partition and
    flag double-counting identity for all `k : Nat`. -/
theorem oplus_maximal_isotropic_extension_counts (k : Nat) :
    oplusMaxIsotropicCount 1 = 2 ∧
    oplusMaxIsotropicCount 2 = 6 ∧
    oplusMaxIsotropicCount 3 = 30 ∧
    oplusMaxIsotropicCount 4 = 270 ∧
    oplusMaxIsotropicCount 5 = 4590 ∧
    oplusSingularCount (k + 1) + oplusNonsingularCount (k + 1) = 2 ^ (2 * (k + 1)) ∧
    (2 ^ (k + 1) - 1) * oplusMaxIsotropicCount (k + 1) =
      (oplusSingularCount (k + 1) - 1) * oplusMaxIsotropicCount k := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · unfold oplusSingularCount oplusNonsingularCount
    have he1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have he2 : (k + 1) - 1 = k := by omega
    have he3 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [he1, he2, he3, Nat.pow_succ 2 (2 * k + 1), pow2_two_k_plus_one k]
    have hm : 1 ≤ 2 ^ k := pow2_ge_one k
    have hge : 2 ^ k ≤ 2 * (2 ^ k * 2 ^ k) := by
      obtain ⟨n, hn⟩ : ∃ n, 2 ^ k = n + 1 := ⟨2 ^ k - 1, by omega⟩
      rw [hn]
      have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
        rw [Nat.add_mul, Nat.mul_add]
        omega
      rw [hsq]
      omega
    omega
  · change (2 ^ (k + 1) - 1) * ((2 ^ k + 1) * oplusMaxIsotropicCount k) =
      (oplusSingularCount (k + 1) - 1) * oplusMaxIsotropicCount k
    unfold oplusSingularCount
    have he1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have he2 : (k + 1) - 1 = k := by omega
    rw [he1, he2, pow2_two_k_plus_one k, Nat.pow_succ 2 k]
    have hcomm : 2 ^ k * 2 = 2 * 2 ^ k := Nat.mul_comm (2 ^ k) 2
    rw [hcomm, ← Nat.mul_assoc (2 * 2 ^ k - 1) (2 ^ k + 1) (oplusMaxIsotropicCount k)]
    rw [oplus_factor_nat (2 ^ k) (pow2_ge_one k)]

/-- Hyperbolic `O^+(2, 2)` (`k = 1`) 4-coset cardinality split around a `[72, 35]` doubly-even
    subcode `C_0` (`|C_0| = 2^35`, `C_0^perp = C_0 u C_odd u S_1 u S_2`), partitioning the shadow
    `S(C_I) = S_1 u S_2` (`|S(C_I)| = 2^36`) of the Type I neighbor `C_I = C_0 u C_odd` across its
    two Type II neighbors `C_{II,1} = C_0 u S_1` and `C_{II,2} = C_0 u S_2`. -/
theorem shadow_triad_cardinality_and_w12_split
    (a12_C0 s1_12 s2_12 a12_CI b12_CI a12_CII1 a12_CII2 : Int)
    (hNonnegC0 : 0 ≤ a12_C0)
    (hNonnegS1 : 0 ≤ s1_12)
    (hNonnegS2 : 0 ≤ s2_12)
    (hCI : a12_CI = a12_C0)
    (hShadow : b12_CI = s1_12 + s2_12)
    (hCII1 : a12_CII1 = a12_C0 + s1_12)
    (hCII2 : a12_CII2 = a12_C0 + s2_12) :
    let cosetCard : Nat := 2 ^ 35
    (4 * cosetCard = 2 ^ 37) ∧
    (cosetCard + cosetCard = 2 ^ 36) ∧
    (oplusSingularCount 1 = 3 ∧ oplusNonsingularCount 1 = 1 ∧ oplusMaxIsotropicCount 1 = 2) ∧
    (a12_CII1 + a12_CII2 = 2 * a12_CI + b12_CI) ∧
    (a12_CII1 = 0 ↔ (a12_CI = 0 ∧ s1_12 = 0)) ∧
    (a12_CII2 = 0 ↔ (a12_CI = 0 ∧ s2_12 = 0)) ∧
    (a12_CII1 = 0 → a12_CII2 = b12_CI) := by
  dsimp only
  refine ⟨by decide, by decide, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Exact Gleason-Shadow Triad Bridge: if a Type I `[72, 36, >=12]` code `C_I` has shadow minimum
    weight `>= 12` (`B_0 = B_4 = B_8 = 0`) so that both adjacent Type II `[72, 36]` neighbors
    `C_{II,1}, C_{II,2}` have minimum weight `>= 12` with Gleason parameters `alpha1, alpha2`,
    then `A_12(C_{II,1}) + A_12(C_{II,2}) = 546 + 3 * A_12(C_I) >= 546` (`alpha1 + alpha2 >= -8250`),
    and if `C_{II,1}` is extremal (`alpha1 = -4398`), then `A_12(C_I) = 0`, `B_12(C_I) = 546`,
    and its twin Type II neighbor has `A_12(C_{II,2}) = 546` (`alpha2 = -3852`). -/
theorem typeI_d12_to_typeII_neighbors_gleason_bridge
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int)
    (B0 B4 B8 B12 s1_12 s2_12 alpha1 alpha2 : Int)
    (hA0 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0 = 1)
    (hA2 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2 = 0)
    (hA4 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4 = 0)
    (hA6 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6 = 0)
    (hA8 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8 = 0)
    (hA10 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 10 = 0)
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
    (hN2 : weightA72II alpha2 12 = weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12 + s2_12) :
    (B12 = 546 + weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12) ∧
    (weightA72II alpha1 12 + weightA72II alpha2 12 =
      546 + 3 * weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12) ∧
    (546 ≤ weightA72II alpha1 12 + weightA72II alpha2 12) ∧
    (alpha1 + alpha2 = 3 * weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12 - 8250) ∧
    (alpha1 = -4398 →
      weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12 = 0 ∧
      B12 = 546 ∧
      weightA72II alpha2 12 = 546 ∧
      alpha2 = -3852) := by
  have hB4_nonneg : 0 ≤ B4 := by omega
  have hB8_nonneg : 0 ≤ B8 := by omega
  have hB12_nonneg : 0 ≤ B12 := by omega
  have hSh := (shadow_nonempty_and_le_12_of_d12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 B0 B4 B8 B12
    hA0 hA2 hA4 hA6 hA8 hA10 hA12_nonneg hB0_eq hB4_eq hB8_eq hB12_eq
    hB0 hB4_nonneg hB8_nonneg hB12_nonneg).1
  have hG1 := (gleason_typeII_72_enumerator alpha1).2.2.2.1
  have hG2 := (gleason_typeII_72_enumerator alpha2).2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Code72
