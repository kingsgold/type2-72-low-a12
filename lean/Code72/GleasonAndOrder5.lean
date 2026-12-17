/-
  Code72/GleasonAndOrder5.lean

  Part II formalization in pure Lean 4 (v4.36.0, constructive kernel proofs, standard axioms only):
  1. Type II [72, 36] Gleason weight enumerator in `t = (y/x)^4` (`gleason_typeII_72_enumerator`)
     and unique extremal weight distribution at `alpha = -4398` / `A_12 = 0`
     (`gleason_typeII_72_extremal_point`: `A_16 = 249849`, `A_20 = 18106704`).
  2. Type I [36, 18, 8] Gleason weight & scaled shadow enumerator dichotomy
     (`gleason_36_18_8_shadow_dichotomy`): `64 * B_2 = A_8 - 225`, forcing
     `(A_8, A_10, A_12) = (225, 2016, 9555)` when `B_2 = 0` or `(289, 1632, 10387)` when `B_2 = 1`.
  3. Order-5 automorphism contraction on Type II [16, 8, 4] codes (`72 = 5 * 14 + 2`):
     - `d16_plus_is_typeII` and `order5_d16_plus_obstruction` (0 of 120 pairs survive);
     - `e8_sum_e8_is_typeII` and `order5_e8_e8_split_iff` (lifted min weight >= 16 iff
       the 2 fixed points split across the two `e8` blocks: exact 64 of 120 pairs).
  4. Order-17 automorphism contraction on `e8` (`72 = 17 * 4 + 4`):
     - `e8_is_typeII_and_14_tetrads` and `order17_e8_fixed_point_dichotomy`
       (among the 70 weight-4 subsets of 8 coordinates, the 14 `e8` tetrads yield lifted
       weight `4 < 16`, while all remaining 56 subsets yield lifted weight `>= 20 >= 16`).
-/

import Code72.TriadAndHitting

namespace Code72

/-! ## Shared Truncated Polynomial Step Helpers -/

private theorem mul_step_below (n : Nat) {p q1 q2 a b c : Poly}
    (h1 : PolyEqBelow n p (polyMul q1 q2))
    (hq1 : PolyEqBelow n q1 a) (hq2 : PolyEqBelow n q2 b)
    (hprod : (polyMul a b).take n = c) : PolyEqBelow n p c := by
  intro m hm
  rw [h1 m hm, polyMul_congr_below n hq1 hq2 m hm, polyCoeff_eq_polyCoeff_take (polyMul a b) hm, hprod]

private theorem shift_step_below (n : Nat) {p q a c : Poly} (j : Nat)
    (h1 : p = polyShift j q) (hq : PolyEqBelow n q a)
    (hres : (polyShift j a).take n = c) : PolyEqBelow n p c := by
  intro m hm
  rw [h1, polyShift_congr_below n j hq m hm, polyCoeff_eq_polyCoeff_take (polyShift j a) hm, hres]

private theorem scale_shift_step_below (n : Nat) {p q a c : Poly} (s : Int) (j : Nat)
    (h1 : p = polyScale s (polyShift j q)) (hq : PolyEqBelow n q a)
    (hres : (polyScale s (polyShift j a)).take n = c) : PolyEqBelow n p c := by
  intro m hm
  rw [h1, polyScale_congr_below n s (polyShift_congr_below n j hq) m hm,
      polyCoeff_eq_polyCoeff_take (polyScale s (polyShift j a)) hm, hres]

/-! ## Section 1: Type II `[72, 36]` Gleason Enumerator & Extremal Point -/

/-- Extended Hamming `[8, 4, 4]` weight enumerator `psi_8(t) = 1 + 14*t + t^2` in `t = (y/x)^4`. -/
def psi8 : Poly := [1, 14, 1]

/-- Gleason cusp polynomial `xi_24(t) = t * (1 - t)^4` in `t = (y/x)^4`. -/
def xi24 : Poly := polyShift 1 (polyPow [1, -1] 4)

/-- General Type II `[72, 36]` weight enumerator with `A_4 = A_8 = 0`, parameterized by `alpha`:
    `psi_8^9 - 126 * psi_8^6 * xi_24 + 3015 * psi_8^3 * xi_24^2 + alpha * xi_24^3`. -/
def W72_typeII (alpha : Int) : Poly :=
  polyAdd (polyPow psi8 9)
    (polyAdd (polyScale (-126) (polyMul (polyPow psi8 6) xi24))
      (polyAdd (polyScale 3015 (polyMul (polyPow psi8 3) (polyPow xi24 2)))
        (polyScale alpha (polyPow xi24 3))))

/-- Weight enumerator coefficient `A_w` of `W72_typeII alpha` (zero when `w % 4 != 0`). -/
def weightA72II (alpha : Int) (w : Nat) : Int :=
  if w % 4 == 0 then polyCoeff (W72_typeII alpha) (w / 4) else 0

private theorem psi8_1_b6 : PolyEqBelow 6 psi8 [1, 14, 1] := fun _ _ => rfl
private theorem psi8_2_b6 : PolyEqBelow 6 (polyPow psi8 2) [1, 28, 198, 28, 1] := by
  intro m hm
  rw [polyCoeff_eq_polyCoeff_take (polyPow psi8 2) hm,
      show (polyPow psi8 2).take 6 = [1, 28, 198, 28, 1] from rfl]
private theorem psi8_3_b6 : PolyEqBelow 6 (polyPow psi8 3) [1, 42, 591, 2828, 591, 42] :=
  mul_step_below 6 (polyEqBelow_of_polyEq (polyPow_add psi8 1 2)) psi8_1_b6 psi8_2_b6 rfl
private theorem psi8_6_b6 : PolyEqBelow 6 (polyPow psi8 6) [1, 84, 2946, 55300, 588015, 3392424] :=
  mul_step_below 6 (polyEqBelow_of_polyEq (polyPow_add psi8 3 3)) psi8_3_b6 psi8_3_b6 rfl
private theorem psi8_9_b6 : PolyEqBelow 6 (polyPow psi8 9) [1, 126, 7065, 231504, 4889844, 69152328] :=
  mul_step_below 6 (polyEqBelow_of_polyEq (polyPow_add psi8 3 6)) psi8_3_b6 psi8_6_b6 rfl

private theorem xi24_1_b6 : PolyEqBelow 6 xi24 [0, 1, -4, 6, -4, 1] := by
  intro m hm
  rw [polyCoeff_eq_polyCoeff_take xi24 hm,
      show xi24.take 6 = [0, 1, -4, 6, -4, 1] from rfl]
private theorem xi24_2_b6 : PolyEqBelow 6 (polyPow xi24 2) [0, 0, 1, -8, 28, -56] :=
  mul_step_below 6 (polyEqBelow_of_polyEq (polyPow_add xi24 1 1)) xi24_1_b6 xi24_1_b6 rfl
private theorem xi24_3_b6 : PolyEqBelow 6 (polyPow xi24 3) [0, 0, 0, 1, -12, 66] :=
  mul_step_below 6 (polyEqBelow_of_polyEq (polyPow_add xi24 1 2)) xi24_1_b6 xi24_2_b6 rfl

private theorem psi8_6_xi24_b6 :
    PolyEqBelow 6 (polyMul (polyPow psi8 6) xi24) [0, 1, 80, 2616, 44016, 384156] :=
  mul_step_below 6 (fun _ _ => rfl) psi8_6_b6 xi24_1_b6 rfl

private theorem psi8_3_xi24_2_b6 :
    PolyEqBelow 6 (polyMul (polyPow psi8 3) (polyPow xi24 2)) [0, 0, 1, 34, 283, -780] :=
  mul_step_below 6 (fun _ _ => rfl) psi8_3_b6 xi24_2_b6 rfl

private theorem weightA72II_unfold (alpha : Int) (m : Nat) (hm : m < 6) :
    weightA72II alpha (4 * m) =
      polyCoeff [1, 126, 7065, 231504, 4889844, 69152328] m +
      (-126) * polyCoeff [0, 1, 80, 2616, 44016, 384156] m +
      3015 * polyCoeff [0, 0, 1, 34, 283, -780] m +
      alpha * polyCoeff [0, 0, 0, 1, -12, 66] m := by
  have hdiv4 : ((4 * m) % 4 == 0) = true := by
    have : (4 * m) % 4 = 0 := by omega
    simp [this]
  have hquot : (4 * m) / 4 = m := by omega
  unfold weightA72II
  rw [hdiv4]
  simp only [↓reduceIte, hquot, W72_typeII, polyCoeff_add, polyCoeff_scale]
  rw [psi8_9_b6 m hm, psi8_6_xi24_b6 m hm, psi8_3_xi24_2_b6 m hm, xi24_3_b6 m hm]
  omega

/-- Exact Type II `[72, 36]` weight enumerator formulas for `A_0, A_4, A_8, A_12, A_16, A_20`. -/
theorem gleason_typeII_72_enumerator (alpha : Int) :
    weightA72II alpha 0 = 1 ∧
    weightA72II alpha 4 = 0 ∧
    weightA72II alpha 8 = 0 ∧
    weightA72II alpha 12 = 4398 + alpha ∧
    weightA72II alpha 16 = 197073 - 12 * alpha ∧
    weightA72II alpha 20 = 18396972 + 66 * alpha := by
  have h0 : weightA72II alpha 0 = 1 := by
    rw [show (0 : Nat) = 4 * 0 from rfl, weightA72II_unfold alpha 0 (by omega)]
    dsimp [polyCoeff]; omega
  have h4 : weightA72II alpha 4 = 0 := by
    rw [show (4 : Nat) = 4 * 1 from rfl, weightA72II_unfold alpha 1 (by omega)]
    dsimp [polyCoeff]; omega
  have h8 : weightA72II alpha 8 = 0 := by
    rw [show (8 : Nat) = 4 * 2 from rfl, weightA72II_unfold alpha 2 (by omega)]
    dsimp [polyCoeff]; omega
  have h12 : weightA72II alpha 12 = 4398 + alpha := by
    rw [show (12 : Nat) = 4 * 3 from rfl, weightA72II_unfold alpha 3 (by omega)]
    dsimp [polyCoeff]; omega
  have h16 : weightA72II alpha 16 = 197073 - 12 * alpha := by
    rw [show (16 : Nat) = 4 * 4 from rfl, weightA72II_unfold alpha 4 (by omega)]
    dsimp [polyCoeff]; omega
  have h20 : weightA72II alpha 20 = 18396972 + 66 * alpha := by
    rw [show (20 : Nat) = 4 * 5 from rfl, weightA72II_unfold alpha 5 (by omega)]
    dsimp [polyCoeff]; omega
  exact ⟨h0, h4, h8, h12, h16, h20⟩

/-- Extremal Type II `[72, 36, 16]` specialization (`alpha = -4398` iff `A_12 = 0`):
    uniquely forces `A_16 = 249849` and `A_20 = 18106704`. -/
theorem gleason_typeII_72_extremal_point (alpha : Int)
    (hExt : alpha = -4398 ∨ weightA72II alpha 12 = 0) :
    alpha = -4398 ∧
    weightA72II alpha 12 = 0 ∧
    weightA72II alpha 16 = 249849 ∧
    weightA72II alpha 20 = 18106704 := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨_, _, _, h12, h16, h20⟩
  rcases hExt with hAlpha | hZero
  · refine ⟨hAlpha, ?_, ?_, ?_⟩ <;> omega
  · have hAlpha : alpha = -4398 := by omega
    refine ⟨hAlpha, ?_, ?_, ?_⟩ <;> omega

/-! ## Section 2: Type I `[36, 18, 8]` Weight Enumerator & Shadow Dichotomy -/

/-- Type I `[36, 18]` weight enumerator basis polynomial `j` (`0 <= j <= 4`) in `u = (y/x)^2`:
    `(1 + u)^(18 - 4j) * u^j * (1 - u)^(2j)`. -/
def wd36Basis (j : Nat) : Poly :=
  polyMul (gleasonP (18 - 4 * j)) (gleasonQ j)

/-- `2^6 * (-1)^j * 2^(18 - 6j) = (-1)^j * 2^(24 - 6j)`, exact `Int` for `0 <= j <= 4`. -/
def ws36Factor (j : Nat) : Int :=
  wsSign j * ((2 : Int) ^ (24 - 6 * j))

/-- Type I `[36, 18]` shadow basis polynomial `j`, scaled by `2^6 = 64`:
    `(-1)^j * 2^(24 - 6j) * u^(9 - 2j) * (1 - u^2)^(2j)` in `u = (y/x)^2`. -/
def ws36BasisScaled (j : Nat) : Poly :=
  polyScale (ws36Factor j) (polyShift (9 - 2 * j) (polyPow [1, 0, -1] (2 * j)))

def evalLinear5 (basis : Nat → Poly) (c0 c1 c2 c3 c4 : Int) : Poly :=
  polyAdd (polyScale c0 (basis 0))
  (polyAdd (polyScale c1 (basis 1))
  (polyAdd (polyScale c2 (basis 2))
  (polyAdd (polyScale c3 (basis 3))
           (polyScale c4 (basis 4)))))

theorem polyCoeff_evalLinear5 (basis : Nat → Poly) (c0 c1 c2 c3 c4 : Int) (m : Nat) :
    polyCoeff (evalLinear5 basis c0 c1 c2 c3 c4) m =
      c0 * polyCoeff (basis 0) m + c1 * polyCoeff (basis 1) m +
      c2 * polyCoeff (basis 2) m + c3 * polyCoeff (basis 3) m +
      c4 * polyCoeff (basis 4) m := by
  simp only [evalLinear5, polyCoeff_add, polyCoeff_scale]
  omega

def W_D36 (c0 c1 c2 c3 c4 : Int) : Poly :=
  evalLinear5 wd36Basis c0 c1 c2 c3 c4

def W_S36_scaled (c0 c1 c2 c3 c4 : Int) : Poly :=
  evalLinear5 ws36BasisScaled c0 c1 c2 c3 c4

def weightA36 (c0 c1 c2 c3 c4 : Int) (w : Nat) : Int :=
  if w % 2 == 0 then polyCoeff (W_D36 c0 c1 c2 c3 c4) (w / 2) else 0

def weightB36Scaled (c0 c1 c2 c3 c4 : Int) (w : Nat) : Int :=
  if w % 2 == 0 then polyCoeff (W_S36_scaled c0 c1 c2 c3 c4) (w / 2) else 0

-- Powers of (1 + u) below degree 7:
private theorem gleasonP36_2_b7 : PolyEqBelow 7 (gleasonP 2) [1, 2, 1] := by
  intro m hm
  rw [polyCoeff_eq_polyCoeff_take (gleasonP 2) hm, show (gleasonP 2).take 7 = [1, 2, 1] from rfl]
private theorem gleasonP36_4_b7 : PolyEqBelow 7 (gleasonP 4) [1, 4, 6, 4, 1] := by
  intro m hm
  rw [polyCoeff_eq_polyCoeff_take (gleasonP 4) hm, show (gleasonP 4).take 7 = [1, 4, 6, 4, 1] from rfl]
private theorem gleasonP36_6_b7 : PolyEqBelow 7 (gleasonP 6) [1, 6, 15, 20, 15, 6, 1] :=
  mul_step_below 7 (polyEqBelow_of_polyEq (polyPow_add [1, 1] 2 4)) gleasonP36_2_b7 gleasonP36_4_b7 rfl
private theorem gleasonP36_10_b7 : PolyEqBelow 7 (gleasonP 10) [1, 10, 45, 120, 210, 252, 210] :=
  mul_step_below 7 (polyEqBelow_of_polyEq (polyPow_add [1, 1] 4 6)) gleasonP36_4_b7 gleasonP36_6_b7 rfl
private theorem gleasonP36_14_b7 : PolyEqBelow 7 (gleasonP 14) [1, 14, 91, 364, 1001, 2002, 3003] :=
  mul_step_below 7 (polyEqBelow_of_polyEq (polyPow_add [1, 1] 4 10)) gleasonP36_4_b7 gleasonP36_10_b7 rfl
private theorem gleasonP36_18_b7 : PolyEqBelow 7 (gleasonP 18) [1, 18, 153, 816, 3060, 8568, 18564] :=
  mul_step_below 7 (polyEqBelow_of_polyEq (polyPow_add [1, 1] 4 14)) gleasonP36_4_b7 gleasonP36_14_b7 rfl

-- Powers of (1 - u) and gleasonQ below degree 7:
private theorem qPow36_0_b7 : PolyEqBelow 7 (polyPow [1, -1] 0) [1] := fun _ _ => rfl
private theorem qPow36_2_b7 : PolyEqBelow 7 (polyPow [1, -1] 2) [1, -2, 1] := by
  intro m hm
  rw [polyCoeff_eq_polyCoeff_take (polyPow [1, -1] 2) hm,
      show (polyPow [1, -1] 2).take 7 = [1, -2, 1] from rfl]
private theorem qPow36_4_b7 : PolyEqBelow 7 (polyPow [1, -1] 4) [1, -4, 6, -4, 1] :=
  mul_step_below 7 (polyEqBelow_of_polyEq (polyPow_add [1, -1] 2 2)) qPow36_2_b7 qPow36_2_b7 rfl
private theorem qPow36_6_b7 : PolyEqBelow 7 (polyPow [1, -1] 6) [1, -6, 15, -20, 15, -6, 1] :=
  mul_step_below 7 (polyEqBelow_of_polyEq (polyPow_add [1, -1] 2 4)) qPow36_2_b7 qPow36_4_b7 rfl
private theorem qPow36_8_b7 : PolyEqBelow 7 (polyPow [1, -1] 8) [1, -8, 28, -56, 70, -56, 28] :=
  mul_step_below 7 (polyEqBelow_of_polyEq (polyPow_add [1, -1] 4 4)) qPow36_4_b7 qPow36_4_b7 rfl

private theorem gleasonQ36_0_b7 : PolyEqBelow 7 (gleasonQ 0) [1] :=
  shift_step_below 7 0 rfl qPow36_0_b7 rfl
private theorem gleasonQ36_1_b7 : PolyEqBelow 7 (gleasonQ 1) [0, 1, -2, 1] :=
  shift_step_below 7 1 rfl qPow36_2_b7 rfl
private theorem gleasonQ36_2_b7 : PolyEqBelow 7 (gleasonQ 2) [0, 0, 1, -4, 6, -4, 1] :=
  shift_step_below 7 2 rfl qPow36_4_b7 rfl
private theorem gleasonQ36_3_b7 : PolyEqBelow 7 (gleasonQ 3) [0, 0, 0, 1, -6, 15, -20] :=
  shift_step_below 7 3 rfl qPow36_6_b7 rfl
private theorem gleasonQ36_4_b7 : PolyEqBelow 7 (gleasonQ 4) [0, 0, 0, 0, 1, -8, 28] :=
  shift_step_below 7 4 rfl qPow36_8_b7 rfl

private theorem wd36Basis_b7_0 : PolyEqBelow 7 (wd36Basis 0) [1, 18, 153, 816, 3060, 8568, 18564] :=
  mul_step_below 7 (fun _ _ => rfl) gleasonP36_18_b7 gleasonQ36_0_b7 rfl
private theorem wd36Basis_b7_1 : PolyEqBelow 7 (wd36Basis 1) [0, 1, 12, 64, 196, 364, 364] :=
  mul_step_below 7 (fun _ _ => rfl) gleasonP36_14_b7 gleasonQ36_1_b7 rfl
private theorem wd36Basis_b7_2 : PolyEqBelow 7 (wd36Basis 2) [0, 0, 1, 6, 11, -4, -39] :=
  mul_step_below 7 (fun _ _ => rfl) gleasonP36_10_b7 gleasonQ36_2_b7 rfl
private theorem wd36Basis_b7_3 : PolyEqBelow 7 (wd36Basis 3) [0, 0, 0, 1, 0, -6, 0] :=
  mul_step_below 7 (fun _ _ => rfl) gleasonP36_6_b7 gleasonQ36_3_b7 rfl
private theorem wd36Basis_b7_4 : PolyEqBelow 7 (wd36Basis 4) [0, 0, 0, 0, 1, -6, 13] :=
  mul_step_below 7 (fun _ _ => rfl) gleasonP36_2_b7 gleasonQ36_4_b7 rfl

-- Powers of (1 - u^2) below degree 7 for scaled shadow W_S36:
private theorem sPow36_2_b7 : PolyEqBelow 7 (polyPow [1, 0, -1] 2) [1, 0, -2, 0, 1] := by
  intro m hm
  rw [polyCoeff_eq_polyCoeff_take (polyPow [1, 0, -1] 2) hm,
      show (polyPow [1, 0, -1] 2).take 7 = [1, 0, -2, 0, 1] from rfl]
private theorem sPow36_4_b7 : PolyEqBelow 7 (polyPow [1, 0, -1] 4) [1, 0, -4, 0, 6, 0, -4] :=
  mul_step_below 7 (polyEqBelow_of_polyEq (polyPow_add [1, 0, -1] 2 2)) sPow36_2_b7 sPow36_2_b7 rfl
private theorem sPow36_6_b7 : PolyEqBelow 7 (polyPow [1, 0, -1] 6) [1, 0, -6, 0, 15, 0, -20] :=
  mul_step_below 7 (polyEqBelow_of_polyEq (polyPow_add [1, 0, -1] 2 4)) sPow36_2_b7 sPow36_4_b7 rfl
private theorem sPow36_8_b7 : PolyEqBelow 7 (polyPow [1, 0, -1] 8) [1, 0, -8, 0, 28, 0, -56] :=
  mul_step_below 7 (polyEqBelow_of_polyEq (polyPow_add [1, 0, -1] 4 4)) sPow36_4_b7 sPow36_4_b7 rfl

private theorem ws36BasisScaled_b7_high (j : Nat) (hj : 7 ≤ 9 - 2 * j) :
    PolyEqBelow 7 (ws36BasisScaled j) [] := by
  intro m hm
  unfold ws36BasisScaled
  rw [polyCoeff_scale, polyCoeff_shift]
  have hlt : m < 9 - 2 * j := by omega
  simp [hlt, polyCoeff_nil]

private theorem ws36BasisScaled_b7_2 : PolyEqBelow 7 (ws36BasisScaled 2) [0, 0, 0, 0, 0, 4096, 0] :=
  scale_shift_step_below 7 (ws36Factor 2) 5 rfl sPow36_4_b7 rfl
private theorem ws36BasisScaled_b7_3 : PolyEqBelow 7 (ws36BasisScaled 3) [0, 0, 0, -64, 0, 384, 0] :=
  scale_shift_step_below 7 (ws36Factor 3) 3 rfl sPow36_6_b7 rfl
private theorem ws36BasisScaled_b7_4 : PolyEqBelow 7 (ws36BasisScaled 4) [0, 1, 0, -8, 0, 28, 0] :=
  scale_shift_step_below 7 (ws36Factor 4) 1 rfl sPow36_8_b7 rfl

private theorem weightA36_unfold (c0 c1 c2 c3 c4 : Int) (m : Nat) (hm : m < 7) :
    weightA36 c0 c1 c2 c3 c4 (2 * m) =
      c0 * polyCoeff [1, 18, 153, 816, 3060, 8568, 18564] m +
      c1 * polyCoeff [0, 1, 12, 64, 196, 364, 364] m +
      c2 * polyCoeff [0, 0, 1, 6, 11, -4, -39] m +
      c3 * polyCoeff [0, 0, 0, 1, 0, -6, 0] m +
      c4 * polyCoeff [0, 0, 0, 0, 1, -6, 13] m := by
  have heven : ((2 * m) % 2 == 0) = true := by
    have : (2 * m) % 2 = 0 := by omega
    simp [this]
  have hdiv : (2 * m) / 2 = m := by omega
  unfold weightA36
  rw [heven]
  simp only [↓reduceIte, hdiv, W_D36, polyCoeff_evalLinear5]
  rw [wd36Basis_b7_0 m hm, wd36Basis_b7_1 m hm, wd36Basis_b7_2 m hm,
      wd36Basis_b7_3 m hm, wd36Basis_b7_4 m hm]

private theorem weightB36Scaled_unfold (c0 c1 c2 c3 c4 : Int) (m : Nat) (hm : m < 7) :
    weightB36Scaled c0 c1 c2 c3 c4 (2 * m) =
      c2 * polyCoeff [0, 0, 0, 0, 0, 4096, 0] m +
      c3 * polyCoeff [0, 0, 0, -64, 0, 384, 0] m +
      c4 * polyCoeff [0, 1, 0, -8, 0, 28, 0] m := by
  have heven : ((2 * m) % 2 == 0) = true := by
    have : (2 * m) % 2 = 0 := by omega
    simp [this]
  have hdiv : (2 * m) / 2 = m := by omega
  unfold weightB36Scaled
  rw [heven]
  simp only [↓reduceIte, hdiv, W_S36_scaled, polyCoeff_evalLinear5]
  rw [ws36BasisScaled_b7_high 0 (by omega) m hm,
      ws36BasisScaled_b7_high 1 (by omega) m hm,
      ws36BasisScaled_b7_2 m hm,
      ws36BasisScaled_b7_3 m hm,
      ws36BasisScaled_b7_4 m hm]
  simp only [polyCoeff_nil, Int.mul_zero, Int.zero_add]

theorem coeffA36_0_eq (c0 c1 c2 c3 c4 : Int) :
    weightA36 c0 c1 c2 c3 c4 0 = c0 := by
  rw [show (0 : Nat) = 2 * 0 from rfl, weightA36_unfold _ _ _ _ _ 0 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA36_2_eq (c0 c1 c2 c3 c4 : Int) :
    weightA36 c0 c1 c2 c3 c4 2 = 18 * c0 + c1 := by
  rw [show (2 : Nat) = 2 * 1 from rfl, weightA36_unfold _ _ _ _ _ 1 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA36_4_eq (c0 c1 c2 c3 c4 : Int) :
    weightA36 c0 c1 c2 c3 c4 4 = 153 * c0 + 12 * c1 + c2 := by
  rw [show (4 : Nat) = 2 * 2 from rfl, weightA36_unfold _ _ _ _ _ 2 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA36_6_eq (c0 c1 c2 c3 c4 : Int) :
    weightA36 c0 c1 c2 c3 c4 6 = 816 * c0 + 64 * c1 + 6 * c2 + c3 := by
  rw [show (6 : Nat) = 2 * 3 from rfl, weightA36_unfold _ _ _ _ _ 3 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA36_8_eq (c0 c1 c2 c3 c4 : Int) :
    weightA36 c0 c1 c2 c3 c4 8 = 3060 * c0 + 196 * c1 + 11 * c2 + c4 := by
  rw [show (8 : Nat) = 2 * 4 from rfl, weightA36_unfold _ _ _ _ _ 4 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA36_10_eq (c0 c1 c2 c3 c4 : Int) :
    weightA36 c0 c1 c2 c3 c4 10 = 8568 * c0 + 364 * c1 - 4 * c2 - 6 * c3 - 6 * c4 := by
  rw [show (10 : Nat) = 2 * 5 from rfl, weightA36_unfold _ _ _ _ _ 5 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA36_12_eq (c0 c1 c2 c3 c4 : Int) :
    weightA36 c0 c1 c2 c3 c4 12 = 18564 * c0 + 364 * c1 - 39 * c2 + 13 * c4 := by
  rw [show (12 : Nat) = 2 * 6 from rfl, weightA36_unfold _ _ _ _ _ 6 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffB36Scaled_0_eq (c0 c1 c2 c3 c4 : Int) :
    weightB36Scaled c0 c1 c2 c3 c4 0 = 0 := by
  rw [show (0 : Nat) = 2 * 0 from rfl, weightB36Scaled_unfold _ _ _ _ _ 0 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffB36Scaled_2_eq (c0 c1 c2 c3 c4 : Int) :
    weightB36Scaled c0 c1 c2 c3 c4 2 = c4 := by
  rw [show (2 : Nat) = 2 * 1 from rfl, weightB36Scaled_unfold _ _ _ _ _ 1 (by omega)]
  dsimp [polyCoeff]; omega

private theorem polyCoeff_mul_one_sub_u2_36 (q : Poly)
    (hq : ∀ k : Nat, polyCoeff q (2 * k + 1) = 0) (k : Nat) :
    polyCoeff (polyMul [1, 0, -1] q) (2 * k + 1) = 0 := by
  have hmul : polyMul [1, 0, -1] q =
      polyAdd (polyScale 1 q) (0 :: polyAdd (polyScale 0 q) (0 :: polyAdd (polyScale (-1) q) [0])) := rfl
  have hcons : ∀ (a : Int) (p : Poly) (m : Nat), polyCoeff (a :: p) (m + 1) = polyCoeff p m := fun _ _ _ => rfl
  rw [hmul, polyCoeff_add, polyCoeff_scale, hq k, hcons, polyCoeff_add, polyCoeff_scale]
  cases k with
  | zero =>
    dsimp only [Nat.mul_zero, polyCoeff]
    omega
  | succ k =>
    have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hidx, hcons, polyCoeff_add, polyCoeff_scale, hq k, hcons, polyCoeff_nil]
    omega

private theorem polyCoeff_pow_one_sub_u2_odd_36 (e k : Nat) :
    polyCoeff (polyPow [1, 0, -1] e) (2 * k + 1) = 0 := by
  induction e generalizing k with
  | zero =>
    cases k <;> rfl
  | succ e ih =>
    exact polyCoeff_mul_one_sub_u2_36 (polyPow [1, 0, -1] e) ih k

theorem ws36BasisScaled_even_coeff_zero (j : Nat) (hj : j ≤ 4) (k : Nat) :
    polyCoeff (ws36BasisScaled j) (2 * k) = 0 := by
  unfold ws36BasisScaled
  rw [polyCoeff_scale, polyCoeff_shift]
  split
  · simp
  · next hge =>
    have hodd : 2 * k - (9 - 2 * j) = 2 * (k - (5 - j)) + 1 := by omega
    rw [hodd, polyCoeff_pow_one_sub_u2_odd_36]
    simp

/-- For EVERY integer vector `(c0..c4)` and EVERY `k : Nat`, the `4k` shadow
    coefficient of a Type I `[36, 18]` code vanishes identically (all shadow weights `≡ 2 mod 4`). -/
theorem shadow36_mod4_eq_2 (c0 c1 c2 c3 c4 : Int) (k : Nat) :
    weightB36Scaled c0 c1 c2 c3 c4 (4 * k) = 0 := by
  have heven : ((4 * k) % 2 == 0) = true := by
    have : (4 * k) % 2 = 0 := by omega
    simp [this]
  have hdiv : (4 * k) / 2 = 2 * k := by omega
  unfold weightB36Scaled
  rw [heven]
  simp only [↓reduceIte, hdiv, W_S36_scaled, polyCoeff_evalLinear5]
  rw [ws36BasisScaled_even_coeff_zero 0 (by omega),
      ws36BasisScaled_even_coeff_zero 1 (by omega),
      ws36BasisScaled_even_coeff_zero 2 (by omega),
      ws36BasisScaled_even_coeff_zero 3 (by omega),
      ws36BasisScaled_even_coeff_zero 4 (by omega)]
  omega

/-- Type I `[36, 18, 8]` shadow dichotomy:
    Whenever `A_0 = 1`, `A_2 = A_4 = A_6 = 0`, and `B_0 = 0`, we have `64 * B_2 = A_8 - 225`.
    Hence if `B_2 = 0 ∨ B_2 = 1`, then `(A_8, A_10, A_12)` is either `(225, 2016, 9555)`
    or `(289, 1632, 10387)`. -/
theorem gleason_36_18_8_shadow_dichotomy
    (c0 c1 c2 c3 c4 : Int)
    (B0 B2 : Int)
    (hA0 : weightA36 c0 c1 c2 c3 c4 0 = 1)
    (hA2 : weightA36 c0 c1 c2 c3 c4 2 = 0)
    (hA4 : weightA36 c0 c1 c2 c3 c4 4 = 0)
    (hA6 : weightA36 c0 c1 c2 c3 c4 6 = 0)
    (hB0_eq : (2 : Int) ^ 6 * B0 = weightB36Scaled c0 c1 c2 c3 c4 0)
    (hB2_eq : (2 : Int) ^ 6 * B2 = weightB36Scaled c0 c1 c2 c3 c4 2)
    (hB0 : B0 = 0) :
    64 * B2 = weightA36 c0 c1 c2 c3 c4 8 - 225 ∧
    ((B2 = 0 ∨ B2 = 1) →
      (weightA36 c0 c1 c2 c3 c4 8 = 225 ∧
       weightA36 c0 c1 c2 c3 c4 10 = 2016 ∧
       weightA36 c0 c1 c2 c3 c4 12 = 9555) ∨
      (weightA36 c0 c1 c2 c3 c4 8 = 289 ∧
       weightA36 c0 c1 c2 c3 c4 10 = 1632 ∧
       weightA36 c0 c1 c2 c3 c4 12 = 10387)) := by
  have _ := hB0
  have _ := hB0_eq
  rw [coeffA36_0_eq] at hA0
  rw [coeffA36_2_eq] at hA2
  rw [coeffA36_4_eq] at hA4
  rw [coeffA36_6_eq] at hA6
  rw [coeffB36Scaled_0_eq] at hB0_eq
  rw [coeffB36Scaled_2_eq] at hB2_eq
  rw [coeffA36_8_eq, coeffA36_10_eq, coeffA36_12_eq]
  constructor
  · omega
  · intro hB2
    rcases hB2 with h0 | h1
    · left; refine ⟨by omega, by omega, by omega⟩
    · right; refine ⟨by omega, by omega, by omega⟩

/-! ## Section 3: Binary Mask Operations for `[16, 8, 4]` and `[8, 4, 4]` Codes -/

/-- Exact 4-bit popcount lookup on `0..15`. -/
def popcount4 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4
  | _ => 0

/-- Exact 8-bit popcount via two 4-bit nibbles. -/
def popcount8 (x : Nat) : Nat :=
  popcount4 (x % 16) + popcount4 ((x / 16) % 16)

/-- Exact 16-bit popcount via two 8-bit bytes. -/
def popcount16 (x : Nat) : Nat :=
  popcount8 (x % 256) + popcount8 ((x / 256) % 256)

/-- Power of 2 lookup for indices `0..15`. -/
def pow2_16 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048
  | 12 => 4096 | 13 => 8192 | 14 => 16384 | 15 => 32768
  | _ => 0

/-- Bit value `0` or `1` at position `i < 16` in `x`. -/
def bitAt16 (x : Nat) (i : Nat) : Nat :=
  (x / pow2_16 i) % 2

/-- Number of fixed-point bits (`f1`, `f2`) set in 16-bit codeword `c`. -/
def popcountFix2 (c : Nat) (f1 f2 : Fin 16) : Nat :=
  bitAt16 c f1.val + bitAt16 c f2.val

/-- Number of cycle bits set in 16-bit codeword `c` outside `{f1, f2}`. -/
def popcountCyc2 (c : Nat) (f1 f2 : Fin 16) : Nat :=
  popcount16 c - popcountFix2 c f1 f2

/-- Order-5 lifted Hamming weight in `F_2^72` (`72 = 5 * 14 + 2`). -/
def lifted5Weight (c : Nat) (f1 f2 : Fin 16) : Nat :=
  5 * popcountCyc2 c f1 f2 + popcountFix2 c f1 f2

/-- Encode an 8-bit message `m : Fin 256` against 8 generator masks `gens : Fin 8 → Nat`. -/
def encode8 (gens : Fin 8 → Nat) (m : Fin 256) : Nat :=
  (if (m.val / 1) % 2 == 1 then gens 0 else 0) ^^^
  (if (m.val / 2) % 2 == 1 then gens 1 else 0) ^^^
  (if (m.val / 4) % 2 == 1 then gens 2 else 0) ^^^
  (if (m.val / 8) % 2 == 1 then gens 3 else 0) ^^^
  (if (m.val / 16) % 2 == 1 then gens 4 else 0) ^^^
  (if (m.val / 32) % 2 == 1 then gens 5 else 0) ^^^
  (if (m.val / 64) % 2 == 1 then gens 6 else 0) ^^^
  (if (m.val / 128) % 2 == 1 then gens 7 else 0)

/-- Encode a 4-bit message `m : Fin 16` against 4 generator masks `gens : Fin 4 → Nat`. -/
def encode4 (gens : Fin 4 → Nat) (m : Fin 16) : Nat :=
  (if (m.val / 1) % 2 == 1 then gens 0 else 0) ^^^
  (if (m.val / 2) % 2 == 1 then gens 1 else 0) ^^^
  (if (m.val / 4) % 2 == 1 then gens 2 else 0) ^^^
  (if (m.val / 8) % 2 == 1 then gens 3 else 0)

/-! ### Explicit Generator Rows for `d16_plus`, `e8`, and `e8_sum_e8` -/

/-- Explicit 8 generator rows (`16`-bit masks) of the Type II `[16, 8, 4]` code `d_16^+`:
    pairwise overlapping 4-blocks `{0,1,2,3}, ..., {12,13,14,15}` plus half-weight glue
    `{0,2,4,6,8,10,12,14}`. -/
def d16PlusGens : Fin 8 → Nat
  | ⟨0, _⟩ => 15     -- {0,1,2,3}
  | ⟨1, _⟩ => 60     -- {2,3,4,5}
  | ⟨2, _⟩ => 240    -- {4,5,6,7}
  | ⟨3, _⟩ => 960    -- {6,7,8,9}
  | ⟨4, _⟩ => 3840   -- {8,9,10,11}
  | ⟨5, _⟩ => 15360  -- {10,11,12,13}
  | ⟨6, _⟩ => 61440  -- {12,13,14,15}
  | ⟨7, _⟩ => 21845  -- {0,2,4,6,8,10,12,14}

/-- Explicit 4 generator rows (`8`-bit masks) of extended Hamming `e8` (`[8, 4, 4]`). -/
def e8Gens : Fin 4 → Nat
  | ⟨0, _⟩ => 15   -- {0,1,2,3}
  | ⟨1, _⟩ => 51   -- {0,1,4,5}
  | ⟨2, _⟩ => 85   -- {0,2,4,6}
  | ⟨3, _⟩ => 255  -- {0,1,2,3,4,5,6,7}

/-- Explicit 8 generator rows (`16`-bit masks) of `e8 ⊕ e8` on `{0..7}` and `{8..15}`. -/
def e8SumE8Gens : Fin 8 → Nat
  | ⟨0, _⟩ => 15
  | ⟨1, _⟩ => 51
  | ⟨2, _⟩ => 85
  | ⟨3, _⟩ => 255
  | ⟨4, _⟩ => 3840   -- 15 * 256
  | ⟨5, _⟩ => 13056  -- 51 * 256
  | ⟨6, _⟩ => 21760  -- 85 * 256
  | ⟨7, _⟩ => 65280  -- 255 * 256

/-! ## Section 4: Type II Verification & Order-5 Obstructions on `d16_plus` and `e8_sum_e8` -/

private theorem forall_fin256_of_fin16 (P : Fin 256 → Prop)
    (h : ∀ hi lo : Fin 16, P ⟨16 * hi.val + lo.val, by omega⟩) :
    ∀ m : Fin 256, P m := by
  intro m
  have hm : (⟨16 * (m.val / 16) + m.val % 16, by omega⟩ : Fin 256) = m := by
    apply Fin.ext; dsimp; omega
  rw [← hm]
  exact h ⟨m.val / 16, Nat.div_lt_of_lt_mul (by omega : m.val < 16 * 16)⟩
          ⟨m.val % 16, Nat.mod_lt _ (by omega)⟩

private def xorTerm (g : Nat) (b : Bool) : Nat := if b then g else 0

private theorem xorTerm_xor (g : Nat) (a b : Bool) :
    xorTerm g (xor a b) = xorTerm g a ^^^ xorTerm g b := by
  cases a <;> cases b <;> simp [xorTerm, Nat.xor_zero, Nat.zero_xor, Nat.xor_self]

private theorem xor_four_nat (a b c d : Nat) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [Nat.xor_assoc, ← Nat.xor_assoc b c d, Nat.xor_comm b c, Nat.xor_assoc c b d, ← Nat.xor_assoc]

private theorem bit_eq_testBit (m : Fin 256) :
    (((m.val / 1) % 2 == 1) = m.val.testBit 0) ∧
    (((m.val / 2) % 2 == 1) = m.val.testBit 1) ∧
    (((m.val / 4) % 2 == 1) = m.val.testBit 2) ∧
    (((m.val / 8) % 2 == 1) = m.val.testBit 3) ∧
    (((m.val / 16) % 2 == 1) = m.val.testBit 4) ∧
    (((m.val / 32) % 2 == 1) = m.val.testBit 5) ∧
    (((m.val / 64) % 2 == 1) = m.val.testBit 6) ∧
    (((m.val / 128) % 2 == 1) = m.val.testBit 7) := by
  revert m
  refine forall_fin256_of_fin16 _ (by decide)

private theorem encode8_eq_xorTerms (gens : Fin 8 → Nat) (m : Fin 256) :
    encode8 gens m =
      xorTerm (gens 0) (m.val.testBit 0) ^^^
      xorTerm (gens 1) (m.val.testBit 1) ^^^
      xorTerm (gens 2) (m.val.testBit 2) ^^^
      xorTerm (gens 3) (m.val.testBit 3) ^^^
      xorTerm (gens 4) (m.val.testBit 4) ^^^
      xorTerm (gens 5) (m.val.testBit 5) ^^^
      xorTerm (gens 6) (m.val.testBit 6) ^^^
      xorTerm (gens 7) (m.val.testBit 7) := by
  unfold encode8 xorTerm
  rcases bit_eq_testBit m with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem xor8_interleave (u0 v0 u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 u6 v6 u7 v7 : Nat) :
    (((((((u0 ^^^ v0) ^^^ (u1 ^^^ v1)) ^^^ (u2 ^^^ v2)) ^^^ (u3 ^^^ v3)) ^^^
        (u4 ^^^ v4)) ^^^ (u5 ^^^ v5)) ^^^ (u6 ^^^ v6)) ^^^ (u7 ^^^ v7) =
      (((((((u0 ^^^ u1) ^^^ u2) ^^^ u3) ^^^ u4) ^^^ u5) ^^^ u6) ^^^ u7) ^^^
      (((((((v0 ^^^ v1) ^^^ v2) ^^^ v3) ^^^ v4) ^^^ v5) ^^^ v6) ^^^ v7) := by
  have step : ∀ A B C D : Nat, ((A ^^^ B) ^^^ (C ^^^ D)) = ((A ^^^ C) ^^^ (B ^^^ D)) := xor_four_nat
  calc
    (((((((u0 ^^^ v0) ^^^ (u1 ^^^ v1)) ^^^ (u2 ^^^ v2)) ^^^ (u3 ^^^ v3)) ^^^
        (u4 ^^^ v4)) ^^^ (u5 ^^^ v5)) ^^^ (u6 ^^^ v6)) ^^^ (u7 ^^^ v7)
      = (((((((u0 ^^^ u1) ^^^ (v0 ^^^ v1)) ^^^ (u2 ^^^ v2)) ^^^ (u3 ^^^ v3)) ^^^
          (u4 ^^^ v4)) ^^^ (u5 ^^^ v5)) ^^^ (u6 ^^^ v6)) ^^^ (u7 ^^^ v7) := by
        rw [step u0 v0 u1 v1]
    _ = ((((((u0 ^^^ u1 ^^^ u2) ^^^ (v0 ^^^ v1 ^^^ v2)) ^^^ (u3 ^^^ v3)) ^^^
          (u4 ^^^ v4)) ^^^ (u5 ^^^ v5)) ^^^ (u6 ^^^ v6)) ^^^ (u7 ^^^ v7) := by
        rw [step (u0 ^^^ u1) (v0 ^^^ v1) u2 v2]
    _ = (((((u0 ^^^ u1 ^^^ u2 ^^^ u3) ^^^ (v0 ^^^ v1 ^^^ v2 ^^^ v3)) ^^^
          (u4 ^^^ v4)) ^^^ (u5 ^^^ v5)) ^^^ (u6 ^^^ v6)) ^^^ (u7 ^^^ v7) := by
        rw [step (u0 ^^^ u1 ^^^ u2) (v0 ^^^ v1 ^^^ v2) u3 v3]
    _ = ((((u0 ^^^ u1 ^^^ u2 ^^^ u3 ^^^ u4) ^^^ (v0 ^^^ v1 ^^^ v2 ^^^ v3 ^^^ v4)) ^^^
          (u5 ^^^ v5)) ^^^ (u6 ^^^ v6)) ^^^ (u7 ^^^ v7) := by
        rw [step (u0 ^^^ u1 ^^^ u2 ^^^ u3) (v0 ^^^ v1 ^^^ v2 ^^^ v3) u4 v4]
    _ = (((u0 ^^^ u1 ^^^ u2 ^^^ u3 ^^^ u4 ^^^ u5) ^^^ (v0 ^^^ v1 ^^^ v2 ^^^ v3 ^^^ v4 ^^^ v5)) ^^^
          (u6 ^^^ v6)) ^^^ (u7 ^^^ v7) := by
        rw [step (u0 ^^^ u1 ^^^ u2 ^^^ u3 ^^^ u4) (v0 ^^^ v1 ^^^ v2 ^^^ v3 ^^^ v4) u5 v5]
    _ = ((u0 ^^^ u1 ^^^ u2 ^^^ u3 ^^^ u4 ^^^ u5 ^^^ u6) ^^^
          (v0 ^^^ v1 ^^^ v2 ^^^ v3 ^^^ v4 ^^^ v5 ^^^ v6)) ^^^ (u7 ^^^ v7) := by
        rw [step (u0 ^^^ u1 ^^^ u2 ^^^ u3 ^^^ u4 ^^^ u5) (v0 ^^^ v1 ^^^ v2 ^^^ v3 ^^^ v4 ^^^ v5) u6 v6]
    _ = (u0 ^^^ u1 ^^^ u2 ^^^ u3 ^^^ u4 ^^^ u5 ^^^ u6 ^^^ u7) ^^^
        (v0 ^^^ v1 ^^^ v2 ^^^ v3 ^^^ v4 ^^^ v5 ^^^ v6 ^^^ v7) := by
        rw [step (u0 ^^^ u1 ^^^ u2 ^^^ u3 ^^^ u4 ^^^ u5 ^^^ u6)
                 (v0 ^^^ v1 ^^^ v2 ^^^ v3 ^^^ v4 ^^^ v5 ^^^ v6) u7 v7]

private theorem encode8_xor (gens : Fin 8 → Nat) (m1 m2 : Fin 256) :
    encode8 gens ⟨m1.val ^^^ m2.val, Nat.xor_lt_two_pow (by omega : m1.val < 2 ^ 8) (by omega : m2.val < 2 ^ 8)⟩ =
      encode8 gens m1 ^^^ encode8 gens m2 := by
  let mx : Fin 256 := ⟨m1.val ^^^ m2.val, Nat.xor_lt_two_pow (by omega : m1.val < 2 ^ 8) (by omega : m2.val < 2 ^ 8)⟩
  rw [encode8_eq_xorTerms gens mx, encode8_eq_xorTerms gens m1, encode8_eq_xorTerms gens m2]
  have hx : ∀ k : Nat, mx.val.testBit k = xor (m1.val.testBit k) (m2.val.testBit k) := by
    intro k; dsimp [mx]; exact Nat.testBit_xor m1.val m2.val k
  rw [hx 0, hx 1, hx 2, hx 3, hx 4, hx 5, hx 6, hx 7]
  rw [xorTerm_xor, xorTerm_xor, xorTerm_xor, xorTerm_xor,
      xorTerm_xor, xorTerm_xor, xorTerm_xor, xorTerm_xor]
  exact xor8_interleave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem nat_eq_of_xor_eq_zero {x y : Nat} (h : x ^^^ y = 0) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi : (x.testBit i ^^ y.testBit i) = false := by
    rw [← Nat.testBit_xor, h]
    simp
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

private theorem encode8_inj_of_nonzero_wt (gens : Fin 8 → Nat)
    (hnz : ∀ m : Fin 256, m.val ≠ 0 → 4 ≤ popcount16 (encode8 gens m)) :
    ∀ m1 m2 : Fin 256, m1 ≠ m2 → encode8 gens m1 ≠ encode8 gens m2 := by
  intro m1 m2 hne heq
  let mx : Fin 256 := ⟨m1.val ^^^ m2.val, Nat.xor_lt_two_pow (by omega : m1.val < 2 ^ 8) (by omega : m2.val < 2 ^ 8)⟩
  have hcode : encode8 gens mx = 0 := by
    rw [encode8_xor gens m1 m2, heq, Nat.xor_self]
  have hmx0 : mx.val = 0 := by
    by_cases hmx_zero : mx.val = 0
    · exact hmx_zero
    · exfalso
      have hwt := hnz mx hmx_zero
      rw [hcode] at hwt
      have hp0 : popcount16 0 = 0 := rfl
      omega
  have hxval : m1.val ^^^ m2.val = 0 := hmx0
  exact hne (Fin.ext (nat_eq_of_xor_eq_zero hxval))

/-- `d16_plus` is a genuine Type II `[16, 8, 4]` code:
    all generator pairs are orthogonal mod 2, all 256 codewords have `wt % 4 = 0`,
    every nonzero message has weight `>= 4`, and all 256 codewords are pairwise distinct. -/
theorem d16_plus_is_typeII :
    (∀ i j : Fin 8, popcount16 (d16PlusGens i &&& d16PlusGens j) % 2 = 0) ∧
    (∀ m : Fin 256, popcount16 (encode8 d16PlusGens m) % 4 = 0) ∧
    (∀ m : Fin 256, m.val ≠ 0 → 4 ≤ popcount16 (encode8 d16PlusGens m)) ∧
    (∀ m1 m2 : Fin 256, m1 ≠ m2 → encode8 d16PlusGens m1 ≠ encode8 d16PlusGens m2) := by
  have horth : ∀ i j : Fin 8, popcount16 (d16PlusGens i &&& d16PlusGens j) % 2 = 0 := by decide
  have hmod4 : ∀ m : Fin 256, popcount16 (encode8 d16PlusGens m) % 4 = 0 :=
    forall_fin256_of_fin16 _ (by decide)
  have hnz : ∀ m : Fin 256, m.val ≠ 0 → 4 ≤ popcount16 (encode8 d16PlusGens m) :=
    forall_fin256_of_fin16 _ (by decide)
  exact ⟨horth, hmod4, hnz, encode8_inj_of_nonzero_wt d16PlusGens hnz⟩

/-- `e8_sum_e8` is a genuine Type II `[16, 8, 4]` code with 256 distinct codewords. -/
theorem e8_sum_e8_is_typeII :
    (∀ i j : Fin 8, popcount16 (e8SumE8Gens i &&& e8SumE8Gens j) % 2 = 0) ∧
    (∀ m : Fin 256, popcount16 (encode8 e8SumE8Gens m) % 4 = 0) ∧
    (∀ m : Fin 256, m.val ≠ 0 → 4 ≤ popcount16 (encode8 e8SumE8Gens m)) ∧
    (∀ m1 m2 : Fin 256, m1 ≠ m2 → encode8 e8SumE8Gens m1 ≠ encode8 e8SumE8Gens m2) := by
  have horth : ∀ i j : Fin 8, popcount16 (e8SumE8Gens i &&& e8SumE8Gens j) % 2 = 0 := by decide
  have hmod4 : ∀ m : Fin 256, popcount16 (encode8 e8SumE8Gens m) % 4 = 0 :=
    forall_fin256_of_fin16 _ (by decide)
  have hnz : ∀ m : Fin 256, m.val ≠ 0 → 4 ≤ popcount16 (encode8 e8SumE8Gens m) :=
    forall_fin256_of_fin16 _ (by decide)
  exact ⟨horth, hmod4, hnz, encode8_inj_of_nonzero_wt e8SumE8Gens hnz⟩

private def d16Witness (f1 f2 : Fin 16) : Fin 256 :=
  let p1 := f1.val / 2
  let p2 := f2.val / 2
  let a := if p1 == p2 then (if p1 == 0 then 0 else p1 - 1) else p1
  let b := if p1 == p2 then (if p1 == 0 then 1 else p1) else p2
  ⟨(pow2_16 b - pow2_16 a) % 256, Nat.mod_lt _ (by omega)⟩

private theorem d16Witness_hits (f1 f2 : Fin 16) (hlt : f1 < f2) :
    (d16Witness f1 f2).val ≠ 0 ∧
    lifted5Weight (encode8 d16PlusGens (d16Witness f1 f2)) f1 f2 < 16 := by
  revert f1 f2 hlt
  decide

/-- Order-5 `d16_plus` obstruction:
    For EVERY pair of fixed points `f1 < f2` in `Fin 16`, there exists a nonzero codeword
    of `d16_plus` whose lifted Order-5 weight is `< 16` (`0` of `120` pairs survive). -/
theorem order5_d16_plus_obstruction :
    ∀ f1 f2 : Fin 16, f1 < f2 →
      ∃ m : Fin 256, m.val ≠ 0 ∧ lifted5Weight (encode8 d16PlusGens m) f1 f2 < 16 := by
  intro f1 f2 hlt
  exact ⟨d16Witness f1 f2, d16Witness_hits f1 f2 hlt⟩

-- Fast structural decomposition of `e8_sum_e8` codewords into `(lo, hi)` `e8` components:
private theorem e8SumE8_decompose (m : Fin 256) :
    encode8 e8SumE8Gens m =
      encode4 e8Gens ⟨m.val % 16, Nat.mod_lt _ (by omega)⟩ +
      256 * encode4 e8Gens ⟨m.val / 16, Nat.div_lt_of_lt_mul (by omega : m.val < 16 * 16)⟩ := by
  revert m
  refine forall_fin256_of_fin16 _ (by decide)

private theorem encode4_e8_lt_256 (k : Fin 16) : encode4 e8Gens k < 256 := by
  revert k; decide

private theorem encode4_e8_nonzero_wt (k : Fin 16) (hk : k.val ≠ 0) :
    4 ≤ popcount8 (encode4 e8Gens k) := by
  revert k hk; decide

private theorem encode4_e8_zero : encode4 e8Gens ⟨0, by omega⟩ = 0 := rfl

private theorem popcount16_split (lo hi : Nat) (hlo : lo < 256) (hhi : hi < 256) :
    popcount16 (lo + 256 * hi) = popcount8 lo + popcount8 hi := by
  unfold popcount16
  have hmod : (lo + 256 * hi) % 256 = lo := by omega
  have hdiv : ((lo + 256 * hi) / 256) % 256 = hi := by omega
  rw [hmod, hdiv]

private theorem e8SumE8_low_only (k : Fin 16) :
    encode8 e8SumE8Gens ⟨k.val, by omega⟩ = encode4 e8Gens k := by
  revert k; decide

private theorem e8SumE8_high_only (k : Fin 16) :
    encode8 e8SumE8Gens ⟨16 * k.val, by omega⟩ = 256 * encode4 e8Gens k := by
  revert k; decide

private theorem pow2_16_pos (i : Fin 16) : 0 < pow2_16 i.val := by
  revert i; decide

private theorem bitAt16_le_one (x : Nat) (i : Nat) : bitAt16 x i ≤ 1 := by
  unfold bitAt16
  exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))

private theorem bitAt16_lt_pow2_zero (lo : Nat) (hlo : lo < 256) (f : Fin 16) (hf : 8 ≤ f.val) :
    bitAt16 lo f.val = 0 := by
  have hpow : 256 ≤ pow2_16 f.val := by
    revert f hf; decide
  unfold bitAt16
  have hdiv : lo / pow2_16 f.val = 0 := Nat.div_eq_of_lt (by omega)
  simp [hdiv]

private theorem two_mul_factor_pow2 (f : Fin 16) (hf : f.val < 8) :
    256 = 2 * (128 / pow2_16 f.val) * pow2_16 f.val := by
  revert f hf; decide

private theorem bitAt16_256_mul_zero (hi : Nat) (f : Fin 16) (hf : f.val < 8) :
    bitAt16 (256 * hi) f.val = 0 := by
  have h256 := two_mul_factor_pow2 f hf
  have hpos := pow2_16_pos f
  unfold bitAt16
  have hmul : 256 * hi = (2 * ((128 / pow2_16 f.val) * hi)) * pow2_16 f.val := by
    calc
      256 * hi = (2 * (128 / pow2_16 f.val) * pow2_16 f.val) * hi := by rw [← h256]
      _ = (2 * ((128 / pow2_16 f.val) * hi)) * pow2_16 f.val := by
        rw [Nat.mul_assoc, Nat.mul_comm (pow2_16 f.val) hi, ← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [hmul, Nat.mul_div_cancel _ hpos, Nat.mul_mod_right]

private theorem e8_low_pair_hits (f1 f2 : Fin 16) (hlt : f1 < f2) (hf2 : f2.val < 8) :
    ∃ k : Fin 16, k.val ≠ 0 ∧ lifted5Weight (encode4 e8Gens k) f1 f2 < 16 := by
  revert f1 f2 hlt hf2; decide

private theorem e8_high_pair_hits (f1 f2 : Fin 16) (hlt : f1 < f2) (hf1 : 8 ≤ f1.val) :
    ∃ k : Fin 16, k.val ≠ 0 ∧ lifted5Weight (256 * encode4 e8Gens k) f1 f2 < 16 := by
  revert f1 f2 hlt hf1; decide

/-- Order-5 `e8 ⊕ e8` split-fixed-point theorem (`72 = 5 * 14 + 2`):
    For EVERY pair `f1 < f2` in `Fin 16`, `e8 ⊕ e8` has NO nonzero codeword with
    lifted Order-5 weight `< 16` IF AND ONLY IF `f1.val < 8 ∧ 8 ≤ f2.val`
    (the exact 64 split pairs out of 120). -/
theorem order5_e8_e8_split_iff :
    ∀ f1 f2 : Fin 16, f1 < f2 →
      ((∀ m : Fin 256, m.val ≠ 0 → 16 ≤ lifted5Weight (encode8 e8SumE8Gens m) f1 f2) ↔
       (f1.val < 8 ∧ 8 ≤ f2.val)) := by
  intro f1 f2 hlt
  constructor
  · intro hAll
    by_cases hsplit : f1.val < 8 ∧ 8 ≤ f2.val
    · exact hsplit
    · exfalso
      have hcases : f2.val < 8 ∨ 8 ≤ f1.val := by
        have hlt_val : f1.val < f2.val := hlt
        omega
      rcases hcases with hf2 | hf1
      · rcases e8_low_pair_hits f1 f2 hlt hf2 with ⟨k, hk_nz, hk_lt⟩
        have hmem := hAll ⟨k.val, by omega⟩ hk_nz
        rw [e8SumE8_low_only k] at hmem
        omega
      · rcases e8_high_pair_hits f1 f2 hlt hf1 with ⟨k, hk_nz, hk_lt⟩
        have hknz : (⟨16 * k.val, by omega⟩ : Fin 256).val ≠ 0 := by dsimp; omega
        have hmem := hAll ⟨16 * k.val, by omega⟩ hknz
        rw [e8SumE8_high_only k] at hmem
        omega
  · rintro ⟨hf1, hf2⟩ m hm_nz
    let kLo : Fin 16 := ⟨m.val % 16, Nat.mod_lt _ (by omega)⟩
    let kHi : Fin 16 := ⟨m.val / 16, Nat.div_lt_of_lt_mul (by omega : m.val < 16 * 16)⟩
    let lo := encode4 e8Gens kLo
    let hi := encode4 e8Gens kHi
    have hlo_lt : lo < 256 := encode4_e8_lt_256 kLo
    have hhi_lt : hi < 256 := encode4_e8_lt_256 kHi
    have hdecomp : encode8 e8SumE8Gens m = lo + 256 * hi := e8SumE8_decompose m
    rw [hdecomp]
    have hpop : popcount16 (lo + 256 * hi) = popcount8 lo + popcount8 hi :=
      popcount16_split lo hi hlo_lt hhi_lt
    by_cases hkLo : kLo.val = 0
    · have hkHi : kHi.val ≠ 0 := by
        intro hzero
        have hm0 : m.val = 0 := by
          have : m.val = 16 * kHi.val + kLo.val := by
            dsimp [kHi, kLo]; omega
          omega
        exact hm_nz hm0
      have hlo0 : lo = 0 := by
        have hkLo_eq : kLo = ⟨0, by omega⟩ := Fin.ext hkLo
        dsimp [lo]; rw [hkLo_eq]; exact encode4_e8_zero
      have hwt_hi : 4 ≤ popcount8 hi := encode4_e8_nonzero_wt kHi hkHi
      have hfix1 : bitAt16 (0 + 256 * hi) f1.val = 0 := by
        rw [Nat.zero_add]
        exact bitAt16_256_mul_zero hi f1 hf1
      have hfix2 : bitAt16 (0 + 256 * hi) f2.val ≤ 1 := bitAt16_le_one _ _
      unfold lifted5Weight popcountCyc2 popcountFix2
      rw [hpop, hlo0, hfix1]
      have hpop0 : popcount8 0 = 0 := rfl
      rw [hpop0]
      omega
    · by_cases hkHi : kHi.val = 0
      · have hhi0 : hi = 0 := by
          have hkHi_eq : kHi = ⟨0, by omega⟩ := Fin.ext hkHi
          dsimp [hi]; rw [hkHi_eq]; exact encode4_e8_zero
        have hwt_lo : 4 ≤ popcount8 lo := encode4_e8_nonzero_wt kLo hkLo
        have hfix1 : bitAt16 (lo + 256 * 0) f1.val ≤ 1 := bitAt16_le_one _ _
        have hfix2 : bitAt16 (lo + 256 * 0) f2.val = 0 := by
          rw [Nat.mul_zero, Nat.add_zero]
          exact bitAt16_lt_pow2_zero lo hlo_lt f2 hf2
        unfold lifted5Weight popcountCyc2 popcountFix2
        rw [hpop, hhi0, hfix2]
        have hpop0 : popcount8 0 = 0 := rfl
        rw [hpop0]
        omega
      · have hwt_lo : 4 ≤ popcount8 lo := encode4_e8_nonzero_wt kLo hkLo
        have hwt_hi : 4 ≤ popcount8 hi := encode4_e8_nonzero_wt kHi hkHi
        have hfix1 : bitAt16 (lo + 256 * hi) f1.val ≤ 1 := bitAt16_le_one _ _
        have hfix2 : bitAt16 (lo + 256 * hi) f2.val ≤ 1 := bitAt16_le_one _ _
        unfold lifted5Weight popcountCyc2 popcountFix2
        rw [hpop]
        omega

/-- Exact count of valid Order-5 `(f1, f2)` fixed-point pairs in `e8 ⊕ e8` (`64` split pairs)
    and `d16_plus` (`0` pairs) out of `120` ordered pairs `f1 < f2`. -/
theorem order5_survivor_counts :
    ((List.finRange 16).map fun f1 =>
      ((List.finRange 16).filter fun f2 =>
        decide (f1 < f2) && decide (f1.val < 8 ∧ 8 ≤ f2.val)).length).sum = 64 ∧
    ((List.finRange 16).map fun f1 =>
      ((List.finRange 16).filter fun f2 =>
        decide (f1 < f2)).length).sum = 120 := by
  decide

/-! ## Section 5: Order-17 Fixed-Point Dichotomy on Extended Hamming `e8` (`72 = 17 * 4 + 4`) -/

/-- Order-17 lifted Hamming weight in `F_2^72` of an 8-bit `e8` codeword `c`
    with respect to a 4-element fixed-point mask `fmask`:
    `17 * (wt(c) - wt(c &&& fmask)) + wt(c &&& fmask)`. -/
def lifted17Weight (c fmask : Nat) : Nat :=
  17 * (popcount8 c - popcount8 (c &&& fmask)) + popcount8 (c &&& fmask)

/-- Extended Hamming `e8` (`[8, 4, 4]`) is Type II with 14 weight-4 tetrads,
    while among the 70 weight-4 subsets of 8 coordinates, 56 are non-tetrads. -/
theorem e8_is_typeII_and_14_tetrads :
    (∀ i j : Fin 4, popcount8 (e8Gens i &&& e8Gens j) % 2 = 0) ∧
    (∀ m : Fin 16, popcount8 (encode4 e8Gens m) % 4 = 0) ∧
    (∀ m : Fin 16, m.val ≠ 0 → 4 ≤ popcount8 (encode4 e8Gens m)) ∧
    (∀ m1 m2 : Fin 16, m1 ≠ m2 → encode4 e8Gens m1 ≠ encode4 e8Gens m2) ∧
    ((List.finRange 16).filter fun m => popcount8 (encode4 e8Gens m) == 4).length = 14 ∧
    ((List.finRange 256).filter fun x => popcount8 x.val == 4).length = 70 ∧
    ((List.finRange 256).filter fun x =>
      popcount8 x.val == 4 &&
      !((List.finRange 16).any fun m => m.val != 0 && encode4 e8Gens m == x.val)).length = 56 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Order-17 fixed-point dichotomy on `e8`:
    For EVERY 8-bit mask `fmask < 256` with `popcount8 fmask == 4` (`70` masks):
    - EITHER `fmask` is one of the 14 weight-4 tetrads of `e8` (giving lifted Order-17 weight `4 < 16`),
    - OR for ALL 15 nonzero codewords `c` of `e8`, `lifted17Weight c fmask >= 20 >= 16`
      (`56` valid 4-fixed-point choices). -/
theorem order17_e8_fixed_point_dichotomy :
    ∀ fmask : Fin 256, popcount8 fmask.val = 4 →
      (∃ m : Fin 16, m.val ≠ 0 ∧ encode4 e8Gens m = fmask.val ∧
        lifted17Weight (encode4 e8Gens m) fmask.val = 4 ∧
        lifted17Weight (encode4 e8Gens m) fmask.val < 16) ∨
      ((∀ m : Fin 16, encode4 e8Gens m ≠ fmask.val) ∧
       (∀ m : Fin 16, m.val ≠ 0 → 20 ≤ lifted17Weight (encode4 e8Gens m) fmask.val) ∧
       (∀ m : Fin 16, m.val ≠ 0 → 16 ≤ lifted17Weight (encode4 e8Gens m) fmask.val)) := by
  refine forall_fin256_of_fin16 _ (by decide)

end Code72
