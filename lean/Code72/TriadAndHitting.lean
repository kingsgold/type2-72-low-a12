/-
  Code72/TriadAndHitting.lean

  Formalization in pure Lean 4 (v4.36.0, constructive kernel proofs, standard axioms only) of:
  1. Conway-Sloane Type I [72, 36] Gleason weight & shadow polynomial ring
     over Int (in u = (y/x)^2, with shadow scaled by 2^18 for exact Int arithmetic).
  2. Universal mod-4 divisibility of all shadow weights (B_{4k+2} = 0 for all k)
     and exact kernel-verified coefficient tables for A_0..A_16 and B_0..B_16.
  3. Non-existence of extremal Type I [72, 36, 16] (`typeI_72_36_16_impossible`)
     via 15*B_8 + 2*B_12 = -663, and shadow upper bound d(S) <= 12 when d(D) >= 12
     (`shadow_nonempty_and_le_12_of_d12`).
  4. Adjacent-Extremal Triad Law (`adjacent_extremal_triad_law`):
     91*A_2 + 13*A_6 + A_10 = 91, exact 9-element solution classification,
     and non-existence of any Type I [72, 36, 12] bridge between extremal neighbors.
  5. GF(2) Linear-Functional Hitting Obstructions:
     `triangle_blocks_k1_neighbor` (weight-12 triple blocking k=1 neighbor) and
     `fano_blocks_k2_neighbor` (weight-12 Fano-7 subspace blocking k=2 neighbor),
     both abstractly and instantiated on `BitVec 36` dot-product parity.
-/

namespace Code72

/-! ## Section 1: Exact Polynomial Arithmetic over `Int` (`List Int` in `u = t^2`) -/

abbrev Poly := List Int

def polyCoeff : Poly → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, m + 1 => polyCoeff p m

def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (s : Int) : Poly → Poly
  | [] => []
  | a :: p => (s * a) :: polyScale s p

def polyShift : Nat → Poly → Poly
  | 0, p => p
  | k + 1, p => 0 :: polyShift k p

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyPow (p : Poly) : Nat → Poly
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

theorem polyCoeff_nil (m : Nat) : polyCoeff [] m = 0 := by
  cases m <;> rfl

theorem polyCoeff_cons_succ (a : Int) (p : Poly) (m : Nat) :
    polyCoeff (a :: p) (m + 1) = polyCoeff p m := rfl

theorem polyCoeff_add (p q : Poly) (m : Nat) :
    polyCoeff (polyAdd p q) m = polyCoeff p m + polyCoeff q m := by
  induction p generalizing q m with
  | nil => simp [polyAdd, polyCoeff_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff_nil]
    | cons b q =>
      cases m with
      | zero => rfl
      | succ m => exact ih q m

theorem polyCoeff_scale (s : Int) (p : Poly) (m : Nat) :
    polyCoeff (polyScale s p) m = s * polyCoeff p m := by
  induction p generalizing m with
  | nil => simp [polyScale, polyCoeff_nil]
  | cons a p ih =>
    cases m with
    | zero => rfl
    | succ m => exact ih m

theorem polyCoeff_shift (k m : Nat) (p : Poly) :
    polyCoeff (polyShift k p) m = if m < k then 0 else polyCoeff p (m - k) := by
  induction k generalizing m with
  | zero => simp [polyShift]
  | succ k ih =>
    cases m with
    | zero => simp [polyShift, polyCoeff]
    | succ m =>
      have hstep : polyShift (k + 1) p = 0 :: polyShift k p := rfl
      rw [hstep, polyCoeff_cons_succ, ih m]
      by_cases hm : m < k
      · have hm1 : m + 1 < k + 1 := by omega
        simp [hm, hm1]
      · have hm1 : ¬ (m + 1 < k + 1) := by omega
        have hsub : m + 1 - (k + 1) = m - k := by omega
        simp [hm, hm1, hsub]

theorem polyCoeff_eq_polyCoeff_take (p : Poly) {n m : Nat} (hm : m < n) :
    polyCoeff p m = polyCoeff (p.take n) m := by
  induction p generalizing n m with
  | nil => simp [polyCoeff_nil]
  | cons a p ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => rfl
      | succ m =>
        dsimp only [List.take, polyCoeff]
        exact ih (by omega)

/-! ### Coefficient-Wise Polynomial Equivalence & Associativity / Power Laws -/

def PolyEq (p q : Poly) : Prop := ∀ m : Nat, polyCoeff p m = polyCoeff q m
def PolyEqBelow (n : Nat) (p q : Poly) : Prop := ∀ m : Nat, m < n → polyCoeff p m = polyCoeff q m

theorem polyEqBelow_of_polyEq {n : Nat} {p q : Poly} (h : PolyEq p q) : PolyEqBelow n p q :=
  fun m _ => h m

theorem polyEqBelow_mono {n1 n2 : Nat} {p q : Poly} (hle : n1 ≤ n2)
    (h : PolyEqBelow n2 p q) : PolyEqBelow n1 p q :=
  fun m hm => h m (by omega)

theorem polyScale_congr_below (n : Nat) (s : Int) {p1 p2 : Poly}
    (hp : PolyEqBelow n p1 p2) :
    PolyEqBelow n (polyScale s p1) (polyScale s p2) := by
  intro m hm
  rw [polyCoeff_scale, polyCoeff_scale, hp m hm]

theorem polyShift_congr_below (n k : Nat) {p1 p2 : Poly}
    (hp : PolyEqBelow n p1 p2) :
    PolyEqBelow n (polyShift k p1) (polyShift k p2) := by
  intro m hm
  rw [polyCoeff_shift, polyCoeff_shift]
  split
  · rfl
  · exact hp (m - k) (by omega)

private theorem polyMul_zero_left_below (n : Nat) (p q : Poly)
    (hp : ∀ m, m < n → polyCoeff p m = 0) :
    ∀ m, m < n → polyCoeff (polyMul p q) m = 0 := by
  induction n generalizing p with
  | zero => intro m hm; omega
  | succ n ih =>
    cases p with
    | nil => intro m _; simp [polyMul, polyCoeff_nil]
    | cons a p' =>
      have ha : a = 0 := hp 0 (by omega)
      have hp' : ∀ m, m < n → polyCoeff p' m = 0 := fun m hm => hp (m + 1) (by omega)
      intro m hm
      rw [polyMul, polyCoeff_add, polyCoeff_scale, ha]
      cases m with
      | zero => simp [polyCoeff]
      | succ m =>
        rw [polyCoeff_cons_succ, ih p' hp' m (by omega)]
        omega

theorem polyMul_congr_below (n : Nat) {p1 p2 q1 q2 : Poly}
    (hp : PolyEqBelow n p1 p2) (hq : PolyEqBelow n q1 q2) :
    PolyEqBelow n (polyMul p1 q1) (polyMul p2 q2) := by
  induction n generalizing p1 p2 q1 q2 with
  | zero => intro m hm; omega
  | succ n ih =>
    cases p1 with
    | nil =>
      have hp2 : ∀ m, m < n + 1 → polyCoeff p2 m = 0 := by
        intro m hm; rw [← hp m hm, polyCoeff_nil]
      intro m hm
      rw [polyMul, polyCoeff_nil, polyMul_zero_left_below (n + 1) p2 q2 hp2 m hm]
    | cons a p1' =>
      cases p2 with
      | nil =>
        have hp1 : ∀ m, m < n + 1 → polyCoeff (a :: p1') m = 0 := by
          intro m hm; rw [hp m hm, polyCoeff_nil]
        intro m hm
        rw [polyMul, polyCoeff_nil, polyMul_zero_left_below (n + 1) (a :: p1') q1 hp1 m hm]
      | cons b p2' =>
        have hab : a = b := hp 0 (by omega)
        have hp' : PolyEqBelow n p1' p2' := fun m hm => hp (m + 1) (by omega)
        have hq' : PolyEqBelow n q1 q2 := polyEqBelow_mono (by omega) hq
        intro m hm
        rw [polyMul, polyMul, polyCoeff_add, polyCoeff_add, polyCoeff_scale, polyCoeff_scale, hab]
        rw [hq m hm]
        cases m with
        | zero => rfl
        | succ m =>
          rw [polyCoeff_cons_succ, polyCoeff_cons_succ, ih hp' hq' m (by omega)]

theorem polyMul_congr {p1 p2 q1 q2 : Poly} (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) :
    PolyEq (polyMul p1 q1) (polyMul p2 q2) :=
  fun m => polyMul_congr_below (m + 1) (polyEqBelow_of_polyEq hp) (polyEqBelow_of_polyEq hq) m (by omega)

theorem polyMul_one_left (q : Poly) : PolyEq (polyMul [1] q) q := by
  intro m
  rw [polyMul, polyCoeff_add, polyCoeff_scale]
  cases m with
  | zero => simp [polyCoeff]
  | succ m =>
    rw [polyCoeff_cons_succ]
    simp [polyMul, polyCoeff_nil]

theorem polyMul_zero_cons_left (p q : Poly) : PolyEq (polyMul (0 :: p) q) (0 :: polyMul p q) := by
  intro m
  rw [polyMul, polyCoeff_add, polyCoeff_scale]
  omega

theorem polyMul_scale_left (s : Int) (p q : Poly) :
    PolyEq (polyMul (polyScale s p) q) (polyScale s (polyMul p q)) := by
  induction p with
  | nil => intro m; simp [polyScale, polyMul, polyCoeff_nil]
  | cons a p ih =>
    intro m
    rw [polyScale, polyMul, polyCoeff_add, polyCoeff_scale]
    rw [polyMul, polyCoeff_scale, polyCoeff_add, polyCoeff_scale]
    cases m with
    | zero =>
      dsimp only [polyCoeff]
      rw [Int.add_zero, Int.add_zero, Int.mul_assoc]
    | succ m =>
      rw [polyCoeff_cons_succ, polyCoeff_cons_succ, ih m, polyCoeff_scale, Int.mul_add, Int.mul_assoc]

theorem polyMul_add_left (p1 p2 q : Poly) :
    PolyEq (polyMul (polyAdd p1 p2) q) (polyAdd (polyMul p1 q) (polyMul p2 q)) := by
  induction p1 generalizing p2 with
  | nil =>
    intro m
    dsimp only [polyAdd]
    rw [polyMul, polyCoeff_add, polyCoeff_nil, Int.zero_add]
  | cons a p1 ih =>
    cases p2 with
    | nil =>
      intro m
      dsimp only [polyAdd]
      rw [polyMul, polyCoeff_add, polyCoeff_nil, Int.add_zero]
    | cons b p2 =>
      intro m
      dsimp only [polyAdd]
      rw [polyMul, polyMul, polyMul]
      simp only [polyCoeff_add, polyCoeff_scale]
      rw [Int.add_mul]
      cases m with
      | zero =>
        simp only [polyCoeff]
        omega
      | succ m =>
        rw [polyCoeff_cons_succ, polyCoeff_cons_succ, polyCoeff_cons_succ, ih p2 m, polyCoeff_add]
        omega

theorem polyMul_assoc (p q r : Poly) :
    PolyEq (polyMul (polyMul p q) r) (polyMul p (polyMul q r)) := by
  induction p with
  | nil => intro m; simp [polyMul, polyCoeff_nil]
  | cons a p ih =>
    intro m
    rw [polyMul, polyMul_add_left, polyCoeff_add, polyMul_scale_left, polyCoeff_scale]
    rw [polyMul_zero_cons_left]
    rw [polyMul, polyCoeff_add, polyCoeff_scale]
    cases m with
    | zero => simp [polyCoeff]
    | succ m =>
      rw [polyCoeff_cons_succ, polyCoeff_cons_succ, ih m]

theorem polyPow_add (p : Poly) (a b : Nat) :
    PolyEq (polyPow p (a + b)) (polyMul (polyPow p a) (polyPow p b)) := by
  induction a with
  | zero =>
    intro m
    rw [Nat.zero_add, polyPow]
    exact (polyMul_one_left (polyPow p b) m).symm
  | succ a ih =>
    intro m
    rw [Nat.succ_add, polyPow, polyPow]
    calc
      polyCoeff (polyMul p (polyPow p (a + b))) m
        = polyCoeff (polyMul p (polyMul (polyPow p a) (polyPow p b))) m :=
          polyMul_congr (fun _ => rfl) ih m
      _ = polyCoeff (polyMul (polyMul p (polyPow p a)) (polyPow p b)) m :=
          (polyMul_assoc p (polyPow p a) (polyPow p b) m).symm

/-! ## Section 2: Gleason Basis Polynomials `W_D` and Scaled Shadow `W_S` (scaled by `2^18`) -/

/-- `(1 + u)^k` where `u = (y/x)^2`. -/
def gleasonP (k : Nat) : Poly :=
  polyPow [1, 1] k

/-- `u^j * (1 - u)^(2j)` where `u = (y/x)^2`. -/
def gleasonQ (j : Nat) : Poly :=
  polyShift j (polyPow [1, -1] (2 * j))

/-- Conway-Sloane Type I `[72, 36]` weight enumerator basis polynomial `j` (0 <= j <= 9):
    `(1 + u)^(36 - 4j) * u^j * (1 - u)^(2j)`. -/
def wdBasis (j : Nat) : Poly :=
  polyMul (gleasonP (36 - 4 * j)) (gleasonQ j)

def wsSign (j : Nat) : Int :=
  if j % 2 == 0 then 1 else -1

/-- `2^18 * (-1)^j * 2^(36 - 6j) = (-1)^j * 2^(54 - 6j)`, exact `Int` for `j <= 9`. -/
def wsFactor (j : Nat) : Int :=
  wsSign j * ((2 : Int) ^ (54 - 6 * j))

/-- Conway-Sloane Type I `[72, 36]` shadow basis polynomial `j`, scaled by `2^18`:
    `(-1)^j * 2^(54 - 6j) * u^(18 - 2j) * (1 - u^2)^(2j)` in `u = t^2`. -/
def wsBasisScaled (j : Nat) : Poly :=
  polyScale (wsFactor j) (polyShift (18 - 2 * j) (polyPow [1, 0, -1] (2 * j)))

def evalLinear10 (basis : Nat → Poly) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) : Poly :=
  polyAdd (polyScale c0 (basis 0))
  (polyAdd (polyScale c1 (basis 1))
  (polyAdd (polyScale c2 (basis 2))
  (polyAdd (polyScale c3 (basis 3))
  (polyAdd (polyScale c4 (basis 4))
  (polyAdd (polyScale c5 (basis 5))
  (polyAdd (polyScale c6 (basis 6))
  (polyAdd (polyScale c7 (basis 7))
  (polyAdd (polyScale c8 (basis 8))
           (polyScale c9 (basis 9))))))))))

theorem polyCoeff_evalLinear10 (basis : Nat → Poly)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) (m : Nat) :
    polyCoeff (evalLinear10 basis c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) m =
      c0 * polyCoeff (basis 0) m + c1 * polyCoeff (basis 1) m +
      c2 * polyCoeff (basis 2) m + c3 * polyCoeff (basis 3) m +
      c4 * polyCoeff (basis 4) m + c5 * polyCoeff (basis 5) m +
      c6 * polyCoeff (basis 6) m + c7 * polyCoeff (basis 7) m +
      c8 * polyCoeff (basis 8) m + c9 * polyCoeff (basis 9) m := by
  simp only [evalLinear10, polyCoeff_add, polyCoeff_scale]
  omega

/-- Symbolic Type I `[72, 36]` weight enumerator `W_D(c_0..c_9)` as a polynomial in `u = t^2`. -/
def W_D (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) : Poly :=
  evalLinear10 wdBasis c0 c1 c2 c3 c4 c5 c6 c7 c8 c9

/-- Symbolic Type I `[72, 36]` shadow enumerator `2^18 * W_S(c_0..c_9)` in `u = t^2`. -/
def W_S_scaled (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) : Poly :=
  evalLinear10 wsBasisScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9

/-- Weight enumerator coefficient `A_w` of `x^(72-w) y^w` (zero for odd `w`). -/
def weightA (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) (w : Nat) : Int :=
  if w % 2 == 0 then polyCoeff (W_D c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) (w / 2) else 0

/-- Scaled shadow coefficient `2^18 * B_w` of `x^(72-w) y^w` (zero for odd `w`). -/
def weightBScaled (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) (w : Nat) : Int :=
  if w % 2 == 0 then polyCoeff (W_S_scaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) (w / 2) else 0

/-! ### Universal Mod-4 Divisibility of ALL Shadow Weights -/

private theorem polyCoeff_mul_one_sub_u2 (q : Poly)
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

private theorem polyCoeff_pow_one_sub_u2_odd (e k : Nat) :
    polyCoeff (polyPow [1, 0, -1] e) (2 * k + 1) = 0 := by
  induction e generalizing k with
  | zero =>
    cases k <;> rfl
  | succ e ih =>
    exact polyCoeff_mul_one_sub_u2 (polyPow [1, 0, -1] e) ih k

theorem wsBasisScaled_odd_coeff_zero (j : Nat) (hj : j ≤ 9) (k : Nat) :
    polyCoeff (wsBasisScaled j) (2 * k + 1) = 0 := by
  unfold wsBasisScaled
  rw [polyCoeff_scale, polyCoeff_shift]
  split
  · simp
  · next hge =>
    have heven : 2 * k + 1 - (18 - 2 * j) = 2 * (k - (9 - j)) + 1 := by omega
    rw [heven, polyCoeff_pow_one_sub_u2_odd]
    simp

/-- For EVERY integer vector `(c0..c9)` and EVERY `k : Nat`, the `t^(4k+2)` shadow
    coefficient vanishes identically (so every shadow weight is divisible by 4). -/
theorem shadow_mod4_divisible (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) (k : Nat) :
    weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (4 * k + 2) = 0 := by
  have heven : ((4 * k + 2) % 2 == 0) = true := by
    have : (4 * k + 2) % 2 = 0 := by omega
    simp [this]
  have hdiv : (4 * k + 2) / 2 = 2 * k + 1 := by omega
  unfold weightBScaled
  rw [heven]
  simp only [↓reduceIte, hdiv, W_S_scaled, polyCoeff_evalLinear10]
  rw [wsBasisScaled_odd_coeff_zero 0 (by omega),
      wsBasisScaled_odd_coeff_zero 1 (by omega),
      wsBasisScaled_odd_coeff_zero 2 (by omega),
      wsBasisScaled_odd_coeff_zero 3 (by omega),
      wsBasisScaled_odd_coeff_zero 4 (by omega),
      wsBasisScaled_odd_coeff_zero 5 (by omega),
      wsBasisScaled_odd_coeff_zero 6 (by omega),
      wsBasisScaled_odd_coeff_zero 7 (by omega),
      wsBasisScaled_odd_coeff_zero 8 (by omega),
      wsBasisScaled_odd_coeff_zero 9 (by omega)]
  omega

/-! ### Kernel-Verified Basis Truncations (`m < 9`, covering weights `0..16`) -/

private theorem mul_step_b9 {p q1 q2 a b c : Poly}
    (h1 : PolyEqBelow 9 p (polyMul q1 q2))
    (hq1 : PolyEqBelow 9 q1 a) (hq2 : PolyEqBelow 9 q2 b)
    (hprod : (polyMul a b).take 9 = c) : PolyEqBelow 9 p c := by
  intro m hm
  rw [h1 m hm, polyMul_congr_below 9 hq1 hq2 m hm, polyCoeff_eq_polyCoeff_take (polyMul a b) hm, hprod]

private theorem shift_step_b9 {p q a c : Poly} (j : Nat)
    (h1 : p = polyShift j q) (hq : PolyEqBelow 9 q a)
    (hres : (polyShift j a).take 9 = c) : PolyEqBelow 9 p c := by
  intro m hm
  rw [h1, polyShift_congr_below 9 j hq m hm, polyCoeff_eq_polyCoeff_take (polyShift j a) hm, hres]

private theorem scale_shift_step_b9 {p q a c : Poly} (s : Int) (j : Nat)
    (h1 : p = polyScale s (polyShift j q)) (hq : PolyEqBelow 9 q a)
    (hres : (polyScale s (polyShift j a)).take 9 = c) : PolyEqBelow 9 p c := by
  intro m hm
  rw [h1, polyScale_congr_below 9 s (polyShift_congr_below 9 j hq) m hm,
      polyCoeff_eq_polyCoeff_take (polyScale s (polyShift j a)) hm, hres]

-- Powers of (1 + u) below degree 9:
private theorem gleasonP_0_b9 : PolyEqBelow 9 (gleasonP 0) [1] := fun _ _ => rfl
private theorem gleasonP_4_b9 : PolyEqBelow 9 (gleasonP 4) [1, 4, 6, 4, 1] := by
  intro m hm; rw [polyCoeff_eq_polyCoeff_take (gleasonP 4) hm, show (gleasonP 4).take 9 = [1, 4, 6, 4, 1] from rfl]
private theorem gleasonP_8_b9 : PolyEqBelow 9 (gleasonP 8) [1, 8, 28, 56, 70, 56, 28, 8, 1] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 1] 4 4)) gleasonP_4_b9 gleasonP_4_b9 rfl
private theorem gleasonP_12_b9 : PolyEqBelow 9 (gleasonP 12) [1, 12, 66, 220, 495, 792, 924, 792, 495] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 1] 4 8)) gleasonP_4_b9 gleasonP_8_b9 rfl
private theorem gleasonP_16_b9 : PolyEqBelow 9 (gleasonP 16) [1, 16, 120, 560, 1820, 4368, 8008, 11440, 12870] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 1] 8 8)) gleasonP_8_b9 gleasonP_8_b9 rfl
private theorem gleasonP_20_b9 : PolyEqBelow 9 (gleasonP 20) [1, 20, 190, 1140, 4845, 15504, 38760, 77520, 125970] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 1] 4 16)) gleasonP_4_b9 gleasonP_16_b9 rfl
private theorem gleasonP_24_b9 : PolyEqBelow 9 (gleasonP 24) [1, 24, 276, 2024, 10626, 42504, 134596, 346104, 735471] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 1] 8 16)) gleasonP_8_b9 gleasonP_16_b9 rfl
private theorem gleasonP_28_b9 : PolyEqBelow 9 (gleasonP 28) [1, 28, 378, 3276, 20475, 98280, 376740, 1184040, 3108105] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 1] 12 16)) gleasonP_12_b9 gleasonP_16_b9 rfl
private theorem gleasonP_32_b9 : PolyEqBelow 9 (gleasonP 32)
    [1, 32, 496, 4960, 35960, 201376, 906192, 3365856, 10518300] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 1] 16 16)) gleasonP_16_b9 gleasonP_16_b9 rfl
private theorem gleasonP_36_b9 : PolyEqBelow 9 (gleasonP 36)
    [1, 36, 630, 7140, 58905, 376992, 1947792, 8347680, 30260340] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 1] 4 32)) gleasonP_4_b9 gleasonP_32_b9 rfl

-- Powers of (1 - u) below degree 9:
private theorem qPow_0_b9 : PolyEqBelow 9 (polyPow [1, -1] 0) [1] := fun _ _ => rfl
private theorem qPow_2_b9 : PolyEqBelow 9 (polyPow [1, -1] 2) [1, -2, 1] := by
  intro m hm; rw [polyCoeff_eq_polyCoeff_take (polyPow [1, -1] 2) hm, show (polyPow [1, -1] 2).take 9 = [1, -2, 1] from rfl]
private theorem qPow_4_b9 : PolyEqBelow 9 (polyPow [1, -1] 4) [1, -4, 6, -4, 1] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, -1] 2 2)) qPow_2_b9 qPow_2_b9 rfl
private theorem qPow_6_b9 : PolyEqBelow 9 (polyPow [1, -1] 6) [1, -6, 15, -20, 15, -6, 1] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, -1] 2 4)) qPow_2_b9 qPow_4_b9 rfl
private theorem qPow_8_b9 : PolyEqBelow 9 (polyPow [1, -1] 8) [1, -8, 28, -56, 70, -56, 28, -8, 1] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, -1] 4 4)) qPow_4_b9 qPow_4_b9 rfl
private theorem qPow_10_b9 : PolyEqBelow 9 (polyPow [1, -1] 10) [1, -10, 45, -120, 210, -252, 210, -120, 45] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, -1] 2 8)) qPow_2_b9 qPow_8_b9 rfl
private theorem qPow_12_b9 : PolyEqBelow 9 (polyPow [1, -1] 12) [1, -12, 66, -220, 495, -792, 924, -792, 495] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, -1] 4 8)) qPow_4_b9 qPow_8_b9 rfl
private theorem qPow_14_b9 : PolyEqBelow 9 (polyPow [1, -1] 14) [1, -14, 91, -364, 1001, -2002, 3003, -3432, 3003] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, -1] 2 12)) qPow_2_b9 qPow_12_b9 rfl
private theorem qPow_16_b9 : PolyEqBelow 9 (polyPow [1, -1] 16) [1, -16, 120, -560, 1820, -4368, 8008, -11440, 12870] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, -1] 8 8)) qPow_8_b9 qPow_8_b9 rfl
private theorem qPow_18_b9 : PolyEqBelow 9 (polyPow [1, -1] 18) [1, -18, 153, -816, 3060, -8568, 18564, -31824, 43758] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, -1] 2 16)) qPow_2_b9 qPow_16_b9 rfl

private theorem gleasonQ_0_b9 : PolyEqBelow 9 (gleasonQ 0) [1] :=
  shift_step_b9 0 rfl qPow_0_b9 rfl
private theorem gleasonQ_1_b9 : PolyEqBelow 9 (gleasonQ 1) [0, 1, -2, 1] :=
  shift_step_b9 1 rfl qPow_2_b9 rfl
private theorem gleasonQ_2_b9 : PolyEqBelow 9 (gleasonQ 2) [0, 0, 1, -4, 6, -4, 1] :=
  shift_step_b9 2 rfl qPow_4_b9 rfl
private theorem gleasonQ_3_b9 : PolyEqBelow 9 (gleasonQ 3) [0, 0, 0, 1, -6, 15, -20, 15, -6] :=
  shift_step_b9 3 rfl qPow_6_b9 rfl
private theorem gleasonQ_4_b9 : PolyEqBelow 9 (gleasonQ 4) [0, 0, 0, 0, 1, -8, 28, -56, 70] :=
  shift_step_b9 4 rfl qPow_8_b9 rfl
private theorem gleasonQ_5_b9 : PolyEqBelow 9 (gleasonQ 5) [0, 0, 0, 0, 0, 1, -10, 45, -120] :=
  shift_step_b9 5 rfl qPow_10_b9 rfl
private theorem gleasonQ_6_b9 : PolyEqBelow 9 (gleasonQ 6) [0, 0, 0, 0, 0, 0, 1, -12, 66] :=
  shift_step_b9 6 rfl qPow_12_b9 rfl
private theorem gleasonQ_7_b9 : PolyEqBelow 9 (gleasonQ 7) [0, 0, 0, 0, 0, 0, 0, 1, -14] :=
  shift_step_b9 7 rfl qPow_14_b9 rfl
private theorem gleasonQ_8_b9 : PolyEqBelow 9 (gleasonQ 8) [0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  shift_step_b9 8 rfl qPow_16_b9 rfl
private theorem gleasonQ_9_b9 : PolyEqBelow 9 (gleasonQ 9) [0, 0, 0, 0, 0, 0, 0, 0, 0] :=
  shift_step_b9 9 rfl qPow_18_b9 rfl

-- Type I W_D basis polynomials below degree 9:
private theorem wdBasis_b9_0 : PolyEqBelow 9 (wdBasis 0)
    [1, 36, 630, 7140, 58905, 376992, 1947792, 8347680, 30260340] :=
  mul_step_b9 (fun _ _ => rfl) gleasonP_36_b9 gleasonQ_0_b9 rfl
private theorem wdBasis_b9_1 : PolyEqBelow 9 (wdBasis 1)
    [0, 1, 30, 433, 4000, 26536, 134416, 539400, 1754848] :=
  mul_step_b9 (fun _ _ => rfl) gleasonP_32_b9 gleasonQ_1_b9 rfl
private theorem wdBasis_b9_2 : PolyEqBelow 9 (wdBasis 2)
    [0, 0, 1, 24, 272, 1928, 9528, 34552, 93744] :=
  mul_step_b9 (fun _ _ => rfl) gleasonP_28_b9 gleasonQ_2_b9 rfl
private theorem wdBasis_b9_3 : PolyEqBelow 9 (wdBasis 3)
    [0, 0, 0, 1, 18, 147, 708, 2157, 3942] :=
  mul_step_b9 (fun _ _ => rfl) gleasonP_24_b9 gleasonQ_3_b9 rfl
private theorem wdBasis_b9_4 : PolyEqBelow 9 (wdBasis 4)
    [0, 0, 0, 0, 1, 12, 58, 124, -5] :=
  mul_step_b9 (fun _ _ => rfl) gleasonP_20_b9 gleasonQ_4_b9 rfl
private theorem wdBasis_b9_5 : PolyEqBelow 9 (wdBasis 5)
    [0, 0, 0, 0, 0, 1, 6, 5, -40] :=
  mul_step_b9 (fun _ _ => rfl) gleasonP_16_b9 gleasonQ_5_b9 rfl
private theorem wdBasis_b9_6 : PolyEqBelow 9 (wdBasis 6)
    [0, 0, 0, 0, 0, 0, 1, 0, -12] :=
  mul_step_b9 (fun _ _ => rfl) gleasonP_12_b9 gleasonQ_6_b9 rfl
private theorem wdBasis_b9_7 : PolyEqBelow 9 (wdBasis 7)
    [0, 0, 0, 0, 0, 0, 0, 1, -6] :=
  mul_step_b9 (fun _ _ => rfl) gleasonP_8_b9 gleasonQ_7_b9 rfl
private theorem wdBasis_b9_8 : PolyEqBelow 9 (wdBasis 8)
    [0, 0, 0, 0, 0, 0, 0, 0, 1] :=
  mul_step_b9 (fun _ _ => rfl) gleasonP_4_b9 gleasonQ_8_b9 rfl
private theorem wdBasis_b9_9 : PolyEqBelow 9 (wdBasis 9)
    [0, 0, 0, 0, 0, 0, 0, 0, 0] :=
  mul_step_b9 (fun _ _ => rfl) gleasonP_0_b9 gleasonQ_9_b9 rfl

-- Powers of (1 - u^2) below degree 9 for scaled shadow W_S:
private theorem sPow_2_b9 : PolyEqBelow 9 (polyPow [1, 0, -1] 2) [1, 0, -2, 0, 1] := by
  intro m hm
  rw [polyCoeff_eq_polyCoeff_take (polyPow [1, 0, -1] 2) hm,
      show (polyPow [1, 0, -1] 2).take 9 = [1, 0, -2, 0, 1] from rfl]
private theorem sPow_4_b9 : PolyEqBelow 9 (polyPow [1, 0, -1] 4) [1, 0, -4, 0, 6, 0, -4, 0, 1] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 0, -1] 2 2)) sPow_2_b9 sPow_2_b9 rfl
private theorem sPow_8_b9 : PolyEqBelow 9 (polyPow [1, 0, -1] 8) [1, 0, -8, 0, 28, 0, -56, 0, 70] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 0, -1] 4 4)) sPow_4_b9 sPow_4_b9 rfl
private theorem sPow_10_b9 : PolyEqBelow 9 (polyPow [1, 0, -1] 10) [1, 0, -10, 0, 45, 0, -120, 0, 210] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 0, -1] 2 8)) sPow_2_b9 sPow_8_b9 rfl
private theorem sPow_12_b9 : PolyEqBelow 9 (polyPow [1, 0, -1] 12) [1, 0, -12, 0, 66, 0, -220, 0, 495] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 0, -1] 4 8)) sPow_4_b9 sPow_8_b9 rfl
private theorem sPow_14_b9 : PolyEqBelow 9 (polyPow [1, 0, -1] 14) [1, 0, -14, 0, 91, 0, -364, 0, 1001] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 0, -1] 2 12)) sPow_2_b9 sPow_12_b9 rfl
private theorem sPow_16_b9 : PolyEqBelow 9 (polyPow [1, 0, -1] 16) [1, 0, -16, 0, 120, 0, -560, 0, 1820] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 0, -1] 8 8)) sPow_8_b9 sPow_8_b9 rfl
private theorem sPow_18_b9 : PolyEqBelow 9 (polyPow [1, 0, -1] 18) [1, 0, -18, 0, 153, 0, -816, 0, 3060] :=
  mul_step_b9 (polyEqBelow_of_polyEq (polyPow_add [1, 0, -1] 2 16)) sPow_2_b9 sPow_16_b9 rfl

private theorem wsBasisScaled_b9_high (j : Nat) (hj : 9 ≤ 18 - 2 * j) :
    PolyEqBelow 9 (wsBasisScaled j) [] := by
  intro m hm
  unfold wsBasisScaled
  rw [polyCoeff_scale, polyCoeff_shift]
  have hlt : m < 18 - 2 * j := by omega
  simp [hlt, polyCoeff_nil]

private theorem wsBasisScaled_b9_5 : PolyEqBelow 9 (wsBasisScaled 5)
    [0, 0, 0, 0, 0, 0, 0, 0, -16777216] :=
  scale_shift_step_b9 (wsFactor 5) 8 rfl sPow_10_b9 rfl
private theorem wsBasisScaled_b9_6 : PolyEqBelow 9 (wsBasisScaled 6)
    [0, 0, 0, 0, 0, 0, 262144, 0, -3145728] :=
  scale_shift_step_b9 (wsFactor 6) 6 rfl sPow_12_b9 rfl
private theorem wsBasisScaled_b9_7 : PolyEqBelow 9 (wsBasisScaled 7)
    [0, 0, 0, 0, -4096, 0, 57344, 0, -372736] :=
  scale_shift_step_b9 (wsFactor 7) 4 rfl sPow_14_b9 rfl
private theorem wsBasisScaled_b9_8 : PolyEqBelow 9 (wsBasisScaled 8)
    [0, 0, 64, 0, -1024, 0, 7680, 0, -35840] :=
  scale_shift_step_b9 (wsFactor 8) 2 rfl sPow_16_b9 rfl
private theorem wsBasisScaled_b9_9 : PolyEqBelow 9 (wsBasisScaled 9)
    [-1, 0, 18, 0, -153, 0, 816, 0, -3060] :=
  scale_shift_step_b9 (wsFactor 9) 0 rfl sPow_18_b9 rfl

private theorem weightA_unfold (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) (m : Nat) (hm : m < 9) :
    weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (2 * m) =
      c0 * polyCoeff [1, 36, 630, 7140, 58905, 376992, 1947792, 8347680, 30260340] m +
      c1 * polyCoeff [0, 1, 30, 433, 4000, 26536, 134416, 539400, 1754848] m +
      c2 * polyCoeff [0, 0, 1, 24, 272, 1928, 9528, 34552, 93744] m +
      c3 * polyCoeff [0, 0, 0, 1, 18, 147, 708, 2157, 3942] m +
      c4 * polyCoeff [0, 0, 0, 0, 1, 12, 58, 124, -5] m +
      c5 * polyCoeff [0, 0, 0, 0, 0, 1, 6, 5, -40] m +
      c6 * polyCoeff [0, 0, 0, 0, 0, 0, 1, 0, -12] m +
      c7 * polyCoeff [0, 0, 0, 0, 0, 0, 0, 1, -6] m +
      c8 * polyCoeff [0, 0, 0, 0, 0, 0, 0, 0, 1] m +
      c9 * polyCoeff [0, 0, 0, 0, 0, 0, 0, 0, 0] m := by
  have heven : ((2 * m) % 2 == 0) = true := by
    have : (2 * m) % 2 = 0 := by omega
    simp [this]
  have hdiv : (2 * m) / 2 = m := by omega
  unfold weightA
  rw [heven]
  simp only [↓reduceIte, hdiv, W_D, polyCoeff_evalLinear10]
  rw [wdBasis_b9_0 m hm, wdBasis_b9_1 m hm, wdBasis_b9_2 m hm, wdBasis_b9_3 m hm,
      wdBasis_b9_4 m hm, wdBasis_b9_5 m hm, wdBasis_b9_6 m hm, wdBasis_b9_7 m hm,
      wdBasis_b9_8 m hm, wdBasis_b9_9 m hm]

private theorem weightBScaled_unfold (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) (k : Nat) (hk : 2 * k < 9) :
    weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (4 * k) =
      c5 * polyCoeff [0, 0, 0, 0, 0, 0, 0, 0, -16777216] (2 * k) +
      c6 * polyCoeff [0, 0, 0, 0, 0, 0, 262144, 0, -3145728] (2 * k) +
      c7 * polyCoeff [0, 0, 0, 0, -4096, 0, 57344, 0, -372736] (2 * k) +
      c8 * polyCoeff [0, 0, 64, 0, -1024, 0, 7680, 0, -35840] (2 * k) +
      c9 * polyCoeff [-1, 0, 18, 0, -153, 0, 816, 0, -3060] (2 * k) := by
  have heven : ((4 * k) % 2 == 0) = true := by
    have : (4 * k) % 2 = 0 := by omega
    simp [this]
  have hdiv : (4 * k) / 2 = 2 * k := by omega
  unfold weightBScaled
  rw [heven]
  simp only [↓reduceIte, hdiv, W_S_scaled, polyCoeff_evalLinear10]
  rw [wsBasisScaled_b9_high 0 (by omega) (2 * k) hk,
      wsBasisScaled_b9_high 1 (by omega) (2 * k) hk,
      wsBasisScaled_b9_high 2 (by omega) (2 * k) hk,
      wsBasisScaled_b9_high 3 (by omega) (2 * k) hk,
      wsBasisScaled_b9_high 4 (by omega) (2 * k) hk,
      wsBasisScaled_b9_5 (2 * k) hk,
      wsBasisScaled_b9_6 (2 * k) hk,
      wsBasisScaled_b9_7 (2 * k) hk,
      wsBasisScaled_b9_8 (2 * k) hk,
      wsBasisScaled_b9_9 (2 * k) hk]
  simp only [polyCoeff_nil, Int.mul_zero, Int.zero_add]

/-! ### Exact Coefficient Expressions for `A_0..A_16` and `B_0..B_16` -/

theorem coeffA_0_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0 = c0 := by
  rw [show (0 : Nat) = 2 * 0 from rfl, weightA_unfold _ _ _ _ _ _ _ _ _ _ 0 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA_2_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2 = 36 * c0 + c1 := by
  rw [show (2 : Nat) = 2 * 1 from rfl, weightA_unfold _ _ _ _ _ _ _ _ _ _ 1 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA_4_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4 = 630 * c0 + 30 * c1 + c2 := by
  rw [show (4 : Nat) = 2 * 2 from rfl, weightA_unfold _ _ _ _ _ _ _ _ _ _ 2 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA_6_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6 = 7140 * c0 + 433 * c1 + 24 * c2 + c3 := by
  rw [show (6 : Nat) = 2 * 3 from rfl, weightA_unfold _ _ _ _ _ _ _ _ _ _ 3 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA_8_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8 =
      58905 * c0 + 4000 * c1 + 272 * c2 + 18 * c3 + c4 := by
  rw [show (8 : Nat) = 2 * 4 from rfl, weightA_unfold _ _ _ _ _ _ _ _ _ _ 4 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA_10_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 10 =
      376992 * c0 + 26536 * c1 + 1928 * c2 + 147 * c3 + 12 * c4 + c5 := by
  rw [show (10 : Nat) = 2 * 5 from rfl, weightA_unfold _ _ _ _ _ _ _ _ _ _ 5 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA_12_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12 =
      1947792 * c0 + 134416 * c1 + 9528 * c2 + 708 * c3 + 58 * c4 + 6 * c5 + c6 := by
  rw [show (12 : Nat) = 2 * 6 from rfl, weightA_unfold _ _ _ _ _ _ _ _ _ _ 6 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA_14_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 14 =
      8347680 * c0 + 539400 * c1 + 34552 * c2 + 2157 * c3 + 124 * c4 + 5 * c5 + c7 := by
  rw [show (14 : Nat) = 2 * 7 from rfl, weightA_unfold _ _ _ _ _ _ _ _ _ _ 7 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffA_16_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 16 =
      30260340 * c0 + 1754848 * c1 + 93744 * c2 + 3942 * c3 -
      5 * c4 - 40 * c5 - 12 * c6 - 6 * c7 + c8 := by
  rw [show (16 : Nat) = 2 * 8 from rfl, weightA_unfold _ _ _ _ _ _ _ _ _ _ 8 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffBScaled_0_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0 = -c9 := by
  rw [show (0 : Nat) = 4 * 0 from rfl, weightBScaled_unfold _ _ _ _ _ _ _ _ _ _ 0 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffBScaled_4_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4 = 64 * c8 + 18 * c9 := by
  rw [show (4 : Nat) = 4 * 1 from rfl, weightBScaled_unfold _ _ _ _ _ _ _ _ _ _ 1 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffBScaled_8_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8 = -4096 * c7 - 1024 * c8 - 153 * c9 := by
  rw [show (8 : Nat) = 4 * 2 from rfl, weightBScaled_unfold _ _ _ _ _ _ _ _ _ _ 2 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffBScaled_12_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12 =
      262144 * c6 + 57344 * c7 + 7680 * c8 + 816 * c9 := by
  rw [show (12 : Nat) = 4 * 3 from rfl, weightBScaled_unfold _ _ _ _ _ _ _ _ _ _ 3 (by omega)]
  dsimp [polyCoeff]; omega

theorem coeffBScaled_16_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int) :
    weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 16 =
      -16777216 * c5 - 3145728 * c6 - 372736 * c7 - 35840 * c8 - 3060 * c9 := by
  rw [show (16 : Nat) = 4 * 4 from rfl, weightBScaled_unfold _ _ _ _ _ _ _ _ _ _ 4 (by omega)]
  dsimp [polyCoeff]; omega

/-! ## Section 3: Non-Existence of Type I `[72, 36, 16]` & Shadow Conservation Law -/

/-- Exact shadow conservation law: whenever `B_0 = 0`, `104*B_4 + 14*B_8 + B_12 = c_6`. -/
theorem shadow_conservation_c6
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int)
    (B0 B4 B8 B12 : Int)
    (hB0_eq : (2 : Int) ^ 18 * B0 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0)
    (hB4_eq : (2 : Int) ^ 18 * B4 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4)
    (hB8_eq : (2 : Int) ^ 18 * B8 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8)
    (hB12_eq : (2 : Int) ^ 18 * B12 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12)
    (hB0 : B0 = 0) :
    104 * B4 + 14 * B8 + B12 = c6 := by
  rw [coeffBScaled_0_eq] at hB0_eq
  rw [coeffBScaled_4_eq] at hB4_eq
  rw [coeffBScaled_8_eq] at hB8_eq
  rw [coeffBScaled_12_eq] at hB12_eq
  omega

/-- If `A_0 = 1`, `A_2 = ... = A_10 = 0`, `A_12 >= 0`, `B_0 = 0`, and `B_4, B_8, B_12 >= 0`,
    then `104*B_4 + 14*B_8 + B_12 = 546 + A_12 >= 546`, forcing `B_4 + B_8 + B_12 > 0` (`d(S) <= 12`). -/
theorem shadow_nonempty_and_le_12_of_d12
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int)
    (B0 B4 B8 B12 : Int)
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
    (hB4_nonneg : 0 ≤ B4)
    (hB8_nonneg : 0 ≤ B8)
    (hB12_nonneg : 0 ≤ B12) :
    (104 * B4 + 14 * B8 + B12 = 546 + weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12) ∧
    (546 ≤ 104 * B4 + 14 * B8 + B12) ∧
    (0 < B4 + B8 + B12) := by
  have _ := hB4_nonneg
  have hcons := shadow_conservation_c6 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 B0 B4 B8 B12
    hB0_eq hB4_eq hB8_eq hB12_eq hB0
  rw [coeffA_0_eq] at hA0
  rw [coeffA_2_eq] at hA2
  rw [coeffA_4_eq] at hA4
  rw [coeffA_6_eq] at hA6
  rw [coeffA_8_eq] at hA8
  rw [coeffA_10_eq] at hA10
  rw [coeffA_12_eq] at hA12_nonneg ⊢
  omega

/-- Exact identity for a putative Type I `[72, 36, 16]` code (`A_0 = 1, A_2..A_14 = 0, B_0 = 0`):
    `15 * B_8 + 2 * B_12 = -663`. -/
theorem typeI_72_36_16_shadow_identity
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int)
    (B0 B8 B12 : Int)
    (hA0 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0 = 1)
    (hA2 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2 = 0)
    (hA4 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4 = 0)
    (hA6 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6 = 0)
    (hA8 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8 = 0)
    (hA10 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 10 = 0)
    (hA12 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12 = 0)
    (hA14 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 14 = 0)
    (hB0_eq : (2 : Int) ^ 18 * B0 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0)
    (hB8_eq : (2 : Int) ^ 18 * B8 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8)
    (hB12_eq : (2 : Int) ^ 18 * B12 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12)
    (hB0 : B0 = 0) :
    15 * B8 + 2 * B12 = -663 := by
  rw [coeffA_0_eq] at hA0
  rw [coeffA_2_eq] at hA2
  rw [coeffA_4_eq] at hA4
  rw [coeffA_6_eq] at hA6
  rw [coeffA_8_eq] at hA8
  rw [coeffA_10_eq] at hA10
  rw [coeffA_12_eq] at hA12
  rw [coeffA_14_eq] at hA14
  rw [coeffBScaled_0_eq] at hB0_eq
  rw [coeffBScaled_8_eq] at hB8_eq
  rw [coeffBScaled_12_eq] at hB12_eq
  omega

/-- Non-existence of any Type I `[72, 36, 16]` code:
    `15 * B_8 + 2 * B_12 = -663` contradicts `0 <= B_8` and `0 <= B_12`. -/
theorem typeI_72_36_16_impossible
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int)
    (B0 B8 B12 : Int)
    (hA0 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0 = 1)
    (hA2 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2 = 0)
    (hA4 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4 = 0)
    (hA6 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6 = 0)
    (hA8 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8 = 0)
    (hA10 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 10 = 0)
    (hA12 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12 = 0)
    (hA14 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 14 = 0)
    (hB0_eq : (2 : Int) ^ 18 * B0 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0)
    (hB8_eq : (2 : Int) ^ 18 * B8 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8)
    (hB12_eq : (2 : Int) ^ 18 * B12 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12)
    (hB0 : B0 = 0)
    (hB8_nonneg : 0 ≤ B8)
    (hB12_nonneg : 0 ≤ B12) :
    False := by
  have hid := typeI_72_36_16_shadow_identity c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 B0 B8 B12
    hA0 hA2 hA4 hA6 hA8 hA10 hA12 hA14 hB0_eq hB8_eq hB12_eq hB0
  omega

/-! ## Section 4: Adjacent-Extremal Triad Law (`91*A_2 + 13*A_6 + A_10 = 91`) -/

def triadSolutions : List (Int × Int × Int) :=
  [(1, 0, 0), (0, 0, 91), (0, 1, 78), (0, 2, 65), (0, 3, 52),
   (0, 4, 39), (0, 5, 26), (0, 6, 13), (0, 7, 0)]

theorem triadSolutions_length : triadSolutions.length = 9 := rfl

private theorem triad_diophantine_mem {a2 a6 a10 : Int}
    (ha2 : 0 ≤ a2) (ha6 : 0 ≤ a6) (ha10 : 0 ≤ a10)
    (heq : 91 * a2 + 13 * a6 + a10 = 91) :
    (a2, a6, a10) ∈ triadSolutions := by
  have hcase2 : a2 = 1 ∨ a2 = 0 := by omega
  rcases hcase2 with rfl | rfl
  · have h6 : a6 = 0 := by omega
    have h10 : a10 = 0 := by omega
    subst h6; subst h10
    simp [triadSolutions]
  · have h10 : a10 = 91 - 13 * a6 := by omega
    subst h10
    have h6 : a6 = 0 ∨ a6 = 1 ∨ a6 = 2 ∨ a6 = 3 ∨
              a6 = 4 ∨ a6 = 5 ∨ a6 = 6 ∨ a6 = 7 := by omega
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [triadSolutions]

/-- Adjacent-Extremal Triad Law:
    For ANY Type I `[72, 36]` weight enumerator with `A_0 = 1`, `A_4 = A_8 = A_12 = 0`,
    `B_0 = B_4 = B_8 = B_12 = 0` (`d(S) >= 16`), and `A_2, A_6, A_10 >= 0`:
    (a) `91 * A_2 + 13 * A_6 + A_10 = 91`,
    (b) `(A_2, A_6, A_10)` belongs strictly to the 9-element list `triadSolutions`,
    (c) `1 <= A_2 + A_6 + A_10` (so `(A_2, A_6, A_10) = (0, 0, 0)` is impossible, and
        when `A_2 = 0`, `d(D) <= 10`, proving NO Type I `[72, 36, 12]` code bridges
        two extremal `[72, 36, 16]` 1-neighbors). -/
theorem adjacent_extremal_triad_law
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int)
    (B0 B4 B8 B12 : Int)
    (hA0 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0 = 1)
    (hA4 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4 = 0)
    (hA8 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8 = 0)
    (hA12 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12 = 0)
    (hB0_eq : (2 : Int) ^ 18 * B0 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0)
    (hB4_eq : (2 : Int) ^ 18 * B4 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4)
    (hB8_eq : (2 : Int) ^ 18 * B8 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8)
    (hB12_eq : (2 : Int) ^ 18 * B12 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12)
    (hB0 : B0 = 0)
    (hB4 : B4 = 0)
    (hB8 : B8 = 0)
    (hB12 : B12 = 0)
    (hA2_nonneg : 0 ≤ weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2)
    (hA6_nonneg : 0 ≤ weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6)
    (hA10_nonneg : 0 ≤ weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 10) :
    (91 * weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2 +
     13 * weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6 +
          weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 10 = 91) ∧
    ((weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2,
      weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6,
      weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 10) ∈ triadSolutions) ∧
    (1 ≤ weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2 +
         weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6 +
         weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 10) ∧
    (¬ (weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2 = 0 ∧
        weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6 = 0 ∧
        weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 10 = 0)) ∧
    (weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2 = 0 →
      1 ≤ weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6 ∨
      1 ≤ weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 10) := by
  rw [coeffA_0_eq] at hA0
  rw [coeffA_4_eq] at hA4
  rw [coeffA_8_eq] at hA8
  rw [coeffA_12_eq] at hA12
  rw [coeffBScaled_0_eq] at hB0_eq
  rw [coeffBScaled_4_eq] at hB4_eq
  rw [coeffBScaled_8_eq] at hB8_eq
  rw [coeffBScaled_12_eq] at hB12_eq
  rw [coeffA_2_eq] at hA2_nonneg ⊢
  rw [coeffA_6_eq] at hA6_nonneg ⊢
  rw [coeffA_10_eq] at hA10_nonneg ⊢
  have htri :
      91 * (36 * c0 + c1) +
      13 * (7140 * c0 + 433 * c1 + 24 * c2 + c3) +
      (376992 * c0 + 26536 * c1 + 1928 * c2 + 147 * c3 + 12 * c4 + c5) = 91 := by
    omega
  refine ⟨htri, triad_diophantine_mem hA2_nonneg hA6_nonneg hA10_nonneg htri, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro hA2_zero
    omega

/-- In the transposition branch `(A_2, A_6, A_10) = (1, 0, 0)` of the Triad Law,
    `B_16 = 175168` (`= 2 * 87584`) is uniquely forced by the shadow polynomial. -/
theorem transposition_triad_B16
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Int)
    (B0 B4 B8 B12 B16 : Int)
    (hA0 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0 = 1)
    (hA2 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 2 = 1)
    (hA4 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4 = 0)
    (hA6 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 6 = 0)
    (hA8 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8 = 0)
    (hA10 : weightA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 10 = 0)
    (hB0_eq : (2 : Int) ^ 18 * B0 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 0)
    (hB4_eq : (2 : Int) ^ 18 * B4 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 4)
    (hB8_eq : (2 : Int) ^ 18 * B8 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 8)
    (hB12_eq : (2 : Int) ^ 18 * B12 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 12)
    (hB16_eq : (2 : Int) ^ 18 * B16 = weightBScaled c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 16)
    (hB0 : B0 = 0) (hB4 : B4 = 0) (hB8 : B8 = 0) (hB12 : B12 = 0) :
    B16 = 175168 := by
  rw [coeffA_0_eq] at hA0
  rw [coeffA_2_eq] at hA2
  rw [coeffA_4_eq] at hA4
  rw [coeffA_6_eq] at hA6
  rw [coeffA_8_eq] at hA8
  rw [coeffA_10_eq] at hA10
  rw [coeffBScaled_0_eq] at hB0_eq
  rw [coeffBScaled_4_eq] at hB4_eq
  rw [coeffBScaled_8_eq] at hB8_eq
  rw [coeffBScaled_12_eq] at hB12_eq
  rw [coeffBScaled_16_eq] at hB16_eq
  omega

/-! ## Section 5: GF(2) Linear-Functional Hitting Obstructions (`k = 1` Triangle & `k = 2` Fano-7) -/

structure LinearFunctional (V : Type) (xorV : V → V → V) where
  eval : V → Bool
  eval_xor : ∀ x y : V, eval (xorV x y) = xor (eval x) (eval y)

theorem LinearFunctional.eval_zero {V : Type} {xorV : V → V → V} {zeroV : V}
    (hzero : xorV zeroV zeroV = zeroV) (s : LinearFunctional V xorV) :
    s.eval zeroV = false := by
  have h : s.eval zeroV = xor (s.eval zeroV) (s.eval zeroV) := by
    calc
      s.eval zeroV = s.eval (xorV zeroV zeroV) := by rw [hzero]
      _ = xor (s.eval zeroV) (s.eval zeroV) := s.eval_xor zeroV zeroV
  cases hs : s.eval zeroV <;> simp_all

/-- Any triple `(w1, w2, w3)` summing to zero (`w1 ^ w2 ^ w3 = 0`) cannot be
    simultaneously hit by a single GF(2) linear functional `s` (blocks `k = 1` neighbor). -/
theorem triangle_blocks_k1_neighbor
    {V : Type} {xorV : V → V → V} {zeroV : V}
    (hzero : xorV zeroV zeroV = zeroV)
    (w1 w2 w3 : V)
    (htri : xorV w1 (xorV w2 w3) = zeroV)
    (s : LinearFunctional V xorV) :
    !(s.eval w1 && s.eval w2 && s.eval w3) = true := by
  have hz : s.eval zeroV = false := s.eval_zero hzero
  have heq : xor (s.eval w1) (xor (s.eval w2) (s.eval w3)) = false := by
    calc
      xor (s.eval w1) (xor (s.eval w2) (s.eval w3))
        = s.eval (xorV w1 (xorV w2 w3)) := by rw [← s.eval_xor, ← s.eval_xor]
      _ = s.eval zeroV := by rw [htri]
      _ = false := hz
  cases h1 : s.eval w1 <;> cases h2 : s.eval w2 <;> cases h3 : s.eval w3 <;> simp_all

def fano7 {V : Type} (xorV : V → V → V) (a b c : V) : List V :=
  [a, b, c, xorV a b, xorV a c, xorV b c, xorV a (xorV b c)]

private theorem bool_fano_exhaust (a1 b1 c1 a2 b2 c2 : Bool) :
    ¬ ((a1 = true ∨ a2 = true) ∧
       (b1 = true ∨ b2 = true) ∧
       (c1 = true ∨ c2 = true) ∧
       (xor a1 b1 = true ∨ xor a2 b2 = true) ∧
       (xor a1 c1 = true ∨ xor a2 c2 = true) ∧
       (xor b1 c1 = true ∨ xor b2 c2 = true) ∧
       (xor a1 (xor b1 c1) = true ∨ xor a2 (xor b2 c2) = true)) := by
  revert a1 b1 c1 a2 b2 c2
  decide

/-- If all 7 nonzero combinations `{a, b, c, a^b, a^c, b^c, a^b^c}` belong to `inW12`,
    then NO pair of GF(2) linear functionals `(s1, s2)` can cover all of `inW12`
    (blocks `k = 2` neighbor). -/
theorem fano_blocks_k2_neighbor
    {V : Type} {xorV : V → V → V}
    (a b c : V)
    (inW12 : V → Prop)
    (hFano : ∀ w ∈ fano7 xorV a b c, inW12 w)
    (s1 s2 : LinearFunctional V xorV) :
    ¬ (∀ w : V, inW12 w → s1.eval w = true ∨ s2.eval w = true) := by
  intro hcover
  have ha : s1.eval a = true ∨ s2.eval a = true := hcover a (hFano a (by simp [fano7]))
  have hb : s1.eval b = true ∨ s2.eval b = true := hcover b (hFano b (by simp [fano7]))
  have hc : s1.eval c = true ∨ s2.eval c = true := hcover c (hFano c (by simp [fano7]))
  have hab : s1.eval (xorV a b) = true ∨ s2.eval (xorV a b) = true :=
    hcover (xorV a b) (hFano (xorV a b) (by simp [fano7]))
  have hac : s1.eval (xorV a c) = true ∨ s2.eval (xorV a c) = true :=
    hcover (xorV a c) (hFano (xorV a c) (by simp [fano7]))
  have hbc : s1.eval (xorV b c) = true ∨ s2.eval (xorV b c) = true :=
    hcover (xorV b c) (hFano (xorV b c) (by simp [fano7]))
  have habc : s1.eval (xorV a (xorV b c)) = true ∨ s2.eval (xorV a (xorV b c)) = true :=
    hcover (xorV a (xorV b c)) (hFano (xorV a (xorV b c)) (by simp [fano7]))
  rw [s1.eval_xor, s2.eval_xor] at hab hac hbc habc
  rw [s1.eval_xor, s2.eval_xor] at habc
  exact bool_fano_exhaust (s1.eval a) (s1.eval b) (s1.eval c)
    (s2.eval a) (s2.eval b) (s2.eval c)
    ⟨ha, hb, hc, hab, hac, hbc, habc⟩

/-! ### Concrete `BitVec 36` Instantiation (`dotMod2` and Linear Functional Corollaries) -/

def bvParityAux (v : BitVec 36) : Nat → Bool
  | 0 => false
  | k + 1 => xor (v.getLsbD k) (bvParityAux v k)

def bvParity (v : BitVec 36) : Bool :=
  bvParityAux v 36

def dotMod2 (s w : BitVec 36) : Bool :=
  bvParity (s &&& w)

private theorem xor_four (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem bvParityAux_xor (x y : BitVec 36) (k : Nat) :
    bvParityAux (x ^^^ y) k = xor (bvParityAux x k) (bvParityAux y k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold bvParityAux
    rw [BitVec.getLsbD_xor, ih, xor_four]

theorem bvParity_xor (x y : BitVec 36) :
    bvParity (x ^^^ y) = xor (bvParity x) (bvParity y) :=
  bvParityAux_xor x y 36

private theorem bv_and_xor_distrib (s x y : BitVec 36) :
    (s &&& (x ^^^ y)) = (s &&& x) ^^^ (s &&& y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases s.getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

theorem dotMod2_xor (s x y : BitVec 36) :
    dotMod2 s (x ^^^ y) = xor (dotMod2 s x) (dotMod2 s y) := by
  unfold dotMod2
  rw [bv_and_xor_distrib, bvParity_xor]

def bv36Functional (s : BitVec 36) : LinearFunctional (BitVec 36) (· ^^^ ·) where
  eval := dotMod2 s
  eval_xor := dotMod2_xor s

theorem triangle_blocks_k1_neighbor_bv36
    (w1 w2 w3 : BitVec 36)
    (htri : w1 ^^^ (w2 ^^^ w3) = 0#36)
    (s : BitVec 36) :
    !(dotMod2 s w1 && dotMod2 s w2 && dotMod2 s w3) = true :=
  triangle_blocks_k1_neighbor
    (by decide : (0#36 : BitVec 36) ^^^ (0#36 : BitVec 36) = 0#36)
    w1 w2 w3 htri (bv36Functional s)

theorem fano_blocks_k2_neighbor_bv36
    (a b c : BitVec 36)
    (inW12 : BitVec 36 → Prop)
    (hFano : ∀ w ∈ fano7 (· ^^^ ·) a b c, inW12 w)
    (s1 s2 : BitVec 36) :
    ¬ (∀ w : BitVec 36, inW12 w → dotMod2 s1 w = true ∨ dotMod2 s2 w = true) :=
  fano_blocks_k2_neighbor a b c inW12 hFano (bv36Functional s1) (bv36Functional s2)

end Code72
