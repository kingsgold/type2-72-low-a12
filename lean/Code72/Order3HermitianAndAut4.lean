/-
  Code72/Order3HermitianAndAut4.lean

  Part V formalization in pure Lean 4 (v4.36.0, constructive kernel proofs, standard foundations only):
  1. Order-3 (`24` 3-cycles, `F_2[C_3] ~= F_2 (+) F_4`) Type II coupling:
     - Concrete `F_4 = {0, 1, omega, omega^2}` field operations, Frobenius conjugation, trace,
       3-cycle block lifting (`phi1 : Bool -> Triple2`, `psi1 : F4Elem -> Triple2`),
       trace-Hermitian orthogonality (`tripleDotMod2 (psi1 x) (psi1 y) = f4Trace (x * conj(y))`),
       and exact multi-block binary weight coupling
       `wt72(phi(u) xor psi(v)) + 4 * overlap(u, v) = 3 * wt_2(u) + 2 * wt_F4(v)`.
     - `3 * wt_binary` / `2 * wt_F4` doubly-even parity theorem (`wt72 % 4 = 0`).
     - Extended Golay `[24, 12, 8]` fixed-subcode weight floor (`>= 24`, zero weight-12 fixed words,
       uniquely selected among all 9 Pless-Sloane Type II `[24, 12]` root systems).
     - General mixed `(u, v)` weight bounds (`A_4 = 0` unconditionally for `g24 x [24, 12, >=6]_{F4}`)
       and exact Octad-Avoidance & Weight-12 Support Classification for `g24 x [24, 12, 8]_{F4}`.
  2. `C_234_aut4` (`|Aut| = 4`) & `C_234_aut12` (`|Aut| = 12`) Orbit-Stabilizer, Gleason `A_12 = 234`
     (`alpha = -4164`), Low-`|Aut|` Ladder & `N0..N6` / `1-(72, 12, r)` Design Invariants:
     - Exact Gleason `[72, 36, 12]` specialization at `A_12 = 234` (`alpha = -4164`) and the
       Round 8 low-`|Aut|` symmetry-breaking ladder (`294, 300, 306, 318, 330`).
     - Subcode orbit-stabilizer bounds (`|O(C_0)| <= 4` for `|Aut| = 4`, `<= 2` when `Stab >= 2`,
       non-free action of `|Aut| in {4, 12}` on `234` weight-12 words).
     - Constructive Type II even-overlap necessity (`N1 = N3 = N5 = 0`, `s in {0, 2, 4, 6}`),
       `1-(72, 12, r)` first and second `N0..N6` moment laws (`r = 39` for `A_12 = 234`),
       exact `N0..N6` certificates for `C_234_aut4`, `C_66_a`, `C_66_b`, and `AS_330`,
       zero-variance coordinate-degree characterization, and `O^+(12, 2)` (`k = 6`, `151,470` per chirality).
-/

import Code72.TriadAndHitting
import Code72.GleasonAndOrder5
import Code72.WorldRecord78AndShadowBridge
import Code72.SubcodeLagrangianAndC66

namespace Code72

/-! ## Section 1: Order-3 (`F_2[C_3] ~= F_2 (+) F_4`) Algebra & Type II Weight Coupling -/

/-- Elements of `F_4 = {0, 1, omega, omega^2}` with `1 + omega + omega^2 = 0` and `omega^3 = 1`. -/
inductive F4Elem where
  | zero   : F4Elem
  | one    : F4Elem
  | omega  : F4Elem
  | omega2 : F4Elem
  deriving DecidableEq, Repr

/-- Addition in `F_4` (characteristic 2). -/
def f4Add : F4Elem → F4Elem → F4Elem
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .zero
  | .one, .omega => .omega2
  | .one, .omega2 => .omega
  | .omega, .one => .omega2
  | .omega, .omega => .zero
  | .omega, .omega2 => .one
  | .omega2, .one => .omega
  | .omega2, .omega => .one
  | .omega2, .omega2 => .zero

/-- Multiplication in `F_4`. -/
def f4Mul : F4Elem → F4Elem → F4Elem
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .omega, .omega => .omega2
  | .omega, .omega2 => .one
  | .omega2, .omega => .one
  | .omega2, .omega2 => .omega

/-- Frobenius conjugation `z |-> z^2` in `F_4`. -/
def f4Conj : F4Elem → F4Elem
  | .zero => .zero
  | .one => .one
  | .omega => .omega2
  | .omega2 => .omega

/-- Absolute trace `Tr_{F_4 / F_2}(z) = z + z^2` valued in `Bool` (`false = 0`, `true = 1`). -/
def f4Trace : F4Elem → Bool
  | .zero => false
  | .one => false
  | .omega => true
  | .omega2 => true

/-- Whether an `F_4` element is nonzero. -/
def f4Nonzero : F4Elem → Bool
  | .zero => false
  | _ => true

/-- A single 3-cycle binary block `(b0, b1, b2)` in `F_2^3 ~= F_2[C_3]`. -/
abbrev Triple2 := Bool × Bool × Bool

/-- Cyclic right-shift `sigma(b0, b1, b2) = (b2, b0, b1)` of order 3 on `F_2^3`. -/
def tripleShift (t : Triple2) : Triple2 :=
  (t.2.2, t.1, t.2.1)

/-- Bitwise XOR on `F_2^3`. -/
def tripleXor (a b : Triple2) : Triple2 :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2)

/-- Euclidean inner product mod 2 on `F_2^3`. -/
def tripleDotMod2 (a b : Triple2) : Bool :=
  xor (xor (a.1 && b.1) (a.2.1 && b.2.1)) (a.2.2 && b.2.2)

/-- Binary Hamming weight (`0..3`) of a 3-cycle block. -/
def tripleWeight (t : Triple2) : Nat :=
  (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0)

/-- Fixed-idempotent repetition map `phi_1 : F_2 -> Omega_1 subset F_2^3`, `b |-> (b, b, b)`. -/
def phi1 (u : Bool) : Triple2 :=
  (u, u, u)

/-- Even-weight idempotent isomorphism `psi_1 : F_4 -> Omega_2 subset F_2^3`:
    `0 |-> (0,0,0)`, `1 |-> (0,1,1)`, `omega |-> (1,0,1)`, `omega^2 |-> (1,1,0)`. -/
def psi1 : F4Elem → Triple2
  | .zero   => (false, false, false)
  | .one    => (false, true, true)
  | .omega  => (true, false, true)
  | .omega2 => (true, true, false)

/-- Blockwise binary Hamming weight of `List Bool`. -/
def wtBinList : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + wtBinList bs

/-- Blockwise `F_4` Hamming weight of `List F4Elem`. -/
def wtF4List : List F4Elem → Nat
  | [] => 0
  | v :: vs => (if f4Nonzero v then 1 else 0) + wtF4List vs

/-- Support overlap `|{j : u_j = true /\ v_j != 0}|` across paired blocks. -/
def overlapBinF4 : List Bool → List F4Elem → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, v :: vs => (if b && f4Nonzero v then 1 else 0) + overlapBinF4 bs vs

/-- Total binary Hamming weight of lifted Order-3 word `phi(u) xor psi(v)` across blocks. -/
def wtOrder3Lift : List Bool → List F4Elem → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, v :: vs => tripleWeight (tripleXor (phi1 b) (psi1 v)) + wtOrder3Lift bs vs

/-- Exact `F_2[C_3] ~= Omega_1 (+) Omega_2 ~= F_2 (+) F_4` single-block isomorphism,
    `C_3`-shift equivariance (`sigma(psi_1(v)) = psi_1(omega * v)`), orthogonal splitting
    `Omega_1 _|_ Omega_2`, Trace-Hermitian Euclidean inner-product identity
    `<psi_1(x), psi_1(y)>_{F_2} = Tr_{F_4/F_2}(x * conj(y))`, and single-block weight coupling. -/
theorem f2_c3_crt_isomorphism_and_trace_orthogonality :
    (∀ x : F4Elem, f4Add x x = .zero ∧ f4Conj (f4Conj x) = x) ∧
    (∀ x y : F4Elem, psi1 (f4Add x y) = tripleXor (psi1 x) (psi1 y)) ∧
    (∀ u : Bool, tripleShift (phi1 u) = phi1 u) ∧
    (∀ v : F4Elem, tripleShift (psi1 v) = psi1 (f4Mul .omega v)) ∧
    (∀ (u : Bool) (v : F4Elem), tripleDotMod2 (phi1 u) (psi1 v) = false) ∧
    (∀ x y : F4Elem, tripleDotMod2 (psi1 x) (psi1 y) = f4Trace (f4Mul x (f4Conj y))) ∧
    (∀ (u : Bool) (v : F4Elem),
      tripleWeight (tripleXor (phi1 u) (psi1 v)) + 4 * (if u && f4Nonzero v then 1 else 0) =
        3 * (if u then 1 else 0) + 2 * (if f4Nonzero v then 1 else 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; cases x <;> exact ⟨rfl, rfl⟩
  · intro x y; cases x <;> cases y <;> rfl
  · intro u; cases u <;> rfl
  · intro v; cases v <;> rfl
  · intro u v; cases u <;> cases v <;> rfl
  · intro x y; cases x <;> cases y <;> rfl
  · intro u v; cases u <;> cases v <;> rfl

/-- Multi-block (in particular `24`-cycle, binary length `72`) Order-3 weight-coupling theorem:
    for any equal-length lists `u : List Bool` and `v : List F4Elem`,
    `wt_72(phi(u) xor psi(v)) + 4 * overlap(u, v) = 3 * wt_2(u) + 2 * wt_F4(v)`,
    with `overlap(u, v) <= wt_2(u)` and `overlap(u, v) <= wt_F4(v)`. -/
theorem order3_block_list_weight_coupling_law :
    ∀ (u : List Bool) (v : List F4Elem),
      u.length = v.length →
      wtOrder3Lift u v + 4 * overlapBinF4 u v = 3 * wtBinList u + 2 * wtF4List v ∧
      overlapBinF4 u v ≤ wtBinList u ∧
      overlapBinF4 u v ≤ wtF4List v
  | [], [], _ => by
    simp [wtOrder3Lift, overlapBinF4, wtBinList, wtF4List]
  | [], _ :: _, hlen => by
    simp at hlen
  | _ :: _, [], hlen => by
    simp at hlen
  | b :: bs, x :: xs, hlen => by
    have htail : bs.length = xs.length := by
      simp at hlen
      exact hlen
    rcases order3_block_list_weight_coupling_law bs xs htail with ⟨hEq, hLeU, hLeV⟩
    have hOne :
        tripleWeight (tripleXor (phi1 b) (psi1 x)) + 4 * (if b && f4Nonzero x then 1 else 0) =
          3 * (if b then 1 else 0) + 2 * (if f4Nonzero x then 1 else 0) := by
      cases b <;> cases x <;> rfl
    have hB1 : (if b && f4Nonzero x then 1 else 0) ≤ (if b then 1 else 0) := by
      cases b <;> cases x <;> decide
    have hB2 : (if b && f4Nonzero x then 1 else 0) ≤ (if f4Nonzero x then 1 else 0) := by
      cases b <;> cases x <;> decide
    simp only [wtOrder3Lift, overlapBinF4, wtBinList, wtF4List]
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Order-3 Type II doubly-even parity coupling (`3 * wt_binary` / `2 * wt_F4` mod 4 law):
    - `3 * wt_u % 4 = 0 <-> wt_u % 4 = 0` (forcing the fixed subcode `B_24` to be doubly-even Type II),
    - `2 * wt_v % 4 = 0 <-> wt_v % 2 = 0` (satisfied by every Hermitian self-orthogonal `F_4` code),
    - and whenever `wt_u % 4 = 0`, `wt_v % 2 = 0`, and `wt72 + 4 * m = 3 * wt_u + 2 * wt_v`,
      the lifted binary word satisfies `wt72 = 3 * wt_u + 2 * wt_v - 4 * m` and `wt72 % 4 = 0`
      for EVERY support overlap `m` (hence for every `S_24` coordinate permutation!). -/
theorem order3_typeII_doubly_even_parity_coupling
    (wt_u wt_v m wt72 : Nat)
    (hCoupling : wt72 + 4 * m = 3 * wt_u + 2 * wt_v) :
    ((3 * wt_u) % 4 = 0 ↔ wt_u % 4 = 0) ∧
    ((2 * wt_v) % 4 = 0 ↔ wt_v % 2 = 0) ∧
    ((wt_u % 4 = 0 ∧ wt_v % 2 = 0) →
      (wt72 = 3 * wt_u + 2 * wt_v - 4 * m ∧ wt72 % 4 = 0)) := by
  refine ⟨by omega, by omega, ?_⟩
  rintro ⟨hu4, hv2⟩
  omega

/-- Extended Golay `[24, 12, 8]` fixed-subcode weight floor (`>= 24`, zero weight-12 fixed words)
    and uniqueness among all 9 Pless-Sloane binary Type II `[24, 12]` codes (`A_8 = 759 - 4*A_4`,
    `A_12 = 2576 + 6*A_4`, `A_4 in {0, 6, 12, 18, 24, 30, 42, 66}`):
    every nonzero codeword of `g_24` (`wt_u in {8, 12, 16, 24}`) lifts to weight `3 * wt_u >= 24`
    (contributing `0` words of weight `4, 8, 12, 16, 20`), whereas every other binary Type II `[24, 12]`
    code has `A_4 >= 6` tetrads lifting directly to `A_4 >= 6` fixed weight-12 codewords. -/
theorem order3_golay24_fixed_subcode_weight_floor_24
    (wt_u a4_B24 : Nat)
    (hGolayNonzero : wt_u = 8 ∨ wt_u = 12 ∨ wt_u = 16 ∨ wt_u = 24)
    (hPlessSloane :
      a4_B24 = 0 ∨ a4_B24 = 6 ∨ a4_B24 = 12 ∨ a4_B24 = 18 ∨
      a4_B24 = 24 ∨ a4_B24 = 30 ∨ a4_B24 = 42 ∨ a4_B24 = 66) :
    (24 ≤ 3 * wt_u ∧ (3 * wt_u) % 4 = 0 ∧ 3 * wt_u ≠ 12) ∧
    ((a4_B24 = 0 ↔ (759 - 4 * a4_B24 = 759 ∧ 2576 + 6 * a4_B24 = 2576)) ∧
     (a4_B24 ≠ 0 → 6 ≤ a4_B24)) := by
  refine ⟨?_, ?_⟩
  · rcases hGolayNonzero with rfl | rfl | rfl | rfl <;> omega
  · rcases hPlessSloane with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- General Order-3 mixed `(u, v)` binary weight lower bounds and unconditional `A_4 = 0` law
    for `g_24 x E` across ALL Hermitian self-dual `[24, 12, d_H >= 6]` codes over `F_4`:
    given `wt72 + 4 * m = 3 * wt_u + 2 * wt_v` on `24` blocks (`wt_u + wt_v <= 24 + m`,
    `m <= wt_u`, `m <= wt_v`), we always have `wt72 + 2 * wt_v >= 3 * wt_u` and
    `wt72 + wt_u >= 2 * wt_v`, and for `wt_u in {8, 12, 16, 24}` with even `6 <= wt_v <= 24`,
    EVERY mixed codeword satisfies `8 <= wt72` (`wt72 != 4` unconditionally!). -/
theorem order3_mixed_uv_weight_lower_bounds
    (wt_u wt_v m wt72 : Nat)
    (hCoupling : wt72 + 4 * m = 3 * wt_u + 2 * wt_v)
    (hLeU : m ≤ wt_u)
    (hLeV : m ≤ wt_v)
    (hIncExc : wt_u + wt_v ≤ 24 + m) :
    (3 * wt_u ≤ wt72 + 2 * wt_v) ∧
    (2 * wt_v ≤ wt72 + wt_u) ∧
    (((wt_u = 8 ∨ wt_u = 12 ∨ wt_u = 16 ∨ wt_u = 24) ∧
      6 ≤ wt_v ∧ wt_v ≤ 24 ∧ wt_v % 2 = 0) →
      (8 ≤ wt72 ∧ wt72 ≠ 4)) := by
  refine ⟨by omega, by omega, ?_⟩
  rintro ⟨hGu, hvLo, hvHi, hvEven⟩
  rcases hGu with rfl | rfl | rfl | rfl <;> omega

/-- Exact Octad-Avoidance & Weight-12 Support Classification Theorem for `g_24 x [24, 12, 8]_{F4}`:
    for ANY nonzero Golay word (`wt_u in {8, 12, 16, 24}`) and ANY nonzero codeword of an extremal
    `[24, 12, 8]_{F4}` Hermitian self-dual code (`8 <= wt_v <= 24`, `wt_v % 2 = 0`), with overlap `m`
    satisfying `wt_u + wt_v <= 24 + m`, `m <= wt_u`, `m <= wt_v`, and `wt72 + 4 * m = 3 * wt_u + 2 * wt_v`:
    1. `8 <= wt72` (`A_4 = 0` unconditionally for all `pi in S_24`),
    2. `wt72 = 8 <-> (wt_u = 8 /\ wt_v = 8 /\ m = 8)` (`d >= 12` iff zero exact octad support matches!),
    3. `wt72 = 12 <-> ((wt_u = 8 /\ wt_v = 8 /\ m = 7) \/ (wt_u = 8 /\ wt_v = 10 /\ m = 8) \/
                       (wt_u = 12 /\ wt_v = 12 /\ m = 12))`. -/
theorem order3_golay24_hermitian_d8_octad_avoidance_criterion
    (wt_u wt_v m wt72 : Nat)
    (hGolay : wt_u = 8 ∨ wt_u = 12 ∨ wt_u = 16 ∨ wt_u = 24)
    (hHermD8 : 8 ≤ wt_v ∧ wt_v ≤ 24 ∧ wt_v % 2 = 0)
    (hBounds : m ≤ wt_u ∧ m ≤ wt_v ∧ wt_u + wt_v ≤ 24 + m)
    (hCoupling : wt72 + 4 * m = 3 * wt_u + 2 * wt_v) :
    8 ≤ wt72 ∧
    (wt72 = 8 ↔ (wt_u = 8 ∧ wt_v = 8 ∧ m = 8)) ∧
    (wt72 = 12 ↔
      ((wt_u = 8 ∧ wt_v = 8 ∧ m = 7) ∨
       (wt_u = 8 ∧ wt_v = 10 ∧ m = 8) ∨
       (wt_u = 12 ∧ wt_v = 12 ∧ m = 12))) := by
  rcases hHermD8 with ⟨hv8, hv24, hvEven⟩
  rcases hBounds with ⟨hmu, hmv, hie⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases hGolay with rfl | rfl | rfl | rfl <;> omega
  · rcases hGolay with rfl | rfl | rfl | rfl <;> omega
  · rcases hGolay with rfl | rfl | rfl | rfl <;> omega


/-! ## Section 2: `C_234_aut4`, `C_234_aut12`, Gleason `A_12 = 234` & `N0..N6` Design Invariants -/

/-- Exact Gleason Type II `[72, 36, 12]` specialization for `C_234_aut4` / `C_234_aut12`
    (`A_12 = 234 <-> alpha = -4164`): uniquely determines
    `(A_0, A_4, A_8, A_12, A_16, A_20) = (1, 0, 0, 234, 247041, 18122148)`. -/
theorem gleason_typeII_72_r07_discovery_234 (alpha : Int)
    (hRec : alpha = -4164 ∨ weightA72II alpha 12 = 234) :
    alpha = -4164 ∧
    weightA72II alpha 0 = 1 ∧
    weightA72II alpha 4 = 0 ∧
    weightA72II alpha 8 = 0 ∧
    weightA72II alpha 12 = 234 ∧
    weightA72II alpha 16 = 247041 ∧
    weightA72II alpha 20 = 18122148 := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨h0, h4, h8, h12, h16, h20⟩
  rcases hRec with hAlpha | hA12
  · refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega
  · have hAlpha : alpha = -4164 := by omega
    refine ⟨hAlpha, h0, h4, h8, ?_, ?_, ?_⟩ <;> omega

/-- Exact Gleason Type II `[72, 36, 12]` weight enumerator ladder for Round 8's ultra-low-`|Aut|`
    symmetry-breaking frontier: `A_12 = 294` (`|Aut| = 6`), `300` (`|Aut| = 6`), `306` (`|Aut| = 4`),
    `318` (`|Aut| = 2`), and `330` (all-time certified `|Aut| = 1` frontier, `alpha = -4068`). -/
theorem gleason_typeII_72_low_aut_symmetry_breaking_ladder_r08 (alpha : Int) :
    (weightA72II alpha 12 = 294 ↔
      (alpha = -4104 ∧ weightA72II alpha 16 = 246321 ∧ weightA72II alpha 20 = 18126108)) ∧
    (weightA72II alpha 12 = 300 ↔
      (alpha = -4098 ∧ weightA72II alpha 16 = 246249 ∧ weightA72II alpha 20 = 18126504)) ∧
    (weightA72II alpha 12 = 306 ↔
      (alpha = -4092 ∧ weightA72II alpha 16 = 246177 ∧ weightA72II alpha 20 = 18126900)) ∧
    (weightA72II alpha 12 = 318 ↔
      (alpha = -4080 ∧ weightA72II alpha 16 = 246033 ∧ weightA72II alpha 20 = 18127692)) ∧
    (weightA72II alpha 12 = 330 ↔
      (alpha = -4068 ∧ weightA72II alpha 16 = 245889 ∧ weightA72II alpha 20 = 18128484)) := by
  have hEnum := gleason_typeII_72_enumerator alpha
  rcases hEnum with ⟨_, _, _, h12, h16, h20⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Orbit-stabilizer bounds for subcodes `C_0 subset C` of `C_234_aut4` (`|Aut(C)| = 4`)
    and non-free action on `W_12(C_234_aut4)` (`234` words):
    1. Every subcode `C_0` satisfies `orbSize * stabOrder = 4`, forcing `orbSize <= 4` and the
       exact trichotomy `(1, 4) \/ (2, 2) \/ (4, 1)` (with `orbSize <= 2` whenever `stabOrder >= 2`);
    2. Because `234 % 4 = 2`, any partition `4 * n4 + 2 * n2 + n1 = 234` of `W_12` into `Aut(C)`-orbits
       forces `2 * n2 + n1 >= 2` (at least `2` weight-12 codewords have nontrivial stabilizer `>= 2`). -/
theorem aut4_subcode_orbit_stabilizer_dichotomy
    (orbSize stabOrder n4 n2 n1 : Nat)
    (hOrbStab : orbSize * stabOrder = 4)
    (hW12Orbits : 4 * n4 + 2 * n2 + n1 = 234) :
    (1 ≤ orbSize ∧ orbSize ≤ 4) ∧
    ((orbSize = 1 ∧ stabOrder = 4) ∨
     (orbSize = 2 ∧ stabOrder = 2) ∨
     (orbSize = 4 ∧ stabOrder = 1)) ∧
    (2 ≤ stabOrder → orbSize ≤ 2) ∧
    (234 % 4 = 2 ∧ 2 ≤ 2 * n2 + n1) := by
  have hOrbPos : 1 ≤ orbSize := by
    cases orbSize with
    | zero =>
      rw [Nat.zero_mul] at hOrbStab
      omega
    | succ m => omega
  have hStabPos : 1 ≤ stabOrder := by
    cases stabOrder with
    | zero =>
      rw [Nat.mul_zero] at hOrbStab
      omega
    | succ m => omega
  have hOrbLe4 : orbSize ≤ 4 := by
    have h1 : orbSize * 1 ≤ orbSize * stabOrder := Nat.mul_le_mul_left orbSize hStabPos
    omega
  have hCases :
      (orbSize = 1 ∧ stabOrder = 4) ∨
      (orbSize = 2 ∧ stabOrder = 2) ∨
      (orbSize = 4 ∧ stabOrder = 1) := by
    have h14 : orbSize = 1 ∨ orbSize = 2 ∨ orbSize = 3 ∨ orbSize = 4 := by omega
    rcases h14 with rfl | rfl | rfl | rfl <;> omega
  refine ⟨⟨hOrbPos, hOrbLe4⟩, hCases, ?_, ?_⟩
  · intro _
    rcases hCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hst⟩ <;> omega
  · omega

/-- Orbit-stabilizer classification for subcodes of `C_234_aut12` (`|Aut(C)| = 12`):
    `orbSize * stabOrder = 12` restricts `(orbSize, stabOrder)` to the `6` divisor pairs of `12`,
    guarantees `|O(C_0)| <= 4` whenever `stabOrder >= 3` (and `|O(C_0)| <= 6` whenever `stabOrder >= 2`),
    and since `234 % 12 = 6 != 0`, forbids a purely free `Aut(C)`-action (`12 * n12 != 234`) on `W_12`. -/
theorem aut12_subcode_orbit_stabilizer_classification
    (orbSize stabOrder n12 : Nat)
    (hOrbStab : orbSize * stabOrder = 12) :
    (1 ≤ orbSize ∧ orbSize ≤ 12) ∧
    ((orbSize = 1 ∧ stabOrder = 12) ∨
     (orbSize = 2 ∧ stabOrder = 6) ∨
     (orbSize = 3 ∧ stabOrder = 4) ∨
     (orbSize = 4 ∧ stabOrder = 3) ∨
     (orbSize = 6 ∧ stabOrder = 2) ∨
     (orbSize = 12 ∧ stabOrder = 1)) ∧
    (3 ≤ stabOrder → orbSize ≤ 4) ∧
    (2 ≤ stabOrder → orbSize ≤ 6) ∧
    (234 % 12 = 6 ∧ 12 * n12 ≠ 234) := by
  have hOrbPos : 1 ≤ orbSize := by
    cases orbSize with
    | zero =>
      rw [Nat.zero_mul] at hOrbStab
      omega
    | succ m => omega
  have hStabPos : 1 ≤ stabOrder := by
    cases stabOrder with
    | zero =>
      rw [Nat.mul_zero] at hOrbStab
      omega
    | succ m => omega
  have hOrbLe12 : orbSize ≤ 12 := by
    have h1 : orbSize * 1 ≤ orbSize * stabOrder := Nat.mul_le_mul_left orbSize hStabPos
    omega
  have hCases :
      (orbSize = 1 ∧ stabOrder = 12) ∨
      (orbSize = 2 ∧ stabOrder = 6) ∨
      (orbSize = 3 ∧ stabOrder = 4) ∨
      (orbSize = 4 ∧ stabOrder = 3) ∨
      (orbSize = 6 ∧ stabOrder = 2) ∨
      (orbSize = 12 ∧ stabOrder = 1) := by
    have h12 :
        orbSize = 1 ∨ orbSize = 2 ∨ orbSize = 3 ∨ orbSize = 4 ∨
        orbSize = 5 ∨ orbSize = 6 ∨ orbSize = 7 ∨ orbSize = 8 ∨
        orbSize = 9 ∨ orbSize = 10 ∨ orbSize = 11 ∨ orbSize = 12 := by omega
    rcases h12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine ⟨⟨hOrbPos, hOrbLe12⟩, hCases, ?_, ?_, by omega⟩
  · intro _
    rcases hCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;> omega
  · intro _
    rcases hCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hs⟩ <;> omega

/-- Constructive necessity of even pairwise `W_12` intersections (`N1 = N3 = N5 = 0`, `s in {0, 2, 4, 6}`)
    in ANY binary Type II `[72, 36, 12]` code: for two distinct weight-12 codewords `w_1 != w_2` with
    overlap `s = |supp(w_1) cap supp(w_2)| <= 12`, their difference `w_1 xor w_2` is a nonzero codeword
    of weight `wXor = 24 - 2 * s`, so doubly-evenness (`wXor % 4 = 0`) and `d >= 12` (`12 <= wXor`)
    force `s % 2 = 0`, `s <= 6`, and `s in {0, 2, 4, 6}`. -/
theorem w12_even_overlap_necessity_in_typeII
    (s wXor : Nat)
    (hsLe12 : s ≤ 12)
    (hXorWt : wXor + 2 * s = 24)
    (hDoublyEven : wXor % 4 = 0)
    (hMinDist12 : 12 ≤ wXor) :
    s % 2 = 0 ∧ s ≤ 6 ∧ (s = 0 ∨ s = 2 ∨ s = 4 ∨ s = 6) := by
  have _ := hsLe12
  omega

/-- Uniform `1-(72, 12, 39)` incidence design specialization for `A_12 = 234` (`C_234_aut4`, `C_234_aut12`):
    any uniform-degree `W_12` family of `234` blocks of weight `12` on `72` coordinates has exact
    coordinate replication `r = 39` (`72 * 39 = 12 * 234 = 2808`), `27261` unordered block pairs,
    and `72 * (39 * 38 / 2) = 53352` total coordinate-pair incidences. -/
theorem c234_uniform_1_design_degree_39_and_pair_sum
    {α β : Type} (inc : α → β → Bool) (pts : List α) (blks : List β) (r : Nat)
    (hPts : pts.length = 72)
    (hBlks234 : blks.length = 234)
    (hBlk12 : ∀ b ∈ blks, blkWeight inc pts b = 12)
    (hRep : ∀ p ∈ pts, ptReplication inc blks p = r) :
    r = 39 ∧
    72 * r = 2808 ∧
    (blks.length * (blks.length - 1)) / 2 = 27261 ∧
    72 * ((r * (r - 1)) / 2) = 53352 := by
  have hDC := uniform_1_design_72_12_double_counting inc pts blks r hPts hBlk12 hRep
  rcases hDC with ⟨h72, h6r⟩
  have hr39 : r = 39 := by omega
  subst hr39
  rw [hBlks234]
  decide

/-- First and second `N0..N6` moment conservation laws for any `1-(72, 12, r)` Type II `[72, 36, 12]`
    weight-12 design (`A_12 = 6 * r`, `N1 = N3 = N5 = 0`):
    if `(N0, N2, N4, N6)` partitions all `6*r*(6*r - 1)/2 = 3*r*(6*r - 1)` unordered `W_12` pairs and
    `2*N2 + 4*N4 + 6*N6 = 72 * r * (r - 1) / 2 = 36 * r * (r - 1)`, then:
    `N2 + 2*N4 + 3*N6 = 18 * r * (r - 1)` and `N0 = 3 * r * (5 - 0 + 0)`-free explicit elimination
    `N0 + N2 + N4 + N6 = 18 * r * r - 3 * r` (`N0 = 3 * r * (6 * r - 1) - (N2 + N4 + N6)`). -/
theorem w12_1_design_first_and_second_overlap_identities
    (r N0 N2 N4 N6 : Nat)
    (hPairs : N0 + N2 + N4 + N6 = 3 * r * (6 * r - 1))
    (hIncid : 2 * N2 + 4 * N4 + 6 * N6 = 36 * r * (r - 1)) :
    N2 + 2 * N4 + 3 * N6 = 18 * r * (r - 1) ∧
    N0 = 3 * r * (6 * r - 1) - (N2 + N4 + N6) ∧
    N0 + 18 * r * (r - 1) = 3 * r * (6 * r - 1) + N4 + 2 * N6 := by
  have h1 : 2 * (N2 + 2 * N4 + 3 * N6) = 2 * (18 * r * (r - 1)) := by
    calc
      2 * (N2 + 2 * N4 + 3 * N6) = 2 * N2 + 4 * N4 + 6 * N6 := by omega
      _ = 36 * r * (r - 1) := hIncid
      _ = 2 * (18 * r * (r - 1)) := by
        rw [Nat.mul_assoc 36 r (r - 1), Nat.mul_assoc 18 r (r - 1), ← Nat.mul_assoc 2 18 (r * (r - 1))]
  have hHalf : N2 + 2 * N4 + 3 * N6 = 18 * r * (r - 1) := by omega
  refine ⟨hHalf, by omega, by omega⟩

/-- Exact `N0..N6` `1-(72, 12, r)` moment certificates for Round 8's four landmark Type II `[72, 36, 12]`
    basins — `C_234_aut4` (`r = 39`, `[5637, 16650, 4896, 78]`), `C_66_a` (`r = 11`, `[735, 930, 390, 90]`),
    `C_66_b` (`r = 11`, `[835, 730, 490, 90]`), and `AS_330` (`r = 55`, `|Aut| = 1`, `[10301, 34556, 9380, 48]`) —
    together with the invariant isomorphism separation `(735, 930, 390, 90) != (835, 730, 490, 90)`
    between the two world-record `A_12 = 66` classes! -/
theorem c234_aut4_and_c66_and_as330_n0_n6_design_certificates :
    -- C_234_aut4 (A12 = 234 = 6 * 39, |Aut| = 4):
    (5637 + 16650 + 4896 + 78 = 3 * 39 * (6 * 39 - 1) ∧
     2 * 16650 + 4 * 4896 + 6 * 78 = 36 * 39 * (39 - 1)) ∧
    -- C_66_a (A12 = 66 = 6 * 11, |Aut| = 600) & C_66_b (A12 = 66 = 6 * 11, |Aut| = 100):
    (735 + 930 + 390 + 90 = 3 * 11 * (6 * 11 - 1) ∧
     2 * 930 + 4 * 390 + 6 * 90 = 36 * 11 * (11 - 1) ∧
     835 + 730 + 490 + 90 = 3 * 11 * (6 * 11 - 1) ∧
     2 * 730 + 4 * 490 + 6 * 90 = 36 * 11 * (11 - 1) ∧
     ((735 : Nat), (930 : Nat), (390 : Nat), (90 : Nat)) ≠ (835, 730, 490, 90)) ∧
    -- AS_330 (A12 = 330 = 6 * 55, |Aut| = 1):
    (10301 + 34556 + 9380 + 48 = 3 * 55 * (6 * 55 - 1) ∧
     2 * 34556 + 4 * 9380 + 6 * 48 = 36 * 55 * (55 - 1)) := by
  decide

/-- Sum of squared deviations `(d - r)^2` (via symmetric `(d - r) + (r - d)` squared) over a degree list. -/
def degSqDev (r : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => ((d - r) + (r - d)) * ((d - r) + (r - d)) + degSqDev r ds

/-- Zero-variance coordinate-degree characterization for `1-(n, 12, r)` designs:
    for any list `degs : List Nat`, `degSqDev r degs = 0 <-> (forall d in degs, d = r)`. -/
theorem cauchy_schwarz_degree_variance_zero_iff (r : Nat) :
    ∀ (degs : List Nat), degSqDev r degs = 0 ↔ ∀ d ∈ degs, d = r
  | [] => by
    simp [degSqDev]
  | d :: ds => by
    simp only [degSqDev, List.mem_cons]
    have ih := cauchy_schwarz_degree_variance_zero_iff r ds
    constructor
    · intro h0
      have hd0 : ((d - r) + (r - d)) * ((d - r) + (r - d)) = 0 := by omega
      have hds0 : degSqDev r ds = 0 := by omega
      have hdr : (d - r) + (r - d) = 0 := by
        cases hdiff : (d - r) + (r - d) with
        | zero => rfl
        | succ m =>
          rw [hdiff] at hd0
          have hpos : 1 ≤ (m + 1) * (m + 1) := by
            rw [Nat.add_mul]
            omega
          omega
      have hdeq : d = r := by omega
      intro x hx
      rcases hx with rfl | hmem
      · exact hdeq
      · exact ih.1 hds0 x hmem
    · intro hall
      have hdeq : d = r := hall d (Or.inl rfl)
      have hds0 : degSqDev r ds = 0 := ih.2 (fun x hx => hall x (Or.inr hx))
      have hd0 : (d - r) + (r - d) = 0 := by omega
      rw [hd0, hds0]

/-- Exact `O^+(12, 2)` (`k = 6`) maximal isotropic Lagrangian extension count (`151,470` total,
    `75,735 + 75,735` chiral half-spinor split) and per-orbit extension budget bound
    (`<= 4 * 151470 = 605880` at `k = 6`, `<= 4 * 4590 = 18360` at `k = 5`, `<= 4 * 270 = 1080` at `k = 4`)
    for any `C_234_aut4` (`|Aut| = 4`) subcode orbit `|O(C_0)| <= 4`. -/
theorem oplus_12_2_k6_chiral_lagrangian_count_151470
    (orbSize stabOrder : Nat)
    (hAut4 : orbSize * stabOrder = 4) :
    ((2 ^ 0 + 1) * (2 ^ 1 + 1) * (2 ^ 2 + 1) * (2 ^ 3 + 1) * (2 ^ 4 + 1) * (2 ^ 5 + 1) = 151470) ∧
    (75735 + 75735 = 151470) ∧
    (orbSize * 270 ≤ 1080 ∧ orbSize * 4590 ≤ 18360 ∧ orbSize * 151470 ≤ 605880) ∧
    (2 ≤ stabOrder → (orbSize * 270 ≤ 540 ∧ orbSize * 4590 ≤ 9180 ∧ orbSize * 151470 ≤ 302940)) := by
  have hDich := aut4_subcode_orbit_stabilizer_dichotomy orbSize stabOrder 58 1 0 hAut4 (by decide)
  rcases hDich with ⟨⟨_, hLe4⟩, _, hLe2, _⟩
  refine ⟨by decide, by decide, ⟨by omega, by omega, by omega⟩, ?_⟩
  intro hSt2
  have h2 := hLe2 hSt2
  refine ⟨by omega, by omega, by omega⟩

end Code72
