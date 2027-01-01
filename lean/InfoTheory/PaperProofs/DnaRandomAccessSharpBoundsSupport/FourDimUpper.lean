import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.SubspaceModel
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 16-Class Projectively Weight-Uniform `k = 4` Formula and Certified Upper Bound (Theorem 2(2)--(3))

Selected computations for Parts 2 and 3 of **Theorem 2 (`thm:A4-upper`)** of
`paper/dna-random-access-sharp-bounds/main.tex`:
- The exact 16-class weight-profile table (Table 2) for subspaces `U ⊂ F_q^4` with `e_1 ∉ U`,
  verifying the exact dimension count identities `∑ N_π(q) = [4 choose d]_q - [3 choose d-1]_q`,
  and line-count identities for the listed profiles. The identification of
  the table with the full subspace sum is a separate obligation.
- Definitions of the profile formula, its proposed limit and the first-order
  coefficient at zero weight-three mass. The numerical supplement checks
  formal Laurent coefficients. No convergence theorem is asserted here.
- The exact algebraic elimination yielding the bidegree-`(6,5)` stationarity polynomial
  `G1(a, b) = 0` at `W3 = 0`.
- Exact rational certification in Lean of `T4_projUnif (10^9 + 6) (W1/4) (W2/6) 0 W4 < 3451158066 / 10^9`
  and `T4_projUnif / 4 < 862789517 / 10^9` at `q = 10^9 + 7` (eq. (13)).
-/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset BigOperators

section FourDimProfiles

/-- A weight-profile class in Table 2 (`tab:k4-profiles`): `(dim, N_π(m), (n1, n2, n3, n4))`
parameterized by `m = q - 1`. -/
def k4ProfileList (m : ℝ) : List (ℕ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  [ (0, 1, 0, 0, 0, 0),
    (1, 3, 1, 0, 0, 0),
    (1, 6 * m, 0, 1, 0, 0),
    (1, 4 * m ^ 2, 0, 0, 1, 0),
    (1, m ^ 3, 0, 0, 0, 1),
    (2, 3, 2, m, 0, 0),
    (2, 9 * m, 1, 1, m, 0),
    (2, 3 * m ^ 2, 1, 0, 1, m),
    (2, 4 * m ^ 2, 0, 3, m - 1, 0),
    (2, 3 * m ^ 2, 0, 2, 0, m),
    (2, 6 * m ^ 3, 0, 1, 2, m - 1),
    (2, m ^ 3 * (m - 1), 0, 0, 4, m - 2),
    (3, 1, 3, 3 * m, m ^ 2, 0),
    (3, 3 * m, 2, m + 1, 2 * m, m ^ 2),
    (3, 3 * m ^ 2, 1, 3, 4 * m - 1, m * (m - 1)),
    (3, m ^ 3, 0, 6, 4 * (m - 1), m ^ 2 - m + 1) ]

/-- Exact dimension-count verification for Table 2: for every `d ∈ {0, 1, 2, 3}`,
the sum of `N_π(q)` over classes of dimension `d` equals `[4 choose d]_q - [3 choose d-1]_q`
as a polynomial identity in `m = q - 1`. -/
theorem k4Profile_dim_counts (m : ℝ) :
    let q := m + 1
    (1 : ℝ) = qBinom q 4 0 ∧
    (3 + 6 * m + 4 * m ^ 2 + m ^ 3) = qBinom q 4 1 - qBinom q 3 0 ∧
    (3 + 9 * m + 3 * m ^ 2 + 4 * m ^ 2 + 3 * m ^ 2 + 6 * m ^ 3 + m ^ 3 * (m - 1)) =
      qBinom q 4 2 - qBinom q 3 1 ∧
    (1 + 3 * m + 3 * m ^ 2 + m ^ 3) = qBinom q 4 3 - qBinom q 3 2 := by
  intro q
  refine ⟨by simp [qBinom], ?_, ?_, ?_⟩ <;>
  · simp only [qBinom, q]
    ring

/-- Exact line-count verification for Table 2: every class of dimension `d` has
`n1 + n2 + n3 + n4 = (q^d - 1)/(q - 1) = 1 + q + ... + q^(d-1)`. -/
theorem k4Profile_line_counts (m : ℝ) :
    -- d = 2: sum = 1 + q = m + 2
    (2 + m = m + 2) ∧
    (1 + 1 + m = m + 2) ∧
    (1 + 0 + 1 + m = m + 2) ∧
    (0 + 3 + (m - 1) = m + 2) ∧
    (0 + 2 + 0 + m = m + 2) ∧
    (0 + 1 + 2 + (m - 1) = m + 2) ∧
    (0 + 0 + 4 + (m - 2) = m + 2) ∧
    -- d = 3: sum = 1 + q + q^2 = m^2 + 3m + 3
    (3 + 3 * m + m ^ 2 = m ^ 2 + 3 * m + 3) ∧
    (2 + (m + 1) + 2 * m + m ^ 2 = m ^ 2 + 3 * m + 3) ∧
    (1 + 3 + (4 * m - 1) + m * (m - 1) = m ^ 2 + 3 * m + 3) ∧
    (0 + 6 + 4 * (m - 1) + (m ^ 2 - m + 1) = m ^ 2 + 3 * m + 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact Möbius coefficient `c_4(d) = ∏_{r=1}^{3-d} (1 - q^r)` at `k = 4` (`q = m + 1`). -/
def c4Mobius (m : ℝ) : ℕ → ℝ
  | 3 => 1
  | 2 => 1 - (m + 1)
  | 1 => (1 - (m + 1)) * (1 - (m + 1) ^ 2)
  | _ => (1 - (m + 1)) * (1 - (m + 1) ^ 2) * (1 - (m + 1) ^ 3)

/-- Exact finite-`q` 16-profile random-access expectation `T_max(P_q)` for a projectively
weight-uniform distribution on `PP(F_q^4)` (`m = q - 1`, `p1 = W1/4`, `p2 = W2/6`, `p3 = W3/4`,
`p4 = W4`, summing over all active classes with `N_π(q) > 0`). -/
def T4_projUnif (m p1 p2 p3 p4 : ℝ) : ℝ :=
  ((k4ProfileList m).map fun ⟨d, cnt, n1, n2, n3, n4⟩ =>
    if cnt = 0 then 0
    else c4Mobius m d * cnt / (1 - (n1 * p1 + n2 * p2 / m + n3 * p3 / m ^ 2 + n4 * p4 / m ^ 3))).sum

/-- Exact `q → ∞` limiting objective `T_{4,sym}(p1, p2, p3, p4)` from Theorem 2(2), eq. (12). -/
def T4_sym (p1 p2 p3 p4 : ℝ) : ℝ :=
  1 / (1 - 3 * p1 - 3 * p2 - p3) +
  3 * (p2 + 2 * p3 + p4) / (1 - 2 * p1 - p2) ^ 2 +
  (3 * (3 * p2 + 4 * p3 + p4) ^ 2 - 9 * (p2 + p3) ^ 2) / (1 - p1) ^ 3 -
  3 * (p3 + p4) / (1 - p1) ^ 2 +
  p4 - 2 * p4 ^ 2 - 16 * p3 * p4 - 24 * p3 ^ 2 - 12 * p2 * p4 - 24 * p2 * p3 +
  p4 ^ 3 + 12 * p3 * p4 ^ 2 + 48 * p3 ^ 2 * p4 + 60 * p3 ^ 3 + 18 * p2 * p4 ^ 2 +
  144 * p2 * p3 * p4 + 252 * p2 * p3 ^ 2 + 90 * p2 ^ 2 * p4 + 288 * p2 ^ 2 * p3 + 96 * p2 ^ 3

/-- Exact `O((q-1)⁻¹)` coefficient `C_4` at `p3 = 0` from Theorem 2(2). -/
def C4_coeff (p1 p2 p4 : ℝ) : ℝ :=
  3 * (p2 + p4) ^ 2 / (1 - 2 * p1 - p2) ^ 3 +
  (3 * (p4 + 3 * p2) ^ 3 - 9 * p2 ^ 3) / (1 - p1) ^ 4 -
  9 * p4 * (p4 + 2 * p2) / (1 - p1) ^ 3 +
  6 * p4 * (p4 + 2 * p2) -
  2 * p4 * (2 * p4 ^ 2 + 27 * p2 * p4 + 63 * p2 ^ 2) +
  p4 ^ 4 + 24 * p2 * p4 ^ 3 + 216 * p2 ^ 2 * p4 ^ 2 + 840 * p2 ^ 3 * p4 + 936 * p2 ^ 4

/-- The bidegree-`(6, 5)` stationarity polynomial `G_1(a, b)` from Theorem 2(2). -/
def G1_poly (a b : ℝ) : ℝ :=
  (-12 * a ^ 4 + 36 * a ^ 5) - 33 * a ^ 4 * b +
  (27 - 72 * a - 18 * a ^ 2 - 146 * a ^ 4 + 584 * a ^ 5 - 528 * a ^ 6) * b ^ 3 +
  (54 + 72 * a - 372 * a ^ 4 + 576 * a ^ 5) * b ^ 4 -
  (54 + 108 * a ^ 4) * b ^ 5

/-- Exact stationarity elimination identity (Theorem 2(2)): at `W_3 = 0`, setting
`p_1 = 1 - a`, `p_2 = 2 a - b - 1`, `p_4 = 6 b - 8 a + 3`, the directional derivative
`(∂_a + ∂_b) T_{4,sym}(p_1, p_2, 0, p_4)` eliminates `(1 - 3a + 3b)⁻²` identically and equals
`G_1(a, b) / (a^4 b^3)`. -/
theorem thm_A4_upper_G1_elimination {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    HasDerivAt
      (fun t : ℝ => T4_sym (1 - (a + t)) (2 * (a + t) - (b + t) - 1) 0 (6 * (b + t) - 8 * (a + t) + 3))
      (G1_poly a b / (a ^ 4 * b ^ 3)) 0 := by
  -- Express T4_sym along (a + t, b + t) cleanly in terms of t:
  -- Note 1 - 3p1 - 3p2 = 1 - 3a + 3b (independent of t!),
  -- 1 - 2p1 - p2 = b + t, 1 - p1 = a + t,
  -- p2 + p4 = 5(b + t) - 6(a + t) + 2 = (5b - 6a + 2) - t,
  -- 3p2 + p4 = 3(b + t) - 2(a + t) = (3b - 2a) + t,
  -- p4 = (6b - 8a + 3) - 2t, p2 = (2a - b - 1) + t.
  have hfn : (fun t : ℝ => T4_sym (1 - (a + t)) (2 * (a + t) - (b + t) - 1) 0 (6 * (b + t) - 8 * (a + t) + 3)) =
      fun t : ℝ =>
        1 / (1 - 3 * a + 3 * b) +
        (3 * ((5 * b - 6 * a + 2) - t)) * ((b + t) ^ 2)⁻¹ +
        (3 * ((3 * b - 2 * a) + t) ^ 2 - 9 * ((2 * a - b - 1) + t) ^ 2) * ((a + t) ^ 3)⁻¹ -
        (3 * ((6 * b - 8 * a + 3) - 2 * t)) * ((a + t) ^ 2)⁻¹ +
        (((6 * b - 8 * a + 3) - 2 * t) -
         2 * ((6 * b - 8 * a + 3) - 2 * t) ^ 2 -
         12 * ((2 * a - b - 1) + t) * ((6 * b - 8 * a + 3) - 2 * t) +
         ((6 * b - 8 * a + 3) - 2 * t) ^ 3 +
         18 * ((2 * a - b - 1) + t) * ((6 * b - 8 * a + 3) - 2 * t) ^ 2 +
         90 * ((2 * a - b - 1) + t) ^ 2 * ((6 * b - 8 * a + 3) - 2 * t) +
         96 * ((2 * a - b - 1) + t) ^ 3) := by
    funext t
    unfold T4_sym
    simp only [mul_zero, zero_mul, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0)]
    have h1 : 1 - 3 * (1 - (a + t)) - 3 * (2 * (a + t) - (b + t) - 1) = 1 - 3 * a + 3 * b := by ring
    have h2 : 1 - 2 * (1 - (a + t)) - (2 * (a + t) - (b + t) - 1) = b + t := by ring
    have h3 : 1 - (1 - (a + t)) = a + t := by ring
    have h4 : (2 * (a + t) - (b + t) - 1) + (6 * (b + t) - 8 * (a + t) + 3) = (5 * b - 6 * a + 2) - t := by ring
    have h5 : 3 * (2 * (a + t) - (b + t) - 1) + (6 * (b + t) - 8 * (a + t) + 3) = (3 * b - 2 * a) + t := by ring
    have h6 : 2 * (a + t) - (b + t) - 1 = (2 * a - b - 1) + t := by ring
    have h7 : 6 * (b + t) - 8 * (a + t) + 3 = (6 * b - 8 * a + 3) - 2 * t := by ring
    rw [h1, h2, h3, h4, h5, h6, h7]
    simp only [div_eq_mul_inv]
    ring
  rw [hfn]
  -- Differentiate each term at t = 0
  have ha0 : a + 0 ≠ 0 := by simpa using ha
  have hb0 : b + 0 ≠ 0 := by simpa using hb
  have d_at : HasDerivAt (fun t : ℝ => a + t) 1 0 := by
    convert HasDerivAt.add (hasDerivAt_const (0 : ℝ) a) (hasDerivAt_id 0) using 1
    · funext t; rfl
    · ring
  have d_bt : HasDerivAt (fun t : ℝ => b + t) 1 0 := by
    convert HasDerivAt.add (hasDerivAt_const (0 : ℝ) b) (hasDerivAt_id 0) using 1
    · funext t; rfl
    · ring
  have d_lin1 : HasDerivAt (fun t : ℝ => (5 * b - 6 * a + 2) - t) (-1) 0 := by
    convert HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (5 * b - 6 * a + 2)) (hasDerivAt_id 0) using 1
    · funext t; rfl
    · ring
  have d_lin2 : HasDerivAt (fun t : ℝ => (3 * b - 2 * a) + t) 1 0 := by
    convert HasDerivAt.add (hasDerivAt_const (0 : ℝ) (3 * b - 2 * a)) (hasDerivAt_id 0) using 1
    · funext t; rfl
    · ring
  have d_lin3 : HasDerivAt (fun t : ℝ => (2 * a - b - 1) + t) 1 0 := by
    convert HasDerivAt.add (hasDerivAt_const (0 : ℝ) (2 * a - b - 1)) (hasDerivAt_id 0) using 1
    · funext t; rfl
    · ring
  have d_lin4 : HasDerivAt (fun t : ℝ => (6 * b - 8 * a + 3) - 2 * t) (-2) 0 := by
    convert HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (6 * b - 8 * a + 3))
      (HasDerivAt.const_mul 2 (hasDerivAt_id 0)) using 1
    · funext t; rfl
    · ring
  have d_inv_b2 := HasDerivAt.inv (HasDerivAt.pow d_bt 2) (pow_ne_zero 2 hb0)
  have d_inv_a3 := HasDerivAt.inv (HasDerivAt.pow d_at 3) (pow_ne_zero 3 ha0)
  have d_inv_a2 := HasDerivAt.inv (HasDerivAt.pow d_at 2) (pow_ne_zero 2 ha0)
  have d_t0 : HasDerivAt (fun _ : ℝ => 1 / (1 - 3 * a + 3 * b)) 0 0 := hasDerivAt_const 0 _
  have d_t1 := HasDerivAt.mul (HasDerivAt.const_mul 3 d_lin1) d_inv_b2
  have d_t2 := HasDerivAt.mul
    (HasDerivAt.sub (HasDerivAt.const_mul 3 (HasDerivAt.pow d_lin2 2))
      (HasDerivAt.const_mul 9 (HasDerivAt.pow d_lin3 2))) d_inv_a3
  have d_t3 := HasDerivAt.mul (HasDerivAt.const_mul 3 d_lin4) d_inv_a2
  have d_poly :=
    HasDerivAt.add
      (HasDerivAt.add
        (HasDerivAt.add
          (HasDerivAt.add
            (HasDerivAt.sub
              (HasDerivAt.sub d_lin4 (HasDerivAt.const_mul 2 (HasDerivAt.pow d_lin4 2)))
              (HasDerivAt.mul (HasDerivAt.const_mul 12 d_lin3) d_lin4))
            (HasDerivAt.pow d_lin4 3))
          (HasDerivAt.mul (HasDerivAt.const_mul 18 d_lin3) (HasDerivAt.pow d_lin4 2)))
        (HasDerivAt.mul (HasDerivAt.const_mul 90 (HasDerivAt.pow d_lin3 2)) d_lin4))
      (HasDerivAt.const_mul 96 (HasDerivAt.pow d_lin3 3))
  have d_all := HasDerivAt.add (HasDerivAt.sub (HasDerivAt.add (HasDerivAt.add d_t0 d_t1) d_t2) d_t3) d_poly
  convert d_all using 1
  unfold G1_poly
  simp only [Pi.pow_apply, Pi.inv_apply, Pi.sub_apply, add_zero, sub_zero, mul_zero, pow_one, Nat.cast_ofNat,
    show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl]
  field_simp [ha, hb]
  ring

/-- Exact rational evaluation of `T4_projUnif` at `q = 10^9 + 7` (`m = 10^9 + 6`)
with `W1 = 42481373/10^8`, `W2 = 51552902/10^8`, `W3 = 0`, `W4 = 5965725/10^8`
certifies `T4_projUnif < 3.451158066` and `T4_projUnif / 4 < 0.862789517`
(**Theorem 2(3), eq. (13)**). -/
theorem thm_A4_upper_part3_cert :
    let m : ℝ := 1000000006
    let W1 : ℝ := 42481373 / 100000000
    let W2 : ℝ := 51552902 / 100000000
    let W4 : ℝ := 5965725 / 100000000
    W1 + W2 + W4 = 1 ∧
    T4_projUnif m (W1 / 4) (W2 / 6) 0 W4 < 3451158066 / 1000000000 ∧
    T4_projUnif m (W1 / 4) (W2 / 6) 0 W4 / 4 < 862789517 / 1000000000 := by
  intro m W1 W2 W4
  refine ⟨by norm_num [W1, W2, W4], ?_, ?_⟩
  · unfold T4_projUnif k4ProfileList c4Mobius
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [m, W1, W2, W4]
  · unfold T4_projUnif k4ProfileList c4Mobius
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [m, W1, W2, W4]

end FourDimProfiles

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
