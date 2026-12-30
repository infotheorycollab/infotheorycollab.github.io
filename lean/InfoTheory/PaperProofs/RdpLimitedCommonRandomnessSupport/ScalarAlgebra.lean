import InfoTheory.Core.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Scalar & Finite-Dimensional Algebraic Core for RDP Under Limited Randomness

Kernel-verified algebraic, geometric, and calculus theorems supporting:
- **Theorem 1** (`thm:gauss-w2`): Vector Gaussian `W₂²` algebraic identity, triangle-inequality
  step, bracket monotonicity, feasibility floor (`E ≤ P ↔ D_RD(S + R_d) ≤ P`), and single-letter
  cost identities.
- **Corollary 1** (`cor:scalar-w2`): Scalar Gaussian `W₂²` explicit formula, (a) equality iff
  `P ≥ G`, (b) strict finite-`R_d` penalty for `E ≤ P < G`, (c) `R_d = 0` and `R_c = R_d = 0`.
- **Theorem 3** (`thm:gauss-rkl`): `phi2` variance-ratio KL penalty, compactness, and reduction
  to the scalar case (`d = 1`).
- **Corollary 2** (`cor:scalar-rkl`): Automatic nonnegativity of `γ - e^(γ-1) 2^(-2(S+P))`,
  (a) exact bit↔nat conversion matching Xie et al. eq. (15), (b) perpetual `R_c < ∞` separation
  and `R_c = ∞` classical threshold `P_crit(R) = φ₂(1 - 2^(-2R))`, (c) strict convexity and the
  exact `R > 1/2` bit sub-MMSE variance-shrinkage threshold.
-/

open scoped BigOperators
open Set Filter

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

/-! ### 1. Gaussian `W₂²` Rate-Allocation Algebra and Geometry (Theorem 1 & Corollary 1) -/

section GaussW2Algebra

/-- `a_i = √(λ_i (1 - 2^(-2 r_i)))`. -/
noncomputable def w2A (lam r : ℝ) : ℝ :=
  Real.sqrt (lam * (1 - (2 : ℝ) ^ (-(2 * r))))

/-- `b_i = √(λ_i (1 - 2^(-2 s_i)))`. -/
noncomputable def w2B (lam s : ℝ) : ℝ :=
  Real.sqrt (lam * (1 - (2 : ℝ) ^ (-(2 * s))))

/-- `c_i = √(λ_i (2^(-2 s_i) - 2^(-2 (s_i + t_i))))`. -/
noncomputable def w2C (lam s t : ℝ) : ℝ :=
  Real.sqrt (lam * ((2 : ℝ) ^ (-(2 * s)) - (2 : ℝ) ^ (-(2 * (s + t)))))

/-- `F = ∑_i (λ_i - a_i²) = ∑_i λ_i 2^(-2 r_i)`. -/
noncomputable def w2F {d : ℕ} (lam r : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (lam i - (w2A (lam i) (r i)) ^ 2)

/-- `E = ∑_i λ_i 2^(-2 (s_i + t_i))`. -/
noncomputable def w2E {d : ℕ} (lam s t : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, lam i * (2 : ℝ) ^ (-(2 * (s i + t i)))

/-- `G = ∑_i (λ_i + a_i² - 2 a_i b_i)`. -/
noncomputable def w2G {d : ℕ} (lam r s : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (lam i + (w2A (lam i) (r i)) ^ 2 - 2 * w2A (lam i) (r i) * w2B (lam i) (s i))

/-- Vector Gaussian distortion-rate function `D_RD^Gauss(R) = inf_{∑ u_i ≤ R, u ≥ 0} ∑ λ_i 2^(-2 u_i)`. -/
noncomputable def gaussDR {d : ℕ} (lam : Fin d → ℝ) (R : ℝ) : ℝ :=
  sInf { val : ℝ | ∃ u : Fin d → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ R ∧
    val = ∑ i : Fin d, lam i * (2 : ℝ) ^ (-(2 * u i)) }

/-- Vector Gaussian perfect-realism distortion function `D_perf^Gauss(R, R_c)`. -/
noncomputable def gaussDPerf {d : ℕ} (lam : Fin d → ℝ) (R Rc : ℝ) : ℝ :=
  sInf { val : ℝ | ∃ r s : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧
    (∑ i, r i) ≤ R ∧ (∑ i, s i) ≤ R + Rc ∧
    val = ∑ i : Fin d, 2 * lam i * (1 - Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * r i))) *
      (1 - (2 : ℝ) ^ (-(2 * s i))))) }

/-- Vector Gaussian `W₂²` objective `F + [√(G - E) - √(P - E)]₊²`. -/
noncomputable def w2Obj {d : ℕ} (lam r s t : Fin d → ℝ) (P : ℝ) : ℝ :=
  w2F lam r + (max (Real.sqrt (w2G lam r s - w2E lam s t) -
    Real.sqrt (P - w2E lam s t)) 0) ^ 2

/-- Feasible set for the vector Gaussian `W₂²` rate-allocation program. -/
def w2Feasible {d : ℕ} (lam : Fin d → ℝ) (R Rc Rd P : ℝ)
    (r s t : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ t i) ∧
  (∑ i, r i) ≤ R ∧ (∑ i, s i) ≤ R + Rc ∧ (∑ i, t i) ≤ Rd ∧
  w2E lam s t ≤ P

/-- The finite-dimensional optimal value `D*_W2(R, R_c, R_d, P)` (`EReal` to handle infeasibility `⊤`). -/
noncomputable def w2OptVal {d : ℕ} (lam : Fin d → ℝ) (R Rc Rd P : ℝ) : EReal :=
  sInf { v : EReal | ∃ r s t : Fin d → ℝ, w2Feasible lam R Rc Rd P r s t ∧
    v = (w2Obj lam r s t P : EReal) }

lemma rpow_neg_two_le_one {x : ℝ} (hx : 0 ≤ x) : (2 : ℝ) ^ (-(2 * x)) ≤ 1 := by
  have h1 : -(2 * x) ≤ 0 := by linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) h1

lemma rpow_neg_two_pos (x : ℝ) : 0 < (2 : ℝ) ^ (-(2 * x)) :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma rpow_neg_two_anti {x y : ℝ} (hxy : x ≤ y) :
    (2 : ℝ) ^ (-(2 * y)) ≤ (2 : ℝ) ^ (-(2 * x)) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma w2A_sq {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) :
    (w2A lam r) ^ 2 = lam * (1 - (2 : ℝ) ^ (-(2 * r))) := by
  unfold w2A
  apply Real.sq_sqrt
  exact mul_nonneg hlam (by linarith [rpow_neg_two_le_one hr])

lemma w2B_sq {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    (w2B lam s) ^ 2 = lam * (1 - (2 : ℝ) ^ (-(2 * s))) := by
  unfold w2B
  apply Real.sq_sqrt
  exact mul_nonneg hlam (by linarith [rpow_neg_two_le_one hs])

lemma w2C_sq {lam s t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    (w2C lam s t) ^ 2 = lam * ((2 : ℝ) ^ (-(2 * s)) - (2 : ℝ) ^ (-(2 * (s + t)))) := by
  unfold w2C
  apply Real.sq_sqrt
  apply mul_nonneg hlam
  linarith [rpow_neg_two_anti (show s ≤ s + t by linarith)]

lemma w2F_eq {d : ℕ} {lam r : Fin d → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hr : ∀ i, 0 ≤ r i) :
    w2F lam r = ∑ i : Fin d, lam i * (2 : ℝ) ^ (-(2 * r i)) := by
  unfold w2F
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w2A_sq (hlam i) (hr i)]
  ring

/-- Key algebraic identity in Theorem 1:
`G - E = ∑_i [(b_i - a_i)² + c_i²] ≥ 0`. -/
theorem w2_gap_eq {d : ℕ} {lam r s t : Fin d → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    w2G lam r s - w2E lam s t =
      ∑ i : Fin d, ((w2B (lam i) (s i) - w2A (lam i) (r i)) ^ 2 + (w2C (lam i) (s i) (t i)) ^ 2) := by
  unfold w2G w2E
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb := w2B_sq (hlam i) (hs i)
  have hc := w2C_sq (hlam i) (ht i) (s := s i)
  nlinarith

theorem w2_gap_nonneg {d : ℕ} {lam r s t : Fin d → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    0 ≤ w2G lam r s - w2E lam s t := by
  rw [w2_gap_eq hlam hs ht]
  exact Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Monotonicity of `v ↦ √(G - v) - √(P - v)` on `E ≤ v ≤ P < G`. -/
theorem w2_sqrt_diff_mono {G P E v : ℝ} (hEv : E ≤ v) (hvP : v ≤ P) (hPG : P < G) :
    Real.sqrt (G - E) - Real.sqrt (P - E) ≤ Real.sqrt (G - v) - Real.sqrt (P - v) := by
  have hGP_pos : 0 < G - P := by linarith
  have hdE : 0 < Real.sqrt (G - E) + Real.sqrt (P - E) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)
  have hdv : 0 < Real.sqrt (G - v) + Real.sqrt (P - v) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)
  have h1 : Real.sqrt (G - E) - Real.sqrt (P - E) =
      (G - P) / (Real.sqrt (G - E) + Real.sqrt (P - E)) := by
    field_simp
    have hsq1 : Real.sqrt (G - E) ^ 2 = G - E := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt (P - E) ^ 2 = P - E := Real.sq_sqrt (by linarith)
    nlinarith
  have h2 : Real.sqrt (G - v) - Real.sqrt (P - v) =
      (G - P) / (Real.sqrt (G - v) + Real.sqrt (P - v)) := by
    field_simp
    have hsq1 : Real.sqrt (G - v) ^ 2 = G - v := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt (P - v) ^ 2 = P - v := Real.sq_sqrt (by linarith)
    nlinarith
  rw [h1, h2]
  have hle : Real.sqrt (G - v) + Real.sqrt (P - v) ≤ Real.sqrt (G - E) + Real.sqrt (P - E) :=
    add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
  exact div_le_div_of_nonneg_left (le_of_lt hGP_pos) hdv hle

/-- Strict penalty when `0 < E ≤ P < G`:
`√(G - E) - √(P - E) > √G - √P > 0`. -/
theorem w2_strict_penalty {G P E : ℝ} (hE : 0 < E) (hEP : E ≤ P) (hPG : P < G) :
    Real.sqrt G - Real.sqrt P < Real.sqrt (G - E) - Real.sqrt (P - E) ∧
    0 < Real.sqrt G - Real.sqrt P := by
  have hGP_pos : 0 < G - P := by linarith
  have hd0 : 0 < Real.sqrt G + Real.sqrt P :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)
  have hdE : 0 < Real.sqrt (G - E) + Real.sqrt (P - E) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg _)
  have h1 : Real.sqrt G - Real.sqrt P = (G - P) / (Real.sqrt G + Real.sqrt P) := by
    field_simp
    have hsq1 : Real.sqrt G ^ 2 = G := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt P ^ 2 = P := Real.sq_sqrt (by linarith)
    nlinarith
  have h2 : Real.sqrt (G - E) - Real.sqrt (P - E) =
      (G - P) / (Real.sqrt (G - E) + Real.sqrt (P - E)) := by
    field_simp
    have hsq1 : Real.sqrt (G - E) ^ 2 = G - E := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt (P - E) ^ 2 = P - E := Real.sq_sqrt (by linarith)
    nlinarith
  constructor
  · rw [h1, h2]
    have hlt : Real.sqrt (G - E) + Real.sqrt (P - E) < Real.sqrt G + Real.sqrt P := by
      have ha : Real.sqrt (G - E) < Real.sqrt G := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      have hb : Real.sqrt (P - E) ≤ Real.sqrt P := Real.sqrt_le_sqrt (by linarith)
      linarith
    exact div_lt_div_of_pos_left hGP_pos hdE hlt
  · rw [h1]
    exact div_pos hGP_pos hd0

/-- The triangle-inequality deduction at the heart of Theorem 1's converse:
given nonnegative `t_norm, a_norm, diff_norm` with `a_norm ≤ t_norm + diff_norm`,
`a_norm² ≥ G - v`, `diff_norm² ≤ P - v`, and `E ≤ v ≤ P`, we have
`t_norm² ≥ [√(G - E) - √(P - E)]₊²`. -/
theorem w2_triangle_sq_bound {G P E v t_norm a_norm diff_norm : ℝ}
    (ht : 0 ≤ t_norm) (hEv : E ≤ v) (hvP : v ≤ P)
    (htri : a_norm ≤ t_norm + diff_norm)
    (ha : G - v ≤ a_norm ^ 2) (hd : diff_norm ^ 2 ≤ P - v)
    (ha_nn : 0 ≤ a_norm) (hd_nn : 0 ≤ diff_norm) :
    (max (Real.sqrt (G - E) - Real.sqrt (P - E)) 0) ^ 2 ≤ t_norm ^ 2 := by
  by_cases hPG : P < G
  · have h1 : Real.sqrt (G - v) ≤ a_norm := by
      rw [← Real.sqrt_sq ha_nn]
      exact Real.sqrt_le_sqrt ha
    have h2 : diff_norm ≤ Real.sqrt (P - v) := by
      rw [← Real.sqrt_sq hd_nn]
      exact Real.sqrt_le_sqrt hd
    have hmono := w2_sqrt_diff_mono hEv hvP hPG
    have hdiff_pos : 0 ≤ Real.sqrt (G - E) - Real.sqrt (P - E) := by
      have : Real.sqrt (P - E) ≤ Real.sqrt (G - E) := Real.sqrt_le_sqrt (by linarith)
      linarith
    rw [max_eq_left hdiff_pos]
    have hle : Real.sqrt (G - E) - Real.sqrt (P - E) ≤ t_norm := by linarith
    nlinarith
  · push_neg at hPG
    have hdiff_np : Real.sqrt (G - E) - Real.sqrt (P - E) ≤ 0 := by
      have : Real.sqrt (G - E) ≤ Real.sqrt (P - E) := Real.sqrt_le_sqrt (by linarith)
      linarith
    rw [max_eq_right hdiff_np]
    nlinarith [sq_nonneg t_norm]

/-- Simplex sum equivalence from Theorem 1:
`(∃ s, t ≥ 0, ∑ s ≤ S, ∑ t ≤ R_d, u = s + t) ↔ u ≥ 0 ∧ ∑ u ≤ S + R_d`. -/
theorem w2_simplex_sum_iff {d : ℕ} {S Rd : ℝ} (hS : 0 ≤ S) (hRd : 0 ≤ Rd) (u : Fin d → ℝ) :
    (∃ s t : Fin d → ℝ, (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ t i) ∧
      (∑ i, s i) ≤ S ∧ (∑ i, t i) ≤ Rd ∧ (∀ i, u i = s i + t i)) ↔
    ((∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ S + Rd) := by
  constructor
  · rintro ⟨s, t, hs, ht, hsS, htR, hu⟩
    refine ⟨fun i => by rw [hu i]; linarith [hs i, ht i], ?_⟩
    calc ∑ i, u i = ∑ i, (s i + t i) := Finset.sum_congr rfl fun i _ => hu i
      _ = (∑ i, s i) + (∑ i, t i) := Finset.sum_add_distrib
      _ ≤ S + Rd := add_le_add hsS htR
  · rintro ⟨hu, hsum⟩
    by_cases h0 : S + Rd = 0
    · have hS0 : S = 0 := by linarith
      have hRd0 : Rd = 0 := by linarith
      have hui : ∀ i, u i = 0 := by
        intro i
        have hle : u i ≤ ∑ j : Fin d, u j :=
          Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i)
        linarith [hu i]
      refine ⟨0, 0, fun _ => le_rfl, fun _ => le_rfl, by simp [hS0], by simp [hRd0], ?_⟩
      intro i; simp [hui i]
    · have hpos : 0 < S + Rd := lt_of_le_of_ne (add_nonneg hS hRd) (Ne.symm h0)
      refine ⟨fun i => S / (S + Rd) * u i, fun i => Rd / (S + Rd) * u i,
        fun i => mul_nonneg (div_nonneg hS (le_of_lt hpos)) (hu i),
        fun i => mul_nonneg (div_nonneg hRd (le_of_lt hpos)) (hu i), ?_, ?_, ?_⟩
      · rw [← Finset.mul_sum]
        calc S / (S + Rd) * ∑ i, u i ≤ S / (S + Rd) * (S + Rd) :=
              mul_le_mul_of_nonneg_left hsum (div_nonneg hS (le_of_lt hpos))
          _ = S := by field_simp
      · rw [← Finset.mul_sum]
        calc Rd / (S + Rd) * ∑ i, u i ≤ Rd / (S + Rd) * (S + Rd) :=
              mul_le_mul_of_nonneg_left hsum (div_nonneg hRd (le_of_lt hpos))
          _ = Rd := by field_simp
      · intro i
        have hadd : S / (S + Rd) + Rd / (S + Rd) = 1 := by field_simp
        change u i = S / (S + Rd) * u i + Rd / (S + Rd) * u i
        rw [← add_mul, hadd, one_mul]

/-- Exact feasibility characterization in Theorem 1:
the rate-allocation program is feasible iff `D_RD^Gauss(S + R_d) ≤ P`. -/
theorem w2_feasibility_iff {d : ℕ} {lam : Fin d → ℝ} {R Rc Rd P : ℝ}
    (hlam : ∀ i, 0 < lam i) (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) :
    (∃ r s t : Fin d → ℝ, w2Feasible lam R Rc Rd P r s t) ↔
      gaussDR lam (R + Rc + Rd) ≤ P := by
  set S := R + Rc
  have hS : 0 ≤ S := add_nonneg hR hRc
  have hset_bdd : BddBelow { val : ℝ | ∃ u : Fin d → ℝ, (∀ i, 0 ≤ u i) ∧
      (∑ i, u i) ≤ S + Rd ∧ val = ∑ i : Fin d, lam i * (2 : ℝ) ^ (-(2 * u i)) } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, -, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hlam i)) (le_of_lt (rpow_neg_two_pos _))
  -- Compactness gives attainment of `gaussDR`
  have hattain : ∃ u0 : Fin d → ℝ, (∀ i, 0 ≤ u0 i) ∧ (∑ i, u0 i) ≤ S + Rd ∧
      ∑ i : Fin d, lam i * (2 : ℝ) ^ (-(2 * u0 i)) = gaussDR lam (S + Rd) := by
    let K : Set (Fin d → ℝ) := { u | (∀ i, 0 ≤ u i) ∧ (∑ i, u i) ≤ S + Rd }
    have hK_ne : K.Nonempty := ⟨0, fun _ => le_rfl, by simp [add_nonneg hS hRd]⟩
    have hK_closed : IsClosed K := by
      have h1 : IsClosed { u : Fin d → ℝ | ∀ i, 0 ≤ u i } := by
        simpa only [Set.ofPred_forall] using isClosed_iInter fun i =>
          isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { u : Fin d → ℝ | (∑ i, u i) ≤ S + Rd } :=
        isClosed_le (by fun_prop) continuous_const
      exact h1.inter h2
    have hK_bdd : Bornology.IsBounded K := by
      refine isBounded_iff_forall_norm_le.mpr ⟨S + Rd, ?_⟩
      rintro u ⟨hu, hsum⟩
      rw [pi_norm_le_iff_of_nonneg (add_nonneg hS hRd)]
      intro i
      rw [Real.norm_of_nonneg (hu i)]
      exact (Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i)).trans hsum
    have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
    let f : (Fin d → ℝ) → ℝ := fun u => ∑ i : Fin d, lam i * (2 : ℝ) ^ (-(2 * u i))
    have hf_cont : Continuous f := by
      unfold f
      fun_prop
    obtain ⟨u0, hu0K, hu0min⟩ := hK_comp.exists_isMinOn hK_ne hf_cont.continuousOn
    refine ⟨u0, hu0K.1, hu0K.2, ?_⟩
    apply le_antisymm
    · refine le_csInf ?_ ?_
      · exact ⟨f u0, u0, hu0K.1, hu0K.2, rfl⟩
      · rintro _ ⟨u, hu, hsum, rfl⟩
        exact hu0min ⟨hu, hsum⟩
    · exact csInf_le hset_bdd ⟨u0, hu0K.1, hu0K.2, rfl⟩
  constructor
  · rintro ⟨r, s, t, -, hs, ht, -, hsS, htR, hEP⟩
    obtain ⟨hu, hsum⟩ := (w2_simplex_sum_iff hS hRd (fun i => s i + t i)).mp
      ⟨s, t, hs, ht, hsS, htR, fun _ => rfl⟩
    exact (csInf_le hset_bdd ⟨fun i => s i + t i, hu, hsum, rfl⟩).trans hEP
  · intro hle
    obtain ⟨u0, hu0, hsum0, heq0⟩ := hattain
    obtain ⟨s, t, hs, ht, hsS, htR, hu⟩ := (w2_simplex_sum_iff hS hRd u0).mpr ⟨hu0, hsum0⟩
    refine ⟨0, s, t, fun _ => le_rfl, hs, ht, by simp [hR], hsS, htR, ?_⟩
    unfold w2E
    have hEeq : (∑ i : Fin d, lam i * (2 : ℝ) ^ (-(2 * (s i + t i)))) =
        ∑ i : Fin d, lam i * (2 : ℝ) ^ (-(2 * u0 i)) :=
      Finset.sum_congr rfl fun i _ => by rw [hu i]
    rw [hEeq, heq0]
    exact hle

/-- Single-letter cost identities in Theorem 1 (eq. `eq:w2-single-letter-costs`). -/
theorem w2_single_letter_costs {F E G P : ℝ} (hEG : E ≤ G) (hEP : E ≤ P) :
    let θ := if E < G then min 1 (Real.sqrt ((P - E) / (G - E))) else 1
    (0 ≤ θ ∧ θ ≤ 1) ∧
    F + (1 - θ) ^ 2 * (G - E) = F + (max (Real.sqrt (G - E) - Real.sqrt (P - E)) 0) ^ 2 ∧
    E + θ ^ 2 * (G - E) ≤ P := by
  dsimp only
  split_ifs with hlt
  · have hGE_pos : 0 < G - E := by linarith
    have hratio_nn : 0 ≤ (P - E) / (G - E) := div_nonneg (by linarith) (le_of_lt hGE_pos)
    have hsq_ratio : Real.sqrt ((P - E) / (G - E)) =
        Real.sqrt (P - E) / Real.sqrt (G - E) := Real.sqrt_div (by linarith) _
    have hsGE_pos : 0 < Real.sqrt (G - E) := Real.sqrt_pos.mpr hGE_pos
    refine ⟨⟨le_min (by norm_num) (Real.sqrt_nonneg _), min_le_left _ _⟩, ?_, ?_⟩
    · by_cases hPG : P ≤ G
      · have hle1 : Real.sqrt ((P - E) / (G - E)) ≤ 1 := by
          rw [hsq_ratio, div_le_one hsGE_pos]
          exact Real.sqrt_le_sqrt (by linarith)
        rw [min_eq_right hle1, hsq_ratio]
        have hdiff_nn : 0 ≤ Real.sqrt (G - E) - Real.sqrt (P - E) := by
          linarith [Real.sqrt_le_sqrt (show P - E ≤ G - E by linarith)]
        rw [max_eq_left hdiff_nn]
        congr 1
        have hsq : Real.sqrt (G - E) ^ 2 = G - E := Real.sq_sqrt (le_of_lt hGE_pos)
        field_simp
        nlinarith [hsq]
      · push_neg at hPG
        have hge1 : 1 ≤ Real.sqrt ((P - E) / (G - E)) := by
          rw [hsq_ratio, one_le_div hsGE_pos]
          exact Real.sqrt_le_sqrt (by linarith)
        rw [min_eq_left hge1]
        have hdiff_np : Real.sqrt (G - E) - Real.sqrt (P - E) ≤ 0 := by
          linarith [Real.sqrt_le_sqrt (show G - E ≤ P - E by linarith)]
        rw [max_eq_right hdiff_np]
        ring
    · have hle : min 1 (Real.sqrt ((P - E) / (G - E))) ≤ Real.sqrt ((P - E) / (G - E)) :=
        min_le_right _ _
      have hsq : (min 1 (Real.sqrt ((P - E) / (G - E)))) ^ 2 ≤ (P - E) / (G - E) := by
        have hmin_nn : 0 ≤ min 1 (Real.sqrt ((P - E) / (G - E))) :=
          le_min (by norm_num) (Real.sqrt_nonneg _)
        calc (min 1 (Real.sqrt ((P - E) / (G - E)))) ^ 2
            ≤ (Real.sqrt ((P - E) / (G - E))) ^ 2 := by nlinarith
          _ = (P - E) / (G - E) := Real.sq_sqrt hratio_nn
      calc E + (min 1 (Real.sqrt ((P - E) / (G - E)))) ^ 2 * (G - E)
          ≤ E + ((P - E) / (G - E)) * (G - E) := by
            nlinarith
        _ = P := by field_simp; ring
  · have heq : G = E := le_antisymm (not_lt.mp hlt) hEG
    rw [heq]
    refine ⟨⟨by norm_num, le_rfl⟩, ?_, by linarith⟩
    have hnn : 0 ≤ Real.sqrt (P - E) := Real.sqrt_nonneg _
    simp

/-- Scalar `W₂²` parameters (Corollary 1). -/
noncomputable def scalarW2F (σ2 R : ℝ) : ℝ := σ2 * (2 : ℝ) ^ (-(2 * R))
noncomputable def scalarW2E (σ2 R Rc Rd : ℝ) : ℝ := σ2 * (2 : ℝ) ^ (-(2 * (R + Rc + Rd)))
noncomputable def scalarW2G (σ2 R Rc : ℝ) : ℝ :=
  σ2 * (2 - (2 : ℝ) ^ (-(2 * R)) -
    2 * Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * R))) * (1 - (2 : ℝ) ^ (-(2 * (R + Rc))))))

lemma scalarW2_gap_nonneg {σ2 R Rc Rd : ℝ} (hσ : 0 < σ2) (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) :
    scalarW2E σ2 R Rc Rd ≤ scalarW2G σ2 R Rc := by
  have h := w2_gap_nonneg (lam := fun _ : Fin 1 => σ2) (r := fun _ => R)
    (s := fun _ => R + Rc) (t := fun _ => Rd)
    (fun _ => le_of_lt hσ) (fun _ => add_nonneg hR hRc) (fun _ => hRd)
  have hG : w2G (fun _ : Fin 1 => σ2) (fun _ => R) (fun _ => R + Rc) = scalarW2G σ2 R Rc := by
    unfold w2G scalarW2G w2A w2B
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
    rw [Real.sq_sqrt (mul_nonneg (le_of_lt hσ) (by linarith [rpow_neg_two_le_one hR]))]
    have hmul : Real.sqrt (σ2 * (1 - (2 : ℝ) ^ (-(2 * R)))) *
        Real.sqrt (σ2 * (1 - (2 : ℝ) ^ (-(2 * (R + Rc))))) =
        σ2 * Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * R))) * (1 - (2 : ℝ) ^ (-(2 * (R + Rc))))) := by
      rw [← Real.sqrt_mul (mul_nonneg (le_of_lt hσ) (by linarith [rpow_neg_two_le_one hR]))]
      have : σ2 * (1 - (2 : ℝ) ^ (-(2 * R))) * (σ2 * (1 - (2 : ℝ) ^ (-(2 * (R + Rc))))) =
          σ2 ^ 2 * ((1 - (2 : ℝ) ^ (-(2 * R))) * (1 - (2 : ℝ) ^ (-(2 * (R + Rc))))) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg σ2), Real.sqrt_sq (le_of_lt hσ)]
    rw [mul_assoc, hmul]; ring
  have hE : w2E (fun _ : Fin 1 => σ2) (fun _ => R + Rc) (fun _ => Rd) = scalarW2E σ2 R Rc Rd := by
    unfold w2E scalarW2E
    simp
  linarith

/-- Corollary 1(a): `D*_W2(R, R_c, R_d, P) = F ↔ P ≥ G` (for `P ≥ E`). -/
theorem cor_scalar_w2_a {σ2 R Rc Rd P : ℝ} (hσ : 0 < σ2) (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hEP : scalarW2E σ2 R Rc Rd ≤ P) :
    scalarW2F σ2 R + (max (Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) -
      Real.sqrt (P - scalarW2E σ2 R Rc Rd)) 0) ^ 2 = scalarW2F σ2 R ↔
    scalarW2G σ2 R Rc ≤ P := by
  have hEG := scalarW2_gap_nonneg hσ hR hRc hRd
  constructor
  · intro heq
    have hsq : (max (Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) -
        Real.sqrt (P - scalarW2E σ2 R Rc Rd)) 0) ^ 2 = 0 := by linarith
    have hm : max (Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) -
        Real.sqrt (P - scalarW2E σ2 R Rc Rd)) 0 = 0 := sq_eq_zero_iff.mp hsq
    have hle : Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) ≤
        Real.sqrt (P - scalarW2E σ2 R Rc Rd) := by
      have hsub : Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) -
          Real.sqrt (P - scalarW2E σ2 R Rc Rd) ≤ 0 := by
        calc Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) -
              Real.sqrt (P - scalarW2E σ2 R Rc Rd)
            ≤ max (Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) -
              Real.sqrt (P - scalarW2E σ2 R Rc Rd)) 0 := le_max_left _ _
          _ = 0 := hm
      linarith
    have hle' := (Real.sqrt_le_sqrt_iff (show 0 ≤ P - scalarW2E σ2 R Rc Rd by linarith)).mp hle
    linarith
  · intro hGP
    have hle : Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) ≤
        Real.sqrt (P - scalarW2E σ2 R Rc Rd) := Real.sqrt_le_sqrt (by linarith)
    rw [max_eq_right (by linarith)]; ring

/-- Corollary 1(b): strict finite-`R_d` penalty for every `E ≤ P < G`. -/
theorem cor_scalar_w2_b {σ2 R Rc Rd P : ℝ} (hσ : 0 < σ2)
    (hEP : scalarW2E σ2 R Rc Rd ≤ P) (hPG : P < scalarW2G σ2 R Rc) :
    scalarW2F σ2 R + (max (Real.sqrt (scalarW2G σ2 R Rc) - Real.sqrt P) 0) ^ 2 <
    scalarW2F σ2 R + (max (Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) -
      Real.sqrt (P - scalarW2E σ2 R Rc Rd)) 0) ^ 2 := by
  have hE_pos : 0 < scalarW2E σ2 R Rc Rd := mul_pos hσ (rpow_neg_two_pos _)
  obtain ⟨hlt, hpos⟩ := w2_strict_penalty hE_pos hEP hPG
  rw [max_eq_left (le_of_lt hpos), max_eq_left (le_of_lt (hpos.trans hlt))]
  nlinarith

/-- Corollary 1(c): at `R_d = 0`, `G - E = σ² (√(1 - 2^(-2S)) - √(1 - 2^(-2R)))²`,
and at `R_c = R_d = 0`, `E = G = F`. -/
theorem cor_scalar_w2_c {σ2 R Rc : ℝ} (hσ : 0 < σ2) (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    scalarW2G σ2 R Rc - scalarW2E σ2 R Rc 0 =
      σ2 * (Real.sqrt (1 - (2 : ℝ) ^ (-(2 * (R + Rc)))) -
        Real.sqrt (1 - (2 : ℝ) ^ (-(2 * R)))) ^ 2 ∧
    (Rc = 0 → scalarW2E σ2 R 0 0 = scalarW2F σ2 R ∧ scalarW2G σ2 R 0 = scalarW2F σ2 R) := by
  have h1 : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * R)) := by linarith [rpow_neg_two_le_one hR]
  have h2 : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * (R + Rc))) := by
    linarith [rpow_neg_two_le_one (add_nonneg hR hRc)]
  constructor
  · unfold scalarW2G scalarW2E
    rw [add_zero]
    have hmul : Real.sqrt (1 - (2 : ℝ) ^ (-(2 * (R + Rc)))) *
        Real.sqrt (1 - (2 : ℝ) ^ (-(2 * R))) =
        Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * R))) * (1 - (2 : ℝ) ^ (-(2 * (R + Rc))))) := by
      rw [mul_comm, ← Real.sqrt_mul h1]
    rw [sub_sq, Real.sq_sqrt h2, Real.sq_sqrt h1, mul_assoc, hmul]
    ring
  · intro hRc0
    subst hRc0
    unfold scalarW2E scalarW2G scalarW2F
    simp only [add_zero]
    rw [Real.sqrt_mul_self h1]
    exact ⟨trivial, by ring⟩

end GaussW2Algebra

/-! ### 2. Normalized Reverse KL: `φ₂`, Scalar Formula, Separation & Sub-MMSE Shrinkage -/

section ScalarRKL

/-- Gaussian variance-ratio KL penalty in bits: `φ₂(γ) = (γ - 1 - ln γ) / (2 ln 2)`. -/
noncomputable def phi2 (γ : ℝ) : ℝ := (γ - 1 - Real.log γ) / (2 * Real.log 2)

lemma log_two_pos_rkl : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- `φ₂(γ) ≥ 0` for all `γ > 0`, with equality iff `γ = 1`. -/
theorem phi2_nonneg {γ : ℝ} (hγ : 0 < γ) : 0 ≤ phi2 γ := by
  unfold phi2
  apply div_nonneg _ (by positivity [log_two_pos_rkl])
  linarith [Real.log_le_sub_one_of_pos hγ]

theorem phi2_eq_zero_iff {γ : ℝ} (hγ : 0 < γ) : phi2 γ = 0 ↔ γ = 1 := by
  unfold phi2
  have hd : 0 < 2 * Real.log 2 := by positivity [log_two_pos_rkl]
  rw [div_eq_zero_iff]
  simp only [ne_of_gt hd, or_false]
  constructor
  · intro h
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos hγ hne
    linarith
  · rintro rfl; simp

/-- `φ₂(γ) = 0` at `γ = 1`. -/
theorem phi2_one : phi2 1 = 0 := by simp [phi2]

/-- Core identity relating `2^(-2(S + P - φ₂(γ)))` to `γ⁻¹ e^(γ - 1) 2^(-2(S + P))`. -/
theorem rpow_two_neg_phi2 {γ S P : ℝ} (hγ : 0 < γ) :
    (2 : ℝ) ^ (-(2 * (S + P - phi2 γ))) =
      γ⁻¹ * Real.exp (γ - 1) * (2 : ℝ) ^ (-(2 * (S + P))) := by
  have hln2 : 0 < Real.log 2 := log_two_pos_rkl
  have hexp_eq : ∀ x : ℝ, (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := fun x => by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [hexp_eq, hexp_eq]
  have harg : -(2 * (S + P - phi2 γ)) * Real.log 2 =
      -Real.log γ + (γ - 1) + -(2 * (S + P)) * Real.log 2 := by
    unfold phi2; field_simp; ring
  rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hγ]

/-- Scalar RKL inner variance function `g(γ) = γ - e^(γ - 1) 2^(-2(S + P))`. -/
noncomputable def rklG (S P γ : ℝ) : ℝ :=
  γ - Real.exp (γ - 1) * (2 : ℝ) ^ (-(2 * (S + P)))

/-- Scalar RKL objective (normalized by `σ²`): `f(γ) = 1 + γ - 2 √((1 - 2^(-2R)) g(γ))`. -/
noncomputable def rklF (R Rc P γ : ℝ) : ℝ :=
  1 + γ - 2 * Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * R))) * rklG (R + Rc) P γ)

/-- Automatic nonnegativity in Corollary 2: on `{γ > 0 : φ₂(γ) ≤ P}`,
`g(γ) = γ (1 - 2^(-2(S + P - φ₂(γ)))) ≥ 0` (and `> 0` whenever `S > 0`). -/
theorem rklG_eq_mul {S P γ : ℝ} (hγ : 0 < γ) :
    rklG S P γ = γ * (1 - (2 : ℝ) ^ (-(2 * (S + P - phi2 γ)))) := by
  unfold rklG
  rw [rpow_two_neg_phi2 hγ]
  field_simp

theorem rklG_nonneg {S P γ : ℝ} (hγ : 0 < γ) (hS : 0 ≤ S) (hphi : phi2 γ ≤ P) :
    0 ≤ rklG S P γ := by
  rw [rklG_eq_mul hγ]
  exact mul_nonneg (le_of_lt hγ) (by linarith [rpow_neg_two_le_one (show 0 ≤ S + P - phi2 γ by linarith)])

theorem rklG_pos {S P γ : ℝ} (hγ : 0 < γ) (hS : 0 < S) (hphi : phi2 γ ≤ P) :
    0 < rklG S P γ := by
  rw [rklG_eq_mul hγ]
  apply mul_pos hγ
  have hlt : (2 : ℝ) ^ (-(2 * (S + P - phi2 γ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  linarith

/-- `φ₂` is strictly decreasing on `(0, 1]` and strictly increasing on `[1, ∞)`. -/
theorem phi2_strictAntiOn : StrictAntiOn phi2 (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ ?_
  · intro x hx
    unfold phi2
    exact (((continuousAt_id.sub continuousAt_const).sub
      (Real.continuousAt_log (ne_of_gt hx.1))).div_const _).continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hderiv : HasDerivAt phi2 ((1 - x⁻¹) / (2 * Real.log 2)) x := by
      unfold phi2
      exact (((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log (ne_of_gt hx.1))).div_const _
    rw [hderiv.deriv]
    apply div_neg_of_neg_of_pos _ (by positivity [log_two_pos_rkl])
    have : 1 < x⁻¹ := one_lt_inv_iff₀.mpr ⟨hx.1, hx.2⟩
    linarith

theorem phi2_strictMonoOn : StrictMonoOn phi2 (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx
    unfold phi2
    exact (((continuousAt_id.sub continuousAt_const).sub
      (Real.continuousAt_log (ne_of_gt hx_pos))).div_const _).continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := one_pos.trans hx
    have hderiv : HasDerivAt phi2 ((1 - x⁻¹) / (2 * Real.log 2)) x := by
      unfold phi2
      exact (((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log (ne_of_gt hx_pos))).div_const _
    rw [hderiv.deriv]
    apply div_pos _ (by positivity [log_two_pos_rkl])
    have : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    linarith

/-- The feasible set `{γ > 0 : φ₂(γ) ≤ P}` is compact and nonempty for all `P ≥ 0`. -/
theorem phi2_sublevel_compact {P : ℝ} (hP : 0 ≤ P) :
    IsCompact { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P } ∧ { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P }.Nonempty := by
  have hne : { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P }.Nonempty := ⟨1, one_pos, by rwa [phi2_one]⟩
  -- Explicit positive lower and upper bounds:
  -- For `γ > 0`: `φ₂(γ) ≥ (γ - 1 - √γ) / (2 ln 2)` and `φ₂(γ) ≥ (-1 - ln γ) / (2 ln 2)`.
  let lo := Real.exp (-(2 * Real.log 2 * P + 1))
  let hi := 2 * (2 * Real.log 2 * P + 2)
  have hlo_pos : 0 < lo := Real.exp_pos _
  have hsub : { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P } ⊆ Icc lo hi := by
    intro γ ⟨hγ, hphi⟩
    have hd : 0 < 2 * Real.log 2 := by positivity [log_two_pos_rkl]
    have hraw : γ - 1 - Real.log γ ≤ 2 * Real.log 2 * P := by
      linarith [(div_le_iff₀ hd).mp hphi]
    constructor
    · -- `-ln γ ≤ 2 ln 2 * P + 1` since `γ > 0`
      have hlog_ge : -(2 * Real.log 2 * P + 1) ≤ Real.log γ := by linarith
      calc lo = Real.exp (-(2 * Real.log 2 * P + 1)) := rfl
        _ ≤ Real.exp (Real.log γ) := Real.exp_le_exp.mpr hlog_ge
        _ = γ := Real.exp_log hγ
    · -- `ln γ = 2 ln(√γ) ≤ 2(√γ - 1) ≤ γ / 2 + 0`, so `γ/2 - 1 ≤ 2 ln 2 P`
      have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
      have hlog_le : Real.log γ ≤ γ / 2 + 0 := by
        have h1 : Real.log γ = 2 * Real.log (Real.sqrt γ) := by
          rw [Real.log_sqrt (le_of_lt hγ)]; ring
        have h2 : Real.log (Real.sqrt γ) ≤ Real.sqrt γ - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
        have h3 : (Real.sqrt γ - 2) ^ 2 ≥ 0 := sq_nonneg _
        have h4 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt (le_of_lt hγ)
        nlinarith
      linarith
  have hclosed : IsClosed { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P } := by
    have heq : { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P } =
        Icc lo hi ∩ phi2 ⁻¹' Iic P := by
      ext γ
      constructor
      · intro h; exact ⟨hsub h, h.2⟩
      · rintro ⟨⟨hl, _⟩, hphi⟩; exact ⟨lt_of_lt_of_le hlo_pos hl, hphi⟩
    rw [heq]
    have hcont : ContinuousOn phi2 (Icc lo hi) := fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le hlo_pos hx.1
      unfold phi2
      exact (((continuousAt_id.sub continuousAt_const).sub
        (Real.continuousAt_log (ne_of_gt hx_pos))).div_const _).continuousWithinAt
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  exact ⟨isCompact_Icc.of_isClosed_subset hclosed (fun γ h => hsub h), hne⟩

/-- Corollary 2(a): exact unit conversion between bits and nats matching Xie et al. (2026, eq. (15)).
With `R_nat = R ln 2`, `Rc_nat = Rc ln 2`, `P_nat = P ln 2`, `φ₂_nat(γ) = (γ - 1 - ln γ)/2`,
we have `φ₂(γ) ≤ P ↔ φ₂_nat(γ) ≤ P_nat` and `2^(-2(R+Rc+P)) = e^(-2(R_nat+Rc_nat+P_nat))`. -/
theorem cor_scalar_rkl_a_units (R Rc P γ : ℝ) :
    let ln2 := Real.log 2
    (phi2 γ ≤ P ↔ (γ - 1 - Real.log γ) / 2 ≤ P * ln2) ∧
    (2 : ℝ) ^ (-(2 * (R + Rc + P))) = Real.exp (-(2 * (R * ln2 + Rc * ln2 + P * ln2))) ∧
    (1 - (2 : ℝ) ^ (-(2 * R))) = 1 - Real.exp (-(2 * (R * ln2))) := by
  dsimp only
  have hln2 : 0 < Real.log 2 := log_two_pos_rkl
  have hexp : ∀ x : ℝ, (2 : ℝ) ^ (-(2 * x)) = Real.exp (-(2 * (x * Real.log 2))) := fun x => by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold phi2
    rw [div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · rw [hexp]; congr 1; ring
  · rw [hexp]

/-- Scalar RKL optimal value (normalized by `σ²`). -/
noncomputable def scalarRklOpt (R Rc P : ℝ) : ℝ :=
  sInf (rklF R Rc P '' { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P })

/-- Scalar RKL optimal value at `R_c = ∞`:
`min_{γ > 0, φ₂(γ) ≤ P} {1 + γ - 2 √((1 - 2^(-2R)) γ)}`. -/
noncomputable def scalarRklOptInf (R P : ℝ) : ℝ :=
  sInf ((fun γ => 1 + γ - 2 * Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * R))) * γ)) ''
    { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P })

/-- Corollary 2(b): perpetual strict separation `D*_RKL(R, R_c, P) > D*_RKL(R, ∞, P)` for
every `R > 0`, finite `R_c ≥ 0`, and finite `P ≥ 0`, plus the classical threshold at `R_c = ∞`. -/
theorem cor_scalar_rkl_b_separation {R Rc P : ℝ} (hR : 0 < R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P) :
    scalarRklOptInf R P < scalarRklOpt R Rc P ∧
    (phi2 (1 - (2 : ℝ) ^ (-(2 * R))) ≤ P →
      scalarRklOptInf R P = (2 : ℝ) ^ (-(2 * R))) := by
  have hS : 0 < R + Rc := by linarith
  have ha2_pos : 0 < 1 - (2 : ℝ) ^ (-(2 * R)) := by
    have : (2 : ℝ) ^ (-(2 * R)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  obtain ⟨hcomp, hne⟩ := phi2_sublevel_compact hP
  have hg_cont : ContinuousOn (rklG (R + Rc) P) { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P } :=
    (continuous_id.sub ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
      continuous_const)).continuousOn
  have hf_cont : ContinuousOn (rklF R Rc P) { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P } :=
    (continuous_const.add continuous_id).continuousOn.sub
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.mul hg_cont)))
  obtain ⟨γs, hγs_mem, hγs_min⟩ := hcomp.exists_isMinOn hne hf_cont
  have hopt_eq : scalarRklOpt R Rc P = rklF R Rc P γs := by
    apply le_antisymm
    · exact csInf_le ((hcomp.image_of_continuousOn hf_cont).bddBelow) ⟨γs, hγs_mem, rfl⟩
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨γ, hγ, rfl⟩
      exact hγs_min hγ
  let fInf : ℝ → ℝ := fun γ => 1 + γ - 2 * Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * R))) * γ)
  have hfInf_cont : ContinuousOn fInf { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P } :=
    (continuous_const.add continuous_id).continuousOn.sub
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.mul continuousOn_id)))
  constructor
  · have hle_inf : scalarRklOptInf R P ≤ fInf γs :=
      csInf_le ((hcomp.image_of_continuousOn hfInf_cont).bddBelow) ⟨γs, hγs_mem, rfl⟩
    have hlt : fInf γs < rklF R Rc P γs := by
      unfold fInf rklF
      have hg_lt : rklG (R + Rc) P γs < γs := by
        unfold rklG
        have : 0 < Real.exp (γs - 1) * (2 : ℝ) ^ (-(2 * (R + Rc + P))) :=
          mul_pos (Real.exp_pos _) (rpow_neg_two_pos _)
        linarith
      have hg_nn : 0 ≤ rklG (R + Rc) P γs := rklG_nonneg hγs_mem.1 (le_of_lt hS) hγs_mem.2
      have hsq_lt : Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * R))) * rklG (R + Rc) P γs) <
          Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * R))) * γs) :=
        Real.sqrt_lt_sqrt (mul_nonneg (le_of_lt ha2_pos) hg_nn)
          (mul_lt_mul_of_pos_left hg_lt ha2_pos)
      linarith
    linarith
  · intro hfeas
    set a2 := 1 - (2 : ℝ) ^ (-(2 * R))
    apply le_antisymm
    · have hle := csInf_le ((hcomp.image_of_continuousOn hfInf_cont).bddBelow)
        ⟨a2, ⟨ha2_pos, hfeas⟩, rfl⟩
      have hval : fInf a2 = (2 : ℝ) ^ (-(2 * R)) := by
        dsimp only [fInf]
        rw [Real.sqrt_mul_self (le_of_lt ha2_pos)]
        dsimp only [a2]; ring
      exact hle.trans_eq hval
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨γ, hγ, rfl⟩
      dsimp only [fInf]
      have hsq : Real.sqrt (a2 * γ) = Real.sqrt a2 * Real.sqrt γ := Real.sqrt_mul (le_of_lt ha2_pos) _
      rw [hsq]
      have hsqa : Real.sqrt a2 ^ 2 = a2 := Real.sq_sqrt (le_of_lt ha2_pos)
      have hsqg : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt (le_of_lt hγ.1)
      have hnn : 0 ≤ (Real.sqrt γ - Real.sqrt a2) ^ 2 := sq_nonneg _
      dsimp only [a2] at hsqa hnn ⊢
      nlinarith

private lemma phi2_convexOn_Ioi : ConvexOn ℝ (Ioi (0 : ℝ)) phi2 := by
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) ?_ ?_ ?_ ?_
  · intro z hz
    unfold phi2
    exact (((continuousAt_id.sub continuousAt_const).sub
      (Real.continuousAt_log (ne_of_gt hz))).div_const _).continuousWithinAt
  · intro z hz
    rw [interior_Ioi] at hz
    unfold phi2
    exact ((((hasDerivAt_id z).sub_const 1).sub
      (Real.hasDerivAt_log (ne_of_gt hz))).div_const _).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Ioi] at hz
    have h1 : ∀ w ∈ Ioi (0 : ℝ), deriv phi2 w = (1 - w⁻¹) / (2 * Real.log 2) := fun w hw => by
      unfold phi2
      exact ((((hasDerivAt_id w).sub_const 1).sub
        (Real.hasDerivAt_log (ne_of_gt hw))).div_const _).deriv
    have hd : HasDerivAt (fun w => (1 - w⁻¹) / (2 * Real.log 2))
        ((z ^ 2)⁻¹ / (2 * Real.log 2)) z := by
      have h0 := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_inv (ne_of_gt hz))).div_const
        (2 * Real.log 2)
      convert h0 using 1; ring
    have heq : deriv phi2 =ᶠ[nhds z] fun w => (1 - w⁻¹) / (2 * Real.log 2) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz) h1
    exact (hd.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Ioi] at hz
    have h1 : ∀ w ∈ Ioi (0 : ℝ), deriv phi2 w = (1 - w⁻¹) / (2 * Real.log 2) := fun w hw => by
      unfold phi2
      exact ((((hasDerivAt_id w).sub_const 1).sub
        (Real.hasDerivAt_log (ne_of_gt hw))).div_const _).deriv
    have hd : HasDerivAt (fun w => (1 - w⁻¹) / (2 * Real.log 2))
        ((z ^ 2)⁻¹ / (2 * Real.log 2)) z := by
      have h0 := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_inv (ne_of_gt hz))).div_const
        (2 * Real.log 2)
      convert h0 using 1; ring
    have heq : deriv phi2 =ᶠ[nhds z] fun w => (1 - w⁻¹) / (2 * Real.log 2) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz) h1
    change 0 ≤ deriv (deriv phi2) z
    rw [(hd.congr_of_eventuallyEq heq).deriv]
    positivity [log_two_pos_rkl, hz]

private lemma rklG_strictConcaveOn_Ioi {S P : ℝ} :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (rklG S P) := by
  set c := (2 : ℝ) ^ (-(2 * (S + P)))
  have hc_pos : 0 < c := rpow_neg_two_pos _
  have he_d : ∀ u : ℝ, HasDerivAt (fun x : ℝ => Real.exp (x - 1)) (Real.exp (u - 1)) u := fun u => by
    have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 u := (hasDerivAt_id u).sub_const 1
    exact ((Real.hasDerivAt_exp (u - 1)).comp u hsub).congr_deriv (mul_one _)
  have h1 : ∀ w : ℝ, HasDerivAt (rklG S P) (1 - Real.exp (w - 1) * c) w := fun w =>
    (hasDerivAt_id w).sub ((he_d w).mul_const c)
  have hd1_eq : deriv (rklG S P) = fun w => 1 - Real.exp (w - 1) * c :=
    funext fun w => (h1 w).deriv
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi 0) ?_ ?_
  · exact (continuous_id.sub ((Real.continuous_exp.comp
      (continuous_id.sub continuous_const)).mul continuous_const)).continuousOn
  · intro z _
    have hd2 : HasDerivAt (deriv (rklG S P)) (-(Real.exp (z - 1) * c)) z := by
      rw [hd1_eq]
      exact (((he_d z).mul_const c).const_sub 1)
    change deriv (deriv (rklG S P)) z < 0
    rw [hd2.deriv]
    exact neg_neg_of_pos (mul_pos (Real.exp_pos _) hc_pos)

set_option maxHeartbeats 800000 in
/-- Corollary 2(c): strict convexity of `f(γ)` on `{γ > 0 : φ₂(γ) ≤ P}`, exact derivative sign
at `a² = 1 - 2^(-2R)`, sub-MMSE variance shrinkage `γ* < a²` for `R > 1/2` bit and small `ε`,
and `γ* > a²` for all `R ≤ 1/2` bit. -/
theorem cor_scalar_rkl_c_strictConvexOn {R Rc P : ℝ} (hR : 0 < R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P) :
    StrictConvexOn ℝ { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P } (rklF R Rc P) := by
  set S := R + Rc
  have hS : 0 < S := by linarith
  set a2 := 1 - (2 : ℝ) ^ (-(2 * R))
  have ha2_pos : 0 < a2 := by
    have : (2 : ℝ) ^ (-(2 * R)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  set K := { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P }
  have hK_conv : Convex ℝ K := by
    intro x hx y hy s t hs ht hst
    have hpos : 0 < s * x + t * y := by
      rcases lt_or_eq_of_le hs with hs' | rfl
      · positivity [hx.1, hy.1]
      · have : t = 1 := by linarith
        simpa [this] using hy.1
    refine ⟨hpos, ?_⟩
    have hc := phi2_convexOn_Ioi.2 hx.1 hy.1 hs ht hst
    simp only [smul_eq_mul] at hc
    exact hc.trans (by nlinarith [hx.2, hy.2])
  have hg_pos : ∀ γ ∈ K, 0 < rklG S P γ := fun γ hγ => rklG_pos hγ.1 hS hγ.2
  have hsqrt_strictConcave : StrictConcaveOn ℝ K (fun γ => Real.sqrt (rklG S P γ)) := by
    refine ⟨hK_conv, fun x hx y hy hxy s t hs ht hst => ?_⟩
    have hg_lt : s * rklG S P x + t * rklG S P y < rklG S P (s * x + t * y) := by
      simpa only [smul_eq_mul] using rklG_strictConcaveOn_Ioi.2 hx.1 hy.1 hxy hs ht hst
    have hg_nn_x : 0 ≤ rklG S P x := le_of_lt (hg_pos x hx)
    have hg_nn_y : 0 ≤ rklG S P y := le_of_lt (hg_pos y hy)
    have hsqrt_conc : s * Real.sqrt (rklG S P x) + t * Real.sqrt (rklG S P y) ≤
        Real.sqrt (s * rklG S P x + t * rklG S P y) := by
      have hsq_rhs : (Real.sqrt (s * rklG S P x + t * rklG S P y)) ^ 2 =
          s * rklG S P x + t * rklG S P y := Real.sq_sqrt (by positivity)
      have hsq_lhs : (s * Real.sqrt (rklG S P x) + t * Real.sqrt (rklG S P y)) ^ 2 ≤
          s * rklG S P x + t * rklG S P y := by
        have h1 := Real.sq_sqrt hg_nn_x
        have h2 := Real.sq_sqrt hg_nn_y
        have ht' : t = 1 - s := by linarith
        subst ht'
        have hdiff : s * rklG S P x + (1 - s) * rklG S P y -
            (s * Real.sqrt (rklG S P x) + (1 - s) * Real.sqrt (rklG S P y)) ^ 2 =
            s * (1 - s) * (Real.sqrt (rklG S P x) - Real.sqrt (rklG S P y)) ^ 2 := by
          nlinarith [h1, h2]
        nlinarith [sq_nonneg (Real.sqrt (rklG S P x) - Real.sqrt (rklG S P y)),
          mul_nonneg (le_of_lt hs) (le_of_lt ht)]
      nlinarith [Real.sqrt_nonneg (s * rklG S P x + t * rklG S P y),
        Real.sqrt_nonneg (rklG S P x), Real.sqrt_nonneg (rklG S P y)]
    exact hsqrt_conc.trans_lt (Real.sqrt_lt_sqrt (by positivity) hg_lt)
  refine ⟨hK_conv, fun x hx y hy hxy s t hs ht hst => ?_⟩
  have hsc := hsqrt_strictConcave.2 hx hy hxy hs ht hst
  have hcoeff_pos : 0 < 2 * Real.sqrt a2 := by positivity [Real.sqrt_pos.mpr ha2_pos]
  have hreq : ∀ γ, rklF R Rc P γ = 1 + γ - 2 * Real.sqrt a2 * Real.sqrt (rklG S P γ) := fun γ => by
    unfold rklF; rw [Real.sqrt_mul (le_of_lt ha2_pos)]; ring
  simp only [smul_eq_mul, hreq] at hsc ⊢
  nlinarith

/-- Derivative equivalence at `γ = a² = 1 - 2^(-2R)` in Corollary 2(c):
`f'(a²) > 0 ↔ ε < 2 - a⁻²`, and `f'(a²) < 0 ↔ ε > 2 - a⁻²`,
where `ε = e^(a² - 1) 2^(-2(S + P)) = e^(-2^(-2R)) 2^(-2(S + P))`. -/
theorem cor_scalar_rkl_c_deriv_iff {R Rc P : ℝ} (hR : 0 < R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P)
    (hfeas : phi2 (1 - (2 : ℝ) ^ (-(2 * R))) ≤ P) :
    let a2 := 1 - (2 : ℝ) ^ (-(2 * R))
    let ε := Real.exp (-((2 : ℝ) ^ (-(2 * R)))) * (2 : ℝ) ^ (-(2 * (R + Rc + P)))
    HasDerivAt (rklF R Rc P) (1 - Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε)) a2 ∧
    (0 < 1 - Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε) ↔ ε < 2 - a2⁻¹) ∧
    (1 - Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε) < 0 ↔ 2 - a2⁻¹ < ε) := by
  dsimp only
  set S := R + Rc
  set a2 := 1 - (2 : ℝ) ^ (-(2 * R))
  set ε := Real.exp (-((2 : ℝ) ^ (-(2 * R)))) * (2 : ℝ) ^ (-(2 * (R + Rc + P)))
  have hS : 0 < S := by linarith
  have ha2_pos : 0 < a2 := by
    have : (2 : ℝ) ^ (-(2 * R)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have ha2_lt1 : a2 < 1 := by linarith [rpow_neg_two_pos R]
  have hε_eq : Real.exp (a2 - 1) * (2 : ℝ) ^ (-(2 * (S + P))) = ε := by
    dsimp only [a2, ε, S]; congr 2; ring
  have hg_a2 : rklG S P a2 = a2 - ε := by
    unfold rklG; rw [hε_eq]
  have hdiff_pos : 0 < a2 - ε := by
    rw [← hg_a2]; exact rklG_pos ha2_pos hS hfeas
  have hε_pos : 0 < ε := mul_pos (Real.exp_pos _) (rpow_neg_two_pos _)
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hsqrt_pos : 0 < Real.sqrt (a2 - ε) := Real.sqrt_pos.mpr hdiff_pos
  have h_num : HasDerivAt (fun u : ℝ => u - Real.exp (u - 1) * (2 : ℝ) ^ (-(2 * (S + P)))) (1 - ε) a2 := by
    have he : HasDerivAt (fun u : ℝ => Real.exp (u - 1)) (Real.exp (a2 - 1)) a2 := by
      have hsub : HasDerivAt (fun u : ℝ => u - 1) 1 a2 := (hasDerivAt_id a2).sub_const 1
      exact (hsub.exp).congr_deriv (mul_one _)
    exact ((hasDerivAt_id a2).sub (he.mul_const ((2 : ℝ) ^ (-(2 * (S + P)))))).congr_deriv
      (by rw [hε_eq])
  have hderiv : HasDerivAt (rklF R Rc P) (1 - Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε)) a2 := by
    have hreq : rklF R Rc P = fun γ => 1 + γ - 2 * Real.sqrt a2 * Real.sqrt (rklG S P γ) :=
      funext fun γ => by unfold rklF; rw [Real.sqrt_mul (le_of_lt ha2_pos)]; ring
    rw [hreq]
    have hsqd : HasDerivAt (fun γ => Real.sqrt (rklG S P γ))
        ((1 - ε) / (2 * Real.sqrt (a2 - ε))) a2 := by
      have hne : rklG S P a2 ≠ 0 := by
        rw [show rklG S P a2 = a2 - ε from hg_a2]; exact ne_of_gt hdiff_pos
      have hsr : HasDerivAt (fun y : ℝ => y ^ ((1 : ℝ) / 2))
          (((1 : ℝ) / 2) * (rklG S P a2) ^ ((1 : ℝ) / 2 - 1)) (rklG S P a2) :=
        Real.hasDerivAt_rpow_const (Or.inl hne)
      have hcomp := (HasDerivAt.comp a2 hsr h_num).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun γ => (Real.sqrt_eq_rpow (rklG S P γ)))
      refine hcomp.congr_deriv ?_
      have hg_pos : 0 < rklG S P a2 := by rw [show rklG S P a2 = a2 - ε from hg_a2]; exact hdiff_pos
      have hrp : (rklG S P a2) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (a2 - ε))⁻¹ := by
        rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hg_pos.le,
            ← Real.sqrt_eq_rpow, show rklG S P a2 = a2 - ε from hg_a2]
      rw [hrp]; ring
    have hconst_add : HasDerivAt (fun γ : ℝ => 1 + γ) 1 a2 :=
      ((hasDerivAt_id a2).const_add 1)
    have hsub := hconst_add.sub (hsqd.const_mul (2 * Real.sqrt a2))
    refine hsub.congr_deriv ?_
    field_simp
  have hsq_a2 : Real.sqrt a2 ^ 2 = a2 := Real.sq_sqrt (le_of_lt ha2_pos)
  have hsq_d : Real.sqrt (a2 - ε) ^ 2 = a2 - ε := Real.sq_sqrt (le_of_lt hdiff_pos)
  have hpoly : a2 - ε - a2 * (1 - ε) ^ 2 = ε * (a2 * (2 - a2⁻¹ - ε)) := by
    field_simp [ne_of_gt ha2_pos]; ring
  refine ⟨hderiv, ?_, ?_⟩
  · constructor
    · intro h
      have hlt : Real.sqrt a2 * (1 - ε) < Real.sqrt (a2 - ε) := by
        have := (div_lt_one hsqrt_pos).mp (by linarith : Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε) < 1)
        exact this
      have hsq : a2 * (1 - ε) ^ 2 < a2 - ε := by
        have h1 : (Real.sqrt a2 * (1 - ε)) ^ 2 < (Real.sqrt (a2 - ε)) ^ 2 := by
          nlinarith [mul_nonneg (Real.sqrt_nonneg a2) h1mε_pos.le]
        rw [mul_pow, hsq_a2, hsq_d] at h1
        exact h1
      have hpos : 0 < ε * (a2 * (2 - a2⁻¹ - ε)) := by linarith
      have : 0 < 2 - a2⁻¹ - ε := pos_of_mul_pos_right (pos_of_mul_pos_right hpos (le_of_lt hε_pos))
        (le_of_lt ha2_pos)
      linarith
    · intro hlt
      have hpos : 0 < ε * (a2 * (2 - a2⁻¹ - ε)) := mul_pos hε_pos (mul_pos ha2_pos (by linarith))
      have hsq : a2 * (1 - ε) ^ 2 < a2 - ε := by linarith
      have hlt' : Real.sqrt a2 * (1 - ε) < Real.sqrt (a2 - ε) := by
        nlinarith [Real.sqrt_nonneg a2, h1mε_pos, hsqrt_pos, hsq_a2, hsq_d]
      have : Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε) < 1 := (div_lt_one hsqrt_pos).mpr hlt'
      linarith
  · constructor
    · intro h
      have hgt : Real.sqrt (a2 - ε) < Real.sqrt a2 * (1 - ε) := by
        have := (one_lt_div hsqrt_pos).mp (by linarith : 1 < Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε))
        exact this
      have hsq : a2 - ε < a2 * (1 - ε) ^ 2 := by
        nlinarith [Real.sqrt_nonneg a2, h1mε_pos, hsqrt_pos, hsq_a2, hsq_d]
      have hneg : ε * (a2 * (2 - a2⁻¹ - ε)) < 0 := by linarith
      have : 2 - a2⁻¹ - ε < 0 := neg_of_mul_neg_right (neg_of_mul_neg_right hneg (le_of_lt hε_pos))
        (le_of_lt ha2_pos)
      linarith
    · intro hgt
      have hneg : ε * (a2 * (2 - a2⁻¹ - ε)) < 0 :=
        mul_neg_of_pos_of_neg hε_pos (mul_neg_of_pos_of_neg ha2_pos (by linarith))
      have hsq : a2 - ε < a2 * (1 - ε) ^ 2 := by linarith
      have hgt' : Real.sqrt (a2 - ε) < Real.sqrt a2 * (1 - ε) := by
        have h1 : (Real.sqrt (a2 - ε)) ^ 2 < (Real.sqrt a2 * (1 - ε)) ^ 2 := by
          rw [mul_pow, hsq_a2, hsq_d]; exact hsq
        nlinarith [mul_nonneg (Real.sqrt_nonneg a2) h1mε_pos.le, hsqrt_pos]
      have : 1 < Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε) := (one_lt_div hsqrt_pos).mpr hgt'
      linarith

/-- Full Corollary 2(c) minimizer characterization:
1. If `R > 1/2`, `φ₂(a²) < P`, and `ε < 2 - a⁻²`, the unique minimizer satisfies `γ* < a²`.
   (Note: strict inequality `φ₂(a²) < P` is necessary since at `P = φ₂(a²)` the feasible set lies
   in `[a², ∞)`.)
2. If `0 ≤ R ≤ 1/2`, the unique minimizer satisfies `γ* > a²` (both when `φ₂(a²) ≤ P` and when
   `P < φ₂(a²)`). -/
theorem cor_scalar_rkl_c_shrinkage {R Rc P : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P) :
    let a2 := 1 - (2 : ℝ) ^ (-(2 * R))
    let ε := Real.exp (-((2 : ℝ) ^ (-(2 * R)))) * (2 : ℝ) ^ (-(2 * (R + Rc + P)))
    (1 / 2 < R → phi2 a2 < P → ε < 2 - a2⁻¹ →
      ∀ γs, 0 < γs ∧ phi2 γs ≤ P → IsMinOn (rklF R Rc P) { γ | 0 < γ ∧ phi2 γ ≤ P } γs →
        γs < a2) ∧
    (R ≤ 1 / 2 →
      ∀ γs, 0 < γs ∧ phi2 γs ≤ P → IsMinOn (rklF R Rc P) { γ | 0 < γ ∧ phi2 γ ≤ P } γs →
        a2 < γs) := by
  dsimp only
  set a2 := 1 - (2 : ℝ) ^ (-(2 * R))
  set ε := Real.exp (-((2 : ℝ) ^ (-(2 * R)))) * (2 : ℝ) ^ (-(2 * (R + Rc + P)))
  set K := { γ : ℝ | 0 < γ ∧ phi2 γ ≤ P }
  constructor
  · intro hR_gt hfeas_lt hε γs hγs_mem hγs_min
    have hfeas : phi2 a2 ≤ P := le_of_lt hfeas_lt
    have hR_pos : 0 < R := by linarith
    obtain ⟨hderiv, hpos_iff, _⟩ := cor_scalar_rkl_c_deriv_iff hR_pos hRc hP hfeas
    have hdf_pos : 0 < 1 - Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε) := hpos_iff.mpr hε
    have ha2_pos : 0 < a2 := by
      have : (2 : ℝ) ^ (-(2 * R)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      linarith
    have ha2_mem : a2 ∈ K := ⟨ha2_pos, hfeas⟩
    have hsc := cor_scalar_rkl_c_strictConvexOn hR_pos hRc hP
    -- First show `γs ≠ a2` using `phi2 a2 < P` (so `a2 - t ∈ K` for small `t > 0`) and `f'(a2) > 0`
    have hphi_cont : ContinuousAt phi2 a2 := by
      unfold phi2
      exact ((continuousAt_id.sub continuousAt_const).sub
        (Real.continuousAt_log (ne_of_gt ha2_pos))).div_const _
    have hlt_pt : ∃ z ∈ K, z < a2 ∧ rklF R Rc P z < rklF R Rc P a2 := by
      have hderiv_sub : HasDerivAt (fun t : ℝ => rklF R Rc P (a2 - t))
          (-(1 - Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε))) 0 := by
        have hg0 : HasDerivAt (fun t : ℝ => a2 - t) (-1) 0 :=
          (hasDerivAt_id (0 : ℝ)).const_sub a2
        have hd0 : HasDerivAt (rklF R Rc P) (1 - Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε))
            (a2 - 0) := by rwa [sub_zero]
        exact (HasDerivAt.comp (0 : ℝ) hd0 hg0).congr_deriv (by ring)
      have hlim := hderiv_sub.tendsto_slope_zero_right
      have hev_neg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
          (rklF R Rc P (a2 - t) - rklF R Rc P a2) / t < 0 := by
        have h1 := hlim.eventually (gt_mem_nhds (show -(1 - Real.sqrt a2 * (1 - ε) /
          Real.sqrt (a2 - ε)) < 0 by linarith))
        refine h1.mono fun t ht => ?_
        rw [div_eq_inv_mul]
        simpa [slope_def_field] using ht
      have hev_pos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < a2 - t := by
        refine Filter.eventually_of_mem (Ioo_mem_nhdsGT ha2_pos) fun t ht => by linarith [ht.2]
      have hev_phi : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), phi2 (a2 - t) < P := by
        have htend : Tendsto (fun t : ℝ => a2 - t) (nhdsWithin 0 (Ioi 0)) (nhds a2) := by
          have h0 : Tendsto (fun t : ℝ => a2 - t) (nhds 0) (nhds (a2 - 0)) :=
            continuous_const.sub continuous_id |>.continuousAt
          rw [sub_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        exact htend.eventually (hphi_cont.eventually (gt_mem_nhds hfeas_lt))
      have hev_t : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
      have hev_all : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
          (rklF R Rc P (a2 - t) - rklF R Rc P a2) / t < 0 ∧ 0 < a2 - t ∧ phi2 (a2 - t) < P ∧ 0 < t := by
        filter_upwards [hev_neg, hev_pos, hev_phi, hev_t] with t h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      obtain ⟨t, ht_neg, ht_pos, ht_phi, ht0⟩ := hev_all.exists
      refine ⟨a2 - t, ⟨ht_pos, le_of_lt ht_phi⟩, by linarith, ?_⟩
      have := (div_lt_iff₀ ht0).mp ht_neg
      linarith
    obtain ⟨z, hz_mem, hz_lt, hz_f_lt⟩ := hlt_pt
    have hf_lt_a2 : rklF R Rc P γs < rklF R Rc P a2 := (hγs_min hz_mem).trans_lt hz_f_lt
    -- Any `γ > a2` in `K` has `f(γ) > f(a2)` by strict convexity with `z < a2 < γ`
    by_contra hnot
    push Not at hnot
    rcases lt_or_eq_of_le hnot with hlt | rfl
    · have hden : γs - z ≠ 0 := by linarith
      have hcomb : (γs - a2) / (γs - z) * z + (a2 - z) / (γs - z) * γs = a2 := by
        field_simp [hden]; ring
      have hc1 : 0 < (γs - a2) / (γs - z) := div_pos (by linarith) (by linarith)
      have hc2 : 0 < (a2 - z) / (γs - z) := div_pos (by linarith) (by linarith)
      have hcsum : (γs - a2) / (γs - z) + (a2 - z) / (γs - z) = 1 := by
        field_simp [hden]; ring
      have hsec := hsc.2 hz_mem hγs_mem (by linarith : z ≠ γs) hc1 hc2 hcsum
      simp only [smul_eq_mul, hcomb] at hsec
      have hle_rhs : (γs - a2) / (γs - z) * rklF R Rc P z +
          (a2 - z) / (γs - z) * rklF R Rc P γs < rklF R Rc P a2 := by
        calc (γs - a2) / (γs - z) * rklF R Rc P z + (a2 - z) / (γs - z) * rklF R Rc P γs
            < (γs - a2) / (γs - z) * rklF R Rc P a2 + (a2 - z) / (γs - z) * rklF R Rc P a2 := by
              nlinarith [hγs_min hz_mem, hf_lt_a2, hz_f_lt]
          _ = ((γs - a2) / (γs - z) + (a2 - z) / (γs - z)) * rklF R Rc P a2 := by ring
          _ = rklF R Rc P a2 := by rw [hcsum, one_mul]
      linarith
    · exact lt_irrefl _ hf_lt_a2
  · intro hR_le γs hγs_mem hγs_min
    by_cases hR0 : R = 0
    · subst hR0; simpa [a2] using hγs_mem.1
    · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
      have ha2_pos : 0 < a2 := by
        have : (2 : ℝ) ^ (-(2 * R)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
        linarith
      have ha2_le_half : a2 ≤ 1 / 2 := by
        have : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(2 * R)) := by
          calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
            _ ≤ (2 : ℝ) ^ (-(2 * R)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        linarith
      by_cases hfeas : phi2 a2 ≤ P
      · obtain ⟨hderiv, _, hneg_iff⟩ := cor_scalar_rkl_c_deriv_iff hR_pos hRc hP hfeas
        have hε_pos : 0 < ε := mul_pos (Real.exp_pos _) (rpow_neg_two_pos _)
        have h2ma_np : 2 - a2⁻¹ ≤ 0 := by
          have : 2 ≤ a2⁻¹ := by
            rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) ha2_pos]
            simpa [one_div] using ha2_le_half
          linarith
        have hdf_neg : 1 - Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε) < 0 :=
          hneg_iff.mpr (by linarith)
        have hsc := cor_scalar_rkl_c_strictConvexOn hR_pos hRc hP
        have ha2_mem : a2 ∈ K := ⟨ha2_pos, hfeas⟩
        have h1_mem : (1 : ℝ) ∈ K := ⟨one_pos, by rwa [phi2_one]⟩
        have hlt_a2 : ¬ γs ≤ a2 := by
          intro hle
          set df := 1 - Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε)
          have hlim : Tendsto (fun t : ℝ => (rklF R Rc P (a2 + t * (1 - a2)) - rklF R Rc P a2) / t)
              (nhdsWithin 0 (Ioi 0)) (nhds ((1 - a2) * df)) := by
            let seg : ℝ → ℝ := fun t => a2 + t * (1 - a2)
            have hg0 : HasDerivAt seg (1 - a2) 0 :=
              (((hasDerivAt_id (0 : ℝ)).mul_const (1 - a2)).const_add a2).congr_deriv (one_mul _)
            have hd0 : HasDerivAt (rklF R Rc P) df (seg 0) := by
              change HasDerivAt (rklF R Rc P) df (a2 + 0 * (1 - a2))
              rw [zero_mul, add_zero]; exact hderiv
            have hcomp : HasDerivAt (rklF R Rc P ∘ seg) (df * (1 - a2)) 0 :=
              HasDerivAt.comp (0 : ℝ) hd0 hg0
            have h := hcomp.tendsto_slope_zero_right
            have h1 : Tendsto (fun t : ℝ => (rklF R Rc P (a2 + t * (1 - a2)) - rklF R Rc P a2) / t)
                (nhdsWithin 0 (Ioi 0)) (nhds (df * (1 - a2))) :=
              h.congr fun t => by simp [seg, slope_def_field, div_eq_inv_mul]
            rwa [mul_comm df (1 - a2)] at h1
          have hneg_lim : (1 - a2) * (1 - Real.sqrt a2 * (1 - ε) / Real.sqrt (a2 - ε)) < 0 :=
            mul_neg_of_pos_of_neg (by linarith) hdf_neg
          have hev := (hlim.eventually (gt_mem_nhds (show (1 - a2) * df < 0 from hneg_lim))).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
          obtain ⟨t, ht_lt, ht_mem⟩ := hev.exists
          have ht_pos : 0 < t := ht_mem.1
          have ht_lt1 : t < 1 := ht_mem.2
          have hmem_t : a2 + t * (1 - a2) ∈ K := by
            have := hsc.1 ha2_mem h1_mem (show 0 ≤ 1 - t by linarith) ht_pos.le (by ring)
            have heq_t : (1 - t) • a2 + t • (1 : ℝ) = a2 + t * (1 - a2) := by
              simp only [smul_eq_mul]; ring
            rwa [heq_t] at this
          have hf_lt : rklF R Rc P (a2 + t * (1 - a2)) < rklF R Rc P a2 := by
            have := (div_lt_iff₀ ht_pos).mp ht_lt
            nlinarith
          rcases lt_or_eq_of_le hle with hlt | rfl
          · have hmin_a2 : rklF R Rc P γs ≤ rklF R Rc P a2 := hγs_min ha2_mem
            have hmin_t : rklF R Rc P γs ≤ rklF R Rc P (a2 + t * (1 - a2)) := hγs_min hmem_t
            have hden_pos : 0 < a2 + t * (1 - a2) - γs := by
              have : 0 < t * (1 - a2) := mul_pos ht_pos (by linarith)
              linarith
            have hden_ne : a2 + t * (1 - a2) - γs ≠ 0 := ne_of_gt hden_pos
            have hcoeff1 : 0 < t * (1 - a2) / (a2 + t * (1 - a2) - γs) :=
              div_pos (mul_pos ht_pos (by linarith)) hden_pos
            have hcoeff2 : 0 < (a2 - γs) / (a2 + t * (1 - a2) - γs) :=
              div_pos (by linarith) hden_pos
            have hsum1 : t * (1 - a2) / (a2 + t * (1 - a2) - γs) +
                (a2 - γs) / (a2 + t * (1 - a2) - γs) = 1 := by field_simp [hden_ne]; ring
            have heq_comb : t * (1 - a2) / (a2 + t * (1 - a2) - γs) * γs +
                (a2 - γs) / (a2 + t * (1 - a2) - γs) * (a2 + t * (1 - a2)) = a2 := by
              field_simp [hden_ne]; ring
            have hsec := hsc.2 hγs_mem hmem_t (by linarith : γs ≠ a2 + t * (1 - a2))
              hcoeff1 hcoeff2 hsum1
            simp only [smul_eq_mul, heq_comb] at hsec
            have h1 := mul_le_mul_of_nonneg_left hmin_a2 hcoeff1.le
            have h2 := mul_lt_mul_of_pos_left hf_lt hcoeff2
            have h3 := mul_le_mul_of_nonneg_left (show rklF R Rc P γs ≤ rklF R Rc P (a2 + t * (1 - a2)) from hmin_t) hcoeff2.le
            have hrhs : t * (1 - a2) / (a2 + t * (1 - a2) - γs) * rklF R Rc P a2 +
                (a2 - γs) / (a2 + t * (1 - a2) - γs) * rklF R Rc P a2 = rklF R Rc P a2 := by
              rw [← add_mul, hsum1, one_mul]
            nlinarith
          · have hm : rklF R Rc P a2 ≤ rklF R Rc P (a2 + t * (1 - a2)) := hγs_min hmem_t
            linarith [hf_lt, hm]
        exact not_le.mp hlt_a2
      · -- `P < phi2 a2` and `a2 ≤ 1/2 < 1`: since `phi2` is strictly decreasing on `(0, 1]`,
        -- we cannot have `γs ≤ a2`!
        push_neg at hfeas
        by_contra hle
        push_neg at hle
        have hphi_ge : phi2 a2 ≤ phi2 γs :=
          phi2_strictAntiOn.antitoneOn ⟨hγs_mem.1, hle.trans (by linarith)⟩
            ⟨ha2_pos, by linarith⟩ hle
        linarith [hγs_mem.2]

end ScalarRKL

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
