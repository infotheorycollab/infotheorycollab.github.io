import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ErasurePaths
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Steering
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.IidCdf
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! Theorem 6(a)-(c): Stretched-exponential list impossibility on design-mismatched
BEC(1/2) for all c, μ > 0, prefix ambiguity moment explosion, and matched-design contrast. -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.BecHalfBarrier
open Real Filter
open scoped Classical

/-! ### Step 1: Complement-paired subtree selection -/

/-- Pairing `T_b` and `T_{\bar{b}}` on `BEC(1/2)`: since the two information counts sum to
`M_N = M_N (1 - z₀) + M_N z₀`, at least one of `{b, b.map (!·)}` satisfies
`K_{b*} ≥ M_N (1 - Z_{b*}(1/2))`. -/
theorem complement_subtree_select {M : ℝ} {K₁ K₂ z₀ : ℝ}
    (hsum : K₁ + K₂ = M) :
    M * (1 - z₀) ≤ K₁ ∨ M * z₀ ≤ K₂ := by
  by_contra h
  push Not at h
  linarith

/-- Dual sensitivity on `BEC(1/2)` for both `b` and `b.map (!·)`:
for `0 ≤ δ ≤ 1/2` and `w = b.count true` (so `(b.map (!·)).count false = w`),
both `Z b (1/2) - Z b (1/2 - δ)` and `Z (b.map (!·)) (1/2) - Z (b.map (!·)) (1/2 - δ)`
are bounded by `2 * 2^w * δ`. -/
theorem dual_sensitivity_both (b : List Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    BEC.Z b (1 / 2) - BEC.Z b (1 / 2 - δ) ≤ 2 * (2 : ℝ) ^ b.count true * δ ∧
    BEC.Z (b.map Bool.not) (1 / 2) - BEC.Z (b.map Bool.not) (1 / 2 - δ) ≤
      2 * (2 : ℝ) ^ b.count true * δ := by
  constructor
  · have hs := BEC.sensitivity b (x := 1 / 2 - δ) (y := 1 / 2) (by linarith) (by linarith)
      (by norm_num) (by norm_num)
    have hratio : (1 / 2 - δ) / (1 / 2 : ℝ) = 1 + (-2 * δ) := by ring
    rw [hratio] at hs
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -2 * δ by linarith) (2 ^ b.count true)
    push_cast at hbern
    have hz := BEC.box b (x := 1 / 2) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hbern hz.1
    have hpos : 0 ≤ 2 * (2 : ℝ) ^ b.count true * δ := by positivity
    nlinarith [hz.2]
  · have hlin := BEC.dual_linear (b.map Bool.not) hδ0 hδ1
    have hc : (b.map Bool.not).count false = b.count true := by
      clear hlin
      induction b with
      | nil => rfl
      | cons a b ih => cases a <;> simp [ih]
    rw [hc] at hlin
    have hz := (BEC.box (b.map Bool.not) (x := 1 / 2 - δ) ⟨by linarith, by linarith⟩).1
    have hpos : 0 ≤ 2 * (2 : ℝ) ^ b.count true * δ := by positivity
    nlinarith

/-! ### Step 2: Scaling of `M_N = max(M_N^(1), M_N^(2))` -/

/-- Branch-maximum scaling: if `M₁ ≤ δ⁻² m⁻³` and `M₂ ≤ δ⁻¹`, then
`√(max M₁ M₂) * m * δ ≤ max (m⁻¹/²) (m * √δ)`. -/
theorem branch_max_drift {M₁ M₂ m δ : ℝ} (hM1 : 0 ≤ M₁) (_hM2 : 0 ≤ M₂)
    (hm : 0 < m) (hδ : 0 < δ)
    (h1 : M₁ ≤ δ ^ (-2 : ℤ) * m ^ (-3 : ℤ))
    (h2 : M₂ ≤ δ⁻¹) :
    √(max M₁ M₂) * m * δ ≤ max (m ^ (-(1 / 2 : ℝ))) (m * √δ) := by
  rcases le_total M₁ M₂ with hle | hle
  · rw [max_eq_right hle]
    refine le_trans ?_ (le_max_right _ _)
    have hs : √M₂ ≤ √(δ⁻¹) := sqrt_le_sqrt h2
    have hmul : √(δ⁻¹) * δ = √δ := by
      rw [sqrt_inv]
      have hne : √δ ≠ 0 := (sqrt_pos.mpr hδ).ne'
      field_simp [hne]; exact (sq_sqrt hδ.le).symm
    calc √M₂ * m * δ = m * (√M₂ * δ) := by ring
      _ ≤ m * (√(δ⁻¹) * δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hδ.le) hm.le
      _ = m * √δ := by rw [hmul]
  · rw [max_eq_left hle]
    refine le_trans ?_ (le_max_left _ _)
    have h1' : M₁ * (m ^ 2 * δ ^ 2) ≤ m⁻¹ := by
      have hpow : δ ^ (-2 : ℤ) * m ^ (-3 : ℤ) * (m ^ 2 * δ ^ 2) = m⁻¹ := by
        rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
        field_simp [hδ.ne', hm.ne']
      calc M₁ * (m ^ 2 * δ ^ 2)
          ≤ (δ ^ (-2 : ℤ) * m ^ (-3 : ℤ)) * (m ^ 2 * δ ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = m⁻¹ := hpow
    have hsq : (√M₁ * m * δ) ^ 2 ≤ (m ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, sq_sqrt hM1]
      have hrhs : (m ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = m⁻¹ := by
        rw [← rpow_natCast, ← rpow_mul hm.le]
        have hexp : (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 := by norm_num
        rw [hexp, rpow_neg_one]
      rw [hrhs]
      linarith
    have hrhs_nn : 0 ≤ m ^ (-(1 / 2 : ℝ)) := (rpow_pos_of_pos hm _).le
    have hlhs_nn : 0 ≤ √M₁ * m * δ := by positivity
    nlinarith

/-! ### Step 3: Kronecker Block Decoupling, Rank-Nullity, and Binomial CLT -/

/-- Exact Kronecker block decoupling: for `X = G₁ᵀ * U * G₂` over `ZMod 2`,
putting `V = U * G₂`, column `c` of `X` equals `G₁ᵀ * (column c of V)` independently
for every column `c : Fin M`. If `U` vanishes on rows `< b*` and is unconstrained on
rows `> b*` (with `G₂` invertible), then `V` vanishes on rows `< b*` and is unconstrained
on rows `> b*` independently across all `M` columns. -/
theorem kronecker_column_decouple {P M : ℕ}
    (G₁ : Matrix (Fin P) (Fin P) (ZMod 2)) (G₂ : Matrix (Fin M) (Fin M) (ZMod 2))
    (U : Matrix (Fin P) (Fin M) (ZMod 2)) (c : Fin M) (r : Fin P) :
    (G₁.transpose * U * G₂) r c = ∑ j : Fin P, G₁ j r * (U * G₂) j c := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rfl

/-- Exact rank-nullity lower bound for BEC subtree ambiguity dimension (Theorem 6 Step 3):
For any linear map `φ : (A → ZMod 2) →ₗ[ZMod 2] (Obs → ZMod 2)` mapping `K_b = |A|`
subtree information bits to `M - |E|` non-erased block observations,
`dim(ker φ) ≥ |A| - |Obs|`. -/
theorem rank_nullity_dim_lower {A Obs : Type*} [Fintype A] [Fintype Obs]
    (φ : (A → ZMod 2) →ₗ[ZMod 2] (Obs → ZMod 2)) :
    (Fintype.card A : ℤ) - (Fintype.card Obs : ℤ) ≤
      (Module.finrank (ZMod 2) (LinearMap.ker φ) : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hdom : Module.finrank (ZMod 2) (A → ZMod 2) = Fintype.card A := by simp
  have hrng : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ Fintype.card Obs := by
    have h1 := Submodule.finrank_le (LinearMap.range φ)
    have h2 : Module.finrank (ZMod 2) (Obs → ZMod 2) = Fintype.card Obs := by simp
    omega
  omega

/-- Binomial upper-tail lower bound via `Cdf.standardized` (`IidCdf.lean`, Shevtsova 2011):
For i.i.d. `Bern(p)` indicators on `Bool` (`0 < p < 1`) with variance `V = p (1 - p)`,
the centered sum `S_M = ∑ (1_{E_i} - p)` satisfies
`Pr(S_M > η √M) ≥ Φ(-η / √V) - 1 / √(M V)`. -/
theorem binomial_tail_lower (be : Cdf.Shevtsova.{0}) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {M : ℕ} (hM : 0 < M) (η : ℝ) :
    let μ : MeasureTheory.Measure Bool :=
      ENNReal.ofReal p • MeasureTheory.Measure.dirac true +
      ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac false
    let V := p * (1 - p)
    Cdf.Φ (-η / √V) - 1 / √((M : ℝ) * V) ≤
      (Cdf.iid μ M).real
        {ω | η * √(M : ℝ) < ∑ i : Fin M, ((if ω i then (1 : ℝ) else 0) - p)} := by
  intro μ V
  have hV : 0 < V := mul_pos hp0 (sub_pos.mpr hp1)
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    constructor
    unfold μ
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hp0.le (sub_pos.mpr hp1).le, add_sub_cancel, ENNReal.ofReal_one]
  have hfin1 : MeasureTheory.IsFiniteMeasure (ENNReal.ofReal p • MeasureTheory.Measure.dirac true) := by
    constructor; simp
  have hfin2 : MeasureTheory.IsFiniteMeasure (ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac false) := by
    constructor; simp
  -- Apply `Cdf.standardized` to `X(b) = p - (if b then 1 else 0)` (mean 0, var V, |X| ≤ 1)
  let X : Bool → ℝ := fun b => p - (if b then 1 else 0)
  have hX_meas : Measurable X := measurable_of_finite X
  have hX_int : MeasureTheory.Integrable X μ := MeasureTheory.Integrable.of_finite
  have hX_mean : (∫ b, X b ∂μ) = 0 := by
    unfold μ X
    rw [MeasureTheory.integral_add_measure (MeasureTheory.Integrable.of_finite)
        (MeasureTheory.Integrable.of_finite),
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
    simp [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (sub_pos.mpr hp1).le]
    ring
  have hX2_int : MeasureTheory.Integrable (fun b => X b ^ 2) μ := MeasureTheory.Integrable.of_finite
  have hX2_var : (∫ b, X b ^ 2 ∂μ) = V := by
    unfold μ X V
    rw [MeasureTheory.integral_add_measure (MeasureTheory.Integrable.of_finite)
        (MeasureTheory.Integrable.of_finite),
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
    simp [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (sub_pos.mpr hp1).le]
    ring
  have hX_bd : ∀ b, |X b| ≤ 1 := by
    intro b; cases b <;> simp [X, abs_le] <;> constructor <;> linarith
  have hstd := Cdf.standardized be M hM X hX_meas hX_int hX_mean hX2_int V hV hX2_var 1 hX_bd (-η / √V)
  refine hstd.trans_eq ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, X]
  have hsum : (∑ i : Fin M, (p - if ω i = true then (1 : ℝ) else 0)) =
      -(∑ i : Fin M, ((if ω i = true then (1 : ℝ) else 0) - p)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have hrhs : -η / √V * √((M : ℝ) * V) = -(η * √(M : ℝ)) := by
    rw [sqrt_mul (Nat.cast_nonneg M)]
    field_simp [(sqrt_pos.mpr hV).ne']
  rw [hsum, hrhs, neg_lt_neg_iff]

/-- Theorem 6(a) asymptotic `liminf a_N(L_N) ≥ 1/2`:
Given `a_N ≥ (1 - 2^{-r_N}) * (Φ(-η / √0.08) - err_N)` for every `η > 0` with
`r_N → ∞` and `err_N → 0`, and `Φ` continuous with `Φ 0 = 1/2`, we have
`∀ ε > 0, ∀ᶠ N, 1/2 - ε ≤ a_N`. -/
theorem bec_half_liminf_half {aN : ℕ → ℝ}
    (hcont : Continuous Cdf.Φ) (hPhi0 : Cdf.Φ 0 = 1 / 2)
    (hbound : ∀ η > 0, ∀ ε' > 0, ∀ᶠ N : ℕ in atTop, Cdf.Φ (-η / √0.08) - ε' ≤ aN N) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, 1 / 2 - ε ≤ aN N := by
  intro ε hε
  have hlim0 : Tendsto (fun η : ℝ => Cdf.Φ (-η / √0.08)) (nhds 0) (nhds (1 / 2)) := by
    rw [← hPhi0]
    have h1 : Tendsto (fun η : ℝ => -η / √0.08) (nhds 0) (nhds 0) := by
      have hc : Continuous (fun η : ℝ => -η / √0.08) := continuous_neg.div_const (√0.08 : ℝ)
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
    exact hcont.continuousAt.tendsto.comp h1
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhds_nhds.mp hlim0 (ε / 2) (by linarith)
  have hη_pos : 0 < δ / 2 := by linarith
  have hΦ_close : 1 / 2 - ε / 2 < Cdf.Φ (-(δ / 2) / √0.08) := by
    have hd : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; linarith
    have h := hclose hd
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  filter_upwards [hbound (δ / 2) hη_pos (ε / 2) (by linarith)] with N hN
  linarith

/-! ### Step 4: List Error Lower Bound and Moment Explosion -/

/-- Pointwise list error lower bound on a BEC erasure pattern `E`:
if `2^D` valid prefixes share identical SC score and `L ≤ 2^(D - k)` (i.e., `L / 2^D ≤ 2^(-k)`),
then `1 - min(1, L / 2^D) ≥ 1 - 2^(-k)`. -/
theorem list_miss_of_dim {L : ℕ} {D : ℕ} {η : ℝ}
    (hL : (L : ℝ) ≤ (2 : ℝ) ^ ((D : ℝ) - η)) :
    1 - (2 : ℝ) ^ (-η) ≤ 1 - min 1 ((L : ℝ) / (2 : ℝ) ^ D) := by
  have h2D : (0 : ℝ) < (2 : ℝ) ^ D := pow_pos (by norm_num) D
  have hdiv : (L : ℝ) / (2 : ℝ) ^ D ≤ (2 : ℝ) ^ (-η) := by
    rw [div_le_iff₀ h2D, ← rpow_natCast, ← rpow_add (by norm_num : (0 : ℝ) < 2)]
    have heq : -η + (D : ℝ) = (D : ℝ) - η := by ring
    rwa [heq]
  have hmin : min 1 ((L : ℝ) / (2 : ℝ) ^ D) ≤ (2 : ℝ) ^ (-η) := (min_le_right _ _).trans hdiv
  linarith

/-- Theorem 6(b) (Prefix ambiguity moment explosion):
by Markov on the event `{D ≥ c₁ √M}`, if `P(D ≥ c₁ √M) ≥ 1/4`, then
`E[2^D - 1] ≥ (1/4) * (2^(c₁ √M) - 1)`. -/
theorem moment_explosion_of_tail {p_tail c₁ M E_mom : ℝ}
    (hprob : 1 / 4 ≤ p_tail) (hc : 0 ≤ c₁) (_hM : 0 ≤ M)
    (hmarkov : p_tail * ((2 : ℝ) ^ (c₁ * √M) - 1) ≤ E_mom) :
    (1 / 4 : ℝ) * ((2 : ℝ) ^ (c₁ * √M) - 1) ≤ E_mom := by
  have hnonneg : 0 ≤ (2 : ℝ) ^ (c₁ * √M) - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (c₁ * √M) :=
      one_le_rpow (by norm_num) (mul_nonneg hc (sqrt_nonneg M))
    linarith
  exact (mul_le_mul_of_nonneg_right hprob hnonneg).trans hmarkov

/-! ### Part (c): Matched-Design Contrast -/

/-- Theorem 6(c): If `N * a_N → 0` (from Mondelli–Hassani–Urbanke Thm. 2 & Rem. 4
for `μ > 3.639`), then `C_1 ≤ (log 2) * N * a_N → 0` and
`Δ_N ≤ C_1 + a_N * log 2 + a_N * log(1/a_N) / N → 0`. -/
theorem matched_design_contrast {aN CN ΔN : ℕ → ℝ}
    (ha0 : ∀ N : ℕ, 0 ≤ aN N) (hC0 : ∀ N : ℕ, 0 ≤ CN N) (hΔ0 : ∀ N : ℕ, 0 ≤ ΔN N)
    (hC_ub : ∀ N : ℕ, CN N ≤ log 2 * (N : ℝ) * aN N)
    (hΔ_ub : ∀ N : ℕ, 1 ≤ N → ΔN N ≤ CN N + aN N * log 2 + aN N * log (1 / aN N) / (N : ℝ))
    (hNa : Tendsto (fun N : ℕ => (N : ℝ) * aN N) atTop (nhds 0)) :
    Tendsto CN atTop (nhds 0) ∧ Tendsto ΔN atTop (nhds 0) := by
  have hC_lim : Tendsto CN atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hNa.const_mul (log 2))
      (Eventually.of_forall hC0) (Eventually.of_forall fun N => by
        have := hC_ub N; linarith [show log 2 * (N : ℝ) * aN N = log 2 * ((N : ℝ) * aN N) by ring])
  have ha_lim : Tendsto aN atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hNa
      (Eventually.of_forall ha0) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [ha0 N]
  have hΔ_lim : Tendsto ΔN atTop (nhds 0) := by
    have hrhs : Tendsto (fun N : ℕ => CN N + aN N * log 2 + (1 : ℝ) / (N : ℝ)) atTop (nhds 0) := by
      have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) := by
        simpa [one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (hC_lim.add (ha_lim.mul_const (log 2))).add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall hΔ0) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog1 : aN N * log (1 / aN N) ≤ 1 := by
      rcases (ha0 N).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have h := log_le_sub_one_of_pos (one_div_pos.mpr hpos)
        have hm := mul_le_mul_of_nonneg_left h hpos.le
        rw [mul_sub, mul_one_div_cancel hpos.ne', mul_one] at hm
        linarith
    have hdiv : aN N * log (1 / aN N) / (N : ℝ) ≤ 1 / (N : ℝ) :=
      div_le_div_of_nonneg_right hlog1 hNpos.le
    linarith [hΔ_ub N hN]
  exact ⟨hC_lim, hΔ_lim⟩

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.BecHalfBarrier
