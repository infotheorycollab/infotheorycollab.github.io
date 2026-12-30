/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Defs
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointFull
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Cited Literature Inputs for Poisson Channel Support Bounds

Per §1.6 of the manuscript standards, external published theorems cited in
`paper/poisson-channel-support-bounds/main.tex` are packaged as explicit hypothesis
structures (never global Lean `axiom` declarations), together with proved non-vacuity
sanity checks:

1. `ShamaiOptimizer lam₀ A`: Shamai (1990), Cao–Hranilovic–Chen (2014), and
   Barletta–Dytso–Shamai (2024) — existence of a finite capacity-achieving input on `[0, A]`
   with distinct positive-weight atoms, KKT characterization, and endpoint inclusion (`0` and `A`).
   Non-vacuity is proved unconditionally at `(lam₀, A) = (1, 1)` from `proposition2_two_point_full`.
2. `LapidothMoserInput lam₀`: Lapidoth & Moser (2009, *IEEE Trans. Inf. Theory* 55(1):303–322) —
   high-peak capacity asymptotics `C_A = (1/2) log (2 A / (π e)) + o(1)`, stated equivalently as
   `exp(C_A) / √(A + λ₀) → 2 c_*`.
3. `DigammaInfDivInput`: Classical Lévy–Khintchine existence of the spectrally negative
   infinitely divisible probability law `P_Z` on `ℝ` with Laplace transform
   `E[exp(s Z)] = exp(s ψ(s) - s + 1)` on `{Re s > 0}` (Appendix A, Proof of Lemma 2(1)).
-/

open scoped BigOperators Topology Classical
open Filter Real Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-! ### 1. Shamai (1990) / Cao–Hranilovic–Chen (2014) Finite KKT Optimizer -/

/-- A finite capacity-achieving input on `[0, A]` with dark current `lam₀` satisfying the
    KKT characterization and endpoint inclusion of Shamai (1990), Cao–Hranilovic–Chen (2014),
    and Barletta–Dytso–Shamai (2024). -/
structure ShamaiOptimizer (lam₀ A : ℝ) where
  /-- Number of distinct support points `N(λ₀, A)`. -/
  k : ℕ
  /-- At least one support point. -/
  hk : 0 < k
  /-- Support points in `[0, A]`. -/
  pts : Fin k → ℝ
  /-- Probability weights on the support points. -/
  w : ProbDist (Fin k)
  /-- Distinct support points. -/
  pts_inj : Function.Injective pts
  /-- All support points lie in `[0, A]`. -/
  pts_mem : ∀ i, 0 ≤ pts i ∧ pts i ≤ A
  /-- All support points carry strictly positive probability. -/
  w_pos : ∀ i, 0 < w.pmf i
  /-- Achieves the peak-only capacity `C_A = dtpcCapNats lam₀ A A`. -/
  achieves : dtpcMINats lam₀ pts w = dtpcCapNats lam₀ A A
  /-- KKT inequality on `[0, A]`: `D(p_{x+λ₀} ‖ Q_A) ≤ C_A`. -/
  kkt_le : ∀ x, 0 ≤ x → x ≤ A →
    poissonKL (x + lam₀) (outputPmf lam₀ pts w) ≤ dtpcCapNats lam₀ A A
  /-- KKT equality on the support: `D(p_{pts i + λ₀} ‖ Q_A) = C_A`. -/
  kkt_eq : ∀ i, poissonKL (pts i + lam₀) (outputPmf lam₀ pts w) = dtpcCapNats lam₀ A A
  /-- Endpoint inclusion: both `0` and `A` belong to the support whenever `A > 0`. -/
  endpoints : (∃ i, pts i = 0) ∧ (∃ i, pts i = A)

/-- Optimal output PMF `Q_A` of a `ShamaiOptimizer`. -/
noncomputable def ShamaiOptimizer.optQ {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) : ℕ → ℝ :=
  outputPmf lam₀ opt.pts opt.w

/-- Capacity-rescaled optimal output `q_A(y) = exp(C_A) Q_A(y)` of a `ShamaiOptimizer`. -/
noncomputable def ShamaiOptimizer.rescaledQ {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) (y : ℕ) : ℝ :=
  Real.exp (dtpcCapNats lam₀ A A) * opt.optQ y

/-- Capacity-rescaled optimal input measure `v_A = exp(C_A) P_A` in total intensity `u = x + λ₀`. -/
noncomputable def ShamaiOptimizer.rescaledInput {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) :
    Measure ℝ :=
  ∑ i : Fin opt.k,
    ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀)

/-- `optQ y > 0` for all `y : ℕ` whenever `lam₀ ≥ 0` and `A > 0`. -/
lemma ShamaiOptimizer.optQ_pos {lam₀ A : ℝ} (hlam₀ : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) (y : ℕ) : 0 < opt.optQ y := by
  obtain ⟨iA, hiA⟩ := opt.endpoints.2
  unfold ShamaiOptimizer.optQ outputPmf
  have hpos_iA : 0 < opt.w.pmf iA * poissonPmf (opt.pts iA + lam₀) y := by
    rw [hiA]
    exact mul_pos (opt.w_pos iA) (poissonPmf_pos (add_pos_of_pos_of_nonneg hA hlam₀) y)
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y := fun i _ =>
    mul_nonneg (opt.w.nonneg i) (poissonPmf_nonneg (add_nonneg (opt.pts_mem i).1 hlam₀) y)
  exact lt_of_lt_of_le hpos_iA (Finset.single_le_sum hnn (Finset.mem_univ iA))

/-- `rescaledQ y > 0` for all `y : ℕ` whenever `lam₀ ≥ 0` and `A > 0`. -/
lemma ShamaiOptimizer.rescaledQ_pos {lam₀ A : ℝ} (hlam₀ : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) (y : ℕ) : 0 < opt.rescaledQ y :=
  mul_pos (Real.exp_pos _) (opt.optQ_pos hlam₀ hA y)

/-- Non-vacuity witness for `ShamaiOptimizer`: at `λ₀ = 1, A = 1`, `proposition2_two_point_full`
    constructs a concrete `ShamaiOptimizer 1 1` with `k = 2`. -/
noncomputable def shamaiOptimizer_witness_one_one : ShamaiOptimizer 1 1 := by
  have hlam : (0 : ℝ) < 1 := zero_lt_one
  have hA : (0 : ℝ) < 1 := zero_lt_one
  have hle : (1 : ℝ) ≤ 2 * Real.sqrt 1 := by norm_num
  have hγ : 0 ≤ twoPointGamma 1 1 := twoPointGamma_nonneg_of_le_two_sqrt hlam hA hle
  have hex := exists_binary_kkt_maximizer hlam hA hA le_rfl
  let p : ℝ := Classical.choose hex
  have hp_spec := Classical.choose_spec hex
  have hp0 : 0 < p := hp_spec.1
  have hp1 : p < 1 := hp_spec.2.1
  have hpmu : p ≤ 1 / 1 := hp_spec.2.2.1
  have hkkt : poissonKL (1 + 1) (twoPointQ 1 1 p) = poissonKL 1 (twoPointQ 1 1 p) := by
    rcases hp_spec.2.2.2 with heq | ⟨hpeq, _⟩
    · exact heq
    · exfalso; norm_num at hpeq; linarith
  have hopt := twoPoint_optimality_and_gap hlam hA hA le_rfl hp0 hp1 hpmu hγ (Or.inl hkkt)
  have hcap : dtpcCapNats 1 1 1 = binaryMI 1 1 p := hopt.2
  have havg : binaryMI 1 1 p = poissonKL 1 (twoPointQ 1 1 p) := by
    rw [binaryMI_eq_avg_KL hlam hA hp0 hp1, hkkt]; ring
  have hcap_eq_kl0 : poissonKL 1 (twoPointQ 1 1 p) = dtpcCapNats 1 1 1 := by linarith
  have hcap_eq_kl1 : poissonKL (1 + 1) (twoPointQ 1 1 p) = dtpcCapNats 1 1 1 := by linarith
  refine {
    k := 2
    hk := by norm_num
    pts := binaryPts 1
    w := binaryProbDist hp0.le hp1.le
    pts_inj := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [binaryPts] at hij ⊢
    pts_mem := fun i => by fin_cases i <;> simp [binaryPts]
    w_pos := fun i => by fin_cases i <;> simp [binaryProbDist] <;> linarith
    achieves := by
      rw [hcap]; unfold binaryMI; rw [dif_pos ⟨hp0.le, hp1.le⟩]
    kkt_le := fun x hx0 hx1 => by
      have hout : outputPmf 1 (binaryPts 1) (binaryProbDist hp0.le hp1.le) = twoPointQ 1 1 p :=
        funext (outputPmf_binary hp0.le hp1.le)
      rw [hout, add_comm x 1]
      have hsec := poissonKL_twoPointQ_secant_le hlam hA hp0 hp1 hx0 hx1
      rw [hkkt] at hsec
      have hgap_nn : 0 ≤ twoPointGamma 1 1 / 2 * x * (1 - x) := by
        have : 0 ≤ 1 - x := sub_nonneg.mpr hx1
        positivity
      linarith
    kkt_eq := fun i => by
      have hout : outputPmf 1 (binaryPts 1) (binaryProbDist hp0.le hp1.le) = twoPointQ 1 1 p :=
        funext (outputPmf_binary hp0.le hp1.le)
      rw [hout]
      fin_cases i
      · simpa [binaryPts] using hcap_eq_kl0
      · simpa [binaryPts, add_comm] using hcap_eq_kl1
    endpoints := ⟨⟨0, by simp [binaryPts]⟩, ⟨1, by simp [binaryPts]⟩⟩
  }

/-! ### 2. Lapidoth–Moser (2009) High-Peak Capacity Asymptotics -/

/-- Lapidoth & Moser (2009, *IEEE Trans. Inf. Theory* 55(1):303–322):
    For fixed dark current `λ₀ ≥ 0`, `C_A = (1/2) log (2 A / (π e)) + o(1)` as `A → ∞`,
    equivalently `exp(C_A) / √(A + λ₀) → 2 c_* = √(2 / (π e))`. -/
structure LapidothMoserInput (lam₀ : ℝ) : Prop where
  exp_cap_div_sqrt_tendsto :
    Tendsto (fun A : ℝ => Real.exp (dtpcCapNats lam₀ A A) / Real.sqrt (A + lam₀))
      atTop (𝓝 (2 * cStar))

/-- Non-vacuity sanity check for `LapidothMoserInput`: the asymptotic formula
    `f(A) = (1/2) log (2 A / (π e))` satisfies `exp(f A) / √(A + λ₀) → 2 c_*`. -/
lemma lapidothMoser_model_tendsto (lam₀ : ℝ) :
    Tendsto (fun A : ℝ => Real.exp (Real.log (2 * A / (Real.pi * Real.exp 1)) / 2) / Real.sqrt (A + lam₀))
      atTop (𝓝 (2 * cStar)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hconst : Real.sqrt (2 / (Real.pi * Real.exp 1)) = 2 * cStar := by
    unfold cStar
    have h1 : 0 < Real.sqrt (2 * Real.pi * Real.exp 1) := by positivity
    rw [← div_eq_mul_inv]
    have hsq : (Real.sqrt (2 / (Real.pi * Real.exp 1))) ^ 2 = (2 / Real.sqrt (2 * Real.pi * Real.exp 1)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    nlinarith [Real.sqrt_nonneg (2 / (Real.pi * Real.exp 1)), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1.le]
  rw [← hconst]
  have hratio : Tendsto (fun A : ℝ => Real.sqrt (A / (A + lam₀))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun A : ℝ => (1 + lam₀ / A)⁻¹) atTop (𝓝 (1 + 0)⁻¹) := by
      refine (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
    rw [add_zero, inv_one] at h1
    have h2 : Tendsto (fun A : ℝ => Real.sqrt ((1 + lam₀ / A)⁻¹)) atTop (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp h1
    rw [Real.sqrt_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-lam₀))] with A hA
    have hA0 : 0 < A := lt_of_le_of_lt (le_max_left _ _) hA
    have hAlam : 0 < A + lam₀ := by linarith [lt_of_le_of_lt (le_max_right _ _) hA]
    congr 1
    field_simp [hA0.ne', hAlam.ne']
  have hmul := (tendsto_const_nhds (x := Real.sqrt (2 / (Real.pi * Real.exp 1)))).mul hratio
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-lam₀))] with A hA
  have hA0 : 0 < A := lt_of_le_of_lt (le_max_left _ _) hA
  have hAlam : 0 < A + lam₀ := by linarith [lt_of_le_of_lt (le_max_right _ _) hA]
  have hexp : Real.exp (Real.log (2 * A / (Real.pi * Real.exp 1)) / 2) =
      Real.sqrt (2 * A / (Real.pi * Real.exp 1)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    ring_nf
  rw [hexp]
  have hsq : (Real.sqrt (2 / (Real.pi * Real.exp 1)) * Real.sqrt (A / (A + lam₀))) ^ 2 =
      (Real.sqrt (2 * A / (Real.pi * Real.exp 1)) / Real.sqrt (A + lam₀)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt hAlam.le]
    field_simp [hAlam.ne']
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

/-! ### 3. Lévy–Khintchine Infinitely Divisible Law for `F(s) = s ψ(s) - s` (Lemma 2 Part 1) -/

/-- Cited existence of the spectrally negative infinitely divisible probability law `P_Z` on `ℝ`
    with bilateral/right-half-plane Laplace transform `E[exp(s Z)] = exp(s ψ(s) - s + 1)`
    (Appendix A, Proof of Lemma 2(1)). -/
structure DigammaInfDivInput where
  /-- Probability law `P_Z` on `ℝ`. -/
  P_Z : Measure ℝ
  /-- `P_Z` is a probability measure. -/
  isProb : IsProbabilityMeasure P_Z
  /-- Exponential moments `E[exp(x Z)]` are finite for all `x ≥ 0`. -/
  exp_integrable : ∀ x : ℝ, 0 ≤ x → Integrable (fun z : ℝ => Real.exp (x * z)) P_Z
  /-- Complex Laplace transform on `{Re s > 0}`:
      `∫ exp(s z) dP_Z(z) = exp(s ψ(s) - s + 1)`. -/
  laplace_eq : ∀ s : ℂ, 0 < s.re →
    ∫ z : ℝ, Complex.exp (s * (z : ℂ)) ∂P_Z = Complex.exp (s * Complex.digamma s - s + 1)

/-- Real Laplace transform deduced from `DigammaInfDivInput.laplace_eq`. -/
lemma DigammaInfDivInput.laplace_real_eq (h : DigammaInfDivInput) {x : ℝ} (hx : 0 < x) :
    ∫ z : ℝ, Real.exp (x * z) ∂h.P_Z = Real.exp (x * realDigamma x - x + 1) := by
  have hC := h.laplace_eq (x : ℂ) (by simpa using hx)
  have hint_pos : 0 < ∫ z : ℝ, Real.exp (x * z) ∂h.P_Z := by
    haveI := h.isProb
    exact (integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos _).le) (h.exp_integrable x hx.le)).mpr (by
      have hsupp : Function.support (fun z : ℝ => Real.exp (x * z)) = Set.univ := by
        ext z; simp [(Real.exp_pos _).ne']
      rw [hsupp, measure_univ]; exact zero_lt_one)
  have hnorm := congrArg (‖·‖) hC
  rw [Complex.norm_exp] at hnorm
  have hlhs_eq : (∫ z : ℝ, Complex.exp ((x : ℂ) * (z : ℂ)) ∂h.P_Z) =
      ((∫ z : ℝ, Real.exp (x * z) ∂h.P_Z : ℝ) : ℂ) := by
    have hfun : (fun z : ℝ => Complex.exp ((x : ℂ) * (z : ℂ))) =
        (fun z : ℝ => Complex.ofRealCLM (Real.exp (x * z))) := by
      ext z; simp [Complex.ofReal_exp]
    rw [hfun, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM (h.exp_integrable x hx.le)]
    rfl
  have hlhs_norm : ‖∫ z : ℝ, Complex.exp ((x : ℂ) * (z : ℂ)) ∂h.P_Z‖ =
      ∫ z : ℝ, Real.exp (x * z) ∂h.P_Z := by
    rw [hlhs_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hint_pos]
  have hre_exp : ((x : ℂ) * Complex.digamma (x : ℂ) - (x : ℂ) + 1).re =
      x * realDigamma x - x + 1 := by
    simp [realDigamma]
  rw [hlhs_norm, hre_exp] at hnorm
  exact hnorm

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
