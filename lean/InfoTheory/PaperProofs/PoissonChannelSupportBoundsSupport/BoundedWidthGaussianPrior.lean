import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianThreshold
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthSupportTransfer
import Mathlib.Data.Fin.VecNotation

/-!
# Gaussian binary prior and support transfer at its threshold

The closed-form symmetric binary divergence agrees with the probability
measure used in support transfer. Three simple/quadratic contacts then
give a uniform three-atom cap near the transition.
-/

open Filter MeasureTheory Set Metric
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The actual symmetric Gaussian binary prior used at the first support
transition. -/
noncomputable def awgnSymmBinaryPrior (a : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac (-a) + (1 / 2 : ℝ≥0∞) • Measure.dirac a, by
    constructor
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem
      (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _)]
    norm_num [ENNReal.inv_two_add_inv_two]⟩

private theorem integral_awgnSymmBinaryPrior (a : ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(awgnSymmBinaryPrior a : Measure ℝ) = (f (-a) + f a) / 2 := by
  have hfin : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hi₁ : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-a)) :=
    (integrable_dirac (by simp)).smul_measure hfin
  have hi₂ : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure hfin
  change (∫ t, f t ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (-a) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac a)) = _
  rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [smul_eq_mul]
  ring

/-- The symmetric binary prior is supported on the stated peak interval. -/
theorem awgnSymmBinaryPrior_support {a : ℝ} (ha : 0 ≤ a) :
    (awgnSymmBinaryPrior a : Measure ℝ) (Icc (-a) a)ᶜ = 0 := by
  change ((1 / 2 : ℝ≥0∞) • Measure.dirac (-a) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac a) (Icc (-a) a)ᶜ = 0
  have hl : -a ∈ Icc (-a) a := ⟨le_rfl, by linarith⟩
  have hr : a ∈ Icc (-a) a := ⟨by linarith, le_rfl⟩
  simp [Measure.dirac_apply' _ measurableSet_Icc.compl, hl, hr]

private theorem awgnM_symmBinary_eq (a v : ℝ) :
    awgnM (awgnSymmBinaryPrior a) v = Real.exp (-a ^ 2 / 2) * Real.cosh (a * v) := by
  rw [awgnM, integral_awgnSymmBinaryPrior]
  rw [Real.cosh_eq]
  have h₁ : -a * v - (-a) ^ 2 / 2 = -a ^ 2 / 2 + -(a * v) := by ring
  have h₂ : a * v - a ^ 2 / 2 = -a ^ 2 / 2 + a * v := by ring
  rw [h₁, h₂, Real.exp_add, Real.exp_add]
  ring

/-- The normalized KKT divergence of the symmetric Bernoulli measure is
the closed-form Gaussian divergence used in the threshold calculation. -/
theorem awgnDiv_symmBinary_eq (a t : ℝ) :
    awgnDiv (awgnSymmBinaryPrior a) t = symBinaryGaussDiv a t := by
  unfold awgnDiv symBinaryGaussDiv
  simp_rw [awgnM_symmBinary_eq, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
  rw [← MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun v : ℝ => gaussPdf (v - t) * (-a ^ 2 / 2 + Real.log (Real.cosh (a * v)))) t]
  have hlogbound (x : ℝ) : |Real.log (Real.cosh x)| ≤ |x| := by
    have hx₀ : 0 ≤ Real.log (Real.cosh x) := Real.log_nonneg (Real.one_le_cosh x)
    rw [abs_of_nonneg hx₀, ← Real.log_exp |x|]
    apply Real.log_le_log (Real.cosh_pos x)
    rw [Real.cosh_eq]
    linarith only [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
  have hlog : Integrable (fun v : ℝ => gaussPdf v * Real.log (Real.cosh (a * (t + v)))) := by
    have h := integrable_gaussPdf_mul_linear
      (F := fun x => Real.log (Real.cosh x)) (A := 0) (B := 1)
      (by norm_num) (by norm_num)
      (Real.continuous_cosh.log fun _ => (Real.cosh_pos _).ne')
      (by simpa only [zero_add, one_mul] using hlogbound) a (a * t)
    refine h.congr (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [show a * t + a * v = a * (t + v) by ring]
  have hgauss : Integrable gaussPdf := by
    simpa only [sub_zero] using integrable_gaussPdf_shift 0
  have hconst := hgauss.const_mul (-a ^ 2 / 2)
  have hEq : (fun v : ℝ => gaussPdf (v + t - t) *
      (-a ^ 2 / 2 + Real.log (Real.cosh (a * (v + t))))) =
      (fun v => (-a ^ 2 / 2) * gaussPdf v +
        gaussPdf v * Real.log (Real.cosh (a * (t + v)))) := by
    funext v
    rw [add_sub_cancel_right, add_comm v t]
    ring
  rw [hEq, integral_add hconst hlog, integral_const_mul, integral_gaussPdf_eq_one]
  ring

/-- The binary capacity is its endpoint divergence. -/
theorem awgnCap_symmBinary_eq (a : ℝ) :
    awgnCap (awgnSymmBinaryPrior a) = symBinaryGaussDiv a a := by
  rw [awgnCap, integral_awgnSymmBinaryPrior]
  simp_rw [awgnDiv_symmBinary_eq, symBinaryGaussDiv_neg]
  ring

private theorem poisson_support_eventually_le_three {A : ℝ} (hA : 0 < A)
    {b a : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ha : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (𝓝 A))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    (hpk : ∀ t ∈ Icc (-A) A, awgnKKTGap (awgnSymmBinaryPrior A) t ≤ 0)
    (hc : ∀ t ∈ Icc (-A) A, awgnKKTGap (awgnSymmBinaryPrior A) t = 0 ↔
      t = -A ∨ t = 0 ∨ t = A)
    (h₁ : deriv (symBinaryGaussDiv A) (-A) ≠ 0)
    (h₂ : deriv (deriv (symBinaryGaussDiv A)) 0 ≠ 0)
    (h₃ : deriv (symBinaryGaussDiv A) A ≠ 0) :
    ∀ᶠ n in atTop, (opt n).k ≤ 3 := by
  classical
  let z : Fin 3 → ℝ := ![-A, 0, A]
  let m : Fin 3 → ℕ := ![1, 2, 1]
  have hz (i : Fin 3) : z i ∈ Icc (-A) A := by
    fin_cases i <;> simp [z, hA.le] <;> linarith
  have hm (i : Fin 3) : 1 ≤ m i := by fin_cases i <;> decide
  have hrange (t : ℝ) : t ∈ range z ↔ t = -A ∨ t = 0 ∨ t = A := by
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [z]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hgap : awgnKKTGap (awgnSymmBinaryPrior A) =
      fun t => symBinaryGaussDiv A t - symBinaryGaussDiv A A := by
    funext t
    simp [awgnKKTGap, awgnDiv_symmBinary_eq, awgnCap_symmBinary_eq]
  have hdiff : Differentiable ℝ (symBinaryGaussDiv A) := by
    have hC := (awgnDivC_differentiable_and_real hA.le
      (awgnSymmBinaryPrior_support hA.le))
    have heq : symBinaryGaussDiv A = fun t : ℝ =>
        (awgnDivC (awgnSymmBinaryPrior A) (t : ℂ)).re := by
      funext t
      rw [← awgnDiv_symmBinary_eq, hC.2 t, Complex.ofReal_re]
    rw [heq]
    exact Complex.reCLM.differentiable.comp ((hC.1.restrictScalars ℝ).comp
      Complex.ofRealCLM.differentiable)
  have hdgap : deriv (awgnKKTGap (awgnSymmBinaryPrior A)) = deriv (symBinaryGaussDiv A) := by
    funext t
    rw [hgap]
    exact ((hdiff t).hasDerivAt.sub_const _).deriv
  have hsec : iteratedDeriv 2 (awgnKKTGap (awgnSymmBinaryPrior A)) =
      deriv (deriv (symBinaryGaussDiv A)) := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hdgap]
  have hd (i : Fin 3) : iteratedDeriv (m i) (awgnKKTGap (awgnSymmBinaryPrior A)) (z i) ≠ 0 := by
    fin_cases i
    · change iteratedDeriv 1 (awgnKKTGap (awgnSymmBinaryPrior A)) (-A) ≠ 0
      rwa [iteratedDeriv_one, hdgap]
    · change iteratedDeriv 2 (awgnKKTGap (awgnSymmBinaryPrior A)) 0 ≠ 0
      rwa [hsec]
    · change iteratedDeriv 1 (awgnKKTGap (awgnSymmBinaryPrior A)) A ≠ 0
      rwa [iteratedDeriv_one, hdgap]
  obtain ⟨δ, hδ, hcounts⟩ := theorem5_part1_neighborhood_counts hA hb ha hb_tend ha_tend opt
    (awgnSymmBinaryPrior_support hA.le) hpk z m hz (fun t ht => (hc t ht).trans (hrange t).symm) hm hd
  let U := fun i => ball (z i) (δ i)
  have hbnd (i : Fin 3) : (if z i ∈ Ioo (-A) A then m i / 2 else (m i + 1) / 2) = 1 := by
    fin_cases i <;> simp [z, m, hA, mem_Ioo]
  filter_upwards [hcounts U (fun i => ball_mem_nhds _ (hδ i)) (fun _ => Subset.rfl)]
    with n ⟨hcover, hcap, _⟩
  let f := fun i : Fin (opt n).k => intensityToCentered (b n) (a n) ((opt n).pts i)
  let S := Finset.univ.image f
  have hfinj : Function.Injective f := by
    intro i j hij
    apply (opt n).pts_inj
    have h := congrArg (centeredToIntensity (b n) (a n)) hij
    simpa only [f, centeredToIntensity_intensityToCentered (hb n).le
      ((opt n).pts_mem i).1, centeredToIntensity_intensityToCentered (hb n).le
      ((opt n).pts_mem j).1] using h
  let pieces := fun i : Fin 3 => S.filter (fun x => x ∈ U i)
  have hsub : S ⊆ Finset.univ.biUnion pieces := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj⟩ := hcover i
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hj⟩⟩
  calc
    (opt n).k = S.card := by simp [S, Finset.card_image_of_injective _ hfinj]
    _ ≤ (Finset.univ.biUnion pieces).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin 3, (pieces j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin 3, 1 := Finset.sum_le_sum fun j _ => (hcap j).trans_eq (hbnd j)
    _ = 3 := by simp

/-- The three contacts at the Gaussian threshold give a uniform
three-atom cap for all sufficiently large dark currents. -/
theorem poisson_support_uniform_le_three_near_gaussian_threshold {A : ℝ} (hA : 0 < A)
    (hpk : ∀ t ∈ Icc (-A) A, symBinaryGaussDiv A t ≤ symBinaryGaussDiv A A)
    (hc : ∀ t ∈ Icc (-A) A, symBinaryGaussDiv A t = symBinaryGaussDiv A A ↔
      t = -A ∨ t = 0 ∨ t = A)
    (h₁ : deriv (symBinaryGaussDiv A) (-A) ≠ 0)
    (h₂ : deriv (deriv (symBinaryGaussDiv A)) 0 ≠ 0)
    (h₃ : deriv (symBinaryGaussDiv A) A ≠ 0) :
    ∃ B > 0, ∃ ε > 0, ∀ b a : ℝ, B ≤ b → 0 < a → |a - A| < ε →
      ∀ opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2), opt.k ≤ 3 := by
  by_contra! h
  have hseq (n : ℕ) : ∃ b a : ℝ, (n : ℝ) + 1 ≤ b ∧ 0 < a ∧
      |a - A| < 1 / ((n : ℝ) + 1) ∧
      ∃ opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2), 3 < opt.k :=
    h ((n : ℝ) + 1) (by positivity) (1 / ((n : ℝ) + 1)) (by positivity)
  choose b a hbn ha hdist opt hbad using hseq
  have hb n : 0 < b n := (by positivity : 0 < (n : ℝ) + 1).trans_le (hbn n)
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hb_lim := tendsto_atTop_mono hbn hn
  have heps : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  have ha_lim : Tendsto a atTop (𝓝 A) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
      rw [Real.dist_eq]
      exact (hdist n).le) heps
  have hkkt (t : ℝ) (ht : t ∈ Icc (-A) A) : awgnKKTGap (awgnSymmBinaryPrior A) t ≤ 0 := by
    simpa [awgnKKTGap, awgnDiv_symmBinary_eq, awgnCap_symmBinary_eq] using sub_nonpos.mpr (hpk t ht)
  have hzero (t : ℝ) (ht : t ∈ Icc (-A) A) : awgnKKTGap (awgnSymmBinaryPrior A) t = 0 ↔
      t = -A ∨ t = 0 ∨ t = A := by
    rw [awgnKKTGap, awgnDiv_symmBinary_eq, awgnCap_symmBinary_eq, sub_eq_zero]
    exact hc t ht
  have hf := poisson_support_eventually_le_three hA hb ha hb_lim ha_lim opt hkkt hzero h₁ h₂ h₃
  exact hf.exists.elim fun n hn => (not_lt_of_ge hn (hbad n))

/-- The uniform count cap and the binary threshold together give
exactly three Poisson atoms on a common right-hand interval. -/
theorem poisson_support_exact_three_above_binary_threshold {A : ℝ} (hA : 0 < A)
    {a_b : ℝ → ℝ} (hlimit : Tendsto a_b atTop (𝓝 A))
    (hcap : ∃ B > 0, ∃ ε > 0, ∀ b a : ℝ, B ≤ b → 0 < a → |a - A| < ε →
      ∀ opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2), opt.k ≤ 3)
    (hbinary : ∀ᶠ b in atTop, ∀ a : ℝ, 0 < a →
      ∀ opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2), opt.k = 2 ↔ a ≤ a_b b) :
    ∃ ε > 0, ∀ᶠ b in atTop, ∀ a : ℝ, a_b b < a → a < a_b b + ε →
      ∀ opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2), opt.k = 3 := by
  obtain ⟨B, hB, δ, hδ, hbound⟩ := hcap
  let ε := min (δ / 3) (A / 3)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεδ : ε ≤ δ / 3 := min_le_left _ _
  have hεA : ε ≤ A / 3 := min_le_right _ _
  have hab : ∀ᶠ b in atTop, a_b b ∈ ball A ε :=
    hlimit.eventually (ball_mem_nhds A hε)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop B, hab, hbinary] with b hb hclose hbin
  intro a hleft hright opt
  have hdiff : |a_b b - A| < ε := by simpa [Real.dist_eq] using mem_ball.mp hclose
  have ha : 0 < a := by linarith only [hA, hεA, (abs_lt.mp hdiff).1, hleft]
  have hain : |a - A| < δ := by
    apply abs_lt.mpr
    constructor <;> linarith only [hδ, hεδ, hleft, hright, (abs_lt.mp hdiff).1, (abs_lt.mp hdiff).2]
  have htop := hbound b a hb ha hain opt
  have hnot : opt.k ≠ 2 := by
    intro htwo
    exact (not_le_of_gt hleft) ((hbin a ha opt).mp htwo)
  have hpeak : 0 < 2 * a * b + a ^ 2 := by
    have hb' := hB.trans_le hb
    positivity
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := opt.endpoints
  have hbott : 2 ≤ opt.k := by
    by_contra! h
    have he : i = j := Fin.ext (by
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      omega)
    rw [he, hj] at hi
    exact hpeak.ne' hi
  omega

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.awgnDiv_symmBinary_eq,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.awgnCap_symmBinary_eq,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_support_uniform_le_three_near_gaussian_threshold,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_support_exact_three_above_binary_threshold] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
