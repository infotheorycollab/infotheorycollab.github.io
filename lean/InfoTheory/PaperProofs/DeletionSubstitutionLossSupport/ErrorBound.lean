import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BridgePair
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WindowWeights
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Bridge
open scoped ProbabilityTheory RealInnerProductSpace
variable {b : ℕ} {T a δ θ : ℝ} {u : Fin b → ℝ}
noncomputable section

abbrev noisy (T : ℝ) (u : Fin b → ℝ) := (bridge T u).prod (stdGaussian (Sample b))
abbrev observable (b : ℕ) := Twins b →L[ℝ] ℝ

def source (a : ℝ) (i : Fin b) : observable b :=
  a • (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

def white (i : Fin b) : observable b :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

theorem source_apply (i : Fin b) (p : Twins b) : source a i p = a*p.1 i := rfl
theorem white_apply (i : Fin b) (p : Twins b) : white i p = p.2 i := rfl

theorem noisy_mean (T : ℝ) (u : Fin b → ℝ) : (∫ p, id p ∂noisy T u) = 0 := by
  have hl : Integrable id (bridge T u) := IsGaussian.integrable_id
  have hr : Integrable id (stdGaussian (Sample b)) := IsGaussian.integrable_id
  change (∫ p, (id p.1,id p.2) ∂noisy T u) = 0
  rw [integral_pair (hl.comp_fst _) (hr.comp_snd _),integral_fun_fst id,integral_fun_snd id]
  simp [bridge]

theorem noisy_second (T : ℝ) (u : Fin b → ℝ) (L K : observable b) :
    (∫ p, L p * K p ∂noisy T u) = covarianceBilinDual (noisy T u) L K := by
  rw [covarianceBilinDual_apply' IsGaussian.memLp_two_id,noisy_mean]
  simp

theorem noisy_integrable (T : ℝ) (u : Fin b → ℝ) (L K : observable b) :
    Integrable (fun p => L p * K p) (noisy T u) :=
  (IsGaussian.hasGaussianLaw_id.map L).memLp_two.integrable_mul
    (IsGaussian.hasGaussianLaw_id.map K).memLp_two

theorem source_cov (hT : 0 < T) (hu : ∀ i, u i ∈ Set.Icc 0 T) (i j : Fin b) :
    covarianceBilinDual (noisy T u) (source a i) (source a j) =
      a^2 * (min (u i) (u j) - u i*u j/T) := by
  have hm (i : Fin b) : Measurable (fun x : Sample b => x i) := by fun_prop
  unfold source
  rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
  change a * (a * cov[fun p : Twins b => p.1 i,fun p => p.1 j; noisy T u]) = _
  rw [← covariance_map_fun (hm i).aestronglyMeasurable (hm j).aestronglyMeasurable
    measurable_fst.aemeasurable,measurePreserving_fst.map_eq,
    covariance_eval_multivariateGaussian (grid_psd hT hu)]
  simp only [covMatrix,Matrix.of_apply]
  ring

theorem source_white (T : ℝ) (u : Fin b → ℝ) (i j : Fin b) :
    covarianceBilinDual (noisy T u) (source a i) (white j) = 0 := by
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
  have h := (indepFun_prod (μ := bridge T u) (ν := stdGaussian (Sample b))
    (show Measurable (fun x : Sample b => a*x i) by fun_prop)
    (show Measurable (fun x : Sample b => x j) by fun_prop))
  exact h.covariance_eq_zero (IsGaussian.hasGaussianLaw_id.map (source a i)).memLp_two
    (IsGaussian.hasGaussianLaw_id.map (white j)).memLp_two

theorem white_cov (T : ℝ) (u : Fin b → ℝ) (i j : Fin b) :
    covarianceBilinDual (noisy T u) (white i) (white j) = if i = j then 1 else 0 := by
  have hm (i : Fin b) : Measurable (fun x : Sample b => x i) := by fun_prop
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
  change cov[fun p : Twins b => p.2 i,fun p => p.2 j; noisy T u] = _
  rw [← covariance_map_fun (hm i).aestronglyMeasurable (hm j).aestronglyMeasurable
    measurable_snd.aemeasurable,measurePreserving_snd.map_eq]
  have he (i : Fin b) : (fun x : Sample b => x i) =
      fun x => ⟪EuclideanSpace.basisFun (Fin b) ℝ i,x⟫ := by ext; simp [PiLp.inner_apply]
  rw [he i,he j,← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_stdGaussian,innerSL_apply_apply]
  simp [PiLp.inner_apply,eq_comm]

end

run_cmd do
  for result in #[``source_apply, ``white_apply, ``noisy_mean, ``noisy_second, ``noisy_integrable, ``source_cov, ``source_white, ``white_cov] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Bridge
open scoped ProbabilityTheory RealInnerProductSpace
variable {b : ℕ} {T a δ θ : ℝ} {u : Fin b → ℝ}
noncomputable section
variable [NeZero b] {i j : ℕ}

abbrev testCov (b : ℕ) (δ : ℝ) := covarianceBilinDual (noisy (b*δ) (clocks b δ))

def stepX (b : ℕ) [NeZero b] (a : ℝ) (i : ℕ) := source a (ix b i)

def jump (b : ℕ) [NeZero b] (a : ℝ) (i : ℕ) :=
  stepX b a (i+1) - stepX b a i

def err (b : ℕ) [NeZero b] (a θ : ℝ) : ℕ → observable b
  | 0 => stepX b a 0
  | i+1 => (1-θ) • err b a θ i + jump b a i - θ • white (ix b i)

theorem step_cov (hδ : 0 < δ) (h : i ≤ j) (hj : j < b) :
    testCov b δ (stepX b a i) (stepX b a j) =
      a^2 * (i*δ - i*δ*(j*δ)/(b*δ)) := by
  have hT : 0 < (b:ℝ)*δ := mul_pos (Nat.cast_pos.mpr (NeZero.pos b)) hδ
  rw [stepX,stepX,source_cov hT (clocks_range hδ)]
  unfold clocks
  rw [ix_val hj,ix_val (h.trans_lt hj),
    min_eq_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hδ.le)]

theorem jump_cov (hδ : 0 < δ) (h : i < j) (hj : j+1 < b) :
    testCov b δ (jump b a i) (jump b a j) ≤ 0 := by
  unfold jump
  simp only [map_sub,ContinuousLinearMap.sub_apply]
  rw [
    step_cov hδ (i := i+1) (by omega) hj,step_cov hδ (i := i) (by omega) hj,
    step_cov hδ h (show j < b by omega),step_cov hδ h.le (show j < b by omega)]
  push_cast
  exact le_of_eq_of_le (show _ = -(a^2 * δ^2/(b*δ)) by ring)
    (neg_nonpos.mpr (by positivity))

theorem jump_var (hδ : 0 < δ) (hi : i+1 < b) :
    testCov b δ (jump b a i) (jump b a i) ≤ a^2*δ := by
  unfold jump
  simp only [map_sub,ContinuousLinearMap.sub_apply]
  rw [
    covarianceBilinDual_comm (stepX b a (i+1)) (stepX b a i),
    step_cov hδ le_rfl hi,step_cov hδ i.le_succ hi,
    step_cov hδ le_rfl (show i < b by omega)]
  push_cast
  exact le_of_eq_of_le (show _ = a^2*δ-a^2*δ^2/(b*δ) by ring)
    (sub_le_self _ (by positivity))

theorem jump_white (δ a : ℝ) (i j : ℕ) : testCov b δ (jump b a i) (white (ix b j)) = 0 := by
  simp [jump,stepX,testCov,source_white]

theorem err_white (δ a θ : ℝ) (h : i ≤ j) (hj : j < b) :
    testCov b δ (err b a θ i) (white (ix b j)) = 0 := by
  induction i with
  | zero => exact source_white _ _ _ _
  | succ i ih =>
    have hn : ix b i ≠ ix b j := by
      intro he
      have hval := congrArg Fin.val he
      rw [ix_val hj,ix_val (show i < b by omega)] at hval
      omega
    rw [err,map_sub,ContinuousLinearMap.sub_apply,map_add,ContinuousLinearMap.add_apply,
      map_smul,map_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      ih (by omega),jump_white,white_cov,if_neg hn]
    simp

theorem err_jump (hδ : 0 < δ) (hθ : θ ≤ 1) (h : i ≤ j) (hj : j+1 < b) :
    testCov b δ (err b a θ i) (jump b a j) ≤ 0 := by
  induction i with
  | zero =>
    rw [err,jump,map_sub,step_cov hδ (by omega) hj,step_cov hδ (by omega) (show j < b by omega)]
    simp
  | succ i ih =>
    rw [err,map_sub,ContinuousLinearMap.sub_apply,map_add,ContinuousLinearMap.add_apply,
      map_smul,map_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      covarianceBilinDual_comm (white (ix b i)) _,jump_white,smul_zero,sub_zero,smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ) (ih (by omega)))
      (jump_cov hδ h hj)

end

run_cmd do
  for result in #[``step_cov, ``jump_cov, ``jump_var, ``jump_white, ``err_white, ``err_jump] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Bridge
open scoped ProbabilityTheory RealInnerProductSpace
variable {b : ℕ} {T a δ θ : ℝ} {u : Fin b → ℝ}
noncomputable section
variable [NeZero b] {i j : ℕ}

theorem err_rec (hi : i < b) (δ a θ : ℝ) :
    testCov b δ (err b a θ (i+1)) (err b a θ (i+1)) =
    (1-θ)^2 * testCov b δ (err b a θ i) (err b a θ i) +
    2*(1-θ)*testCov b δ (err b a θ i) (jump b a i) +
    testCov b δ (jump b a i) (jump b a i) + θ^2 := by
  have h₁ : testCov b δ (white (ix b i)) (err b a θ i) = 0 := by
    rw [covarianceBilinDual_comm,err_white δ a θ le_rfl hi]
  have h₂ : testCov b δ (white (ix b i)) (jump b a i) = 0 := by
    rw [covarianceBilinDual_comm,jump_white]
  have h₃ : testCov b δ (white (ix b i)) (white (ix b i)) = 1 := by
    rw [white_cov,if_pos rfl]
  have h₄ : testCov b δ (jump b a i) (err b a θ i) =
      testCov b δ (err b a θ i) (jump b a i) := covarianceBilinDual_comm _ _
  rw [err]
  simp only [map_add,map_smul,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,h₁,h₂,h₃,h₄,jump_white,err_white δ a θ le_rfl hi]
  ring

theorem err_bound (hδ : 0 < δ) (hδ' : δ ≤ 1/50) (ha : a^2 = 2/5*δ)
    (ht : θ = 16/25*δ) (hi : i < b) :
    testCov b δ (err b a θ i) (err b a θ i) ≤ θ := by
  have hθ : θ ≤ 1 := by linarith
  induction i with
  | zero =>
    rw [err,step_cov hδ le_rfl hi]
    simp
    linarith
  | succ i ih =>
    have h := show i < b by omega
    rw [err_rec h]
    refine le_trans (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ih h) (sq_nonneg _))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sub_nonneg.mpr hθ))
        (err_jump hδ hθ le_rfl hi))) (jump_var hδ hi)) le_rfl) ?_
    rw [ha,ht]
    nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hδ')]

end

run_cmd do
  for result in #[``err_rec, ``err_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
