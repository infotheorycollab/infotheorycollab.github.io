import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ForecastNormal
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Bridge
open scoped ProbabilityTheory RealInnerProductSpace
variable {b : ℕ} {T a δ θ : ℝ} {u : Fin b → ℝ}
noncomputable section
variable [NeZero b] {i j : ℕ}

def budgetItem (a θ : ℝ) (i : ℕ) (p : Twins b) :=
  err b a θ i p * err b a θ i p / 2 -
  (stepX b a i p - err b a θ i p) * white (ix b i) p

theorem budgetItem_int (δ a θ : ℝ) (i : ℕ) :
    Integrable (budgetItem (b := b) a θ i) (noisy (b*δ) (clocks b δ)) :=
  ((noisy_integrable _ _ (err b a θ i) (err b a θ i)).div_const 2).sub
    (noisy_integrable _ _ (stepX b a i - err b a θ i) (white (ix b i)))

theorem budgetItem_le (hδ : 0 < δ) (hδ' : δ ≤ 1/50) (ha : a^2 = 2/5*δ)
    (ht : θ = 16/25*δ) (hi : i < b) :
    (∫ p, budgetItem a θ i p ∂noisy (b*δ) (clocks b δ)) ≤ θ/2 := by
  let g := stepX b a i - err b a θ i
  have hi' := (noisy_integrable (b*δ) (clocks b δ) (err b a θ i) (err b a θ i)).div_const 2
  change (∫ p, err b a θ i p * err b a θ i p / 2 - g p * white (ix b i) p
    ∂noisy (b*δ) (clocks b δ)) ≤ θ/2
  rw [integral_sub hi' (noisy_integrable _ _ g _),integral_div,noisy_second,noisy_second]
  unfold g
  rw [map_sub,ContinuousLinearMap.sub_apply,stepX,source_white,err_white δ a θ le_rfl hi,
    sub_zero,sub_zero]
  exact div_le_div_of_nonneg_right (err_bound hδ hδ' ha ht hi) (by norm_num)

theorem predictiveScore_eq_budget (a θ : ℝ) (p : Twins b) :
    predictiveScore θ (padded (observation a p)) b =
      ‖a • p.1‖^2/2 - ∑ i ∈ Finset.range b, budgetItem a θ i p := by
  rw [EuclideanSpace.norm_sq_eq]
  have h : (∑ i : Fin b, ‖(a • p.1) i‖^2) =
      ∑ i ∈ Finset.range b, stepX b a i p ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [stepX,show ix b j.val = j from Fin.ext (ix_val j.isLt),Real.norm_eq_abs,sq_abs]
    rfl
  rw [h,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [predict_err a θ p hi'.le,padded_obs a p hi',budgetItem]
  ring

end

run_cmd do
  for result in #[``budgetItem_int, ``budgetItem_le, ``predictiveScore_eq_budget] do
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
open scoped ENNReal
open Empirical

theorem scaled_bridge_square (T a : ℝ) (u : Fin b → ℝ) :
    Integrable (fun z => ‖a • z‖^2) (bridge T u) := by
  have h := IsGaussian.memLp_id (bridge T u) ((2:ℕ) : ℝ≥0∞) (by simp)
  simpa only [id_eq,norm_smul,mul_pow] using h.integrable_norm_pow'.const_mul (‖a‖^2)

theorem scaled_info (hδ : 0 < δ) (hδ' : δ ≤ 1/50) (ha : a^2 = 2/5*δ) :
    population (bridge (b*δ) (clocks b δ)) (fun z => a • z) ≤ 8/25 * (b*δ) := by
  let μ := bridge (b*δ) (clocks b δ)
  let ν := noisy (b*δ) (clocks b δ)
  let θ := 16/25*δ
  let g := fun y : Sample b => predictiveScore θ (padded y) b
  let e := fun z : Sample b => ‖a • z‖^2/2
  let B := fun p : Twins b => ∑ i ∈ Finset.range b, budgetItem a θ i p
  have he : Integrable e μ := (scaled_bridge_square _ _ _).div_const 2
  have hb : Integrable B ν := integrable_finsetSum _ (fun i _ => budgetItem_int δ a θ i)
  have hg : Measurable g := by unfold g; apply Continuous.measurable; fun_prop
  have hg' : (fun p : Twins b => g (a • p.1 + p.2)) = (fun p => e p.1 - B p) :=
    funext (predictiveScore_eq_budget a θ)
  have hi : Integrable (fun p : Twins b => g (a • p.1 + p.2)) ν := by
    rw [hg']
    exact (he.comp_fst _).sub hb
  have h := population_test (x := fun z => a • z) (μ := μ) (by fun_prop)
    (scaled_bridge_square _ _ _) hg hi (forecast_normal θ)
  rw [hg',integral_sub (he.comp_fst _) hb,integral_fun_fst e,probReal_univ,one_smul] at h
  change _ ≤ (∫ z,e z ∂μ) - ((∫ z,e z ∂μ) - ∫ p,B p ∂ν) at h
  rw [sub_sub_cancel] at h
  apply h.trans
  unfold B
  rw [integral_finsetSum _ (fun i _ => budgetItem_int δ a θ i)]
  refine le_trans (Finset.sum_le_sum (fun i hi => budgetItem_le hδ hδ' ha (θ := θ) rfl
    (Finset.mem_range.mp hi))) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold θ
  exact le_of_eq (by ring)

end

run_cmd do
  for result in #[``scaled_bridge_square, ``scaled_info] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
