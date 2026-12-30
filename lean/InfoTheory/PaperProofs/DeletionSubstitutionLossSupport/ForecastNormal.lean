import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ErrorBound
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PairAffinity
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Tilt
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open InnerProductSpace Shift Empirical
open scoped RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {x : Ω → E} {R : ℝ}
open Observation

theorem shifted_test_integrable {g : E → ℝ} (hg : Measurable g) (a : E)
    (hi : Integrable (fun z => g (a+z)) (stdGaussian E)) :
    Integrable (fun y => likelihood a y * g y) (stdGaussian E) := by
  have he : Integrable g (shifted a) := by
    rw [shifted_eq,integrable_map_measure hg.aestronglyMeasurable (by fun_prop)]
    exact hi
  rw [shifted,integrable_withDensity_iff_integrable_smul' (by unfold likelihood; fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at he
  simpa only [ENNReal.toReal_ofReal (lik_pos _ _).le,smul_eq_mul] using he

theorem shifted_test {g : E → ℝ} (hg : Measurable g) (a : E) :
    (∫ y, likelihood a y * g y ∂stdGaussian E) = ∫ z, g (a+z) ∂stdGaussian E := by
  rw [← shifted_integral,shifted_eq,integral_map (by fun_prop) hg.aestronglyMeasurable]

theorem predictive_integrable (hx : Measurable x) {g : E → ℝ} (hg : Measurable g)
    (hi : Integrable (fun p : Ω × E => g (x p.1 + p.2)) (μ.prod (stdGaussian E))) :
    Integrable (fun p : Ω × E => likelihood (x p.1) p.2 * g p.2)
      (μ.prod (stdGaussian E)) := by
  apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; unfold likelihood; fun_prop)).mpr
  constructor
  · filter_upwards [hi.prod_right_ae] with a ha
    exact shifted_test_integrable hg (x a) ha
  apply hi.integral_norm_prod_left.congr
  filter_upwards with a
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (lik_pos _ _)]
  exact (shifted_test (show Measurable (fun y => |g y|) by fun_prop) (x a)).symm

theorem predictive_mean (hx : Measurable x) {g : E → ℝ} (hg : Measurable g)
    (hi : Integrable (fun p : Ω × E => g (x p.1 + p.2)) (μ.prod (stdGaussian E))) :
    Integrable (fun y => mixDensity μ x y * g y) (stdGaussian E) ∧
    (∫ y, mixDensity μ x y * g y ∂stdGaussian E) =
      ∫ p : Ω × E, g (x p.1+p.2) ∂μ.prod (stdGaussian E) := by
  have h := predictive_integrable hx hg hi
  refine ⟨?_,?_⟩
  · have hv := h.integral_prod_right
    simp only [integral_mul_const] at hv
    exact hv
  rw [integral_prod _ hi]
  have he := integral_integral_swap (f := fun a y => likelihood (x a) y * g y) h
  simp only [shifted_test hg,integral_mul_const] at he
  exact he.symm

theorem population_test (hx : Measurable x) (h2 : Integrable (fun a => ‖x a‖^2) μ)
    {g : E → ℝ} (hg : Measurable g)
    (hi : Integrable (fun p : Ω × E => g (x p.1+p.2)) (μ.prod (stdGaussian E)))
    (ht : (∫ y, exp (g y) ∂stdGaussian E) = 1) :
    population μ x ≤ (∫ a, ‖x a‖^2/2 ∂μ) - ∫ p : Ω × E, g (x p.1+p.2) ∂μ.prod (stdGaussian E) := by
  obtain ⟨hm,he⟩ := predictive_mean hx hg hi
  have hh : Integrable (fun y => exp (g y)) (stdGaussian E) :=
    by by_contra hn; rw [integral_undef hn] at ht; norm_num at ht
  have hd : Integrable (fun y => phi (mixDensity μ x y)) (stdGaussian E) := by
    apply (power_density hx h2).1.mono' (divergence_measurable hx).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (phi_bracket (density_positive hx y)).1]
    exact sub_nonneg.mp (mean_phi (fun a => lik_pos (x a) y) (likelihood_mem x hx y)).1
  unfold population
  apply sub_le_sub_left
  have h₁ : Integrable (fun y => mixDensity μ x y * g y - exp (g y)) (stdGaussian E) := hm.sub hh
  have h := integral_mono (h₁.add (integrable_const 1)) hd (fun y => by
    have hv := (phi_error (density_positive (μ := μ) hx y) (exp_pos (g y))).1
    simp only [phi,term,log_exp] at hv
    simp only [Pi.add_apply,phi,term]
    linarith)
  simp only [Pi.add_apply] at h
  rw [integral_add h₁ (integrable_const _),integral_sub hm hh,ht,he,integral_const,
    probReal_univ,one_smul,sub_add_cancel] at h
  exact h

run_cmd do
  for result in #[``shifted_test_integrable, ``shifted_test, ``predictive_integrable, ``predictive_mean, ``population_test] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real
variable {b : ℕ}
noncomputable section

def predict (θ : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => (1-θ)*predict θ y i + θ*y i

def predictiveScore (θ : ℝ) (y : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (predict θ y i * y i - predict θ y i ^ 2/2)

def padded (y : Fin b → ℝ) (i : ℕ) := if h : i < b then y ⟨i,h⟩ else 0

theorem predict_congr (θ : ℝ) (y z : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, y i = z i) :
    predict θ y n = predict θ z n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [predict,predict,ih (fun i hi => h i (by omega)),h n n.lt_succ_self]

@[fun_prop] theorem predict_continuous (θ : ℝ) (n : ℕ) :
    Continuous (fun y => predict θ y n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => simp only [predict]; fun_prop

@[fun_prop] theorem padded_continuous : Continuous (@padded b) := by
  apply continuous_pi
  intro i
  unfold padded
  split <;> fun_prop

@[fun_prop] theorem predictiveScore_continuous (θ : ℝ) (n : ℕ) :
    Continuous (fun y => predictiveScore θ y n) := by
  unfold predictiveScore
  fun_prop

theorem predictiveScore_snoc (θ : ℝ) (y : Fin b → ℝ) (x : ℝ) :
    predictiveScore θ (padded (@Fin.snoc b (fun _ => ℝ) y x)) (b+1) =
    predictiveScore θ (padded y) b + (predict θ (padded y) b*x - predict θ (padded y) b^2/2) := by
  let z := @Fin.snoc b (fun _ => ℝ) y x
  have he (i : ℕ) (hi : i < b) : padded z i = padded y i := by
    rw [padded,dif_pos (by omega),padded,dif_pos hi]
    exact @Fin.snoc_castSucc b (fun _ => ℝ) x y ⟨i,hi⟩
  have hf (i : ℕ) (hi : i ≤ b) := predict_congr θ (padded z) (padded y) i
    (fun j hj => he j (hj.trans_le hi))
  have hg : padded z b = x := by
    rw [padded,dif_pos b.lt_succ_self]
    exact Fin.snoc_last _ _
  unfold predictiveScore
  rw [Finset.sum_range_succ,hf b le_rfl,hg]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [hf i h.le,he i h]

theorem predictiveScore_innovation (u m : ℝ) :
    (∫ x, exp (u+(m*x-m^2/2)) ∂gaussianReal 0 1) = exp u := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) m
  simp only [mgf,zero_mul,NNReal.coe_one,one_mul,zero_add] at h
  simp_rw [exp_add,exp_sub]
  rw [integral_const_mul,integral_div,h,div_self (exp_pos _).ne',mul_one]

end

run_cmd do
  for result in #[``predict_congr, ``predict_continuous, ``padded_continuous, ``predictiveScore_continuous, ``predictiveScore_snoc, ``predictiveScore_innovation] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real
variable {b : ℕ}
noncomputable section

def gammaPi (b : ℕ) := Measure.pi (fun _ : Fin b => gaussianReal 0 1)

instance (b : ℕ) : IsProbabilityMeasure (gammaPi b) := by unfold gammaPi; infer_instance

theorem exp_integrable_of_one {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (h : (∫ x, f x ∂μ) = 1) : Integrable f μ := by
  by_contra hn
  rw [integral_undef hn] at h
  norm_num at h

set_option maxHeartbeats 550000 in
theorem predictiveScore_normal (θ : ℝ) (n : ℕ) :
    (∫ y, exp (predictiveScore θ (padded y) n) ∂gammaPi n) = 1 := by
  induction n with
  | zero => simp [predictiveScore]
  | succ n ih =>
    let h (p : ℝ × (Fin n → ℝ)) := exp (predictiveScore θ (padded p.2) n +
      (predict θ (padded p.2) n*p.1 - predict θ (padded p.2) n^2/2))
    have hx (y) : (∫ x, h (x,y) ∂gaussianReal 0 1) = exp (predictiveScore θ (padded y) n) :=
      predictiveScore_innovation (predictiveScore θ (padded y) n) (predict θ (padded y) n)
    have hi : Integrable h ((gaussianReal 0 1).prod (gammaPi n)) := by
      apply (integrable_prod_iff' (by apply Continuous.aestronglyMeasurable; unfold h; fun_prop)).mpr
      constructor
      · filter_upwards with y
        by_contra hn
        have hh := hx y
        rw [integral_undef hn] at hh
        exact (exp_pos _).ne hh
      apply (exp_integrable_of_one ih).congr
      filter_upwards with y
      have ha (x) : ‖h (x,y)‖ = h (x,y) := by unfold h; rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      simp only [ha]
      exact (hx y).symm
    unfold gammaPi
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1)
      (Fin.last n)).symm).integral_comp']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_last',predictiveScore_snoc]
    change (∫ p, h p ∂(gaussianReal 0 1).prod (gammaPi n)) = 1
    rw [integral_prod_symm _ hi]
    simp only [hx]
    exact ih

theorem forecast_normal (θ : ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin b), exp (predictiveScore θ (padded y) b)
      ∂stdGaussian (EuclideanSpace ℝ (Fin b))) = 1 := by
  rw [← map_pi_eq_stdGaussian,integral_map (by fun_prop)
    (by apply Continuous.aestronglyMeasurable; fun_prop)]
  exact predictiveScore_normal θ b

end

run_cmd do
  for result in #[``exp_integrable_of_one, ``predictiveScore_normal, ``forecast_normal] do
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

def observation (a : ℝ) (p : Twins b) := a • p.1 + p.2

theorem padded_obs (a : ℝ) (p : Twins b) (hi : i < b) :
    padded (observation a p) i = stepX b a i p + white (ix b i) p := by
  have he : ix b i = ⟨i,hi⟩ := Fin.ext (ix_val hi)
  rw [padded,dif_pos hi,stepX,he]
  rfl

theorem predict_err (a θ : ℝ) (p : Twins b) (hi : i ≤ b) :
    predict θ (padded (observation a p)) i = stepX b a i p - err b a θ i p := by
  induction i with
  | zero => simp [predict,err]
  | succ i ih =>
    rw [predict,ih (by omega),padded_obs a p (show i < b by omega),err,jump]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

end

run_cmd do
  for result in #[``padded_obs, ``predict_err] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
