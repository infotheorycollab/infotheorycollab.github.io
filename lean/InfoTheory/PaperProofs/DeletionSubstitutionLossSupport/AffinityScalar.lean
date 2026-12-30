import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.InformationIdentity
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open InnerProductSpace Shift Empirical
open scoped RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {x : Ω → E} {R : ℝ}
open Observation

theorem tangent_sqrt {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (u : ℝ) :
    exp (-u)*((2+u+log m)*l - term l) ≤ 2*exp (-u/2)*√m*√l := by
  have h := log_le_sub_one_of_pos (show 0 < exp (u/2)*√m/√l by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp,
    log_sqrt hm.le,log_sqrt hl.le] at h
  have he : exp (-u/2) = exp (-u)*exp (u/2) := by rw [← exp_add]; congr 1; ring
  have hl' : l*(exp (u/2)*√m/√l) = exp (u/2)*√m*√l := by
    field_simp
    rw [sq_sqrt hl.le]
  rw [he,term]
  have ht := mul_le_mul_of_nonneg_left h hl.le
  rw [mul_sub,mul_sub,hl'] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (exp_pos (-u)).le]

theorem affinity_scalar {f : Ω → ℝ} (hp : ∀ z, 0 < f z) (hi : MemLp f 2 μ) (u : ℝ) :
    let m := ∫ z, f z ∂μ
    exp (-u)*((1+u)*m - ((∫ z, phi (f z) ∂μ) - phi m)) ≤ (∫ z, √(f z) ∂μ)^2 := by
  let m := ∫ z, f z ∂μ
  have h1 := hi.integrable (by norm_num)
  have hm : 0 < m := positive_mean hp h1
  have hs : Integrable (fun z => √(f z)) μ := by
    apply (h1.add (integrable_const 1)).mono' hi.aemeasurable.sqrt.aestronglyMeasurable
    filter_upwards with z
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    nlinarith [sq_sqrt (hp z).le,sq_nonneg (√(f z)-1)]
  have ht : Integrable (fun z => term (f z)) μ := by
    have h := (phi_integrable hp hi).add (h1.sub (integrable_const 1))
    simpa only [Pi.add_def,Pi.sub_def,phi,sub_add_cancel] using h
  have he := integral_mono
    ((((h1.const_mul (2+u+log m)).sub ht).const_mul (exp (-u))))
    (hs.const_mul (2*exp (-u/2)*√m)) (fun z => tangent_sqrt (hp z) hm u)
  simp only [Pi.sub_apply] at he
  rw [integral_const_mul,integral_const_mul,integral_sub (h1.const_mul _) ht,
    integral_const_mul] at he
  have hphi : (∫ z, phi (f z) ∂μ) = (∫ z, term (f z) ∂μ) - (m-1) := by
    have hg : Integrable (fun z => f z - 1) μ := h1.sub (integrable_const 1)
    unfold phi
    rw [integral_sub ht hg,integral_sub h1 (integrable_const 1)]
    simp [m]
  have hb := sq_nonneg ((∫ z, √(f z) ∂μ) - exp (-u/2)*√m)
  rw [sub_sq,mul_pow,sq_sqrt hm.le,← exp_nat_mul] at hb
  norm_num at hb
  rw [show 2*(-u/2) = -u by ring] at hb
  dsimp only
  rw [hphi]
  unfold phi term
  unfold term at he
  unfold m at *
  linarith only [he,hb]

run_cmd do
  for result in #[``tangent_sqrt, ``affinity_scalar] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
