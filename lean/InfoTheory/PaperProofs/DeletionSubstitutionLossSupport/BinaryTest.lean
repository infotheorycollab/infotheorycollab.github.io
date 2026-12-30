import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GaussianTest

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

open scoped ENNReal
open Shift

noncomputable def fair : Measure Bool :=
  (2:ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

instance fair_prob : IsProbabilityMeasure fair := by
  constructor
  simp [fair]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

theorem fair_integral (g : Bool → ℝ) : ∫ z, g z ∂fair = (g false + g true)/2 := by
  rw [fair,integral_smul_measure,integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp [div_eq_mul_inv,mul_comm]

noncomputable def response (x : ℝ) (z : Bool) := if z then 1+x else 1-x

noncomputable def binary (s : ι → ℝ) (hs : ∀ i, |s i| = 1) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hl : ρ ≤ 1/2) : Test ι where
  Space := Bool
  measurableSpace := inferInstance
  base := fair
  prob := inferInstance
  L i := response (ρ*s i)
  pos i z := by
    have h : |ρ*s i| ≤ 1/2 := by rw [abs_mul,hs,abs_of_nonneg hρ,mul_one]; exact hl
    rw [abs_le] at h
    unfold response
    split <;> linarith
  meas i := measurable_of_finite _
  total i := by rw [fair_integral]; simp [response]
  pair _ _ := Integrable.of_finite

theorem response_integral (x : ℝ) (hx : |x| ≤ 1/2) :
    ∫ z, term (response x z) ∂fair = log 2 - binEntropy ((1-x)/2) := by
  rw [fair_integral]
  rw [abs_le] at hx
  simp only [response,Bool.false_eq_true,↓reduceIte,term,binEntropy,
    show 1-(1-x)/2 = (1+x)/2 by ring,log_inv,log_div (show 1-x ≠ 0 by linarith) (show (2:ℝ) ≠ 0 by norm_num),
    log_div (show 1+x ≠ 0 by linarith) (show (2:ℝ) ≠ 0 by norm_num)]
  ring

theorem binary_mass (p : ProbDist ι) (s : ι → ℝ) (hs : ∀ i, |s i| = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ ≤ 1/2) (z : Bool) :
    mass (binary s hs ρ hρ hl) p z = response (ρ * mean p s) z := by
  have he : ∑ i, p.pmf i * (ρ*s i) = ρ * mean p s := by
    simp only [mean,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  cases z <;> simp [mass,binary,response,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,p.sum_one,he]

theorem binary_info (p : ProbDist ι) (s : ι → ℝ) (hs : ∀ i, |s i| = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ ≤ 1/2) :
    info (binary s hs ρ hρ hl) p = binaryInformation p s ρ := by
  let A := binary s hs ρ hρ hl
  rw [info]
  unfold density
  rw [integral_sub (label_term_integrable A p) (mass_term_integrable A p)]
  rw [integral_finsetSum _ (fun i _ => (term_integrable A _ (A.pos i) (A.meas i)
    (A.pair i i)).const_mul _)]
  have h1 (i : ι) : ∫ z, p.pmf i * term (A.L i z) ∂A.base =
      p.pmf i * (log 2 - binEntropy ((1-ρ*s i)/2)) := by
    rw [integral_const_mul]
    congr 1
    exact response_integral _ (by rw [abs_mul,hs,abs_of_nonneg hρ,mul_one];exact hl)
  have h2 : ∫ z, term (mass A p z) ∂A.base = log 2 - binEntropy ((1-ρ*mean p s)/2) := by
    change (∫ z : Bool, term (mass (binary s hs ρ hρ hl) p z) ∂fair) = _
    simp_rw [binary_mass p s hs hρ hl]
    exact response_integral _ (by rw [abs_mul,abs_of_nonneg hρ]; exact
      (mul_le_of_le_one_right hρ (sign_mean p s hs)).trans hl)
  simp_rw [h1,h2]
  unfold binaryInformation
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,p.sum_one]
  ring

run_cmd do
  for result in #[``fair_prob, ``fair_integral, ``response_integral, ``binary_mass, ``binary_info] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
