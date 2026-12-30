import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianPlaneSpectrum
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianPolygon

open MeasureTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders
local notation "Plane" => Matrix (Fin 2) (Fin 2) ℝ

/-- A and B represent twice the unconditional and conditional covariance
of the real and imaginary coordinates, respectively. -/
noncomputable def gaussianDetInfo (μ : Measure ℝ) (A B : Plane) : ℝ :=
  ∫ s, Real.log ((1+s • A).det / (1+s • B).det) / 2 ∂μ

theorem gaussianDetInfo_factors (μ : Measure ℝ) (hs : ∀ᵐ s ∂μ, 0 ≤ s)
    (A B : Plane) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : ∀ s : ℝ, (1+s • A).det = (1+s*a)*(1+s*b))
    (hB : ∀ s : ℝ, (1+s • B).det = (1+s*c)*(1+s*d)) :
    gaussianDetInfo μ A B = gaussianCloudInfo μ a b c d := by
  unfold gaussianDetInfo gaussianCloudInfo
  apply integral_congr_ae
  filter_upwards [hs] with s h
  rw [hA, hB, ← div_mul_div_comm, Real.log_mul (by positivity) (by positivity)]

/-- Any component with the Gaussian determinant rate formulas and ordered
covariances belongs to the eigenvalue polygon. -/
theorem gaussianPolygon_of_determinants (μ₁ μ₂ : Measure ℝ)
    (hs₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hs₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (A B : Plane) (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A-B).PosSemidef)
    {p : ℝ} (ht : A.trace ≤ 2*p) {r : ℝ × ℝ} (h₁ : 0 ≤ r.1) (h₂ : 0 ≤ r.2)
    (hw : r.2 ≤ gaussianDetInfo μ₂ A B)
    (hs : r.1+r.2 ≤ gaussianDetInfo μ₁ A 0)
    (hm : r.1+r.2 ≤ gaussianDetInfo μ₁ B 0 + gaussianDetInfo μ₂ A B)
    [IsProbabilityMeasure μ₁] (hi : Integrable id μ₁) :
    gaussianPolygon μ₁ μ₂ p r := by
  obtain ⟨a,b,c,d,hc,hd,hca,hdb,hba,hdc,he,_,hf,hg⟩ :=
    plane_ordered_factors A B hA hB hAB
  have ha := hc.trans hca
  have hb := hd.trans hdb
  have hz (s : ℝ) : (1+s • (0 : Plane)).det = (1+s*(0 : ℝ))*(1+s*(0 : ℝ)) := by simp
  rw [gaussianDetInfo_factors μ₂ hs₂ A B ha hb hc hd hf hg] at hw hm
  rw [gaussianDetInfo_factors μ₁ hs₁ A 0 ha hb le_rfl le_rfl hf hz] at hs
  rw [gaussianDetInfo_factors μ₁ hs₁ B 0 hc hd le_rfl le_rfl hg hz] at hm
  refine ⟨h₁,h₂,a,b,c,d,hc,hd,hca,hdb,hba,hdc,he.le.trans ht,hw,hs,?_⟩
  have hid : gaussianCloudInfo μ₁ a b 0 0 - gaussianCloudInfo μ₁ a b c d =
      gaussianCloudInfo μ₁ c d 0 0 := by
    rw [gaussianCloudInfo_eq μ₁ hi hs₁ ha hb le_rfl le_rfl,
      gaussianCloudInfo_eq μ₁ hi hs₁ ha hb hc hd, gaussianCloudInfo_eq μ₁ hi hs₁ hc hd le_rfl le_rfl]
    simp only [mul_zero, add_zero, Real.log_one, integral_zero]
    ring
  rw [hid]
  exact hm

open Lean in
run_cmd do
  for decl in [``gaussianDetInfo, ``gaussianDetInfo_factors, ``gaussianPolygon_of_determinants] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
