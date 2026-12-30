import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.EntropyPolyLipschitz
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixtureInformation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.AveragedPolynomial

/-! Changes in a finite row propagate through the Gaussian mixture
and its polynomial integral at most linearly in the row ℓ¹ distance. -/

open MeasureTheory Finset

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I]

private theorem abs_mixture_integral (p : I → ℝ) (b : I → Fin 2 → ℝ) (s : ℝ) :
    Integrable (finitePlaneMixture p b s) ∧
      (∫ y, finitePlaneMixture p b s y) = (∑ i, p i) * Real.pi := by
  have h (i) := fadingPlaneBump_integral zero_lt_one (Real.sqrt s • b i)
  have hi (i) := (h i).1.const_mul (p i)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  unfold finitePlaneMixture
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul, fun i => (h i).2,div_one]
  rw [← Finset.sum_mul]

theorem fixedPlanePolynomial_lipschitz {p q : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∑ i, q i = 1)
    (b : I → Fin 2 → ℝ) {s : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    |finitePlanePolynomial p b (fun c => Real.exp (-s*c)) N -
      finitePlanePolynomial q b (fun c => Real.exp (-s*c)) N| ≤ 2*N*∑ i, |p i-q i| := by
  let r := fun i => |p i-q i|
  let P := fun y => entropyPoly N (finitePlaneMixture p b s y)
  let Q := fun y => entropyPoly N (finitePlaneMixture q b s y)
  have h (y) : |P y - Q y| ≤ 2*N*finitePlaneMixture r b s y := by
    obtain ⟨a,a'⟩ := finitePlaneMixture_range hp hp' b s y
    obtain ⟨c,c'⟩ := finitePlaneMixture_range hq hq' b s y
    refine (entropyPoly_lipschitz a a' c c' N).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold finitePlaneMixture
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← sub_mul,abs_mul,abs_of_nonneg
      (show 0 ≤ fadingPlaneBump 1 (Real.sqrt s • b i) y from (Real.exp_pos _).le)]
  obtain ⟨hi,h₁⟩ := finitePlanePolynomial_integral p b hs N
  obtain ⟨hj,h₂⟩ := finitePlanePolynomial_integral q b hs N
  obtain ⟨hk,h₃⟩ := abs_mixture_integral r b s
  have ht := (abs_integral_le_integral_abs (μ := volume) (f := fun y => P y-Q y)).trans
    (integral_mono (hi.sub hj).abs (hk.const_mul (2*(N:ℝ))) h)
  rw [integral_sub (μ := volume) (f := P) (g := Q) hi hj,
    integral_const_mul,h₃] at ht
  unfold P Q at ht
  rw [h₁,h₂,← mul_sub,abs_mul,abs_of_pos Real.pi_pos] at ht
  exact le_of_mul_le_mul_left (ht.trans_eq (by unfold r;ring)) Real.pi_pos

theorem finitePlanePolynomial_lipschitz {p q : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∑ i, q i = 1)
    (b : I → Fin 2 → ℝ) (N : ℕ)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (hs : ∀ᵐ s ∂σ, 0 ≤ s)
    {ψ : ℝ → ℝ} (hψ : ∀ c ≥ 0, (∫ s, Real.exp (-s*c) ∂σ) = ψ c) :
    |finitePlanePolynomial p b ψ N - finitePlanePolynomial q b ψ N| ≤
      2*N*∑ i, |p i-q i| := by
  obtain ⟨hi,he⟩ := finitePlanePolynomial_average p b N σ hs hψ
  obtain ⟨hj,hf⟩ := finitePlanePolynomial_average q b N σ hs hψ
  rw [← he,← hf,← integral_sub hi hj]
  refine (abs_integral_le_integral_abs).trans ?_
  have ha := integral_mono_ae (hi.sub hj).abs (integrable_const (2*(N:ℝ)*∑ i, |p i-q i|))
    (hs.mono fun _ hs' => fixedPlanePolynomial_lipschitz hp hp' hq hq' b hs' N)
  rw [integral_const,probReal_univ,one_smul] at ha
  exact ha

open Lean in
run_cmd do
  for decl in [``fixedPlanePolynomial_lipschitz,``finitePlanePolynomial_lipschitz] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
