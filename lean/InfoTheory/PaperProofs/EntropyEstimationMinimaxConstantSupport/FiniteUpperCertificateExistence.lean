import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputedFiniteCoverCertificate
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformTruncatedResidual
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.TruncatedResidualLipschitz
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FiniteBesselTail

/-! Draft: a uniformly strict finite Bessel majorant has finite rational sample checks. -/
open Real Finset Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem finite_upper_checks_exist {ι : Type*} (s : Finset ι) (b t : ι → ℚ)
    (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1)
    {Y u v κ : ℚ} (hY : 0 < Y) (hu : 0 ≤ u) (hv : 0 < v) (hκ : 0 < κ)
    (hglobal : ∀ y : ℝ, 0 ≤ y →
      |entropyTarget y - ∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) y| + (κ : ℝ) ≤
        (u : ℝ)+(v : ℝ)*y) :
    ∃ (T N Mt Mb : ℕ) (nodes : Finset ℚ) (δ : ℝ),
      let g := fun y : ℝ => entropyTargetTruncated (T : ℝ) y -
        ∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) y
      let approx := fun y : ℚ => entropyTargetRationalQuadrature (T : ℚ) y N Mt -
        ∑ i ∈ s, b i*besselRationalPartial (t i*y) Mb
      let K : ℝ := Real.log (T : ℝ) + ∑ i ∈ s, |(b i : ℝ)| *(t i : ℝ)
      1 ≤ T ∧ 0 < N ∧ 0 < δ ∧
      (∀ q ∈ nodes, (q : ℝ) ∈ Icc (0 : ℝ) (Y : ℝ)) ∧
      (∀ y ∈ Icc (0 : ℝ) Y, ∃ q ∈ nodes, |y-(q : ℝ)| ≤ δ) ∧
      (∀ x ∈ Icc (0 : ℝ) Y, ∀ y ∈ Icc (0 : ℝ) Y, |g x-g y| ≤ K*|x-y|) ∧
      (∀ q ∈ nodes, |g q| ≤ ((|approx q|+κ/16 : ℚ) : ℝ)) ∧
      (∀ q ∈ nodes, ((|approx q|+κ/16 : ℚ) : ℝ)+(K+(v : ℝ))*δ ≤
        ((u : ℝ)-1/(T : ℝ))+(v : ℝ)*(q : ℝ)) := by
  have hκreal : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hYreal : (0 : ℝ) < Y := by exact_mod_cast hY
  have hvreal : (0 : ℝ) ≤ v := by exact_mod_cast hv.le
  have hε : 0 < ((κ/16 : ℚ) : ℝ) := by positivity
  obtain ⟨T,N,Mt,Mb,hT,hN,htail,happ⟩ :=
    truncated_residual_uniform_rational_precision s b t ht hY.le hε
  let g := fun y : ℝ => entropyTargetTruncated (T : ℝ) y -
    ∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) y
  let approx := fun y : ℚ => entropyTargetRationalQuadrature (T : ℚ) y N Mt -
    ∑ i ∈ s, b i*besselRationalPartial (t i*y) Mb
  let K : ℝ := Real.log (T : ℝ) + ∑ i ∈ s, |(b i : ℝ)| *(t i : ℝ)
  have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hK : 0 ≤ K := by
    dsimp [K]
    apply add_nonneg (Real.log_nonneg hTreal)
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (abs_nonneg _) (by exact_mod_cast (ht i hi).1)
  have hmargin : ∀ y ∈ Icc (0 : ℝ) Y, |g y|+(κ : ℝ)/2 ≤
      ((u : ℝ)-1/(T : ℝ))+(v : ℝ)*y := by
    intro y hy
    have h1 := hglobal y hy.1
    have h2 := entropyTargetTruncated_abs_error hTreal y
    have htri := abs_add_le (entropyTargetTruncated (T : ℝ) y-entropyTarget y)
      (entropyTarget y - ∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) y)
    simp only [sub_add_sub_cancel, abs_sub_comm (entropyTargetTruncated (T : ℝ) y) (entropyTarget y)] at htri
    dsimp [g]
    push_cast at htail
    linarith
  have hD : (0 : ℚ) ≤ κ/16 := by positivity
  have hDsmall : ((κ/16 : ℚ) : ℝ) < ((κ : ℝ)/2)/4 := by push_cast; linarith
  have hpoint (q : ℚ) (hq : (q : ℝ) ∈ Icc (0 : ℝ) (Y : ℝ)) : |g q-(approx q : ℝ)| ≤ ((κ/16 : ℚ) : ℝ) := by
    have hq0 : 0 ≤ q := by exact_mod_cast hq.1
    have hqY : q ≤ Y := by exact_mod_cast hq.2
    exact (happ q hq0 hqY).le
  obtain ⟨nodes,δ,hδ,hn,hcover,heval,hcheck⟩ :=
    computed_finite_cover_certificate hYreal hK hvreal (by positivity : 0 < (κ : ℝ)/2)
      hD hDsmall g approx hmargin hpoint
  have hlip : ∀ x ∈ Icc (0 : ℝ) Y, ∀ y ∈ Icc (0 : ℝ) Y, |g x-g y| ≤ K*|x-y| := by
    intro x hx y hy
    exact truncated_residual_lipschitz s (fun i => (b i : ℝ)) (fun i => (t i : ℝ))
      (fun i hi => by exact_mod_cast (ht i hi).1) hTreal hx.1 hy.1
  exact ⟨T,N,Mt,Mb,nodes,δ,hT,hN,hδ,hn,hcover,hlip,heval,hcheck⟩

run_cmd do
  for declaration in #[``finite_upper_checks_exist] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
