import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalUpperCertificateExistence
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformStrictAffine
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalSpanEvaluation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalAffineSoundness

/-! Draft: near-optimal rational upper outputs have finite rational checks. -/
open Real Set Finset
open scoped NNReal
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem accepted_rational_upper_near_constant {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ (c : {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1} →₀ ℚ) (u v κ Y budget : ℚ),
      0 < u ∧ 0 < v ∧ 0 < κ ∧ 0 < Y ∧ A < budget ∧
      (1+∑ i ∈ c.support, |c i|)/v ≤ Y ∧
      entropyApproximationConstant A ≤ ((u+v*budget : ℚ) : ℝ) ∧
      ((u+v*budget : ℚ) : ℝ) < entropyApproximationConstant A+ε ∧
      ∃ (T N Mt Mb : ℕ) (nodes : Finset ℚ) (δ : ℚ),
        let g := fun y : ℝ => entropyTargetTruncated (T : ℝ) y -
          ∑ i ∈ c.support, (c i : ℝ)*besselKernel (i : ℝ) y
        let approx := fun y : ℚ => entropyTargetRationalQuadrature (T : ℚ) y N Mt -
          ∑ i ∈ c.support, c i*besselRationalPartial ((i : ℚ)*y) Mb
        let K : ℚ := (T : ℚ) + ∑ i ∈ c.support, |c i| * (i : ℚ)
        1 ≤ T ∧ 0 < N ∧ 0 < δ ∧
        (∀ q ∈ nodes, (q : ℝ) ∈ Icc (0 : ℝ) Y) ∧
        (∀ y ∈ Icc (0 : ℝ) Y, ∃ q ∈ nodes, |y-(q : ℝ)| ≤ (δ : ℝ)) ∧
        (∀ x ∈ Icc (0 : ℝ) Y, ∀ y ∈ Icc (0 : ℝ) Y, |g x-g y| ≤ (K : ℝ)*|x-y|) ∧
        (∀ q ∈ nodes, |g q| ≤ ((|approx q|+κ/16 : ℚ) : ℝ)) ∧
        (∀ q ∈ nodes, (|approx q|+κ/16)+(K+v)*δ ≤ u-1/(T : ℚ)+v*q) ∧
        (∀ y : ℝ, (Y : ℝ) ≤ y →
          |entropyTarget y - ∑ i ∈ c.support, (c i : ℝ)*besselKernel (i : ℝ) y| ≤ (u : ℝ)+(v : ℝ)*y) := by
  obtain ⟨h,u,v,κ,hu,hv,hκ,hmargin,hcost⟩ :=
    exists_uniform_strict_rational_affine hA (show 0 < ε/2 by linarith)
  obtain ⟨c,hc⟩ := rational_bessel_span_finite_evaluation h
  let Y : ℚ := max 1 ((1+∑ i ∈ c.support, |c i|)/v+1)
  have hY : 0 < Y := by dsimp [Y]; linarith [le_max_left (1 : ℚ) ((1+∑ i ∈ c.support, |c i|)/v+1)]
  have htail : (1+∑ i ∈ c.support, |c i|)/v ≤ Y := by
    dsimp [Y]
    linarith [le_max_right (1 : ℚ) ((1+∑ i ∈ c.support, |c i|)/v+1)]
  have hfreq (i : {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1}) (_ : i ∈ c.support) :
      0 ≤ (i : ℚ) ∧ (i : ℚ) ≤ 1 := by
    constructor
    · exact_mod_cast i.property.1.le
    · exact_mod_cast i.property.2.le
  have hglobal : ∀ y : ℝ, 0 ≤ y →
      |entropyTarget y - ∑ i ∈ c.support, (c i : ℝ)*besselKernel (i : ℝ) y|+(κ : ℝ) ≤
        (u : ℝ)+(v : ℝ)*y := by
    intro y hy
    let z : ℝ≥0 := ⟨y,hy⟩
    have hh := hmargin z
    rw [hc z] at hh
    change |entropyTarget y - ∑ i ∈ c.support, (c i : ℝ)*besselKernel (i : ℝ) y| + (κ : ℝ) ≤
      (u : ℝ)+(v : ℝ)*y at hh
    exact hh
  have hcostlower : entropyApproximationConstant A ≤ (u : ℝ)+A*(v : ℝ) := by
    apply rational_affine_upper_sound hA.le (by exact_mod_cast hv.le) h
    intro y
    have hh := hmargin y
    have hk : (0 : ℝ) ≤ κ := by exact_mod_cast hκ.le
    linarith
  let d : ℝ := ε/(4*(1+(v : ℝ)))
  have hvreal : (0 : ℝ) < v := by exact_mod_cast hv
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨budget,hb,hb'⟩ := exists_rat_btwn (show A < A+d by linarith)
  have hdeq : d*(4*(1+(v : ℝ))) = ε := by dsimp [d]; exact div_mul_cancel₀ _ (by positivity)
  have hsmall : (v : ℝ)*d < ε/2 := by nlinarith
  have hbudgetcost : (u : ℝ)+(v : ℝ)*(budget : ℝ) < entropyApproximationConstant A+ε := by
    have hh := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add.mpr hb') hvreal
    nlinarith
  have hsound : entropyApproximationConstant A ≤ ((u+v*budget : ℚ) : ℝ) := by
    push_cast
    nlinarith
  obtain ⟨T,N,Mt,Mb,nodes,δ,hchecks⟩ :=
    rational_upper_checks_exist c.support (fun i => c i) (fun i => (i : ℚ)) hfreq hY hu.le hv hκ htail hglobal
  refine ⟨c,u,v,κ,Y,budget,hu,hv,hκ,hY,hb,htail,hsound,?_,T,N,Mt,Mb,nodes,δ,hchecks⟩
  push_cast
  exact hbudgetcost

run_cmd do
  for declaration in #[``accepted_rational_upper_near_constant] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
