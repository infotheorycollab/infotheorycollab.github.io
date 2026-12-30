import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetUpper
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformGridUpperChecks
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformStrictAffine
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalSpanEvaluation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalAffineSoundness

/-! Draft: near-optimal rational upper outputs have finite rational checks. -/
open Filter Real Set Finset
open scoped Topology
open scoped NNReal
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem grid_rational_upper_near_constant {A ε : ℝ} (hA : 0 < A)
    (hcomp : entropyBudgetComputable A) (hε : 0 < ε) :
    ∃ (name : ℕ → ℕ), Computable name ∧
      ∃ (c : {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1} →₀ ℚ) (u v κ Y : ℚ) (m : ℕ),
      0 < u ∧ 0 < v ∧ 0 < κ ∧ 0 < Y ∧ A ≤ (rationalBudgetUpper name m : ℝ) ∧
      (1+∑ i ∈ c.support, |c i|)/v ≤ Y ∧
      entropyApproximationConstant A ≤ ((u+v*(rationalBudgetUpper name m) : ℚ) : ℝ) ∧
      ((u+v*(rationalBudgetUpper name m) : ℚ) : ℝ) < entropyApproximationConstant A+ε ∧
      ∃ (T N Mt Mb Ng : ℕ) (δ : ℚ),
        let nodes := (Finset.range (Ng+1)).image (fun (i : ℕ) => (i : ℚ)*Y/Ng)
        let g := fun y : ℝ => entropyTargetTruncated (T : ℝ) y -
          ∑ i ∈ c.support, (c i : ℝ)*besselKernel (i : ℝ) y
        let approx := fun y : ℚ => entropyTargetRationalQuadrature (T : ℚ) y N Mt -
          ∑ i ∈ c.support, c i*besselRationalPartial ((i : ℚ)*y) Mb
        let K : ℚ := (T : ℚ) + ∑ i ∈ c.support, |c i| * (i : ℚ)
        1 ≤ T ∧ 0 < N ∧ 0 < Ng ∧ 0 < δ ∧ Y/Ng < δ ∧
        (∀ q ∈ nodes, (q : ℝ) ∈ Icc (0 : ℝ) Y) ∧
        (∀ y ∈ Icc (0 : ℝ) Y, ∃ q ∈ nodes, |y-(q : ℝ)| ≤ (δ : ℝ)) ∧
        (∀ x ∈ Icc (0 : ℝ) Y, ∀ y ∈ Icc (0 : ℝ) Y, |g x-g y| ≤ (K : ℝ)*|x-y|) ∧
        (∀ q ∈ nodes, |g q| ≤ ((|approx q|+κ/16 : ℚ) : ℝ)) ∧
        (∀ q ∈ nodes, (|approx q|+κ/16)+(K+v)*δ ≤ u-1/(T : ℚ)+v*q) ∧
        (∀ y : ℝ, (Y : ℝ) ≤ y →
          |entropyTarget y - ∑ i ∈ c.support, (c i : ℝ)*besselKernel (i : ℝ) y| ≤ (u : ℝ)+(v : ℝ)*y) := by
  obtain ⟨name,hname,hfast⟩ := hcomp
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
  have hm : ∃ m, (rationalBudgetUpper name m : ℝ) < A+d :=
    ((rationalBudgetUpper_tendsto name hfast).eventually (Iio_mem_nhds (by linarith : A < A+d))).exists
  obtain ⟨m,hb'⟩ := hm
  have hb := rationalBudgetUpper_ge name hfast m
  have hdeq : d*(4*(1+(v : ℝ))) = ε := by dsimp [d]; exact div_mul_cancel₀ _ (by positivity)
  have hsmall : (v : ℝ)*d < ε/2 := by nlinarith
  have hbudgetcost : (u : ℝ)+(v : ℝ)*(rationalBudgetUpper name m : ℝ) < entropyApproximationConstant A+ε := by
    have hh := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add.mpr hb') hvreal
    nlinarith
  have hsound : entropyApproximationConstant A ≤ ((u+v*(rationalBudgetUpper name m) : ℚ) : ℝ) := by
    push_cast
    nlinarith
  obtain ⟨T,N,Mt,Mb,Ng,δ,hchecks⟩ :=
    uniform_grid_upper_checks_exist c.support (fun i => c i) (fun i => (i : ℚ)) hfreq hY hu.le hv hκ htail hglobal
  refine ⟨name,hname,c,u,v,κ,Y,m,hu,hv,hκ,hY,hb,htail,hsound,?_,T,N,Mt,Mb,Ng,δ,hchecks⟩
  push_cast
  exact hbudgetcost

run_cmd do
  for declaration in #[``grid_rational_upper_near_constant] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
