import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalGridFiniteChecks
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformTruncatedResidual
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.TruncatedResidualLipschitz
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FiniteBesselTail

/-! Draft: a uniformly strict finite Bessel majorant has finite rational sample checks. -/
open Real Finset Set
set_option maxHeartbeats 2000000
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem uniform_grid_upper_checks_exist {ι : Type*} (s : Finset ι) (b t : ι → ℚ)
    (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1)
    {Y u v κ : ℚ} (hY : 0 < Y) (hu : 0 ≤ u) (hv : 0 < v) (hκ : 0 < κ)
    (hYtail : (1+∑ i ∈ s, |b i|)/v ≤ Y)
    (hglobal : ∀ y : ℝ, 0 ≤ y →
      |entropyTarget y - ∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) y| + (κ : ℝ) ≤
        (u : ℝ)+(v : ℝ)*y) :
    ∃ (T N Mt Mb Ng : ℕ) (δ : ℚ),
      let nodes := (Finset.range (Ng+1)).image (fun (i : ℕ) => (i : ℚ)*Y/Ng)
      let g := fun y : ℝ => entropyTargetTruncated (T : ℝ) y -
        ∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) y
      let approx := fun y : ℚ => entropyTargetRationalQuadrature (T : ℚ) y N Mt -
        ∑ i ∈ s, b i*besselRationalPartial (t i*y) Mb
      let K : ℚ := (T : ℚ) + ∑ i ∈ s, |b i| * t i
      1 ≤ T ∧ 0 < N ∧ 0 < Ng ∧ 0 < δ ∧ Y/Ng < δ ∧
      (∀ q ∈ nodes, (q : ℝ) ∈ Icc (0 : ℝ) (Y : ℝ)) ∧
      (∀ y ∈ Icc (0 : ℝ) Y, ∃ q ∈ nodes, |y-(q : ℝ)| ≤ (δ : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) Y, ∀ y ∈ Icc (0 : ℝ) Y, |g x-g y| ≤ (K : ℝ)*|x-y|) ∧
      (∀ q ∈ nodes, |g q| ≤ ((|approx q|+κ/16 : ℚ) : ℝ)) ∧
      (∀ q ∈ nodes, (|approx q|+κ/16)+(K+v)*δ ≤ u-1/(T : ℚ)+v*q) ∧
      (∀ y : ℝ, (Y : ℝ) ≤ y →
        |entropyTarget y - ∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) y| ≤ (u : ℝ)+(v : ℝ)*y) := by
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
  let K : ℚ := (T : ℚ) + ∑ i ∈ s, |b i| * t i
  have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hK : 0 ≤ K := by
    dsimp [K]
    apply add_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (abs_nonneg _) (ht i hi).1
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
  have hDsmall : κ/16 < (κ/2)/4 := by linarith
  have hpoint (q : ℚ) (hq : (q : ℝ) ∈ Icc (0 : ℝ) (Y : ℝ)) : |g q-(approx q : ℝ)| ≤ ((κ/16 : ℚ) : ℝ) := by
    have hq0 : 0 ≤ q := by exact_mod_cast hq.1
    have hqY : q ≤ Y := by exact_mod_cast hq.2
    exact (happ q hq0 hqY).le
  obtain ⟨Ng,δ,hNg,hδ,hstep,hn,hcover,heval,hcheck⟩ :=
    rational_grid_finite_checks (Y := Y) (K := K) (u := u) (v := v) (e := 1/(T : ℚ))
      (κ := κ/2) (D := κ/16) hY hK hv.le (by positivity : 0 < κ/2)
      hDsmall g approx (by simpa using hmargin) hpoint
  have hlip : ∀ x ∈ Icc (0 : ℝ) Y, ∀ y ∈ Icc (0 : ℝ) Y, |g x-g y| ≤ (K : ℝ)*|x-y| := by
    intro x hx y hy
    have hh := truncated_residual_lipschitz s (fun i => (b i : ℝ)) (fun i => (t i : ℝ))
      (fun i hi => by exact_mod_cast (ht i hi).1) hTreal hx.1 hy.1
    have hlog := Real.log_le_self (show (0 : ℝ) ≤ T by positivity)
    have hKbound : Real.log (T : ℝ) + ∑ i ∈ s, |(b i : ℝ)| * (t i : ℝ) ≤ (K : ℝ) := by
      dsimp [K]
      push_cast
      linarith
    exact hh.trans (mul_le_mul_of_nonneg_right hKbound (abs_nonneg _))
  have htailglobal : ∀ y : ℝ, (Y : ℝ) ≤ y →
      |entropyTarget y - ∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) y| ≤ (u : ℝ)+(v : ℝ)*y := by
    intro y hy
    have hcut : (1+∑ i ∈ s, |(b i : ℝ)|)/(v : ℝ) ≤ y := by
      have hcast : (((1+∑ i ∈ s, |b i|)/v : ℚ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hYtail
      push_cast at hcast
      exact hcast.trans hy
    exact finiteBesselResidual_tail s (fun i => (b i : ℝ)) (fun i => (t i : ℝ))
      (by exact_mod_cast hu) (by exact_mod_cast hv) hcut
  exact ⟨T,N,Mt,Mb,Ng,δ,hT,hN,hNg,hδ,hstep,hn,hcover,hlip,heval,hcheck,htailglobal⟩

run_cmd do
  for declaration in #[``uniform_grid_upper_checks_exist] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
