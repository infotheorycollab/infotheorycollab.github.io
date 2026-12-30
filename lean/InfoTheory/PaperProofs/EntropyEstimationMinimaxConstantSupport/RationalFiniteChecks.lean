import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalFiniteCover

/-! Finite upper checks with a rational mesh and modulus. -/
open Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem rational_finite_checks {Y K u v e κ D : ℚ}
    (hY : 0 < Y) (hK : 0 ≤ K) (hv : 0 ≤ v) (hκ : 0 < κ)
    (hDsmall : D < κ/4) (g : ℝ → ℝ) (approx : ℚ → ℚ)
    (hmargin : ∀ y ∈ Icc (0 : ℝ) Y, |g y|+(κ : ℝ) ≤ ((u-e : ℚ) : ℝ)+(v : ℝ)*y)
    (happrox : ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) Y → |g q-(approx q : ℝ)| ≤ (D : ℝ)) :
    ∃ (nodes : Finset ℚ) (δ : ℚ), 0 < δ ∧
      (∀ q ∈ nodes, (q : ℝ) ∈ Icc (0 : ℝ) Y) ∧
      (∀ y ∈ Icc (0 : ℝ) Y, ∃ q ∈ nodes, |y-(q : ℝ)| ≤ (δ : ℝ)) ∧
      (∀ q ∈ nodes, |g q| ≤ ((|approx q|+D : ℚ) : ℝ)) ∧
      (∀ q ∈ nodes, |approx q|+D+(K+v)*δ ≤ u-e+v*q) := by
  let δ : ℚ := κ/(4*(K+v+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have heq : δ*(4*(K+v+1)) = κ := by dsimp [δ]; exact div_mul_cancel₀ _ (by positivity)
  have hsmall : (K+v)*δ < κ/4 := by nlinarith
  have hYreal : (0 : ℝ) < Y := by exact_mod_cast hY
  have hδreal : (0 : ℝ) < δ := by exact_mod_cast hδ
  obtain ⟨nodes,hn,hcover⟩ := rational_finite_interval_cover hYreal hδreal
  refine ⟨nodes,δ,hδ,hn,?_,?_,?_⟩
  · intro y hy
    obtain ⟨q,hq,hd⟩ := hcover y hy
    exact ⟨q,hq,hd.le⟩
  · intro q hq
    have h := happrox q (hn q hq)
    have ht := abs_add_le (g q-(approx q : ℝ)) (approx q : ℝ)
    rw [sub_add_cancel] at ht
    push_cast
    linarith
  · intro q hq
    have h := happrox q (hn q hq)
    have ht := abs_add_le ((approx q : ℝ)-g q) (g q)
    rw [sub_add_cancel, abs_sub_comm] at ht
    have hm := hmargin q (hn q hq)
    have hk : (0 : ℝ) < κ := by exact_mod_cast hκ
    have hs : (((K+v)*δ : ℚ) : ℝ) < ((κ/4 : ℚ) : ℝ) := by exact_mod_cast hsmall
    have hd : (D : ℝ) < ((κ/4 : ℚ) : ℝ) := by exact_mod_cast hDsmall
    have hq : (((|approx q|+D+(K+v)*δ : ℚ) : ℝ)) ≤ (((u-e+v*q : ℚ) : ℝ)) := by
      push_cast at *
      linarith
    exact_mod_cast hq

run_cmd do
  for declaration in #[``rational_finite_checks] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
