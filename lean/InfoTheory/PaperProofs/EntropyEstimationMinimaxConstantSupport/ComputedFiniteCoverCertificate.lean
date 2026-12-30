import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalFiniteCover

/-! Draft: uniform rational approximations turn strict affine margins into finite checks. -/
open Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem computed_finite_cover_certificate {Y K u v e κ : ℝ} {D : ℚ}
    (hY : 0 < Y) (hK : 0 ≤ K) (hv : 0 ≤ v) (hκ : 0 < κ)
    (hD : 0 ≤ D) (hDsmall : (D : ℝ) < κ/4)
    (g : ℝ → ℝ) (approx : ℚ → ℚ)
    (hmargin : ∀ y ∈ Icc 0 Y, |g y|+κ ≤ (u-e)+v*y)
    (happrox : ∀ q : ℚ, (q : ℝ) ∈ Icc 0 Y → |g q-(approx q : ℝ)| ≤ (D : ℝ)) :
    ∃ (nodes : Finset ℚ) (δ : ℝ), 0 < δ ∧
      (∀ q ∈ nodes, (q : ℝ) ∈ Icc 0 Y) ∧
      (∀ y ∈ Icc 0 Y, ∃ q ∈ nodes, |y-(q : ℝ)| ≤ δ) ∧
      (∀ q ∈ nodes, |g q| ≤ (|approx q|+D : ℚ)) ∧
      (∀ q ∈ nodes, ((|approx q|+D : ℚ) : ℝ)+(K+v)*δ ≤ (u-e)+v*(q : ℝ)) := by
  let δ := κ/(4*(K+v+1))
  have hden : 0 < 4*(K+v+1) := by positivity
  have hδ : 0 < δ := div_pos hκ hden
  have heq : δ*(4*(K+v+1)) = κ := by dsimp [δ]; exact div_mul_cancel₀ _ (ne_of_gt hden)
  have hsmall : (K+v)*δ < κ/4 := by nlinarith
  obtain ⟨nodes,hn,hcover⟩ := rational_finite_interval_cover hY hδ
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
    push_cast
    linarith

run_cmd do
  for declaration in #[``computed_finite_cover_certificate] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
