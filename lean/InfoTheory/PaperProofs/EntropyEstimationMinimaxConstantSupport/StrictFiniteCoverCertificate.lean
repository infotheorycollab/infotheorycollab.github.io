import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalFiniteCover
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.TruncatedMajorantCertificate

/-! Draft: a uniformly strict affine bound admits a finite rational-node certificate. -/
open Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem strict_finite_cover_certificate {Y K u v e κ : ℝ}
    (hY : 0 < Y) (hK : 0 ≤ K) (hv : 0 ≤ v) (hκ : 0 < κ)
    (g : ℝ → ℝ)
    (hmargin : ∀ y ∈ Icc 0 Y, |g y|+κ ≤ (u-e)+v*y) :
    ∃ (nodes : Finset ℚ) (upper : ℚ → ℚ) (δ : ℝ), 0 < δ ∧
      (∀ q ∈ nodes, (q : ℝ) ∈ Icc 0 Y) ∧
      (∀ y ∈ Icc 0 Y, ∃ q ∈ nodes, |y-(q : ℝ)| ≤ δ) ∧
      (∀ q ∈ nodes, |g q| ≤ (upper q : ℝ)) ∧
      (∀ q ∈ nodes, (upper q : ℝ)+(K+v)*δ ≤ (u-e)+v*(q : ℝ)) := by
  classical
  let δ := κ/(4*(K+v+1))
  have hden : 0 < 4*(K+v+1) := by positivity
  have hδ : 0 < δ := div_pos hκ hden
  have heq : δ*(4*(K+v+1)) = κ := by dsimp [δ]; exact div_mul_cancel₀ _ (ne_of_gt hden)
  have hsmall : (K+v)*δ < κ/4 := by nlinarith
  obtain ⟨nodes,hn,hcover⟩ := rational_finite_interval_cover hY hδ
  have hrat (q : ℚ) : ∃ r : ℚ, |g q| < (r : ℝ) ∧ (r : ℝ) < |g q|+κ/4 :=
    exists_rat_btwn (by linarith)
  let upper : ℚ → ℚ := fun q => Classical.choose (hrat q)
  refine ⟨nodes,upper,δ,hδ,hn,?_,?_,?_⟩
  · intro y hy
    obtain ⟨q,hq,hd⟩ := hcover y hy
    exact ⟨q,hq,hd.le⟩
  · intro q hq
    exact (Classical.choose_spec (hrat q)).1.le
  · intro q hq
    have hupper := (Classical.choose_spec (hrat q)).2
    have hm := hmargin q (hn q hq)
    dsimp [upper]
    linarith

run_cmd do
  for declaration in #[``strict_finite_cover_certificate] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
