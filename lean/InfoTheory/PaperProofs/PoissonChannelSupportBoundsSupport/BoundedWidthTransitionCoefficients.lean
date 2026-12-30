import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGramConvergence

/-! # Limits of the Poisson transition coefficients along the real dark-current parameter -/

open Filter MeasureTheory
open scoped Topology
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The Schur complement of the actual output-mixture Gram matrix at the
binary face of the centered ternary family. -/
noncomputable def poissonTransitionSchur (b a p t : ℝ) : ℝ :=
  let L := poissonPmf (b ^ 2)
  let M := poissonPmf ((b + (a + t) / 2) ^ 2)
  let R := poissonPmf ((b + a) ^ 2)
  let Q y := (1 - p) * L y + p * R y
  let D₁ y := R y - L y
  let D₂ y := M y - L y
  (∑' y, D₂ y ^ 2 / Q y) - (∑' y, D₁ y * D₂ y / Q y) ^ 2 / (∑' y, D₁ y ^ 2 / Q y)

/-- The corresponding Schur complement for the centered unit-variance
Gaussian channel with symmetric endpoint signaling. -/
noncomputable def gaussianTransitionSchur (A : ℝ) : ℝ :=
  let Q v := (gaussPdf (v + A) + gaussPdf (v - A)) / 2
  let D₁ v := gaussPdf (v - A) - gaussPdf (v + A)
  let D₂ v := gaussPdf v - gaussPdf (v + A)
  let G₁₁ := ∫ v, D₁ v ^ 2 / Q v
  let G₁₂ := ∫ v, D₁ v * D₂ v / Q v
  let G₂₂ := ∫ v, D₂ v ^ 2 / Q v
  G₂₂ - G₁₂ ^ 2 / G₁₁

/-- The Gram limit holds for every real-indexed choice of binary threshold data
having the stated Gaussian limits and eventual interior conditions. -/
theorem poissonTransitionSchur_tendsto {a p t : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hvalid : ∀ᶠ b in atTop, 0 < b ∧ 0 < a b ∧ -a b < t b ∧ t b < a b ∧
      1 / 4 ≤ p b ∧ p b ≤ 3 / 4)
    (ha : Tendsto a atTop (𝓝 A)) (hp : Tendsto p atTop (𝓝 (1 / 2)))
    (ht : Tendsto t atTop (𝓝 0)) :
    0 < gaussianTransitionSchur A ∧
      Tendsto (fun b => poissonTransitionSchur b (a b) (p b) (t b)) atTop
        (𝓝 (gaussianTransitionSchur A)) := by
  refine ⟨(gaussian_binary_gram_schur_pos hA).2, ?_⟩
  apply tendsto_of_seq_tendsto
  intro u hu
  obtain ⟨B, hB⟩ := eventually_atTop.mp hvalid
  let v := fun n => max B (u n)
  have hvu : v =ᶠ[atTop] u := by
    filter_upwards [hu.eventually_ge_atTop B] with n hn
    exact max_eq_right hn
  have hv : Tendsto v atTop atTop := hu.congr' hvu.symm
  have hvB (n : ℕ) := hB (v n) (le_max_left B (u n))
  have hseq := poissonTernaryGram_schur_tendsto hA (fun n => (hvB n).1) (fun n => (hvB n).2.1)
    (fun n => (hvB n).2.2.1) (fun n => (hvB n).2.2.2.1) (fun n => (hvB n).2.2.2.2.1)
    (fun n => (hvB n).2.2.2.2.2) hv (ha.comp hv) (ht.comp hv) (hp.comp hv)
  have hlim : Tendsto (fun n => poissonTransitionSchur (v n) (a (v n)) (p (v n)) (t (v n)))
      atTop (𝓝 (gaussianTransitionSchur A)) := hseq.2
  refine hlim.congr' ?_
  filter_upwards [hvu] with n hn
  dsimp only [Function.comp_apply]
  rw [hn]

/-- The actual Poisson middle-weight slope, quadratic gain coefficient, and
second-derivative jump have positive Gaussian limits. -/
theorem poissonTransitionCoefficients_tendsto {a p t g : ℝ → ℝ} {A g₀ : ℝ}
    (hA : 0 < A) (hg₀ : 0 < g₀)
    (hvalid : ∀ᶠ b in atTop, 0 < b ∧ 0 < a b ∧ -a b < t b ∧ t b < a b ∧
      1 / 4 ≤ p b ∧ p b ≤ 3 / 4)
    (ha : Tendsto a atTop (𝓝 A)) (hp : Tendsto p atTop (𝓝 (1 / 2)))
    (ht : Tendsto t atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 g₀)) :
    let S b := poissonTransitionSchur b (a b) (p b) (t b)
    let S₀ := gaussianTransitionSchur A
    0 < g₀ / S₀ ∧ 0 < g₀ ^ 2 / (2 * S₀) ∧ 0 < g₀ ^ 2 / S₀ ∧
      Tendsto (fun b => g b / S b) atTop (𝓝 (g₀ / S₀)) ∧
      Tendsto (fun b => g b ^ 2 / (2 * S b)) atTop (𝓝 (g₀ ^ 2 / (2 * S₀))) ∧
      Tendsto (fun b => g b ^ 2 / S b) atTop (𝓝 (g₀ ^ 2 / S₀)) := by
  intro S S₀
  obtain ⟨hS₀, hS⟩ := poissonTransitionSchur_tendsto hA hvalid ha hp ht
  have h2S₀ : 0 < 2 * S₀ := mul_pos (by norm_num) hS₀
  have hG₂ : 0 < g₀ ^ 2 := sq_pos_of_pos hg₀
  exact ⟨div_pos hg₀ hS₀, div_pos hG₂ h2S₀, div_pos hG₂ hS₀, hg.div hS hS₀.ne',
    (hg.pow 2).div (hS.const_mul 2) h2S₀.ne', (hg.pow 2).div hS hS₀.ne'⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTransitionSchur_tendsto,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTransitionCoefficients_tendsto] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
