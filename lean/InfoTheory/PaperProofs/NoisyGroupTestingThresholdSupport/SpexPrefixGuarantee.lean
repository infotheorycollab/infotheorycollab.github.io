import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexPrefixScore

/-! From ideal weighted scores through initialization and signed cleanup. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

variable {n T : ℕ}
variable {pool : Fin T → Finset (Fin n)} {b : Fin T → Bool}
variable {w : Fin n → Fin T → Bool → ℚ} {g : Fin n → ℕ} {S : Finset (Fin n)}
variable {D budget L : ℕ} {τ c : ℚ} {C η : ℝ}

noncomputable def exceptional (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (w : Fin n → Fin T → Bool → ℚ) (g : Fin n → ℕ) (S : Finset (Fin n))
    (τ : ℚ) (margin : ℝ) : Finset (Fin n) :=
  univ.filter fun i =>
    let z := (score pool b w (prefixSet g (g i) S) i : ℝ)
    if i ∈ S then z ≤ τ+margin else τ-margin ≤ z

theorem prefix_guarantee (hx : Expands pool univ D budget η) (hg : ∀ i, g i < L)
    (hc : 0 < C) (hw : ∀ i j y, |(w i j y:ℝ)| ≤ C)
    (he : 3*(exceptional pool b w g S τ (η*D*C)).card ≤ 2*budget) :
    (errors S (prefixDecode pool b w g τ L)).card ≤ budget := by
  let E := prefixDecode pool b w g τ L
  apply ordered_errors hx g _ _ he
  intro i hi hn
  have hh : |(score pool b w (prefixSet g (g i) S) i:ℝ) -
      score pool b w (prefixSet g (g i) E) i| ≤
      ((affected pool (prefixSet g (g i) (errors S E)) i).card:ℝ)*C := by
    rw [← errors_prefix]
    exact score_change pool b hc.le hw _ _ _
  have hm : i ∈ E ↔ (τ:ℝ) < score pool b w (prefixSet g (g i) E) i := by
    norm_cast
    exact prefix_final pool b w g τ hg i
  apply le_of_mul_le_mul_right _ hc
  change i ∈ errors S E at hi
  simp only [errors,mem_union,mem_sdiff] at hi
  rcases hi with ⟨hs,hn'⟩ | ⟨hy,hs⟩
  · have hle := le_of_not_gt (mt hm.mpr hn')
    simp [exceptional,hs] at hn
    linarith only [hn,hle,(abs_le.mp hh).2]
  · simp [exceptional,hs] at hn
    linarith only [hn,hm.mp hy,(abs_le.mp hh).1]

theorem prefix_then_cleanup (hx : Expands pool univ D budget η) (hg : ∀ i, g i < L)
    (hc : 0 < C) (hw : ∀ i j y, |(w i j y:ℝ)| ≤ C)
    (he : 3*(exceptional pool b w g S τ (η*D*C)).card ≤ 2*budget)
    (hs : Separated pool b univ S D c η) {r : ℕ} (hr : n < 3^r) :
    (update pool b univ D c)^[r] (prefixDecode pool b w g τ L) = S :=
  cleanup_exact hs hx (subset_univ _) (prefix_guarantee hx hg hc hw he) hr

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``prefix_then_cleanup
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
