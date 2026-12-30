import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexInitializerWeights

/-! Monotone rational scores for an open spatial boundary. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset Set

theorem score_orientation {p q : ℝ} (hpq : p < q) (hq : q ∈ Ioo (0:ℝ) 1)
    {w : Bool → ℚ} (he : expScore q w ≤ 1) (hm : 0 < meanScore p w) :
    w false ≤ w true := by
  have hy : meanScore q w ≤ 0 := by
    unfold meanScore
    unfold expScore at he
    linarith only [he,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w false:ℝ)) hq.1.le,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w true:ℝ)) (sub_nonneg.mpr hq.2.le)]
  by_contra! hn
  have hh : (w true:ℝ) < w false := by exact_mod_cast hn
  unfold meanScore at hy hm
  linarith only [hy,hm,mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hh)]

theorem monotone_initializer {p x β θ : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hx : 0 < x) (hb : 0 < β) (hi : 1-θ < β*rowInformation p x) :
    ∃ (s : ℕ) (w : ℕ → Bool → ℚ), 0 < s ∧
      (∀ j, expScore (negativeProb p (load x s j)) (w j) ≤ 1 ∧
        0 ≤ meanScore p (w j) ∧ w j false ≤ w j true) ∧
      1-θ < β*((∑ j ∈ range s, weightedGain p x s w j)*(x/s)) := by
  obtain ⟨s,w,hs,he,hr⟩ := rational_initializer hp hx hb hi
  let W j := if 0 < meanScore p (w j) then w j else (fun _ : Bool => (0:ℚ))
  refine ⟨s,W,hs,?_,hr.trans_le ?_⟩
  · intro j
    unfold W
    split
    · rename_i h
      have hh : p < negativeProb p (load x s j) := by
        unfold negativeProb
        exact lt_add_of_pos_right _ (mul_pos (by linarith only [hp.2]) (Real.exp_pos _))
      exact ⟨he j,h.le,score_orientation hh
        (negativeProb_mem hp (by unfold load; positivity)) (he j) h⟩
    · simp [meanScore,expScore]
  · apply mul_le_mul_of_nonneg_left _ hb.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro j _
    unfold weightedGain
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    unfold W
    split
    · exact le_rfl
    · rename_i h
      simpa [meanScore] using le_of_not_gt h

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``monotone_initializer
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
