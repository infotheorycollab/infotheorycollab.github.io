import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexRowScore
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerTail
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexPrefixGuarantee
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexOpenMargin

/-! Transfer of one-layer moments to exceptions of the ideal prefix test. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical
variable {n T B D : ℕ} [Nonempty (Fin B)]
variable {row : Fin n → Fin D → Fin B → Fin T} {G : Fin n → Fin n → Fin D → Prop}

theorem prefix_tail (hg : Groups row G) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (S : Finset (Fin n)) (i : Fin n)
    (v : Fin n → Fin T → Bool → ℚ) (w : Fin D → Bool → ℚ)
    (hvw : ∀ j a y, v i (row i j a) y = w j y)
    (g : Fin n → ℕ) (τ : ℚ) (margin a t : ℝ)
    (hi : i ∈ S → a ≤ 0 ∧ t ≤ a*((τ:ℝ)+margin))
    (ho : i ∉ S → 0 ≤ a ∧ t ≤ a*((τ:ℝ)-margin))
    (e : Fin D → ℝ)
    (h : ∀ j, layerMoment p G S i
      (maskWeight (B := B) G (prefixSet g (g i) S) i (fun l y => a*(w l y:ℝ))) j ≤
        (Fintype.card (Fin n → Fin B):ℝ)*Real.exp (e j)) :
    (∑ x : Fin n → Fin D → Fin B, observationProb p (pools (layers row) x) S
      (fun b => i ∈ exceptional (pools (layers row) x) b v g S τ margin)) ≤
        (Fintype.card (Fin n → Fin D → Fin B):ℝ) * Real.exp ((∑ j, e j)-t) := by
  refine le_trans ?_ (layer_tail hg hp S i _ e t h)
  apply sum_le_sum
  intro x _
  apply observation_mono hp _ _
  intro b hb
  have hm := (mem_filter.mp hb).2
  rw [← layer_score hg _ _ x b (fun k y => a*(v i k y:ℝ)) _ (by
    intro j y; rw [hvw]),← mul_sum]
  simp only [score,Rat.cast_sum] at hm
  by_cases hs : i ∈ S
  · simp only [hs,if_true] at hm
    exact (hi hs).2.trans (mul_le_mul_of_nonpos_left hm (hi hs).1)
  · simp only [hs,if_false] at hm
    exact (ho hs).2.trans (mul_le_mul_of_nonneg_left hm (ho hs).1)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``prefix_tail
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
