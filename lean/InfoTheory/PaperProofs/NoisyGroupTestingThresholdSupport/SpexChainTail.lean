import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexChainWeights
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexUniformDrift
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexConditionalTilt
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexPrefixTail

/-! Ideal initialization error bounds for a balanced support on the open chain. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical
variable {n J B R s m : ℕ} [NeZero s] [Nonempty (Fin B)]
variable {p x ε z : ℝ} {w : ℕ → Bool → ℚ}
variable {g : Fin n → Fin (J*s)} {S : Finset (Fin n)}

noncomputable def initPenalty (p x ε z : ℝ) (s : ℕ) (w : ℕ → Bool → ℚ)
    (τ : ℚ) (d : ℝ) (infected : Prop) :=
  if infected then z*(avgGain p x s w-ε-τ-d) else (τ:ℝ)-d-ε

theorem chain_tail (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x)
    (hε : 0 ≤ ε) (hz : 0 ≤ z) (hb : 1 < B) (hm : (m:ℝ)/(B-1:ℝ) ≤ (x+z)/s)
    (hw : ∀ j, 0 ≤ meanScore p (w j) ∧ w j false ≤ w j true)
    (hd : DriftCond p x ε z s w) (h : Balanced g S m) (i : Fin n)
    (τ : ℚ) (d : ℝ) :
    let D := R*s
    let pool := pools (layers (chainRow (B := B) (R := R) g))
    (∑ a : Fin n → Fin D → Fin B, observationProb p (pool a) S
      (fun b => i ∈ exceptional (pool a) b (chainWeights g w) (groupID g) S
        (τ*D) (d*D))) ≤
        (Fintype.card (Fin n → Fin D → Fin B):ℝ) *
          Real.exp (-(D:ℝ)*initPenalty p x ε z s w τ d (i ∈ S)) := by
  intro D pool
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.1.le,by linarith [hp.2]⟩
  have hg := chain_groups (B := B) (R := R) g
  have hP : past g S i ⊆ S := filter_subset _ S
  have ht := prefix_tail hg hp' S i (chainWeights g w) (atLayer g w i)
      (chain_read g w i) (groupID g) (τ*D) (d*D)
  by_cases hi : i ∈ S
  · let e (j : Fin D) := z*(ε-weightedGain p x s w (offset (groupID g i) (residue j)).val)
    refine le_trans (ht (-z) (-z*(((τ*D:ℚ):ℝ)+d*D)) (fun _ => ⟨neg_nonpos.mpr hz,le_rfl⟩)
      (fun h' => False.elim (h' hi)) e ?_) ?_
    · intro j
      let u := offset (groupID g i) (residue j)
      exact infected_moment hg hb hP hε hz hi (atLayer g w i) j (hw u.val).1
        (chain_clear hb hx hz hm h i j).2.1 (hd u).2.1 (hd u).2.2
    · unfold e D
      rw [layer_gain_sum,initPenalty,if_pos hi]
      push_cast
      exact le_of_eq (by congr 2; ring)
  · refine le_trans (ht 1 (((τ*D:ℚ):ℝ)-d*D) (fun h' => False.elim (hi h'))
      (fun _ => ⟨zero_le_one,by rw [one_mul]⟩) (fun _ => ε) ?_) ?_
    · intro j
      let u := offset (groupID g i) (residue j)
      simp only [one_mul]
      exact healthy_moment hg hb hP hp.2 hε hi (atLayer g w i) j (hw u.val).2
        (chain_clear hb hx hz hm h i j).2.2 (hd u).1
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,initPenalty,if_neg hi]
      unfold D
      push_cast
      exact le_of_eq (by congr 2; ring)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``chain_tail
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
