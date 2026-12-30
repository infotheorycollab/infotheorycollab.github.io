import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedMoment

/-! A fixed-support uniform margin estimate for layered open chains. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

variable {n T B D : ℕ}
variable {row : Fin n → Fin D → Fin B → Fin T} {G : Fin n → Fin n → Fin D → Prop}

theorem observation_mono {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (pool : Fin T → Finset (Fin n)) (S : Finset (Fin n))
    {P Q : (Fin T → Bool) → Prop} (h : ∀ b, P b → Q b) :
    observationProb p pool S P ≤ observationProb p pool S Q := by
  unfold observationProb
  apply sum_le_sum
  intro b _
  have hm : 0 ≤ ∏ t, noisyRowMass p (pool t) S (b t) := by
    apply prod_nonneg
    intro t _
    unfold noisyRowMass
    split
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  by_cases hh : P b
  · simp [hh,h b hh]
  · simp only [if_neg hh]
    split <;> first | exact hm | exact le_rfl

noncomputable def badMargin (pool : Fin T → Finset (Fin n)) (S : Finset (Fin n))
    (D : ℕ) (c : ℚ) (η : ℝ) (i : Fin n) (b : Fin T → Bool) : Prop :=
  if i ∈ S then (signedCount pool b S i:ℝ) ≤ ((c:ℝ)+η)*D
  else ((c:ℝ)-η)*D ≤ signedCount pool b S i

noncomputable def penalty (p s q : ℝ) (c : ℚ) (η : ℝ) (infected : Prop) :=
  logMoment p s q + tiltStep p s infected * (if infected then (c:ℝ)+η else (c:ℝ)-η)

variable [Nonempty (Fin B)]

theorem bad_margin_le (hg : Groups row G) {p s q : ℝ}
    (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hs : s ∈ Set.Ioo (0:ℝ) (1/2))
    (hq : q ∈ Set.Icc (0:ℝ) 1) (S : Finset (Fin n)) (i : Fin n)
    (hload : ∀ j, q ≤ clearProb B G S i j) (c : ℚ) (η : ℝ) :
    (∑ x : Fin n → Fin D → Fin B, observationProb p (pools (layers row) x) S
      (badMargin (pools (layers row) x) S D c η i)) ≤
      (Fintype.card (Fin n → Fin D → Fin B):ℝ) *
        Real.exp (-(D*penalty p s q c η (i ∈ S))) := by
  let t := tiltStep p s (i ∈ S) * ((if i ∈ S then (c:ℝ)+η else (c:ℝ)-η)*D)
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.1.le,by linarith [hp.2]⟩
  have hL : 0 < logLikelihoodStep p :=
    Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
  have he : -(D*penalty p s q c η (i ∈ S)) = -(D*logMoment p s q)-t := by
    unfold penalty t
    ring
  rw [he]
  refine le_trans (sum_le_sum ?_) (signed_tilt_tail hg hp hs hq S i hload t)
  intro x _
  apply observation_mono hp'
  intro b hb
  by_cases hi : i ∈ S
  · simp only [badMargin,t,tiltStep,if_pos hi] at hb ⊢
    exact mul_le_mul_of_nonpos_left hb
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1.le) hL.le)
  · simp only [badMargin,t,tiltStep,if_neg hi] at hb ⊢
    exact mul_le_mul_of_nonneg_left hb
      (mul_nonneg (by linarith only [hs.2]) hL.le)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``bad_margin_le
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
