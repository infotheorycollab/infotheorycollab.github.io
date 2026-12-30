import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexRowScore
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerTail

/-! Direct signed-score tilt in layers with unequal occupancy. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

noncomputable section

variable {n T B D : ℕ}
variable {row : Fin n → Fin D → Fin B → Fin T} {G : Fin n → Fin n → Fin D → Prop}

def tiltStep (p s : ℝ) (infected : Prop) :=
  if infected then -s*logLikelihoodStep p else (1-s)*logLikelihoodStep p

theorem response_infected (p s : ℝ) :
    response p (fun y => if y then -s*logLikelihoodStep p else -(-s*logLikelihoodStep p)) =
      1-tiltGain p s := by
  simp only [response, Bool.false_eq_true,ite_false,ite_true,tiltGain,
    neg_mul,neg_neg]
  ring

theorem response_healthy {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (s : ℝ) :
    response (1-p) (fun y => if y then (1-s)*logLikelihoodStep p else -((1-s)*logLikelihoodStep p)) =
      1-tiltGain p s := by
  have he : Real.exp (logLikelihoodStep p) = (1-p)/p :=
    Real.exp_log (div_pos (sub_pos.mpr hp.2) hp.1)
  simp only [response,Bool.false_eq_true,ite_false,ite_true,tiltGain]
  rw [show (1-s)*logLikelihoodStep p = logLikelihoodStep p + -s*logLikelihoodStep p by ring,
    neg_add,neg_mul,neg_neg,Real.exp_add,Real.exp_add,Real.exp_neg (logLikelihoodStep p),he]
  field_simp [hp.1.ne',(sub_pos.mpr hp.2).ne']
  <;> ring

variable [Nonempty (Fin B)]

theorem one_layer_tilt (hg : Groups row G) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (s : ℝ) (S : Finset (Fin n)) (i : Fin n) (j : Fin D) :
    let a := tiltStep p s (i ∈ S)
    layerMoment p G S i (maskWeight (B := B) G S i (fun _ y => if y then a else -a)) j =
      (Fintype.card (Fin n → Fin B):ℝ)*(1-clearProb B G S i j * tiltGain p s) := by
  dsimp only
  rw [selective_moment hg p (Subset.rfl : S ⊆ S)]
  by_cases hi : i ∈ S
  · simp only [tiltStep,if_pos hi,response_infected]
    ring
  · simp only [tiltStep,if_neg hi,response_healthy hp]
    ring

theorem signed_tilt_tail (hg : Groups row G) {p s q : ℝ}
    (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hs : s ∈ Set.Ioo (0:ℝ) (1/2))
    (hq : q ∈ Set.Icc (0:ℝ) 1) (S : Finset (Fin n)) (i : Fin n)
    (hload : ∀ j, q ≤ clearProb B G S i j) (t : ℝ) :
    (∑ x : Fin n → Fin D → Fin B, observationProb p (pools (layers row) x) S
      (fun b => t ≤ tiltStep p s (i ∈ S)*(signedCount (pools (layers row) x) b S i:ℝ))) ≤
      (Fintype.card (Fin n → Fin D → Fin B):ℝ) * Real.exp (-(D*logMoment p s q)-t) := by
  have hp' : p ∈ Set.Ioo (0:ℝ) 1 := ⟨hp.1,by linarith only [hp.2]⟩
  let a := tiltStep p s (i ∈ S)
  let w := maskWeight (B := B) G S i (fun _ y => if y then a else -a)
  let e := fun _ : Fin D => -logMoment p s q
  have hgain := tiltGain_mem_Ioo hp hs
  have he (j : Fin D) :
      layerMoment p G S i w j ≤ (Fintype.card (Fin n → Fin B):ℝ)*Real.exp (e j) := by
    have ht : 0 < 1-q*tiltGain p s := by
      linarith only [mul_le_mul_of_nonneg_right hq.2 hgain.1.le,hgain.2]
    unfold w a e
    rw [one_layer_tilt hg hp' s S i j,logMoment,neg_neg, Real.exp_log ht]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (hload j) hgain.1.le) _) (by positivity)
  have hu := layer_tail hg (Set.Ioo_subset_Icc_self hp') S i w e t he
  simp only [signed_layer_score hg S i, w, a, e, sum_const, card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_neg] at hu ⊢
  exact hu

end

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``signed_tilt_tail
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
