import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildChain

/-! A single rational slack for the padding, agreement and inner rank
conditions, chosen independently of the required block length. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Set

variable {p ε η : ℝ}

def Slack (D : Step p) (η : ℝ) : Prop :=
  (D.e:ℝ)+η ≤ c D.t ∧ p+η < (1-(D.r:ℝ)-η)*D.t

lemma Step.ball_mem (hp : p ∈ Ioo (0:ℝ) (1/2)) (D : Step p) :
    (D.t:ℝ) ∈ Ioo (0:ℝ) (1/2) :=
  ⟨hp.1.trans D.ball.1,D.ball.2.trans
    (u_maps ⟨D.nonneg.trans_lt D.width,D.stop.trans (c_maps hp).2⟩).2⟩

lemma slack_mono (hp : p ∈ Ioo (0:ℝ) (1/2)) {D : Step p} (h : Slack D ε)
    (hη : η ≤ ε) : Slack D η := by
  obtain ⟨he,ht⟩ := h
  exact ⟨by linarith,by linarith [mul_le_mul_of_nonneg_right hη (D.ball_mem hp).1.le]⟩

lemma Step.slack (hp : p ∈ Ioo (0:ℝ) (1/2)) (D : Step p) :
    ∃ η > (0:ℝ), Slack D η := by
  have hx : (D.e:ℝ) ∈ Ioo (0:ℝ) 1 :=
    ⟨D.nonneg.trans_lt D.width,D.stop.trans (c_maps hp).2⟩
  have hc := c_strict (Ioo_subset_Icc_self (D.ball_mem hp))
    (Ioo_subset_Icc_self (u_maps hx)) D.ball.2
  rw [c_u (Ioo_subset_Icc_self hx)] at hc
  have ht := (div_lt_iff₀ (D.ball_mem hp).1).mp
    (show p/(D.t:ℝ) < 1-D.r by linarith [D.rate.2])
  obtain ⟨η,h₁,h₂⟩ := exists_between (lt_min (sub_pos.mpr hc) (half_pos (sub_pos.mpr ht)))
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  exact ⟨η,h₁,by linarith,by nlinarith [(D.ball_mem hp).2]⟩

lemma common_slack (hp : p ∈ Ioo (0:ℝ) (1/2)) (L : List (Step p)) :
    ∃ η : ℚ, 0 < (η:ℝ) ∧ ∀ D ∈ L, Slack D η := by
  induction L with
  | nil => exact ⟨1,by norm_num,by simp⟩
  | cons D L ih =>
    obtain ⟨η,hη,hs⟩ := ih
    obtain ⟨ε,he,h⟩ := D.slack hp
    obtain ⟨r,hr,ht⟩ := exists_rat_btwn (lt_min hη he)
    refine ⟨r,hr,?_⟩
    intro T hT
    rcases List.mem_cons.mp hT with rfl|hL
    · exact slack_mono hp h (ht.le.trans (min_le_right _ _))
    · exact slack_mono hp (hs T hL) (ht.le.trans (min_le_left _ _))

lemma Slack.cut (hp : p ∈ Ioo (0:ℝ) (1/2)) {D : Step p} (h : Slack D η)
    (hη : 0 < η) : (D.r:ℝ)+η < 1-p/(D.t:ℝ) ∧ (D.r:ℝ)+η < 1 := by
  have ht := (D.ball_mem hp).1
  have hw := (div_lt_iff₀ ht).mpr
    (show p < (1-(D.r:ℝ)-η)*D.t by linarith [h.2])
  constructor <;> linarith [div_pos hp.1 ht]

open Lean in
run_cmd do
  for n in #[``Slack, ``Step.ball_mem, ``slack_mono, ``Step.slack, ``common_slack,
      ``Slack.cut] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end
