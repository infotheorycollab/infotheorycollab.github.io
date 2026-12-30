import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexDrift

/-! One-layer exponential moments for the ideal prefix scores. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

variable {n T B D : ℕ}
variable {row : Fin n → Fin D → Fin B → Fin T} {G : Fin n → Fin n → Fin D → Prop}

theorem clear_split (B : ℕ) (G : Fin n → Fin n → Fin D → Prop)
    {S P : Finset (Fin n)} (hP : P ⊆ S) (i : Fin n) (j : Fin D) :
    clearProb B G S i j = clearProb B G P i j * clearProb B G (S \ P) i j := by
  have hs : donors G P i j ⊆ donors G S i j := filter_subset_filter _ hP
  have he : donors G (S \ P) i j = donors G S i j \ donors G P i j := by
    ext k
    simp [donors]
    <;> tauto
  unfold clearProb
  rw [he,← pow_add,add_comm,card_sdiff_add_card_eq_card hs]

theorem clear_unit (hb : 1 < B) (G : Fin n → Fin n → Fin D → Prop)
    (S : Finset (Fin n)) (i : Fin n) (j : Fin D) : clearProb B G S i j ∈ Set.Icc (0:ℝ) 1 := by
  have hb' : (1:ℝ) < B := by exact_mod_cast hb
  have hp : 0 < 1-1/(B:ℝ) :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans hb')).mpr hb')
  exact ⟨(pow_pos hp _).le,pow_le_one₀ hp.le (sub_le_self _ (by positivity))⟩

variable [Nonempty (Fin B)] {S P : Finset (Fin n)} {p ε z t x : ℝ}

theorem healthy_moment (hg : Groups row G) (hb : 1 < B) (hP : P ⊆ S)
    (hp : p < 1/2) (hε : 0 ≤ ε) {i : Fin n} (hi : i ∉ S)
    (w : Fin D → Bool → ℚ) (j : Fin D) (hw : w j false ≤ w j true)
    (hf : Real.exp (-(t+z)) ≤ clearProb B G (S \ P) i j)
    (he : expScore (negativeProb p (t+z)) (w j) ≤ 1+ε) :
    layerMoment p G S i (maskWeight (B := B) G P i (fun l y => (w l y:ℝ))) j ≤
      (Fintype.card (Fin n → Fin B):ℝ)*Real.exp ε := by
  rw [selective_moment hg p hP,if_neg hi,clear_split B G hP]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let q := p+(1-2*p)*clearProb B G (S \ P) i j
  have hq : negativeProb p (t+z) ≤ q :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (by linarith))
  have hw' : Real.exp (w j false:ℝ) ≤ Real.exp (w j true:ℝ) :=
    Real.exp_le_exp.mpr (by exact_mod_cast hw)
  have hm : expScore q (w j) ≤ 1+ε := by
    unfold expScore at he ⊢
    linarith only [he,mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hw')]
  have h := clear_unit hb G P i j
  calc
    _ = 1 + clearProb B G P i j * (expScore q (w j)-1) := by
      unfold expScore q response
      ring
    _ ≤ 1 + clearProb B G P i j * ε := by
      gcongr
      · exact h.1
      · linarith
    _ ≤ Real.exp ε := by
      linarith only [mul_le_mul_of_nonneg_right h.2 hε,Real.add_one_le_exp ε]

theorem infected_moment (hg : Groups row G) (hb : 1 < B) (hP : P ⊆ S)
    (hε : 0 ≤ ε) (hz : 0 ≤ z) {i : Fin n} (hi : i ∈ S)
    (w : Fin D → Bool → ℚ) (j : Fin D) (hm : 0 ≤ meanScore p (w j))
    (hp : Real.exp (t-x-z) ≤ clearProb B G P i j)
    (hr : Real.exp (t-x)*meanScore p (w j)-ε/2 ≤ Real.exp (t-x-z)*meanScore p (w j))
    (hd : tiltedResponse p (w j) z - 1 ≤ z*(ε/2-meanScore p (w j))) :
    layerMoment p G S i (maskWeight (B := B) G P i (fun l y => -z*(w l y:ℝ))) j ≤
      (Fintype.card (Fin n → Fin B):ℝ)*Real.exp (z*(ε-Real.exp (t-x)*meanScore p (w j))) := by
  rw [selective_moment hg p hP,if_pos hi,mul_zero,add_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := clear_unit hb G P i j
  change 1 + clearProb B G P i j * (tiltedResponse p (w j) z-1) ≤ _
  apply le_trans _ (Real.add_one_le_exp _)
  rw [add_comm]
  refine add_le_add ?_ le_rfl
  apply (mul_le_mul_of_nonneg_left hd h.1).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hz
  linarith only [mul_le_mul_of_nonneg_right hp hm,hr,mul_le_mul_of_nonneg_right h.2 hε]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``healthy_moment,``infected_moment] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
