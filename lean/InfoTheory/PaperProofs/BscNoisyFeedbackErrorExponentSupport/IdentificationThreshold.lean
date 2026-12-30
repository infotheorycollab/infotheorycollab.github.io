import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CriticalIdentity

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Set
noncomputable section

theorem identification_fair (p d : ℝ) : identificationInfo p (1/2) d = 0 := by
  simp [identificationInfo,one_div]
  ring

theorem identification_strict {p d : ℝ} (hp : 0 < p ∧ p < 1/2) (hd : 0 < d ∧ d < 1) :
    StrictAntiOn (fun q => identificationInfo p q d) (Icc 0 (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold identificationInfo; fun_prop)
  intro q hq
  rw [interior_Icc] at hq
  let a := 1-2*p
  have ha : 0 < a := by unfold a; linarith [hp.2]
  have hr : 0 < a*(1-2*q) := mul_pos ha (by linarith [hq.2])
  have hr' : a*(1-2*q) < 1 := by
    nlinarith [show a < 1 by unfold a; linarith [hp.1],hq.1]
  let X := fun x : ℝ => (1+(1-d)*(a*(1-2*x)))/2
  let Y := fun x : ℝ => (1+a*(1-2*x))/2
  have hX : 0 < X q := by unfold X; have := sub_pos.mpr hd.2; positivity
  have hXY : X q < Y q := by unfold X Y; nlinarith [mul_pos hd.1 hr]
  have hY : Y q < 1 := by unfold Y; linarith
  have hy := hX.trans hXY
  have hx := hXY.trans hY
  have h := ((hasDerivAt_id' q).const_mul 2).const_sub 1
  have hu : HasDerivAt X ((1-d)*(a*(-(2*1)))/2) q :=
    (((h.const_mul a).const_mul (1-d)).const_add 1).div_const 2
  have hv : HasDerivAt Y (a*(-(2*1))/2) q := ((h.const_mul a).const_add 1).div_const 2
  have H := ((((hasDerivAt_binEntropy hX.ne' hx.ne).comp q hu).sub
    (((hasDerivAt_binEntropy hy.ne' hY.ne).comp q hv).const_mul (1-d))).sub_const (d*log 2))
  apply H.deriv.trans_lt
  have hh := sub_lt_sub (log_lt_log (sub_pos.mpr hY) (sub_lt_sub_left hXY 1))
    (log_lt_log hX hXY)
  linarith only [mul_lt_mul_of_pos_left hh (mul_pos (sub_pos.mpr hd.2) ha)]

/-- The scalar threshold in Theorem 6(2), including the expurgated-rate endpoint. -/
theorem identification_threshold {p R : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hR : expurgatedRate p ≤ R ∧ R < criticalRate p) :
    ∃ q ∈ Ioc (0:ℝ) (1/2), identificationInfo p q (shellDistance p) = R-expurgatedRate p ∧
      (q = 1/2 ↔ R = expurgatedRate p) ∧
      ∀ t ∈ Icc (0:ℝ) (1/2),
        (identificationInfo p t (shellDistance p) = R-expurgatedRate p ↔ t = q) ∧
        (R < expurgatedRate p + identificationInfo p t (shellDistance p) ↔ t < q) := by
  obtain ⟨h₁,h₂,hd,_⟩ := critical_parameters hp
  have hd' : 0 < shellDistance p ∧ shellDistance p < 1 := by
    rw [hd]
    exact ⟨mul_pos (by positivity) (sub_pos.mpr h₂),by nlinarith [sq_nonneg (criticalBias p-1/2)]⟩
  let f := fun t => identificationInfo p t (shellDistance p)
  have hm : StrictAntiOn f (Icc 0 (1/2)) := identification_strict hp hd'
  have hf : Continuous f := by unfold f identificationInfo; fun_prop
  have h0 : R-expurgatedRate p < f 0 := by
    unfold f
    linarith [critical_rate_identity hp,hR.2]
  have he : f (1/2) = 0 := identification_fair _ _
  obtain ⟨q,hq,h⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1/2 by norm_num)
    hf.continuousOn (show R-expurgatedRate p ∈ Icc (f (1/2)) (f 0) from
      ⟨by linarith [hR.1],h0.le⟩)
  have hq₀ : 0 < q := lt_of_le_of_ne hq.1 (by rintro rfl; exact h0.ne h.symm)
  refine ⟨q,⟨hq₀,hq.2⟩,h,?_,?_⟩
  · constructor
    · rintro rfl
      linarith
    · intro hR'
      exact hm.injOn hq (by constructor <;> norm_num) (by linarith)
  · intro t ht
    exact ⟨⟨fun ht' => hm.injOn ht hq (ht'.trans h.symm),fun e => e.symm ▸ h⟩,
      by rw [add_comm,← sub_lt_iff_lt_add,← h]; exact ⟨fun H => lt_of_not_ge (fun e => H.not_ge (hm.antitoneOn hq ht e)),hm ht hq⟩⟩

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``identification_threshold
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "identification_threshold depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
