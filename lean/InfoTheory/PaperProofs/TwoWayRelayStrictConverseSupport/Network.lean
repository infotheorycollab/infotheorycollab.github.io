import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Gauss

/-! A causal network with three additive Gaussian outputs and the density of its transcript. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-- Transcripts `(y_R, y_A, y_B)` of the three outputs. -/
abbrev Tr (n : ℕ) := V n × V n × V n

/-- Agreement of two transcripts strictly before time `i`. -/
def AgreeBefore {n : ℕ} (i : Fin n) (o o' : Tr n) : Prop :=
  ∀ t < i, o.1 t = o'.1 t ∧ o.2.1 t = o'.2.1 t ∧ o.2.2 t = o'.2.2 t

/-- Strictly causal, measurable means of the three outputs. -/
structure Drift (n : ℕ) where
  R : Tr n → V n
  A : Tr n → V n
  B : Tr n → V n
  mR : Measurable R
  mA : Measurable A
  mB : Measurable B
  cR : ∀ i o o', AgreeBefore i o o' → R o i = R o' i
  cA : ∀ i o o', AgreeBefore i o o' → A o i = A o' i
  cB : ∀ i o o', AgreeBefore i o o' → B o i = B o' i

namespace Drift

variable {n : ℕ}

/-- Rearrangement of time-indexed triples into three blocks. -/
def rearr (n : ℕ) : (Fin n → ℝ × ℝ × ℝ) ≃ᵐ Tr n :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin n)).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)))

lemma rearr_apply (z : Fin n → ℝ × ℝ × ℝ) :
    rearr n z = (fun i => (z i).1, fun i => (z i).2.1, fun i => (z i).2.2) := rfl

lemma rearr_symm_apply (o : Tr n) :
    (rearr n).symm o = fun i => (o.1 i, o.2.1 i, o.2.2 i) := rfl

lemma measurePreserving_rearr : MeasurePreserving (rearr n) volume volume := by
  have h1 := volume_measurePreserving_arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin n)
  have h2 := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  exact ((MeasurePreserving.id _).prod h2).comp h1

variable (D : Drift n)

/-- The drift in the form used by the causal-bijection lemmas. -/
def raw (i : Fin n) (z : Fin n → ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (D.R (rearr n z) i, D.A (rearr n z) i, D.B (rearr n z) i)

lemma raw_causal : Bridge.IsStrictlyCausal D.raw := by
  intro i y y' h
  have ha : AgreeBefore i (rearr n y) (rearr n y') := fun t ht => by
    simp [rearr_apply, h t ht]
  simp only [raw, D.cR i _ _ ha, D.cA i _ _ ha, D.cB i _ _ ha]

lemma raw_measurable (i : Fin n) : Measurable (D.raw i) := by
  have h := (rearr n).measurable
  exact ((measurable_pi_apply i).comp (D.mR.comp h)).prodMk
    (((measurable_pi_apply i).comp (D.mA.comp h)).prodMk ((measurable_pi_apply i).comp (D.mB.comp h)))

/-- The network map from noises to outputs. -/
noncomputable def net : Tr n ≃ᵐ Tr n :=
  ((rearr n).symm.trans (Bridge.causalEquiv D.raw_causal D.raw_measurable)).trans (rearr n)

lemma net_symm_apply (o : Tr n) :
    D.net.symm o = (o.1 - D.R o, o.2.1 - D.A o, o.2.2 - D.B o) := by
  have h : rearr n ((rearr n).symm o) = o := (rearr n).apply_symm_apply o
  have h2 : D.net.symm o = rearr n (fun i => (rearr n).symm o i -
      (D.R (rearr n ((rearr n).symm o)) i, D.A (rearr n ((rearr n).symm o)) i,
        D.B (rearr n ((rearr n).symm o)) i)) := rfl
  rw [h2, h]
  rfl

/-- The defining equations of the network. -/
lemma net_eq (z : Tr n) :
    D.net z = (D.R (D.net z) + z.1, D.A (D.net z) + z.2.1, D.B (D.net z) + z.2.2) := by
  have h := D.net_symm_apply (D.net z)
  rw [D.net.symm_apply_apply] at h
  have h1 : z.1 = (D.net z).1 - D.R (D.net z) := congrArg Prod.fst h
  have h2 : z.2.1 = (D.net z).2.1 - D.A (D.net z) := congrArg (fun p => p.2.1) h
  have h3 : z.2.2 = (D.net z).2.2 - D.B (D.net z) := congrArg (fun p => p.2.2) h
  rw [h1, h2, h3]
  simp only [add_sub_cancel]

lemma net_unique (z o : Tr n) (h : o = (D.R o + z.1, D.A o + z.2.1, D.B o + z.2.2)) :
    o = D.net z := by
  rw [← D.net.symm_apply_eq, net_symm_apply]
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p => p.2.1) h
  have h3 := congrArg (fun p => p.2.2) h
  simp only at h1 h2 h3
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change o.1 - D.R o = z.1; nth_rw 1 [h1]; simp
  · change o.2.1 - D.A o = z.2.1; nth_rw 1 [h2]; simp
  · change o.2.2 - D.B o = z.2.2; nth_rw 1 [h3]; simp

lemma measurePreserving_net : MeasurePreserving D.net volume volume := by
  have h1 := measurePreserving_rearr (n := n)
  have hL : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant := by
    change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddLeftInvariant
    infer_instance
  have hRi : (volume : Measure (ℝ × ℝ × ℝ)).IsAddRightInvariant := inferInstance
  have h2 : MeasurePreserving (Bridge.causalEquiv D.raw_causal D.raw_measurable)
      (volume : Measure (Fin n → ℝ × ℝ × ℝ)) volume :=
    Bridge.measurePreserving_causalOutput (volume : Measure (ℝ × ℝ × ℝ)) D.raw_causal
      D.raw_measurable
  exact (h1.comp h2).comp h1.symm

/-- Causality of the network map in the noise. -/
lemma net_agree {i : Fin n} {z z' : Tr n} (h : AgreeBefore i z z') :
    AgreeBefore i (D.net z) (D.net z') := by
  intro t ht
  have h1 := Bridge.causalOutput_congr_lt D.raw_causal (k := i.1)
    (z := (rearr n).symm z) (z' := (rearr n).symm z')
    (fun s hs => by simp [rearr_symm_apply, h s hs]) t ht
  change (rearr n (Bridge.causalOutput D.raw ((rearr n).symm z))).1 t = _ ∧ _
  change (Bridge.causalOutput D.raw ((rearr n).symm z) t).1 =
      (Bridge.causalOutput D.raw ((rearr n).symm z') t).1 ∧
    (Bridge.causalOutput D.raw ((rearr n).symm z) t).2.1 =
      (Bridge.causalOutput D.raw ((rearr n).symm z') t).2.1 ∧
    (Bridge.causalOutput D.raw ((rearr n).symm z) t).2.2 =
      (Bridge.causalOutput D.raw ((rearr n).symm z') t).2.2
  rw [h1]; exact ⟨rfl, rfl, rfl⟩

/-- Joint density of the transcript for noise variances `vR, vA, vB`. -/
noncomputable def dens (vR vA vB : ℝ) (o : Tr n) : ℝ :=
  gd vR (o.1 - D.R o) * gd vA (o.2.1 - D.A o) * gd vB (o.2.2 - D.B o)

/-- Product Gaussian noise. -/
noncomputable def noise (n : ℕ) (vR vA vB : ℝ) : Measure (Tr n) :=
  (gam n vR).prod ((gam n vA).prod (gam n vB))

instance (vR vA vB : ℝ) : IsProbabilityMeasure (noise n vR vA vB) := by
  unfold noise; infer_instance

lemma measurable_dens (vR vA vB : ℝ) : Measurable (D.dens vR vA vB) := by
  have := D.mR; have := D.mA; have := D.mB
  unfold dens; fun_prop

lemma lintegral_noise {vR vA vB : ℝ} (hR : 0 < vR) (hA : 0 < vA) (hB : 0 < vB)
    {h : Tr n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, h z ∂(noise n vR vA vB) =
      ∫⁻ z, h z * ENNReal.ofReal (gd vR z.1 * gd vA z.2.1 * gd vB z.2.2) := by
  have hsf : ∀ {v : ℝ}, 0 < v →
      SigmaFinite ((volume : Measure (V n)).withDensity fun x => ENNReal.ofReal (gd v x)) :=
    fun hv => by rw [← gam_eq_withDensity hv]; infer_instance
  have := hsf hR; have := hsf hA; have := hsf hB
  have hAB : (gam n vA).prod (gam n vB) = (volume : Measure (V n × V n)).withDensity
      fun p => ENNReal.ofReal (gd vA p.1) * ENNReal.ofReal (gd vB p.2) := by
    rw [gam_eq_withDensity hA, gam_eq_withDensity hB]
    exact Bridge.prod_withDensity_eq _ _ (by fun_prop) (by fun_prop)
  have hsf2 : SigmaFinite ((volume : Measure (V n × V n)).withDensity
      fun p => ENNReal.ofReal (gd vA p.1) * ENNReal.ofReal (gd vB p.2)) := by
    rw [← hAB]; infer_instance
  have hall : noise n vR vA vB = (volume : Measure (Tr n)).withDensity
      fun z => ENNReal.ofReal (gd vR z.1) *
        (ENNReal.ofReal (gd vA z.2.1) * ENNReal.ofReal (gd vB z.2.2)) := by
    unfold noise
    rw [hAB, gam_eq_withDensity hR]
    exact Bridge.prod_withDensity_eq (μ := (volume : Measure (V n)))
      (ν := (volume : Measure (V n × V n))) (by fun_prop) (by fun_prop)
  rw [hall, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hh]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [mul_comm, ENNReal.ofReal_mul (mul_nonneg (gd_nonneg hR _) (gd_nonneg hA _)),
    ENNReal.ofReal_mul (gd_nonneg hR _), mul_assoc (ENNReal.ofReal _)]

/-- **Transcript density.** -/
theorem lintegral_net {vR vA vB : ℝ} (hR : 0 < vR) (hA : 0 < vA) (hB : 0 < vB)
    {h : Tr n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, h (D.net z) ∂(noise n vR vA vB) =
      ∫⁻ o, h o * ENNReal.ofReal (D.dens vR vA vB o) := by
  have hh2 : Measurable fun z => h (D.net z) := hh.comp D.net.measurable
  rw [lintegral_noise hR hA hB hh2]
  rw [← (D.measurePreserving_net.symm D.net).lintegral_comp (by fun_prop)]
  refine lintegral_congr fun o => ?_
  rw [MeasurableEquiv.apply_symm_apply, net_symm_apply, dens]

lemma lintegral_dens {vR vA vB : ℝ} (hR : 0 < vR) (hA : 0 < vA) (hB : 0 < vB) :
    ∫⁻ o, ENNReal.ofReal (D.dens vR vA vB o) = 1 := by
  have h := D.lintegral_net hR hA hB (h := fun _ => 1) measurable_const
  simpa using h.symm

/-- If the second output has zero mean it is pure noise. -/
lemma lintegral_dens_of_A_zero {vR vA vB : ℝ} (hR : 0 < vR) (hA : 0 < vA) (hB : 0 < vB)
    (h0 : ∀ o, D.A o = 0) {h : V n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ o, h o.2.1 * ENNReal.ofReal (D.dens vR vA vB o) = ∫⁻ x, h x ∂(gam n vA) := by
  rw [← D.lintegral_net hR hA hB (h := fun o => h o.2.1) (by fun_prop)]
  have : ∀ z, (D.net z).2.1 = z.2.1 := fun z => by
    have := congrArg (fun p => p.2.1) (D.net_eq z)
    simpa [h0] using this
  simp only [this]
  unfold noise
  rw [lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [lintegral_prod _ (by fun_prop)]
  simp

/-- If the third output has zero mean it is pure noise. -/
lemma lintegral_dens_of_B_zero {vR vA vB : ℝ} (hR : 0 < vR) (hA : 0 < vA) (hB : 0 < vB)
    (h0 : ∀ o, D.B o = 0) {h : V n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ o, h o.2.2 * ENNReal.ofReal (D.dens vR vA vB o) = ∫⁻ x, h x ∂(gam n vB) := by
  rw [← D.lintegral_net hR hA hB (h := fun o => h o.2.2) (by fun_prop)]
  have : ∀ z, (D.net z).2.2 = z.2.2 := fun z => by
    have := congrArg (fun p => p.2.2) (D.net_eq z)
    simpa [h0] using this
  simp only [this]
  unfold noise
  rw [lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [lintegral_prod _ (by fun_prop)]
  simp

end Drift

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
