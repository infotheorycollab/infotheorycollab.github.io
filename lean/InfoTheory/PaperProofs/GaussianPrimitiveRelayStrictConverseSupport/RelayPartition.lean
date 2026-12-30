import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.Pinning

/-! The Gaussian relay law on the measurable cells determined by the relay index. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Composing conditional kernels with a constant Gaussian output law produces a
Gaussian independent of the first state. -/
theorem coupling_stateNoise_jointLaw {n : ℕ} {State : Type*} [MeasurableSpace State]
    (ρ : Measure State) [IsProbabilityMeasure ρ] (κ : Kernel State (V n)) [IsMarkovKernel κ]
    (η : Kernel (State × V n) (V n)) [IsMarkovKernel η]
    (hLaw : ∀ᵐ f ∂ρ, (κ f).bind (fun v => η (f, v)) = gam n 1) :
    (((ρ ⊗ₘ κ) ⊗ₘ η).map (fun p => (p.1.1, p.2))) = ρ.prod (gam n 1) := by
  let T (p : (State × V n) × V n) := (p.1.1, p.2)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  change ((ρ ⊗ₘ κ) ⊗ₘ η).map T = ρ.prod (gam n 1)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  let G (p : State × V n) := ∫⁻ g, F (p.1, g) ∂η p
  have hFT : Measurable (fun p => F (T p)) := hF.comp hT
  have hG : Measurable G := hFT.lintegral_kernel_prod_right'
  rw [lintegral_map hF hT, Measure.lintegral_compProd hFT]
  change ∫⁻ p, G p ∂(ρ ⊗ₘ κ) = _
  rw [Measure.lintegral_compProd hG, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr_ae (hLaw.mono fun f hf => ?_)
  have hη : Measurable fun v : V n => η (f, v) := η.measurable.comp (measurable_const.prodMk measurable_id)
  have hFf : Measurable (fun g : V n => F (f, g)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  change ∫⁻ v, (∫⁻ g, F (f, g) ∂η (f, v)) ∂κ f = ∫⁻ g, F (f, g) ∂(gam n 1)
  rw [← hf, Measure.lintegral_bind hη.aemeasurable hFf.aemeasurable]

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

private lemma measurable_relayIndexFromNoise (S : ℝ) (w : Fin M) :
    Measurable (fun g : V n => c.f (Real.sqrt S • c.x w + g)) :=
  c.hf.comp ((measurable_const (a := Real.sqrt S • c.x w)).add measurable_id)

/-- Mass of an individual relay cell conditional on the transmitted message. -/
noncomputable def relayIndexMass (S : ℝ) (j : Fin K) (w : Fin M) : ℝ :=
  ((gam n 1).map (fun g => c.f (Real.sqrt S • c.x w + g))).real {j}

/-- The marginal consisting of the message and relay noise in the code probability space. -/
private lemma codeLaw_preserving_relay [NeZero M] :
    MeasurePreserving (fun p : Fin M × V n × V n => (p.1, p.2.1))
      (codeLaw n M) ((unif (Fin M)).prod (gam n 1)) := by
  let assoc : ((Fin M × V n) × V n) ≃ᵐ Fin M × V n × V n :=
    MeasurableEquiv.prodAssoc
  have hAssoc : MeasurePreserving assoc ((unif (Fin M)).prod (gam n 1) |>.prod (gam n 1))
      (codeLaw n M) := measurePreserving_prodAssoc _ _ _
  exact (measurePreserving_fst (μ := (unif (Fin M)).prod (gam n 1)) (ν := gam n 1)).comp
    (MeasurePreserving.symm assoc hAssoc)

private lemma relayNoise_preserving [NeZero M] :
    MeasurePreserving (fun p : Fin M × V n × V n => p.2.1) (codeLaw n M) (gam n 1) :=
  (measurePreserving_snd (μ := unif (Fin M)) (ν := gam n 1)).comp
    (codeLaw_preserving_relay (n := n) (M := M))

/-- The actual posterior of the relay index given the message. -/
theorem isPost_relayIndexMass [NeZero M] [NeZero K] (S : ℝ) :
    IsPost (codeLaw n M) (c.J S) (fun p => p.1) (c.relayIndexMass S) := by
  refine ⟨fun _ => measurable_of_finite _, fun _ _ => measureReal_nonneg, ?_, ?_⟩
  · intro w
    unfold relayIndexMass
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  · intro F hF
    have hFm : Measurable (fun a : Fin K × Fin M => F a.1 a.2) :=
      measurable_from_prod_countable_right (f := fun a : Fin K × Fin M => F a.1 a.2) hF
    let G (a : Fin M × V n) := F (c.f (Real.sqrt S • c.x a.1 + a.2)) a.1
    have hG : Measurable G := hFm.comp
      ((c.hf.comp (((measurable_const (a := Real.sqrt S)).smul ((measurable_of_finite c.x).comp measurable_fst)).add
        measurable_snd)).prodMk measurable_fst)
    let H (w : Fin M) := ∑ j, ENNReal.ofReal (c.relayIndexMass S j w) * F j w
    have hH : Measurable H := measurable_of_finite _
    have hH' : Measurable (fun p : Fin M × V n => H p.1) := hH.comp measurable_fst
    have hRelay := codeLaw_preserving_relay (n := n) (M := M)
    change ∫⁻ p, G (p.1, p.2.1) ∂(codeLaw n M) = ∫⁻ p, H p.1 ∂(codeLaw n M)
    rw [← lintegral_map hG hRelay.measurable, hRelay.map_eq,
      ← lintegral_map hH' hRelay.measurable, hRelay.map_eq,
      lintegral_prod _ hG.aemeasurable, lintegral_prod _ hH'.aemeasurable]
    refine lintegral_congr fun w => ?_
    change ∫⁻ z, F (c.f (Real.sqrt S • c.x w + z)) w ∂(gam n 1) =
      ∫⁻ _ : V n, H w ∂(gam n 1)
    rw [← lintegral_map (measurable_of_finite (fun j : Fin K => F j w))
      (c.measurable_relayIndexFromNoise S w), lintegral_fintype]
    simp only [lintegral_const, measure_univ, H, relayIndexMass, mul_comm, one_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [ofReal_measureReal (measure_ne_top _ _)]

/-- The truncated Gaussian density for the relay cell `j`. Empty cells use the original
density as a normalized version of the conditional law. -/
noncomputable def relaySliceDensity (S : ℝ) (w : Fin M) (j : Fin K) (z : V n) : ℝ :=
  if c.relayIndexMass S j w = 0 then gd 1 (z - Real.sqrt S • c.x w)
  else if c.f z = j then gd 1 (z - Real.sqrt S • c.x w) / c.relayIndexMass S j w else 0

/-- The conditional relay-cell density is measurable in the observation. -/
lemma measurable_relaySliceDensity (S : ℝ) (w : Fin M) (j : Fin K) :
    Measurable (c.relaySliceDensity S w j) := by
  let D (z : V n) := gd 1 (z - Real.sqrt S • c.x w)
  have hD : Measurable D := (measurable_gd _).comp (measurable_id.sub measurable_const)
  by_cases hq : c.relayIndexMass S j w = 0
  · have hEq : c.relaySliceDensity S w j = D := by
      funext z
      simp [relaySliceDensity, hq, D]
    rwa [hEq]
  · have hEq : c.relaySliceDensity S w j =
        (c.f ⁻¹' {j}).indicator (fun z => D z / c.relayIndexMass S j w) := by
      funext z
      by_cases hz : c.f z = j <;> simp [relaySliceDensity, D, hq, hz]
    rw [hEq]
    exact (hD.div_const _).indicator (c.hf (measurableSet_singleton j))

private lemma shiftedGam_eq_withDensity (a : V n) :
    (gam n 1).map (fun g => a + g) =
      volume.withDensity (fun z => ENNReal.ofReal (gd 1 (z - a))) := by
  ext A hA
  have hadd : Measurable (fun g : V n => a + g) := (measurable_const (a := a)).add measurable_id
  have hind : Measurable (A.indicator (1 : V n → ℝ≥0∞)) := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA,
    lintegral_map hind hadd, lintegral_gam_shift_one a hind, withDensity_apply _ hA,
    ← lintegral_indicator hA]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ A <;> simp [Set.indicator, hz]

private lemma relayIndexMass_as_density (S : ℝ) (w : Fin M) (j : Fin K) :
    ENNReal.ofReal (c.relayIndexMass S j w) =
      ∫⁻ z in c.f ⁻¹' {j}, ENNReal.ofReal (gd 1 (z - Real.sqrt S • c.x w)) := by
  let a := Real.sqrt S • c.x w
  let ν := (gam n 1).map (fun g => a + g)
  have hf := c.hf (measurableSet_singleton j)
  have hadd : Measurable (fun g : V n => a + g) := (measurable_const (a := a)).add measurable_id
  unfold relayIndexMass
  rw [ofReal_measureReal]
  change ((gam n 1).map (c.f ∘ (fun g => a + g))) {j} = _
  rw [← Measure.map_map c.hf hadd]
  change ν.map c.f {j} = _
  rw [Measure.map_apply c.hf (measurableSet_singleton j)]
  dsimp [ν]
  rw [shiftedGam_eq_withDensity, withDensity_apply _ hf]

/-- Each relay cell yields a normalized conditional density, with the original density on
null cells. -/
theorem relaySliceDensity_normalized (S : ℝ) (w : Fin M) (j : Fin K) :
    ∫⁻ z, ENNReal.ofReal (c.relaySliceDensity S w j z) = 1 := by
  let a := Real.sqrt S • c.x w
  let q := c.relayIndexMass S j w
  have hn : 0 ≤ q := measureReal_nonneg
  have hf := c.hf (measurableSet_singleton j)
  have hgd : Measurable (fun z : V n => ENNReal.ofReal (gd 1 (z - a))) :=
    ((measurable_gd _).comp (measurable_id.sub measurable_const)).ennreal_ofReal
  by_cases hq : q = 0
  · simp only [relaySliceDensity, ← show q = c.relayIndexMass S j w from rfl, hq, ↓reduceIte]
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← shiftedGam_eq_withDensity]
    exact measure_univ
  · have hqi : 0 < q := lt_of_le_of_ne hn (Ne.symm hq)
    have hEq : (fun z => ENNReal.ofReal (c.relaySliceDensity S w j z)) =
        (c.f ⁻¹' {j}).indicator (fun z => ENNReal.ofReal (gd 1 (z - a)) * (ENNReal.ofReal q)⁻¹) := by
      funext z
      by_cases hz : c.f z = j
      · simp [relaySliceDensity, show c.relayIndexMass S j w = q from rfl, hq, hz,
          a, div_eq_mul_inv, ENNReal.ofReal_inv_of_pos hqi,
          ENNReal.ofReal_mul (gd_pos zero_lt_one (z - Real.sqrt S • c.x w)).le]
      · simp [relaySliceDensity, show c.relayIndexMass S j w = q from rfl, hq, hz]
    rw [hEq, lintegral_indicator hf, lintegral_mul_const _ hgd,
      ← c.relayIndexMass_as_density S w j]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hqi).ne' ENNReal.ofReal_ne_top

/-- The probability of a relay cell times its conditional integral is the original
Gaussian integral restricted to that cell. -/
theorem relaySlice_lintegral (S : ℝ) (w : Fin M) (j : Fin K) {F : V n → ℝ≥0∞}
    (hF : Measurable F) :
    ENNReal.ofReal (c.relayIndexMass S j w) *
        (∫⁻ z, F z * ENNReal.ofReal (c.relaySliceDensity S w j z)) =
      ∫⁻ z in c.f ⁻¹' {j}, F z * ENNReal.ofReal (gd 1 (z - Real.sqrt S • c.x w)) := by
  let a := Real.sqrt S • c.x w
  let q := c.relayIndexMass S j w
  let D (z : V n) := ENNReal.ofReal (gd 1 (z - a))
  have hD : Measurable D := ((measurable_gd _).comp (measurable_id.sub measurable_const)).ennreal_ofReal
  have hcell := c.hf (measurableSet_singleton j)
  have hmass : ENNReal.ofReal q = ∫⁻ z in c.f ⁻¹' {j}, D z := c.relayIndexMass_as_density S w j
  change ENNReal.ofReal q * (∫⁻ z, F z * ENNReal.ofReal (c.relaySliceDensity S w j z)) = _
  rcases eq_or_lt_of_le (show 0 ≤ q from measureReal_nonneg) with hq | hq
  · have hzero : D =ᵐ[(volume : Measure (V n)).restrict (c.f ⁻¹' {j})] 0 :=
      (lintegral_eq_zero_iff hD).mp (by rw [← hmass, ← hq, ENNReal.ofReal_zero])
    rw [← hq, ENNReal.ofReal_zero, zero_mul]
    refine Eq.symm (Eq.trans (lintegral_congr_ae ?_) lintegral_zero)
    filter_upwards [hzero] with z hz
    change F z * D z = 0
    rw [show D z = 0 from hz, mul_zero]
  · have hfactor : (fun z => F z * ENNReal.ofReal (c.relaySliceDensity S w j z)) =
        (c.f ⁻¹' {j}).indicator (fun z => F z * D z * (ENNReal.ofReal q)⁻¹) := by
      funext z
      by_cases hz : c.f z = j
      · simp [relaySliceDensity, show c.relayIndexMass S j w = q from rfl, hq.ne', hz,
          D, a, div_eq_mul_inv, mul_assoc, ENNReal.ofReal_inv_of_pos hq,
          ENNReal.ofReal_mul (gd_pos zero_lt_one (z - Real.sqrt S • c.x w)).le]
      · simp [relaySliceDensity, show c.relayIndexMass S j w = q from rfl, hq.ne', hz]
    rw [hfactor, lintegral_indicator hcell]
    change ENNReal.ofReal q * (∫⁻ z in c.f ⁻¹' {j}, (F * D) z * (ENNReal.ofReal q)⁻¹) =
      ∫⁻ z in c.f ⁻¹' {j}, (F * D) z
    rw [lintegral_mul_const _ (hF.mul hD),
      mul_left_comm, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
      mul_one]

/-- The cell densities disintegrate the relay observation given the message and index. -/
theorem relaySlice_disint [NeZero M] [NeZero K] (S : ℝ)
    {F : Fin M → Fin K → V n → ℝ≥0∞} (hF : ∀ w j, Measurable (F w j)) :
    ∫⁻ p, F p.1 (c.J S p) (c.Z S p) ∂(codeLaw n M) =
      ∫⁻ p, (∫⁻ z, F p.1 (c.J S p) z *
        ENNReal.ofReal (c.relaySliceDensity S p.1 (c.J S p) z)) ∂(codeLaw n M) := by
  let H (j : Fin K) (w : Fin M) := ∫⁻ z, F w j z * ENNReal.ofReal (c.relaySliceDensity S w j z)
  let A (w : Fin M) := ∑ j, ENNReal.ofReal (c.relayIndexMass S j w) * H j w
  have hA : Measurable A := measurable_of_finite _
  have hP : MeasurePreserving (fun p : Fin M × V n × V n => p.1) (codeLaw n M) (unif (Fin M)) :=
    (measurePreserving_fst (μ := unif (Fin M)) (ν := gam n 1)).comp (codeLaw_preserving_relay (n := n) (M := M))
  have hdisint : ∫⁻ p, H (c.J S p) p.1 ∂(codeLaw n M) = ∫⁻ w, A w ∂(unif (Fin M)) := by
    rw [(c.isPost_relayIndexMass S).disint H (fun _ => measurable_of_finite _)]
    change ∫⁻ p, A p.1 ∂(codeLaw n M) = _
    rw [← lintegral_map hA hP.measurable, hP.map_eq]
  change ∫⁻ p, F p.1 (c.J S p) (c.Z S p) ∂(codeLaw n M) = ∫⁻ p, H (c.J S p) p.1 ∂(codeLaw n M)
  rw [hdisint]
  let G (p : Fin M × V n) :=
    F p.1 (c.f (Real.sqrt S • c.x p.1 + p.2)) (Real.sqrt S • c.x p.1 + p.2)
  have hΓ (w : Fin M) : Measurable (fun z : V n => F w (c.f z) z) := by
    have h₂ : Measurable (fun p : Fin K × V n => F w p.1 p.2) :=
      measurable_from_prod_countable_right (f := fun p : Fin K × V n => F w p.1 p.2) (hF w)
    exact h₂.comp (c.hf.prodMk measurable_id)
  have hG : Measurable G := measurable_from_prod_countable_right (f := G) fun w =>
    (hΓ w).comp ((measurable_const (a := Real.sqrt S • c.x w)).add measurable_id)
  change ∫⁻ p, G (p.1, p.2.1) ∂(codeLaw n M) = _
  rw [← lintegral_map hG (codeLaw_preserving_relay (n := n) (M := M)).measurable,
    (codeLaw_preserving_relay (n := n) (M := M)).map_eq, lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr fun w => ?_
  change ∫⁻ z, F w (c.f (Real.sqrt S • c.x w + z)) (Real.sqrt S • c.x w + z) ∂(gam n 1) = A w
  rw [lintegral_gam_shift_one _ (hΓ w)]
  unfold A H
  simp_rw [c.relaySlice_lintegral S w _ (hF w _)]
  let D (z : V n) := ENNReal.ofReal (gd 1 (z - Real.sqrt S • c.x w))
  have hD : Measurable D := ((measurable_gd _).comp (measurable_id.sub measurable_const)).ennreal_ofReal
  simp_rw [← lintegral_indicator (c.hf (measurableSet_singleton _))]
  rw [← lintegral_finset_sum' Finset.univ
    (f := fun j => (c.f ⁻¹' {j}).indicator (fun z => F w j z * D z))
    (fun j _ => ((hF w j).mul hD).indicator (c.hf (measurableSet_singleton j)))]
  refine lintegral_congr fun z => ?_
  rw [Finset.sum_eq_single (c.f z)]
  · simp [D]
  · intro j _ hj
    simp [Set.indicator, Ne.symm hj]
  · simp

/-- The conditional law of the relay observation given its message and relay index. -/
noncomputable def relaySliceKernel (S : ℝ) : Kernel (Fin M × Fin K) (V n) :=
  Kernel.ofFunOfCountable fun p => volume.withDensity (fun z => ENNReal.ofReal (c.relaySliceDensity S p.1 p.2 z))

instance relaySliceKernel_isMarkov (S : ℝ) : IsMarkovKernel (c.relaySliceKernel S) := by
  refine ⟨fun p => ⟨?_⟩⟩
  change (volume.withDensity (fun z => ENNReal.ofReal (c.relaySliceDensity S p.1 p.2 z))) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact c.relaySliceDensity_normalized S p.1 p.2

/-- The joint relay law is the marginal of the message and index composed with the
truncated Gaussian kernel. -/
theorem relaySlice_jointLaw [NeZero M] [NeZero K] (S : ℝ) :
    (codeLaw n M).map (fun p => ((p.1, c.J S p), c.Z S p)) =
      ((codeLaw n M).map (fun p => (p.1, c.J S p))) ⊗ₘ c.relaySliceKernel S := by
  let T (p : Fin M × V n × V n) := (p.1, c.J S p)
  have hT : Measurable T := measurable_fst.prodMk (c.measurable_J S)
  have hTZ : Measurable (fun p => (T p, c.Z S p)) := hT.prodMk (c.measurable_Z S)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hInner (w : Fin M) (j : Fin K) : Measurable (fun z => F ((w, j), z)) :=
    hF.comp ((measurable_const (a := (w, j))).prodMk measurable_id)
  have hK : Measurable (fun a : Fin M × Fin K => ∫⁻ z, F (a, z) ∂c.relaySliceKernel S a) :=
    measurable_of_finite _
  change ∫⁻ y, F y ∂((codeLaw n M).map (fun p => (T p, c.Z S p))) =
    ∫⁻ y, F y ∂(((codeLaw n M).map T) ⊗ₘ c.relaySliceKernel S)
  rw [lintegral_map hF hTZ, Measure.lintegral_compProd hF, lintegral_map hK hT]
  rw [c.relaySlice_disint S hInner]
  refine lintegral_congr fun p => ?_
  change ∫⁻ z, F (T p, z) * ENNReal.ofReal (c.relaySliceDensity S p.1 (c.J S p) z) =
    ∫⁻ z, F (T p, z) ∂volume.withDensity (fun z => ENNReal.ofReal (c.relaySliceDensity S p.1 (c.J S p) z))
  rw [lintegral_withDensity_eq_lintegral_mul _ (c.measurable_relaySliceDensity S p.1 (c.J S p)).ennreal_ofReal
    (hInner p.1 (c.J S p))]
  exact lintegral_congr fun z => mul_comm (F (T p, z)) _

/-- The negative conditional log-density integral on the true relay observations. -/
noncomputable def relaySliceEntropy [NeZero M] (S : ℝ) : ℝ :=
  -∫ ω, Real.log (c.relaySliceDensity S ω.1 (c.J S ω) (c.Z S ω)) ∂(codeLaw n M)

private lemma relayNoiseLog_integrable [NeZero M] :
    Integrable (fun ω : Fin M × V n × V n => Real.log (gd 1 ω.2.1)) (codeLaw n M) := by
  have h : Integrable (fun z : V n => Real.log (gd 1 z)) (gam n 1) := by
    simp_rw [log_gd_one]
    exact (integrable_const _).sub (integrable_nsq_gam_one.div_const 2)
  exact (relayNoise_preserving (n := n) (M := M)).integrable_comp_of_integrable h

private lemma relaySliceLog_ae_eq [NeZero M] [NeZero K] (S : ℝ) :
    (fun ω => Real.log (c.relaySliceDensity S ω.1 (c.J S ω) (c.Z S ω))) =ᵐ[codeLaw n M]
      fun ω => Real.log (gd 1 ω.2.1) - Real.log (c.relayIndexMass S (c.J S ω) ω.1) := by
  have hQ := c.isPost_relayIndexMass S
  filter_upwards [hQ.pos_ae (c.measurable_J S) measurable_fst] with ω hw
  have hz : c.Z S ω - Real.sqrt S • c.x ω.1 = ω.2.1 := by simp [RelayCode.Z]
  simp only [relaySliceDensity, hw.ne', ↓reduceIte,
    show c.f (c.Z S ω) = c.J S ω from rfl, hz]
  exact Real.log_div (gd_pos zero_lt_one _).ne' hw.ne'

/-- The realized conditional relay log-density has finite absolute expectation. -/
theorem relaySliceLog_integrable [NeZero M] [NeZero K] (S : ℝ) :
    Integrable (fun ω => Real.log (c.relaySliceDensity S ω.1 (c.J S ω) (c.Z S ω))) (codeLaw n M) := by
  have hIndex := (c.isPost_relayIndexMass S).integrable_log (c.measurable_J S) measurable_fst
  exact ((relayNoiseLog_integrable (n := n) (M := M)).sub hIndex).congr (c.relaySliceLog_ae_eq S).symm

/-- The differential-entropy calculation in Lemma 3 for the relay's truncated Gaussian law. -/
theorem relaySliceEntropy_eq [NeZero M] [NeZero K] (S : ℝ) :
    c.relaySliceEntropy S =
      (n : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) -
        condEnt (codeLaw n M) (c.J S) (fun p => p.1) := by
  let μ := codeLaw n M
  let q := c.relayIndexMass S
  have hQ := c.isPost_relayIndexMass S
  have hN := relayNoise_preserving (n := n) (M := M)
  have hgd := relayNoiseLog_integrable (n := n) (M := M)
  have hq := hQ.integrable_log (c.measurable_J S) measurable_fst
  have hEnt : condEnt μ (c.J S) (fun p => p.1) =
      -∫ ω, Real.log (q (c.J S ω) ω.1) ∂μ := by
    have hP := isPost_post (μ := μ) (c.measurable_J S) measurable_fst
    have h1 := hQ.gibbs_on_support (c.measurable_J S) measurable_fst hP.meas hP.nonneg
      (fun j => (hP.sum_one j).le) (hP.pos_ae (c.measurable_J S) measurable_fst)
      (hP.integrable_log (c.measurable_J S) measurable_fst)
    have h2 := hP.gibbs_on_support (c.measurable_J S) measurable_fst hQ.meas hQ.nonneg
      (fun j => (hQ.sum_one j).le) (hQ.pos_ae (c.measurable_J S) measurable_fst) hq
    exact le_antisymm h2 h1
  have hI : ∫ ω, Real.log (gd 1 (ω.2.1 : V n)) ∂μ =
      -((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1) := by
    calc
      ∫ ω, Real.log (gd 1 (ω.2.1 : V n)) ∂μ =
        ∫ z : V n, Real.log (gd 1 z) ∂(gam n 1) := by
        rw [← hN.map_eq]
        exact (integral_map hN.measurable.aemeasurable
          (measurable_gd _).log.aestronglyMeasurable).symm
      _ = _ := by
        simp_rw [log_gd_one]
        rw [integral_sub (integrable_const _) (integrable_nsq_gam_one.div_const _),
          integral_const, probReal_univ, one_smul, integral_div, integral_nsq_gam_one,
          Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
        ring
  change -∫ ω, Real.log (c.relaySliceDensity S ω.1 (c.J S ω) (c.Z S ω)) ∂μ = _
  rw [integral_congr_ae (c.relaySliceLog_ae_eq S), integral_sub hgd hq, hI, hEnt]
  ring

/-- The entropy identity in Lemma 3 in per-coordinate units. -/
theorem relaySliceEntropy_normalized [NeZero M] [NeZero K] (hn : 0 < n) (S : ℝ) :
    c.relaySliceEntropy S / (n : ℝ) = (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 *
      Real.exp (-2 * (condEnt (codeLaw n M) (c.J S) (fun p => p.1) / (n : ℝ)))) := by
  rw [c.relaySliceEntropy_eq S,
    Real.log_mul (show 2 * Real.pi * Real.exp 1 ≠ 0 by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn']
  ring

private lemma integrable_relay_output_nsq [NeZero M] (S : ℝ) :
    Integrable (fun p => nsq (c.Z S p)) (codeLaw n M) := by
  let μ := codeLaw n M
  have hSignalMeas : Measurable (fun ω : Fin M × V n × V n => Real.sqrt S • c.x ω.1) :=
    (measurable_const (a := Real.sqrt S)).smul ((measurable_of_finite c.x).comp measurable_fst)
  have hSignal : Integrable (fun ω => nsq (Real.sqrt S • c.x ω.1)) μ := by
    refine (integrable_const ((Real.sqrt S) ^ 2 * (n : ℝ))).mono'
      (measurable_nsq.comp hSignalMeas).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _), nsq_smul]
    exact mul_le_mul_of_nonneg_left (c.hpow _) (sq_nonneg _)
  have hNoise := (relayNoise_preserving (n := n) (M := M)).integrable_comp_of_integrable integrable_nsq_gam_one
  have hSqZ : Integrable (fun p => nsq (c.Z S p)) μ := by
    refine ((hSignal.add hNoise).const_mul 2).mono'
      (measurable_nsq.comp (c.measurable_Z S)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    have h := nsq_nonneg (Real.sqrt S • c.x p.1 - p.2.1)
    rw [nsq_sub] at h
    change nsq (Real.sqrt S • c.x p.1 + p.2.1) ≤ 2 * (nsq (Real.sqrt S • c.x p.1) + nsq p.2.1)
    rw [nsq_add]
    linarith
  exact hSqZ

/-- An admissible conditional Gaussian coupling of the actual relay observation, whose
correlation is at least the square root of the relay entropy power. -/
theorem relaySlice_gaussian_coupling [NeZero M] [NeZero K] (hCT : ConditionalGaussianT2)
    (hn : 0 < n) (S : ℝ) :
    let ρ := (codeLaw n M).map (fun p => (p.1, c.J S p))
    let κ := c.relaySliceKernel S
    ∃ (η : Kernel ((Fin M × Fin K) × V n) (V n)) (_ : IsMarkovKernel η),
      (∀ᵐ f ∂ρ, (κ f).bind (fun v => η (f, v)) = gam n 1) ∧
      Real.exp (-(condEnt (codeLaw n M) (c.J S) (fun p => p.1) / (n : ℝ))) ≤
        (1 / (n : ℝ)) * ∫ z, dot z.1.2 z.2 ∂((ρ ⊗ₘ κ) ⊗ₘ η) := by
  let μ := codeLaw n M
  let T (p : Fin M × V n × V n) := (p.1, c.J S p)
  let U (p : Fin M × V n × V n) := (T p, c.Z S p)
  let ρ := μ.map T
  let κ := c.relaySliceKernel S
  let d (f : Fin M × Fin K) (z : V n) := c.relaySliceDensity S f.1 f.2 z
  have hU : Measurable U := (measurable_fst.prodMk (c.measurable_J S)).prodMk (c.measurable_Z S)
  have hMap : μ.map U = ρ ⊗ₘ κ := c.relaySlice_jointLaw S
  have hMeas : Measurable (Function.uncurry d) :=
    measurable_from_prod_countable_right (f := Function.uncurry d) fun p =>
      c.measurable_relaySliceDensity S p.1 p.2
  have hNonneg (f : Fin M × Fin K) (z : V n) : 0 ≤ d f z := by
    unfold d relaySliceDensity
    split_ifs
    · exact (gd_pos zero_lt_one _).le
    · exact div_nonneg (gd_pos zero_lt_one _).le measureReal_nonneg
    · exact le_rfl
  have hκ (f : Fin M × Fin K) : κ f = volume.withDensity (fun z => ENNReal.ofReal (d f z)) := rfl
  have hSqZ := c.integrable_relay_output_nsq S
  have hSq : Integrable (fun z : (Fin M × Fin K) × V n => nsq z.2) (ρ ⊗ₘ κ) := by
    rw [← hMap]
    exact (integrable_map_measure (measurable_nsq.comp measurable_snd).aestronglyMeasurable hU.aemeasurable).2 hSqZ
  have hLogMeas : Measurable (fun z : (Fin M × Fin K) × V n => Real.log (d z.1 z.2)) := hMeas.log
  have hLog : Integrable (fun z : (Fin M × Fin K) × V n => Real.log (d z.1 z.2)) (ρ ⊗ₘ κ) := by
    rw [← hMap]
    exact (integrable_map_measure hLogMeas.aestronglyMeasurable hU.aemeasurable).2 (c.relaySliceLog_integrable S)
  obtain ⟨η, hη, hLaw, hCorr⟩ := lemma_1_conditional hCT hn ρ κ hMeas hNonneg hκ hSq hLog
  have hIntegral : ∫ v, Real.log (d v.1 v.2) ∂(ρ ⊗ₘ κ) =
      ∫ ω, Real.log (c.relaySliceDensity S ω.1 (c.J S ω) (c.Z S ω)) ∂μ := by
    rw [← hMap, integral_map hU.aemeasurable hLogMeas.aestronglyMeasurable]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hEntropy : -(1 / (n : ℝ)) * (∫ v, Real.log (d v.1 v.2) ∂(ρ ⊗ₘ κ)) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) - condEnt μ (c.J S) (fun p => p.1) / (n : ℝ) := by
    rw [hIntegral, neg_mul, ← mul_neg]
    change (1 / (n : ℝ)) * c.relaySliceEntropy S = _
    rw [c.relaySliceEntropy_eq S]
    field_simp [hn0]
    ring
  have hpos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hSqrt : Real.exp ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1)) =
      Real.sqrt (2 * Real.pi * Real.exp 1) := by
    rw [show (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) =
      Real.log (Real.sqrt (2 * Real.pi * Real.exp 1)) by rw [Real.log_sqrt hpos.le]; ring,
      Real.exp_log (Real.sqrt_pos.mpr hpos)]
  rw [hEntropy, sub_eq_add_neg, Real.exp_add, hSqrt, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hpos).ne'] at hCorr
  exact ⟨η, hη, hLaw, hCorr⟩

/-- The state and the coupled noise have a product law whenever the draw has the same
Gaussian law at every state almost surely. -/
theorem relayCoupling_stateNoiseLaw [NeZero M] (S : ℝ)
    (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (hLaw : ∀ᵐ f ∂((codeLaw n M).map (fun p => (p.1, c.J S p))),
      (c.relaySliceKernel S f).bind (fun v => η (f, v)) = gam n 1) :
    let ρ := (codeLaw n M).map (fun p => (p.1, c.J S p))
    (((ρ ⊗ₘ c.relaySliceKernel S) ⊗ₘ η).map (fun p => (p.1.1, p.2))) = ρ.prod (gam n 1) :=
  coupling_stateNoise_jointLaw _ (c.relaySliceKernel S) η hLaw

/-- The attainable normalized correlations of the relay output with standard Gaussian
draws independent of the state. -/
noncomputable def relayGaussianCorrelations [NeZero M] (S : ℝ) : Set ℝ :=
  let ρ := (codeLaw n M).map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  {r | ∃ (η : Kernel ((Fin M × Fin K) × V n) (V n)) (_ : IsMarkovKernel η),
    (∀ᵐ f ∂ρ, (κ f).bind (fun v => η (f, v)) = gam n 1) ∧
    r = (1 / (n : ℝ)) * ∫ z, dot z.1.2 z.2 ∂((ρ ⊗ₘ κ) ⊗ₘ η)}

/-- The attainable correlation set contains a draw at or above the square root of the
relay entropy power. -/
theorem exists_relayGaussianCorrelation [NeZero M] [NeZero K] (hCT : ConditionalGaussianT2)
    (hn : 0 < n) (S : ℝ) :
    ∃ r ∈ c.relayGaussianCorrelations S,
      Real.exp (-(condEnt (codeLaw n M) (c.J S) (fun p => p.1) / (n : ℝ))) ≤ r := by
  obtain ⟨η, hη, hLaw, hCorr⟩ := c.relaySlice_gaussian_coupling hCT hn S
  exact ⟨_, ⟨η, hη, hLaw, rfl⟩, hCorr⟩

/-- The centered relay noise has unit variance, and the independent coupled draw has
zero correlation with the transmitted codeword. -/
theorem relayGaussianCorrelations_le_one [NeZero M] [NeZero K] (S : ℝ)
    {r : ℝ} (hr : r ∈ c.relayGaussianCorrelations S) : r ≤ 1 := by
  let μ := codeLaw n M
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let κ := c.relaySliceKernel S
  obtain ⟨η, hη, hLaw, rfl⟩ := hr
  let _ : IsMarkovKernel η := hη
  let ν := (ρ ⊗ₘ κ) ⊗ₘ η
  let signal (f : Fin M × Fin K) := Real.sqrt S • c.x f.1
  let noise (v : (Fin M × Fin K) × V n) := v.2 - signal v.1
  let N (p : ((Fin M × Fin K) × V n) × V n) := noise p.1
  let T (p : ((Fin M × Fin K) × V n) × V n) := (p.1.1, p.2)
  have hSignal : Measurable signal := measurable_of_finite _
  have hNoise : Measurable noise := measurable_snd.sub (hSignal.comp measurable_fst)
  have hN : Measurable N := hNoise.comp measurable_fst
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hSource : Measurable (fun p : Fin M × V n × V n => ((p.1, c.J S p), c.Z S p)) :=
    (measurable_fst.prodMk (c.measurable_J S)).prodMk (c.measurable_Z S)
  have hNMap : ν.map N = gam n 1 := by
    calc
      _ = ν.fst.map noise := (Measure.map_map hNoise measurable_fst).symm
      _ = (ρ ⊗ₘ κ).map noise := by rw [show ν.fst = ρ ⊗ₘ κ from Measure.fst_compProd _ _]
      _ = μ.map (fun p => p.2.1) := by
        rw [show ρ ⊗ₘ κ = μ.map (fun p => ((p.1, c.J S p), c.Z S p)) from (c.relaySlice_jointLaw S).symm,
          Measure.map_map hNoise hSource]
        have hPoint : (noise ∘ fun p : Fin M × V n × V n => ((p.1, c.J S p), c.Z S p)) =
            fun p => p.2.1 := by
          funext p
          simp [Function.comp_def, noise, signal, RelayCode.Z]
        rw [hPoint]
      _ = _ := (relayNoise_preserving (n := n) (M := M)).map_eq
  have hTMap : ν.map T = ρ.prod (gam n 1) := c.relayCoupling_stateNoiseLaw S η hLaw
  have hGMap : ν.map Prod.snd = gam n 1 := by
    calc
      _ = (ν.map T).map Prod.snd := (Measure.map_map measurable_snd hT).symm
      _ = _ := by rw [hTMap, Measure.map_snd_prod]; simp
  have iN : Integrable (nsq : V n → ℝ) (ν.map N) := by rw [hNMap]; exact integrable_nsq_gam_one
  have iG : Integrable (nsq : V n → ℝ) (ν.map Prod.snd) := by rw [hGMap]; exact integrable_nsq_gam_one
  have hIN : Integrable (fun p => nsq (N p)) ν := iN.comp_measurable hN
  have hIG : Integrable (fun p => nsq p.2) ν := iG.comp_measurable measurable_snd
  have hMoment : Integrable (fun p => (nsq (N p) + nsq p.2) / 2) ν := (hIN.add hIG).div_const 2
  have hDot : Integrable (fun p => dot (N p) p.2) ν :=
    hMoment.mono' (measurable_dot.comp (hN.prodMk measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact abs_dot_le _ _)
  have hNoiseMean := integral_mono hDot hMoment fun p => le_trans (le_abs_self _) (abs_dot_le (N p) p.2)
  have hNMean : ∫ p, nsq (N p) ∂ν = (n : ℝ) := by
    rw [← integral_map hN.aemeasurable measurable_nsq.aestronglyMeasurable, hNMap, integral_nsq_gam_one]
  have hGMean : ∫ p, nsq p.2 ∂ν = (n : ℝ) := by
    rw [← integral_map measurable_snd.aemeasurable measurable_nsq.aestronglyMeasurable, hGMap,
      integral_nsq_gam_one]
  rw [integral_div, integral_add hIN hIG, hNMean, hGMean, ← two_mul, mul_div_cancel_left₀ _ (by norm_num)] at hNoiseMean
  let XDot (z : (Fin M × Fin K) × V n) := dot (signal z.1) z.2
  have hXDot : Measurable XDot := measurable_dot.comp ((hSignal.comp measurable_fst).prodMk measurable_snd)
  have hSignalSq : Integrable (fun z : (Fin M × Fin K) × V n => nsq (signal z.1)) (ρ.prod (gam n 1)) := by
    refine (integrable_const ((Real.sqrt S) ^ 2 * (n : ℝ))).mono'
      (measurable_nsq.comp (hSignal.comp measurable_fst)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    simp only [signal, nsq_smul]
    exact mul_le_mul_of_nonneg_left (c.hpow _) (sq_nonneg _)
  have hCross : Integrable XDot (ρ.prod (gam n 1)) :=
    ((hSignalSq.add (integrable_nsq_gam_one.comp_snd ρ)).div_const 2).mono'
      hXDot.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_dot_le _ _)
  have hCrossInt : Integrable XDot (ν.map T) := by rwa [hTMap]
  have hCrossPull : Integrable (fun p => XDot (T p)) ν := hCrossInt.comp_measurable hT
  have hCrossMean : ∫ p, XDot (T p) ∂ν = 0 := by
    rw [← integral_map hT.aemeasurable hXDot.aestronglyMeasurable, hTMap, integral_prod _ hCross]
    simp [XDot, integral_dot_const_gam_one]
  have hSplit (p : ((Fin M × Fin K) × V n) × V n) :
      dot p.1.2 p.2 = dot (N p) p.2 + XDot (T p) := by
    have h : N p + signal p.1.1 = p.1.2 := by simp [N, noise]
    simpa only [XDot, T, dot_add_left] using (congrArg (dot · p.2) h).symm
  have hMean : ∫ p, dot p.1.2 p.2 ∂ν ≤ (n : ℝ) := by
    simp_rw [hSplit]
    rw [integral_add hDot hCrossPull, hCrossMean, add_zero]
    exact hNoiseMean
  change (1 / (n : ℝ)) * (∫ p, dot p.1.2 p.2 ∂ν) ≤ 1
  calc
    _ ≤ (1 / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hMean (by positivity)
    _ ≤ 1 := by
      rw [one_div, inv_mul_eq_div]
      exact div_self_le_one _

/-- All attainable correlations are bounded above by one. -/
theorem relayGaussianCorrelations_bddAbove [NeZero M] [NeZero K] (S : ℝ) :
    BddAbove (c.relayGaussianCorrelations S) :=
  ⟨1, fun _ hr => c.relayGaussianCorrelations_le_one S hr⟩

/-- The squared supremum of attainable Gaussian couplings in the pinning argument. -/
noncomputable def relayGaussianCorrelationSq [NeZero M] (S : ℝ) : ℝ :=
  sSup (c.relayGaussianCorrelations S) ^ 2

/-- The lower bound `d ≤ k` in Lemma 3 for the operational relay partition. -/
theorem relayGaussianCorrelationSq_ge [NeZero M] [NeZero K] (hCT : ConditionalGaussianT2)
    (hn : 0 < n) (S : ℝ) :
    Real.exp (-2 * (condEnt (codeLaw n M) (c.J S) (fun p => p.1) / (n : ℝ))) ≤
      c.relayGaussianCorrelationSq S := by
  obtain ⟨r, hr, hlo⟩ := c.exists_relayGaussianCorrelation hCT hn S
  have hsup := le_trans hlo (le_csSup (c.relayGaussianCorrelations_bddAbove S) hr)
  calc
    _ = Real.exp (-(condEnt (codeLaw n M) (c.J S) (fun p => p.1) / (n : ℝ))) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hsup 2

/-- The upper bound `k ≤ 1` in Lemma 3 for the operational relay partition. -/
theorem relayGaussianCorrelationSq_le_one [NeZero M] [NeZero K] (hCT : ConditionalGaussianT2)
    (hn : 0 < n) (S : ℝ) : c.relayGaussianCorrelationSq S ≤ 1 := by
  obtain ⟨r, hr, hlo⟩ := c.exists_relayGaussianCorrelation hCT hn S
  have hUpper := csSup_le ⟨r, hr⟩ fun _ hr' => c.relayGaussianCorrelations_le_one S hr'
  have hLower : 0 ≤ sSup (c.relayGaussianCorrelations S) :=
    (Real.exp_pos _).le.trans (hlo.trans (le_csSup (c.relayGaussianCorrelations_bddAbove S) hr))
  calc
    _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hLower hUpper 2
    _ = 1 := by norm_num

/-- The Gaussian probe of the relay output, using the second independent noise in the
canonical product space. -/
noncomputable def relayProbe (S t : ℝ) (p : Fin M × V n × V n) : V n :=
  Real.sqrt t • c.Z S p + p.2.2

/-- The per-coordinate minimum squared estimation error over finite-risk estimators given
the codeword, relay index, and Gaussian probe. -/
noncomputable def relayProbeMMSE [NeZero M] (S t : ℝ) : ℝ :=
  (1 / (n : ℝ)) * sInf {e : ℝ | ∃ est : (V n × Fin K) × V n → V n, Measurable est ∧
    Integrable (fun p => nsq (c.Z S p - est ((c.x p.1, c.J S p), c.relayProbe S t p))) (codeLaw n M) ∧
    e = ∫ p, nsq (c.Z S p - est ((c.x p.1, c.J S p), c.relayProbe S t p)) ∂(codeLaw n M)}

/-- The MMSE bound in Lemma 5(i), obtained by a linear estimator after subtracting the
known codeword from the probe. -/
theorem relayProbeMMSE_le [NeZero M] (hn : 0 < n) (S : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    c.relayProbeMMSE S t ≤ 1 / (1 + t) := by
  let k := Real.sqrt t / (1 + t)
  let a := 1 - k * Real.sqrt t
  let est (p : (V n × Fin K) × V n) :=
    Real.sqrt S • p.1.1 + k • (p.2 - Real.sqrt t • (Real.sqrt S • p.1.1))
  have hest : Measurable est := by dsimp [est]; fun_prop
  have hbound : BddBelow {e : ℝ | ∃ est : (V n × Fin K) × V n → V n, Measurable est ∧
      Integrable (fun p => nsq (c.Z S p - est ((c.x p.1, c.J S p), c.relayProbe S t p))) (codeLaw n M) ∧
      e = ∫ p, nsq (c.Z S p - est ((c.x p.1, c.J S p), c.relayProbe S t p)) ∂(codeLaw n M)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨est', _, _, rfl⟩
    exact integral_nonneg fun _ => nsq_nonneg _
  let err (p : V n × V n) := nsq (a • p.1 - k • p.2)
  have herr : Measurable err := by dsimp [err]; fun_prop
  have hproj : MeasurePreserving Prod.snd (codeLaw n M) ((gam n 1).prod (gam n 1)) :=
    measurePreserving_snd (μ := unif (Fin M))
  have hlin (p : Fin M × V n × V n) :
      nsq (c.Z S p - est ((c.x p.1, c.J S p), c.relayProbe S t p)) = err p.2 := by
    unfold err
    congr 1
    ext i
    simp [RelayCode.Z, est, relayProbe, a, smul_eq_mul]
    ring
  have hexp (p : V n × V n) :
      err p = a ^ 2 * nsq p.1 - (2 * a * k) * dot p.1 p.2 + k ^ 2 * nsq p.2 := by
    unfold err
    rw [nsq_sub, nsq_smul, nsq_smul, dot_smul_left, dot_smul_right]
    ring
  let ν := gam n 1
  have hleft : Integrable (fun p : V n × V n => nsq p.1) (ν.prod ν) :=
    integrable_nsq_gam_one.comp_fst ν
  have hright : Integrable (fun p : V n × V n => nsq p.2) (ν.prod ν) :=
    integrable_nsq_gam_one.comp_snd ν
  have hdot : Integrable (fun p : V n × V n => dot p.1 p.2) (ν.prod ν) := by
    refine ((hleft.add hright).div_const 2).mono' measurable_dot.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    exact abs_dot_le p.1 p.2
  have hErr : Integrable err (ν.prod ν) := by
    refine (((hleft.const_mul (a ^ 2)).sub (hdot.const_mul (2 * a * k))).add
      (hright.const_mul (k ^ 2))).congr (ae_of_all _ fun p => (hexp p).symm)
  have hRisk : Integrable (fun p => nsq (c.Z S p - est ((c.x p.1, c.J S p), c.relayProbe S t p)))
      (codeLaw n M) :=
    (hproj.integrable_comp_of_integrable hErr).congr (ae_of_all _ fun p => (hlin p).symm)
  have hle := csInf_le hbound ⟨est, hest, hRisk, rfl⟩
  simp_rw [hlin] at hle
  rw [← integral_map hproj.measurable.aemeasurable herr.aestronglyMeasurable, hproj.map_eq] at hle
  have hi_left : ∫ p : V n × V n, nsq p.1 ∂(ν.prod ν) = n := by
    rw [integral_prod _ hleft]
    simp [ν, integral_nsq_gam_one]
  have hi_right : ∫ p : V n × V n, nsq p.2 ∂(ν.prod ν) = n := by
    rw [integral_prod _ hright]
    simp [ν, integral_nsq_gam_one]
  have hi_dot : ∫ p : V n × V n, dot p.1 p.2 ∂(ν.prod ν) = 0 := by
    rw [integral_prod _ hdot]
    simp [ν, integral_dot_const_gam_one]
  have hi_err : ∫ p, err p ∂(ν.prod ν) = (n : ℝ) / (1 + t) := by
    let left (p : V n × V n) := a ^ 2 * nsq p.1
    let cross (p : V n × V n) := (2 * a * k) * dot p.1 p.2
    let right (p : V n × V n) := k ^ 2 * nsq p.2
    have hL : Integrable left (ν.prod ν) := hleft.const_mul (a ^ 2)
    have hC : Integrable cross (ν.prod ν) := hdot.const_mul (2 * a * k)
    have hR : Integrable right (ν.prod ν) := hright.const_mul (k ^ 2)
    rw [integral_congr_ae (ae_of_all _ hexp)]
    change ∫ p, (left - cross) p + right p ∂(ν.prod ν) = _
    rw [integral_add (hL.sub hC) hR]
    change (∫ p, left p - cross p ∂(ν.prod ν)) + (∫ p, right p ∂(ν.prod ν)) = _
    rw [integral_sub hL hC]
    dsimp [left, cross, right]
    rw [integral_const_mul,
      integral_const_mul, integral_const_mul, hi_left, hi_right, hi_dot]
    have ht' : 0 < 1 + t := by linarith
    have ha : a = 1 / (1 + t) := by
      dsimp [a, k]
      rw [div_mul_eq_mul_div, Real.mul_self_sqrt ht]
      field_simp [ht'.ne']
      ring
    have hk : k ^ 2 = t / (1 + t) ^ 2 := by dsimp [k]; rw [div_pow, Real.sq_sqrt ht]
    rw [ha, hk]
    field_simp [ht'.ne']
    ring
  rw [hi_err] at hle
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold relayProbeMMSE
  exact (mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hn'.le)).trans_eq (by
    field_simp [hn'.ne'])

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
