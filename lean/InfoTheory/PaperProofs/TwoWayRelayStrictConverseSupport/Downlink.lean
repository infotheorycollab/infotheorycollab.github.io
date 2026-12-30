import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Swap

/-! The two downlink cuts: `x ≥ 0` and the relay noise is nearly invisible at the terminals. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace Sys

variable {ι κ : Type*} {n : ℕ}

/-- Density of the downlink outputs given the messages, `∫ G(s_m(d)+z, d) dγ(z)`. -/
noncomputable def PD (S : Sys ι κ n) (m : ι × κ) (d : V n × V n) : ℝ :=
  ∫ z, S.G (S.s m d + z) d ∂(gam n 1)

lemma G_le (S : Sys ι κ n) (y d) : S.G y d ≤ Real.exp (-lz n 1) * Real.exp (-lz n 1) :=
  mul_le_mul (gd_le one_pos _) (gd_le one_pos _) (gd_nonneg one_pos _) (Real.exp_pos _).le

@[fun_prop] lemma measurable_Gs (S : Sys ι κ n) (m : ι × κ) :
    Measurable fun p : (V n × V n) × V n => S.G (S.s m p.1 + p.2) p.1 := by
  have h3 : Measurable fun p : (V n × V n) × V n => S.s m p.1 := (S.measurable_s m).comp measurable_fst
  have h4 : Measurable fun p : (V n × V n) × V n => S.s m p.1 + p.2 := h3.fun_add measurable_snd
  have h5 : Measurable fun p : (V n × V n) × V n => (S.s m p.1 + p.2, p.1) := h4.prodMk measurable_fst
  exact Measurable.comp (g := fun p : V n × V n × V n => S.G p.1 p.2)
    (f := fun p : (V n × V n) × V n => (S.s m p.1 + p.2, p.1)) S.measurable_G h5

lemma integrable_Gs (S : Sys ι κ n) (m : ι × κ) (d : V n × V n) :
    Integrable (fun z => S.G (S.s m d + z) d) (gam n 1) := by
  refine (integrable_const (Real.exp (-lz n 1) * Real.exp (-lz n 1))).mono'
    ((S.measurable_Gs m).comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (S.G_pos _ _)]
  exact S.G_le _ _

lemma ofReal_PD (S : Sys ι κ n) (m : ι × κ) (d : V n × V n) :
    ENNReal.ofReal (S.PD m d) = ∫⁻ z, ENNReal.ofReal (S.G (S.s m d + z) d) ∂(gam n 1) :=
  ofReal_integral_eq_lintegral_ofReal (S.integrable_Gs m d) (ae_of_all _ fun _ => (S.G_pos _ _).le)

lemma PD_pos (S : Sys ι κ n) (m : ι × κ) (d : V n × V n) : 0 < S.PD m d := by
  unfold PD
  rw [integral_pos_iff_support_of_nonneg (fun z => (S.G_pos _ _).le) (S.integrable_Gs m d)]
  have : Function.support (fun z => S.G (S.s m d + z) d) = Set.univ := by
    ext z; simp [(S.G_pos _ _).ne']
  rw [this]; simp

lemma PD_le (S : Sys ι κ n) (m : ι × κ) (d : V n × V n) :
    S.PD m d ≤ Real.exp (-lz n 1) * Real.exp (-lz n 1) := by
  have h := integral_mono (S.integrable_Gs m d)
    (integrable_const (Real.exp (-lz n 1) * Real.exp (-lz n 1))) fun z => S.G_le _ _
  simpa [PD] using h

@[fun_prop] lemma measurable_PD (S : Sys ι κ n) (m : ι × κ) : Measurable (S.PD m) := by
  have h : S.PD m = fun d => (∫⁻ z, ENNReal.ofReal (S.G (S.s m d + z) d) ∂(gam n 1)).toReal := by
    funext d; rw [← ofReal_PD, ENNReal.toReal_ofReal (S.PD_pos m d).le]
  rw [h]
  exact (Measurable.lintegral_prod_right' (S.measurable_Gs m).ennreal_ofReal).ennreal_toReal

/-- Integration of the transcript density in the coordinates (uplink noise, downlink outputs). -/
lemma lintegral_F (S : Sys ι κ n) (m : ι × κ) {h : V n → V n × V n → ℝ≥0∞}
    (hh : Measurable fun p : (V n × V n) × V n => h p.2 p.1) :
    ∫⁻ o : Tr n, h (o.1 - S.s m o.2) o.2 * ENNReal.ofReal (S.F m o) =
      ∫⁻ d : V n × V n, ∫⁻ z, h z d * ENNReal.ofReal (S.G (S.s m d + z) d) ∂(gam n 1) := by
  have hs := S.measurable_s m
  have hF := S.measurable_F m
  have hm : Measurable fun o : Tr n => h (o.1 - S.s m o.2) o.2 * ENNReal.ofReal (S.F m o) := by
    have k1 : Measurable fun o : Tr n => S.s m o.2 := hs.comp measurable_snd
    have k2 : Measurable fun o : Tr n => o.1 - S.s m o.2 := measurable_fst.fun_sub k1
    have k3 : Measurable fun o : Tr n => (o.2, o.1 - S.s m o.2) := measurable_snd.prodMk k2
    have k4 : Measurable fun o : Tr n => h (o.1 - S.s m o.2) o.2 :=
      Measurable.comp (g := fun p : (V n × V n) × V n => h p.2 p.1)
        (f := fun o : Tr n => (o.2, o.1 - S.s m o.2)) hh k3
    exact k4.fun_mul hF.ennreal_ofReal
  change ∫⁻ o : V n × (V n × V n), _ ∂(volume.prod volume) = _
  rw [lintegral_prod_symm _ hm.aemeasurable]
  refine lintegral_congr fun d => ?_
  have hz : Measurable fun y : V n => h (y - S.s m d) d * ENNReal.ofReal (S.G y d) := by
    have k3 : Measurable fun y : V n => (d, y - S.s m d) :=
      measurable_const.prodMk (measurable_id.sub_const _)
    have h1 : Measurable fun y : V n => h (y - S.s m d) d :=
      Measurable.comp (g := fun p : (V n × V n) × V n => h p.2 p.1)
        (f := fun y : V n => (d, y - S.s m d)) hh k3
    have k4 : Measurable fun y : V n => (y, d) := measurable_id.prodMk measurable_const
    have h2 : Measurable fun y : V n => S.G y d :=
      Measurable.comp (g := fun p : V n × V n × V n => S.G p.1 p.2) (f := fun y : V n => (y, d))
        S.measurable_G k4
    exact h1.fun_mul h2.ennreal_ofReal
  have h2 := lintegral_gam_shift one_pos hz (S.s m d)
  simp only [add_sub_cancel_left] at h2
  rw [h2]
  refine lintegral_congr fun y => ?_
  simp only [F]
  rw [ENNReal.ofReal_mul (gd_nonneg one_pos _)]; ring

lemma lintegral_F_D (S : Sys ι κ n) (m : ι × κ) {h : V n × V n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ o : Tr n, h o.2 * ENNReal.ofReal (S.F m o) = ∫⁻ d, h d * ENNReal.ofReal (S.PD m d) := by
  have hh' : Measurable fun p : (V n × V n) × V n => h p.1 := hh.comp measurable_fst
  rw [S.lintegral_F m (h := fun _ d => h d) hh']
  refine lintegral_congr fun d => ?_
  have hz : Measurable fun z : V n => ENNReal.ofReal (S.G (S.s m d + z) d) :=
    (Measurable.comp (g := fun p : (V n × V n) × V n => S.G (S.s m p.1 + p.2) p.1)
      (f := fun z : V n => (d, z)) (S.measurable_Gs m) measurable_prodMk_left).ennreal_ofReal
  rw [lintegral_const_mul _ hz, ofReal_PD]

/-! ### The law of one downlink output -/

/-- Law of `Y_A` given the messages. -/
noncomputable def LA (S : Sys ι κ n) (m : ι × κ) : Measure (V n) :=
  ((volume : Measure (Tr n)).withDensity fun o => ENNReal.ofReal (S.F m o)).map fun o => o.2.1

lemma lintegral_LA (S : Sys ι κ n) (m : ι × κ) {h : V n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂(S.LA m) = ∫⁻ o : Tr n, h o.2.1 * ENNReal.ofReal (S.F m o) := by
  unfold LA
  rw [lintegral_map hh (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (by fun_prop)]
  exact lintegral_congr fun o => mul_comm _ _

lemma lintegral_F_one (S : Sys ι κ n) (m : ι × κ) : ∫⁻ o, ENNReal.ofReal (S.F m o) = 1 := by
  have := (S.drift m).lintegral_dens one_pos one_pos one_pos
  simpa only [dens_drift] using this

instance (S : Sys ι κ n) (m : ι × κ) : IsProbabilityMeasure (S.LA m) := ⟨by
  rw [← lintegral_one, S.lintegral_LA m measurable_const]
  simpa using S.lintegral_F_one m⟩

instance hasLeb (S : Sys ι κ n) (m : ι × κ) (b : ℝ) :
    (S.LA m).HaveLebesgueDecomposition (gam n b) := by
  haveI h1 : IsProbabilityMeasure (S.LA m) := inferInstance
  haveI h2 : IsProbabilityMeasure (gam n b) := inferInstance
  exact Measure.haveLebesgueDecomposition_of_sigmaFinite (S.LA m) (gam n b)

/-- The network in which terminal `A` receives pure noise. -/
def cutDrift (S : Sys ι κ n) (m : ι × κ) : Drift n where
  R o := S.s m o.2
  A _ := 0
  B o := S.xR o.1
  mR := (S.measurable_s m).comp measurable_snd
  mA := measurable_const
  mB := S.mR.comp measurable_fst
  cR i o o' h := by
    simp only [s, Pi.add_apply, S.cA m.1 i o.2 o'.2 fun t ht => (h t ht).2,
      S.cB m.2 i o.2 o'.2 fun t ht => (h t ht).2]
  cA _ _ _ _ := rfl
  cB i o o' h := S.cR i _ _ fun t ht => (h t ht).1

lemma dens_cutDrift (S : Sys ι κ n) (m : ι × κ) (b : ℝ) (o : Tr n) :
    (S.cutDrift m).dens 1 b 1 o =
      gd 1 (o.1 - S.s m o.2) * gd b o.2.1 * gd 1 (o.2.2 - S.xR o.1) := by
  simp [Drift.dens, cutDrift]

lemma LA_ac (S : Sys ι κ n) (m : ι × κ) {b : ℝ} (hb : 0 < b) : S.LA m ≪ gam n b := by
  have h1 : gam n b = ((volume : Measure (Tr n)).withDensity
      fun o => ENNReal.ofReal ((S.cutDrift m).dens 1 b 1 o)).map fun o => o.2.1 := by
    refine Measure.ext_of_lintegral _ fun h hh => ?_
    have hd := (S.cutDrift m).measurable_dens 1 b 1
    rw [lintegral_map hh (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (by fun_prop), ← (S.cutDrift m).lintegral_dens_of_A_zero one_pos hb one_pos (fun _ => rfl) hh]
    exact lintegral_congr fun o => mul_comm _ _
  rw [h1]
  have hd := (S.cutDrift m).measurable_dens 1 b 1
  refine Measure.AbsolutelyContinuous.map ?_ (by fun_prop)
  refine (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun o => ?_))
  rw [dens_cutDrift]
  exact (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos (gd_pos one_pos _) (gd_pos hb _))
    (gd_pos one_pos _))).ne'

/-- Relative density of `Y_A` given the messages with respect to `N(0, b I)`. -/
noncomputable def rA (S : Sys ι κ n) (b : ℝ) (m : ι × κ) (y : V n) : ℝ≥0∞ :=
  (S.LA m).rnDeriv (gam n b) y

@[fun_prop] lemma measurable_rA (S : Sys ι κ n) (b m) : Measurable (S.rA b m) :=
  Measure.measurable_rnDeriv _ _

lemma lintegral_rA (S : Sys ι κ n) {b : ℝ} (hb : 0 < b) (m) :
    ∫⁻ y, S.rA b m y ∂(gam n b) = 1 := by
  unfold rA
  rw [Measure.lintegral_rnDeriv (S.LA_ac m hb), measure_univ]

lemma lintegral_div_rA (S : Sys ι κ n) {b : ℝ} (hb : 0 < b) (m) {h : V n → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y, h y * (S.rA b m y)⁻¹ ∂(S.LA m) ≤ ∫⁻ y, h y ∂(gam n b) := by
  have hm := S.measurable_rA b m
  have h1 : S.LA m = (gam n b).withDensity (S.rA b m) :=
    (Measure.withDensity_rnDeriv_eq _ _ (S.LA_ac m hb)).symm
  conv_lhs => rw [h1]
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  refine lintegral_mono fun y => ?_
  try simp only [Pi.mul_apply]
  calc S.rA b m y * (h y * (S.rA b m y)⁻¹) = h y * (S.rA b m y * (S.rA b m y)⁻¹) := by ring
    _ ≤ h y * 1 := by gcongr; exact ENNReal.mul_inv_le_one _
    _ = h y := mul_one _

variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

lemma rA_pos_ae (S : Sys ι κ n) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ω ∂S.P, 0 < (S.rA b ω.1 ω.2.1.2.1).toReal := by
  have hz : ∀ m, ∀ᵐ y ∂(S.LA m), 0 < (S.rA b m y).toReal := fun m => by
    filter_upwards [Measure.rnDeriv_pos (S.LA_ac m hb),
      (S.LA_ac m hb).ae_le (Measure.rnDeriv_lt_top (S.LA m) (gam n b))] with y h1 h2
      using ENNReal.toReal_pos h1.ne' h2.ne
  have hms : ∀ m, MeasurableSet {y | ¬ 0 < (S.rA b m y).toReal} := fun m => by
    have h1 : MeasurableSet {y | 0 < (S.rA b m y).toReal} :=
      measurableSet_lt measurable_const (S.measurable_rA b m).ennreal_toReal
    exact h1.compl
  let I : ι × κ → Tr n → ℝ≥0∞ := fun m o =>
    Set.indicator {y | ¬ 0 < (S.rA b m y).toReal} (fun _ => 1) o.2.1
  have hI : ∀ m, Measurable (I m) := fun m =>
    (measurable_const.indicator (hms m)).comp (by fun_prop)
  have h := S.lintegral_P' hI
  have h0 : ∀ m, ∫⁻ o, I m o * ENNReal.ofReal (S.F m o) = 0 := by
    intro m
    rw [← S.lintegral_LA m (h := Set.indicator {y | ¬ 0 < (S.rA b m y).toReal} fun _ => 1)
      (measurable_const.indicator (hms m)), lintegral_indicator (hms m)]
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hz m
  simp only [h0, mul_zero, Finset.sum_const_zero] at h
  rw [lintegral_eq_zero_iff (measurable_msg hI (by fun_prop))] at h
  filter_upwards [h] with ω hω
  by_contra hc
  simp [I, Set.indicator, hc] at hω

/-- `E log (dP_{Y_A|M}/dN(0,b))`. -/
noncomputable def lA (S : Sys ι κ n) (b : ℝ) : ℝ :=
  ∫ ω, Real.log (S.rA b ω.1 ω.2.1.2.1).toReal ∂S.P

/-- **Downlink cut.** `I(M_B;Y_A|M_A) ≤ E log (dP_{Y_A|M}/dN(0,bI)) ≤ n C(S)`. -/
theorem downlink_cut (S : Sys ι κ n) {s : ℝ} (h : S.Pow s) :
    Integrable (fun ω => Real.log (S.rA (1 + s) ω.1 ω.2.1.2.1).toReal) S.P ∧
      S.IB ≤ S.lA (1 + s) ∧ S.lA (1 + s) ≤ n * Cap s := by
  have hs := h.pos
  have hb : 0 < 1 + s := by linarith
  set b := 1 + s with hbd
  have hpos := S.rA_pos_ae hb
  have hrm : ∀ m, Measurable fun o : Tr n => (S.rA b m o.2.1).toReal := fun m => by
    have := S.measurable_rA b m; fun_prop
  have hLm : Measurable fun ω : Om ι κ n => (S.rA b ω.1 ω.2.1.2.1).toReal :=
    measurable_msg hrm (g := fun ω => ω.2.1) (by fun_prop)
  -- first test: against the network without the link to `A`
  let X3 : ι × κ → Tr n → ℝ := fun m o =>
    (S.rA b m o.2.1).toReal * (gd b o.2.1 / gd 1 (o.2.1 - S.xR o.1))
  have hX3m : ∀ m, Measurable (X3 m) := fun m => by have := hrm m; have := S.mR; fun_prop
  have hX3p : ∀ᵐ ω ∂S.P, 0 < X3 ω.1 ω.2.1 := by
    filter_upwards [hpos] with ω h1 using mul_pos h1 (div_pos (gd_pos hb _) (gd_pos one_pos _))
  have hX30 : ∀ m o, 0 ≤ X3 m o := fun m o =>
    mul_nonneg ENNReal.toReal_nonneg (div_pos (gd_pos hb _) (gd_pos one_pos _)).le
  have hX3i : ∫⁻ ω, ENNReal.ofReal (X3 ω.1 ω.2.1) ∂S.P ≤ 1 := by
    rw [S.lintegral_P' (h := fun m o => ENNReal.ofReal (X3 m o)) fun m => (hX3m m).ennreal_ofReal]
    refine le_trans (Finset.sum_le_sum fun m _ => mul_le_mul_right (a := wt ι κ)
      (c := (1 : ℝ≥0∞)) ?_) (by simpa using (sum_wt (ι := ι) (κ := κ)).le)
    rw [← S.lintegral_rA hb m, ← (S.cutDrift m).lintegral_dens_of_A_zero one_pos hb one_pos
      (fun _ => rfl) (S.measurable_rA b m)]
    refine lintegral_mono fun o => ?_
    rw [← ENNReal.ofReal_mul (hX30 m o)]
    have e : X3 m o * S.F m o = (S.rA b m o.2.1).toReal * (S.cutDrift m).dens 1 b 1 o := by
      rw [dens_cutDrift]
      simp only [X3, F, G]
      field_simp [(gd_pos one_pos (o.2.1 - S.xR o.1)).ne']
    rw [e, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    gcongr
    exact ENNReal.ofReal_toReal_le
  have hX3I : Integrable (fun ω : Om ι κ n => X3 ω.1 ω.2.1) S.P :=
    integrable_of_lintegral_ofReal_le_one (measurable_msg hX3m (by fun_prop)).aestronglyMeasurable
      (hX3p.mono fun _ h => h.le) hX3i
  obtain ⟨iY, eY⟩ := S.energy_YA h.iR
  obtain ⟨iZ, eZ⟩ := S.energy_ZA
  obtain ⟨j1, f1⟩ := S.log_gd_int hb iY
  obtain ⟨j2, f2⟩ := S.log_gd_int one_pos iZ
  -- second test: the posterior of `M_B`
  have hU : Measurable fun ω : Om ι κ n => ω.1.2 := by fun_prop
  have hO : Measurable fun ω : Om ι κ n => (ω.1.1, ω.2.1.2.1) := by fun_prop
  have hR := isPost_post (μ := S.P) hU hO
  set R := post S.P (fun ω : Om ι κ n => ω.1.2) (fun ω => (ω.1.1, ω.2.1.2.1)) with hRd
  have hN : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  let X1 : ι × κ → Tr n → ℝ := fun m o =>
    R m.2 (m.1, o.2.1) * Fintype.card κ * ((S.rA b m o.2.1).toReal)⁻¹
  have hRm : ∀ m : ι × κ, Measurable fun y => R m.2 (m.1, y) := fun m =>
    (hR.meas m.2).comp measurable_prodMk_left
  have hRo : ∀ m : ι × κ, Measurable fun o : Tr n => R m.2 (m.1, o.2.1) := fun m =>
    (hRm m).comp (measurable_fst.comp measurable_snd)
  have hX1m : ∀ m, Measurable (X1 m) := fun m => ((hRo m).mul_const _).fun_mul (hrm m).fun_inv
  have hX1p : ∀ᵐ ω ∂S.P, 0 < X1 ω.1 ω.2.1 := by
    filter_upwards [hpos, hR.pos_ae hU hO] with ω h1 h2
      using mul_pos (mul_pos h2 hN) (inv_pos.mpr h1)
  have hX1i : ∫⁻ ω, ENNReal.ofReal (X1 ω.1 ω.2.1) ∂S.P ≤ 1 := by
    rw [S.lintegral_P' (h := fun m o => ENNReal.ofReal (X1 m o)) fun m => (hX1m m).ennreal_ofReal]
    have h1 : ∀ m : ι × κ, ∫⁻ o, ENNReal.ofReal (X1 m o) * ENNReal.ofReal (S.F m o) ≤
        ∫⁻ y, ENNReal.ofReal (R m.2 (m.1, y)) * Fintype.card κ ∂(gam n b) := by
      intro m
      have hRm' := hRm m
      refine le_trans ?_ (S.lintegral_div_rA hb m (h := fun y =>
        ENNReal.ofReal (R m.2 (m.1, y)) * Fintype.card κ) (hRm'.ennreal_ofReal.mul_const _))
      rw [S.lintegral_LA m ((hRm'.ennreal_ofReal.mul_const _).fun_mul (S.measurable_rA b m).fun_inv)]
      refine lintegral_mono fun o => ?_
      gcongr
      simp only [X1]
      rw [ENNReal.ofReal_mul (mul_nonneg (hR.nonneg _ _) hN.le), ENNReal.ofReal_mul (hR.nonneg _ _),
        ENNReal.ofReal_natCast, ← ENNReal.toReal_inv]
      gcongr
      exact ENNReal.ofReal_toReal_le
    refine le_trans (Finset.sum_le_sum fun m _ => mul_le_mul_right (a := wt ι κ) (h1 m)) ?_
    rw [Fintype.sum_prod_type]
    have hwt : wt ι κ = (Fintype.card ι : ℝ≥0∞)⁻¹ * (Fintype.card κ : ℝ≥0∞)⁻¹ := by
      rw [wt, Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    have h2 : ∀ a : ι, ∑ b' : κ, wt ι κ *
        ∫⁻ y, ENNReal.ofReal (R b' (a, y)) * Fintype.card κ ∂(gam n b) =
        (Fintype.card ι : ℝ≥0∞)⁻¹ := by
      intro a
      have hRa : ∀ b', Measurable fun y => R b' (a, y) := fun b' => hRm (a, b')
      rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun b' _ =>
        (hRa b').ennreal_ofReal.mul_const _]
      have h3 : ∀ y, ∑ b', ENNReal.ofReal (R b' (a, y)) * (Fintype.card κ : ℝ≥0∞) =
          Fintype.card κ := fun y => by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun b' _ => hR.nonneg _ _, hR.sum_one,
          ENNReal.ofReal_one, one_mul]
      simp only [h3, lintegral_const, measure_univ, mul_one]
      rw [hwt, mul_assoc, ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), mul_one]
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)).le
  have hX1I : Integrable (fun ω : Om ι κ n => X1 ω.1 ω.2.1) S.P :=
    integrable_of_lintegral_ofReal_le_one (measurable_msg hX1m (by fun_prop)).aestronglyMeasurable
      (hX1p.mono fun _ h => h.le) hX1i
  have hRi := hR.integrable_log hU hO
  -- pointwise expansions
  have hlog3 : ∀ᵐ ω ∂S.P, Real.log (X3 ω.1 ω.2.1) = Real.log (S.rA b ω.1 ω.2.1.2.1).toReal +
      (Real.log (gd b ω.2.1.2.1) - Real.log (gd 1 (S.ZA ω))) := by
    filter_upwards [hpos] with ω h1
    simp only [X3]
    rw [Real.log_mul h1.ne' (div_pos (gd_pos hb _) (gd_pos one_pos _)).ne',
      Real.log_div (gd_pos hb _).ne' (gd_pos one_pos _).ne']
    rfl
  have hlog1 : ∀ᵐ ω ∂S.P, Real.log (X1 ω.1 ω.2.1) = Real.log (R ω.1.2 (ω.1.1, ω.2.1.2.1)) +
      Real.log (Fintype.card κ) - Real.log (S.rA b ω.1 ω.2.1.2.1).toReal := by
    filter_upwards [hpos, hR.pos_ae hU hO] with ω h1 h2
    simp only [X1]
    rw [Real.log_mul (mul_pos h2 hN).ne' (inv_pos.mpr h1).ne', Real.log_mul h2.ne' hN.ne',
      Real.log_inv]
    ring
  have hL : Integrable (fun ω => Real.log (S.rA b ω.1 ω.2.1.2.1).toReal) S.P := by
    refine integrable_of_between hLm.log.aestronglyMeasurable
      (l := fun ω => Real.log (R ω.1.2 (ω.1.1, ω.2.1.2.1)) + Real.log (Fintype.card κ) -
        (X1 ω.1 ω.2.1 - 1))
      (u := fun ω => X3 ω.1 ω.2.1 - 1 - (Real.log (gd b ω.2.1.2.1) - Real.log (gd 1 (S.ZA ω))))
      ((hRi.fun_add (integrable_const _)).fun_sub (hX1I.fun_sub (integrable_const _)))
      ((hX3I.fun_sub (integrable_const _)).fun_sub (j1.fun_sub j2)) ?_ ?_
    · filter_upwards [hlog1, hX1p] with ω h1 h2
      have := Real.log_le_sub_one_of_pos h2
      linarith
    · filter_upwards [hlog3, hX3p] with ω h1 h2
      have := Real.log_le_sub_one_of_pos h2
      linarith
  refine ⟨hL, ?_, ?_⟩
  · have k1 := integral_log_nonpos (μ := S.P) (X := fun ω => X1 ω.1 ω.2.1)
      (measurable_msg hX1m (by fun_prop)).aestronglyMeasurable hX1p hX1i
    rw [integral_congr_ae hlog1, integral_sub (hRi.fun_add (integrable_const _)) hL,
      integral_add hRi (integrable_const _)] at k1
    simp only [integral_const, probReal_univ, one_smul] at k1
    have h5 : condEnt S.P (fun ω : Om ι κ n => ω.1.2) (fun ω => (ω.1.1, ω.2.1.2.1)) =
      -∫ ω : Om ι κ n, Real.log (R ω.1.2 (ω.1.1, ω.2.1.2.1)) ∂S.P := rfl
    unfold IB lA
    rw [h5]; linarith
  · have k3 := integral_log_nonpos (μ := S.P) (X := fun ω => X3 ω.1 ω.2.1)
      (measurable_msg hX3m (by fun_prop)).aestronglyMeasurable hX3p hX3i
    rw [integral_congr_ae hlog3, integral_add hL (j1.fun_sub j2), integral_sub j1 j2, f1, f2, eZ,
      eY] at k3
    have h4 := lz_sub n hb
    have h6 : (∫ ω : Om ι κ n, nsq (S.xR ω.2.1.1) ∂S.P + n) / (2 * b) ≤ n / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := h.eR
      nlinarith
    unfold lA Cap
    linarith

/-- The information `I(Z; D | M)` that the downlink outputs carry about the relay noise. -/
noncomputable def leak (S : Sys ι κ n) : ℝ :=
  ∫ ω : Om ι κ n, (Real.log (S.G ω.2.1.1 ω.2.1.2) - Real.log (S.PD ω.1 ω.2.1.2)) ∂S.P

lemma log_G_int (S : Sys ι κ n) :
    Integrable (fun ω : Om ι κ n => Real.log (S.G ω.2.1.1 ω.2.1.2)) S.P ∧
      ∫ ω : Om ι κ n, Real.log (S.G ω.2.1.1 ω.2.1.2) ∂S.P = -2 * lz n 1 - n := by
  obtain ⟨iA, eA⟩ := S.energy_ZA
  obtain ⟨iB, eB⟩ := S.energy_ZB
  obtain ⟨j1, f1⟩ := S.log_gd_int one_pos iA
  obtain ⟨j2, f2⟩ := S.log_gd_int one_pos iB
  have h : ∀ ω : Om ι κ n, Real.log (S.G ω.2.1.1 ω.2.1.2) =
      Real.log (gd 1 (S.ZA ω)) + Real.log (gd 1 (S.ZB ω)) := fun ω =>
    Real.log_mul (gd_pos one_pos _).ne' (gd_pos one_pos _).ne'
  simp only [h]
  refine ⟨j1.fun_add j2, ?_⟩
  rw [integral_add j1 j2, f1, f2, eA, eB]; ring

/-- **Lemma 1(1).** `I(Z;D|M) ≤ 2 n C(S) - I(M_A;Y_B|M_B) - I(M_B;Y_A|M_A)`. -/
theorem leak_le (S : Sys ι κ n) {s : ℝ} (h : S.Pow s) :
    Integrable (fun ω : Om ι κ n => Real.log (S.PD ω.1 ω.2.1.2)) S.P ∧
      S.leak ≤ 2 * (n * Cap s) - S.IA - S.IB := by
  have hs := h.pos
  have hb : 0 < 1 + s := by linarith
  obtain ⟨hA, hA1, -⟩ := S.downlink_cut h
  obtain ⟨hB, hB1, -⟩ := S.swap.downlink_cut h.swap
  rw [IB_swap] at hB1
  set b := 1 + s with hbd
  have hpA := S.rA_pos_ae hb
  have hpB := S.ae_swap (S.swap.rA_pos_ae hb)
  have hmB : Measurable fun ω : Om κ ι n => (S.swap.rA b ω.1 ω.2.1.2.1).toReal :=
    measurable_msg (f := fun m y => (S.swap.rA b m y).toReal)
      (fun m => (S.swap.measurable_rA b m).ennreal_toReal) (g := fun ω => ω.2.1.2.1) (by fun_prop)
  rw [S.integrable_swap hmB.log] at hB
  have hlB : S.swap.lA b = ∫ ω, Real.log (S.swap.rA b ω.1.swap ω.2.1.2.2).toReal ∂S.P := by
    unfold lA; rw [S.integral_swap hmB.log]; rfl
  replace hB : Integrable (fun ω : Om ι κ n =>
    Real.log (S.swap.rA b ω.1.swap ω.2.1.2.2).toReal) S.P := hB
  replace hpB : ∀ᵐ ω : Om ι κ n ∂S.P, 0 < (S.swap.rA b ω.1.swap ω.2.1.2.2).toReal := hpB
  let W : ι × κ → V n × V n → ℝ := fun m d => (S.rA b m d.1).toReal * gd b d.1 *
    ((S.swap.rA b m.swap d.2).toReal * gd b d.2)
  let X : ι × κ → Tr n → ℝ := fun m o => W m o.2 / S.PD m o.2
  have hWm : ∀ m, Measurable (W m) := fun m => by
    have := S.measurable_rA b m; have := S.swap.measurable_rA b m.swap; fun_prop
  have hW0 : ∀ m d, 0 ≤ W m d := fun m d => mul_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (gd_nonneg hb _))
    (mul_nonneg ENNReal.toReal_nonneg (gd_nonneg hb _))
  have hXm : ∀ m, Measurable (X m) := fun m => by have := hWm m; fun_prop
  have hXp : ∀ᵐ ω ∂S.P, 0 < X ω.1 ω.2.1 := by
    filter_upwards [hpA, hpB] with ω h1 h2
    exact div_pos (mul_pos (mul_pos h1 (gd_pos hb _)) (mul_pos h2 (gd_pos hb _))) (S.PD_pos _ _)
  have hXi : ∫⁻ ω, ENNReal.ofReal (X ω.1 ω.2.1) ∂S.P ≤ 1 := by
    rw [S.lintegral_P' (h := fun m o => ENNReal.ofReal (X m o)) fun m => (hXm m).ennreal_ofReal]
    refine le_trans (Finset.sum_le_sum fun m _ => mul_le_mul_right (a := wt ι κ)
      (c := (1 : ℝ≥0∞)) ?_) (by simpa using (sum_wt (ι := ι) (κ := κ)).le)
    have hWm' := hWm m
    rw [S.lintegral_F_D m (h := fun d => ENNReal.ofReal (W m d / S.PD m d)) (by fun_prop)]
    have e : ∀ d, ENNReal.ofReal (W m d / S.PD m d) * ENNReal.ofReal (S.PD m d) ≤
        (S.rA b m d.1 * ENNReal.ofReal (gd b d.1)) *
          (S.swap.rA b m.swap d.2 * ENNReal.ofReal (gd b d.2)) := by
      intro d
      rw [← ENNReal.ofReal_mul (div_nonneg (hW0 m d) (S.PD_pos m d).le),
        div_mul_cancel₀ _ (S.PD_pos m d).ne']
      simp only [W]
      rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (gd_nonneg hb _)),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      gcongr <;> exact ENNReal.ofReal_toReal_le
    refine le_trans (lintegral_mono e) ?_
    have m1 := S.measurable_rA b m
    have m2 := S.swap.measurable_rA b m.swap
    change ∫⁻ d : V n × V n, _ ∂(volume.prod volume) ≤ 1
    rw [lintegral_prod_mul (f := fun y => S.rA b m y * ENNReal.ofReal (gd b y))
      (g := fun y => S.swap.rA b m.swap y * ENNReal.ofReal (gd b y)) (by fun_prop) (by fun_prop),
      ← lintegral_gam hb m1, ← lintegral_gam hb m2, S.lintegral_rA hb, S.swap.lintegral_rA hb,
      mul_one]
  have hXI : Integrable (fun ω : Om ι κ n => X ω.1 ω.2.1) S.P :=
    integrable_of_lintegral_ofReal_le_one (measurable_msg hXm (by fun_prop)).aestronglyMeasurable
      (hXp.mono fun _ h => h.le) hXi
  obtain ⟨iYA, eYA⟩ := S.energy_YA h.iR
  obtain ⟨iYB, eYB⟩ := S.energy_YB h.iR
  obtain ⟨j1, f1⟩ := S.log_gd_int hb iYA
  obtain ⟨j2, f2⟩ := S.log_gd_int hb iYB
  have hlog : ∀ᵐ ω ∂S.P, Real.log (X ω.1 ω.2.1) =
      ((Real.log (S.rA b ω.1 ω.2.1.2.1).toReal + Real.log (gd b ω.2.1.2.1)) +
        (Real.log (S.swap.rA b ω.1.swap ω.2.1.2.2).toReal + Real.log (gd b ω.2.1.2.2))) -
        Real.log (S.PD ω.1 ω.2.1.2) := by
    filter_upwards [hpA, hpB] with ω h1 h2
    have g1 := gd_pos hb ω.2.1.2.1
    have g2 := gd_pos hb ω.2.1.2.2
    simp only [X, W]
    rw [Real.log_div (mul_pos (mul_pos h1 g1) (mul_pos h2 g2)).ne' (S.PD_pos _ _).ne',
      Real.log_mul (mul_pos h1 g1).ne' (mul_pos h2 g2).ne', Real.log_mul h1.ne' g1.ne',
      Real.log_mul h2.ne' g2.ne']
  have hPDm : Measurable fun ω : Om ι κ n => S.PD ω.1 ω.2.1.2 :=
    measurable_msg S.measurable_PD (by fun_prop)
  have hsum := (hA.fun_add j1).fun_add (hB.fun_add j2)
  have hPD : Integrable (fun ω : Om ι κ n => Real.log (S.PD ω.1 ω.2.1.2)) S.P := by
    refine integrable_of_between hPDm.log.aestronglyMeasurable
      (hsum.fun_sub (hXI.fun_sub (integrable_const (1 : ℝ)))) (integrable_const
        (Real.log (Real.exp (-lz n 1) * Real.exp (-lz n 1)))) ?_
      (ae_of_all _ fun ω => Real.log_le_log (S.PD_pos _ _) (S.PD_le _ _))
    filter_upwards [hlog, hXp] with ω h1 h2
    have := Real.log_le_sub_one_of_pos h2
    try simp only [Pi.sub_apply, Pi.add_apply]
    linarith
  refine ⟨hPD, ?_⟩
  have k := integral_log_nonpos (μ := S.P) (X := fun ω => X ω.1 ω.2.1)
    (measurable_msg hXm (by fun_prop)).aestronglyMeasurable hXp hXi
  rw [integral_congr_ae hlog, integral_sub hsum hPD, integral_add (hA.fun_add j1) (hB.fun_add j2),
    integral_add hA j1, integral_add hB j2, f1, f2, eYA, eYB, ← hlB] at k
  obtain ⟨iG, eG⟩ := S.log_G_int
  unfold leak
  rw [integral_sub iG hPD, eG]
  have hA2 : S.IB ≤ ∫ ω, Real.log (S.rA b ω.1 ω.2.1.2.1).toReal ∂S.P := hA1
  have h4 := lz_sub n hb
  have h6 : (∫ ω : Om ι κ n, nsq (S.xR ω.2.1.1) ∂S.P + n) / (2 * b) ≤ n / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := h.eR
    nlinarith
  unfold Cap
  linarith

end Sys

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
