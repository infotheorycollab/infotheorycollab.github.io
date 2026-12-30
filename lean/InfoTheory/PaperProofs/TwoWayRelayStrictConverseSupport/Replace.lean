import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Downlink
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.MixInfo

/-! Replacing the relay noise by a fresh Gaussian noise that is independent of the downlink
outputs. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-- Optimization over the free parameter of the transport argument. -/
lemma opt_eps {A B g : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ε * g ≤ A + ε ^ 2 / (2 * (1 - ε)) * B) :
    g ≤ √(2 * A * B) + A := by
  have h1 : ∀ δ : ℝ, 0 < δ → g ≤ √(2 * (A + δ) * (B + δ)) + (A + δ) := by
    intro δ hδ
    set A' := A + δ
    set B' := B + δ
    have hA' : 0 < A' := by positivity
    have hB' : 0 < B' := by positivity
    set θ := √(2 * A' / B') with hθ
    have hθ0 : 0 < θ := Real.sqrt_pos.mpr (by positivity)
    have hθ2 : θ ^ 2 * B' = 2 * A' := by
      rw [hθ, Real.sq_sqrt (by positivity)]; field_simp
    have h2 := h (θ / (1 + θ)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
    have h3 : (θ / (1 + θ)) ^ 2 / (2 * (1 - θ / (1 + θ))) = θ ^ 2 / (2 * (1 + θ)) := by
      have : 1 - θ / (1 + θ) = 1 / (1 + θ) := by field_simp; ring
      rw [this]; field_simp
    rw [h3] at h2
    have h4 : θ * g ≤ A * (1 + θ) + θ ^ 2 * B / 2 := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 1 + θ)
      have e1 : θ / (1 + θ) * g * (1 + θ) = θ * g := by field_simp
      have e2 : (A + θ ^ 2 / (2 * (1 + θ)) * B) * (1 + θ) = A * (1 + θ) + θ ^ 2 * B / 2 := by
        field_simp
      rw [e1, e2] at this; exact this
    have h5 : θ * g ≤ A' * (1 + θ) + θ ^ 2 * B' / 2 := by
      have : A * (1 + θ) ≤ A' * (1 + θ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); simp only [A']; linarith
      have : θ ^ 2 * B ≤ θ ^ 2 * B' := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); simp only [B']; linarith
      linarith
    have h6 : θ * √(2 * A' * B') = 2 * A' := by
      rw [hθ, ← Real.sqrt_mul (by positivity)]
      have : 2 * A' / B' * (2 * A' * B') = (2 * A') ^ 2 := by field_simp
      rw [this, Real.sqrt_sq (by positivity)]
    refine le_of_mul_le_mul_left ?_ hθ0
    rw [mul_add, h6]; linarith
  have h2 : Filter.Tendsto (fun δ : ℝ => √(2 * (A + δ) * (B + δ)) + (A + δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (√(2 * A * B) + A)) := by
    have : Continuous fun δ : ℝ => √(2 * (A + δ) * (B + δ)) + (A + δ) := by fun_prop
    have h3 := this.tendsto 0
    simp only [add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with δ hδ using h1 δ hδ)

namespace Sys

variable {ι κ : Type*} {n : ℕ}
variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- Posterior of the messages given the downlink outputs. -/
noncomputable def ppi (S : Sys ι κ n) (d : V n × V n) (m : ι × κ) : ℝ :=
  S.PD m d / ∑ k, S.PD k d

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace κ] in
lemma sumPD_pos (S : Sys ι κ n) (d : V n × V n) : 0 < ∑ k, S.PD k d :=
  Finset.sum_pos (fun k _ => S.PD_pos k d) Finset.univ_nonempty

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace κ] in
lemma wts_ppi (S : Sys ι κ n) (d : V n × V n) : Wts (S.ppi d) where
  pos m := div_pos (S.PD_pos m d) (S.sumPD_pos d)
  sum := by unfold ppi; rw [← Finset.sum_div]; exact div_self (S.sumPD_pos d).ne'

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
@[fun_prop] lemma measurable_ppi (S : Sys ι κ n) (m : ι × κ) :
    Measurable fun d => S.ppi d m := by
  unfold ppi; fun_prop

theorem isPost_D (S : Sys ι κ n) :
    IsPost S.P (fun ω : Om ι κ n => ω.1) (fun ω => ω.2.1.2) (fun m d => S.ppi d m) :=
  isPost_of_density (ρ := volume) (c := wt ι κ) (g := S.PD) S.measurable_PD S.PD_pos
    fun h hh => by
      rw [S.lintegral_P' (h := fun m o => h m o.2) fun m => (hh m).comp measurable_snd]
      exact Finset.sum_congr rfl fun m _ => by rw [S.lintegral_F_D m (hh m)]

/-- `E log P(M|D)`. -/
noncomputable def Lpi (S : Sys ι κ n) : ℝ :=
  ∫ ω : Om ι κ n, Real.log (S.ppi ω.2.1.2 ω.1) ∂S.P

lemma integrable_Lpi (S : Sys ι κ n) :
    Integrable (fun ω : Om ι κ n => Real.log (S.ppi ω.2.1.2 ω.1)) S.P :=
  S.isPost_D.integrable_log (by fun_prop) (by fun_prop)

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace κ] [Nonempty ι] [Nonempty κ] [Fintype ι] [Fintype κ] in
lemma lintegral_PD (S : Sys ι κ n) (m : ι × κ) : ∫⁻ d, ENNReal.ofReal (S.PD m d) = 1 := by
  have h := S.lintegral_F_D m (h := fun _ => 1) measurable_const
  simp only [one_mul] at h
  rw [← h, S.lintegral_F_one]

/-- The normalized noise `(Z + l N)/√(1+l²)`. -/
noncomputable def Qn (S : Sys ι κ n) (pr : V n × V n → V n) (l : ℝ) (ω : Om ι κ n) : V n :=
  (√(1 + l ^ 2))⁻¹ • (S.Z ω + l • pr ω.2.2)

variable {pr : V n × V n → V n}

lemma measurable_Qn (S : Sys ι κ n) (hpr : Measurable pr) (l : ℝ) : Measurable (S.Qn pr l) := by
  unfold Qn; fun_prop

lemma mp_comb (hpr : MeasurePreserving pr (gg n) (gam n 1)) (l : ℝ) :
    MeasurePreserving (fun q : V n × (V n × V n) => (√(1 + l ^ 2))⁻¹ • (q.1 + l • pr q.2))
      ((gam n 1).prod (gg n)) (gam n 1) :=
  (mp_rot l).comp ((MeasurePreserving.id (gam n 1)).prod hpr)

lemma energy_Qn (S : Sys ι κ n) (hpr : MeasurePreserving pr (gg n) (gam n 1)) (l : ℝ) :
    Integrable (fun ω => nsq (S.Qn pr l ω)) S.P ∧ ∫ ω, nsq (S.Qn pr l ω) ∂S.P = n := by
  refine S.nsq_base (ζ := fun ω => (√(1 + l ^ 2))⁻¹ • (ω.2.1.1 + l • pr ω.2.2))
    (S.measurable_Qn hpr.measurable l) ?_ (fun ω => by simp only [Qn, Z_out]; rfl)
  have h1 : MeasurePreserving (fun ω : Om ι κ n => (ω.2.1.1, ω.2.2)) (base ι κ n)
      ((gam n 1).prod (gg n)) := by
    unfold base Drift.noise
    exact (measurePreserving_fst.prod (MeasurePreserving.id _)).comp measurePreserving_snd
  exact (mp_comb hpr l).comp h1

/-- **Gibbs' inequality for the relay noise.** A functional of `(M, D, Q)` whose exponential has
mean at most one under a fresh noise has mean at most `I(Z;D|M)` under the true noise. -/
theorem noise_gibbs (S : Sys ι κ n) (hPD : Integrable (fun ω : Om ι κ n =>
      Real.log (S.PD ω.1 ω.2.1.2)) S.P)
    (hpr : MeasurePreserving pr (gg n) (gam n 1)) (l : ℝ) {X : ι × κ → V n × V n → V n → ℝ}
    (hX : ∀ m, Measurable fun p : (V n × V n) × V n => X m p.1 p.2) (h0 : ∀ m d q, 0 ≤ X m d q)
    (hpos : ∀ᵐ ω ∂S.P, 0 < X ω.1 ω.2.1.2 (S.Qn pr l ω))
    (h1 : ∀ d, ∑ m, ENNReal.ofReal (S.ppi d m) * ∫⁻ q, ENNReal.ofReal (X m d q) ∂(gam n 1) ≤ 1) :
    (∀ lo : Om ι κ n → ℝ, Integrable lo S.P →
        (∀ᵐ ω ∂S.P, lo ω ≤ Real.log (X ω.1 ω.2.1.2 (S.Qn pr l ω))) →
        Integrable (fun ω => Real.log (X ω.1 ω.2.1.2 (S.Qn pr l ω))) S.P) ∧
      (Integrable (fun ω => Real.log (X ω.1 ω.2.1.2 (S.Qn pr l ω))) S.P →
        ∫ ω, Real.log (X ω.1 ω.2.1.2 (S.Qn pr l ω)) ∂S.P ≤ S.leak) := by
  have hQ := S.measurable_Qn hpr.measurable l
  have hprm := hpr.measurable
  have hXm : Measurable fun ω : Om ι κ n => X ω.1 ω.2.1.2 (S.Qn pr l ω) :=
    measurable_msg (f := fun m (p : (V n × V n) × V n) => X m p.1 p.2) hX
      (g := fun ω => (ω.2.1.2, S.Qn pr l ω)) (by fun_prop)
  have hPm : Measurable fun ω : Om ι κ n => S.PD ω.1 ω.2.1.2 :=
    measurable_msg S.measurable_PD (by fun_prop)
  have hGm : Measurable fun ω : Om ι κ n => S.G ω.2.1.1 ω.2.1.2 :=
    S.measurable_G.comp (by fun_prop)
  let Y : Om ι κ n → ℝ := fun ω =>
    X ω.1 ω.2.1.2 (S.Qn pr l ω) * (S.PD ω.1 ω.2.1.2 / S.G ω.2.1.1 ω.2.1.2)
  have hYm : Measurable Y := hXm.fun_mul (hPm.fun_div hGm)
  have hYp : ∀ᵐ ω ∂S.P, 0 < Y ω := by
    filter_upwards [hpos] with ω h using mul_pos h (div_pos (S.PD_pos _ _) (S.G_pos _ _))
  have hYi : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂S.P ≤ 1 := by
    rw [S.lintegral_P hYm.ennreal_ofReal]
    set c := (√(1 + l ^ 2))⁻¹ with hc
    have hcm : ∀ m, Measurable fun p : ((V n × V n) × V n) × (V n × V n) =>
        X m p.1.1 (c • (p.1.2 + l • pr p.2)) := fun m =>
      (hX m).comp (f := fun p : ((V n × V n) × V n) × (V n × V n) => (p.1.1, c • (p.1.2 + l • pr p.2)))
        (by fun_prop)
    have step1 : ∀ m (w : V n × V n),
        ∫⁻ o : Tr n, ENNReal.ofReal (Y (m, o, w)) * ENNReal.ofReal (S.F m o) =
        ∫⁻ d, ∫⁻ z, ENNReal.ofReal (X m d (c • (z + l • pr w))) * ENNReal.ofReal (S.PD m d)
          ∂(gam n 1) := by
      intro m w
      have hGs := S.measurable_Gs m
      have hXw : Measurable fun p : (V n × V n) × V n => X m p.1 (c • (p.2 + l • pr w)) :=
        (hcm m).comp (measurable_id.prodMk measurable_const)
      have h2 := S.lintegral_F m (h := fun z d => ENNReal.ofReal (X m d (c • (z + l • pr w)) *
        (S.PD m d / S.G (S.s m d + z) d))) (by fun_prop)
      simp only [add_sub_cancel] at h2
      refine Eq.trans (lintegral_congr fun o => ?_) (h2.trans ?_)
      · rfl
      · refine lintegral_congr fun d => lintegral_congr fun z => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (h0 _ _ _) (div_pos (S.PD_pos _ _) (S.G_pos _ _)).le),
          ← ENNReal.ofReal_mul (h0 _ _ _), mul_assoc, div_mul_cancel₀ _ (S.G_pos _ _).ne']
    have step2 : ∀ m, ∫⁻ w, (∫⁻ o : Tr n, ENNReal.ofReal (Y (m, o, w)) * ENNReal.ofReal (S.F m o))
        ∂((gam n 1).prod (gam n 1)) =
        ∫⁻ d, (∫⁻ q, ENNReal.ofReal (X m d q) ∂(gam n 1)) * ENNReal.ofReal (S.PD m d) := by
      intro m
      simp only [step1]
      have hj : Measurable fun p : ((V n × V n) × (V n × V n)) × V n =>
          ENNReal.ofReal (X m p.1.2 (c • (p.2 + l • pr p.1.1))) * ENNReal.ofReal (S.PD m p.1.2) :=
        ((hcm m).comp (f := fun p : ((V n × V n) × (V n × V n)) × V n => ((p.1.2, p.2), p.1.1))
          (by fun_prop)).ennreal_ofReal.fun_mul ((S.measurable_PD m).comp (by fun_prop)).ennreal_ofReal
      rw [lintegral_lintegral_swap hj.lintegral_prod_right'.aemeasurable]
      refine lintegral_congr fun d => ?_
      have hXd : Measurable fun q => ENNReal.ofReal (X m d q) :=
        ((hX m).comp measurable_prodMk_left).ennreal_ofReal
      have hjd : Measurable fun q : V n × (V n × V n) =>
          ENNReal.ofReal (X m d (c • (q.1 + l • pr q.2))) := hXd.comp (by fun_prop)
      have h3 : ∀ w : V n × V n, ∫⁻ z, ENNReal.ofReal (X m d (c • (z + l • pr w))) *
          ENNReal.ofReal (S.PD m d) ∂(gam n 1) =
          (∫⁻ z, ENNReal.ofReal (X m d (c • (z + l • pr w))) ∂(gam n 1)) *
            ENNReal.ofReal (S.PD m d) := fun w =>
        lintegral_mul_const _ (hjd.comp (f := fun z => (z, w)) (by fun_prop))
      simp only [h3]
      rw [lintegral_mul_const _ hjd.lintegral_prod_left']
      congr 1
      rw [← (mp_comb hpr l).lintegral_comp hXd, lintegral_prod_symm _ hjd.aemeasurable]
    simp only [step2]
    have hS := S.sumPD_pos
    have hIm : ∀ m, Measurable fun d => ∫⁻ q, ENNReal.ofReal (X m d q) ∂(gam n 1) := fun m =>
      (hX m).ennreal_ofReal.lintegral_prod_right'
    rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun m _ => by have := hIm m; fun_prop]
    calc wt ι κ * ∫⁻ d, ∑ m, (∫⁻ q, ENNReal.ofReal (X m d q) ∂(gam n 1)) * ENNReal.ofReal (S.PD m d)
        ≤ wt ι κ * ∫⁻ d, ∑ k, ENNReal.ofReal (S.PD k d) := by
          refine mul_le_mul' le_rfl (lintegral_mono fun d => ?_)
          calc ∑ m, (∫⁻ q, ENNReal.ofReal (X m d q) ∂(gam n 1)) * ENNReal.ofReal (S.PD m d)
              = (∑ m, ENNReal.ofReal (S.ppi d m) * ∫⁻ q, ENNReal.ofReal (X m d q) ∂(gam n 1)) *
                  ENNReal.ofReal (∑ k, S.PD k d) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun m _ => ?_
                have : S.PD m d = S.ppi d m * ∑ k, S.PD k d := by
                  unfold ppi; rw [div_mul_cancel₀ _ (hS d).ne']
                conv_lhs => rw [this, ENNReal.ofReal_mul ((S.wts_ppi d).pos m).le]
                ring
            _ ≤ 1 * ENNReal.ofReal (∑ k, S.PD k d) := by gcongr; exact h1 d
            _ = _ := by rw [one_mul, ENNReal.ofReal_sum_of_nonneg fun k _ => (S.PD_pos k d).le]
      _ = 1 := by
          rw [lintegral_finsetSum _ fun k _ => (S.measurable_PD k).ennreal_ofReal, Finset.mul_sum]
          simp only [lintegral_PD, mul_one]
          exact sum_wt
  have hYI : Integrable Y S.P := integrable_of_lintegral_ofReal_le_one hYm.aestronglyMeasurable
    (hYp.mono fun _ h => h.le) hYi
  obtain ⟨iG, -⟩ := S.log_G_int
  have hlog : ∀ᵐ ω ∂S.P, Real.log (Y ω) = Real.log (X ω.1 ω.2.1.2 (S.Qn pr l ω)) -
      (Real.log (S.G ω.2.1.1 ω.2.1.2) - Real.log (S.PD ω.1 ω.2.1.2)) := by
    filter_upwards [hpos] with ω h
    simp only [Y]
    rw [Real.log_mul h.ne' (div_pos (S.PD_pos _ _) (S.G_pos _ _)).ne',
      Real.log_div (S.PD_pos _ _).ne' (S.G_pos _ _).ne']
    ring
  constructor
  · intro lo hlo hle
    refine integrable_of_between hXm.log.aestronglyMeasurable hlo
      ((hYI.fun_sub (integrable_const (1 : ℝ))).fun_add (iG.fun_sub hPD)) hle ?_
    filter_upwards [hlog, hYp] with ω h2 h3
    have := Real.log_le_sub_one_of_pos h3
    try simp only [Pi.add_apply, Pi.sub_apply]
    linarith
  · intro hi
    have k := integral_log_nonpos hYm.aestronglyMeasurable hYp hYi
    rw [integral_congr_ae hlog, integral_sub hi (iG.fun_sub hPD)] at k
    unfold leak
    linarith

/-- Expectation of nonnegative functions of `(M,D)` from their posterior averages. -/
lemma avg_le (S : Sys ι κ n) {σ : ι × κ → V n × V n → ℝ} (hσ : ∀ m, Measurable (σ m))
    (h0 : ∀ m d, 0 ≤ σ m d) {C : ℝ} (h1 : ∀ d, ∑ m, S.ppi d m * σ m d ≤ C) :
    Integrable (fun ω : Om ι κ n => σ ω.1 ω.2.1.2) S.P ∧
      ∫ ω : Om ι κ n, σ ω.1 ω.2.1.2 ∂S.P ≤ C := by
  have hm : Measurable fun ω : Om ι κ n => σ ω.1 ω.2.1.2 := measurable_msg hσ (by fun_prop)
  have h := S.isPost_D.disint (fun m d => ENNReal.ofReal (σ m d)) fun m => (hσ m).ennreal_ofReal
  have h2 : ∫⁻ ω : Om ι κ n, ENNReal.ofReal (σ ω.1 ω.2.1.2) ∂S.P ≤ ENNReal.ofReal C := by
    rw [h]
    calc _ ≤ ∫⁻ _ω : Om ι κ n, ENNReal.ofReal C ∂S.P := by
          refine lintegral_mono fun ω => ?_
          simp only
          calc ∑ m, ENNReal.ofReal (S.ppi ω.2.1.2 m) * ENNReal.ofReal (σ m ω.2.1.2)
              = ENNReal.ofReal (∑ m, S.ppi ω.2.1.2 m * σ m ω.2.1.2) := by
                rw [ENNReal.ofReal_sum_of_nonneg fun m _ =>
                  mul_nonneg ((S.wts_ppi _).pos m).le (h0 _ _)]
                exact Finset.sum_congr rfl fun m _ =>
                  (ENNReal.ofReal_mul ((S.wts_ppi _).pos m).le).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (h1 _)
      _ = ENNReal.ofReal C := by simp
  have hC : 0 ≤ C := (Finset.sum_nonneg fun m _ =>
    mul_nonneg ((S.wts_ppi (0, 0)).pos m).le (h0 _ _)).trans (h1 (0, 0))
  constructor
  · refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => h0 _ _)]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => h0 _ _) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC h2

end Sys

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
