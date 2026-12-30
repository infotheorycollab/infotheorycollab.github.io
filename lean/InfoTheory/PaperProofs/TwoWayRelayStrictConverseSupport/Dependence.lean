import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Probes
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Params

/-! The conditional dependence of the messages is at most `K` times the total gain of the two
probes. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace Sys

variable {ι κ : Type*} {n : ℕ}
variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

variable {a1 a2 : ι × κ → V n × V n → V n}

/-- Observation of the transcript and both probes. -/
def O12 (a1 a2 : ι × κ → V n × V n → V n) (ω : Om ι κ n) : Tr n × (V n × V n) :=
  (ω.2.1, (a1 ω.1 ω.2.1.2 + ω.2.2.1, a2 ω.1 ω.2.1.2 + ω.2.2.2))

omit [Nonempty ι] [Nonempty κ] in
lemma measurable_O12 (h1 : ∀ m, Measurable (a1 m)) (h2 : ∀ m, Measurable (a2 m)) :
    Measurable (O12 a1 a2 : Om ι κ n → _) := by
  have k1 : Measurable fun ω : Om ι κ n => a1 ω.1 ω.2.1.2 :=
    measurable_msg h1 (g := fun ω : Om ι κ n => ω.2.1.2) (by fun_prop)
  have k2 : Measurable fun ω : Om ι κ n => a2 ω.1 ω.2.1.2 :=
    measurable_msg h2 (g := fun ω : Om ι κ n => ω.2.1.2) (by fun_prop)
  have k3 : Measurable fun ω : Om ι κ n => ω.2.1 := by fun_prop
  have k4 : Measurable fun ω : Om ι κ n => ω.2.2.1 := by fun_prop
  have k5 : Measurable fun ω : Om ι κ n => ω.2.2.2 := by fun_prop
  have k6 := k3.prodMk ((k1.fun_add k4).prodMk (k2.fun_add k5))
  exact k6

/-- Likelihood of the two probes. -/
noncomputable def g2 (a1 a2 : ι × κ → V n × V n → V n) (m : ι × κ) (o : Tr n) (t : V n × V n) : ℝ :=
  gd 1 (t.1 - a1 m o.2) * gd 1 (t.2 - a2 m o.2)

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype κ]
  [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma g2_pos (m : ι × κ) (o : Tr n) (t : V n × V n) : 0 < g2 a1 a2 m o t :=
  mul_pos (gd_pos one_pos _) (gd_pos one_pos _)

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype κ]
  [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_g2 (h1 : ∀ m, Measurable (a1 m)) (h2 : ∀ m, Measurable (a2 m)) (m : ι × κ) :
    Measurable fun p : Tr n × (V n × V n) => g2 a1 a2 m p.1 p.2 := by
  have k1 := h1 m; have k2 := h2 m
  unfold g2; fun_prop

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype κ]
  [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma ker_g2 (m : ι × κ) (o : Tr n) (h : V n × V n → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ w : V n × V n, h (a1 m o.2 + w.1, a2 m o.2 + w.2) ∂(gg n) =
      ∫⁻ t, h t * ENNReal.ofReal (g2 a1 a2 m o t) ∂((volume : Measure (V n)).prod volume) := by
  have k1 : Measurable fun w : V n × V n => h (a1 m o.2 + w.1, a2 m o.2 + w.2) := by fun_prop
  have k2 : Measurable fun t : V n × V n => h t * ENNReal.ofReal (g2 a1 a2 m o t) := by
    unfold g2; fun_prop
  rw [lintegral_prod _ k1.aemeasurable, lintegral_prod _ k2.aemeasurable]
  have k3 : ∀ z : V n, ∫⁻ w : V n, h (a1 m o.2 + z, a2 m o.2 + w) ∂(gam n 1) =
      ∫⁻ t, h (a1 m o.2 + z, t) * ENNReal.ofReal (gd 1 (t - a2 m o.2)) := fun z =>
    lintegral_gam_shift one_pos (h := fun t => h (a1 m o.2 + z, t)) (by fun_prop) _
  simp only [k3]
  have k4 : Measurable fun u : V n => ∫⁻ t, h (u, t) * ENNReal.ofReal (gd 1 (t - a2 m o.2)) := by
    have : Measurable fun p : V n × V n => h (p.1, p.2) * ENNReal.ofReal (gd 1 (p.2 - a2 m o.2)) := by
      fun_prop
    exact this.lintegral_prod_right'
  rw [lintegral_gam_shift one_pos k4]
  refine lintegral_congr fun u => ?_
  rw [← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun t => ?_
  unfold g2
  rw [ENNReal.ofReal_mul (gd_nonneg one_pos _)]; ring

/-- Posterior after both probes. -/
noncomputable def r12 (S : Sys ι κ n) (a1 a2 : ι × κ → V n × V n → V n) (m : ι × κ)
    (p : Tr n × (V n × V n)) : ℝ :=
  S.F m p.1 * g2 a1 a2 m p.1 p.2 / ∑ k, S.F k p.1 * g2 a1 a2 k p.1 p.2

theorem isPost_O12 (S : Sys ι κ n) (h1 : ∀ m, Measurable (a1 m)) (h2 : ∀ m, Measurable (a2 m)) :
    IsPost S.P (fun ω : Om ι κ n => ω.1) (O12 a1 a2) (S.r12 a1 a2) :=
  S.isPost_probe (T := V n × V n) (τ := (volume : Measure (V n)).prod volume) (g := g2 a1 a2)
    (B := fun m o w => (a1 m o.2 + w.1, a2 m o.2 + w.2)) (measurable_g2 h1 h2) g2_pos
    (fun m => by have := h1 m; have := h2 m; fun_prop) ker_g2

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace κ] in
lemma den_pos (S : Sys ι κ n) (a1 a2 : ι × κ → V n × V n → V n) (p : Tr n × (V n × V n)) :
    0 < ∑ k, S.F k p.1 * g2 a1 a2 k p.1 p.2 :=
  Finset.sum_pos (fun k _ => mul_pos (S.F_pos k _) (g2_pos _ _ _)) Finset.univ_nonempty

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace κ] in
lemma wts_r12 (S : Sys ι κ n) (a1 a2 : ι × κ → V n × V n → V n) (p : Tr n × (V n × V n)) :
    Wts (fun m => S.r12 a1 a2 m p) where
  pos m := div_pos (mul_pos (S.F_pos _ _) (g2_pos _ _ _)) (S.den_pos a1 a2 p)
  sum := by unfold r12; rw [← Finset.sum_div]; exact div_self (S.den_pos a1 a2 p).ne'

set_option maxHeartbeats 1600000 in
/-- **Subadditivity.** Two probes with independent noises gain at most the sum of the gains. -/
theorem gain_subadd (S : Sys ι κ n) (h1 : ∀ m, Measurable (a1 m)) (h2 : ∀ m, Measurable (a2 m)) :
    S.HM - condEnt S.P (fun ω : Om ι κ n => ω.1) (O12 a1 a2) ≤
      S.Jp a1 Prod.fst + S.Jp a2 Prod.snd := by
  have hU : Measurable fun ω : Om ι κ n => ω.1 := by fun_prop
  have hO0 : Measurable fun ω : Om ι κ n => ω.2.1 := by fun_prop
  have hp1 : MeasurePreserving (Prod.fst : V n × V n → V n) (gg n) (gam n 1) :=
    measurePreserving_fst
  have hp2 : MeasurePreserving (Prod.snd : V n × V n → V n) (gg n) (gam n 1) :=
    measurePreserving_snd
  have hO1 := measurable_O1 (ι := ι) (κ := κ) h1 hp1.measurable
  have hO2 := measurable_O1 (ι := ι) (κ := κ) h2 hp2.measurable
  have hO := measurable_O12 h1 h2
  have P0 := S.isPost_H
  have P1 := S.isPost_O1 h1 hp1
  have P2 := S.isPost_O1 h2 hp2
  have P3 := S.isPost_O12 h1 h2
  have i0 := P0.integrable_log hU hO0
  have i1 := P1.integrable_log hU hO1
  have i2 := P2.integrable_log hU hO2
  have i3 := P3.integrable_log hU hO
  have pos1 : ∀ m p, 0 < S.r1 a1 m p := fun m p => (S.wts_pH _).rw_pos _ _
  have pos2 : ∀ m p, 0 < S.r1 a2 m p := fun m p => (S.wts_pH _).rw_pos _ _
  have posX : ∀ m p, 0 < S.r12 a1 a2 m p := fun m p => (S.wts_r12 a1 a2 p).pos m
  -- the test function depends on the observation only
  let X : Tr n × (V n × V n) → ℝ := fun p =>
    (∑ k, S.F k p.1) * (mix (S.pH p.1) (fun m => a1 m p.1.2) p.2.1 *
      mix (S.pH p.1) (fun m => a2 m p.1.2) p.2.2) / ∑ k, S.F k p.1 * g2 a1 a2 k p.1 p.2
  have hXp : ∀ p, 0 < X p := fun p => div_pos (mul_pos (S.sumF_pos _)
    (mul_pos ((S.wts_pH _).mix_pos _) ((S.wts_pH _).mix_pos _))) (S.den_pos a1 a2 p)
  have hn1 : Measurable fun p : Tr n × (V n × V n) => mix (S.pH p.1) (fun m => a1 m p.1.2) p.2.1 :=
    (S.measurable_mixH h1).comp (f := fun p : Tr n × (V n × V n) => (p.1, p.2.1)) (by fun_prop)
  have hn2 : Measurable fun p : Tr n × (V n × V n) => mix (S.pH p.1) (fun m => a2 m p.1.2) p.2.2 :=
    (S.measurable_mixH h2).comp (f := fun p : Tr n × (V n × V n) => (p.1, p.2.2)) (by fun_prop)
  have hSm : Measurable fun p : Tr n × (V n × V n) => ∑ k, S.F k p.1 :=
    Finset.measurable_sum _ fun k _ => (S.measurable_F k).comp measurable_fst
  have hdm : Measurable fun p : Tr n × (V n × V n) => ∑ k, S.F k p.1 * g2 a1 a2 k p.1 p.2 :=
    Finset.measurable_sum _ fun k _ =>
      ((S.measurable_F k).comp measurable_fst).fun_mul (measurable_g2 h1 h2 k)
  have hXm : Measurable X := (hSm.fun_mul (hn1.fun_mul hn2)).fun_div hdm
  have hlogs : ∀ ω : Om ι κ n, Real.log (X (O12 a1 a2 ω)) =
      (Real.log (S.r12 a1 a2 ω.1 (O12 a1 a2 ω)) + Real.log (S.pH ω.2.1 ω.1)) -
      (Real.log (S.r1 a1 ω.1 (O1 a1 Prod.fst ω)) + Real.log (S.r1 a2 ω.1 (O1 a2 Prod.snd ω))) := by
    intro ω
    rw [← Real.log_mul (posX _ _).ne' ((S.wts_pH _).pos _).ne',
      ← Real.log_mul (pos1 _ _).ne' (pos2 _ _).ne',
      ← Real.log_div (mul_pos (posX _ _) ((S.wts_pH _).pos _)).ne'
        (mul_pos (pos1 _ _) (pos2 _ _)).ne']
    congr 1
    have d1 := (S.den_pos a1 a2 (O12 a1 a2 ω)).ne'
    have d2 := (S.sumF_pos ω.2.1).ne'
    have d3 := (S.F_pos ω.1 ω.2.1).ne'
    have d4 := ((S.wts_pH ω.2.1).mix_pos (a := fun m => a1 m ω.2.1.2)
      (a1 ω.1 ω.2.1.2 + ω.2.2.1)).ne'
    have d5 := ((S.wts_pH ω.2.1).mix_pos (a := fun m => a2 m ω.2.1.2)
      (a2 ω.1 ω.2.1.2 + ω.2.2.2)).ne'
    have d6 := (gd_pos one_pos ω.2.2.1).ne'
    have d7 := (gd_pos one_pos ω.2.2.2).ne'
    simp only [O12] at d1
    simp only [X, r12, r1, rw', O1, O12, pH, g2, add_sub_cancel_left] at d1 d4 d5 ⊢
    field_simp
  have hE : ∫⁻ ω, ENNReal.ofReal (X (O12 a1 a2 ω)) ∂S.P ≤ 1 := by
    have h := S.lintegral_probe (T := V n × V n) (τ := (volume : Measure (V n)).prod volume)
      (g := g2 a1 a2) (B := fun m o w => (a1 m o.2 + w.1, a2 m o.2 + w.2)) (measurable_g2 h1 h2)
      (fun m => by have := h1 m; have := h2 m; fun_prop) ker_g2
      (h := fun _ p => ENNReal.ofReal (X p)) (fun _ => hXm.ennreal_ofReal)
    refine le_of_eq (h.trans ?_)
    have hj : ∀ m, Measurable fun p : Tr n × (V n × V n) =>
        ENNReal.ofReal (X p) * ENNReal.ofReal (S.F m p.1 * g2 a1 a2 m p.1 p.2) := fun m =>
      hXm.ennreal_ofReal.fun_mul (((S.measurable_F m).comp measurable_fst).fun_mul
        (measurable_g2 h1 h2 m)).ennreal_ofReal
    rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun m _ => hj m]
    have e1 : ∀ p : Tr n × (V n × V n), ∑ m, ENNReal.ofReal (X p) *
        ENNReal.ofReal (S.F m p.1 * g2 a1 a2 m p.1 p.2) =
        ENNReal.ofReal (∑ k, S.F k p.1) *
          (ENNReal.ofReal (mix (S.pH p.1) (fun m => a1 m p.1.2) p.2.1) *
            ENNReal.ofReal (mix (S.pH p.1) (fun m => a2 m p.1.2) p.2.2)) := by
      intro p
      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun m _ =>
        (mul_pos (S.F_pos m p.1) (g2_pos _ _ _)).le, ← ENNReal.ofReal_mul (hXp p).le,
        ← ENNReal.ofReal_mul ((S.wts_pH _).mix_pos _).le, ← ENNReal.ofReal_mul (S.sumF_pos _).le]
      simp only [X]
      rw [div_mul_cancel₀ _ (S.den_pos a1 a2 p).ne']
    simp only [e1]
    rw [lintegral_prod _ (hSm.ennreal_ofReal.fun_mul
      (hn1.ennreal_ofReal.fun_mul hn2.ennreal_ofReal)).aemeasurable]
    have e2 : ∀ o : Tr n, ∫⁻ t : V n × V n, ENNReal.ofReal (∑ k, S.F k o) *
        (ENNReal.ofReal (mix (S.pH o) (fun m => a1 m o.2) t.1) *
          ENNReal.ofReal (mix (S.pH o) (fun m => a2 m o.2) t.2))
          ∂((volume : Measure (V n)).prod volume) = ENNReal.ofReal (∑ k, S.F k o) := by
      intro o
      have u : ∀ b : ι × κ → V n, ∫⁻ x, ENNReal.ofReal (mix (S.pH o) b x) = 1 := fun b => by
        have h := lintegral_mix (a := b) (S.wts_pH o) (h := fun _ => 1) measurable_const
        simpa [sum_ofReal_wts (S.wts_pH o)] using h
      have hm1 : Measurable fun x : V n => ENNReal.ofReal (mix (S.pH o) (fun m => a1 m o.2) x) := by
        fun_prop
      have hm2 : Measurable fun x : V n => ENNReal.ofReal (mix (S.pH o) (fun m => a2 m o.2) x) := by
        fun_prop
      have ip := lintegral_prod_mul (μ := (volume : Measure (V n))) (ν := (volume : Measure (V n)))
        hm1.aemeasurable hm2.aemeasurable
      rw [lintegral_const_mul _ (by fun_prop), ip, u, u, mul_one, mul_one]
    simp only [e2]
    have e3 : ∀ o : Tr n, ENNReal.ofReal (∑ k, S.F k o) = ∑ k, ENNReal.ofReal (S.F k o) := fun o =>
      ENNReal.ofReal_sum_of_nonneg fun k _ => (S.F_pos k o).le
    simp only [e3]
    rw [lintegral_finsetSum _ fun k _ => (S.measurable_F k).ennreal_ofReal, Finset.mul_sum]
    simp only [lintegral_F_one, mul_one]
    exact sum_wt
  have key := integral_log_nonpos (μ := S.P) (X := fun ω => X (O12 a1 a2 ω))
    (hXm.comp hO).aestronglyMeasurable (ae_of_all _ fun _ => hXp _) hE
  simp only [hlogs] at key
  rw [integral_sub (i3.fun_add i0) (i1.fun_add i2), integral_add i3 i0, integral_add i1 i2] at key
  unfold Jp HM
  rw [P0.condEnt_eq hU hO0, P1.condEnt_eq hU hO1, P2.condEnt_eq hU hO2, P3.condEnt_eq hU hO]
  linarith

/-! ### The probes of the converse -/

/-- Mean `√γ (X_A - β X_B)` of the first probe. -/
noncomputable def aA (S : Sys ι κ n) (γ β : ℝ) (m : ι × κ) (d : V n × V n) : V n :=
  √γ • (S.xA m.1 d - β • S.xB m.2 d)

/-- Mean `√γ (X_B - β X_A)` of the second probe. -/
noncomputable def aB (S : Sys ι κ n) (γ β : ℝ) (m : ι × κ) (d : V n × V n) : V n :=
  √γ • (S.xB m.2 d - β • S.xA m.1 d)

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype κ]
  [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_aA (S : Sys ι κ n) (γ β : ℝ) (m : ι × κ) : Measurable (S.aA γ β m) := by
  have := S.mA m.1; have := S.mB m.2; unfold aA; fun_prop

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype κ]
  [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_aB (S : Sys ι κ n) (γ β : ℝ) (m : ι × κ) : Measurable (S.aB γ β m) := by
  have := S.mA m.1; have := S.mB m.2; unfold aB; fun_prop

/-- Bilinear form of the posterior after both probes. -/
lemma log_r12 (S : Sys ι κ n) {γ : ℝ} (hγ : 0 < γ) (β : ℝ) (p : Tr n × (V n × V n)) :
    ∃ (f : ι → ℝ) (g : κ → ℝ), ∀ i j, Real.log (S.r12 (S.aA γ β) (S.aB γ β) (i, j) p) =
      f i + g j - (1 - 2 * β * γ) * dot (S.xA i p.1.2) (S.xB j p.1.2) := by
  have hg : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
  set y := p.1.1
  set d := p.1.2
  set t1 := p.2.1
  set t2 := p.2.2
  refine ⟨fun i => -nsq (S.xA i d) / 2 + dot y (S.xA i d) - γ / 2 * nsq (S.xA i d) +
      √γ * dot t1 (S.xA i d) - γ * β ^ 2 / 2 * nsq (S.xA i d) - √γ * β * dot t2 (S.xA i d) +
      (-3 * lz n 1 - nsq y / 2 - nsq t1 / 2 - nsq t2 / 2 + Real.log (S.G y d) -
        Real.log (∑ k, S.F k p.1 * g2 (S.aA γ β) (S.aB γ β) k p.1 p.2)),
    fun j => -nsq (S.xB j d) / 2 + dot y (S.xB j d) - γ * β ^ 2 / 2 * nsq (S.xB j d) -
      √γ * β * dot t1 (S.xB j d) - γ / 2 * nsq (S.xB j d) + √γ * dot t2 (S.xB j d), ?_⟩
  intro i j
  have e1 : nsq (y - S.s (i, j) d) = nsq y - 2 * (dot y (S.xA i d) + dot y (S.xB j d)) +
      (nsq (S.xA i d) + 2 * dot (S.xA i d) (S.xB j d) + nsq (S.xB j d)) := by
    unfold s; rw [nsq_sub, dot_add_right, nsq_add]
  have e2 : nsq (t1 - S.aA γ β (i, j) d) = nsq t1 - 2 * (√γ * (dot t1 (S.xA i d) -
      β * dot t1 (S.xB j d))) + γ * (nsq (S.xA i d) - 2 * (β * dot (S.xA i d) (S.xB j d)) +
        β ^ 2 * nsq (S.xB j d)) := by
    unfold aA
    rw [nsq_sub, dot_smul_right, dot_sub_right, dot_smul_right, nsq_smul, hg, nsq_sub,
      dot_smul_right, nsq_smul]
  have e3 : nsq (t2 - S.aB γ β (i, j) d) = nsq t2 - 2 * (√γ * (dot t2 (S.xB j d) -
      β * dot t2 (S.xA i d))) + γ * (nsq (S.xB j d) - 2 * (β * dot (S.xA i d) (S.xB j d)) +
        β ^ 2 * nsq (S.xA i d)) := by
    unfold aB
    rw [nsq_sub, dot_smul_right, dot_sub_right, dot_smul_right, nsq_smul, hg, nsq_sub,
      dot_smul_right, nsq_smul, dot_comm (S.xB j d)]
  unfold r12
  rw [Real.log_div (mul_pos (S.F_pos _ _) (g2_pos _ _ _)).ne' (S.den_pos _ _ p).ne',
    Real.log_mul (S.F_pos _ _).ne' (g2_pos _ _ _).ne']
  have e4 : Real.log (S.F (i, j) p.1) = -lz n 1 - nsq (y - S.s (i, j) d) / (2 * 1) +
      Real.log (S.G y d) := by
    unfold F
    rw [Real.log_mul (gd_pos one_pos _).ne' (S.G_pos _ _).ne', log_gd one_pos]
  have e5 : Real.log (g2 (S.aA γ β) (S.aB γ β) (i, j) p.1 p.2) =
      (-lz n 1 - nsq (t1 - S.aA γ β (i, j) d) / (2 * 1)) +
      (-lz n 1 - nsq (t2 - S.aB γ β (i, j) d) / (2 * 1)) := by
    unfold g2
    rw [Real.log_mul (gd_pos one_pos _).ne' (gd_pos one_pos _).ne', log_gd one_pos, log_gd one_pos]
  rw [e4, e5, e1, e2, e3]
  ring

set_option maxHeartbeats 1600000 in
/-- Conditional variance after both probes is at most the error of the one-probe estimate. -/
lemma varv_le (S : Sys ι κ n) (h1 : ∀ m, Measurable (a1 m)) (h2 : ∀ m, Measurable (a2 m))
    {a : ι × κ → V n × V n → V n} (ha : ∀ m, Measurable (a m)) {pr : V n × V n → V n}
    (hpr : Measurable pr) (hsel : ∀ ω : Om ι κ n, pr (O12 a1 a2 ω).2 = a ω.1 ω.2.1.2 + pr ω.2.2)
    (hi : Integrable (fun ω : Om ι κ n => nsq (a ω.1 ω.2.1.2 -
      mbar (S.pH ω.2.1) (fun m => a m ω.2.1.2) (a ω.1 ω.2.1.2 + pr ω.2.2))) S.P) :
    Integrable (fun ω : Om ι κ n => varv (fun m => S.r12 a1 a2 m (O12 a1 a2 ω))
      (fun m => a m ω.2.1.2)) S.P ∧
    ∫ ω : Om ι κ n, varv (fun m => S.r12 a1 a2 m (O12 a1 a2 ω)) (fun m => a m ω.2.1.2) ∂S.P ≤
      ∫ ω : Om ι κ n, nsq (a ω.1 ω.2.1.2 -
        mbar (S.pH ω.2.1) (fun m => a m ω.2.1.2) (a ω.1 ω.2.1.2 + pr ω.2.2)) ∂S.P := by
  have hU : Measurable fun ω : Om ι κ n => ω.1 := by fun_prop
  have hO := measurable_O12 (n := n) h1 h2
  have P3 := S.isPost_O12 h1 h2
  have ham : ∀ m, Measurable fun p : Tr n × (V n × V n) => a m p.1.2 := fun m =>
    (ha m).comp (by fun_prop)
  let c : Tr n × (V n × V n) → V n := fun p => mbar (S.pH p.1) (fun m => a m p.1.2) (pr p.2)
  have hcm : Measurable c := by
    have h3 : Measurable fun p : Tr n × V n => mbar (S.pH p.1) (fun m => a m p.1.2) p.2 := by
      unfold mbar
      refine Finset.measurable_sum _ fun m _ => ?_
      have h4 := ha m
      exact (((S.measurable_pH m).comp measurable_fst).fun_mul ((measurable_gd 1).comp
        (measurable_snd.fun_sub (h4.comp (measurable_snd.comp measurable_fst))))).fun_div
          (S.measurable_mixH ha) |>.fun_smul (h4.comp (measurable_snd.comp measurable_fst))
    exact h3.comp (f := fun p : Tr n × (V n × V n) => (p.1, pr p.2)) (by fun_prop)
  have hφm : ∀ m, Measurable fun p : Tr n × (V n × V n) => nsq (a m p.1.2 - c p) := fun m =>
    measurable_nsq.comp ((ham m).fun_sub hcm)
  have hφ : ∀ ω : Om ι κ n, nsq (a ω.1 (O12 a1 a2 ω).1.2 - c (O12 a1 a2 ω)) =
      nsq (a ω.1 ω.2.1.2 - mbar (S.pH ω.2.1) (fun m => a m ω.2.1.2) (a ω.1 ω.2.1.2 + pr ω.2.2)) :=
    fun ω => by simp only [c, hsel]; rfl
  simp only [← hφ] at hi ⊢
  obtain ⟨k1, e1⟩ := P3.tower hU hO (φ := fun m p => nsq (a m p.1.2 - c p)) hφm hi
  have hle : ∀ ω : Om ι κ n, varv (fun m => S.r12 a1 a2 m (O12 a1 a2 ω)) (fun m => a m ω.2.1.2) ≤
      ∑ m, S.r12 a1 a2 m (O12 a1 a2 ω) * nsq (a m (O12 a1 a2 ω).1.2 - c (O12 a1 a2 ω)) := fun ω => by
    have hw := S.wts_r12 a1 a2 (O12 a1 a2 ω)
    have h := Wts.var_le (fun m => (hw.pos m).le) hw.sum (fun m => a m ω.2.1.2) (c (O12 a1 a2 ω))
    have h5 := nsq_nonneg (∑ k, S.r12 a1 a2 k (O12 a1 a2 ω) • a k ω.2.1.2 - c (O12 a1 a2 ω))
    unfold varv meanv
    change _ ≤ ∑ m, S.r12 a1 a2 m (O12 a1 a2 ω) * nsq (a m ω.2.1.2 - c (O12 a1 a2 ω))
    linarith
  have hvm : Measurable fun p : Tr n × (V n × V n) =>
      varv (fun m => S.r12 a1 a2 m p) (fun m => a m p.1.2) := by
    unfold varv meanv
    exact Finset.measurable_sum _ fun m _ => (P3.meas m).fun_mul (measurable_nsq.comp
      ((ham m).fun_sub (Finset.measurable_sum _ fun k _ => (P3.meas k).fun_smul (ham k))))
  have h0 : ∀ ω : Om ι κ n, 0 ≤ varv (fun m => S.r12 a1 a2 m (O12 a1 a2 ω)) (fun m => a m ω.2.1.2) :=
    fun ω => Finset.sum_nonneg fun m _ =>
      mul_nonneg ((S.wts_r12 a1 a2 _).pos m).le (nsq_nonneg _)
  have hvi : Integrable (fun ω : Om ι κ n => varv (fun m => S.r12 a1 a2 m (O12 a1 a2 ω))
      (fun m => a m ω.2.1.2)) S.P :=
    k1.mono' (hvm.comp hO).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact hle ω)
  refine ⟨hvi, ?_⟩
  rw [e1]
  exact integral_mono hvi k1 hle

/-- Mutual information `I(M_A; M_B | O)` of the messages given an observation. -/
noncomputable def MI (S : Sys ι κ n) {𝒪 : Type*} [MeasurableSpace 𝒪] (O : Om ι κ n → 𝒪) : ℝ :=
  condEnt S.P (fun ω : Om ι κ n => ω.1.1) O + condEnt S.P (fun ω : Om ι κ n => ω.1.2) O -
    condEnt S.P (fun ω : Om ι κ n => ω.1) O

/-- Chain rule and data processing for a refined observation. -/
lemma MI_refine (S : Sys ι κ n) {𝒪 𝒪' : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒪']
    {O : Om ι κ n → 𝒪} (hO : Measurable O) {f : 𝒪 → 𝒪'} (hf : Measurable f) :
    S.MI (fun ω => f (O ω)) ≤ (condEnt S.P (fun ω : Om ι κ n => ω.1) (fun ω => f (O ω)) -
      condEnt S.P (fun ω : Om ι κ n => ω.1) O) + S.MI O := by
  have hA : Measurable fun ω : Om ι κ n => ω.1.1 := by fun_prop
  have hB : Measurable fun ω : Om ι κ n => ω.1.2 := by fun_prop
  have hfO : Measurable fun ω => f (O ω) := hf.comp hO
  have c1 := condEnt_prod (μ := S.P) hA hB hO
  have c2 := condEnt_prod (μ := S.P) hA hB hfO
  have hP : Measurable fun ω : Om ι κ n => (ω.1.1, ω.1.2) := by fun_prop
  have s1 : condEnt S.P (fun ω : Om ι κ n => (ω.1.2, ω.1.1)) O =
      condEnt S.P (fun ω : Om ι κ n => (ω.1.1, ω.1.2)) O :=
    condEnt_equiv (μ := S.P) hP hO (Equiv.prodComm ι κ)
  have s2 : condEnt S.P (fun ω : Om ι κ n => (ω.1.2, ω.1.1)) (fun ω => f (O ω)) =
      condEnt S.P (fun ω : Om ι κ n => (ω.1.1, ω.1.2)) (fun ω => f (O ω)) :=
    condEnt_equiv (μ := S.P) hP hfO (Equiv.prodComm ι κ)
  have c3 := condEnt_prod (μ := S.P) hB hA hO
  have c4 := condEnt_prod (μ := S.P) hB hA hfO
  rw [s1] at c3
  rw [s2] at c4
  have d1 := condEnt_le_comp (μ := S.P) hB (hA.prodMk hO) (f := fun p : ι × 𝒪 => (p.1, f p.2))
    (by fun_prop)
  have d2 := condEnt_le_comp (μ := S.P) hA (hB.prodMk hO) (f := fun p : κ × 𝒪 => (p.1, f p.2))
    (by fun_prop)
  unfold MI
  change condEnt S.P (fun ω : Om ι κ n => (ω.1.1, ω.1.2)) O = _ at c1
  change condEnt S.P (fun ω : Om ι κ n => (ω.1.1, ω.1.2)) (fun ω => f (O ω)) = _ at c2
  change condEnt S.P (fun ω : Om ι κ n => (ω.1.1, ω.1.2)) O = _ at c3
  change condEnt S.P (fun ω : Om ι κ n => (ω.1.1, ω.1.2)) (fun ω => f (O ω)) = _ at c4
  have r1 : condEnt S.P (fun ω : Om ι κ n => ω.1) O =
    condEnt S.P (fun ω : Om ι κ n => (ω.1.1, ω.1.2)) O := rfl
  have r2 : condEnt S.P (fun ω : Om ι κ n => ω.1) (fun ω => f (O ω)) =
    condEnt S.P (fun ω : Om ι κ n => (ω.1.1, ω.1.2)) (fun ω => f (O ω)) := rfl
  rw [r1, r2]
  linarith

set_option maxHeartbeats 1600000 in
/-- **The dependence of the messages is paid for by the probes.** -/
theorem dependence_le (hL : GaussianLogSobolev) (S : Sys ι κ n) {s : ℝ} (h : S.Pow s) {γ β : ℝ}
    (hγ : 0 < γ) (hβ : 0 ≤ β) (hβγ : 2 * β * γ ≤ 1) :
    S.MI (fun ω : Om ι κ n => ω.2.1) ≤
      Kc γ β * (S.Jp (S.aA γ β) Prod.fst + S.Jp (S.aB γ β) Prod.snd) := by
  have h1 := S.measurable_aA γ β
  have h2 := S.measurable_aB γ β
  have hU : Measurable fun ω : Om ι κ n => ω.1 := by fun_prop
  have hO := measurable_O12 (n := n) h1 h2
  have P3 := S.isPost_O12 h1 h2
  set r := S.r12 (S.aA γ β) (S.aB γ β) with hr
  set Ob : Om ι κ n → _ := O12 (S.aA γ β) (S.aB γ β) with hOb
  -- square integrability of the probe means
  have iA : Integrable (fun ω : Om ι κ n => nsq (S.aA γ β ω.1 ω.2.1.2)) S.P := by
    have := integrable_nsq_smul √γ (h.lin 1 (-β)).1
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [aA, one_smul, neg_smul, sub_eq_add_neg]
  have iB : Integrable (fun ω : Om ι κ n => nsq (S.aB γ β ω.1 ω.2.1.2)) S.P := by
    have := integrable_nsq_smul √γ (h.lin (-β) 1).1
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [aB, one_smul, neg_smul, sub_eq_add_neg, add_comm]
  obtain ⟨p1, q1⟩ := S.pvar_le_Jp hL h1 (pr := Prod.fst) measurePreserving_fst iA
  obtain ⟨p2, q2⟩ := S.pvar_le_Jp hL h2 (pr := Prod.snd) measurePreserving_snd iB
  obtain ⟨v1, w1⟩ := S.varv_le h1 h2 h1 (pr := Prod.fst) measurable_fst (fun _ => rfl) p1
  obtain ⟨v2, w2⟩ := S.varv_le h1 h2 h2 (pr := Prod.snd) measurable_snd (fun _ => rfl) p2
  -- mutual information after both probes
  have hq : 0 ≤ 1 - 2 * β * γ := by linarith
  have hw : ∀ p, Wts (fun m => r m p) := S.wts_r12 _ _
  have PA := P3.fst
  have PB := P3.snd
  have i3 := P3.integrable_log hU hO
  have iPA := PA.integrable_log (by fun_prop) hO
  have iPB := PB.integrable_log (by fun_prop) hO
  have hmi : S.MI Ob ≤ (1 - 2 * β * γ) / (2 * γ * (1 + β) ^ 2) *
      (2 * S.Jp (S.aA γ β) Prod.fst + 2 * S.Jp (S.aB γ β) Prod.snd) := by
    let L : ι × κ → Tr n × (V n × V n) → ℝ := fun m p => Real.log (r m p) -
      Real.log (margA (fun m => r m p) m.1) - Real.log (margB (fun m => r m p) m.2)
    have hLm : ∀ m, Measurable (L m) := fun m =>
      ((P3.meas m).log.fun_sub (PA.meas m.1).log).fun_sub (PB.meas m.2).log
    have hLi : Integrable (fun ω => L ω.1 (Ob ω)) S.P := (i3.fun_sub iPA).fun_sub iPB
    have e1 : S.MI Ob = ∫ ω, L ω.1 (Ob ω) ∂S.P := by
      unfold MI
      rw [P3.condEnt_eq hU hO, PA.condEnt_eq (by fun_prop) hO, PB.condEnt_eq (by fun_prop) hO]
      have e := integral_sub (i3.fun_sub iPA) iPB
      rw [integral_sub i3 iPA] at e
      change _ = ∫ ω : Om ι κ n, (Real.log (r ω.1 (Ob ω)) -
        Real.log (margA (fun m => r m (Ob ω)) ω.1.1) -
        Real.log (margB (fun m => r m (Ob ω)) ω.1.2)) ∂S.P
      rw [e]; ring
    obtain ⟨k1, k2⟩ := P3.tower hU hO hLm hLi
    rw [e1, k2]
    have hbd : ∀ ω : Om ι κ n, ∑ m, r m (Ob ω) * L m (Ob ω) ≤
        (1 - 2 * β * γ) / (2 * γ * (1 + β) ^ 2) *
          (varv (fun m => r m (Ob ω)) (fun m => S.aA γ β m ω.2.1.2) +
            varv (fun m => r m (Ob ω)) (fun m => S.aB γ β m ω.2.1.2)) := by
      intro ω
      obtain ⟨f, g, hfg⟩ := S.log_r12 hγ β (Ob ω)
      have c1 := mi_coupling (hw (Ob ω)) (fun i => S.xA i ω.2.1.2) (fun j => S.xB j ω.2.1.2) f g
        (1 - 2 * β * γ) hfg
      have c2 := neg_cov_le (hw (Ob ω)) (fun m : ι × κ => S.xA m.1 ω.2.1.2)
        (fun m => S.xB m.2 ω.2.1.2) hβ hγ
      refine c1.trans ?_
      have c3 := mul_le_mul_of_nonneg_left c2 hq
      refine le_trans (le_of_eq (by ring)) (c3.trans (le_of_eq ?_))
      rw [mul_div_assoc', div_mul_eq_mul_div]; rfl
    refine (integral_mono k1 ((v1.fun_add v2).const_mul _) hbd).trans ?_
    rw [integral_const_mul, integral_add v1 v2]
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsub := S.gain_subadd h1 h2
  have href := S.MI_refine hO (f := Prod.fst) measurable_fst
  have hfin : S.MI (fun ω : Om ι κ n => ω.2.1) ≤
      (S.HM - condEnt S.P (fun ω : Om ι κ n => ω.1) Ob) + S.MI Ob := href
  refine hfin.trans ((add_le_add hsub hmi).trans (le_of_eq ?_))
  unfold Kc
  have : (1 + β) ≠ 0 := by positivity
  field_simp

end Sys

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
