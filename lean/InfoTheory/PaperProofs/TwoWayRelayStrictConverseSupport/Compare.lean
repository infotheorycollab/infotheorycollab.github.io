import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Replace
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Params

/-! Comparison of `H(M | relay output, D)` with `H(M | probe-shifted output, D)` through the
information of finite Gaussian inputs with a fresh noise. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace Sys

variable {ι κ : Type*} {n : ℕ}
variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- Conditional output density `Σ_m P(m|d) N(u; a_m(d), I)`. -/
noncomputable def qd (S : Sys ι κ n) (a : ι × κ → V n × V n → V n) (d : V n × V n) (u : V n) : ℝ :=
  mix (S.ppi d) (fun m => a m d) u

/-- Squared score of `qd`. -/
noncomputable def sq2 (S : Sys ι κ n) (a : ι × κ → V n × V n → V n) (d : V n × V n) (u : V n) : ℝ :=
  nsq (score (S.ppi d) (fun m => a m d) u)

/-- Mean log-density under a fresh noise. -/
noncomputable def phi (S : Sys ι κ n) (a : ι × κ → V n × V n → V n) (m : ι × κ) (d : V n × V n) : ℝ :=
  ∫ z, Real.log (S.qd a d (a m d + z)) ∂(gam n 1)

/-- Information of the input `a_M(D)` with a fresh noise, averaged over `D`. -/
noncomputable def Inf (S : Sys ι κ n) (a : ι × κ → V n × V n → V n) : ℝ :=
  ∫ ω : Om ι κ n, info (S.ppi ω.2.1.2) (fun m => a m ω.2.1.2) ∂S.P

variable {a : ι × κ → V n × V n → V n}

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_qd (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) :
    Measurable fun p : (V n × V n) × V n => S.qd a p.1 p.2 := by
  unfold qd mix
  refine Finset.measurable_sum _ fun m _ => ?_
  have := ha m
  exact ((S.measurable_ppi m).comp measurable_fst).fun_mul
    ((measurable_gd 1).comp (measurable_snd.fun_sub (this.comp measurable_fst)))

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_sq2 (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) :
    Measurable fun p : (V n × V n) × V n => S.sq2 a p.1 p.2 := by
  have hq := S.measurable_qd ha
  unfold qd at hq
  unfold sq2 score mbar rw'
  refine measurable_nsq.comp (Measurable.fun_sub ?_ measurable_snd)
  refine Finset.measurable_sum _ fun m _ => ?_
  have h1 := ha m
  exact ((((S.measurable_ppi m).comp measurable_fst).fun_mul
    ((measurable_gd 1).comp (measurable_snd.fun_sub (h1.comp measurable_fst)))).fun_div hq).fun_smul
      (h1.comp measurable_fst)

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_phi (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) (m : ι × κ) :
    Measurable (S.phi a m) := by
  have h1 := ha m
  have h : Measurable fun p : (V n × V n) × V n => Real.log (S.qd a p.1 (a m p.1 + p.2)) :=
    ((S.measurable_qd ha).comp (f := fun p : (V n × V n) × V n => (p.1, a m p.1 + p.2))
      (by fun_prop)).log
  exact h.stronglyMeasurable.integral_prod_right'.measurable

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_qd_right (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) (d : V n × V n) :
    Measurable (S.qd a d) := by
  have h2 : Measurable fun u : V n => (d, u) := measurable_prodMk_left
  have h := Measurable.comp (g := fun p : (V n × V n) × V n => S.qd a p.1 p.2)
    (f := fun u : V n => (d, u)) (S.measurable_qd ha) h2
  exact h

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_sq2_right (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) (d : V n × V n) :
    Measurable (S.sq2 a d) := by
  have h2 : Measurable fun u : V n => (d, u) := measurable_prodMk_left
  have h := Measurable.comp (g := fun p : (V n × V n) × V n => S.sq2 a p.1 p.2)
    (f := fun u : V n => (d, u)) (S.measurable_sq2 ha) h2
  exact h

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace κ] in
lemma phi_le (S : Sys ι κ n) (a) (m) (d) : S.phi a m d ≤ -lz n 1 := by
  have h := integral_mono (integrable_log_mix (S.wts_ppi d) (fun m => a m d) (a m d))
    (integrable_const (-lz n 1)) fun z => (S.wts_ppi d).log_mix_le _
  simpa [phi, qd] using h

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace κ] in
lemma le_phi (S : Sys ι κ n) (a) (m) (d) :
    Real.log (S.ppi d m) - lz n 1 - n / 2 ≤ S.phi a m d := by
  have h := integral_mono (((integrable_const (Real.log (S.ppi d m) - lz n 1))).fun_sub
    ((integrable_nsq_gam (n := n) (v := 1)).div_const 2))
    (integrable_log_mix (S.wts_ppi d) (fun m => a m d) (a m d)) fun z => by
      have := (S.wts_ppi d).le_log_mix (a := fun m => a m d) m (a m d + z)
      simpa using this
  try simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) (integrable_nsq_gam.div_const 2), integral_div,
    integral_nsq_gam zero_le_one] at h
  simpa [phi, qd] using h

lemma integrable_phi (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) :
    Integrable (fun ω : Om ι κ n => S.phi a ω.1 ω.2.1.2) S.P :=
  integrable_of_between (measurable_msg (S.measurable_phi ha) (by fun_prop)).aestronglyMeasurable
    ((S.integrable_Lpi.fun_sub (integrable_const (lz n 1))).fun_sub (integrable_const ((n : ℝ) / 2)))
    (integrable_const (-lz n 1)) (ae_of_all _ fun ω => S.le_phi a _ _)
    (ae_of_all _ fun ω => S.phi_le a _ _)

/-- The averaged information in terms of `phi`. -/
lemma Inf_eq (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) :
    Integrable (fun ω : Om ι κ n => info (S.ppi ω.2.1.2) (fun m => a m ω.2.1.2)) S.P ∧
      S.Inf a = ∫ z : V n, Real.log (gd 1 z) ∂(gam n 1) -
        ∫ ω : Om ι κ n, S.phi a ω.1 ω.2.1.2 ∂S.P := by
  obtain ⟨h1, h2⟩ := S.isPost_D.tower (by fun_prop) (by fun_prop) (S.measurable_phi ha)
    (S.integrable_phi ha)
  have e : ∀ ω : Om ι κ n, info (S.ppi ω.2.1.2) (fun m => a m ω.2.1.2) =
      ∫ z : V n, Real.log (gd 1 z) ∂(gam n 1) - ∑ m, S.ppi ω.2.1.2 m * S.phi a m ω.2.1.2 :=
    fun ω => info_eq (S.wts_ppi _) _
  unfold Inf
  simp only [e]
  refine ⟨(integrable_const _).fun_sub h1, ?_⟩
  rw [integral_sub (integrable_const _) h1, ← h2]
  simp

variable {pr : V n × V n → V n}

/-- The probe-shifted output, normalized. -/
noncomputable def Un (S : Sys ι κ n) (a : ι × κ → V n × V n → V n) (pr : V n × V n → V n) (l : ℝ)
    (ω : Om ι κ n) : V n := a ω.1 ω.2.1.2 + S.Qn pr l ω

lemma measurable_Un (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) (hpr : Measurable pr) (l : ℝ) :
    Measurable (S.Un a pr l) :=
  (measurable_msg ha (g := fun ω : Om ι κ n => ω.2.1.2) (by fun_prop)).fun_add (S.measurable_Qn hpr l)

lemma integrable_log_qd (S : Sys ι κ n) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1)) (l : ℝ) :
    Integrable (fun ω : Om ι κ n => Real.log (S.qd a ω.2.1.2 (S.Un a pr l ω))) S.P := by
  have hU := S.measurable_Un ha hpr.measurable l
  have hm : Measurable fun ω : Om ι κ n => S.qd a ω.2.1.2 (S.Un a pr l ω) :=
    (S.measurable_qd ha).comp (f := fun ω : Om ι κ n => (ω.2.1.2, S.Un a pr l ω)) (by fun_prop)
  refine integrable_of_between hm.log.aestronglyMeasurable
    ((S.integrable_Lpi.fun_sub (integrable_const (lz n 1))).fun_sub ((S.energy_Qn hpr l).1.div_const 2))
    (integrable_const (-lz n 1)) (ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => (S.wts_ppi _).log_mix_le _)
  have := (S.wts_ppi ω.2.1.2).le_log_mix (a := fun m => a m ω.2.1.2) ω.1 (S.Un a pr l ω)
  simp only [Un, add_sub_cancel_left] at this
  exact this

lemma log_gd_Qn (S : Sys ι κ n) (hpr : MeasurePreserving pr (gg n) (gam n 1)) (l : ℝ) :
    Integrable (fun ω : Om ι κ n => Real.log (gd 1 (S.Qn pr l ω))) S.P ∧
      ∫ ω : Om ι κ n, Real.log (gd 1 (S.Qn pr l ω)) ∂S.P = -lz n 1 - n / 2 := by
  obtain ⟨i, e⟩ := S.energy_Qn hpr l
  obtain ⟨j, f⟩ := S.log_gd_int one_pos i
  refine ⟨j, ?_⟩
  rw [f, e]; ring

set_option maxHeartbeats 1600000 in
/-- Upper bound on `-H(M | W, D)` for the output `W = √(1+l²) U`. -/
theorem shifted_upper (S : Sys ι κ n) (hPD : Integrable (fun ω : Om ι κ n =>
      Real.log (S.PD ω.1 ω.2.1.2)) S.P) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1)) (l : ℝ) :
    -condEnt S.P (fun ω : Om ι κ n => ω.1) (fun ω => (√(1 + l ^ 2) • S.Un a pr l ω, ω.2.1.2)) ≤
      S.Lpi - ∫ ω : Om ι κ n, Real.log (S.qd a ω.2.1.2 (S.Un a pr l ω)) ∂S.P +
        (-lz n 1 - n / 2) + S.leak := by
  have hUm := S.measurable_Un ha hpr.measurable l
  have hU : Measurable fun ω : Om ι κ n => ω.1 := by fun_prop
  have hO : Measurable fun ω : Om ι κ n => (√(1 + l ^ 2) • S.Un a pr l ω, ω.2.1.2) := by fun_prop
  have hR := isPost_post (μ := S.P) hU hO
  set R := post S.P (fun ω : Om ι κ n => ω.1) (fun ω => (√(1 + l ^ 2) • S.Un a pr l ω, ω.2.1.2))
    with hRd
  set v := √(1 + l ^ 2) with hv
  have hqpos : ∀ d u, 0 < S.qd a d u := fun d u => (S.wts_ppi d).mix_pos u
  let X : ι × κ → V n × V n → V n → ℝ := fun m d q =>
    R m (v • (a m d + q), d) * (S.qd a d (a m d + q) / (S.ppi d m * gd 1 q))
  have hc0 : ∀ m d q, 0 < S.qd a d (a m d + q) / (S.ppi d m * gd 1 q) := fun m d q =>
    div_pos (hqpos _ _) (mul_pos ((S.wts_ppi d).pos m) (gd_pos one_pos _))
  have hXm : ∀ m, Measurable fun p : (V n × V n) × V n => X m p.1 p.2 := fun m => by
    have h1 := ha m
    have h2 : Measurable fun p : (V n × V n) × V n => R m (v • (a m p.1 + p.2), p.1) :=
      (hR.meas m).comp (f := fun p : (V n × V n) × V n => (v • (a m p.1 + p.2), p.1)) (by fun_prop)
    have h3 : Measurable fun p : (V n × V n) × V n => S.qd a p.1 (a m p.1 + p.2) :=
      (S.measurable_qd ha).comp (f := fun p : (V n × V n) × V n => (p.1, a m p.1 + p.2))
        (by fun_prop)
    have h4 : Measurable fun p : (V n × V n) × V n => S.ppi p.1 m * gd 1 p.2 :=
      ((S.measurable_ppi m).comp measurable_fst).fun_mul ((measurable_gd 1).comp measurable_snd)
    exact h2.fun_mul (h3.fun_div h4)
  have hRp := hR.pos_ae hU hO
  have hpos : ∀ᵐ ω ∂S.P, 0 < X ω.1 ω.2.1.2 (S.Qn pr l ω) := by
    filter_upwards [hRp] with ω h using mul_pos h (hc0 _ _ _)
  have h1 : ∀ d, ∑ m, ENNReal.ofReal (S.ppi d m) *
      ∫⁻ q, ENNReal.ofReal (X m d q) ∂(gam n 1) ≤ 1 := by
    intro d
    have hqm : Measurable fun u => S.qd a d u := S.measurable_qd_right ha d
    have hRd : ∀ m, Measurable fun u => R m (v • u, d) := fun m =>
      (hR.meas m).comp (f := fun u => (v • u, d)) (by fun_prop)
    have e : ∀ m, ENNReal.ofReal (S.ppi d m) * ∫⁻ q, ENNReal.ofReal (X m d q) ∂(gam n 1) =
        ∫⁻ u, ENNReal.ofReal (R m (v • u, d)) * ENNReal.ofReal (S.qd a d u) := by
      intro m
      have hX1 : Measurable fun u => ENNReal.ofReal (X m d (u - a m d)) :=
        ((hXm m).comp (f := fun u => (d, u - a m d)) (by fun_prop)).ennreal_ofReal
      have h2 := lintegral_gam_shift one_pos hX1 (a m d)
      simp only [add_sub_cancel_left] at h2
      rw [h2, ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun u => ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (hR.nonneg _ _) (hc0 _ _ _).le),
        ← ENNReal.ofReal_mul ((S.wts_ppi d).pos m).le, ← ENNReal.ofReal_mul (hR.nonneg _ _)]
      congr 1
      simp only [X, add_sub_cancel]
      have g1 := (gd_pos one_pos (u - a m d)).ne'
      have g2 := ((S.wts_ppi d).pos m).ne'
      field_simp
    simp only [e]
    rw [← lintegral_finsetSum _ fun m _ => (hRd m).ennreal_ofReal.fun_mul hqm.ennreal_ofReal]
    have h3 : ∀ u, ∑ m, ENNReal.ofReal (R m (v • u, d)) * ENNReal.ofReal (S.qd a d u) =
        1 * ENNReal.ofReal (mix (S.ppi d) (fun m => a m d) u) := fun u => by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun m _ => hR.nonneg _ _, hR.sum_one,
        ENNReal.ofReal_one]; rfl
    simp only [h3]
    rw [lintegral_mix (S.wts_ppi d) measurable_const]
    simp [sum_ofReal_wts (S.wts_ppi d)]
  have hlog : ∀ᵐ ω ∂S.P, Real.log (X ω.1 ω.2.1.2 (S.Qn pr l ω)) =
      (Real.log (R ω.1 (v • S.Un a pr l ω, ω.2.1.2)) +
        Real.log (S.qd a ω.2.1.2 (S.Un a pr l ω))) -
      (Real.log (S.ppi ω.2.1.2 ω.1) + Real.log (gd 1 (S.Qn pr l ω))) := by
    filter_upwards [hRp] with ω h
    have h' : R ω.1 (v • (a ω.1 ω.2.1.2 + S.Qn pr l ω), ω.2.1.2) ≠ 0 := ne_of_gt h
    simp only [X]
    rw [Real.log_mul h' (hc0 _ _ _).ne', Real.log_div (hqpos _ _).ne'
      (mul_pos ((S.wts_ppi _).pos _) (gd_pos one_pos _)).ne',
      Real.log_mul ((S.wts_ppi _).pos _).ne' (gd_pos one_pos _).ne']
    simp only [Un]; ring
  have iR := hR.integrable_log hU hO
  have iq := S.integrable_log_qd ha hpr l
  obtain ⟨ig, eg⟩ := S.log_gd_Qn hpr l
  have iall : Integrable (fun ω => Real.log (X ω.1 ω.2.1.2 (S.Qn pr l ω))) S.P :=
    ((iR.fun_add iq).fun_sub (S.integrable_Lpi.fun_add ig)).congr (hlog.mono fun ω h => h.symm)
  have key := (S.noise_gibbs hPD hpr l hXm
    (fun m d q => mul_nonneg (hR.nonneg _ _) (hc0 _ _ _).le) hpos h1).2 iall
  rw [integral_congr_ae hlog, integral_sub (iR.fun_add iq) (S.integrable_Lpi.fun_add ig),
    integral_add iR iq, integral_add S.integrable_Lpi ig, eg] at key
  have h5 : condEnt S.P (fun ω : Om ι κ n => ω.1) (fun ω => (v • S.Un a pr l ω, ω.2.1.2)) =
    -∫ ω : Om ι κ n, Real.log (R ω.1 (v • S.Un a pr l ω, ω.2.1.2)) ∂S.P := rfl
  rw [h5]
  unfold Lpi
  linarith

/-- Test functions of transport type satisfy the hypothesis of `noise_gibbs`. -/
lemma transport_test (hT : GaussianT2) (S : Sys ι κ n) {F ψ : ι × κ → V n → ℝ} (d : V n × V n)
    (hF : ∀ m, Measurable (F m)) (hψ : ∀ m, Integrable (ψ m) (gam n 1))
    (h : ∀ m x y, F m x ≤ ψ m y + nsq (x - y) / 2) :
    ∑ m, ENNReal.ofReal (S.ppi d m) *
      ∫⁻ q, ENNReal.ofReal (Real.exp (F m q - ∫ y, ψ m y ∂(gam n 1))) ∂(gam n 1) ≤ 1 := by
  calc _ ≤ ∑ m, ENNReal.ofReal (S.ppi d m) * 1 := by
        gcongr with m _
        exact transport_dual hT (hF m) (hψ m) (h m)
    _ = 1 := by simp [sum_ofReal_wts (S.wts_ppi d)]

set_option maxHeartbeats 1600000 in
/-- **Removing the dependence, first direction.** -/
theorem fresh_lower (hT : GaussianT2) (S : Sys ι κ n) (hPD : Integrable (fun ω : Om ι κ n =>
      Real.log (S.PD ω.1 ω.2.1.2)) S.P) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1)) (l : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hle : S.leak ≤ n * η) :
    ∫ ω : Om ι κ n, S.phi a ω.1 ω.2.1.2 ∂S.P -
        ∫ ω : Om ι κ n, Real.log (S.qd a ω.2.1.2 (S.Un a pr l ω)) ∂S.P ≤
      n * (√(2 * η) + η) := by
  have iq := S.integrable_log_qd ha hpr l
  have iphi := S.integrable_phi ha
  let σ : ι × κ → V n × V n → ℝ := fun m d => ∫ z, S.sq2 a d (a m d + z) ∂(gam n 1)
  have hσm : ∀ m, Measurable (σ m) := fun m => by
    have h1 := ha m
    have h : Measurable fun p : (V n × V n) × V n => S.sq2 a p.1 (a m p.1 + p.2) :=
      (S.measurable_sq2 ha).comp (f := fun p : (V n × V n) × V n => (p.1, a m p.1 + p.2))
        (by fun_prop)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨iσ, eσ⟩ := S.avg_le hσm (fun m d => integral_nonneg fun z => nsq_nonneg _)
    (C := n) fun d => sum_nsq_score_le (S.wts_ppi d)
  have h2 := opt_eps (A := n * η) (B := n)
    (g := ∫ ω : Om ι κ n, S.phi a ω.1 ω.2.1.2 ∂S.P -
      ∫ ω : Om ι κ n, Real.log (S.qd a ω.2.1.2 (S.Un a pr l ω)) ∂S.P) (by positivity)
    (Nat.cast_nonneg n) (by
      intro ε h0 h1
      set c := ε ^ 2 / (2 * (1 - ε)) with hc
      have hc0 : 0 ≤ c := div_nonneg (sq_nonneg _) (by linarith)
      let X : ι × κ → V n × V n → V n → ℝ := fun m d q =>
        Real.exp (-ε * Real.log (S.qd a d (a m d + q)) - (-ε * S.phi a m d + c * σ m d))
      have hXm : ∀ m, Measurable fun p : (V n × V n) × V n => X m p.1 p.2 := fun m => by
        have h1 := ha m
        have h3 : Measurable fun p : (V n × V n) × V n => S.qd a p.1 (a m p.1 + p.2) :=
          (S.measurable_qd ha).comp (f := fun p : (V n × V n) × V n => (p.1, a m p.1 + p.2))
            (by fun_prop)
        have hf : Measurable fun p : (V n × V n) × V n => p.1 := measurable_fst
        have h4 : Measurable fun p : (V n × V n) × V n => S.phi a m p.1 :=
          Measurable.comp (g := S.phi a m) (f := fun p : (V n × V n) × V n => p.1)
            (S.measurable_phi ha m) hf
        have h5 : Measurable fun p : (V n × V n) × V n => σ m p.1 :=
          Measurable.comp (g := σ m) (f := fun p : (V n × V n) × V n => p.1) (hσm m) hf
        exact ((h3.log.const_mul _).fun_sub ((h4.const_mul _).fun_add (h5.const_mul _))).exp
      have hint : ∀ m d, Integrable (fun z => -ε * Real.log (S.qd a d (a m d + z)) +
          c * S.sq2 a d (a m d + z)) (gam n 1) := fun m d =>
        ((integrable_log_mix (S.wts_ppi d) (fun m => a m d) (a m d)).const_mul _).fun_add
          ((integrable_nsq_score (S.wts_ppi d) m).const_mul _)
      have hval : ∀ m d, ∫ z, (-ε * Real.log (S.qd a d (a m d + z)) +
          c * S.sq2 a d (a m d + z)) ∂(gam n 1) = -ε * S.phi a m d + c * σ m d := fun m d => by
        have j1 : Integrable (fun z => -ε * Real.log (S.qd a d (a m d + z))) (gam n 1) :=
          (integrable_log_mix (S.wts_ppi d) (fun m => a m d) (a m d)).const_mul _
        have j2 : Integrable (fun z => c * S.sq2 a d (a m d + z)) (gam n 1) :=
          (integrable_nsq_score (S.wts_ppi d) m).const_mul _
        rw [integral_add j1 j2, integral_const_mul, integral_const_mul]; rfl
      have htest : ∀ d, ∑ m, ENNReal.ofReal (S.ppi d m) *
          ∫⁻ q, ENNReal.ofReal (X m d q) ∂(gam n 1) ≤ 1 := fun d => by
        have hqm : Measurable fun u => S.qd a d u := S.measurable_qd_right ha d
        have h3 := S.transport_test hT d
          (F := fun m x => -ε * Real.log (S.qd a d (a m d + x)))
          (ψ := fun m y => -ε * Real.log (S.qd a d (a m d + y)) + c * S.sq2 a d (a m d + y))
          (fun m => by fun_prop) (fun m => hint m d) (fun m x y => by
            have h4 := (S.wts_ppi d).tangent_eps (a := fun m => a m d) h0 h1 (a m d + y) (a m d + x)
            have h5 : a m d + y - (a m d + x) = -(x - y) := by abel
            rw [h5, nsq_neg] at h4
            simp only [qd, sq2]
            linarith)
        simp only [hval] at h3
        exact h3
      have hi : Integrable (fun ω : Om ι κ n => Real.log (X ω.1 ω.2.1.2 (S.Qn pr l ω))) S.P := by
        simp only [X, Real.log_exp]
        exact (iq.const_mul _).fun_sub ((iphi.const_mul _).fun_add (iσ.const_mul _))
      have key := (S.noise_gibbs hPD hpr l hXm (fun _ _ _ => (Real.exp_pos _).le)
        (ae_of_all _ fun _ => Real.exp_pos _) htest).2 hi
      simp only [X, Real.log_exp] at key
      have e : ∫ ω : Om ι κ n, (-ε * Real.log (S.qd a ω.2.1.2 (a ω.1 ω.2.1.2 + S.Qn pr l ω)) -
          (-ε * S.phi a ω.1 ω.2.1.2 + c * σ ω.1 ω.2.1.2)) ∂S.P =
          -ε * ∫ ω : Om ι κ n, Real.log (S.qd a ω.2.1.2 (S.Un a pr l ω)) ∂S.P -
          (-ε * ∫ ω : Om ι κ n, S.phi a ω.1 ω.2.1.2 ∂S.P +
            c * ∫ ω : Om ι κ n, σ ω.1 ω.2.1.2 ∂S.P) := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (iphi.const_mul _) (iσ.const_mul _),
          ← integral_sub (iq.const_mul _) ((iphi.const_mul _).fun_add (iσ.const_mul _))]
        rfl
      rw [e] at key
      have := mul_le_mul_of_nonneg_left eσ hc0
      linarith)
  have h3 : √(2 * (n * η) * n) = n * √(2 * η) := by
    rw [show 2 * (n * η) * n = (n : ℝ) ^ 2 * (2 * η) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg n)]
  rw [h3] at h2
  linarith

set_option maxHeartbeats 1600000 in
/-- Second moment of the score under the true noise. -/
lemma score_moment (S : Sys ι κ n) (hPD : Integrable (fun ω : Om ι κ n =>
      Real.log (S.PD ω.1 ω.2.1.2)) S.P) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1)) (l : ℝ) {η θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1 / 2)
    (hle : S.leak ≤ n * η) :
    Integrable (fun ω : Om ι κ n => S.sq2 a ω.2.1.2 (S.Un a pr l ω)) S.P ∧
      ∫ ω : Om ι κ n, S.sq2 a ω.2.1.2 (S.Un a pr l ω) ∂S.P ≤ n * sig2 θ η := by
  set c := n / 2 * Real.log (1 - 2 * θ) with hc
  let X : ι × κ → V n × V n → V n → ℝ := fun m d q => Real.exp (θ * S.sq2 a d (a m d + q) + c)
  have hXm : ∀ m, Measurable fun p : (V n × V n) × V n => X m p.1 p.2 := fun m => by
    have h1 := ha m
    have h3 : Measurable fun p : (V n × V n) × V n => S.sq2 a p.1 (a m p.1 + p.2) :=
      (S.measurable_sq2 ha).comp (f := fun p : (V n × V n) × V n => (p.1, a m p.1 + p.2))
        (by fun_prop)
    exact ((h3.const_mul _).add_const _).exp
  have htest : ∀ d, ∑ m, ENNReal.ofReal (S.ppi d m) *
      ∫⁻ q, ENNReal.ofReal (X m d q) ∂(gam n 1) ≤ 1 := fun d => by
    have hsm : Measurable fun u => S.sq2 a d u := S.measurable_sq2_right ha d
    have h := lintegral_exp_score (a := fun m => a m d) (S.wts_ppi d) hθ0.le hθ
    have e : ∀ m, ∫⁻ q, ENNReal.ofReal (X m d q) ∂(gam n 1) = ENNReal.ofReal (Real.exp c) *
        ∫⁻ q, ENNReal.ofReal (Real.exp (θ * nsq (score (S.ppi d) (fun m => a m d) (a m d + q))))
          ∂(gam n 1) := fun m => by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun q => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_comm]; rfl
    simp only [e]
    have e2 : ∀ m, ENNReal.ofReal (S.ppi d m) * (ENNReal.ofReal (Real.exp c) *
        ∫⁻ q, ENNReal.ofReal (Real.exp (θ * nsq (score (S.ppi d) (fun m => a m d) (a m d + q))))
          ∂(gam n 1)) = ENNReal.ofReal (Real.exp c) * (ENNReal.ofReal (S.ppi d m) *
        ∫⁻ q, ENNReal.ofReal (Real.exp (θ * nsq (score (S.ppi d) (fun m => a m d) (a m d + q))))
          ∂(gam n 1)) := fun m => by ring
    simp only [e2, ← Finset.mul_sum]
    refine (mul_le_mul_right h _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← hc, add_neg_cancel]
    simp
  have hgib := S.noise_gibbs hPD hpr l hXm (fun _ _ _ => (Real.exp_pos _).le)
    (ae_of_all _ fun _ => Real.exp_pos _) htest
  have h0 : ∀ d u, 0 ≤ S.sq2 a d u := fun d u => nsq_nonneg _
  have hi := hgib.1 (fun _ => c) (integrable_const _) (ae_of_all _ fun ω => by
    simp only [X, Real.log_exp]
    have := mul_nonneg hθ0.le (h0 ω.2.1.2 (a ω.1 ω.2.1.2 + S.Qn pr l ω)); linarith)
  have hk := hgib.2 hi
  simp only [X, Real.log_exp] at hi hk
  have hsi : Integrable (fun ω : Om ι κ n => S.sq2 a ω.2.1.2 (S.Un a pr l ω)) S.P := by
    have h1 := (hi.fun_sub (integrable_const c)).const_mul θ⁻¹
    refine h1.congr (ae_of_all _ fun ω => ?_)
    try simp only [Pi.sub_apply, add_sub_cancel_right]
    rw [← mul_assoc, inv_mul_cancel₀ hθ0.ne', one_mul]; rfl
  refine ⟨hsi, ?_⟩
  have e : ∫ ω : Om ι κ n, (θ * S.sq2 a ω.2.1.2 (a ω.1 ω.2.1.2 + S.Qn pr l ω) + c) ∂S.P =
      θ * ∫ ω : Om ι κ n, S.sq2 a ω.2.1.2 (S.Un a pr l ω) ∂S.P + c := by
    have h1 := integral_add (hsi.const_mul θ) (integrable_const (μ := S.P) c)
    rw [integral_const_mul] at h1
    simpa [Un] using h1
  rw [e] at hk
  unfold sig2
  rw [mul_div_assoc', le_div_iff₀ hθ0]
  rw [hc] at hk
  linarith

set_option maxHeartbeats 1600000 in
/-- **Removing the dependence, second direction.** -/
theorem fresh_upper (hT : GaussianT2) (S : Sys ι κ n) (hPD : Integrable (fun ω : Om ι κ n =>
      Real.log (S.PD ω.1 ω.2.1.2)) S.P) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1)) (l : ℝ) {η θ : ℝ} (hη : 0 ≤ η) (hθ0 : 0 < θ)
    (hθ : θ < 1 / 2) (hle : S.leak ≤ n * η) :
    ∫ ω : Om ι κ n, Real.log (S.qd a ω.2.1.2 (S.Un a pr l ω)) ∂S.P -
        ∫ ω : Om ι κ n, S.phi a ω.1 ω.2.1.2 ∂S.P ≤
      n * (√(2 * η * sig2 θ η) + η) := by
  have iq := S.integrable_log_qd ha hpr l
  have iphi := S.integrable_phi ha
  obtain ⟨is, es⟩ := S.score_moment hPD ha hpr l hθ0 hθ hle
  have hs0 : 0 ≤ sig2 θ η := by
    unfold sig2
    have : Real.log (1 - 2 * θ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    exact div_nonneg (by linarith) hθ0.le
  have h2 := opt_eps (A := n * η) (B := n * sig2 θ η)
    (g := ∫ ω : Om ι κ n, Real.log (S.qd a ω.2.1.2 (S.Un a pr l ω)) ∂S.P -
      ∫ ω : Om ι κ n, S.phi a ω.1 ω.2.1.2 ∂S.P) (by positivity) (by positivity) (by
      intro ε h0 h1
      set c := ε ^ 2 / (2 * (1 - ε)) with hc
      have hc0 : 0 ≤ c := div_nonneg (sq_nonneg _) (by linarith)
      let X : ι × κ → V n × V n → V n → ℝ := fun m d q =>
        Real.exp ((ε * Real.log (S.qd a d (a m d + q)) - c * S.sq2 a d (a m d + q)) -
          ε * S.phi a m d)
      have hXm : ∀ m, Measurable fun p : (V n × V n) × V n => X m p.1 p.2 := fun m => by
        have h1 := ha m
        have h3 : Measurable fun p : (V n × V n) × V n => S.qd a p.1 (a m p.1 + p.2) :=
          (S.measurable_qd ha).comp (f := fun p : (V n × V n) × V n => (p.1, a m p.1 + p.2))
            (by fun_prop)
        have h5 : Measurable fun p : (V n × V n) × V n => S.sq2 a p.1 (a m p.1 + p.2) :=
          (S.measurable_sq2 ha).comp (f := fun p : (V n × V n) × V n => (p.1, a m p.1 + p.2))
            (by fun_prop)
        have hf : Measurable fun p : (V n × V n) × V n => p.1 := measurable_fst
        have h4 : Measurable fun p : (V n × V n) × V n => S.phi a m p.1 :=
          Measurable.comp (g := S.phi a m) (f := fun p : (V n × V n) × V n => p.1)
            (S.measurable_phi ha m) hf
        exact (((h3.log.const_mul _).fun_sub (h5.const_mul _)).fun_sub (h4.const_mul _)).exp
      have htest : ∀ d, ∑ m, ENNReal.ofReal (S.ppi d m) *
          ∫⁻ q, ENNReal.ofReal (X m d q) ∂(gam n 1) ≤ 1 := fun d => by
        have hqm : Measurable fun u => S.qd a d u := S.measurable_qd_right ha d
        have hsm : Measurable fun u => S.sq2 a d u := S.measurable_sq2_right ha d
        have h3 := S.transport_test hT d
          (F := fun m x => ε * Real.log (S.qd a d (a m d + x)) - c * S.sq2 a d (a m d + x))
          (ψ := fun m y => ε * Real.log (S.qd a d (a m d + y)))
          (fun m => by fun_prop)
          (fun m => (integrable_log_mix (S.wts_ppi d) (fun m => a m d) (a m d)).const_mul _)
          (fun m x y => by
            have h4 := (S.wts_ppi d).tangent_eps (a := fun m => a m d) h0 h1 (a m d + x) (a m d + y)
            have h5 : a m d + x - (a m d + y) = x - y := by abel
            rw [h5] at h4
            simp only [qd, sq2]
            linarith)
        simp only [integral_const_mul] at h3
        exact h3
      have hi : Integrable (fun ω : Om ι κ n => Real.log (X ω.1 ω.2.1.2 (S.Qn pr l ω))) S.P := by
        simp only [X, Real.log_exp]
        exact ((iq.const_mul _).fun_sub (is.const_mul _)).fun_sub (iphi.const_mul _)
      have key := (S.noise_gibbs hPD hpr l hXm (fun _ _ _ => (Real.exp_pos _).le)
        (ae_of_all _ fun _ => Real.exp_pos _) htest).2 hi
      simp only [X, Real.log_exp] at key
      have e : ∫ ω : Om ι κ n, (ε * Real.log (S.qd a ω.2.1.2 (a ω.1 ω.2.1.2 + S.Qn pr l ω)) -
          c * S.sq2 a ω.2.1.2 (a ω.1 ω.2.1.2 + S.Qn pr l ω) - ε * S.phi a ω.1 ω.2.1.2) ∂S.P =
          ε * ∫ ω : Om ι κ n, Real.log (S.qd a ω.2.1.2 (S.Un a pr l ω)) ∂S.P -
          c * ∫ ω : Om ι κ n, S.sq2 a ω.2.1.2 (S.Un a pr l ω) ∂S.P -
          ε * ∫ ω : Om ι κ n, S.phi a ω.1 ω.2.1.2 ∂S.P := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_sub (iq.const_mul _) (is.const_mul _),
          ← integral_sub ((iq.const_mul _).fun_sub (is.const_mul _)) (iphi.const_mul _)]
        rfl
      rw [e] at key
      have := mul_le_mul_of_nonneg_left es hc0
      linarith)
  have h3 : √(2 * (n * η) * (n * sig2 θ η)) = n * √(2 * η * sig2 θ η) := by
    rw [show 2 * (n * η) * (n * sig2 θ η) = (n : ℝ) ^ 2 * (2 * η * sig2 θ η) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)]
  rw [h3] at h2
  linarith

/-- Upper bound on `H(M | Y, D)`. -/
theorem HM_upper (S : Sys ι κ n) :
    S.HM ≤ -S.Lpi - (-lz n 1 - n / 2) +
      ∫ ω : Om ι κ n, Real.log (S.qd S.s ω.2.1.2 (S.Un S.s Prod.fst 0 ω)) ∂S.P := by
  have hs := S.measurable_s
  have hpr : MeasurePreserving (Prod.fst : V n × V n → V n) (gg n) (gam n 1) :=
    measurePreserving_fst
  have hU0 : ∀ ω : Om ι κ n, S.Un S.s Prod.fst 0 ω = ω.2.1.1 := fun ω => by
    simp [Un, Qn, Z]
  have hQ0 : ∀ ω : Om ι κ n, S.Qn Prod.fst 0 ω = ω.2.1.1 - S.s ω.1 ω.2.1.2 := fun ω => by
    simp [Qn, Z]
  have iq := S.integrable_log_qd hs hpr 0
  obtain ⟨ig, eg⟩ := S.log_gd_Qn hpr 0
  have hU : Measurable fun ω : Om ι κ n => ω.1 := by fun_prop
  have hO : Measurable fun ω : Om ι κ n => ω.2.1 := by fun_prop
  let T : ι × κ → Tr n → ℝ := fun m o => rw' (S.ppi o.2) (fun m => S.s m o.2) m o.1
  have hTm : ∀ m, Measurable (T m) := fun m => by
    have h1 := hs m
    have h2 : Measurable fun o : Tr n => S.qd S.s o.2 o.1 :=
      (S.measurable_qd hs).comp (f := fun o : Tr n => (o.2, o.1)) (by fun_prop)
    exact (((S.measurable_ppi m).comp measurable_snd).fun_mul
      ((measurable_gd 1).comp (measurable_fst.fun_sub (h1.comp measurable_snd)))).fun_div h2
  have hlog : ∀ ω : Om ι κ n, Real.log (T ω.1 ω.2.1) =
      (Real.log (S.ppi ω.2.1.2 ω.1) + Real.log (gd 1 (S.Qn Prod.fst 0 ω))) -
        Real.log (S.qd S.s ω.2.1.2 (S.Un S.s Prod.fst 0 ω)) := fun ω => by
    simp only [T, rw', hU0, hQ0, qd]
    rw [Real.log_div (mul_pos ((S.wts_ppi _).pos _) (gd_pos one_pos _)).ne'
      ((S.wts_ppi _).mix_pos _).ne', Real.log_mul ((S.wts_ppi _).pos _).ne' (gd_pos one_pos _).ne']
  have h := condEnt_le_of_test (μ := S.P) hU hO (F := T) hTm
    (fun m o => ((S.wts_ppi _).rw_pos _ _).le) (fun o => ((S.wts_ppi _).rw_sum _).le)
    (ae_of_all _ fun ω => (S.wts_ppi _).rw_pos _ _) (by
      simp only [hlog]; exact (S.integrable_Lpi.fun_add ig).fun_sub iq)
  simp only [hlog] at h
  rw [integral_sub (S.integrable_Lpi.fun_add ig) iq, integral_add S.integrable_Lpi ig, eg] at h
  unfold HM Lpi
  linarith

/-- **Noise replacement.** The gain in `H(M|·)` between the relay output and a probe-shifted output
is, up to `n R_ϑ(η)`, the difference of the two fresh-noise informations. -/
theorem replace (hT : GaussianT2) (S : Sys ι κ n) (hPD : Integrable (fun ω : Om ι κ n =>
      Real.log (S.PD ω.1 ω.2.1.2)) S.P) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1)) (l : ℝ) {η θ : ℝ} (hη : 0 ≤ η) (hθ0 : 0 < θ)
    (hθ : θ < 1 / 2) (hle : S.leak ≤ n * η) :
    S.HM - condEnt S.P (fun ω : Om ι κ n => ω.1)
        (fun ω => (√(1 + l ^ 2) • S.Un a pr l ω, ω.2.1.2)) ≤
      S.Inf a - S.Inf S.s + n * Rth θ η := by
  have h1 := S.shifted_upper hPD ha hpr l
  have h2 := S.fresh_lower hT hPD ha hpr l hη hle
  have h3 := S.fresh_upper hT hPD S.measurable_s (pr := Prod.fst) measurePreserving_fst 0 hη hθ0 hθ
    hle
  have h4 := S.HM_upper
  have h5 := (S.Inf_eq ha).2
  have h6 := (S.Inf_eq S.measurable_s).2
  rw [h5, h6]
  unfold Rth
  linarith

end Sys

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
