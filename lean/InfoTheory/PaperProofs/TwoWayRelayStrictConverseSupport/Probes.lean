import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Compare
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Coupling

/-! Two Gaussian probes: the conditional dependence of the messages is paid for by the information
that two noisy linear functions of the inputs add to the transcript. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

lemma dot_sub_right {n : ℕ} (x y z : V n) : dot x (y - z) = dot x y - dot x z := by
  rw [sub_eq_add_neg, dot_add_right, dot_neg_right]; ring

section Marg

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace ι] [DiscreteMeasurableSpace κ]
variable {𝒪 : Type*} [MeasurableSpace 𝒪] {U : Ω → ι × κ} {O : Ω → 𝒪} {Q : ι × κ → 𝒪 → ℝ}

omit [MeasurableSpace ι] [MeasurableSpace κ] [DiscreteMeasurableSpace ι]
  [DiscreteMeasurableSpace κ] in
lemma ofReal_sum' {M : Type*} [Fintype M] {f : M → ℝ} (h : ∀ m, 0 ≤ f m) :
    ENNReal.ofReal (∑ m, f m) = ∑ m, ENNReal.ofReal (f m) :=
  ENNReal.ofReal_sum_of_nonneg fun m _ => h m

theorem IsPost.fst (hQ : IsPost μ U O Q) :
    IsPost μ (fun ω => (U ω).1) O (fun i o => margA (fun m => Q m o) i) where
  meas i := Finset.measurable_sum _ fun j _ => hQ.meas _
  nonneg i o := Finset.sum_nonneg fun j _ => hQ.nonneg _ _
  sum_one o := by have h := hQ.sum_one o; rw [Fintype.sum_prod_type] at h; exact h
  disint h hh := by
    rw [hQ.disint (fun m o => h m.1 o) fun m => hh m.1]
    refine lintegral_congr fun ω => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold margA
    rw [ofReal_sum' fun j => hQ.nonneg _ _, Finset.sum_mul]

theorem IsPost.snd (hQ : IsPost μ U O Q) :
    IsPost μ (fun ω => (U ω).2) O (fun j o => margB (fun m => Q m o) j) where
  meas i := Finset.measurable_sum _ fun j _ => hQ.meas _
  nonneg i o := Finset.sum_nonneg fun j _ => hQ.nonneg _ _
  sum_one o := by have h := hQ.sum_one o; rw [Fintype.sum_prod_type_right] at h; exact h
  disint h hh := by
    rw [hQ.disint (fun m o => h m.2 o) fun m => hh m.2]
    refine lintegral_congr fun ω => ?_
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold margB
    rw [ofReal_sum' fun j => hQ.nonneg _ _, Finset.sum_mul]

end Marg

namespace Sys

variable {ι κ : Type*} {n : ℕ}
variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-! ### Posteriors after a probe -/

section Probe

variable {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
  {g : ι × κ → Tr n → T → ℝ} {B : ι × κ → Tr n → V n × V n → T}

/-- Joint law of messages, transcript and a probe with conditional density `g`. -/
theorem lintegral_probe (S : Sys ι κ n) (hg : ∀ m, Measurable fun p : Tr n × T => g m p.1 p.2)
    (hB : ∀ m, Measurable fun p : Tr n × (V n × V n) => B m p.1 p.2)
    (hker : ∀ m o (h : T → ℝ≥0∞), Measurable h →
      ∫⁻ w, h (B m o w) ∂(gg n) = ∫⁻ t, h t * ENNReal.ofReal (g m o t) ∂τ)
    {h : ι × κ → Tr n × T → ℝ≥0∞} (hh : ∀ m, Measurable (h m)) :
    ∫⁻ ω : Om ι κ n, h ω.1 (ω.2.1, B ω.1 ω.2.1 ω.2.2) ∂S.P =
      ∑ m, wt ι κ * ∫⁻ p : Tr n × T, h m p * ENNReal.ofReal (S.F m p.1 * g m p.1 p.2)
        ∂((volume : Measure (Tr n)).prod τ) := by
  have hhB : ∀ m, Measurable fun p : Tr n × (V n × V n) => h m (p.1, B m p.1 p.2) := fun m =>
    (hh m).comp (measurable_fst.prodMk (hB m))
  have hm : Measurable fun ω : Om ι κ n => h ω.1 (ω.2.1, B ω.1 ω.2.1 ω.2.2) :=
    measurable_msg hhB (g := fun ω => ω.2) (by fun_prop)
  rw [S.lintegral_P hm]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine congrArg (fun t => wt ι κ * t) ?_
  have hF : Measurable fun o => ENNReal.ofReal (S.F m o) := (S.measurable_F m).ennreal_ofReal
  have hj : Measurable fun p : (V n × V n) × Tr n =>
      h m (p.2, B m p.2 p.1) * ENNReal.ofReal (S.F m p.2) :=
    ((hhB m).comp measurable_swap).fun_mul (hF.comp measurable_snd)
  have hR : Measurable fun p : Tr n × T => h m p * ENNReal.ofReal (S.F m p.1 * g m p.1 p.2) :=
    (hh m).fun_mul (((S.measurable_F m).comp measurable_fst).fun_mul (hg m)).ennreal_ofReal
  refine (lintegral_lintegral_swap (μ := gg n) (ν := (volume : Measure (Tr n)))
    (f := fun w o => h m (o, B m o w) * ENNReal.ofReal (S.F m o)) hj.aemeasurable).trans ?_
  rw [lintegral_prod _ hR.aemeasurable]
  refine lintegral_congr fun o => ?_
  have h1 : Measurable fun t => h m (o, t) := (hh m).comp measurable_prodMk_left
  have hgo : Measurable fun t => g m o t := (hg m).comp measurable_prodMk_left
  have hc : Measurable fun w : V n × V n => h m (o, B m o w) := by
    have h3 : Measurable fun w : V n × V n => (o, w) := measurable_prodMk_left
    have h4 := Measurable.comp (g := fun p : Tr n × (V n × V n) => h m (p.1, B m p.1 p.2))
      (f := fun w : V n × V n => (o, w)) (hhB m) h3
    exact h4
  rw [lintegral_mul_const _ hc,
    hker m o (fun t => h m (o, t)) h1, ← lintegral_mul_const _ (h1.fun_mul hgo.ennreal_ofReal)]
  refine lintegral_congr fun t => ?_
  change _ = h m (o, t) * ENNReal.ofReal (S.F m o * g m o t)
  rw [ENNReal.ofReal_mul (S.F_pos m o).le]; ring

/-- Posterior of the messages given the transcript and a probe. -/
theorem isPost_probe (S : Sys ι κ n) (hg : ∀ m, Measurable fun p : Tr n × T => g m p.1 p.2)
    (hg0 : ∀ m o t, 0 < g m o t)
    (hB : ∀ m, Measurable fun p : Tr n × (V n × V n) => B m p.1 p.2)
    (hker : ∀ m o (h : T → ℝ≥0∞), Measurable h →
      ∫⁻ w, h (B m o w) ∂(gg n) = ∫⁻ t, h t * ENNReal.ofReal (g m o t) ∂τ) :
    IsPost S.P (fun ω : Om ι κ n => ω.1) (fun ω => (ω.2.1, B ω.1 ω.2.1 ω.2.2))
      (fun m p => S.F m p.1 * g m p.1 p.2 / ∑ k, S.F k p.1 * g k p.1 p.2) :=
  isPost_of_density (ρ := (volume : Measure (Tr n)).prod τ) (c := wt ι κ)
    (g := fun m p => S.F m p.1 * g m p.1 p.2)
    (fun m => ((S.measurable_F m).comp measurable_fst).fun_mul (hg m))
    (fun m p => mul_pos (S.F_pos _ _) (hg0 _ _ _)) fun _ hh => S.lintegral_probe hg hB hker hh

end Probe

/-- Posterior of the messages given the transcript. -/
noncomputable def pH (S : Sys ι κ n) (o : Tr n) (m : ι × κ) : ℝ := S.F m o / ∑ k, S.F k o

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace κ] in
lemma sumF_pos (S : Sys ι κ n) (o : Tr n) : 0 < ∑ k, S.F k o :=
  Finset.sum_pos (fun k _ => S.F_pos k o) Finset.univ_nonempty

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace κ] in
lemma wts_pH (S : Sys ι κ n) (o : Tr n) : Wts (S.pH o) where
  pos m := div_pos (S.F_pos m o) (S.sumF_pos o)
  sum := by unfold pH; rw [← Finset.sum_div]; exact div_self (S.sumF_pos o).ne'

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
@[fun_prop] lemma measurable_pH (S : Sys ι κ n) (m : ι × κ) : Measurable fun o => S.pH o m := by
  unfold pH; fun_prop

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace κ] in
/-- Normalization by the transcript density cancels. -/
lemma quot_eq (S : Sys ι κ n) (o : Tr n) (g : ι × κ → ℝ) (m : ι × κ) :
    S.F m o * g m / ∑ k, S.F k o * g k = S.pH o m * g m / ∑ k, S.pH o k * g k := by
  have h := (S.sumF_pos o).ne'
  have e : ∑ k, S.pH o k * g k = (∑ k, S.F k o * g k) / ∑ k, S.F k o := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by unfold pH; ring
  rw [e]
  unfold pH
  rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ h]

theorem isPost_H (S : Sys ι κ n) :
    IsPost S.P (fun ω : Om ι κ n => ω.1) (fun ω => ω.2.1) (fun m o => S.pH o m) :=
  isPost_of_density (ρ := volume) (c := wt ι κ) (g := S.F) S.measurable_F S.F_pos
    fun _ hh => S.lintegral_P' hh

variable {a : ι × κ → V n × V n → V n} {pr : V n × V n → V n}

/-- Observation of the transcript and one probe. -/
def O1 (a : ι × κ → V n × V n → V n) (pr : V n × V n → V n) (ω : Om ι κ n) : Tr n × V n :=
  (ω.2.1, a ω.1 ω.2.1.2 + pr ω.2.2)

omit [Nonempty ι] [Nonempty κ] in
lemma measurable_O1 (ha : ∀ m, Measurable (a m)) (hpr : Measurable pr) :
    Measurable (O1 a pr : Om ι κ n → _) := by
  have h1 : Measurable fun ω : Om ι κ n => a ω.1 ω.2.1.2 :=
    measurable_msg ha (g := fun ω : Om ι κ n => ω.2.1.2) (by fun_prop)
  have h0 : Measurable fun ω : Om ι κ n => ω.2.2 := by fun_prop
  have h2 : Measurable fun ω : Om ι κ n => pr ω.2.2 := hpr.comp h0
  have h3 : Measurable fun ω : Om ι κ n => ω.2.1 := by fun_prop
  have h4 := h3.prodMk (h1.fun_add h2)
  exact h4

/-- Posterior after one probe. -/
noncomputable def r1 (S : Sys ι κ n) (a : ι × κ → V n × V n → V n) (m : ι × κ) (p : Tr n × V n) : ℝ :=
  rw' (S.pH p.1) (fun m => a m p.1.2) m p.2

theorem isPost_O1 (S : Sys ι κ n) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1)) :
    IsPost S.P (fun ω : Om ι κ n => ω.1) (O1 a pr) (S.r1 a) := by
  have hprm := hpr.measurable
  have h := S.isPost_probe (T := V n) (τ := volume) (g := fun m o t => gd 1 (t - a m o.2))
    (B := fun m o w => a m o.2 + pr w)
    (fun m => by have := ha m; fun_prop) (fun m o t => gd_pos one_pos _)
    (fun m => by have := ha m; fun_prop) (fun m o h hh => by
      have h2 : Measurable fun z => h (a m o.2 + z) := by fun_prop
      rw [hpr.lintegral_comp h2, lintegral_gam_shift one_pos hh])
  have e : S.r1 a = fun m p => S.F m p.1 * gd 1 (p.2 - a m p.1.2) /
      ∑ k, S.F k p.1 * gd 1 (p.2 - a k p.1.2) := by
    funext m p
    rw [S.quot_eq p.1 (fun m => gd 1 (p.2 - a m p.1.2))]; rfl
  rw [e]; exact h

/-- Gain of one probe. -/
noncomputable def Jp (S : Sys ι κ n) (a : ι × κ → V n × V n → V n) (pr : V n × V n → V n) : ℝ :=
  S.HM - condEnt S.P (fun ω : Om ι κ n => ω.1) (O1 a pr)

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_mixH (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) :
    Measurable fun p : Tr n × V n => mix (S.pH p.1) (fun m => a m p.1.2) p.2 := by
  unfold mix
  refine Finset.measurable_sum _ fun m _ => ?_
  have h1 := ha m
  exact ((S.measurable_pH m).comp measurable_fst).fun_mul
    ((measurable_gd 1).comp (measurable_snd.fun_sub
      (h1.comp (measurable_snd.comp measurable_fst))))

lemma integrable_prN (S : Sys ι κ n) (hpr : MeasurePreserving pr (gg n) (gam n 1)) :
    Integrable (fun ω : Om ι κ n => nsq (pr ω.2.2)) S.P := by
  have hprm := hpr.measurable
  refine (S.nsq_base (g := fun ω : Om ι κ n => pr ω.2.2) (ζ := fun ω => pr ω.2.2) (by fun_prop) ?_
    (fun _ => rfl)).1
  unfold base
  exact hpr.comp (measurePreserving_snd.comp measurePreserving_snd)

lemma log_probe_int (S : Sys ι κ n) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1)) :
    Integrable (fun ω : Om ι κ n => Real.log (gd 1 (pr ω.2.2))) S.P ∧
    Integrable (fun ω : Om ι κ n => Real.log (mix (S.pH ω.2.1) (fun m => a m ω.2.1.2)
      (a ω.1 ω.2.1.2 + pr ω.2.2))) S.P := by
  have iN := S.integrable_prN hpr
  have i1 := (S.log_gd_int one_pos iN).1
  have hO := measurable_O1 (ι := ι) (κ := κ) ha hpr.measurable
  have hm := (S.measurable_mixH ha).comp hO
  have ip := S.isPost_H.integrable_log (by fun_prop) (by fun_prop)
  refine ⟨i1, integrable_of_between hm.log.aestronglyMeasurable
    ((ip.fun_sub (integrable_const (lz n 1))).fun_sub (iN.div_const 2))
    (integrable_const (-lz n 1)) (ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => (S.wts_pH _).log_mix_le _)⟩
  have := (S.wts_pH ω.2.1).le_log_mix (a := fun m => a m ω.2.1.2) ω.1 (a ω.1 ω.2.1.2 + pr ω.2.2)
  simp only [add_sub_cancel_left] at this
  exact this

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_mixH_add (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) (m : ι × κ) :
    Measurable fun p : Tr n × V n => mix (S.pH p.1) (fun m => a m p.1.2) (a m p.1.2 + p.2) := by
  have h1 := ha m
  have h0 : Measurable fun p : Tr n × V n => p.1.2 := by fun_prop
  have h2 : Measurable fun p : Tr n × V n => a m p.1.2 := h1.comp h0
  have h3 : Measurable fun p : Tr n × V n => (p.1, a m p.1.2 + p.2) :=
    measurable_fst.prodMk (h2.fun_add measurable_snd)
  have h4 := Measurable.comp (g := fun p : Tr n × V n => mix (S.pH p.1) (fun m => a m p.1.2) p.2)
    (f := fun p : Tr n × V n => (p.1, a m p.1.2 + p.2)) (S.measurable_mixH ha) h3
  exact h4

/-- Pointwise information gain of a probe. -/
noncomputable def Lp (S : Sys ι κ n) (a : ι × κ → V n × V n → V n) (pr : V n × V n → V n)
    (ω : Om ι κ n) : ℝ :=
  Real.log (gd 1 (pr ω.2.2)) -
    Real.log (mix (S.pH ω.2.1) (fun m => a m ω.2.1.2) (a ω.1 ω.2.1.2 + pr ω.2.2))

/-- Mean of the pointwise gain over the fresh noise. -/
noncomputable def psi (S : Sys ι κ n) (a : ι × κ → V n × V n → V n) (m : ι × κ) (o : Tr n) : ℝ :=
  ∫ z, (Real.log (gd 1 z) - Real.log (mix (S.pH o) (fun m => a m o.2) (a m o.2 + z))) ∂(gam n 1)

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_gain (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) (m : ι × κ) :
    Measurable fun p : Tr n × V n => Real.log (gd 1 p.2) -
      Real.log (mix (S.pH p.1) (fun m => a m p.1.2) (a m p.1.2 + p.2)) := by
  have h1 : Measurable fun p : Tr n × V n => gd 1 p.2 := (measurable_gd 1).comp measurable_snd
  exact h1.log.fun_sub (S.measurable_mixH_add ha m).log

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_psi (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) (m : ι × κ) :
    Measurable (S.psi a m) :=
  (S.measurable_gain ha m).stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_Lp (S : Sys ι κ n) (ha : ∀ m, Measurable (a m)) (hpr : Measurable pr) :
    Measurable (S.Lp a pr) := by
  have h0 : Measurable fun ω : Om ι κ n => ω.2.2 := by fun_prop
  have h2 : Measurable fun ω : Om ι κ n => (ω.2.1, pr ω.2.2) :=
    (by fun_prop : Measurable fun ω : Om ι κ n => ω.2.1).prodMk (hpr.comp h0)
  have h := measurable_msg (f := fun m (p : Tr n × V n) => Real.log (gd 1 p.2) -
    Real.log (mix (S.pH p.1) (fun m => a m p.1.2) (a m p.1.2 + p.2))) (S.measurable_gain ha) h2
  exact h

lemma Jp_log (S : Sys ι κ n) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1)) :
    Integrable (S.Lp a pr) S.P ∧ S.Jp a pr = ∫ ω, S.Lp a pr ω ∂S.P := by
  have hU : Measurable fun ω : Om ι κ n => ω.1 := by fun_prop
  have hO0 : Measurable fun ω : Om ι κ n => ω.2.1 := by fun_prop
  have hO := measurable_O1 (ι := ι) (κ := κ) ha hpr.measurable
  obtain ⟨i1, i2⟩ := S.log_probe_int ha hpr
  have ip := S.isPost_H.integrable_log hU hO0
  have e1 := S.isPost_H.condEnt_eq hU hO0
  have e2 := (S.isPost_O1 ha hpr).condEnt_eq hU hO
  have hLi : Integrable (S.Lp a pr) S.P := i1.fun_sub i2
  refine ⟨hLi, ?_⟩
  have hr : ∀ ω : Om ι κ n, Real.log (S.r1 a ω.1 (O1 a pr ω)) =
      Real.log (S.pH ω.2.1 ω.1) + S.Lp a pr ω := fun ω => by
    simp only [r1, rw', O1, add_sub_cancel_left, Lp]
    rw [Real.log_div (mul_pos ((S.wts_pH _).pos _) (gd_pos one_pos _)).ne'
      ((S.wts_pH _).mix_pos _).ne', Real.log_mul ((S.wts_pH _).pos _).ne' (gd_pos one_pos _).ne']
    ring
  unfold Jp HM
  rw [e1, e2]
  simp only [hr]
  rw [integral_add ip hLi]; ring

/-- The gain of a probe is a finite-input Gaussian information. -/
theorem Jp_eq (S : Sys ι κ n) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1)) :
    Integrable (fun ω : Om ι κ n => info (S.pH ω.2.1) (fun m => a m ω.2.1.2)) S.P ∧
      S.Jp a pr = ∫ ω : Om ι κ n, info (S.pH ω.2.1) (fun m => a m ω.2.1.2) ∂S.P := by
  have hU : Measurable fun ω : Om ι κ n => ω.1 := by fun_prop
  have hO0 : Measurable fun ω : Om ι κ n => ω.2.1 := by fun_prop
  obtain ⟨hLi, hJ⟩ := S.Jp_log ha hpr
  obtain ⟨j1, f1⟩ := S.fresh (S.measurable_Lp ha hpr.measurable) hLi
  have hin : ∀ ω : Om ι κ n, ∫ w, S.Lp a pr (ω.1, ω.2.1, w) ∂(gg n) = S.psi a ω.1 ω.2.1 := fun ω => by
    have hs : Measurable fun z : V n => (ω.2.1, z) := measurable_prodMk_left
    have hz : Measurable fun z : V n => Real.log (gd 1 z) -
        Real.log (mix (S.pH ω.2.1) (fun m => a m ω.2.1.2) (a ω.1 ω.2.1.2 + z)) :=
      Measurable.comp (g := fun p : Tr n × V n => Real.log (gd 1 p.2) -
        Real.log (mix (S.pH p.1) (fun m => a m p.1.2) (a ω.1 p.1.2 + p.2)))
        (f := fun z : V n => (ω.2.1, z)) (S.measurable_gain ha ω.1) hs
    exact mp_integral hpr hz
  simp only [hin] at j1 f1
  obtain ⟨j2, f2⟩ := S.isPost_H.tower hU hO0 (φ := fun m o => S.psi a m o) (S.measurable_psi ha) j1
  have e : ∀ ω : Om ι κ n, info (S.pH ω.2.1) (fun m => a m ω.2.1.2) =
    ∑ m, S.pH ω.2.1 m * S.psi a m ω.2.1 := fun ω => rfl
  simp only [e]
  exact ⟨j2, by rw [hJ, f1, f2]⟩

/-- Posterior variance after the probe, at the true observation. -/
noncomputable def pv (S : Sys ι κ n) (a : ι × κ → V n × V n → V n) (p : Tr n × V n) : ℝ :=
  pvar (S.pH p.1) (fun m => a m p.1.2) p.2

/-- Its mean over the fresh noise. -/
noncomputable def psv (S : Sys ι κ n) (a : ι × κ → V n × V n → V n) (m : ι × κ) (o : Tr n) : ℝ :=
  ∫ z, S.pv a (o, a m o.2 + z) ∂(gam n 1)

/-- Error of the posterior mean after the probe. -/
noncomputable def er (S : Sys ι κ n) (a : ι × κ → V n × V n → V n) (m : ι × κ)
    (p : Tr n × V n) : ℝ :=
  nsq (a m p.1.2 - mbar (S.pH p.1) (fun m => a m p.1.2) p.2)

lemma measurable_mbarH (S : Sys ι κ n) (ha : ∀ m, Measurable (a m))
    (hP1 : IsPost S.P (fun ω : Om ι κ n => ω.1) (O1 a pr) (S.r1 a)) :
    Measurable fun p : Tr n × V n => mbar (S.pH p.1) (fun m => a m p.1.2) p.2 := by
  have h0 : Measurable fun p : Tr n × V n => p.1.2 := by fun_prop
  have h := Finset.measurable_sum (f := fun m (p : Tr n × V n) => S.r1 a m p • a m p.1.2)
    Finset.univ fun m _ => (hP1.meas m).fun_smul ((ha m).comp h0)
  exact h

lemma measurable_er (S : Sys ι κ n) (ha : ∀ m, Measurable (a m))
    (hP1 : IsPost S.P (fun ω : Om ι κ n => ω.1) (O1 a pr) (S.r1 a)) (m : ι × κ) :
    Measurable (S.er a m) := by
  have h0 : Measurable fun p : Tr n × V n => p.1.2 := by fun_prop
  have h1 : Measurable fun p : Tr n × V n => a m p.1.2 := (ha m).comp h0
  exact measurable_nsq.comp (h1.fun_sub (S.measurable_mbarH ha hP1))

lemma measurable_pv (S : Sys ι κ n) (ha : ∀ m, Measurable (a m))
    (hP1 : IsPost S.P (fun ω : Om ι κ n => ω.1) (O1 a pr) (S.r1 a)) : Measurable (S.pv a) := by
  have h := Finset.measurable_sum (f := fun m (p : Tr n × V n) => S.r1 a m p * S.er a m p)
    Finset.univ fun m _ => (hP1.meas m).fun_mul (S.measurable_er ha hP1 m)
  exact h

lemma measurable_pv_add (S : Sys ι κ n) (ha : ∀ m, Measurable (a m))
    (hP1 : IsPost S.P (fun ω : Om ι κ n => ω.1) (O1 a pr) (S.r1 a)) (m : ι × κ) :
    Measurable fun p : Tr n × V n => S.pv a (p.1, a m p.1.2 + p.2) := by
  have h0 : Measurable fun p : Tr n × V n => p.1.2 := by fun_prop
  have h2 : Measurable fun p : Tr n × V n => a m p.1.2 := (ha m).comp h0
  have h3 : Measurable fun p : Tr n × V n => (p.1, a m p.1.2 + p.2) :=
    measurable_fst.prodMk (h2.fun_add measurable_snd)
  exact (S.measurable_pv ha hP1).comp h3

/-- The posterior mean minimizes the error; the error is integrable. -/
lemma er_int (S : Sys ι κ n) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1))
    (hi : Integrable (fun ω : Om ι κ n => nsq (a ω.1 ω.2.1.2)) S.P) :
    Integrable (fun ω : Om ι κ n => S.er a ω.1 (O1 a pr ω)) S.P := by
  have hU : Measurable fun ω : Om ι κ n => ω.1 := by fun_prop
  have hO := measurable_O1 (ι := ι) (κ := κ) ha hpr.measurable
  have hP1 := S.isPost_O1 ha hpr
  have h0 : Measurable fun p : Tr n × V n => p.1.2 := by fun_prop
  have ham : ∀ m, Measurable fun p : Tr n × V n => nsq (a m p.1.2) := fun m =>
    measurable_nsq.comp ((ha m).comp h0)
  obtain ⟨k1, -⟩ := hP1.tower hU hO (φ := fun m p => nsq (a m p.1.2)) ham hi
  have hmb := S.measurable_mbarH ha hP1
  have hmbi : Integrable (fun ω : Om ι κ n => nsq (mbar (S.pH (O1 a pr ω).1)
      (fun m => a m (O1 a pr ω).1.2) (O1 a pr ω).2)) S.P := by
    have hm := (measurable_nsq.comp hmb).comp hO
    refine k1.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h1 := pvar_add (a := fun m => a m (O1 a pr ω).1.2) (S.wts_pH (O1 a pr ω).1) (O1 a pr ω).2
    have h2 := pvar_nonneg (a := fun m => a m (O1 a pr ω).1.2) (S.wts_pH (O1 a pr ω).1) (O1 a pr ω).2
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    change _ ≤ ∑ k, rw' (S.pH (O1 a pr ω).1) (fun m => a m (O1 a pr ω).1.2) k (O1 a pr ω).2 *
      nsq (a k (O1 a pr ω).1.2)
    linarith
  have hem := measurable_eval_finite (S.measurable_er ha hP1) hU hO
  refine ((hi.const_mul 2).fun_add (hmbi.const_mul 2)).mono' hem.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  have hn : 0 ≤ S.er a ω.1 (O1 a pr ω) := nsq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact nsq_sub_le _ _

/-- The estimation error after a probe is at most twice the gain of the probe. -/
theorem er_le_Jp (hL : GaussianLogSobolev) (S : Sys ι κ n) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1))
    (hi : Integrable (fun ω : Om ι κ n => nsq (a ω.1 ω.2.1.2)) S.P) :
    ∫ ω : Om ι κ n, S.er a ω.1 (O1 a pr ω) ∂S.P ≤ 2 * S.Jp a pr := by
  have hU : Measurable fun ω : Om ι κ n => ω.1 := by fun_prop
  have hO0 : Measurable fun ω : Om ι κ n => ω.2.1 := by fun_prop
  have hO := measurable_O1 (ι := ι) (κ := κ) ha hpr.measurable
  have hP1 := S.isPost_O1 ha hpr
  obtain ⟨k2, e2⟩ := hP1.tower hU hO (φ := fun m p => S.er a m p) (S.measurable_er ha hP1)
    (S.er_int ha hpr hi)
  have hpv : ∀ ω : Om ι κ n, ∑ m, S.r1 a m (O1 a pr ω) * S.er a m (O1 a pr ω) =
    S.pv a (O1 a pr ω) := fun ω => rfl
  simp only [hpv] at k2 e2
  -- average over the fresh probe noise and over the posterior
  obtain ⟨j1, f1⟩ := S.fresh ((S.measurable_pv ha hP1).comp hO) k2
  have hin : ∀ ω : Om ι κ n, ∫ w : V n × V n, (S.pv a ∘ O1 a pr) (ω.1, ω.2.1, w) ∂(gg n) =
      S.psv a ω.1 ω.2.1 := fun ω => by
    have hs : Measurable fun z : V n => (ω.2.1, z) := measurable_prodMk_left
    have hz : Measurable fun z : V n => S.pv a (ω.2.1, a ω.1 ω.2.1.2 + z) :=
      Measurable.comp (g := fun p : Tr n × V n => S.pv a (p.1, a ω.1 p.1.2 + p.2))
        (f := fun z : V n => (ω.2.1, z)) (S.measurable_pv_add ha hP1 ω.1) hs
    exact mp_integral hpr hz
  simp only [hin] at j1 f1
  have hpsm : ∀ m, Measurable (S.psv a m) := fun m =>
    (S.measurable_pv_add ha hP1 m).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨j2, f2⟩ := S.isPost_H.tower hU hO0 (φ := fun m o => S.psv a m o) hpsm j1
  obtain ⟨j3, f3⟩ := S.Jp_eq ha hpr
  have f1' : ∫ ω : Om ι κ n, S.pv a (O1 a pr ω) ∂S.P =
    ∫ ω : Om ι κ n, S.psv a ω.1 ω.2.1 ∂S.P := f1
  rw [e2, f1', f2, f3, ← integral_const_mul]
  refine integral_mono j2 (j3.const_mul 2) fun ω => ?_
  have h := (pvar_le_info hL (S.wts_pH ω.2.1) fun m => a m ω.2.1.2).2
  exact h

/-- The estimation error after a probe, written out. -/
theorem pvar_le_Jp (hL : GaussianLogSobolev) (S : Sys ι κ n) (ha : ∀ m, Measurable (a m))
    (hpr : MeasurePreserving pr (gg n) (gam n 1))
    (hi : Integrable (fun ω : Om ι κ n => nsq (a ω.1 ω.2.1.2)) S.P) :
    Integrable (fun ω : Om ι κ n => nsq (a ω.1 ω.2.1.2 -
      mbar (S.pH ω.2.1) (fun m => a m ω.2.1.2) (a ω.1 ω.2.1.2 + pr ω.2.2))) S.P ∧
    ∫ ω : Om ι κ n, nsq (a ω.1 ω.2.1.2 -
      mbar (S.pH ω.2.1) (fun m => a m ω.2.1.2) (a ω.1 ω.2.1.2 + pr ω.2.2)) ∂S.P ≤
      2 * S.Jp a pr :=
  ⟨S.er_int ha hpr hi, S.er_le_Jp hL ha hpr hi⟩

end Sys

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
