import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Cuts

/-! Exchange of the two terminals. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace Sys

variable {ι κ : Type*} {n : ℕ}

/-- The exchange map on the sample space. -/
def swO (ω : Om ι κ n) : Om κ ι n := (ω.1.swap, (ω.2.1.1, ω.2.1.2.swap), ω.2.2.swap)

lemma G_swap (S : Sys ι κ n) (y : V n) (d : V n × V n) : S.swap.G y d.swap = S.G y d := by
  simp only [G, swap, Prod.fst_swap, Prod.snd_swap]; ring

lemma s_swap (S : Sys ι κ n) (m : ι × κ) (d : V n × V n) : S.swap.s m.swap d.swap = S.s m d := by
  simp [s, swap, add_comm]

lemma F_swap (S : Sys ι κ n) (m : ι × κ) (o : Tr n) :
    S.swap.F m.swap (o.1, o.2.swap) = S.F m o := by
  simp only [F, G_swap, s_swap]

variable [MeasurableSpace ι] [MeasurableSpace κ]

@[fun_prop] lemma measurable_swO : Measurable (swO : Om ι κ n → Om κ ι n) := by
  unfold swO; fun_prop

variable [Fintype ι] [Nonempty ι] [DiscreteMeasurableSpace ι]
  [Fintype κ] [Nonempty κ] [DiscreteMeasurableSpace κ]

theorem P_swap (S : Sys ι κ n) : S.swap.P = S.P.map swO := by
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  have hh' : Measurable fun ω : Om ι κ n => h (swO ω) := hh.comp measurable_swO
  rw [lintegral_map hh measurable_swO, S.swap.lintegral_P hh, S.lintegral_P hh',
    ← (Equiv.prodComm ι κ).sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hw : wt κ ι = wt ι κ := by unfold wt; rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
  rw [hw]
  congr 1
  have hsw : MeasurePreserving (Prod.swap : V n × V n → V n × V n)
      ((gam n 1).prod (gam n 1)) ((gam n 1).prod (gam n 1)) := Measure.measurePreserving_swap
  have ho : MeasurePreserving (Prod.map id Prod.swap : Tr n → Tr n) volume volume :=
    (MeasurePreserving.id (volume : Measure (V n))).prod
      (Measure.measurePreserving_swap (μ := (volume : Measure (V n))) (ν := volume))
  have hin : ∀ w : V n × V n, ∫⁻ o : Tr n, h (m.swap, o, w.swap) * ENNReal.ofReal (S.swap.F m.swap o) =
      ∫⁻ o : Tr n, h (swO (m, o, w)) * ENNReal.ofReal (S.F m o) := by
    intro w
    have hm : Measurable fun o : Tr n => h (m.swap, o, w.swap) * ENNReal.ofReal (S.swap.F m.swap o) := by
      fun_prop
    rw [← ho.lintegral_comp hm]
    exact lintegral_congr fun o =>
      congrArg (fun t => h (swO (m, o, w)) * ENNReal.ofReal t) (S.F_swap m o)
  have hm2 : Measurable fun w : V n × V n =>
      ∫⁻ o : Tr n, h (m.swap, o, w) * ENNReal.ofReal (S.swap.F m.swap o) := by
    refine Measurable.lintegral_prod_right' (f := fun p : (V n × V n) × Tr n =>
      h (m.swap, p.2, p.1) * ENNReal.ofReal (S.swap.F m.swap p.2)) ?_
    fun_prop
  change ∫⁻ w, (∫⁻ o : Tr n, h (m.swap, o, w) * ENNReal.ofReal (S.swap.F m.swap o))
    ∂((gam n 1).prod (gam n 1)) = _
  rw [← hsw.lintegral_comp hm2]
  exact lintegral_congr hin

lemma integral_swap (S : Sys ι κ n) {f : Om κ ι n → ℝ} (hf : Measurable f) :
    ∫ ω, f ω ∂S.swap.P = ∫ ω, f (swO ω) ∂S.P := by
  rw [P_swap, integral_map measurable_swO.aemeasurable hf.aestronglyMeasurable]

lemma integrable_swap (S : Sys ι κ n) {f : Om κ ι n → ℝ} (hf : Measurable f) :
    Integrable f S.swap.P ↔ Integrable (fun ω => f (swO ω)) S.P := by
  rw [P_swap, integrable_map_measure hf.aestronglyMeasurable measurable_swO.aemeasurable]; rfl

lemma ae_swap (S : Sys ι κ n) {p : Om κ ι n → Prop} (h : ∀ᵐ ω ∂S.swap.P, p ω) :
    ∀ᵐ ω ∂S.P, p (swO ω) := by
  rw [P_swap] at h
  exact ae_of_ae_map measurable_swO.aemeasurable h

lemma condEnt_swap (S : Sys ι κ n) {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {β : Type*} [MeasurableSpace β] {U : Om κ ι n → α}
    {O : Om κ ι n → β} (hU : Measurable U) (hO : Measurable O) :
    condEnt S.swap.P U O = condEnt S.P (fun ω => U (swO ω)) (fun ω => O (swO ω)) := by
  have : IsProbabilityMeasure (S.P.map swO) := by rw [← P_swap]; infer_instance
  have h := condEnt_map (ν := S.P) (f := swO) measurable_swO hU hO
  rw [← h]
  congr 1
  exact S.P_swap

lemma IB_swap (S : Sys ι κ n) : S.swap.IB = S.IA := by
  unfold IB IA
  rw [S.condEnt_swap (by fun_prop) (by fun_prop)]
  rfl

lemma IA_swap (S : Sys ι κ n) : S.swap.IA = S.IB := by
  unfold IB IA
  rw [S.condEnt_swap (by fun_prop) (by fun_prop)]
  rfl

lemma deficit_swap (S : Sys ι κ n) (s : ℝ) : S.swap.deficit s = S.deficit s := by
  unfold deficit; rw [IA_swap, IB_swap, min_comm]

lemma HM_swap (S : Sys ι κ n) : S.swap.HM = S.HM := by
  unfold HM
  rw [S.condEnt_swap (by fun_prop) (by fun_prop)]
  change condEnt S.P (fun ω => (Equiv.prodComm ι κ) ω.1)
    (fun ω => (ω.2.1.1, ω.2.1.2.swap)) = _
  rw [condEnt_equiv (by fun_prop) (by fun_prop)]
  apply le_antisymm
  · exact condEnt_le_comp (μ := S.P) (U := fun ω : Om ι κ n => ω.1)
      (O := fun ω : Om ι κ n => (ω.2.1.1, ω.2.1.2.swap)) (by fun_prop) (by fun_prop)
      (f := fun p : Tr n => (p.1, p.2.swap)) (by fun_prop)
  · exact condEnt_le_comp (μ := S.P) (U := fun ω : Om ι κ n => ω.1)
      (O := fun ω : Om ι κ n => ω.2.1) (by fun_prop) (by fun_prop)
      (f := fun p : Tr n => (p.1, p.2.swap)) (by fun_prop)

lemma Pow.swap {S : Sys ι κ n} {s : ℝ} (h : S.Pow s) : S.swap.Pow s where
  pos := h.pos
  iA := (S.integrable_swap (by fun_prop)).mpr h.iB
  iB := (S.integrable_swap (by fun_prop)).mpr h.iA
  iR := (S.integrable_swap (by fun_prop)).mpr h.iR
  eA := by rw [S.integral_swap (by fun_prop)]; exact h.eB
  eB := by rw [S.integral_swap (by fun_prop)]; exact h.eA
  eR := by rw [S.integral_swap (by fun_prop)]; exact h.eR

lemma rho_swap (S : Sys ι κ n) : S.swap.rho = S.rho := by
  unfold rho
  rw [S.integral_swap (by unfold dot; fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp [swO, Sys.swap, dot_comm]

end Sys

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
