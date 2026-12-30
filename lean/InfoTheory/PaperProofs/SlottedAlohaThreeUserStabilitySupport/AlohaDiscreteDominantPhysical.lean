import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.GeneralCollisionIdentity
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaStationaryContinuity
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Lean.Util.CollectAxioms

/-! The discrete dominant transition with independent integer arrival batches. -/

open MeasureTheory Filter Set unitInterval
open scoped BigOperators Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

abbrev AlohaDiscreteDominantQueues := Fin 2 → ℕ
abbrev AlohaDiscreteDominantBits := Bool × (Fin 2 → Bool)

def alohaDiscreteDominantBatch (A : Fin 2 → PMF ℕ) : Measure AlohaDiscreteDominantQueues :=
  Measure.pi (fun j => (A j).toMeasure)

instance (A : Fin 2 → PMF ℕ) : IsProbabilityMeasure (alohaDiscreteDominantBatch A) := by
  unfold alohaDiscreteDominantBatch
  infer_instance

def alohaDiscreteDominantQueueBatch (A : Fin 2 → PMF ℕ) (π : PMF AlohaDiscreteDominantQueues) :
    Measure (AlohaDiscreteDominantQueues × AlohaDiscreteDominantQueues) :=
  π.toMeasure.prod (alohaDiscreteDominantBatch A)

instance (A : Fin 2 → PMF ℕ) (π : PMF AlohaDiscreteDominantQueues) :
    IsProbabilityMeasure (alohaDiscreteDominantQueueBatch A π) := by
  unfold alohaDiscreteDominantQueueBatch
  infer_instance

def alohaDiscreteDominantUpdate (q : AlohaDiscreteDominantQueues)
    (z : AlohaDiscreteDominantQueues × AlohaDiscreteDominantBits) : AlohaDiscreteDominantQueues :=
  generalAlohaNextQueues Prod.fst Prod.snd ((q, z.1), z.2)

def alohaDiscreteDominantKernel (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I)
    (q : AlohaDiscreteDominantQueues) : PMF AlohaDiscreteDominantQueues :=
  ((alohaDiscreteDominantBatch A).prod (generalAlohaBitLaw p₁ p)).toPMF.map
    (alohaDiscreteDominantUpdate q)

def alohaDiscreteDominantIterate (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I) :
    ℕ → PMF AlohaDiscreteDominantQueues
  | 0 => PMF.pure 0
  | n + 1 => (alohaDiscreteDominantIterate A p₁ p n).bind (alohaDiscreteDominantKernel A p₁ p)

def alohaDiscreteDominantEmptyLaw (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I) (t : ℕ) :
    ProbabilityMeasure AlohaDiscreteDominantQueues :=
  ⟨(alohaDiscreteDominantIterate A p₁ p t).toMeasure, inferInstance⟩

theorem aloha_discrete_dominant_kernel_measure (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I)
    (q : AlohaDiscreteDominantQueues) :
    (alohaDiscreteDominantKernel A p₁ p q).toMeasure =
      ((alohaDiscreteDominantBatch A).prod (generalAlohaBitLaw p₁ p)).map
        (alohaDiscreteDominantUpdate q) := by
  rw [alohaDiscreteDominantKernel, ← PMF.toMeasure_map _ _ Measurable.of_discrete, Measure.toPMF_toMeasure]

/-- Mixing the conditional kernel over the queue law is the actual full
product-slot update. -/
theorem aloha_discrete_dominant_bind_measure (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I)
    (π : PMF AlohaDiscreteDominantQueues) :
    (π.bind (alohaDiscreteDominantKernel A p₁ p)).toMeasure =
      (generalAlohaSlotMeasure (alohaDiscreteDominantQueueBatch A π) p₁ p).map
        (generalAlohaNextQueues Prod.fst Prod.snd) := by
  let B := alohaDiscreteDominantBatch A
  let D := generalAlohaBitLaw p₁ p
  let e : (AlohaDiscreteDominantQueues × AlohaDiscreteDominantQueues) × AlohaDiscreteDominantBits ≃ᵐ
      AlohaDiscreteDominantQueues × (AlohaDiscreteDominantQueues × AlohaDiscreteDominantBits) :=
    MeasurableEquiv.prodAssoc
  let U := fun z : AlohaDiscreteDominantQueues × (AlohaDiscreteDominantQueues × AlohaDiscreteDominantBits) =>
    alohaDiscreteDominantUpdate z.1 z.2
  have hU : Measurable U := .of_discrete
  have hComp : U ∘ e = generalAlohaNextQueues Prod.fst Prod.snd := rfl
  have he : ((π.toMeasure.prod B).prod D).map e = π.toMeasure.prod (B.prod D) :=
    (measurePreserving_prodAssoc π.toMeasure B D).map_eq
  change (π.bind (alohaDiscreteDominantKernel A p₁ p)).toMeasure =
    ((π.toMeasure.prod B).prod D).map (generalAlohaNextQueues Prod.fst Prod.snd)
  rw [← hComp, ← Measure.map_map hU e.measurable, he]
  ext S hS
  rw [PMF.toMeasure_bind_apply _ _ _ hS, Measure.map_apply hU hS, Measure.prod_apply (hU hS),
    lintegral_countable']
  apply tsum_congr
  intro q
  rw [aloha_discrete_dominant_kernel_measure, Measure.map_apply Measurable.of_discrete hS,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
  rfl

/-- A finite-set indicator is a bounded continuous test on the discrete queue space.
The same argument applies to every queue event. -/
theorem aloha_discrete_dominant_event_limit (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I)
    (π : ProbabilityMeasure AlohaDiscreteDominantQueues)
    (hWeak : Tendsto (alohaDiscreteDominantEmptyLaw A p₁ p) atTop (𝓝 π))
    (S : Set AlohaDiscreteDominantQueues) :
    Tendsto (fun n => (alohaDiscreteDominantIterate A p₁ p n).toMeasure.real S) atTop
      (𝓝 ((π : Measure AlohaDiscreteDominantQueues).real S)) := by
  let F := S.indicator (fun _ => (1 : ℝ))
  let f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete F 1 (fun q => by
    by_cases hq : q ∈ S <;> simp [F, hq])
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak f
  have hS : MeasurableSet S := .of_discrete
  change Tendsto (fun n => ∫ q, F q ∂(alohaDiscreteDominantIterate A p₁ p n).toMeasure) atTop
    (𝓝 (∫ q, F q ∂(π : Measure AlohaDiscreteDominantQueues))) at h
  have hI (μ : Measure AlohaDiscreteDominantQueues) : (∫ q, F q ∂μ) = μ.real S :=
    integral_indicator_one hS
  simpa only [hI] using h

/-- A canonical empty-start weak limit gives an invariant law for the actual
discrete product slot, without a first moment assumption on the queues. -/
theorem aloha_discrete_dominant_stationary_of_weak (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I)
    (π : ProbabilityMeasure AlohaDiscreteDominantQueues)
    (hWeak : Tendsto (alohaDiscreteDominantEmptyLaw A p₁ p) atTop (𝓝 π)) :
    let ν := (π : Measure AlohaDiscreteDominantQueues).toPMF
    let μ := alohaDiscreteDominantQueueBatch A ν
    (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Prod.fst Prod.snd) =
      μ.map Prod.fst := by
  intro ν μ
  let P := alohaDiscreteDominantIterate A p₁ p
  let K := alohaDiscreteDominantKernel A p₁ p
  have hPoint (q : AlohaDiscreteDominantQueues) :
      Tendsto (fun n => (P n q).toReal) atTop (𝓝 ((ν q).toReal)) := by
    simpa only [P, ν, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Measure.toPMF_apply] using aloha_discrete_dominant_event_limit A p₁ p π hWeak {q}
  have hInv : ν.bind K = ν := by
    ext y
    apply (ENNReal.toReal_eq_toReal_iff' ((ν.bind K).apply_ne_top y) (ν.apply_ne_top y)).mp
    exact tendsto_nhds_unique
      (aloha_pmf_bind_tendsto_pointwise P ν (fun _ => K) K hPoint (fun _ _ => tendsto_const_nhds) y)
      ((hPoint y).comp (tendsto_add_atTop_nat 1))
  rw [← aloha_discrete_dominant_bind_measure A p₁ p ν, hInv]
  exact (measurePreserving_fst (μ := ν.toMeasure) (ν := alohaDiscreteDominantBatch A)).map_eq.symm

theorem aloha_discrete_dominant_batch_eval (A : Fin 2 → PMF ℕ) (j : Fin 2) :
    MeasurePreserving (Function.eval j) (alohaDiscreteDominantBatch A) (A j).toMeasure := by
  refine ⟨measurable_pi_apply j, ?_⟩
  rw [alohaDiscreteDominantBatch, Measure.pi_map_eval]
  simp

theorem aloha_discrete_dominant_arrival_eval (A : Fin 2 → PMF ℕ) (π : PMF AlohaDiscreteDominantQueues)
    (j : Fin 2) :
    MeasurePreserving (fun z : AlohaDiscreteDominantQueues × AlohaDiscreteDominantQueues => z.2 j)
      (alohaDiscreteDominantQueueBatch A π) (A j).toMeasure :=
  (aloha_discrete_dominant_batch_eval A j).comp
    (measurePreserving_snd (μ := π.toMeasure) (ν := alohaDiscreteDominantBatch A))

/-- Independent positive-mean arrivals have positive joint arrival probability. -/
theorem aloha_discrete_dominant_joint_arrivals (A : Fin 2 → PMF ℕ) (π : PMF AlohaDiscreteDominantQueues)
    (hPos : ∀ j, 0 < ∫ n : ℕ, (n : ℝ) ∂(A j).toMeasure) :
    alohaDiscreteDominantQueueBatch A π {z | 0 < z.2 0 ∧ 0 < z.2 1} ≠ 0 := by
  have hn (j : Fin 2) : (A j).toMeasure (Ioi 0) ≠ 0 := by
    intro h
    have hz : ∀ᵐ n ∂(A j).toMeasure, (n : ℕ) = 0 := by
      rw [ae_iff]
      exact (show {n : ℕ | ¬ n = 0} = Ioi 0 by ext n; simp [Nat.pos_iff_ne_zero]) ▸ h
    have hr : (∫ n : ℕ, (n : ℝ) ∂(A j).toMeasure) = 0 := by
      rw [← integral_zero (μ := (A j).toMeasure) (G := ℝ)]
      exact integral_congr_ae (hz.mono fun n h => by simp [h])
    exact (hPos j).ne' hr
  let S : Set AlohaDiscreteDominantQueues := Set.univ.pi (fun _ => Ioi (0 : ℕ))
  have hS : (Prod.snd : AlohaDiscreteDominantQueues × AlohaDiscreteDominantQueues → _) ⁻¹' S =
      {z | 0 < z.2 0 ∧ 0 < z.2 1} := by
    ext z
    simp only [preimage, S, mem_univ_pi, mem_Ioi, mem_ofPred_eq]
    exact ⟨fun h => ⟨h 0, h 1⟩, fun h j => by fin_cases j; exacts [h.1, h.2]⟩
  rw [alohaDiscreteDominantQueueBatch, ← hS,
    ← Measure.map_apply measurable_snd (show MeasurableSet S from .of_discrete),
    (measurePreserving_snd (μ := π.toMeasure) (ν := alohaDiscreteDominantBatch A)).map_eq,
    alohaDiscreteDominantBatch]
  dsimp only [S]
  rw [Measure.pi_pi, Fin.prod_univ_two]
  exact mul_ne_zero (hn 0) (hn 1)

/-- Independent zero-mean arrivals keep the corresponding queue empty in
the canonical weak limit from empty. -/
theorem aloha_discrete_dominant_zero_rate_empty (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I)
    (π : ProbabilityMeasure AlohaDiscreteDominantQueues)
    (hWeak : Tendsto (alohaDiscreteDominantEmptyLaw A p₁ p) atTop (𝓝 π))
    (j : Fin 2) (hi : Integrable (fun n : ℕ => (n : ℝ)) (A j).toMeasure)
    (hzero : (∫ n : ℕ, (n : ℝ) ∂(A j).toMeasure) = 0) :
    ∀ᵐ q ∂(π : Measure AlohaDiscreteDominantQueues), q j = 0 := by
  have ha : ∀ᵐ n ∂(A j).toMeasure, n = 0 := by
    have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
      (fun n : ℕ => Nat.cast_nonneg (α := ℝ) n)) hi).mp hzero
    exact hz.mono fun n hn => by
      change (n : ℝ) = 0 at hn
      exact_mod_cast hn
  let P := alohaDiscreteDominantIterate A p₁ p
  let S : Set AlohaDiscreteDominantQueues := {q | q j ≠ 0}
  have hS : MeasurableSet S := .of_discrete
  have hstep (t : ℕ) (hprev : ∀ᵐ q ∂(P t).toMeasure, q j = 0) :
      ∀ᵐ q ∂(P (t + 1)).toMeasure, q j = 0 := by
    let μ := alohaDiscreteDominantQueueBatch A (P t)
    let M := generalAlohaSlotMeasure μ p₁ p
    have hQ := (measurePreserving_fst (μ := (P t).toMeasure)
      (ν := alohaDiscreteDominantBatch A)).quasiMeasurePreserving.ae hprev
    have hA := (aloha_discrete_dominant_arrival_eval A (P t) j).quasiMeasurePreserving.ae ha
    have hfirst := (measurePreserving_fst (μ := μ) (ν := generalAlohaBitLaw p₁ p)).quasiMeasurePreserving
    have huv : ∀ᵐ z ∂M, generalAlohaNextQueues Prod.fst Prod.snd z j = 0 := by
      filter_upwards [hfirst.ae hQ, hfirst.ae hA] with z hz₁ hz₂
      have h₁ : z.1.1 j = 0 := hz₁
      have h₂ : z.1.2 j = 0 := hz₂
      simp [generalAlohaNextQueues, h₁, h₂]
    rw [ae_iff]
    change (P (t+1)).toMeasure S = 0
    rw [show P (t+1) = (P t).bind (alohaDiscreteDominantKernel A p₁ p) from rfl,
      aloha_discrete_dominant_bind_measure, Measure.map_apply Measurable.of_discrete hS]
    exact ae_iff.mp huv
  have hAll (t : ℕ) : ∀ᵐ q ∂(P t).toMeasure, q j = 0 := by
    induction t with
    | zero =>
      change ∀ᵐ q ∂(PMF.pure (0 : AlohaDiscreteDominantQueues)).toMeasure, q j = 0
      rw [PMF.toMeasure_pure, ae_dirac_iff (show MeasurableSet {q : AlohaDiscreteDominantQueues | q j = 0} from .of_discrete)]
      rfl
    | succ t ih => exact hstep t ih
  have hlim := aloha_discrete_dominant_event_limit A p₁ p π hWeak S
  have hconst : (fun t => (P t).toMeasure.real S) = fun _ => 0 := by
    funext t
    simp only [measureReal_def, show (P t).toMeasure S = 0 from ae_iff.mp (hAll t), ENNReal.toReal_zero]
  change Tendsto (fun t => (P t).toMeasure.real S) atTop (𝓝 ((π : Measure AlohaDiscreteDominantQueues).real S)) at hlim
  rw [hconst] at hlim
  have hz := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [ae_iff]
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)

open Lean Elab Command in
run_cmd do
  for n in [``aloha_discrete_dominant_kernel_measure, ``aloha_discrete_dominant_bind_measure,
      ``aloha_discrete_dominant_event_limit, ``aloha_discrete_dominant_stationary_of_weak,
      ``aloha_discrete_dominant_batch_eval, ``aloha_discrete_dominant_arrival_eval,
      ``aloha_discrete_dominant_joint_arrivals, ``aloha_discrete_dominant_zero_rate_empty] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
