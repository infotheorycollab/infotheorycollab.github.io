import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDiscreteDominantPhysical
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDiscreteDominantRate
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQuadrantBridge
import Lean.Util.CollectAxioms

/-! The actual interior bit-sampled pair kernel and its dominant service. -/

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped BigOperators Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

def alohaDiscreteDominantPair (q : AlohaDiscreteDominantQueues) : ℕ × ℕ := (q 0, q 1)

private def interiorBitTriple (b : AlohaDiscreteDominantBits) : Bool × Bool × Bool :=
  (b.1, (b.2 0, b.2 1))

private theorem interior_bernoulli_singleton_real (p : I) (b : Bool) :
    (bernoulliMeasure true false p).real {b} = if b then (p : ℝ) else 1 - (p : ℝ) := by
  cases b <;> simp [bernoulliMeasure_real_apply p (measurableSet_singleton _),
    unitInterval.coe_toNNReal, unitInterval.symm]

private theorem interior_bit_law (P : Params3) (p₁ : I) (p : Fin 2 → I)
    (h₁ : (p₁ : ℝ) = P.p1) (h₂ : (p 0 : ℝ) = P.p2) (h₃ : (p 1 : ℝ) = P.p3) :
    (generalAlohaBitLaw p₁ p).map interiorBitTriple = (alohaAccessBitsLaw P).toMeasure := by
  have hOrd := (measurePreserving_piFinTwo (fun i => bernoulliMeasure true false (p i))).map_eq
  change (ordinaryAlohaBitLaw p).map (fun b : Fin 2 → Bool => (b 0, b 1)) =
    (bernoulliMeasure true false (p 0)).prod (bernoulliMeasure true false (p 1)) at hOrd
  change ((bernoulliMeasure true false p₁).prod (ordinaryAlohaBitLaw p)).map
      (Prod.map id fun b => (b 0, b 1)) = _
  rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id, hOrd]
  apply Measure.ext_of_singleton
  intro b
  have hSingle : ({b} : Set (Bool × Bool × Bool)) = {b.1} ×ˢ ({b.2.1} ×ˢ {b.2.2}) := by
    ext z
    simp [Prod.ext_iff]
  have hmass : ((alohaAccessBitsLaw P).toMeasure {b}).toReal =
      (if b.1 then P.p1 else 1 - P.p1) * (if b.2.1 then P.p2 else 1 - P.p2) *
        (if b.2.2 then P.p3 else 1 - P.p3) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change (ENNReal.ofReal ((if b.1 then P.p1 else 1 - P.p1) *
      (if b.2.1 then P.p2 else 1 - P.p2) * (if b.2.2 then P.p3 else 1 - P.p3))).toReal = _
    apply ENNReal.toReal_ofReal
    exact mul_nonneg (mul_nonneg (ite_nonneg P.hp1_nonneg (sub_nonneg.mpr P.hp1_lt.le))
      (ite_nonneg P.hp2_pos.le (sub_nonneg.mpr P.hp2_lt.le)))
      (ite_nonneg P.hp3_pos.le (sub_nonneg.mpr P.hp3_lt.le))
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [hmass, hSingle, Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul]
  change (bernoulliMeasure true false p₁).real {b.1} *
    ((bernoulliMeasure true false (p 0)).real {b.2.1} *
      (bernoulliMeasure true false (p 1)).real {b.2.2}) = _
  rw [interior_bernoulli_singleton_real, interior_bernoulli_singleton_real,
    interior_bernoulli_singleton_real, h₁, h₂, h₃, mul_assoc]

private theorem interior_pair_measure {X Y : Type*} [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P : PMF X) (Q : PMF Y) :
    (P.bind (fun x => Q.map (Prod.mk x))).toMeasure = P.toMeasure.prod Q.toMeasure := by
  ext S hS
  rw [PMF.toMeasure_bind_apply _ _ _ hS, Measure.prod_apply hS, lintegral_countable']
  apply tsum_congr
  intro x
  rw [← PMF.toMeasure_map _ _ measurable_prodMk_left, Measure.map_apply measurable_prodMk_left hS,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

private theorem interior_pair_slot_measure (P : Params3) (A₂ A₃ : PMF ℕ) (q : ℕ × ℕ) :
    (alohaAccessBitSlotLaw P A₂ A₃ q).toMeasure =
      ((alohaAccessBitsLaw P).toMeasure.prod (A₂.toMeasure.prod A₃.toMeasure)).map
        (fun b : (Bool × Bool × Bool) × (ℕ × ℕ) =>
          let d := alohaDepartureFromBits q b.1
          (q.1 - (if d = 1 then 1 else 0) + b.2.1, q.2 - (if d = 2 then 1 else 0) + b.2.2)) := by
  let C := A₂.bind (fun a => A₃.map (Prod.mk a))
  let M := (alohaAccessBitsLaw P).bind (fun b => C.map (Prod.mk b))
  let F := fun b : (Bool × Bool × Bool) × (ℕ × ℕ) =>
    let d := alohaDepartureFromBits q b.1
    (q.1 - (if d = 1 then 1 else 0) + b.2.1, q.2 - (if d = 2 then 1 else 0) + b.2.2)
  have hM : M.toMeasure = (alohaAccessBitsLaw P).toMeasure.prod (A₂.toMeasure.prod A₃.toMeasure) := by
    rw [show M.toMeasure = (alohaAccessBitsLaw P).toMeasure.prod C.toMeasure from interior_pair_measure _ _,
      show C.toMeasure = A₂.toMeasure.prod A₃.toMeasure from interior_pair_measure _ _]
  have hK : M.map F = alohaAccessBitSlotLaw P A₂ A₃ q := by
    unfold M C alohaAccessBitSlotLaw
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl
  exact (congrArg PMF.toMeasure hK).symm.trans
    ((PMF.toMeasure_map F M Measurable.of_discrete).symm.trans (congrArg (Measure.map F) hM))

private theorem interior_update_transport (q : AlohaDiscreteDominantQueues)
    (z : AlohaDiscreteDominantQueues × AlohaDiscreteDominantBits) :
    alohaDiscreteDominantPair (alohaDiscreteDominantUpdate q z) =
      let d := alohaDepartureFromBits (alohaDiscreteDominantPair q) (interiorBitTriple z.2)
      (q 0 - (if d = 1 then 1 else 0) + z.1 0, q 1 - (if d = 2 then 1 else 0) + z.1 1) := by
  have hU : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hpair : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have h10 := h01.symm
  have hp01 : (0 : Fin 3) ≠ 1 := by decide
  have hp02 : (0 : Fin 3) ≠ 2 := by decide
  have hp12 : (1 : Fin 3) ≠ 2 := by decide
  have hp21 := hp12.symm
  cases hd : z.2.1 <;> cases h₂ : z.2.2 0 <;> cases h₃ : z.2.2 1 <;>
    by_cases hq₂ : q 0 = 0 <;> by_cases hq₃ : q 1 = 0 <;>
    simp [alohaDiscreteDominantPair, alohaDiscreteDominantUpdate, generalAlohaNextQueues,
      generalAlohaDeparture, ordinaryAlohaAttempts, interiorBitTriple, alohaDepartureFromBits,
      hU, Finset.filter_insert, Finset.filter_singleton, h01, h10, hpair, hp01, hp02, hp12, hp21, hd, h₂, h₃, hq₂, hq₃, Nat.pos_iff_ne_zero]

/-- The canonical physical kernel and the interior pair kernel give the
same one-slot queue law, with the same independent arrivals and bits. -/
theorem aloha_discrete_dominant_interior_kernel (P : Params3) (A : Fin 2 → PMF ℕ)
    (p₁ : I) (p : Fin 2 → I) (h₁ : (p₁ : ℝ) = P.p1)
    (h₂ : (p 0 : ℝ) = P.p2) (h₃ : (p 1 : ℝ) = P.p3) (q : AlohaDiscreteDominantQueues) :
    (alohaDiscreteDominantKernel A p₁ p q).map alohaDiscreteDominantPair =
      alohaAccessBitSlotLaw P (A 0) (A 1) (alohaDiscreteDominantPair q) := by
  let B := alohaDiscreteDominantBatch A
  let D := generalAlohaBitLaw p₁ p
  let F := fun b : (Bool × Bool × Bool) × (ℕ × ℕ) =>
    let d := alohaDepartureFromBits (alohaDiscreteDominantPair q) b.1
    (q 0 - (if d = 1 then 1 else 0) + b.2.1, q 1 - (if d = 2 then 1 else 0) + b.2.2)
  let e := Prod.swap ∘ Prod.map alohaDiscreteDominantPair interiorBitTriple
  have hem : Measurable e := .of_discrete
  have hB : B.map alohaDiscreteDominantPair = (A 0).toMeasure.prod (A 1).toMeasure :=
    (measurePreserving_piFinTwo (fun j => (A j).toMeasure)).map_eq
  have hD : D.map interiorBitTriple = (alohaAccessBitsLaw P).toMeasure :=
    interior_bit_law P p₁ p h₁ h₂ h₃
  have he : (B.prod D).map e = (alohaAccessBitsLaw P).toMeasure.prod ((A 0).toMeasure.prod (A 1).toMeasure) := by
    unfold e
    rw [← Measure.map_map measurable_swap Measurable.of_discrete,
      ← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete, hB, hD,
      (Measure.measurePreserving_swap (μ := (A 0).toMeasure.prod (A 1).toMeasure)
        (ν := (alohaAccessBitsLaw P).toMeasure)).map_eq]
  have hEq : alohaDiscreteDominantPair ∘ alohaDiscreteDominantUpdate q = F ∘ e :=
    funext (interior_update_transport q)
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete, aloha_discrete_dominant_kernel_measure,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete, hEq,
    ← Measure.map_map Measurable.of_discrete hem, he]
  exact (interior_pair_slot_measure P (A 0) (A 1) (alohaDiscreteDominantPair q)).symm

/-- The actual empty-start weak limit supplies exactly the invariant pair
PMF consumed by the interior covariance theorem. -/
theorem aloha_discrete_dominant_interior_invariant (P : Params3) (A : Fin 2 → PMF ℕ)
    (p₁ : I) (p : Fin 2 → I) (h₁ : (p₁ : ℝ) = P.p1)
    (h₂ : (p 0 : ℝ) = P.p2) (h₃ : (p 1 : ℝ) = P.p3)
    (π : ProbabilityMeasure AlohaDiscreteDominantQueues)
    (hWeak : Tendsto (alohaDiscreteDominantEmptyLaw A p₁ p) atTop (𝓝 π)) :
    let ν := ((π : Measure AlohaDiscreteDominantQueues).toPMF).map alohaDiscreteDominantPair
    ν.bind (alohaAccessBitSlotLaw P (A 0) (A 1)) = ν := by
  let ρ := (π : Measure AlohaDiscreteDominantQueues).toPMF
  let μ := alohaDiscreteDominantQueueBatch A ρ
  let K := alohaDiscreteDominantKernel A p₁ p
  intro ν
  have hinv : ρ.bind K = ρ := by
    apply PMF.toMeasure_injective
    rw [show (ρ.bind K).toMeasure = _ from aloha_discrete_dominant_bind_measure A p₁ p ρ,
      aloha_discrete_dominant_stationary_of_weak A p₁ p π hWeak]
    exact (measurePreserving_fst (μ := ρ.toMeasure) (ν := alohaDiscreteDominantBatch A)).map_eq
  change (ρ.map alohaDiscreteDominantPair).bind (alohaAccessBitSlotLaw P (A 0) (A 1)) =
    ρ.map alohaDiscreteDominantPair
  rw [PMF.bind_map, ← hinv]
  rw [PMF.map_bind]
  congr 1
  funext q
  exact (aloha_discrete_dominant_interior_kernel P A p₁ p h₁ h₂ h₃ q).symm

open Lean Elab Command in
run_cmd do
  for n in [``aloha_discrete_dominant_interior_kernel, ``aloha_discrete_dominant_interior_invariant] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
