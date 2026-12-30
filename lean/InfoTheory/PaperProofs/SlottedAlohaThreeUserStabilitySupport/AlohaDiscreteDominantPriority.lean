import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDiscreteDominantRate
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDiscreteDominantDeadlock
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDiscreteDominantPhysical
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceOperationalRegion
import Lean.Util.CollectAxioms

/-! Transport from the physical dominant slot to either priority face. -/

open MeasureTheory ProbabilityTheory Set Finset Filter unitInterval
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def priorityPair {X : Type*} (i j : Fin 2) (q : Fin 2 → X) : X × X := (q i, q j)

private theorem priority_pair_measure {X : Type*} [MeasurableSpace X]
    (m : Fin 2 → Measure X) [∀ k, SigmaFinite (m k)] (i j : Fin 2) (hij : i ≠ j) :
    MeasurePreserving (priorityPair i j) (Measure.pi m) ((m i).prod (m j)) := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact measurePreserving_piFinTwo m
  · exact (Measure.measurePreserving_swap (μ := m 0) (ν := m 1)).comp (measurePreserving_piFinTwo m)
  · exact False.elim (hij rfl)

private theorem priority_prod_map {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W]
    {μ : Measure X} {ν : Measure Y} {μ' : Measure Z} {ν' : Measure W}
    [SFinite ν] [SFinite ν']
    {f : X → Z} {g : Y → W} (hf : MeasurePreserving f μ μ') (hg : MeasurePreserving g ν ν') :
    MeasurePreserving (Prod.map f g) (μ.prod ν) (μ'.prod ν') := by
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
  rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable, hf.map_eq, hg.map_eq]

private def priorityPhysicalAccess (p₁ : I) (p : Fin 2 → I) (j : Fin 2)
    (h₁ : (p₁ : ℝ) < 1) (hj₀ : 0 < (p j : ℝ)) (hj₁ : (p j : ℝ) < 1) : PriorityFaceAccess :=
  ⟨unitInterval.symm p₁, p j, sub_pos.mpr h₁, hj₀, hj₁⟩

private theorem priority_bits_measure (p₁ : I) (p : Fin 2 → I) (j : Fin 2)
    (h₁ : (p₁ : ℝ) < 1) (hj₀ : 0 < (p j : ℝ)) (hj₁ : (p j : ℝ) < 1) :
    MeasurePreserving (fun b : AlohaDiscreteDominantBits => (!b.1, b.2 j))
      (generalAlohaBitLaw p₁ p) (priorityAccessMeasure (priorityPhysicalAccess p₁ p j h₁ hj₀ hj₁)) := by
  let J := fun k => bernoulliMeasure true false (p k)
  have hJ : MeasurePreserving (Function.eval j) (ordinaryAlohaBitLaw p) (J j) := by
    refine ⟨measurable_pi_apply j, ?_⟩
    rw [ordinaryAlohaBitLaw, Measure.pi_map_eval]
    simp [J]
  have hn : MeasurePreserving Bool.not (bernoulliMeasure true false p₁)
      (bernoulliMeasure true false (unitInterval.symm p₁)) := by
    refine ⟨Measurable.of_discrete, ?_⟩
    rw [map_bernoulliMeasure]
    simp only [Bool.not_true, Bool.not_false, bernoulliMeasure_def, unitInterval.symm_symm, add_comm]
  exact priority_prod_map hn hJ

private theorem priority_update_transport (i j : Fin 2) (hij : i ≠ j)
    (z : GeneralAlohaSample (AlohaDiscreteDominantQueues × AlohaDiscreteDominantQueues) 2)
    (hb : z.2.2 i = true) :
    priorityPair i j (generalAlohaNextQueues Prod.fst Prod.snd z) =
      priorityNextQueues (priorityPair i j z.1.1, ((!z.2.1, z.2.2 j), priorityPair i j z.1.2)) := by
  let Q := z.1.1
  let B := z.2.2
  let S := ordinaryAlohaAttempts Q B
  have hEx (k : Fin 2) : k = i ∨ k = j := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · fin_cases k <;> simp
    · fin_cases k <;> simp
    · exact False.elim (hij rfl)
  have hi : i ∈ S ↔ Q i ≠ 0 := by
    simp [S, ordinaryAlohaAttempts, show B i = true from hb, Nat.pos_iff_ne_zero]
  have hj : j ∈ S ↔ B j = true ∧ Q j ≠ 0 := by
    simp [S, ordinaryAlohaAttempts, Nat.pos_iff_ne_zero]
  have hsi : S = {i} ↔ Q i ≠ 0 ∧ (Q j = 0 ∨ B j = false) := by
    constructor
    · intro hS
      have hin : i ∈ S := hS ▸ mem_singleton_self i
      have hjn : j ∉ S := hS ▸ (fun h => hij (mem_singleton.mp h).symm)
      refine ⟨hi.mp hin, ?_⟩
      by_cases hq : Q j = 0
      · exact Or.inl hq
      · exact Or.inr (Bool.eq_false_of_not_eq_true fun h => hjn (hj.mpr ⟨h, hq⟩))
    · rintro ⟨hqi, hqj⟩
      ext k
      rcases hEx k with rfl | rfl
      · simp [hi, hqi]
      · have hno : k ∉ S := by
          rw [hj]
          rcases hqj with h | h <;> simp [h]
        simp [hno, hij.symm]
  have hsj : S = {j} ↔ B j = true ∧ Q i = 0 ∧ Q j ≠ 0 := by
    constructor
    · intro hS
      have hmem : j ∈ S := hS ▸ mem_singleton_self j
      have hno : i ∉ S := hS ▸ (fun h => hij (mem_singleton.mp h))
      exact ⟨(hj.mp hmem).1, not_ne_iff.mp (mt hi.mpr hno), (hj.mp hmem).2⟩
    · rintro ⟨hbit, hqi, hqj⟩
      ext k
      rcases hEx k with rfl | rfl
      · simp [hi, hqi, hij]
      · simp [hj, hbit, hqj]
  have hdi : generalAlohaDeparture Prod.fst i z =
      priorityDeparture2 (priorityPair i j z.1.1) (!z.2.1, z.2.2 j) := by
    have hsi' : ordinaryAlohaAttempts z.1.1 z.2.2 = {i} ↔
        z.1.1 i ≠ 0 ∧ (z.1.1 j = 0 ∨ z.2.2 j = false) := hsi
    cases h : z.2.1 <;> simp [generalAlohaDeparture, priorityDeparture2, priorityPair, h, hsi']
  have hdj : generalAlohaDeparture Prod.fst j z =
      priorityDeparture3 (priorityPair i j z.1.1) (!z.2.1, z.2.2 j) := by
    have hsj' : ordinaryAlohaAttempts z.1.1 z.2.2 = {j} ↔
        z.2.2 j = true ∧ z.1.1 i = 0 ∧ z.1.1 j ≠ 0 := hsj
    cases h : z.2.1 <;> simp [generalAlohaDeparture, priorityDeparture3, priorityPair, h, hsj']
  exact Prod.ext (congrArg (fun d => z.1.1 i - d + z.1.2 i) hdi)
    (congrArg (fun d => z.1.1 j - d + z.1.2 j) hdj)

private theorem priority_invariant_transport (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I)
    (π : PMF AlohaDiscreteDominantQueues) (i j : Fin 2) (hij : i ≠ j)
    (h₁ : (p₁ : ℝ) < 1) (hi : (p i : ℝ) = 1) (hj₀ : 0 < (p j : ℝ)) (hj₁ : (p j : ℝ) < 1)
    (hstat : let μ := alohaDiscreteDominantQueueBatch A π;
      (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Prod.fst Prod.snd) = μ.map Prod.fst) :
    priorityInvariant (priorityPhysicalAccess p₁ p j h₁ hj₀ hj₁) (π.map (priorityPair i j)) (A i) (A j) := by
  let μ := alohaDiscreteDominantQueueBatch A π
  let M := generalAlohaSlotMeasure μ p₁ p
  let P := priorityPhysicalAccess p₁ p j h₁ hj₀ hj₁
  let N := generalAlohaNextQueues (Prod.fst : AlohaDiscreteDominantQueues × AlohaDiscreteDominantQueues → _) Prod.snd
  let K := priorityPair (X := ℕ) i j
  let f := fun b : AlohaDiscreteDominantBits => (!b.1, b.2 j)
  have hπ : MeasurePreserving K π.toMeasure (π.map K).toMeasure :=
    ⟨Measurable.of_discrete, PMF.toMeasure_map K π Measurable.of_discrete⟩
  have hA : MeasurePreserving K (alohaDiscreteDominantBatch A) ((A i).toMeasure.prod (A j).toMeasure) :=
    priority_pair_measure (fun k => (A k).toMeasure) i j hij
  have hb := priority_bits_measure p₁ p j h₁ hj₀ hj₁
  have hMap : MeasurePreserving (Prod.map (Prod.map K K) f) M
      ((((π.map K).toMeasure).prod ((A i).toMeasure.prod (A j).toMeasure)).prod (priorityAccessMeasure P)) :=
    priority_prod_map (priority_prod_map hπ hA) hb
  have hAssoc := measurePreserving_prodAssoc (π.map K).toMeasure ((A i).toMeasure.prod (A j).toMeasure)
    (priorityAccessMeasure P)
  have hSwap := Measure.measurePreserving_swap (μ := (A i).toMeasure.prod (A j).toMeasure) (ν := priorityAccessMeasure P)
  let E : GeneralAlohaSample (AlohaDiscreteDominantQueues × AlohaDiscreteDominantQueues) 2 → PriorityFaceSample :=
    fun z => (K z.1.1, (f z.2, K z.1.2))
  have hE : MeasurePreserving E M (prioritySlotMeasure P (π.map K) (A i) (A j)) :=
    (priority_prod_map (MeasurePreserving.id _) hSwap).comp (hAssoc.comp hMap)
  have hEq : (priorityNextQueues ∘ E) =ᵐ[M] (K ∘ N) := by
    filter_upwards [aloha_discrete_dominant_unit_attempt_ae μ p₁ p i hi] with z hz
    exact (priority_update_transport i j hij z hz).symm
  have hfst : μ.map Prod.fst = π.toMeasure :=
    (measurePreserving_fst (μ := π.toMeasure) (ν := alohaDiscreteDominantBatch A)).map_eq
  change (prioritySlotMeasure P (π.map K) (A i) (A j)).map priorityNextQueues = _
  rw [← hE.map_eq, Measure.map_map Measurable.of_discrete hE.measurable, Measure.map_congr hEq,
    ← Measure.map_map hπ.measurable (Measurable.of_discrete (f := N)),
    show M.map N = μ.map Prod.fst from hstat, hfst, hπ.map_eq]

private theorem priority_service_transport (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I)
    (π : PMF AlohaDiscreteDominantQueues) (i j : Fin 2) (hij : i ≠ j)
    (h₁ : (p₁ : ℝ) < 1) (hi : (p i : ℝ) = 1) (hj₀ : 0 < (p j : ℝ)) (hj₁ : (p j : ℝ) < 1) :
    alohaDiscreteDominantService (alohaDiscreteDominantQueueBatch A π) p₁ p Prod.fst =
      priorityService (priorityPhysicalAccess p₁ p j h₁ hj₀ hj₁) (π.map (priorityPair i j)) := by
  let μ := alohaDiscreteDominantQueueBatch A π
  let K := priorityPair (X := ℕ) i j
  let ν := (π.map K).toMeasure
  let c := (1 - (p j : ℝ))
  let S : Set PriorityFaceQueues := {(0, 0)}
  let T : Set PriorityFaceQueues := alohaQuadrant01
  let G := fun x : PriorityFaceQueues => S.indicator 1 x + c * T.indicator 1 x
  have hG (q : AlohaDiscreteDominantQueues) :
      ordinaryAlohaSilence p q 0 * ordinaryAlohaSilence p q 1 = G (K q) := by
    have hprod : ordinaryAlohaSilence p q 0 * ordinaryAlohaSilence p q 1 =
        ordinaryAlohaSilence p q i * ordinaryAlohaSilence p q j := by
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · rfl
      · exact mul_comm _ _
      · exact False.elim (hij rfl)
    rw [hprod]
    by_cases hqi : q i = 0 <;> by_cases hqj : q j = 0 <;>
      simp [G, K, c, S, T, alohaQuadrant01, priorityPair, ordinaryAlohaSilence, hi, hqi, hqj,
        Nat.pos_iff_ne_zero]
  have hπ : μ.map (fun z => K z.1) = ν := by
    exact ((show MeasurePreserving K π.toMeasure ν from
      ⟨Measurable.of_discrete, PMF.toMeasure_map K π Measurable.of_discrete⟩).comp
      (measurePreserving_fst (μ := π.toMeasure) (ν := alohaDiscreteDominantBatch A))).map_eq
  have hInt : (∫ z, G (K z.1) ∂μ) = ∫ x, G x ∂ν := by
    rw [← hπ, integral_map_of_stronglyMeasurable Measurable.of_discrete
      (Measurable.of_discrete (f := G)).stronglyMeasurable]
  have hI : (∫ x, G x ∂ν) = ν.real S + c * ν.real T := by
    have hS : MeasurableSet S := .of_discrete
    have hT : MeasurableSet T := .of_discrete
    have hA : Integrable (S.indicator (1 : PriorityFaceQueues → ℝ)) ν :=
      (integrable_const _).indicator hS
    have hB : Integrable (T.indicator (1 : PriorityFaceQueues → ℝ)) ν :=
      (integrable_const _).indicator hT
    change (∫ x, S.indicator (1 : PriorityFaceQueues → ℝ) x +
      c * T.indicator (1 : PriorityFaceQueues → ℝ) x ∂ν) = _
    rw [integral_add hA (hB.const_mul _), integral_const_mul, integral_indicator_one hS,
      integral_indicator_one hT]
  have hc : 1 - ((priorityPhysicalAccess p₁ p j h₁ hj₀ hj₁).clear : ℝ) = (p₁ : ℝ) := by
    change 1 - (1 - (p₁ : ℝ)) = _
    ring
  change (p₁ : ℝ) * (∫ z, ordinaryAlohaSilence p z.1 0 * ordinaryAlohaSilence p z.1 1 ∂μ) = _
  have hEq : (fun z : AlohaDiscreteDominantQueues × AlohaDiscreteDominantQueues =>
      ordinaryAlohaSilence p z.1 0 * ordinaryAlohaSilence p z.1 1) =ᵐ[μ]
        (fun z => G (K z.1)) := Eventually.of_forall fun z => hG z.1
  rw [integral_congr_ae hEq, hInt, hI, priorityService, hc]
  rfl

/-- The actual product slot on either one-unit ordinary face has the
stationary queue law and dominant service of the priority model. -/
theorem aloha_discrete_dominant_priority_transport (A : Fin 2 → PMF ℕ) (p₁ : I) (p : Fin 2 → I)
    (π : PMF AlohaDiscreteDominantQueues) (i j : Fin 2) (hij : i ≠ j)
    (h₁ : (p₁ : ℝ) < 1) (hi : (p i : ℝ) = 1) (hj₀ : 0 < (p j : ℝ)) (hj₁ : (p j : ℝ) < 1)
    (hstat : let μ := alohaDiscreteDominantQueueBatch A π;
      (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Prod.fst Prod.snd) = μ.map Prod.fst)
    {lam : ℝ} (hn : 0 ≤ lam)
    (hs : lam < alohaDiscreteDominantService (alohaDiscreteDominantQueueBatch A π) p₁ p Prod.fst)
    (hInt : ∀ k, Integrable (fun n : ℕ => (n : ℝ)) (A k).toMeasure)
    (hzero : ∀ k, priorityArrivalMean (A k) = 0 → ∀ᵐ q ∂π.toMeasure, q k = 0) :
    priorityArrivalVector lam (A i) (A j) ∈ hatLambda ![(p₁ : ℝ), (p i : ℝ), (p j : ℝ)] := by
  let P := priorityPhysicalAccess p₁ p j h₁ hj₀ hj₁
  let K := priorityPair (X := ℕ) i j
  let ρ := π.map K
  let D : PriorityRegionData := ⟨fun _ _ => A i, fun _ _ => A j, fun _ _ => ρ⟩
  have hmp : MeasurePreserving K π.toMeasure ρ.toMeasure :=
    ⟨Measurable.of_discrete, PMF.toMeasure_map K π Measurable.of_discrete⟩
  have hzero' : priorityZeroRatesEmpty ρ (A i) (A j) := by
    constructor <;> intro hh
    · have hz : ∀ᵐ q ∂π.toMeasure, (K q).1 = 0 := hzero i hh
      rw [← hmp.map_eq]
      exact (ae_map_iff hmp.measurable.aemeasurable MeasurableSet.of_discrete).2 hz
    · have hz : ∀ᵐ q ∂π.toMeasure, (K q).2 = 0 := hzero j hh
      rw [← hmp.map_eq]
      exact (ae_map_iff hmp.measurable.aemeasurable MeasurableSet.of_discrete).2 hz
  have hserv := priority_service_transport A p₁ p π i j hij h₁ hi hj₀ hj₁
  have h := priority_operational_region_enclosure P D (show
      priorityArrivalVector lam (A i) (A j) ∈ priorityOperationalRegion P D from
    ⟨priority_invariant_transport A p₁ p π i j hij h₁ hi hj₀ hj₁ hstat,
      hInt i, hInt j, hzero', rfl, rfl, hn, hs.trans_eq hserv⟩)
  have hp : priorityAccessVector P = ![(p₁ : ℝ), (p i : ℝ), (p j : ℝ)] := by
    funext k
    fin_cases k
    · change 1 - (1 - (p₁ : ℝ)) = (p₁ : ℝ)
      ring
    · exact hi.symm
    · rfl
  exact hp ▸ h

open Lean Elab Command in
run_cmd do
  let n := ``aloha_discrete_dominant_priority_transport
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
