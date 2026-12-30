import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialWindowCapacity
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialStabilityReduction
import Lean.Util.CollectAxioms

/-! The finite chronological packet-window law from its arrival and mark model. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {Ξ η : Type*} [MeasurableSpace Ξ] [MeasurableSpace η]

/-- The mass of the padded time window gives its Poisson mean. -/
theorem packetArrivalIntensity_paddedTimeWindow_mean (rate : ℝ≥0) (T : ℕ) :
    ((packetArrivalIntensity rate) (paddedPacketTimeWindow T)).toNNReal = rate * (T + 1) := by
  have hcast : (T : ℝ) + 1 = ((T + 1 : ℕ) : ℝ) := by norm_num
  rw [packetArrivalIntensity, paddedPacketTimeWindow, smul_apply, smul_eq_mul,
    Real.volume_Ico, sub_zero, hcast, ENNReal.ofReal_natCast, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_coe, ENNReal.toNNReal_natCast, Nat.cast_add, Nat.cast_one]

/-- Normalizing the homogeneous intensity on the padded window gives the
uniform time law on the interval used by Gallager's order-statistic law.
The two endpoint conventions agree because Lebesgue measure has no atoms. -/
theorem packetArrivalIntensity_paddedTimeWindow_cond (rate : ℝ≥0) (hr : 0 < rate) (T : ℕ) :
    cond (packetArrivalIntensity rate) (paddedPacketTimeWindow T) =
      cond (volume : Measure ℝ) (Ioc (0 : ℝ) ((T : ℝ) + 1)) := by
  let I := paddedPacketTimeWindow T
  let a := (rate : ℝ≥0∞)
  let b := (volume : Measure ℝ) I
  have ha₀ : a ≠ 0 := ENNReal.coe_ne_zero.mpr hr.ne'
  have hatop : a ≠ ∞ := ENNReal.coe_ne_top
  have hI : I =ᵐ[(volume : Measure ℝ)] Ioc (0 : ℝ) ((T : ℝ) + 1) := Ico_ae_eq_Ioc
  have hcond : cond (packetArrivalIntensity rate) I = cond (volume : Measure ℝ) I := by
    unfold ProbabilityTheory.cond packetArrivalIntensity
    rw [smul_apply, smul_eq_mul, Measure.restrict_smul, smul_smul]
    change ((a * b)⁻¹ * a) • (volume : Measure ℝ).restrict I =
      b⁻¹ • (volume : Measure ℝ).restrict I
    rw [ENNReal.mul_inv (Or.inl ha₀) (Or.inl hatop)]
    rw [mul_comm a⁻¹ b⁻¹, mul_assoc, ENNReal.inv_mul_cancel ha₀ hatop, mul_one]
  change cond (packetArrivalIntensity rate) I = _
  rw [hcond, ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hI,
    Measure.restrict_congr_set hI]

/-- The window count is a measurable function of the chronological time
coordinates. This gives the arrival-side event used to condition the marks. -/
private def cutoffArrivalCount (s : ℝ≥0) (arrival : ℕ → ℝ≥0) : ℕ :=
  Set.ncard {k | arrival k < s}

private theorem cutoffArrivalCount_measurable (s : ℝ≥0) : Measurable (cutoffArrivalCount s) := by
  apply measurable_ncard.comp
  exact MeasurableEquiv.setOfPred.measurable.comp
    (measurable_pi_iff.mpr fun k =>
      (measurableSet_lt (measurable_pi_apply k) measurable_const).mem)

private theorem indexed_count_eq_cutoffArrivalCount (field : IndexedPacketField Ξ ℕ η)
    (t : ℕ) (x : Ξ) :
    (field.arrived t x).card = cutoffArrivalCount (t : ℝ≥0) (fun k => field.arrival k x) := by
  have he : {k | field.arrival k x < (t : ℝ≥0)} = ↑(field.arrived t x) := by
    ext k
    exact (field.mem_arrived t x k).symm
  rw [cutoffArrivalCount, he, Set.ncard_coe_finset]

/-- Conditioning independent coordinates on an event of the first
coordinate keeps the joint law a product, with unchanged second marginal. -/
private theorem cond_map_pair_of_indep {X A B : Type*}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure X) [IsProbabilityMeasure P] (f : X → A) (g : X → B)
    (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g P)
    (E : Set A) (hE : MeasurableSet E) :
    (cond P (f ⁻¹' E)).map (fun x => (f x, g x)) =
      ((cond P (f ⁻¹' E)).map f).prod (P.map g) := by
  let h := fun x => (f x, g x)
  have hh : Measurable h := hf.prodMk hg
  have he : h ⁻¹' (E ×ˢ (univ : Set B)) = f ⁻¹' E := by ext x; simp [h]
  have hp : P.map h = (P.map f).prod (P.map g) :=
    hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  have hr : (P.restrict (f ⁻¹' E)).map h = ((P.restrict (f ⁻¹' E)).map f).prod (P.map g) := by
    rw [← he, ← Measure.restrict_map hh (hE.prod MeasurableSet.univ), hp,
      ← Measure.restrict_prod_eq_prod_univ, he, Measure.restrict_map hf hE]
  change (cond P (f ⁻¹' E)).map h = _
  rw [ProbabilityTheory.cond, Measure.map_smul _ hh.aemeasurable, hr,
    Measure.map_smul _ hf.aemeasurable, Measure.prod_smul_left]

/-- Mix the conditional marked-vector laws over the actual Poisson count.
The label-dependent finite space is assembled only after fixing its count. -/
private theorem indexedPacketWindow_mixture
    (P : Measure Ξ) [IsProbabilityMeasure P] (field : IndexedPacketField Ξ ℕ η)
    (N : Ξ → ℕ) (hN : Measurable N) (r : ℝ≥0) (ν : Measure ℝ) (ρ : Measure η)
    (hcount : HasLaw N (poissonMeasure r) P)
    (hconditional : ∀ n : ℕ, P (N ⁻¹' {n}) ≠ 0 →
      (cond P (N ⁻¹' {n})).map
        (fun x => ((fun i : Fin n => (field.arrival i.val x : ℝ)),
          (fun i : Fin n => field.mark i.val x))) =
        (((Measure.pi (fun _ : Fin n => ν)).map chronologicalPacketTimes).prod
          (Measure.pi (fun _ : Fin n => ρ)))) :
    HasLaw (indexedPacketWindow field N) (chronologicalMarkedPacketLaw r ν ρ) P := by
  let E (n : ℕ) := N ⁻¹' {n}
  let sample (n : ℕ) (x : Ξ) :=
    ((fun i : Fin n => (field.arrival i.val x : ℝ)), (fun i : Fin n => field.mark i.val x))
  let assemble (n : ℕ) : ((Fin n → ℝ) × (Fin n → η)) → PoissonCellConfiguration (ℝ × η) :=
    Sigma.mk n ∘ pairPacketCoords n
  have hE (n : ℕ) : MeasurableSet (E n) := hN (measurableSet_singleton n)
  have hmass (n : ℕ) : P (E n) = poissonMeasure r {n} := by
    rw [← hcount.map_eq, Measure.map_apply hN (measurableSet_singleton n)]
  have hsample (n : ℕ) : Measurable (sample n) :=
    (measurable_pi_iff.mpr fun i : Fin n =>
      measurable_coe_nnreal_real.comp (field.arrival_measurable i.val)).prodMk
      (measurable_pi_iff.mpr fun i : Fin n => field.mark_measurable i.val)
  have hassemble (n : ℕ) : Measurable (assemble n) := by
    have hmk : Measurable (Sigma.mk (β := fun k : ℕ => Fin k → ℝ × η) n) := by
      intro B hB
      exact (MeasurableSpace.measurableSet_iInf.mp hB) n
    exact hmk.comp (MeasurableEquiv.arrowProdEquivProdArrow ℝ η (Fin n)).symm.measurable
  have hwindow : Measurable (indexedPacketWindow field N) :=
    finitePacketConfiguration_measurable N _ field.mark hN
      (fun k => measurable_coe_nnreal_real.comp (field.arrival_measurable k)) field.mark_measurable
  have hcover : (⋃ n, E n) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨N x, rfl⟩
  have hdisjoint : Pairwise (fun n k => Disjoint (E n) (E k)) := by
    intro n k hne
    apply Set.disjoint_left.mpr
    intro x hn hk
    exact hne ((show N x = n from hn).symm.trans (show N x = k from hk))
  have hdecomp : Measure.sum (fun n => P.restrict (E n)) = P := by
    rw [← Measure.restrict_iUnion hdisjoint hE, hcover, Measure.restrict_univ]
  have hlocal (n : ℕ) : (P.restrict (E n)).map (indexedPacketWindow field N) =
      (poissonMeasure r {n}) • ((((Measure.pi (fun _ : Fin n => ν)).map chronologicalPacketTimes).prod
        (Measure.pi (fun _ : Fin n => ρ))).map (assemble n)) := by
    by_cases hz : P (E n) = 0
    · rw [Measure.restrict_eq_zero.mpr hz, Measure.map_zero, ← hmass n, hz, zero_smul]
    · have hrestore : (P (E n)) • cond P (E n) = P.restrict (E n) := by
        rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_smul]
      have hfiber : indexedPacketWindow field N =ᵐ[P.restrict (E n)] assemble n ∘ sample n := by
        filter_upwards [ae_restrict_mem (hE n)] with x hx
        have hn : N x = n := hx
        exact congrArg (fun k : ℕ =>
          (⟨k, fun i => ((field.arrival i.val x : ℝ), field.mark i.val x)⟩ :
            PoissonCellConfiguration (ℝ × η))) hn
      rw [Measure.map_congr hfiber, ← Measure.map_map (hassemble n) (hsample n),
        ← hrestore, Measure.map_smul _ (hsample n).aemeasurable, hconditional n hz,
        Measure.map_smul _ (hassemble n).aemeasurable, hmass n]
  refine ⟨hwindow.aemeasurable, ?_⟩
  calc
    _ = Measure.sum (fun n => (P.restrict (E n)).map (indexedPacketWindow field N)) := by
      rw [← Measure.map_sum hwindow.aemeasurable, hdecomp]
    _ = _ := by simp only [chronologicalMarkedPacketLaw, hlocal, assemble]

/-- Gallager's conditional order-statistic law, §2.5, Theorem 2.5.1 and
p. 91, applied to the actual count before the padded endpoint. The uniform
law uses the conventional interval open on the left and closed on the right. -/
def ConditionalArrivalOrderStatistics (P : Measure Ξ) (field : IndexedPacketField Ξ ℕ η)
    (T : ℕ) : Prop :=
  let N := fun x => (field.arrived (T + 1) x).card
  ∀ n : ℕ, P (N ⁻¹' {n}) ≠ 0 →
    HasLaw (fun x (i : Fin n) => (field.arrival i.val x : ℝ))
      ((Measure.pi (fun _ : Fin n => cond (volume : Measure ℝ) (Ioc (0 : ℝ) ((T : ℝ) + 1)))).map
        chronologicalPacketTimes)
      (cond P (N ⁻¹' {n}))

/-- Build the padded chronological packet window from the Poisson count
and conditional arrival-time law, with private marks i.i.d. and independent
of the full arrival path. -/
def ChronologicalPacketWindow.ofArrivalModel
    (P : Measure Ξ) [IsProbabilityMeasure P] (field : IndexedPacketField Ξ ℕ η)
    (rate : ℝ≥0) (hr : 0 < rate) (ρ : Measure η) [IsProbabilityMeasure ρ] (T : ℕ)
    (hmono : ∀ᵐ x ∂P, Monotone (fun k => field.arrival k x))
    (hcount : HasLaw (fun x => (field.arrived (T + 1) x).card)
      (poissonMeasure (rate * ((T + 1 : ℕ) : ℝ≥0))) P)
    (hstats : ConditionalArrivalOrderStatistics P field T)
    (hindep : IndepFun (fun x k => field.arrival k x) (fun x k => field.mark k x) P)
    (hIID : iIndepFun field.mark P) (hmark : ∀ k, HasLaw (field.mark k) ρ P) :
    ChronologicalPacketWindow P field rate ρ T := by
  let N := fun x => (field.arrived (T + 1) x).card
  let arrivalPath : Ξ → ℕ → ℝ≥0 := fun x k => field.arrival k x
  let markPath : Ξ → ℕ → η := fun x k => field.mark k x
  let cutoffCount := cutoffArrivalCount ((T + 1 : ℕ) : ℝ≥0)
  have ha : Measurable arrivalPath := measurable_pi_iff.mpr field.arrival_measurable
  have hNe : N = cutoffCount ∘ arrivalPath :=
    funext fun x => indexed_count_eq_cutoffArrivalCount field (T + 1) x
  have hN : Measurable N := by
    rw [hNe]
    exact (cutoffArrivalCount_measurable _).comp ha
  refine ⟨N, hmono.mono (fun x hx k => field.paddedWindow_prefix T x hx k), ?_⟩
  apply indexedPacketWindow_mixture P field N hN
  · rw [packetArrivalIntensity_paddedTimeWindow_mean]
    simpa only [Nat.cast_add, Nat.cast_one] using hcount
  · intro n hn
    let E := N ⁻¹' {n}
    let A := cutoffCount ⁻¹' {n}
    let times : (ℕ → ℝ≥0) → Fin n → ℝ := fun a i => (a i.val : ℝ)
    let marks : (ℕ → η) → Fin n → η := fun v i => v i.val
    let g : Ξ → Fin n → η := marks ∘ markPath
    have he : E = arrivalPath ⁻¹' A := by simp [E, A, hNe, preimage_comp]
    have hA : MeasurableSet A := cutoffArrivalCount_measurable _ (measurableSet_singleton n)
    have ht : Measurable times := measurable_pi_iff.mpr fun i : Fin n =>
      measurable_coe_nnreal_real.comp (measurable_pi_apply i.val)
    have hm : Measurable marks := measurable_pi_iff.mpr fun i : Fin n => measurable_pi_apply i.val
    have hg : Measurable g := hm.comp (measurable_pi_iff.mpr field.mark_measurable)
    have hi : IndepFun arrivalPath g P := hindep.comp measurable_id hm
    have hpair : (cond P E).map (fun x => (arrivalPath x, g x)) =
        ((cond P E).map arrivalPath).prod (P.map g) := by
      rw [he]
      exact cond_map_pair_of_indep P arrivalPath g ha hg hi A hA
    have hmIID : iIndepFun (fun i : Fin n => field.mark i.val) P :=
      iIndepFun.precomp Fin.val_injective hIID
    have hmarkMap : P.map g = Measure.pi (fun _ : Fin n => ρ) :=
      (hmIID.hasLaw_pi (fun i : Fin n => hmark i.val)).map_eq
    have htimeMap : (cond P E).map (times ∘ arrivalPath) =
        ((Measure.pi (fun _ : Fin n => cond (packetArrivalIntensity rate) (paddedPacketTimeWindow T))).map
          chronologicalPacketTimes) := by
      rw [packetArrivalIntensity_paddedTimeWindow_cond rate hr T]
      exact (hstats n hn).map_eq
    change (cond P E).map (Prod.map times id ∘ (fun x => (arrivalPath x, g x))) = _
    rw [← Measure.map_map (ht.prodMap measurable_id) (ha.prodMk hg), hpair,
      ← Measure.map_prod_map _ _ ht measurable_id, Measure.map_id, Measure.map_map ht ha,
      htimeMap, hmarkMap]

open Lean Elab Command in
run_cmd do
  for n in [``packetArrivalIntensity_paddedTimeWindow_mean, ``packetArrivalIntensity_paddedTimeWindow_cond,
      ``ChronologicalPacketWindow.ofArrivalModel] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
