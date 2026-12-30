import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedMismatch
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedOutputTruncation

/-! Finite output truncations of the max-coupling. The auxiliary is arbitrary
and the mismatch support bound persists under both output truncations. -/

noncomputable section

open Classical Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace ClippedCausalLaw

variable {q : ℝ} {m : ℕ} {α : Type*} [MeasurableSpace α]

/-- The capped output, with one terminal atom for all larger slots. -/
def outputCap (N t : ℕ) : Fin (N + 2) := ⟨min t (N + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩

private def cappedJointWait (L : ClippedCausalLaw q m α) (N : ℕ) (a : α) (g : ℕ) : ℕ :=
  Encodable.encode (outputCap N (L.decision a g), outputCap N (L.physicalWait a g))

private theorem measurable_cappedJointWait (L : ClippedCausalLaw q m α) (N g : ℕ) :
    Measurable (fun a => L.cappedJointWait N a g) := by
  let f := fun i j : ℕ => Encodable.encode (outputCap N i, outputCap N j)
  exact (measurable_of_countable (Function.uncurry f)).comp
    ((L.measurable_decision g).prodMk (L.measurable_physicalWait g))

/-- Conditional joint law of the two capped outputs at one auxiliary value. -/
def cappedJointMass (L : ClippedCausalLaw q m α) (N : ℕ) (a : α) (z t : Fin (N + 2)) : ℝ :=
  causalWaitMass q (L.cappedJointWait N a) (Encodable.encode (z, t))

lemma measurable_cappedJointMass (L : ClippedCausalLaw q m α) (N : ℕ) (z t : Fin (N + 2)) :
    Measurable (fun a => L.cappedJointMass N a z t) :=
  measurable_waitTableMass (L.cappedJointWait N) (L.measurable_cappedJointWait N) _

lemma cappedJointMass_nonneg (L : ClippedCausalLaw q m α) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (a : α) (z t : Fin (N + 2)) : 0 ≤ L.cappedJointMass N a z t :=
  causalWaitMass_nonneg hq0 hq1 _ _

theorem cappedJointMass_eq (L : ClippedCausalLaw q m α) (N : ℕ) (a : α)
    (z t : Fin (N + 2)) : L.cappedJointMass N a z t =
      ∑' g : ℕ, if outputCap N (L.decision a g) = z ∧ outputCap N (L.physicalWait a g) = t then
        geomPMF q g else 0 := by
  unfold cappedJointMass cappedJointWait causalWaitMass
  exact tsum_congr (fun _ => by simp only [Encodable.encode_injective.eq_iff, Prod.mk.injEq])

private theorem cappedJointMass_summable_g (L : ClippedCausalLaw q m α) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (a : α) (z t : Fin (N + 2)) : Summable (fun g : ℕ =>
      if outputCap N (L.decision a g) = z ∧ outputCap N (L.physicalWait a g) = t then geomPMF q g else 0) :=
  (geomPMF_hasSum hq0 hq1).summable.of_nonneg_of_le
    (fun g => by split_ifs; exacts [geomPMF_nonneg hq0 hq1 g, le_rfl])
    (fun g => by split_ifs; exacts [le_rfl, geomPMF_nonneg hq0 hq1 g])

/-- The clipped output is the first marginal of the capped joint law. -/
theorem cappedJointMass_fst (L : ClippedCausalLaw q m α) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (a : α) (z : Fin (N + 2)) : (∑ t, L.cappedJointMass N a z t) =
      causalWaitMass q (fun g => min (L.decision a g) (N + 1)) z := by
  simp_rw [L.cappedJointMass_eq, ← Summable.tsum_finsetSum (fun t _ =>
    L.cappedJointMass_summable_g hq0 hq1 N a z t)]
  apply tsum_congr
  intro g
  by_cases h : outputCap N (L.decision a g) = z
  · have h' : min (L.decision a g) (N + 1) = (z : ℕ) := congrArg Fin.val h
    simp [h, h']
  · have h' : min (L.decision a g) (N + 1) ≠ (z : ℕ) := fun heq => h (Fin.ext heq)
    simp [h, h']

/-- The physical output is the second marginal of the capped joint law. -/
theorem cappedJointMass_snd (L : ClippedCausalLaw q m α) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (a : α) (t : Fin (N + 2)) : (∑ z, L.cappedJointMass N a z t) =
      causalWaitMass q (fun g => min (L.physicalWait a g) (N + 1)) t := by
  simp_rw [L.cappedJointMass_eq, ← Summable.tsum_finsetSum (fun z _ =>
    L.cappedJointMass_summable_g hq0 hq1 N a z t)]
  apply tsum_congr
  intro g
  by_cases h : outputCap N (L.physicalWait a g) = t
  · have h' : min (L.physicalWait a g) (N + 1) = (t : ℕ) := congrArg Fin.val h
    simp [h, h']
  · have h' : min (L.physicalWait a g) (N + 1) ≠ (t : ℕ) := fun heq => h (Fin.ext heq)
    simp [h, h']

/-- A finite weighted sum over the coupled output cells can be computed over
the original independent availability. -/
theorem cappedJoint_weighted_sum (L : ClippedCausalLaw q m α) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (a : α) (W : Fin (N + 2) → Fin (N + 2) → ℝ) :
    (∑ z, ∑ t, L.cappedJointMass N a z t * W z t) =
      ∑' g : ℕ, geomPMF q g * W (outputCap N (L.decision a g)) (outputCap N (L.physicalWait a g)) := by
  let f (z t : Fin (N + 2)) (g : ℕ) :=
    (if outputCap N (L.decision a g) = z ∧ outputCap N (L.physicalWait a g) = t then
      geomPMF q g else 0) * W z t
  have hs (z t : Fin (N + 2)) : Summable (f z t) :=
    (L.cappedJointMass_summable_g hq0 hq1 N a z t).mul_right (W z t)
  have hcell (z t : Fin (N + 2)) : L.cappedJointMass N a z t * W z t = ∑' g, f z t g := by
    rw [L.cappedJointMass_eq, ← tsum_mul_right]
  have hrow (z : Fin (N + 2)) : (∑ t, L.cappedJointMass N a z t * W z t) = ∑' g, ∑ t, f z t g := by
    simp_rw [hcell]
    exact (Summable.tsum_finsetSum (fun t _ => hs z t)).symm
  simp_rw [hrow]
  rw [← Summable.tsum_finsetSum (fun z _ => summable_sum (fun t _ => hs z t))]
  apply tsum_congr
  intro g
  rw [Finset.sum_eq_single (outputCap N (L.decision a g))]
  · rw [Finset.sum_eq_single (outputCap N (L.physicalWait a g))]
    · simp [f]
    · intro t _ ht
      simp [f, Ne.symm ht]
    · simp
  · intro z _ hz
    simp [f, Ne.symm hz]
  · simp

/-- A mismatch retained by the output cap has the same clipped value and a
physical value in `(m,G]`. -/
theorem capped_mismatch_range (L : ClippedCausalLaw q m α) (hm : 1 ≤ m) (N : ℕ) (a : α) (g : ℕ)
    (h : outputCap N (L.decision a g) ≠ outputCap N (L.physicalWait a g)) :
    m < g ∧ m ≤ (outputCap N (L.decision a g) : ℕ) ∧
      (outputCap N (L.decision a g) : ℕ) < (outputCap N (L.physicalWait a g) : ℕ) ∧
        (outputCap N (L.physicalWait a g) : ℕ) ≤ g := by
  have hn : L.physicalWait a g ≠ L.decision a g := fun heq => h (congrArg (outputCap N) heq.symm)
  obtain ⟨hg, hp, hm', _⟩ := L.physicalWait_mismatch hm a g hn
  have hlt : min (L.decision a g) (N + 1) < min (L.physicalWait a g) (N + 1) :=
    lt_of_le_of_ne (min_le_min_right _ (L.decision_le_physicalWait a g)) (fun heq => h (Fin.ext heq))
  have hcap : L.decision a g < N + 1 := by omega
  change m < g ∧ m ≤ min (L.decision a g) (N + 1) ∧
    min (L.decision a g) (N + 1) < min (L.physicalWait a g) (N + 1) ∧
    min (L.physicalWait a g) (N + 1) ≤ g
  rw [min_eq_left hcap.le]
  exact ⟨hg, hm', by rwa [min_eq_left hcap.le] at hlt, (min_le_left _ _).trans_eq hp⟩

/-- The marginalized capped joint distribution. -/
def cappedJointOutput (L : ClippedCausalLaw q m α) (N : ℕ) (z t : Fin (N + 2)) : ℝ :=
  ∫ a, L.cappedJointMass N a z t ∂(L.auxiliaryLaw : Measure α)

private theorem cappedJointMass_integrable (L : ClippedCausalLaw q m α) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (z t : Fin (N + 2)) : Integrable (fun a => L.cappedJointMass N a z t) (L.auxiliaryLaw : Measure α) :=
  integrable_waitTableMass L.auxiliaryLaw (L.cappedJointWait N) (L.measurable_cappedJointWait N) hq0 hq1 _

/-- A weighted statistic of the finite joint law is the integral of the
geometrically averaged statistic of the same decisions. -/
theorem cappedJointOutput_weighted_sum (L : ClippedCausalLaw q m α) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (W : Fin (N + 2) → Fin (N + 2) → ℝ) :
    (∑ z, ∑ t, L.cappedJointOutput N z t * W z t) =
        ∫ a, ∑' g : ℕ, geomPMF q g * W (outputCap N (L.decision a g)) (outputCap N (L.physicalWait a g))
          ∂(L.auxiliaryLaw : Measure α) := by
  simp_rw [cappedJointOutput, ← integral_mul_const, ← integral_finsetSum _ (fun t _ =>
    (L.cappedJointMass_integrable hq0 hq1 N _ t).mul_const (W _ t)),
    ← integral_finsetSum _ (fun z _ => integrable_finsetSum _ (fun t _ =>
      (L.cappedJointMass_integrable hq0 hq1 N z t).mul_const (W z t)))]
  exact integral_congr_ae (Eventually.of_forall (fun a => L.cappedJoint_weighted_sum hq0 hq1 N a W))

private theorem integral_cappedJoint_weighted_sum (L : ClippedCausalLaw q m α) (hq0 : 0 < q)
    (hq1 : q < 1) (N : ℕ) (W : Fin (N + 2) → Fin (N + 2) → ℝ) :
    Integrable (fun a => ∑' g : ℕ, geomPMF q g *
      W (outputCap N (L.decision a g)) (outputCap N (L.physicalWait a g))) (L.auxiliaryLaw : Measure α) := by
  have hi : Integrable (fun a => ∑ z, ∑ t, L.cappedJointMass N a z t * W z t) (L.auxiliaryLaw : Measure α) :=
    integrable_finsetSum _ (fun z _ => integrable_finsetSum _ (fun t _ =>
      (L.cappedJointMass_integrable hq0 hq1 N z t).mul_const (W z t)))
  simpa only [L.cappedJoint_weighted_sum hq0 hq1 N] using hi

/-- The retained mismatch probability and logarithmic support cost of any
finite truncation obey exactly the same geometric budget. -/
theorem capped_mismatch_budget (L : ClippedCausalLaw q m α) (hm : 1 ≤ m) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) :
    (∑ z, ∑ t, L.cappedJointOutput N z t * (if z ≠ t then 1 else 0)) ≤ xGrid q m ∧
    (∑ z, ∑ t, L.cappedJointOutput N z t * (if z ≠ t then Real.log ((t.val - m : ℕ) : ℝ) else 0)) ≤
      xGrid q m * Real.log (1 / q) := by
  let B (z t : Fin (N + 2)) : ℝ := if z ≠ t then 1 else 0
  let D (z t : Fin (N + 2)) : ℝ := if z ≠ t then Real.log ((t.val - m : ℕ) : ℝ) else 0
  let ev (a : α) (g : ℕ) (W : Fin (N + 2) → Fin (N + 2) → ℝ) :=
    geomPMF q g * W (outputCap N (L.decision a g)) (outputCap N (L.physicalWait a g))
  have htail := geomPMF_tail_hasSum hq0 hq1 m
  obtain ⟨hLog, hLogLe⟩ := geomPMF_tail_log_le hq0 hq1 m
  have hLog0 (g : ℕ) : 0 ≤ Real.log ((g - m : ℕ) : ℝ) := by
    by_cases hg : m < g
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ g - m by omega))
    · simp [Nat.sub_eq_zero_of_le (by omega : g ≤ m)]
  have hB0 (a : α) (g : ℕ) : 0 ≤ ev a g B := by
    unfold ev B
    split_ifs <;> simp [geomPMF_nonneg hq0 hq1 g]
  have hB (a : α) (g : ℕ) : ev a g B ≤ if m < g then geomPMF q g else 0 := by
    unfold ev B
    split_ifs with h hg hg
    · simp
    · exact (hg (L.capped_mismatch_range hm N a g h).1).elim
    · simpa using geomPMF_nonneg hq0 hq1 g
    · simp
  have hD0 (a : α) (g : ℕ) : 0 ≤ ev a g D := by
    unfold ev D
    split_ifs with h
    · exact mul_nonneg (geomPMF_nonneg hq0 hq1 g) (hLog0 _)
    · simp
  have hD (a : α) (g : ℕ) : ev a g D ≤ geomPMF q g * Real.log ((g - m : ℕ) : ℝ) := by
    unfold ev D
    split_ifs with h
    · obtain ⟨_, hz, ht, ht'⟩ := L.capped_mismatch_range hm N a g h
      have hu : 0 < ((outputCap N (L.physicalWait a g)).val - m : ℕ) := by omega
      exact mul_le_mul_of_nonneg_left (Real.log_le_log
        (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr (Nat.sub_le_sub_right ht' _))) (geomPMF_nonneg hq0 hq1 g)
    · simpa only [mul_zero] using mul_nonneg (geomPMF_nonneg hq0 hq1 g) (hLog0 g)
  have hIntB := L.integral_cappedJoint_weighted_sum hq0 hq1 N B
  have hIntD := L.integral_cappedJoint_weighted_sum hq0 hq1 N D
  have hBint := integral_mono hIntB (integrable_const (xGrid q m)) (fun a =>
    ((htail.summable.of_nonneg_of_le (hB0 a) (hB a)).tsum_le_tsum (hB a) htail.summable).trans_eq htail.tsum_eq)
  have hDint := integral_mono hIntD (integrable_const (xGrid q m * Real.log (1 / q))) (fun a =>
    ((hLog.of_nonneg_of_le (hD0 a) (hD a)).tsum_le_tsum (hD a) hLog).trans hLogLe)
  change (∑ z, ∑ t, L.cappedJointOutput N z t * B z t) ≤ _ ∧
    (∑ z, ∑ t, L.cappedJointOutput N z t * D z t) ≤ _
  rw [L.cappedJointOutput_weighted_sum hq0 hq1 N B, L.cappedJointOutput_weighted_sum hq0 hq1 N D]
  constructor
  · simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using hBint
  · simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using hDint

end ClippedCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``ClippedCausalLaw.cappedJointMass_fst, ``ClippedCausalLaw.cappedJointMass_snd,
      ``ClippedCausalLaw.cappedJoint_weighted_sum, ``ClippedCausalLaw.capped_mismatch_range,
      ``ClippedCausalLaw.capped_mismatch_budget] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
