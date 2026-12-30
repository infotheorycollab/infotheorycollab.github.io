import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleLawFlow
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! Markov realization of a unit attempt flow. The transition out of a
visited node splits its mass in the ratios specified by that flow. -/

noncomputable section

open scoped BigOperators ENNReal
open Classical Finset Filter MeasureTheory Preorder ProbabilityTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace DAGFlow

variable {q : ℝ}

/-- The transition probability from one attempt node to the next. Unreached
nodes continue to their immediate successor. -/
def transitionProb (F : DAGFlow q) (i j : ℕ) : ℝ :=
  if 0 < F.rho i then F.pi i j / F.rho i else if j = i + 1 then 1 else 0

lemma transitionProb_nonneg (F : DAGFlow q) (i j : ℕ) : 0 ≤ F.transitionProb i j := by
  unfold transitionProb
  split_ifs with h h'
  · exact div_nonneg (F.nonneg i j) h.le
  · exact zero_le_one
  · exact le_rfl

lemma transitionProb_zero (F : DAGFlow q) {i j : ℕ} (hji : j ≤ i) : F.transitionProb i j = 0 := by
  unfold transitionProb
  split_ifs with h h'
  · rw [F.upper i j hji, zero_div]
  · omega
  · rfl

lemma transitionProb_hasSum (F : DAGFlow q) (i : ℕ) : HasSum (F.transitionProb i) 1 := by
  change HasSum (fun j => F.transitionProb i j) 1
  by_cases h : 0 < F.rho i
  · simpa only [transitionProb, h, ite_true, div_self h.ne'] using (F.out_sum i).div_const (F.rho i)
  · simpa only [transitionProb, h, ite_false] using hasSum_ite_eq (i + 1) (1 : ℝ)

lemma rho_mul_transition (F : DAGFlow q) (i j : ℕ) :
    F.rho i * F.transitionProb i j = F.pi i j := by
  by_cases h : 0 < F.rho i
  · rw [transitionProb, ite_eq_left h]
    field_simp [h.ne']
  · have hz : F.rho i = 0 := le_antisymm (le_of_not_gt h) (F.rho_nonneg i)
    have hle := (F.out_sum i).summable.le_tsum j (fun k _ => F.nonneg i k)
    rw [(F.out_sum i).tsum_eq, hz] at hle
    rw [hz, zero_mul, le_antisymm hle (F.nonneg i j)]

/-- The probability mass function of one transition row. -/
def nextAttemptPMF (F : DAGFlow q) (i : ℕ) : PMF ℕ :=
  ⟨fun j => ENNReal.ofReal (F.transitionProb i j), by
    have hs := F.transitionProb_hasSum i
    have he : (∑' j, ENNReal.ofReal (F.transitionProb i j)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (F.transitionProb_nonneg i) hs.summable,
        hs.tsum_eq, ENNReal.ofReal_one]
    rw [← he]
    exact CompleteLattice.summable.hasSum⟩

/-- The Markov transition from the last coordinate of a finite history. -/
def nextAttemptKernel (F : DAGFlow q) (n : ℕ) : Kernel (↑(Finset.Iic n) → ℕ) ℕ :=
  Kernel.ofFunOfCountable fun h =>
    (F.nextAttemptPMF (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure

instance (F : DAGFlow q) (n : ℕ) : IsMarkovKernel (F.nextAttemptKernel n) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (F.nextAttemptPMF (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure
    infer_instance

lemma nextAttemptKernel_singleton (F : DAGFlow q) (n : ℕ) (h : ↑(Finset.Iic n) → ℕ) (j : ℕ) :
    F.nextAttemptKernel n h {j} =
      ENNReal.ofReal (F.transitionProb (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) j) := by
  exact PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j)

/-- Law of the raw sequence produced by the transition kernels from node zero. -/
def attemptStreamLaw (F : DAGFlow q) : Measure (ℕ → ℕ) :=
  Kernel.traj F.nextAttemptKernel 0 (fun _ => 0)

set_option maxHeartbeats 500000 in
instance (F : DAGFlow q) : IsProbabilityMeasure F.attemptStreamLaw := by
  unfold attemptStreamLaw
  infer_instance

private lemma measurableSet_stream_coord (n i : ℕ) : MeasurableSet {s : ℕ → ℕ | s n = i} := by
  have h : Measurable (fun s : ℕ → ℕ => s n) := measurable_pi_apply n
  exact h (measurableSet_singleton i)

set_option maxHeartbeats 1000000 in
lemma attemptStreamLaw_adjacent (F : DAGFlow q) (n i j : ℕ) :
    F.attemptStreamLaw {s | s n = i ∧ s (n + 1) = j} =
      ENNReal.ofReal (F.transitionProb i j) * F.attemptStreamLaw {s | s n = i} := by
  let k : (n : ℕ) → Kernel (↑(Finset.Iic n) → ℕ) ℕ := F.nextAttemptKernel
  letI (n : ℕ) : IsMarkovKernel (k n) := inferInstanceAs (IsMarkovKernel (F.nextAttemptKernel n))
  let h : ↑(Finset.Iic 0) → ℕ := fun _ => 0
  let μ := F.attemptStreamLaw
  let A : Set (↑(Finset.Iic n) → ℕ) := {x | x ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = i}
  have hc : Measurable (fun x : ↑(Finset.Iic n) → ℕ => x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply _
  have hA : MeasurableSet A := hc (measurableSet_singleton i)
  let f : (ℕ → ℕ) → (↑(Finset.Iic n) → ℕ) × ℕ := fun s => (frestrictLe n s, s (n + 1))
  have hf : Measurable f := (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hpre : f ⁻¹' (A ×ˢ ({j} : Set ℕ)) = {s | s n = i ∧ s (n + 1) = j} := by
    ext s
    simp [f, A, frestrictLe]
  have hbase : (Kernel.partialTraj (X := fun _ : ℕ => ℕ) k 0 n h) A = μ {s | s n = i} := by
    have hmap : μ.map (frestrictLe n) = Kernel.partialTraj (X := fun _ : ℕ => ℕ) k 0 n h := by
      change (Kernel.traj (X := fun _ : ℕ => ℕ) k 0 h).map _ = _
      exact Kernel.traj_map_frestrictLe_apply (X := fun _ : ℕ => ℕ) (κ := k) 0 n h
    rw [← hmap, Measure.map_apply (measurable_frestrictLe n) hA]
    rfl
  calc
    _ = μ.map f (A ×ˢ ({j} : Set ℕ)) := by rw [Measure.map_apply hf (hA.prod (measurableSet_singleton j)), hpre]
    _ = ((Kernel.partialTraj (X := fun _ : ℕ => ℕ) k 0 n h) ⊗ₘ k n) (A ×ˢ ({j} : Set ℕ)) := by
      have heq : (Kernel.partialTraj (X := fun _ : ℕ => ℕ) k 0 n h) ⊗ₘ k n = μ.map f := by
        change _ = (Kernel.traj (X := fun _ : ℕ => ℕ) k 0 h).map _
        exact Kernel.partialTraj_compProd_eq_map_traj (X := fun _ : ℕ => ℕ) (κ := k) (x₀ := h) (Nat.zero_le n)
      rw [heq]
    _ = ∫⁻ x in A, k n x {j} ∂(Kernel.partialTraj (X := fun _ : ℕ => ℕ) k 0 n h) :=
      Measure.compProd_apply_prod hA (measurableSet_singleton j)
    _ = ∫⁻ _ in A, ENNReal.ofReal (F.transitionProb i j) ∂(Kernel.partialTraj (X := fun _ : ℕ => ℕ) k 0 n h) := by
      apply setLIntegral_congr_fun hA
      intro x hx
      change F.nextAttemptKernel n x {j} = ENNReal.ofReal (F.transitionProb i j)
      rw [nextAttemptKernel_singleton]
      exact congrArg (fun v => ENNReal.ofReal (F.transitionProb v j)) hx
    _ = _ := by rw [setLIntegral_const, hbase]

private lemma attemptStreamLaw_ae_zero (F : DAGFlow q) :
    ∀ᵐ s : ℕ → ℕ ∂F.attemptStreamLaw, s 0 = 0 := by
  let h : ↑(Finset.Iic 0) → ℕ := fun _ => 0
  let A : Set (↑(Finset.Iic 0) → ℕ) := {x | x ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = 0}
  have hc : Measurable (fun x : ↑(Finset.Iic 0) → ℕ => x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply _
  have hA : MeasurableSet A := hc (measurableSet_singleton 0)
  have heq : F.attemptStreamLaw.map (frestrictLe 0) = Measure.dirac h := by
    unfold attemptStreamLaw
    rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
  have hm : F.attemptStreamLaw {s | s 0 = 0} = 1 := by
    have hm := congrArg (fun ν : Measure (↑(Finset.Iic 0) → ℕ) => ν A) heq
    rw [Measure.map_apply (measurable_frestrictLe 0) hA, Measure.dirac_apply_of_mem (show h ∈ A from rfl)] at hm
    exact hm
  exact (mem_ae_iff_prob_eq_one (measurableSet_stream_coord 0 0)).mpr hm

private lemma attemptStreamLaw_ae_increasing (F : DAGFlow q) :
    ∀ᵐ s : ℕ → ℕ ∂F.attemptStreamLaw, StrictMono s := by
  have hstep (n i j : ℕ) : ∀ᵐ s : ℕ → ℕ ∂F.attemptStreamLaw,
      s n = i → s (n + 1) = j → i < j := by
    by_cases hij : i < j
    · exact Eventually.of_forall (fun _ _ _ => hij)
    · have he := F.attemptStreamLaw_adjacent n i j
      rw [F.transitionProb_zero (le_of_not_gt hij), ENNReal.ofReal_zero, zero_mul] at he
      rw [ae_iff]
      simpa only [hij, imp_false, not_not, Classical.not_imp] using he
  have hall : ∀ᵐ s : ℕ → ℕ ∂F.attemptStreamLaw, ∀ n i j : ℕ,
      s n = i → s (n + 1) = j → i < j :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hstep n i j
  exact hall.mono (fun s hs => strictMono_nat_of_lt_succ (fun n => hs n (s n) (s (n + 1)) rfl rfl))

private def LegalStream (s : ℕ → ℕ) : Prop := s 0 = 0 ∧ StrictMono s

private lemma measurableSet_legalStream : MeasurableSet {s | LegalStream s} := by
  have heq : {s | LegalStream s} =
      {s : ℕ → ℕ | s 0 = 0} ∩ ⋂ n : ℕ, {s : ℕ → ℕ | s n < s (n + 1)} := by
    ext s
    simp only [LegalStream, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr Iff.rfl ⟨fun hs n => hs (Nat.lt_succ_self n), strictMono_nat_of_lt_succ⟩
  rw [heq]
  exact (measurableSet_stream_coord 0 0).inter
    (MeasurableSet.iInter (fun n => measurableSet_lt (measurable_pi_apply n) (measurable_pi_apply (n + 1))))

private def scheduleOfStream (s : ℕ → ℕ) : Continuation 0 :=
  if h : LegalStream s then ⟨s, h.1, h.2⟩ else Continuation.unitStep 0

private lemma scheduleOfStream_coordinate (s : ℕ → ℕ) (hs : LegalStream s) (n : ℕ) :
    (scheduleOfStream s).s n = s n := by unfold scheduleOfStream; rw [dite_eq_left hs]

private lemma measurable_scheduleOfStream : Measurable scheduleOfStream := by
  change Measurable[inferInstance, MeasurableSpace.comap Continuation.s inferInstance] scheduleOfStream
  rw [measurable_comap_iff, measurable_pi_iff]
  intro n
  have heq : (fun s : ℕ → ℕ => (Continuation.s ∘ scheduleOfStream) s n) =
      Set.piecewise {s | LegalStream s} (fun s => s n) (fun _ => (Continuation.unitStep 0).s n) := by
    ext s
    by_cases h : LegalStream s <;> simp [scheduleOfStream, Set.piecewise, h]
  rw [heq]
  exact (measurable_pi_apply n).piecewise measurableSet_legalStream measurable_const

/-- Probability law on infinite schedules constructed by the flow's Markov transitions. -/
def markovScheduleLaw (F : DAGFlow q) : Measure (Continuation 0) :=
  F.attemptStreamLaw.map scheduleOfStream

instance (F : DAGFlow q) : IsProbabilityMeasure F.markovScheduleLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_scheduleOfStream.aemeasurable).mpr inferInstance

private lemma markovScheduleLaw_coord (F : DAGFlow q) (n i : ℕ) :
    F.markovScheduleLaw {C | C.s n = i} = F.attemptStreamLaw {s | s n = i} := by
  unfold markovScheduleLaw
  have hs : MeasurableSet {C : Continuation 0 | C.s n = i} :=
    (Continuation.measurable_schedule_coordinate n) (measurableSet_singleton i)
  rw [Measure.map_apply measurable_scheduleOfStream hs]
  apply measure_congr
  filter_upwards [F.attemptStreamLaw_ae_zero.and F.attemptStreamLaw_ae_increasing] with s hs
  change ((scheduleOfStream s).s n = i) ↔ (s n = i)
  rw [scheduleOfStream_coordinate s hs n]

private lemma markovScheduleLaw_adjacent (F : DAGFlow q) (n i j : ℕ) :
    F.markovScheduleLaw {C | C.s n = i ∧ C.s (n + 1) = j} =
      ENNReal.ofReal (F.transitionProb i j) * F.markovScheduleLaw {C | C.s n = i} := by
  rw [F.markovScheduleLaw_coord n i, ← F.attemptStreamLaw_adjacent n i j]
  unfold markovScheduleLaw
  rw [Measure.map_apply measurable_scheduleOfStream]
  · apply measure_congr
    filter_upwards [F.attemptStreamLaw_ae_zero.and F.attemptStreamLaw_ae_increasing] with s hs
    change (((scheduleOfStream s).s n = i) ∧ ((scheduleOfStream s).s (n + 1) = j)) ↔
      ((s n = i) ∧ (s (n + 1) = j))
    rw [scheduleOfStream_coordinate s hs n, scheduleOfStream_coordinate s hs (n + 1)]
  · exact ((Continuation.measurable_schedule_coordinate n) (measurableSet_singleton i)).inter
      ((Continuation.measurable_schedule_coordinate (n + 1)) (measurableSet_singleton j))

private lemma visits_coord_disjoint (i : ℕ) :
    Pairwise (fun n m => Disjoint {C : Continuation 0 | C.s n = i} {C : Continuation 0 | C.s m = i}) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro C hn hm
  exact hnm (C.strictMono.injective (hn.trans hm.symm))

private lemma traverses_coord_disjoint (i j : ℕ) :
    Pairwise (fun n m =>
      Disjoint {C : Continuation 0 | C.s n = i ∧ C.s (n + 1) = j}
        {C : Continuation 0 | C.s m = i ∧ C.s (m + 1) = j}) := by
  intro n m hnm
  exact (visits_coord_disjoint i hnm).mono (fun _ h => h.1) (fun _ h => h.1)

private lemma markovScheduleLaw_traverses (F : DAGFlow q) (i j : ℕ) :
    F.markovScheduleLaw (Continuation.traverses i j) =
      ENNReal.ofReal (F.transitionProb i j) * F.markovScheduleLaw (Continuation.visits i) := by
  have hi : Continuation.visits i = ⋃ n : ℕ, {C : Continuation 0 | C.s n = i} := by
    ext C
    simp only [Continuation.visits, Set.mem_ofPred_eq, Set.mem_iUnion]
  have hij : Continuation.traverses i j =
      ⋃ n : ℕ, {C : Continuation 0 | C.s n = i ∧ C.s (n + 1) = j} := by
    ext C
    simp only [Continuation.traverses, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hij, hi, measure_iUnion (traverses_coord_disjoint i j),
    measure_iUnion (visits_coord_disjoint i)]
  · simp_rw [F.markovScheduleLaw_adjacent _ i j]
    rw [ENNReal.tsum_mul_left]
  · intro n
    exact (Continuation.measurable_schedule_coordinate n) (measurableSet_singleton i)
  · intro n
    exact ((Continuation.measurable_schedule_coordinate n) (measurableSet_singleton i)).inter
      ((Continuation.measurable_schedule_coordinate (n + 1)) (measurableSet_singleton j))

/-- The Markov schedule law realizes every edge of the prescribed flow. -/
theorem markovScheduleLaw_flow (F : DAGFlow q) (i j : ℕ) :
    (Continuation.flowOfMeasure q F.markovScheduleLaw).pi i j = F.pi i j := by
  let G := Continuation.flowOfMeasure q F.markovScheduleLaw
  have heq (a b : ℕ) : G.pi a b = F.transitionProb a b * G.rho a := by
    change (F.markovScheduleLaw (Continuation.traverses a b)).toReal =
      F.transitionProb a b * (F.markovScheduleLaw (Continuation.visits a)).toReal
    rw [F.markovScheduleLaw_traverses, ENNReal.toReal_mul, ENNReal.toReal_ofReal (F.transitionProb_nonneg a b)]
  have hrho (a : ℕ) : G.rho a = F.rho a := by
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      cases a with
      | zero => rw [G.rho_zero, F.rho_zero]
      | succ n =>
          rw [← G.in_sum (n + 1) (by omega), ← F.in_sum (n + 1) (by omega)]
          apply Finset.sum_congr rfl
          intro b hb
          rw [heq, ih b (Finset.mem_range.mp hb), mul_comm, F.rho_mul_transition]
  rw [heq, hrho, mul_comm, F.rho_mul_transition]

end DAGFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``DAGFlow.markovScheduleLaw_flow
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "DAGFlow.markovScheduleLaw_flow depends on disallowed axioms: {extra}"
