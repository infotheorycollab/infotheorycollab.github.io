import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTMarkovWords
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! The infinite Markov word law and its next-letter conditional law
on every finite prefix event. -/

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

abbrev MarkovHistory (s n : ℕ) := ↑(Finset.Iic n) → Fin s

/-- Kernel of the next letter conditioned on a finite trajectory. -/
def markovHistoryKernel {s : ℕ} (M : PosMarkov s) (n : ℕ) :
    Kernel (MarkovHistory s n) (Fin s) :=
  Kernel.ofFunOfCountable fun h => (markovNextPMF M (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure

instance {s : ℕ} (M : PosMarkov s) (n : ℕ) : IsMarkovKernel (markovHistoryKernel M n) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (markovNextPMF M (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure
    infer_instance

/-- One whole Markov word with a fixed initial letter. -/
def markovWordStreamLaw {s : ℕ} (M : PosMarkov s) (i : Fin s) : Measure (ℕ → Fin s) :=
  Kernel.traj (X := fun _ => Fin s) (markovHistoryKernel M) 0 (fun _ => i)

instance {s : ℕ} (M : PosMarkov s) (i : Fin s) : IsProbabilityMeasure (markovWordStreamLaw M i) := by
  unfold markovWordStreamLaw
  infer_instance

/-- A sampled Markov word starts with the prescribed letter. -/
theorem markovWordStreamLaw_initial {s : ℕ} (M : PosMarkov s) (i : Fin s) :
    (markovWordStreamLaw M i).map (fun w => w 0) = Measure.dirac i := by
  let initial (h : MarkovHistory s 0) : Fin s := h ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  have hm : Measurable initial := measurable_pi_apply _
  let h : MarkovHistory s 0 := fun _ => i
  change Measure.map (initial ∘ frestrictLe (π := fun _ : ℕ => Fin s) 0)
    (Kernel.traj (X := fun _ => Fin s) (markovHistoryKernel M) 0 h) = _
  rw [← Measure.map_map hm (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe_apply,
    Kernel.partialTraj_self, Kernel.id_apply, Measure.map_dirac' hm]

set_option maxHeartbeats 1000000 in
/-- On an arbitrary event determined by the observed word through time
`n`, its next letter has precisely the transition law of the last state. -/
theorem markovWordStreamLaw_next_event {s : ℕ} (M : PosMarkov s) (i r j : Fin s) (n : ℕ)
    (A : Set (MarkovHistory s n)) (hA : MeasurableSet A)
    (hEnd : ∀ h ∈ A, h ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = r) :
    markovWordStreamLaw M i {w | frestrictLe n w ∈ A ∧ w (n + 1) = j} =
      ENNReal.ofReal (M.P r j) * markovWordStreamLaw M i {w | frestrictLe n w ∈ A} := by
  let μ := markovWordStreamLaw M i
  let h : MarkovHistory s 0 := fun _ => i
  let ν := Kernel.partialTraj (X := fun _ => Fin s) (markovHistoryKernel M) 0 n h
  let f : (ℕ → Fin s) → MarkovHistory s n × Fin s := fun w => (frestrictLe n w, w (n + 1))
  have hMap : μ.map (frestrictLe n) = ν := by
    change (Kernel.traj (X := fun _ => Fin s) (markovHistoryKernel M) 0 h).map _ = _
    exact Kernel.traj_map_frestrictLe_apply (X := fun _ => Fin s) (κ := markovHistoryKernel M) 0 n h
  have hExtend : ν ⊗ₘ markovHistoryKernel M n = μ.map f := by
    change _ = (Kernel.traj (X := fun _ => Fin s) (markovHistoryKernel M) 0 h).map _
    exact Kernel.partialTraj_compProd_eq_map_traj (X := fun _ => Fin s)
      (κ := markovHistoryKernel M) (x₀ := h) (Nat.zero_le n)
  have hF : Measurable f := (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  calc
    _ = μ.map f (A ×ˢ ({j} : Set (Fin s))) := by
      rw [Measure.map_apply hF (hA.prod (measurableSet_singleton j))]
      rfl
    _ = ∫⁻ x in A, markovHistoryKernel M n x {j} ∂ν := by
      rw [← hExtend, Measure.compProd_apply_prod hA (measurableSet_singleton j)]
    _ = ∫⁻ _ in A, ENNReal.ofReal (M.P r j) ∂ν := by
      apply setLIntegral_congr_fun hA
      intro x hx
      change (markovNextPMF M (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure {j} = _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), markovNextPMF_apply, hEnd x hx]
    _ = _ := by
      rw [setLIntegral_const, ← hMap, Measure.map_apply (measurable_frestrictLe n) hA]
      rfl

/-- The stationary initial distribution for the source. -/
def markovStationaryPMF {s : ℕ} (M : PosMarkov s) : PMF (Fin s) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (M.pi i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (M.pi_pos i).le),
      M.pi_isProbVec.2, ENNReal.ofReal_one])

/-- Source trajectory started in its stationary distribution. -/
def stationaryMarkovSourceLaw {s : ℕ} (M : PosMarkov s) : Measure (ℕ → Fin s) :=
  Kernel.trajMeasure (X := fun _ => Fin s) (markovStationaryPMF M).toMeasure (markovHistoryKernel M)

instance {s : ℕ} (M : PosMarkov s) : IsProbabilityMeasure (stationaryMarkovSourceLaw M) := by
  unfold stationaryMarkovSourceLaw
  infer_instance

/-- The stationary source's next-state law is the original transition
kernel, conditional on the observed history. -/
theorem stationaryMarkovSourceLaw_next {s : ℕ} (M : PosMarkov s) (n : ℕ) :
    ((stationaryMarkovSourceLaw M).map (frestrictLe n)) ⊗ₘ markovHistoryKernel M n =
      (stationaryMarkovSourceLaw M).map (fun w => (frestrictLe n w, w (n + 1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => Fin s) (μ₀ := (markovStationaryPMF M).toMeasure)
    (κ := markovHistoryKernel M) (a := n)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
