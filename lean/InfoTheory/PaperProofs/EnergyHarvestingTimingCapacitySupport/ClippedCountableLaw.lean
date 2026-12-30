import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedCausalLaw

/-! A finite availability alphabet lets the clipped law retain the entire wait
table in a countable auxiliary without changing any timing functional. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace ClippedCausalLaw

variable {q : ℝ} {m : ℕ} {α : Type*} [MeasurableSpace α]

private theorem decoded_physicalProfile_eq (L : ClippedCausalLaw q m α) (hm : 1 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1) (a : α) (g : ℕ) (hg : g ≤ m) :
    MeasurableCausalLaw.decodedWait (m + 1) ((L.physicalLaw hm hq0 hq1).encodedWaitProfile (m + 1) a) g =
      L.wait a g := by
  rw [(L.physicalLaw hm hq0 hq1).decodedWait_encodedProfile]
  have hg' : g < m + 1 := by omega
  change (if h : g < m + 1 then (L.physicalLaw hm hq0 hq1).waitProfile (m + 1) a ⟨g, h⟩ else g) = _
  rw [dite_eq_left hg']
  change L.physicalWait a g = L.wait a g
  rw [L.physicalWait_eq_of_le a hg, decision, min_eq_left hg]

private theorem integral_profile_eq (L : ClippedCausalLaw q m α) (hm : 1 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1) (f : (ℕ → ℕ) → ℝ) :
    (∫ u, f (fun g => MeasurableCausalLaw.decodedWait (m + 1) u (min g m))
      ∂((L.physicalLaw hm hq0 hq1).encodedProfileLaw (m + 1) : Measure ℕ)) =
        ∫ a, f (L.decision a) ∂(L.auxiliaryLaw : Measure α) := by
  let F := L.physicalLaw hm hq0 hq1
  let k := F.encodedWaitProfile (m + 1)
  let B := fun u => f (fun g => MeasurableCausalLaw.decodedWait (m + 1) u (min g m))
  change (∫ u, B u ∂Measure.map k (L.auxiliaryLaw : Measure α)) = _
  rw [integral_map (F.measurable_encodedWaitProfile (m + 1)).aemeasurable
    (measurable_of_countable B).aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun a => congrArg f
    (funext (fun g => L.decoded_physicalProfile_eq hm hq0 hq1 a (min g m) (min_le_right _ _))))

/-- The law of the exact coded profile of a clipped strategy. -/
def countableProfile (L : ClippedCausalLaw q m α) (hm : 1 ≤ m) (hq0 : 0 < q) (hq1 : q < 1) :
    ClippedCausalLaw q m ℕ where
  auxiliaryLaw := (L.physicalLaw hm hq0 hq1).encodedProfileLaw (m + 1)
  wait := MeasurableCausalLaw.decodedWait (m + 1)
  measurable_wait g := measurable_of_countable _
  wait_ge u g _ _ := MeasurableCausalLaw.decodedWait_ge (m + 1) u g
  finiteMean := by
    have heq (t : ℕ) :
        waitTableOutput ((L.physicalLaw hm hq0 hq1).encodedProfileLaw (m + 1))
          (fun u g => MeasurableCausalLaw.decodedWait (m + 1) u (min g m)) q t =
            waitTableOutput L.auxiliaryLaw L.decision q t :=
      L.integral_profile_eq hm hq0 hq1 (fun w => causalWaitMass q w t)
    simp_rw [heq]
    exact L.finiteMean

/-- Coding the finite availability profile preserves the clipped output law,
mean, and mutual information exactly. -/
theorem countableProfile_functionals (L : ClippedCausalLaw q m α) (hm : 1 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (L.countableProfile hm hq0 hq1).output = L.output ∧
    (L.countableProfile hm hq0 hq1).mean = L.mean ∧
    (L.countableProfile hm hq0 hq1).mutualInfo = L.mutualInfo := by
  have hp : (L.countableProfile hm hq0 hq1).output = L.output := by
    funext t
    exact L.integral_profile_eq hm hq0 hq1 (fun w => causalWaitMass q w t)
  refine ⟨hp, by simp only [mean, hp], ?_⟩
  unfold mutualInfo
  rw [hp]
  congr 1
  exact L.integral_profile_eq hm hq0 hq1 (fun w => ∑' t, negMulLog (causalWaitMass q w t))

end ClippedCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``ClippedCausalLaw.countableProfile_functionals
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "ClippedCausalLaw.countableProfile_functionals depends on disallowed axioms: {extra}"
