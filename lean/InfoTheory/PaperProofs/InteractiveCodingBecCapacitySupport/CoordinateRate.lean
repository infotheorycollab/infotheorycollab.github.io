import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.CoordinateSignal
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.IndependentBlocks

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

namespace CoordinateType

def phaseType (phase : Bool) : CoordinateType := if phase then .flagsOne else .flagsZero

def toggleWord (old : Bool → Bool) (b phase : Bool) : Bool :=
  if b = phase then !(old phase) else old phase

theorem toggle_type (old : Bool → Bool) (b phase : Bool) :
    decide (toggleWord old b phase ≠ old phase) = changed b (phaseType phase) := by
  cases b <;> cases phase <;> simp [toggleWord, phaseType, changed]

theorem fair_phase_law :
    (ProbDist.bernoulli (1/2) (by norm_num) (by norm_num)).map phaseType =
      law (1/2) (by norm_num) le_rfl := by
  classical
  have h (t : CoordinateType) :
      ((ProbDist.bernoulli (1/2) (by norm_num) (by norm_num)).map phaseType).pmf t =
        (law (1/2) (by norm_num) le_rfl).pmf t := by
    cases t <;> norm_num [phaseType, ProbDist.map, ProbDist.bernoulli, law, Fintype.sum_bool]
  exact equal_laws h

theorem alternating_coordinate_rate {ε p : ℝ} (hε : ε < 1) (hp : 0 < p)
    (hp' : p ≤ 1/2) (b : Bool) :
    (1 - ε) / (2 * usefulDeliveries p hp hp' b) ≤ (1 - ε) / 4 ∧
    ((1 - ε) / (2 * usefulDeliveries p hp hp' b) = (1 - ε) / 4 ↔ p = 1/2) := by
  have h := (non_speculative_bound p hp hp' b).2.2
  have hh : 0 < 2 * usefulDeliveries p hp hp' b := by linarith [h.1]
  refine ⟨div_le_div_of_nonneg_left (sub_nonneg.mpr hε.le) (by norm_num) (by linarith [h.1]), ?_⟩
  rw [div_eq_div_iff hh.ne' (by norm_num)]
  rw [← h.2]
  constructor
  · intro he
    have hx : (1 - ε) * (4 - 2 * usefulDeliveries p hp hp' b) = 0 := by linarith
    have hz := (mul_eq_zero.mp hx).resolve_left (sub_pos.mpr hε).ne'
    linarith only [hz]
  · intro he
    rw [he]
    ring

end CoordinateType
end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
