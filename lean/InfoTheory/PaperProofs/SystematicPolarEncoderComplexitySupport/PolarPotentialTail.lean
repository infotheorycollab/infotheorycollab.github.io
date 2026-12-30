import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BhattacharyyaPath
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrunedCircuit

/-! Expected-potential contraction and a finite Markov bound on uniform polar prefixes. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem polarPotential_sum_le {Channel : Type*} (minus plus : Channel → Channel) (potential : Channel → ℝ)
    {rho : ℝ} (hrho : 0 ≤ rho) (hstep : ∀ U, potential (minus U) + potential (plus U) ≤ 2 * rho * potential U)
    (n : ℕ) (U : Channel) :
    (∑ w : Word n, potential (syntheticPrefix minus plus U (List.ofFn w))) ≤
      (2 * rho) ^ n * potential U := by
  induction n generalizing U with
  | zero => simp [syntheticPrefix]
  | succ n ih =>
    rw [← (headWords n).sum_comp, Fintype.sum_prod_type]
    simp only [headWords, Fin.consEquiv_apply, List.ofFn_cons, syntheticPrefix, Fintype.sum_bool]
    rw [add_comm]
    calc
      _ ≤ (2 * rho) ^ n * potential (minus U) + (2 * rho) ^ n * potential (plus U) :=
        add_le_add (ih (minus U)) (ih (plus U))
      _ ≤ (2 * rho) ^ n * (2 * rho * potential U) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hstep U) (by positivity)
      _ = (2 * rho) ^ (n + 1) * potential U := by rw [pow_succ]; ring

/-- A set of prefixes on which a contracting nonnegative potential is at least `κ`
has a uniform fraction bounded by the decayed initial potential divided by `κ`. -/
theorem polarPotential_fraction_le {Channel : Type*} (minus plus : Channel → Channel)
    (potential : Channel → ℝ) {rho κ : ℝ} (hrho : 0 ≤ rho) (hκ : 0 < κ)
    (hnonneg : ∀ U, 0 ≤ potential U)
    (hstep : ∀ U, potential (minus U) + potential (plus U) ≤ 2 * rho * potential U)
    (n : ℕ) (U : Channel) (event : Word n → Prop) [DecidablePred event]
    (hevent : ∀ w, event w → κ ≤ potential (syntheticPrefix minus plus U (List.ofFn w))) :
    ((Finset.univ.filter event).card : ℝ) / 2 ^ n ≤ rho ^ n * potential U / κ := by
  let g : Word n → ℝ := fun w => potential (syntheticPrefix minus plus U (List.ofFn w))
  have hsum : ((Finset.univ.filter event).card : ℝ) * κ ≤ ∑ w, g w := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro w _
    by_cases hw : event w
    · simpa [hw, g] using hevent w hw
    · simpa [hw, g] using hnonneg (syntheticPrefix minus plus U (List.ofFn w))
  have ht := hsum.trans (polarPotential_sum_le minus plus potential hrho hstep n U)
  rw [mul_pow, mul_assoc] at ht
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n) hκ]
  simpa [mul_comm] using ht

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
