import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Binary
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.HellingerPointwise

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge

variable {Y : Type*} [Fintype Y]

/-- Squared Hellinger distance in the convention of Lemma 1. -/
noncomputable def traceHellingerSq (P Q : ProbDist Y) : ℝ := 1 - traceAffinity P Q

theorem traceHellingerSq_eq_sum (P Q : ProbDist Y) :
    traceHellingerSq P Q = ∑ y, (Real.sqrt (P.pmf y) - Real.sqrt (Q.pmf y))^2 / 2 := by
  have he (y : Y) : (Real.sqrt (P.pmf y) - Real.sqrt (Q.pmf y))^2 / 2 =
      (P.pmf y + Q.pmf y) / 2 - Real.sqrt (P.pmf y * Q.pmf y) := by
    rw [sub_sq, Real.sq_sqrt (P.nonneg y), Real.sq_sqrt (Q.nonneg y),
      Real.sqrt_mul (P.nonneg y)]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, P.sum_one, Q.sum_one]
  norm_num [traceHellingerSq, traceAffinity]

private theorem bit_term_nat {x : ℝ} (hx : 0 ≤ x) :
    negPLogP x * Real.log 2 = -(x * Real.log x) := by
  rcases hx.eq_or_lt with he | he
  · subst x; simp [negPLogP]
  have h₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  simp only [negPLogP, ite_eq_right he.not_ge, log2]
  field_simp

theorem binary_mutualInfo_hellinger (W : DMC Bool Y) (P : ProbDist Bool) :
    W.mutualInfo P * Real.log 2 ≤ traceHellingerSq (dmcRow W false) (dmcRow W true) := by
  have hsum := P.sum_one
  rw [Fintype.sum_bool] at hsum
  have htrue : P.pmf true = 1-P.pmf false := by linarith
  rw [Known.mutualInfo_eq_entropy_output_sub, shannonEntropy, Fintype.sum_bool,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_mul, traceHellingerSq_eq_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [sub_mul, add_mul, mul_assoc, mul_assoc, bit_term_nat ((W.joint P).snd.nonneg y),
    bit_term_nat (W.nonneg true y), bit_term_nat (W.nonneg false y),
    Known.joint_snd_pmf, Fintype.sum_bool, htrue,
    add_comm ((1-P.pmf false) * W.trans true y)]
  change _ ≤ (Real.sqrt (W.trans false y) - Real.sqrt (W.trans true y))^2 / 2
  linarith only [hellinger_pointwise (P.nonneg false) (pmf_le_one P false)
    (W.nonneg false y) (W.nonneg true y)]

theorem binaryCapacity_le_hellinger (W : DMC Bool Y) :
    W.capacity ≤ traceHellingerSq (dmcRow W false) (dmcRow W true) / Real.log 2 := by
  apply csSup_le (Known.capacity_set_nonempty W)
  rintro _ ⟨P, rfl⟩
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    (binary_mutualInfo_hellinger W P)

theorem binaryCapacity_le_tv_hellinger (W : DMC Bool Y) :
    W.capacity ≤ min (tvDistance (dmcRow W false) (dmcRow W true))
      (traceHellingerSq (dmcRow W false) (dmcRow W true) / Real.log 2) :=
  le_min (binaryCapacity_le_tv W) (binaryCapacity_le_hellinger W)

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``traceHellingerSq_eq_sum, ``binary_mutualInfo_hellinger,
      ``binaryCapacity_le_hellinger, ``binaryCapacity_le_tv_hellinger] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
