import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TraceArimoto

/-! Topsøe's identity in bits, allowing zero reference mass on unreachable outputs. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem row_kl_sum (P Q : ProbDist Y) :
    klDivergence P Q = ∑ y, P.pmf y * log2 (P.pmf y / Q.pmf y) := by
  unfold klDivergence
  apply Finset.sum_congr rfl
  intro y _
  split
  · rename_i h
    rw [le_antisymm h (P.nonneg y), zero_mul]
  · rfl

private theorem row_kl_sub (P Q : ProbDist Y) (hs : AbsCont P Q) :
    klDivergence P Q = -shannonEntropy P - ∑ y, P.pmf y * log2 (Q.pmf y) := by
  rw [row_kl_sum,shannonEntropy,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rcases (P.nonneg y).eq_or_lt with h|h
  · simp [← h,negPLogP]
  have hq : Q.pmf y ≠ 0 := fun e => h.ne' (hs y e)
  rw [negPLogP, ite_eq_right h.not_ge]
  unfold log2
  rw [Real.log_div h.ne' hq]
  ring

theorem output_absCont (W : DMC X Y) (P : ProbDist X) (Q : ProbDist Y)
    (hs : ∀ x, AbsCont (dmcRow W x) Q) : AbsCont (W.joint P).snd Q := by
  intro y hy
  rw [Known.joint_snd_pmf]
  exact Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _ (hs x y hy)

theorem topsoe (W : DMC X Y) (P : ProbDist X) (Q : ProbDist Y)
    (hs : ∀ x, AbsCont (dmcRow W x) Q) :
    W.mutualInfo P = (∑ x, P.pmf x * klDivergence (dmcRow W x) Q) -
      klDivergence (W.joint P).snd Q := by
  rw [Known.mutualInfo_eq_entropy_output_sub, row_kl_sub _ Q (output_absCont W P Q hs)]
  simp_rw [row_kl_sub _ Q (hs _),mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have he : ∑ x, P.pmf x * ∑ y, (dmcRow W x).pmf y * log2 (Q.pmf y) =
      ∑ y, (W.joint P).snd.pmf y * log2 (Q.pmf y) := by
    simp_rw [Known.joint_snd_pmf,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
    rfl
  rw [he]
  change _ - (∑ x, P.pmf x * shannonEntropy (dmcRow W x)) = _
  ring

theorem topsoe_bound [Nonempty X] (W : DMC X Y) (Q : ProbDist Y)
    (hs : ∀ x, AbsCont (dmcRow W x) Q)
    {c : ℝ} (hk : ∀ x, klDivergence (dmcRow W x) Q ≤ c) : W.capacity ≤ c := by
  apply csSup_le (Known.capacity_set_nonempty W)
  rintro _ ⟨P,rfl⟩
  rw [topsoe W P Q hs]
  refine (sub_le_self _ (klDivergence_nonneg _ _ (output_absCont W P Q hs))).trans ?_
  calc
    _ ≤ ∑ x, P.pmf x * c :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hk x) (P.nonneg x)
    _ = c := by rw [← Finset.sum_mul,P.sum_one,one_mul]

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``row_kl_sum,``output_absCont,``topsoe,``topsoe_bound] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
