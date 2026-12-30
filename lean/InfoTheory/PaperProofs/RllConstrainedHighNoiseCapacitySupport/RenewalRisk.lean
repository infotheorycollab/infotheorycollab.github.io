import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRaw
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnChain

/-! At data positions repair only increases the sign. The only
negative discrepancies with the conditional raw mean are the two
fixed guard ones. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {n L : ℕ}

lemma rawData_sign (x : Words (n+1)) (i : ℕ) :
    rawData L x i = spin (alternateBit (x (cellNumber n L i))
      (i-(cellNumber n L i).val*L)) := (alternate_spin _ _).symm

lemma data_order (L : ℕ) (x : Words (n+1)) (i : ℕ) :
    rawData L x i ≤ spin (dataBit L x i) := by
  rw [rawData_sign,dataBit]
  unfold blockCell
  split
  · exact le_rfl
  unfold cellBit
  split
  · rename_i h
    rw [h,alternateBit]
    cases x (cellNumber n L i) <;> simp [repairBit,spin]
    split <;> norm_num
  exact le_rfl

def guardFlag (x : Descriptor n L) (i : ℕ) :=
  (if i = 4 then (1:ℝ) else 0) + (if i = (renewalBlocks n L).last x then (1:ℝ) else 0)

lemma guard_sum (x : Descriptor n L) :
    ∑ i : Fin ((renewalBlocks n L).last x+1), guardFlag x i.val = 2 := by
  rw [Fin.sum_univ_eq_sum_range (guardFlag x)]
  have hu : 4 < (renewalBlocks n L).last x+1 := by simp [renewalBlocks]
  simp [guardFlag,sum_add_distrib,hu]
  norm_num

lemma guard_mean (n L : ℕ) :
    av (renewalBlocks n L).stationary (fun z => guardFlag z.1 z.2.val) =
      2/(renewalBlocks n L).mean := by
  rw [Blocks.average]
  simp only [guard_sum,av_const]

lemma guard_bound (x : Descriptor n L) (i : ℕ) :
    |spin (blockRead x i)-rawBlock x i| ≤
      spin (blockRead x i)-rawBlock x i + 2*guardFlag x i := by
  by_cases h : 6 ≤ i ∧ i < (n+1)*L+x.1.val+6
  · rw [rawBlock,ite_eq_left h,blockRead,ite_eq_right (not_lt.mpr h.1),
      ite_eq_left h.2,abs_of_nonneg (sub_nonneg.mpr (data_order _ _ _))]
    unfold guardFlag
    split_ifs <;> linarith
  rw [rawBlock,ite_eq_right h]
  unfold blockRead guardFlag
  change |spin _ - 0| ≤ spin _ - 0 +
    2*((if i = 4 then 1 else 0)+(if i = (n+1)*L+x.1.val+7 then 1 else 0))
  split_ifs <;> first | omega | simp_all [spin] <;> norm_num

lemma raw_stationary (n L : ℕ) :
    av (renewalBlocks n L).stationary rawSign = 0 := by
  rw [Blocks.average,renewal_average]
  have he (u : Fin (L+1)) : av (iidDist fairSeed (n+1)) (fun x =>
      ∑ i : Fin ((n+1)*L+u.val+7+1), rawBlock (u,x) i.val) = 0 := by
    rw [av_sum _ (fun (i : Fin ((n+1)*L+u.val+7+1)) (x : Words (n+1)) =>
      rawBlock (u,x) i.val)]
    simp [rawBlock_zero]
  rw [div_eq_zero_iff]
  left
  rw [← av_const (ProbDist.uniform (α := Fin (L+1))) 0]
  exact congrArg _ (funext he)

lemma renewal_discrepancy (n L : ℕ) :
    av (renewalBlocks n L).stationary (fun z =>
      |spin ((renewalBlocks n L).chain.emit z)-rawSign z|) ≤
      (renewalBlocks n L).chain.source.bias + 4/(renewalBlocks n L).mean := by
  let B := renewalBlocks n L
  let f := fun z : B.State => spin (B.chain.emit z)
  let g := fun z : B.State => guardFlag z.1 z.2.val
  have h : av B.stationary (fun z => |f z-rawSign z|) ≤
      av B.stationary (fun z => f z-rawSign z + 2*g z) :=
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (guard_bound z.1 z.2.val)
      (B.stationary.nonneg z)
  rw [av_add,av_sub,av_scale] at h
  have he : av B.stationary g = 2/B.mean := guard_mean n L
  have hf : av B.stationary f = B.chain.source.bias := B.chain.bias.symm
  have hg : av B.stationary rawSign = 0 := raw_stationary n L
  rw [he,hf,hg] at h
  exact h.trans_eq (by unfold B; ring)

end
run_cmd do
  for result in #[``rawData_sign, ``data_order, ``guard_sum, ``guard_mean,
      ``guard_bound, ``raw_stationary, ``renewal_discrepancy] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
