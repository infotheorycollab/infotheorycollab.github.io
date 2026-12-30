import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TwoLoss

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel

def emptyTwo : Trace 2 := ⟨0,Fin.elim0⟩
def singleTwo (u : Bool) : Trace 2 := ⟨1,fun _ => u⟩
def fullTwo (u v : Bool) : Trace 2 := ⟨2,word u v⟩

theorem sum_trace_two (f : Trace 2 → ℝ) :
    ∑ y, f y = f emptyTwo + (f (singleTwo true) + f (singleTwo false)) +
      (f (fullTwo false false) + f (fullTwo false true) +
        f (fullTwo true false) + f (fullTwo true true)) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    ⟨fun b _ => b,fun x => x 0,fun _ => rfl,fun x => by funext i; fin_cases i; rfl⟩
  rw [Fintype.sum_sigma,Fin.sum_univ_three]
  change (∑ z : Fin 0 → Bool, f ⟨0,z⟩) + (∑ z : Fin 1 → Bool, f ⟨1,z⟩) +
    (∑ z : Fin 2 → Bool, f ⟨2,z⟩) = _
  rw [Fintype.sum_unique,← e.sum_comp (fun z => f ⟨1,z⟩),Fintype.sum_bool,two_sum]
  have hz (x : Fin 0 → Bool) : f ⟨0,x⟩ = f emptyTwo := by
    rw [show x = Fin.elim0 from Subsingleton.elim _ _]; rfl
  rw [hz]
  rfl

variable (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)

private theorem totalLoss_cons (T : ℕ) (a b c d : ℝ) :
    let V := deletionDMC q hq hq' 2
    totalLoss q hq hq' (T+1) a b c d =
    ∑ y, totalLoss q hq hq' T (a * V.trans (word false false) y)
      (b * V.trans (word false true) y) (c * V.trans (word true false) y)
      (d * V.trans (word true true) y) := by
  intro V
  unfold totalLoss
  dsimp only
  rw [← (Fin.consEquiv (fun _ : Fin (T+1) => Trace 2)).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  simp only [traceDMC, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
    mul_assoc,V]

private theorem singletons (T : ℕ) (a b c d : ℝ) :
    totalLoss q hq hq' T a 0 0 0 + totalLoss q hq hq' T 0 b 0 0 +
      totalLoss q hq hq' T 0 0 c 0 + totalLoss q hq hq' T 0 0 0 d = 0 := by
  simp [totalLoss,loss,negPLogP_zero]

set_option maxHeartbeats 1000000 in
theorem totalLoss_step (T : ℕ) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    totalLoss q hq hq' (T+1) a b c d =
      q^2 * totalLoss q hq hq' T a b c d +
      q*(1-q) * (totalLoss q hq hq' T (2*a) b c 0 +
        totalLoss q hq hq' T 0 b c (2*d)) := by
  have hr := sub_nonneg.mpr hq'
  rw [totalLoss_cons, sum_trace_two]
  have e (u v : Bool) : (deletionDMC q hq hq' 2).trans (word u v) emptyTwo = q^2 := by
    simp [deletionDMC,word,emptyTwo,deletionProb,List.ofFn_succ,subseqCount]
  have s (u v w : Bool) : (deletionDMC q hq hq' 2).trans (word u v) (singleTwo w) =
      q*(1-q) * ((if u = w then 1 else 0) + (if v = w then 1 else 0)) := by
    cases u <;> cases v <;> cases w <;>
      norm_num [deletionDMC,word,singleTwo,deletionProb,traceList,List.ofFn_succ,subseqCount] <;> ring
  have f (u v w z : Bool) : (deletionDMC q hq hq' 2).trans (word u v) (fullTwo w z) =
      if u = w ∧ v = z then (1-q)^2 else 0 := by
    cases u <;> cases v <;> cases w <;> cases z <;>
      norm_num [deletionDMC,word,fullTwo,deletionProb,traceList,List.ofFn_succ,subseqCount]
  simp only [e,s,f,Bool.false_eq_true,Bool.true_eq_false,and_true,
    and_false,↓reduceIte,one_add_one_eq_two,add_zero,zero_add,mul_one,mul_zero]
  rw [singletons,add_zero,← totalLoss_scale q hq hq' T ha hb hc hd (sq_nonneg _),mul_add,
    ← totalLoss_scale q hq hq' T (by positivity : 0 ≤ 2*a) hb hc le_rfl (mul_nonneg hq hr),
    ← totalLoss_scale q hq hq' T le_rfl hb hc (by positivity : 0 ≤ 2*d) (mul_nonneg hq hr)]
  simp only [mul_zero]
  rw [add_comm (totalLoss q hq hq' T 0 _ _ _)]
  ring_nf

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``sum_trace_two,``totalLoss_step] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
