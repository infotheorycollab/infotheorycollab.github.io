import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Genie
import InfoTheory.Solutions.TraceReconstructionWorstCaseSupport.CatalogBridge
import InfoTheory.Solutions.TraceReconstructionWorstCaseSupport.Upstream

/-! Match arbitrary deletion probabilities, the full output alphabet and every
independent trace count to the checked mask model. -/

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel
open OAI.TraceReconstruction

theorem maskWeight_by_length {n : ℕ} (q : ℝ) (x a : Fin n → Bool) :
    maskWeight q a = (1-q) ^ (traceOfMask x a).length * q ^ (n - (traceOfMask x a).length) := by
  induction n with
  | zero => simp [maskWeight, traceOfMask]
  | succ n ih =>
    obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective a
    rw [Fin.consEquiv_apply, maskWeight_cons, traceOfMask_cons, ih (fun i => x i.succ) t]
    have hh := traceOfMask_length_le (fun i => x i.succ) t
    cases b
    · simp only [Bool.false_eq_true, ite_false, Nat.succ_sub hh, pow_succ]
      ring
    · simp only [ite_true, List.length_cons, Nat.succ_sub_succ_eq_sub, pow_succ]
      ring

theorem mask_trace_eq {n : ℕ} (q : ℝ) (x : Fin n → Bool) (w : List Bool) :
    traceMass q x w = deletionProb q (List.ofFn x) w := by
  have hc : (∑ a : Fin n → Bool, if traceOfMask x a = w then (1:ℕ) else 0) =
      subseqCount (List.ofFn x) w := TraceReconstructionWorstCaseBridge.sum_masks_eq_subseqCount x w
  unfold traceMass deletionProb
  rw [List.length_ofFn]
  split
  · rw [← hc, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : traceOfMask x a = w
    · rw [maskWeight_by_length q x a, h]
      simp
    · simp [h]
  · rename_i hh
    exact Finset.sum_eq_zero fun a _ => ite_eq_right (fun he : traceOfMask x a = w =>
      hh (he ▸ traceOfMask_length_le x a))

theorem mask_tv_eq {n : ℕ} (q : ℝ) (hq : q ∈ Set.Icc 0 1) (u v : Fin n → Bool) (T : ℕ) :
    ((completeTraceLaw q hq u).product T).tv ((completeTraceLaw q hq v).product T) =
      tvDistance (dmcRow (traceDMC q hq.1 hq.2 T n) u) (dmcRow (traceDMC q hq.1 hq.2 T n) v) := by
  let e : InfoTheory.Solutions.DnaStorageUnorderedChannel.Trace n ≃ BoundedTrace n :=
    TraceReconstructionWorstCaseBridge.traceEquiv n
  let f := Equiv.arrowCongr (Equiv.refl (Fin T)) e
  unfold FiniteLaw.tv tvDistance
  rw [← Equiv.sum_comp f]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  have he (x : Fin n → Bool) :
      ((completeTraceLaw q hq x).product T).mass (f z) =
      (dmcRow (traceDMC q hq.1 hq.2 T n) x).pmf z := by
    change ∏ i, traceMass q x (List.ofFn (z i).2) =
      ∏ i, deletionProb q (List.ofFn x) (List.ofFn (z i).2)
    exact Finset.prod_congr rfl fun i _ => mask_trace_eq _ _ _
  rw [he, he]

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``maskWeight_by_length, ``mask_trace_eq, ``mask_tv_eq] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
