import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CombineStep
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.BinaryLeaf
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset

theorem turns_trace {a b : ProbDist Bool} {z : Point} {u : List Bool}
    (h : Turns andLoss andLoss u a b z) :
    ∃ R : Trace u.length z, R.fromPair (prob a) (prob b) := by
  induction h with
  | leaf a b g h => exact leaf_trace a b g h
  | @left a b u s z k ih =>
    choose R hR using ih
    exact Trace.combine_step s.w R (p := fun i => prob (s.row i)) (q := fun _ => prob b)
      hR (prob_range a) (prob_range b) (s.mean true)
      (by rw [← sum_mul,s.w.sum_one,one_mul]) (fun _ => Or.inr rfl)
  | @right a b u s z k ih =>
    choose R hR using ih
    exact Trace.combine_step s.w R (p := fun _ => prob a) (q := fun i => prob (s.row i))
      hR (prob_range a) (prob_range b) (by rw [← sum_mul,s.w.sum_one,one_mul])
      (s.mean true) (fun _ => Or.inl rfl)

def fair := ProbDist.bernoulli (1/2) (by norm_num) (by norm_num)

theorem protocol_paths {t : ℕ} {z x : Point}
    (h : protocol andLoss andLoss t fair fair z)
    (hr : total x ≤ total z) (hd : distortion z ≤ distortion x) :
    x ∈ paths t := by
  obtain ⟨n,w,v,hv,rfl⟩ := h
  have aux (i : Fin n) : ∃ R : Trace t (v i), R.fromPair (1/2) (1/2) := by
    obtain ⟨u,hu,ht⟩ := hv i
    rw [← hu]
    exact turns_trace ht
  choose R hR using aux
  apply (Trace.combine w R).paths_of _ hr hd
  rintro ⟨i,l⟩
  exact hR i l

open Lean in
run_cmd do
  for n in #[``turns_trace, ``protocol_paths] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
