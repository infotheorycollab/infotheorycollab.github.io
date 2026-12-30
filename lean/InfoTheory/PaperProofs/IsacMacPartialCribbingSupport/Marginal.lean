import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Subword
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LocalPrice
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Bridge Known.Operational Dialogue
namespace Block
variable {m n b : ℕ} {M N A B : Type} [Fintype A] [Fintype B]
  [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]

theorem project (P : Fin n → ProbDist A) (h : b*m ≤ n) (r : Fin b) (a : A) :
    (piProdDist P).map (fun x => view (m:=m) a x r) = piProdDist (P ∘ offset h r) := by
  have hin : Function.Injective (offset h r) := by
    intro i j e
    exact congrArg Prod.snd (offset_inj h (a₁:=(r,i)) (a₂:=(r,j)) e)
  have hv : (fun x : Fin n → A => view (m:=m) a x r) = fun x => x ∘ offset h r :=
    funext fun x => funext fun i => view_at _ _ _ _ _
  rw [hv]
  apply probDist_eq_of_pmf
  intro y
  have he := restrict_prod P _ hin y
  simp only [ProbDist.map,piProdDist,Function.comp_apply]
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro x _
  split <;> rename_i e <;> simp [e]

theorem source_project (M : Type) [Fintype M] [Nonempty M] (P : ProbDist A)
    (h : b*m ≤ n) (r : Fin b) (a : A) :
    (inputs M n P).map (fun x => view (m:=m) a x.1 r) = iidDist P m := by
  have hf : (inputs M n P).fst = iidDist P n := by
    apply probDist_eq_of_pmf
    intro w
    simp [inputs,Record.source,ProbDist.fst,ProbDist.prod,← Finset.mul_sum,ProbDist.sum_one]
  change (inputs M n P).map ((fun x => view (m:=m) a x r) ∘ Prod.fst) = _
  rw [← map_comp_eq,map_fst_eq_fst,hf]
  exact project (fun _ => P) h r a

theorem block_mean (M N : Type) [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
    (P : ProbDist A) (Q : ProbDist B) (h : b*m ≤ n) (r : Fin b) (a : A) (c : B)
    (f : (Fin m → A) → (Fin m → B) → ℝ) :
    average (inputs M n P) (inputs N n Q)
      (fun x y => f (view a x.1 r) (view c y.1 r)) =
    average (iidDist P m) (iidDist Q m) f := by
  rw [← source_project M P h r a,← source_project N Q h r c]
  unfold average
  simp_rw [project_mean]
end Block
open Lean in
run_cmd do
  for n in #[``Block.project, ``Block.source_project, ``Block.block_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
