import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Protocol
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Protocol
variable {a : ProbDist A} {b : ProbDist B} {t : ℕ}
  {d : A → B → D → ℝ} {e : B → A → E → ℝ}

theorem reindex {I : Type} [Fintype I] (p : ProbDist I) (z : I → Point)
    (h : ∀ i, ∃ u : List Bool, u.length = t ∧ Turns d e u a b (z i)) :
    protocol d e t a b (∑ i, p.pmf i • z i) := by
  let f := Fintype.equivFin I
  refine ⟨_,p.map f,fun j => z (f.symm j),fun j => h _,?_⟩
  unfold mix
  apply Fintype.sum_equiv f
  intro i
  simp [ProbDist.map,f.injective.eq_iff]

theorem pool {I : Type} [Fintype I] (p : ProbDist I) (z : I → Point)
    (h : ∀ i, protocol d e t a b (z i)) :
    protocol d e t a b (∑ i, p.pmf i • z i) := by
  unfold protocol at h
  choose n w y hu hz using h
  let q : ProbDist (Σ i, Fin (n i)) :=
    { pmf := fun v => p.pmf v.1 * (w v.1).pmf v.2
      nonneg := fun v => mul_nonneg (p.nonneg _) ((w _).nonneg _)
      sum_one := by
        rw [Fintype.sum_sigma]
        refine Eq.trans (sum_congr rfl ?_) p.sum_one
        intro i _
        exact (mul_sum _ _ _).symm.trans ((congrArg (fun v => p.pmf i*v) (w i).sum_one).trans (mul_one _)) }
  have h' := reindex q (fun v => y v.1 v.2) (fun v => hu v.1 v.2)
  simpa only [hz,mix,q,Fintype.sum_sigma,smul_sum,mul_smul] using h'
end Protocol
open Lean in
run_cmd do
  for n in #[``Protocol.reindex, ``Protocol.pool] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
