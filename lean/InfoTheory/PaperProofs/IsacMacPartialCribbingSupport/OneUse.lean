import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Raise
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FanoClosure
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

open Finset
def localBound (r D : ℝ) := 0 ≤ r ∧ 0 ≤ D ∧
  ∃ (j : ℕ) (w : ProbDist (Fin j)) (p : Fin j → ProbDist Bool)
    (g : Fin j → Bool → Bool × Bool),
    (∑ i, w.pmf i * prob (p i)) = 1/2 ∧
    r ≤ ∑ i, w.pmf i * shannonEntropy (p i) ∧
    (∑ i, w.pmf i * risk fair (p i) andLoss (g i)) ≤ D

def oneUse : Set Point := {x | localBound x.1 x.2.2.2 ∧ localBound x.2.1 x.2.2.1}

theorem local_fano {r D : ℝ} (h : localBound r D) : 0 ≤ D ∧ r ≤ fano D := by
  obtain ⟨_,hD,j,w,p,g,_,hr,hd⟩ := h
  exact ⟨hD,fano_bound w p g hr hd⟩

theorem one_use_bound {x : Point} (h : x ∈ closure (convexHull ℝ oneUse)) :
    x.1 ≤ fano x.2.2.2 ∧ x.2.1 ≤ fano x.2.2.1 := by
  let fst : Point →ₗ[ℝ] ℝ := LinearMap.fst _ _ _
  let snd : Point →ₗ[ℝ] ℝ × ℝ × ℝ := LinearMap.snd _ _ _
  let two := (LinearMap.fst ℝ ℝ (ℝ × ℝ)).comp snd
  let tail := (LinearMap.snd ℝ ℝ (ℝ × ℝ)).comp snd
  let d := (LinearMap.fst ℝ ℝ ℝ).comp tail
  let e := (LinearMap.snd ℝ ℝ ℝ).comp tail
  exact ⟨(fano_closed (I:=oneUse) fst e (by change Continuous (fun z : Point => z.1); fun_prop)
      (by change Continuous (fun z : Point => z.2.2.2); fun_prop)
      (fun _ hy => local_fano hy.1) x h).2,
    (fano_closed (I:=oneUse) two d (by change Continuous (fun z : Point => z.2.1); fun_prop)
      (by change Continuous (fun z : Point => z.2.2.1); fun_prop)
      (fun _ hy => local_fano hy.2) x h).2⟩

theorem zero_local : localBound 0 0 := by
  refine ⟨le_rfl,le_rfl,2,ProbDist.uniform,![coin lo,coin hi],
    ![fun b => (b,false),fun b => (b,true)],?_,?_,?_⟩
  · norm_num [Fin.sum_univ_two,prob,coin,lo,hi,ProbDist.bernoulli,ProbDist.uniform]
  · exact sum_nonneg fun i _ => mul_nonneg (ProbDist.nonneg _ _) (Bridge.shannonEntropy_nonneg _)
  · norm_num [Fin.sum_univ_two,risk,Fintype.sum_bool,coin,lo,hi,ProbDist.bernoulli,andLoss]

theorem one_use_max : IsGreatest
    {s : ℝ | ∃ r t, (r,t,0,0) ∈ closure (convexHull ℝ oneUse) ∧ s = r+t} 0 := by
  refine ⟨⟨0,0,subset_closure (subset_convexHull ℝ _ (show (0,0,0,0) ∈ oneUse from
    ⟨zero_local,zero_local⟩)),by norm_num⟩,?_⟩
  rintro _ ⟨r,t,h,rfl⟩
  have u := one_use_bound h
  norm_num [fano,cap,binary] at u
  exact add_nonpos u.1 u.2
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.localBound, ``Xor.oneUse, ``Xor.local_fano, ``Xor.one_use_bound, ``Xor.zero_local, ``Xor.one_use_max] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
