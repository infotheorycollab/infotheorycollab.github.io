import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.OneUse
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.OuterSlice
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

open Finset
variable {I : Type} [Fintype I] (w : ProbDist I) (s : I → Split fair)
  (d : ∀ i, Fin (s i).n → Bool → Pair)

def activeRisk := ∑ i, w.pmf i * ∑ j, (s i).w.pmf j *
  risk fair ((s i).row j) andLoss (d i j)

def remainder := ∑ i, w.pmf i * ∑ j, (s i).w.pmf j * shannonEntropy ((s i).row j)

def observations : ProbDist (Σ i, Fin (s i).n) where
  pmf z := w.pmf z.1 * (s z.1).w.pmf z.2
  nonneg z := mul_nonneg (w.nonneg _) ((s _).w.nonneg _)
  sum_one := by
    rw [Fintype.sum_sigma]
    refine Eq.trans (sum_congr rfl ?_) w.sum_one
    intro i _
    exact (mul_sum _ _ _).symm.trans ((congrArg (fun v => w.pmf i*v) (s i).w.sum_one).trans (mul_one _))

theorem active_bound {r D : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ D)
    (hu : r ≤ remainder w s) (hv : activeRisk w s d ≤ D) : localBound r D := by
  let f := Fintype.equivFin (Σ i, Fin (s i).n)
  have inv (x) : f.symm (f x) = x := f.symm_apply_apply x
  let p := fun z : Σ i, Fin (s i).n => (s z.1).row z.2
  let g := fun z : Σ i, Fin (s i).n => d z.1 z.2
  have ip (x) : (p ∘ f.symm) (f x) = p x := congrArg p (inv x)
  have ig (x) : (g ∘ f.symm) (f x) = g x := congrArg g (inv x)
  refine ⟨hr,hd,_,(observations w s).map f,p ∘ f.symm,g ∘ f.symm,?_,?_,?_⟩
  · rw [project_mean _ _ (fun i => prob ((p ∘ f.symm) i))]
    simp only [ip]
    simp only [Fintype.sum_sigma,observations,p,prob,mul_assoc]
    refine Eq.trans (b := ∑ i, w.pmf i * fair.pmf true) (sum_congr rfl ?_) ?_
    · intro i _
      exact (mul_sum _ _ _).symm.trans (congrArg (fun t => w.pmf i * t) ((s i).mean true))
    · rw [← sum_mul,w.sum_one,one_mul]
      rfl
  · rw [project_mean _ _ (fun i => shannonEntropy ((p ∘ f.symm) i))]
    simp only [ip,ig]
    simpa only [Fintype.sum_sigma,observations,
      p,remainder,mul_sum,mul_assoc] using hu
  · rw [project_mean _ _ (fun i => risk fair ((p ∘ f.symm) i) andLoss ((g ∘ f.symm) i))]
    simp only [ip,ig]
    simpa only [Fintype.sum_sigma,observations,
      g,p,activeRisk,mul_sum,mul_assoc] using hv
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.activeRisk, ``Xor.remainder, ``Xor.observations, ``Xor.active_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
