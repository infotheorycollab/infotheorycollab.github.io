import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FrameRates
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LevelGap
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

open Finset
open scoped Classical
variable {n : ℕ} {I : Type} [Fintype I] (p : ProbDist I) (F : I → Frame n)

def frameRegion : Set Point := {x |
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ total x ≤ 1 ∧
  x.1 ≤ ∑ i, p.pmf i * (F i).available₁ ∧
  x.2.1 ≤ ∑ i, p.pmf i * (F i).available₂ ∧
  (∑ i, p.pmf i * (F i).loss₁) ≤ x.2.2.1 ∧
  (∑ i, p.pmf i * (F i).loss₂) ≤ x.2.2.2}

theorem frame_subset [NeZero n] : frameRegion p F ⊆ affordable (2*n+2) := by
  rintro x ⟨hr,hs,ht,hx,hy,hd,he⟩
  choose z hz a b c d using fun i => (F i).project
  have mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
      ∑ i, p.pmf i * f i ≤ ∑ i, p.pmf i * g i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)
  refine ⟨hr,hs,ht,_,Protocol.pool p z hz,?_⟩
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact ⟨hx.trans (mono a),hy.trans (mono b),(mono c).trans hd,(mono d).trans he⟩

def allFrames (n : ℕ) : Set Point := {x | ∃ (j : ℕ) (w : ProbDist (Fin j))
  (D : Fin j → Frame n), x ∈ frameRegion w D}

theorem allFrames_subset (n : ℕ) [NeZero n] : allFrames n ⊆ affordable (2*n+2) := by
  rintro x ⟨_,w,D,h⟩
  exact frame_subset w D h

theorem allFrames_gap [NeZero n] {r s : ℝ}
    (h : (r,s,0,0) ∈ Strategy.level allFrames n) :
    r+s ≤ starRate - 9/(1024*((n:ℝ)+1)^2*log 2) ∧
    starRate - 9/(1024*((n:ℝ)+1)^2*log 2) < starRate - 0.012679/((n:ℝ)+1)^2 :=
  level_gap (allFrames_subset n) h
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.frameRegion, ``Xor.frame_subset, ``Xor.allFrames, ``Xor.allFrames_subset, ``Xor.allFrames_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
