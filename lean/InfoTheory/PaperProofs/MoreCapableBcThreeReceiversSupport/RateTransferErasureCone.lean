import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferSupport
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferErasureOuter
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


theorem erasure_cone [Nonempty X] (A : DMC X Y) (B : DMC X Z) (C : DMC X T)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ht' : 0 < t)
    (h₁ : Degrades B (erase A t ht)) (h₂ : Degrades (erase A t ht) B)
    (hAC : LN A C) (eg : ∀ p ∈ pairRegion A C, (p.1,0,p.2) ∈ capacity A B C)
    {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b ≤ a/t) (hd : a/t ≤ c) :
    value A B C (a,b,c) = pairValue A C a c := by
  suffices h : ∀ r ∈ capacity A B C, ∃ p ∈ pairRegion A C,
      score (a,b,c) r ≤ pairScore a c p + 0 by
    have k := compare_values A B C A C (a,b,c) ha hc
      (fun p hp => ⟨_,eg p hp,by simp [score,pairScore]⟩) h
    exact le_antisymm (by simpa using k.2) k.1
  intro r hr
  obtain ⟨l,_,hw,hs⟩ := erasure_outer A B C ht h₁ h₂ hr
  have hpos : 0 ≤ l.avg A := Finset.sum_nonneg fun i _ =>
    mul_nonneg (l.weight.nonneg i) (dmc_mutualInfo_nonneg ..)
  have hsum := hAC l
  change l.info C ≤ A.mutualInfo l.mix - l.avg A at hsum
  refine ⟨(l.avg A,l.info C),⟨hpos,(cap_positive A B C hr).2.2.trans hw,
    l,le_rfl,le_rfl,by dsimp;linarith only [hsum]⟩,?_⟩
  simp only [score,pairScore]
  have he := div_mul_cancel₀ a ht'.ne'
  linarith only [mul_le_mul_of_nonneg_right hb (cap_positive A B C hr).2.1,
    mul_le_mul_of_nonneg_left hs (div_nonneg ha ht.1),
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hd),
    congrArg (· * r.1) he,congrArg (· * l.avg A) he]

open Lean in
run_cmd do
  for n in #[``erasure_cone] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
