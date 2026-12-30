import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferVirtual
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferErasure
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


open ClassA

theorem erasure_outer [Nonempty X] (A : DMC X Y) (B : DMC X Z) (C : DMC X T)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h₁ : Degrades B (erase A t ht)) (h₂ : Degrades (erase A t ht) B)
    {r : Rate} (hr : r ∈ capacity A B C) :
    ∃ l : Layer X, Fintype.card l.U ≤ Fintype.card X + 2 ∧ r.2.2 ≤ l.info C ∧
      t*r.1+r.2.1+r.2.2 ≤ l.info C + t*l.avg A := by
  have h := equivalent_info A B ht h₁ h₂
  have he (P) : t*A.mutualInfo P - B.mutualInfo P ≤ 0 := by rw [h];simp
  have k : ∃ l : Layer X, r.2.2 ≤ l.info C ∧
      t*r.1+r.2.1+r.2.2 ≤ l.info C + l.avg B ∧ 0 ≤ B.mutualInfo l.mix := by
    apply layer_limit B C (a:=t*r.1+r.2.1) (b:=r.2.2) (s:=0)
    intro ε hε
    obtain ⟨n,hn,P,o⟩ := (fano A B C r hr).2 ε hε
    have u (Q) : t*(A.power n).mutualInfo Q - (B.power n).mutualInfo Q ≤ 0 := by
      simpa using sub_le_iff_le_add'.mpr (scaled A B ht he n Q)
    obtain ⟨l,_,hw,hp⟩ := transfer_cond _ _ _ o ht.1 u
    have hne : 0 ≤ (n:ℝ)*ε := by positivity
    refine ⟨n,hn,l,hw,?_,?_⟩
    · linarith only [hp,mul_le_mul_of_nonneg_left ht.2 hne]
    · linarith only [hne,dmc_mutualInfo_nonneg (B.power n) l.mix]
  obtain ⟨l,hw,hp,_⟩ := k
  obtain ⟨s,hm,hb,hc⟩ := compress_layer B C l
  have hi : (layer s).info C = l.info C := by rw [Layer.info,Layer.info,hm,hc]
  have ha : (layer s).avg B = t*(layer s).avg A := by
    simp only [Layer.avg,h,Finset.mul_sum,mul_left_comm t]
  refine ⟨layer s,?_,by rw [hi];exact hw,?_⟩
  · exact (Fintype.card_fin s.1.val).le.trans (Nat.le_of_lt_succ s.1.isLt)
  · rw [hi,← ha,hb]
    exact hp

open Lean in
run_cmd do
  for n in #[``erasure_outer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
