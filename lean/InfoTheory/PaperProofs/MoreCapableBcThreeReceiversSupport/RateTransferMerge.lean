import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferLimit
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferFano
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


variable [Nonempty X] (A : DMC X Y) (B : DMC X Z) (C : DMC X T)

theorem merge13 (hAB : MC A B) (hBC : MC B C) {r : Rate} (hr : r ∈ capacity A B C) :
    (r.1+r.2.1,r.2.2) ∈ pairRegion A C := by
  obtain ⟨⟨ha,hb,hc⟩,h⟩ := fano A B C r hr
  apply pair_limit A C (add_nonneg ha hb) hc
  intro ε he
  obtain ⟨n,hn,P,o⟩ := h ε he
  have ab := lift_mc hAB (scaled B A) n
  have bc := lift_mc hBC (scaled C B) n
  obtain ⟨l,hl,_,_,hw,hp⟩ := o.same ab
  refine ⟨n,hn,l.outer,hw,by linarith only [hp],?_⟩
  rw [hl]
  linarith only [ordered_sum o ab bc]

theorem merge12 (hAB : MC A B) (hBC : MC B C) {r : Rate} (hr : r ∈ capacity A B C) :
    (r.1+r.2.2,r.2.1) ∈ pairRegion A B := by
  obtain ⟨⟨ha,hb,hc⟩,h⟩ := fano A B C r hr
  apply pair_limit A B (add_nonneg ha hc) hb
  intro ε he
  obtain ⟨n,hn,P,o⟩ := h ε he
  have ab := lift_mc hAB (scaled B A) n
  have bc := lift_mc hBC (scaled C B) n
  obtain ⟨l,hl,hs,hm,hw⟩ := o.cab
  refine ⟨n,hn,l.outer,hw,?_,?_⟩
  · unfold Tower.middle at hm
    have ac : MC (A.power n) (C.power n) := fun Q => (bc Q).trans (ab Q)
    linarith only [hs,hm,tower_mc ac l]
  · rw [hl]
    linarith only [ordered_sum o ab bc]

theorem project23 (hBC : MC B C) {r : Rate} (hr : r ∈ capacity A B C) :
    (r.2.1,r.2.2) ∈ pairRegion B C := by
  obtain ⟨⟨_,hb,hc⟩,h⟩ := fano A B C r hr
  apply pair_limit B C hb hc
  intro ε he
  obtain ⟨n,hn,P,o⟩ := h ε he
  have bc := lift_mc hBC (scaled C B) n
  obtain ⟨l,hl,_,hm,hw⟩ := o.abc
  have hne : 0 ≤ (n:ℝ)*ε := by positivity
  refine ⟨n,hn,l.outer,hw,?_,?_⟩
  · unfold Tower.middle at hm
    have hpos : 0 ≤ l.avg (B.power n) := Finset.sum_nonneg fun i _ =>
      mul_nonneg (l.weight.nonneg _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg ((l.inner i).weight.nonneg _) (dmc_mutualInfo_nonneg ..))
    linarith only [hm,hpos,hne]
  · obtain ⟨v,hv,hs,hb',_⟩ := o.cba
    unfold Tower.middle at hb'
    rw [hl,← hv]
    linarith only [hs,hb',tower_mc bc v,avg_le v.outer (B.power n),hne]

open Lean in
run_cmd do
  for n in #[``merge13, ``merge12, ``project23] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
