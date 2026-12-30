import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferFlatten
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


variable (A : DMC X Y) (B : DMC X Z) (C : DMC X T)

lemma transfer_cond {a b c t d : ℝ} {P : ProbDist X}
    (o : Orders A B C P a b c) (ht : 0 ≤ t)
    (h : ∀ Q, t*A.mutualInfo Q - B.mutualInfo Q ≤ d) :
    ∃ l : Layer X, l.mix = P ∧ c ≤ l.info C ∧ t*a+b-d ≤ l.avg B := by
  obtain ⟨l,hl,ha,hb,hc⟩ := o.abc
  refine ⟨l.outer,hl,hc,?_⟩
  unfold Tower.middle at hb
  linarith only [hb,mul_le_mul_of_nonneg_left ha ht,tower_scaled l A B h]

lemma transfer_sum (W : DMC X V) {a b c t d e : ℝ} {P : ProbDist X}
    (o : Orders A B C P a b c) (ht : 0 ≤ t) (hw : LN W C)
    (h : ∀ Q, t*A.mutualInfo Q - W.mutualInfo Q ≤ d)
    (g : ∀ Q, W.mutualInfo Q - B.mutualInfo Q ≤ e) :
    t*a+b+c-(d+e) ≤ B.mutualInfo P := by
  obtain ⟨l,hl,ha,hc,hb⟩ := o.acb
  have k := hc.trans (middle_ln hw l)
  have j := avg_bound l.outer W B (t:=1) (d:=e) (fun Q => by simpa using g Q)
  unfold Tower.middle at k
  unfold Layer.info at hb
  rw [hl] at hb
  linarith only [k,hb,j,tower_scaled l A W h,mul_le_mul_of_nonneg_left ha ht]

theorem virtual_transfer [Nonempty X] (W : DMC X V) {t d e : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hBC : MC B C) (hw : LN W C)
    (h : ∀ Q, t*A.mutualInfo Q - W.mutualInfo Q ≤ d)
    (g : ∀ Q, W.mutualInfo Q - B.mutualInfo Q ≤ e)
    {r : Rate} (hr : r ∈ capacity A B C) :
    (max (t*r.1+r.2.1-(d+e)) 0,r.2.2) ∈ pairRegion B C := by
  rcases le_total (t*r.1+r.2.1-(d+e)) 0 with hneg | hpos
  · rw [max_eq_right hneg]
    obtain ⟨hb,hc,l,h₁,h₂,h₃⟩ := project23 A B C hBC hr
    exact ⟨le_rfl,hc,l,h₁,hb.trans h₂,(add_le_add hb le_rfl).trans h₃⟩
  rw [max_eq_left hpos]
  obtain ⟨⟨_,_,hc⟩,hf⟩ := fano A B C r hr
  apply pair_limit B C hpos hc
  intro ε hε
  obtain ⟨n,hn,P,o⟩ := hf ε hε
  have u (Q) := sub_le_iff_le_add'.mpr (scaled A W ht h n Q)
  have v (Q) : (W.power n).mutualInfo Q - (B.power n).mutualInfo Q ≤ n*e := by
    simpa using sub_le_iff_le_add'.mpr
      (scaled W B (t:=1) (d:=e) (by simp) (fun Q => by simpa using g Q) n Q)
  obtain ⟨l,hl,hc',hp⟩ := transfer_cond _ _ _ o ht.1 (d:=n*(d+e))
    (fun Q => by linarith only [u Q,v Q])
  have he := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ (n:ℝ)*ε by positivity)
  refine ⟨n,hn,l,hc',by linarith only [hp,he],?_⟩
  rw [hl]
  linarith only [he,transfer_sum _ _ _ _ o ht.1 (ln_power hw n) u v]

open Lean in
run_cmd do
  for n in #[``transfer_cond, ``transfer_sum, ``virtual_transfer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
