import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferMerge
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferLessNoisy
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassAOrder
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


def flatten (l : Tower X) : Layer X where
  U := Σ i, (l.inner i).U
  weight := {
    pmf := fun i => l.weight.pmf i.1 * (l.inner i.1).weight.pmf i.2
    nonneg := fun i => mul_nonneg (l.weight.nonneg i.1) ((l.inner i.1).weight.nonneg i.2)
    sum_one := by
      simp only [Fintype.sum_sigma,← Finset.mul_sum]
      refine Eq.trans ?_ l.weight.sum_one
      apply Finset.sum_congr rfl
      intro i _
      exact (congrArg (l.weight.pmf i * ·) (l.inner i).weight.sum_one).trans (mul_one _) }
  row i := (l.inner i.1).row i.2

lemma flatten_mix (l : Tower X) : (flatten l).mix = l.outer.mix := by
  apply Split.dist_eq
  intro x
  refine (Fintype.sum_sigma (fun i : Σ j, (l.inner j).U =>
    (flatten l).weight.pmf i * ((flatten l).row i).pmf x)).trans ?_
  simp only [Layer.mix,flatten,Tower.outer,Finset.mul_sum,mul_assoc] <;> rfl

lemma flatten_avg (l : Tower X) (A : DMC X Y) : (flatten l).avg A = l.avg A := by
  refine (Fintype.sum_sigma (fun i : Σ j, (l.inner j).U =>
    (flatten l).weight.pmf i * A.mutualInfo ((flatten l).row i))).trans ?_
  simp only [Layer.avg,flatten,Tower.avg,Finset.mul_sum,mul_assoc] <;> rfl

lemma tower_scaled (l : Tower X) (A : DMC X Y) (B : DMC X Z) {t d : ℝ}
    (h : ∀ P, t*A.mutualInfo P-B.mutualInfo P ≤ d) :
    t*l.avg A ≤ l.avg B + d := by
  rw [← flatten_avg,← flatten_avg]
  exact avg_bound _ _ _ h

theorem classA_merge [Nonempty X] (A : DMC X Y) (B : DMC X Z) (C : DMC X T)
    (hAB : MC A B) (hBC : LN B C) {r : Rate} (hr : r ∈ capacity A B C) :
    (r.1,r.2.1+r.2.2) ∈ pairRegion A B := by
  obtain ⟨⟨ha,hb,hc⟩,h⟩ := fano A B C r hr
  apply pair_limit A B ha (add_nonneg hb hc)
  intro ε he
  obtain ⟨n,hn,P,o⟩ := h (ε/2) (by positivity)
  obtain ⟨l,hl,hs,hm,hw⟩ := o.acb
  have hne : 0 ≤ (n:ℝ)*ε := by positivity
  have bc := ln_power hBC n
  refine ⟨n,hn,flatten l,?_,?_,?_⟩
  · have hc' := hm.trans (middle_ln bc l)
    unfold Tower.middle at hc'
    unfold Layer.info at hw ⊢
    rw [flatten_mix,flatten_avg]
    linarith only [hc',hw]
  · rw [flatten_avg]
    linarith only [hs,hne]
  · rw [flatten_mix,hl]
    linarith only [ordered_sum o (lift_mc hAB (scaled B A) n) (ClassA.ln_mc bc),hne]

open Lean in
run_cmd do
  for n in #[``flatten, ``flatten_mix, ``flatten_avg, ``tower_scaled, ``classA_merge] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
