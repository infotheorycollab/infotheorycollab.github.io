import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferPenalty
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferSupport
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


variable [Nonempty X] (A : DMC X Y) (B : DMC X Z) (C : DMC X T) (W : DMC X V)

theorem transfer (hBC : MC B C) (hw : LN W C) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {r : Rate} (hr : r ∈ capacity A B C) :
    (max (t*r.1+r.2.1-penalty A B W t) 0,r.2.2) ∈ pairRegion B C ∧
    t*r.1+r.2.1+r.2.2 ≤ B.capacity + penalty A B W t := by
  have h := virtual_transfer A B C W (d:=gap A W t) (e:=gap W B 1) ht hBC hw
    (fun P => (gap_max A W t).2 ⟨P,rfl⟩)
    (fun P => by simpa using (gap_max W B 1).2 (show 1*W.mutualInfo P-B.mutualInfo P ∈
      Set.range (fun Q => 1*W.mutualInfo Q-B.mutualInfo Q) from ⟨P,rfl⟩)) hr
  refine ⟨h,?_⟩
  have k := pair_sum B C h
  dsimp only at k
  unfold penalty
  linarith only [k,le_max_left (t*r.1+r.2.1-(gap A W t+gap W B 1)) 0]

theorem sandwich (hBC : MC B C) (hw : LN W C)
    (eg : ∀ p ∈ pairRegion B C, (0,p.1,p.2) ∈ capacity A B C)
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) :
    pairValue B C b c ≤ value A B C (a,b,c) ∧
    value A B C (a,b,c) ≤ pairValue B C b c + b*penalty A B W (a/b) := by
  have hb := ha.trans_le hab
  have ht : a/b ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ha.le hb.le,
    (div_le_iff₀ hb).mpr (by simpa using hab)⟩
  apply compare_values A B C B C _ hb.le hc
    (fun p hp => ⟨_,eg p hp,by simp [score,pairScore]⟩)
  intro r hr
  refine ⟨_,(transfer A B C W hBC hw ht hr).1,?_⟩
  simp only [score,pairScore]
  linarith only [mul_le_mul_of_nonneg_left
    (le_max_left (a/b*r.1+r.2.1-penalty A B W (a/b)) 0) hb.le,
    congrArg (· * r.1) (div_mul_cancel₀ a hb.ne')]

theorem exact_cone (hAB : MC A B) (hBC : MC B C) (hBW : MC B W) (hw : LN W C)
    (eg : ∀ p ∈ pairRegion B C, (0,p.1,p.2) ∈ capacity A B C)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hk : a ≤ kappa A W*b) :
    value A B C (a,b,c) = pairValue B C b c := by
  have aw : MC A W := fun P => (hBW P).trans (hAB P)
  have hab := hk.trans ((mul_le_mul_of_nonneg_right (kappa_le A W aw) hb.le).trans_eq (one_mul b))
  have k := sandwich A B C W hBC hw eg ha hab hc
  have ht := (div_le_iff₀ hb).mpr hk
  have hd : penalty A B W (a/b) ≤ 0 := by
    obtain ⟨P,hP⟩ := (gap_max A W (a/b)).1
    obtain ⟨Q,hQ⟩ := (gap_max W B 1).1
    unfold penalty
    rw [← hP,← hQ]
    linarith only [kappa_bound A W ht P,hBW Q]
  exact le_antisymm (k.2.trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hb.le hd))) k.1

open Lean in
run_cmd do
  for n in #[``transfer, ``sandwich, ``exact_cone] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
