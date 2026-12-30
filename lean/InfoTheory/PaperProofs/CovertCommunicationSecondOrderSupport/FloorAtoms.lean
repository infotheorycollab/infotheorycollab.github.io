import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorCutoff

/-! Geometric decay of the maximum null atom and the message bound at fixed blocklength. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_atoms (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ z, (iidDist (dmcRow W false) n).pmf z ≤ η := by
  let P := dmcRow W false
  have hnon : (univ : Finset Z).Nonempty := by
    by_contra h
    have h1 := P.sum_one
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at h1
    norm_num at h1
  obtain ⟨x,_,hx⟩ := exists_max_image univ P.pmf hnon
  have hlt : P.pmf x < 1 := by
    by_contra! h
    have he (y : Z) : y = x := by
      by_contra hy
      have hxy := sum_le_sum_of_subset_of_nonneg
        (subset_univ ({y,x} : Finset Z)) (fun i _ _ => P.nonneg i)
      rw [sum_pair hy,P.sum_one] at hxy
      linarith only [h,hxy,show 0 < P.pmf y from hw y]
    have hone (Q : ProbDist Z) : Q.pmf x = 1 := by
      simpa only [show (univ : Finset Z) = {x} by ext y; simp [he y],sum_singleton] using Q.sum_one
    have hext (Q R : ProbDist Z) (h : Q.pmf = R.pmf) : Q = R := by
      cases Q; cases R; congr
    apply hne
    apply hext
    funext y
    rw [he y,hone,hone]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (P.nonneg x) hlt
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn z
  have hb := prod_le_prod₀ (s := univ) (fun i _ => P.nonneg (z i))
    (fun i _ => hx (z i) (mem_univ _))
  rw [prod_const,card_univ,Fintype.card_fin] at hb
  exact hb.trans hn.le

theorem floor_message_bound {B : DMC Bool Y} {W : DMC Bool Z} {ε : ℝ}
    {cover : ProbDist (Fin n → Z) → Prop} (hε : ε < 1)
    (h : KeylessMeasure B W ε n cover M) : M ≤ Fintype.card Y ^ n := by
  obtain ⟨_,enc,dec,herr,_⟩ := h
  have hs : Function.Surjective dec := by
    intro m
    by_contra! hh
    have h := herr m
    simp only [ite_eq_left (hh _)] at h
    have hu := (dmcRow (B.power n) (enc m)).sum_one
    change ∑ y, (B.power n).trans (enc m) y = 1 at hu
    linarith
  simpa using Fintype.card_le_of_surjective dec hs

end
open Lean in
run_cmd do
  for decl in [``floor_atoms,
      ``floor_message_bound] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
