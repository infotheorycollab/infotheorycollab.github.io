import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.BisoRepresentation
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassAOuter
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.NumericDual
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.NumericPair
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.NumericSlope
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.NumericVirtual
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferSandwich
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferWeights
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferErasureCone
import Lean.Util.CollectAxioms

/-!
Exact capacity and weight cones for three-receiver more-capable broadcast channels.
The Nair–Xia achievability input is their seven-inequality Theorem 1.
The pair regions are El Gamal's single-letter regions for ordered channels.
-/

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open RateTransfer
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]
  {A : DMC X Y} {B : DMC X Z} {C : DMC X T} {W : DMC X V}

theorem tensor (A : DMC X Y) (B : DMC X Z) : Scaled A B := by
  intro t d ht h
  exact scaled A B ht h

theorem outer (hAB : MC A B) (hBC : LN B C) : capacity A B C ⊆ outerA A B C :=
  ClassA.outer_le hAB hBC (fano A B C) (tensor B A) (tensor C B)

theorem class_a_plus (hAB : MC A B) (hB : Degrades B W) (hC : LN W C) (hA : LN A W)
    (nx : nairXia A B C ⊆ capacity A B C) :
    capacity A B C = supMC A B C :=
  ClassA.plus hAB hB hC hA (fano A B C) (tensor B A) (tensor C B) nx

theorem binary_inputs (A : DMC Bool Y) (B : DMC Bool Z) (C : DMC Bool T)
    (nx : nairXia A B C ⊆ capacity A B C) :
    MC A B → MC B C → LN B C → Biso.Inputs A B C :=
  fun hab hbc hln => ⟨theta A B C,outer hab hln,inner A B C hln nx,
    fun _ hr => merge13 A B C hab hbc hr⟩

lemma kappa_eq {k : ℝ} (hk : k ≤ 1)
    (h : ∀ t : ℝ, (∀ P, t*A.mutualInfo P ≤ W.mutualInfo P) ↔ t ≤ k) :
    kappa A W = k := by
  refine le_antisymm ((h _).mp (kappa_bound A W le_rfl)) ?_
  rw [kappa]
  split
  · rename_i hn
    refine le_csInf hn ?_
    rintro _ ⟨P,hp,rfl⟩
    exact (le_div_iff₀ hp).mpr ((h k).mpr le_rfl P)
  exact hk

/-- Proposition 5 after the explicit finite tests of channel order, endpoint slope and witness. -/
theorem doubly_non_ln [Nonempty X] (hab : MC A B) (hbc : MC B C) (eg : Embeddings A B C)
    (hk : 3/8 < kappa A C) (h₂ : 8*B.capacity < 9*C.capacity)
    {p : ℝ × ℝ} (hp : p ∈ pairRegion B C) (hg : 9*C.capacity < 8*p.1 + 9*p.2) :
    value A B C (3,8,9) = pairValue B C 8 9 ∧ 9*C.capacity < pairValue B C 8 9 ∧
    ∀ r ∈ capacity A B C, score (3,8,9) r = value A B C (3,8,9) →
      r.1 = 0 ∧ 0 < r.2.1 ∧ 0 < r.2.2 := by
  have hcc : LN C C := fun _ => le_rfl
  have e : value A B C (3,8,9) = pairValue B C 8 9 :=
    exact_cone A B C C hab hbc hbc hcc eg.bc (by norm_num) (by norm_num)
      (by norm_num) (by linarith)
  have hl := hg.trans_le (pair_upper B C (u:=8) (v:=9) (by norm_num) (by norm_num) hp)
  refine ⟨e,hl,?_⟩
  intro r hr hs
  rw [e] at hs
  obtain ⟨_,hc,l,h₃,_,hx⟩ := project23 A B C hbc hr
  have hb := pair_sum B C (project23 A B C hbc hr)
  have hd : r.2.2 ≤ C.capacity := by
    apply h₃.trans
    have hn : 0 ≤ l.avg C :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (l.weight.nonneg i) (Known.dmc_mutualInfo_nonneg C (l.row i))
    exact (sub_le_self _ hn).trans (Known.mutualInfo_le_capacity C l.mix)
  have ht : kappa A C ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith,kappa_le A C fun P => (hbc P).trans (hab P)⟩
  have hm := virtual_transfer A B C C (d:=0) (e:=0) ht hbc hcc
    (fun P => sub_nonpos.mpr (kappa_bound A C le_rfl P)) (fun P => sub_nonpos.mpr (hbc P)) hr
  have hv := pair_upper B C (u:=8) (v:=9) (by norm_num) (by norm_num) hm
  simp only [pairScore,add_zero,sub_zero] at hv
  apply Numeric.positive_optimum (a:=8*kappa A C) (b:=8) (c:=9) (h:=pairValue B C 8 9)
    (by linarith) (by norm_num) (by norm_num) (cap_positive A B C hr)
    (show r.2.1 ≤ B.capacity from (le_add_of_nonneg_right hc).trans hb) hd (h₂.trans hl) hl hs
  linarith only [hv,le_max_left (kappa A C*r.1+r.2.1) 0]

/-- Proposition 6, both weight cones, after the explicit tests on the four marginals. -/
theorem two_cones [Nonempty X] (hab : MC A B) (hbc : MC B C) (hbw : MC B W)
    (hw : LN W C) (hac : LN A C) (eg : Embeddings A B C)
    (hk : kappa A W = 27/80)
    (h₁ : Degrades B (erase A (11/20) (by constructor <;> norm_num)))
    (h₂ : Degrades (erase A (11/20) (by constructor <;> norm_num)) B)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a ≤ 27/80*b → value A B C (a,b,c) = pairValue B C b c) ∧
    (b ≤ 20/11*a → 20/11*a ≤ c → value A B C (a,b,c) = pairValue A C a c) := by
  refine ⟨fun he => exact_cone A B C W hab hbc hbw hw eg.bc ha hb hc.le
    (by rwa [hk]),?_⟩
  intro he hf
  exact erasure_cone A B C _ (by norm_num) h₁ h₂ hac eg.ac ha.le hc.le
    (by linarith) (by linarith)

theorem ray_max {D : DMC Bool Y} {E : DMC Bool Z} {L M : Biso.Law}
    (ha : Biso.Rep D L) (hb : Biso.Rep E M) (h : Biso.Compare L M) (hl : LN D E)
    {a b : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) :
    IsGreatest ((fun q => a*L.f q + b*(M.cap-M.f q)) '' Biso.Half) (pairValue D E a b) := by
  have hs : Biso.Half ⊆ Set.Icc (0:ℝ) 1 := fun _ hq =>
    ⟨hq.1, le_trans hq.2 (by norm_num)⟩
  let f := fun q => a*L.f q + b*(M.cap-M.f q)
  have hc : ContinuousOn f Biso.Half :=
    (continuousOn_const.mul (L.cont.mono hs)).add
      (continuousOn_const.mul (continuousOn_const.sub (M.cont.mono hs)))
  obtain ⟨q,hq,hf⟩ := isCompact_Icc.exists_isMaxOn (show Biso.Half.Nonempty from
    ⟨0,Biso.zero_mem⟩) hc
  have upper := (Numeric.ray_test ha hb h hl ha₀ hb₀ (U:=pairValue D E a b)).mp
    (fun _ _ hp => pair_upper D E ha₀ hb₀ hp)
  refine ⟨⟨q,hq,le_antisymm (upper q hq) ?_⟩,?_⟩
  · apply csSup_le ((pair_nonempty D E).image _)
    rintro _ ⟨⟨x,y⟩,hp,rfl⟩
    exact (Numeric.ray_test ha hb h hl ha₀ hb₀ (U:=f q)).mpr (fun _ hz => hf hz) x y hp
  rintro _ ⟨s,hz,rfl⟩
  exact upper s hz

open Lean in
run_cmd do
  for n in #[``Numeric.positive_optimum, ``tensor, ``kappa_eq, ``doubly_non_ln, ``two_cones, ``ray_max, ``outer, ``class_a_plus, ``ClassA.cardinality, ``binary_inputs, ``Biso.symmetric_capacity, ``Biso.criterion, ``Biso.bec_bsc_bsc, ``RateTransfer.merge12, ``RateTransfer.merge13, ``RateTransfer.project23, ``scaled_cond, ``Ratio.positive_ratio, ``Numeric.dual, ``Numeric.pair_test, ``Numeric.ray_test, ``Numeric.slope_test, ``Numeric.virtual_ln, ``Numeric.virtual_scale,
      ``ClassA.coupling, ``ClassA.plus_chain, ``pair_sum, ``weights1, ``weights13, ``weights12, ``weights23, ``classA_merge, ``weightsA, ``gap_max, ``penalty_nonneg, ``transfer, ``sandwich, ``exact_cone, ``erasure_outer, ``erasure_cone] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
