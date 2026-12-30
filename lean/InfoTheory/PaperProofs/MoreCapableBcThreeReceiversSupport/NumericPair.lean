import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.BisoTower

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

namespace Numeric
open Biso
variable {A : DMC Bool Y} {B : DMC Bool Z} {L M : Law}

lemma pair (ha : Rep A L) (hb : Rep B M) (h : Compare L M) (x y : ℝ) :
    (x,y) ∈ pairRegion A B ↔ 0 ≤ x ∧ 0 ≤ y ∧ ∃ q ∈ Half,
      x ≤ L.f q ∧ y ≤ M.cap - M.f q ∧ x+y ≤ L.cap := by
  constructor
  · rintro ⟨hx,hy,l,hb',ha',hs⟩
    obtain ⟨H,hH,he⟩ := h
    obtain ⟨q,hq,eq⟩ := L.pre (ha.avg l)
    have hu := jensen ha hb hH he l
    rw [← eq,he _ hq] at hu
    exact ⟨hx,hy,q,hq,ha'.trans eq.ge,hb'.trans
      (sub_le_sub (hb.bounds _).2 hu),hs.trans (ha.bounds _).2⟩
  rintro ⟨hx,hy,q,hq,ha',hb',hs⟩
  obtain ⟨b,hb₀,e⟩ := flipProb zero_mem hq hq.1
  refine ⟨hx,hy,(chain zero_mem hb₀).outer,?_⟩
  change y ≤ _ ∧ x ≤ _ ∧ x+y ≤ _
  rw [Layer.info,chain_mix zero_mem hb₀ e hb,chain_outer zero_mem hb₀ e hb,
    chain_outer zero_mem hb₀ e ha,chain_mix zero_mem hb₀ e ha]
  exact ⟨hb',ha',hs⟩

/-- The exact one-dimensional upper test for pair support. -/
theorem pair_test (ha : Rep A L) (hb : Rep B M) (h : Compare L M)
    (hc : M.cap ≤ L.cap) {a b U : ℝ} (ha₀ : 0 ≤ a) (hab : a ≤ b) :
    (∀ x y, (x,y) ∈ pairRegion A B → a*x+b*y ≤ U) ↔
    ∀ q ∈ Half, min (a*L.f q+b*(M.cap-M.f q))
      (a*L.cap+(b-a)*(M.cap-M.f q)) ≤ U := by
  constructor
  · intro H q hq
    let y := M.cap - M.f q
    have hy : 0 ≤ y := sub_nonneg.mpr (M.range hq).2
    have hu : y ≤ L.cap := (sub_le_self _ (M.range hq).1).trans hc
    have hk := H (min (L.f q) (L.cap-y)) y ((pair ha hb h _ _).mpr
      ⟨le_min (L.range hq).1 (sub_nonneg.mpr hu),hy,q,hq,min_le_left _ _,
       le_rfl,le_sub_iff_add_le.mp (min_le_right _ _)⟩)
    change min (a*L.f q+b*y) (a*L.cap+(b-a)*y) ≤ U
    rcases min_choice (L.f q) (L.cap-y) with e | e
    · rw [e] at hk
      exact (min_le_left _ _).trans hk
    · rw [e] at hk
      exact (min_le_right _ _).trans (by linarith only [hk])
  intro H x y hr
  obtain ⟨_,_,q,hq,hx,hy,hs⟩ := (pair ha hb h _ _).mp hr
  apply le_trans _ (H q hq)
  refine le_min (add_le_add (mul_le_mul_of_nonneg_left hx ha₀)
    (mul_le_mul_of_nonneg_left hy (ha₀.trans hab))) ?_
  linarith only [mul_le_mul_of_nonneg_left hs ha₀,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hab)]

/-- With a less noisy first component, the rate sum is redundant at
the symmetric binary auxiliary. In particular this gives the entire
noiseless/BSC ray, including the point (11/20,1). -/
theorem ray_test (ha : Rep A L) (hb : Rep B M) (h : Compare L M) (hl : LN A B)
    {a b U : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) :
    (∀ x y, (x,y) ∈ pairRegion A B → a*x+b*y ≤ U) ↔
    ∀ q ∈ Half, a*L.f q + b*(M.cap-M.f q) ≤ U := by
  constructor
  · intro H q hq
    obtain ⟨v,hv,e⟩ := flipProb zero_mem hq hq.1
    have ht := hl (chain zero_mem hv).outer
    rw [Layer.info,Layer.info,chain_mix zero_mem hv e hb,chain_outer zero_mem hv e hb,
      chain_mix zero_mem hv e ha,chain_outer zero_mem hv e ha] at ht
    exact H _ _ ((pair ha hb h _ _).mpr ⟨(L.range hq).1,sub_nonneg.mpr (M.range hq).2,
      q,hq,le_rfl,le_rfl,by linarith⟩)
  intro H x y hr
  obtain ⟨_,_,q,hq,hx,hy,_⟩ := (pair ha hb h _ _).mp hr
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha₀)
    (mul_le_mul_of_nonneg_left hy hb₀)).trans (H q hq)

end Numeric

open Lean in
run_cmd do
  for n in #[``Numeric.pair, ``Numeric.pair_test, ``Numeric.ray_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
