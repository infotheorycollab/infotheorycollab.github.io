module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Tight
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.PairAchieve
import Mathlib.Tactic.Linarith

/-!
# Necessity of the two dimension inequalities

A minimum word through the larger flat is periodic in its coordinate
directions. Its trace on the complementary coordinates of the smaller
flat is a delta function, so the degree controls the codimension.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

theorem Alternate.periodic (hr : r+2 ≤ m) {J : Object r m} {R : Finset (Cube m)}
    (h : Alternate J R) {j : Fin m} (hj : j ∈ J.val) (x : Cube m) :
    flip ∅ j x ∈ R ↔ x ∈ R := by
  let D := R ∪ J.val.powerset
  let g := change ∅ j (by simp)
  have hfix : bits D (g x) + bits D x = 0 := by
    by_contra hn
    let E := univ.filter fun y => bits D (g y) + bits D y ≠ 0
    have he : 2^(r+1)*2 ≤ E.card := by
      have hh := min_weight (derivative_degree j h.2.2) ⟨x,hn⟩
      rwa [show m-(m-r-1-1) = r+1+1 by omega,pow_succ] at hh
    have hsub : E ⊆ D ∪ D.image g := by
      intro y hy
      by_contra hn
      have h₁ : y ∉ D := fun hh => hn (mem_union_left _ hh)
      have h₂ : g y ∉ D := fun hh => hn (mem_union_right _ (mem_image.mpr
        ⟨g y,hh,flip_flip ∅ j (by simp) y⟩))
      exact (mem_filter.mp hy).2 (by simp [bits,h₁,h₂])
    have hz : ∅ ∈ D := mem_union_right _ (by simp)
    have ht : g ∅ ∈ D := mem_union_right _ ((toggle_flat J.val hj ∅).mpr (by simp))
    have hi := card_pos.mpr (show (D ∩ D.image g).Nonempty from
      ⟨g ∅,mem_inter.mpr ⟨ht,mem_image.mpr ⟨_,hz,rfl⟩⟩⟩)
    have hs := he.trans (card_le_card hsub)
    have hu := card_union_add_card_inter D (D.image g)
    rw [card_image_of_injective _ g.injective,show D.card = 2^(r+1) from h.2.1] at hu
    omega
  have hi : flip ∅ j x ∈ D ↔ x ∈ D := by
    change g x ∈ D ↔ _
    by_cases a : g x ∈ D <;> by_cases b : x ∈ D <;> simp [bits,a,b] at *
  by_cases hx : x ∈ J.val.powerset
  · exact iff_of_false (disjoint_right.mp h.1 ((toggle_flat J.val hj _).mpr hx))
      (disjoint_right.mp h.1 hx)
  · simpa [D,toggle_flat J.val hj,hx] using hi

theorem Alternate.strip (hr : r+2 ≤ m) {J : Object r m} {R : Finset (Cube m)}
    (h : Alternate J R) (x : Cube m) (hx : x ∈ R) : x \ J.val ∈ R := by
  suffices ∀ K ⊆ J.val, x \ K ∈ R from this J.val Subset.rfl
  intro K
  induction K using Finset.induction_on with
  | empty => simp [hx]
  | @insert j K hj ih =>
    intro hk
    by_cases he : j ∈ x
    · have eq : x \ insert j K = flip ∅ j (x \ K) := by
        ext i
        simp only [mem_sdiff,mem_insert,mem_flip]
        grind
      rw [eq,h.periodic hr (hk (mem_insert_self _ _))]
      exact ih ((subset_insert _ _).trans hk)
    · have eq : x \ insert j K = x \ K := by ext; simp only [mem_sdiff,mem_insert]; grind
      rw [eq]
      exact ih ((subset_insert _ _).trans hk)

theorem Alternate.trace {J : Object r m} {R : Finset (Cube m)}
    (h : Alternate J R) (I : Cube m) (hi : Disjoint R I.powerset) :
    (I \ J.val).card ≤ m-r-1 := by
  by_contra! he
  have hz := h.2.2 _ he
  unfold anf at hz
  have eq (x) (hx : x ∈ (I \ J.val).powerset) :
      bits (R ∪ J.val.powerset) x = if x = ∅ then 1 else 0 := by
    have ho := disjoint_right.mp hi (flat_sub sdiff_subset hx)
    have heq : x ⊆ J.val ↔ x = ∅ := by
      refine ⟨fun h => eq_empty_of_forall_notMem fun j hj =>
        (mem_sdiff.mp (mem_powerset.mp hx hj)).2 (h hj),?_⟩
      rintro rfl
      simp
    simp [bits,ho,heq]
  rw [sum_congr rfl eq] at hz
  simp at hz

theorem usage_positive {I : Object r m} {f : Finset (Cube m) → ℝ} (hf : Valid I f)
    {R} (h : f R ≠ 0) {x} (hx : x ∈ R) : 0 < usage f x := by
  refine lt_of_lt_of_le (lt_of_le_of_ne (hf.1 R) (Ne.symm h)) ?_
  have hp (T) (ht : T ∈ univ) : 0 ≤ if x ∈ T then f T else 0 := by
    split <;> first | exact hf.1 _ | exact le_rfl
  simpa [hx,usage] using single_le_sum hp (mem_univ R)

theorem full_support {I : Object r m} {f : Finset (Cube m) → ℝ} (hf : Valid I f)
    (hd : ∑ R, f R = 2) (ha : ∀ R, f R ≠ 0 → R = I.val.powerset ∨ Alternate I R)
    (he : usage f ∅ = 1) {x} (hx : x ∉ I.val.powerset) (hx' : usage f x = 1)
    {R} (hR : f R ≠ 0) (hr : Alternate I R) : x ∈ R := by
  have bound (T) : (if x ∈ T then f T else 0) + (if ∅ ∈ T then f T else 0) ≤ f T := by
    by_cases h : f T = 0
    · simp [h]
    rcases ha _ h with rfl|ht
    · simp [hx]
    have hn := disjoint_right.mp ht.1 (show ∅ ∈ I.val.powerset by simp)
    simp only [hn,↓reduceIte,add_zero]
    split <;> first | exact le_rfl | exact hf.1 _
  have heq := equal_summands bound (by rw [sum_add_distrib,hd]; change usage f x + usage f ∅ = _; linarith) R
  have hn := disjoint_right.mp hr.1 (show ∅ ∈ I.val.powerset by simp)
  by_contra hxR
  simp [hxR,hn,Ne.symm hR] at heq

theorem pair_conditions (hr : r+2 ≤ m) {I J : Object r m} (hl : I.val.card < J.val.card)
    (hp : PairProjection I J 2 (intercept r m J.val.card - 2)) :
    (I.val ∪ J.val).card ≤ r+1 ∧ (I.val \ J.val).card ≤ m-r-1 := by
  have h : I ≠ J := fun h => hl.ne (congrArg (fun i : Object r m => i.val.card) h)
  let b : ℝ := 2^(r+1) - 2 * 2^I.val.card
  let w := fun x : Cube m => 1 + if x = ∅ then b else 0
  have hb : 0 ≤ b := by
    have hi := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) I.property
    unfold b
    rw [pow_succ]
    linarith
  have hb' : 2^(r+1) - 2 * 2^J.val.card < b := by
    have hi := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hl
    unfold b
    linarith
  have hw (x) : 0 < w x :=
    add_pos_of_pos_of_nonneg zero_lt_one (by split <;> first | assumption | exact le_rfl)
  have he : (2^(r+1) - 2^I.val.card)*2 +
      (2^(r+1) - 2^J.val.card)*(intercept r m J.val.card - 2) = ∑ x, w x := by
    unfold w intercept b
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_finset,
      Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,sum_ite_eq',ite_eq_left (mem_univ _)]
    have hd := pow_step J.property
    field_simp
    ring
  have hr' : r < m := by omega
  obtain ⟨f,g,hf,hg,hd,hg',hs,hf',ht⟩ := tight_pair h hp w hw
    (fun _ hR => distance_price hr' hR le_rfl hb)
    (fun _ hR => distance_price hr' hR hb'.le hb) he
  have hI (R) (hR : f R ≠ 0) : R = I.val.powerset ∨ Alternate I R :=
    (tight_distance hr' (hf.2 R hR) hb (hf' R hR)).imp_left And.left
  have hJ (R) (hR : g R ≠ 0) : Alternate J R :=
    (tight_distance hr' (hg.2 R hR) hb (ht R hR)).resolve_left fun he => hb'.ne he.2.symm
  have hg0 : usage g ∅ = 0 := by
    apply sum_eq_zero
    intro R _
    by_cases hR : g R = 0
    · simp [hR]
    simp [disjoint_right.mp (hJ R hR).1 (show ∅ ∈ J.val.powerset by simp)]
  have hf0 : usage f ∅ = 1 := by simpa [hg0] using hs ∅
  have hfull (x) (hx : x ∈ I.val.powerset) : usage f x = 1 := by
    rw [← hf0]
    apply sum_congr rfl
    intro R _
    by_cases hR : f R = 0
    · simp [hR]
    rcases hI R hR with rfl|ha
    · simp [hx]
    simp [disjoint_right.mp ha.1 hx,disjoint_right.mp ha.1 (show ∅ ∈ I.val.powerset by simp)]
  have hdis (R) (hR : g R ≠ 0) : Disjoint R I.val.powerset := by
    apply disjoint_left.mpr
    intro x hx hx'
    linarith [usage_positive hg hR hx,hfull x hx',hs x]
  have hov (x) (hx : x ∈ (I.val ∪ J.val).powerset) : usage f x = 1 := by
    have hz : usage g x = 0 := by
      apply sum_eq_zero
      intro R _
      by_cases hR : g R = 0
      · simp [hR]
      have hn : x ∉ R := by
        intro h
        apply disjoint_left.mp (hdis R hR) ((hJ R hR).strip hr x h)
        apply mem_powerset.mpr
        intro i hi
        exact (mem_union.mp (mem_powerset.mp hx (mem_sdiff.mp hi).1)).resolve_right
          (mem_sdiff.mp hi).2
      simp [hn]
    simpa [hz] using hs x
  constructor
  · have hex : ∃ R, f R ≠ 0 ∧ Alternate I R := by
      by_contra! he
      have eq : usage f ∅ = ∑ R, f R := by
        apply sum_congr rfl
        intro R _
        by_cases hR : f R = 0
        · simp [hR]
        have h := (hI R hR).resolve_right (he R hR)
        simp [h]
      linarith
    obtain ⟨R,hR,ha⟩ := hex
    have hu : (I.val ∪ J.val).powerset ⊆ R ∪ I.val.powerset := by
      intro x hx
      by_cases he : x ∈ I.val.powerset
      · exact mem_union_right _ he
      exact mem_union_left _ (full_support hf hd hI hf0 he (hov x hx) hR ha)
    have hc := card_le_card hu
    rw [card_powerset,ha.2.1] at hc
    by_contra! hh
    exact hc.not_gt (Nat.pow_lt_pow_right (by decide) hh)
  · have hpos : 0 < intercept r m J.val.card - 2 := by
      have hp := pow_step J.property
      have hn : (2:ℝ)^(r+1) < 2^m := pow_lt_pow_right₀ (by norm_num) (by omega)
      unfold intercept
      rw [sub_pos,← sub_lt_iff_lt_add',lt_div_iff₀ hp]
      linarith
    obtain ⟨R,_,hR⟩ := exists_ne_zero_of_sum_ne_zero (hg'.trans_ne hpos.ne')
    exact (hJ R hR).trace _ (hdis R hR)

theorem pair_corner_iff (hr : r+2 ≤ m) {I J : Object r m} (hl : I.val.card < J.val.card) :
    PairProjection I J 2 (intercept r m J.val.card - 2) ↔
      (I.val ∪ J.val).card ≤ r+1 ∧ (I.val \ J.val).card ≤ m-r-1 :=
  ⟨pair_conditions hr hl,fun h => pair_corner hr hl h.1 h.2⟩

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
