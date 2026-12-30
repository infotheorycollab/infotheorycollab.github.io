module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.OneError

/-! Sums of syndromes, unrestricted parity counting and linear projection. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] {k l r t m n : ℕ}
variable {F : V K k →ₗ[K] V K l}

theorem add_ball {v w : V K l} (h : v ∈ syndromeBall F m)
    (h' : w ∈ syndromeBall F n) : v+w ∈ syndromeBall F (m+n) := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,rfl,hy⟩ := h'
  exact ⟨x+y,map_add F x y,(wt_triangle _ _).trans (Nat.add_le_add hx hy)⟩

theorem sum_ball {ι : Type} (s : Finset ι) (v : ι → V K l)
    (h : ∀ i, v i ∈ syndromeBall F 1) : ∑ i ∈ s, v i ∈ syndromeBall F s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ball_zero F 0
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_comm]
    exact add_ball (h i) ih

theorem split_ball {y : V K l} (h : y ∈ syndromeBall F (m+n)) :
    ∃ u v, u ∈ syndromeBall F m ∧ v ∈ syndromeBall F n ∧ y = u+v := by
  obtain ⟨x,rfl,hx⟩ := h
  let S := univ.filter fun i => x i ≠ 0
  have hs : S.card ≤ m+n := hx
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (s := S) (min_le_left S.card m)
  let u : V K k := fun i => if i ∈ T then x i else 0
  have hu : hammingNorm u ≤ m := by
    apply le_trans _ (hc.le.trans (min_le_right _ _))
    apply card_le_card
    intro i hi
    by_contra hn
    simp [u,hn] at hi
  have hv : hammingNorm (x-u) ≤ n := by
    have hle : (S \ T).card ≤ n := by rw [card_sdiff_of_subset ht];omega
    apply le_trans _ hle
    apply card_le_card
    intro i hi
    by_cases hh : i ∈ T <;> simp_all only [mem_sdiff,mem_filter,mem_univ,
      true_and,Pi.sub_apply,u,ite_true,ite_false,sub_self,sub_zero,S] <;> aesop
  exact ⟨_,_,⟨u,rfl,hu⟩,⟨x-u,rfl,hv⟩,by rw [←map_add,add_sub_cancel]⟩

theorem decompose {y : V K l} (h : y ∈ syndromeBall F t) :
    ∃ v : Fin t → V K l, (∀ i, v i ∈ syndromeBall F 1) ∧ y = ∑ i, v i := by
  induction t generalizing y with
  | zero =>
    obtain ⟨x,rfl,hx⟩ := h
    have hz : x = 0 := by simpa using hx
    exact ⟨0,fun i => Fin.elim0 i,by simp [hz]⟩
  | succ t ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := split_ball h
    obtain ⟨x,hx,rfl⟩ := ih hu
    refine ⟨Fin.snoc x v,fun i => ?_,?_⟩
    · cases i using Fin.lastCases <;> simp [hx,hv]
    rw [Fin.sum_univ_castSucc];simp

variable [Fintype K]

def outcomes (F : V K k →ₗ[K] V K l) (s : ℕ) : Finset (V K l) := by
  classical
  exact univ.filter (· ∈ syndromeBall F s)

theorem mem_outcomes {v : V K l} : v ∈ outcomes F t ↔ v ∈ syndromeBall F t := by
  classical
  simp [outcomes]

theorem outcomes_card (F : V K k →ₗ[K] V K l) :
    (outcomes F 1).card = 1 + (Fintype.card K-1)*(points F).card := by
  have he : outcomes F 1 = insert 0 (shell F 1) := by
    ext v
    rw [mem_outcomes,mem_insert,←mem_coe,shell_succ,Set.mem_sdiff]
    by_cases hv : v = 0
    · simp [hv,ball_zero]
    simp [hv,show syndromeBall F 0 = {0} by ext;simp [syndromeBall]]
  rw [he,card_insert_of_notMem (by simp [shell_one]),shell_one_card,add_comm]

theorem unrestricted_count {p : V K k → V K r} (hp : Valid F t p) :
    (outcomes F t).card ≤ Fintype.card K ^ r := by
  choose f hf hw using fun v : ↥(outcomes F t) => mem_outcomes.mp v.property
  have hi : Function.Injective (p ∘ f) := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    have hh := hp (f x) (f y) (by rwa [hf,hf])
    have hd := wt_of_sub (f x) (f y)
    rw [wt_sub] at hd
    change p (f x) = p (f y) at he
    rw [he,hammingDist_self] at hh
    have := hw x
    have := hw y
    omega
  simpa [V] using Fintype.card_le_of_injective _ hi

theorem pair_count (F : V K k →ₗ[K] V K l) (t : ℕ) :
    (outcomes F (2*t)).card ≤ (outcomes F t).card.choose 2 + 1 := by
  let S := outcomes F t
  let T := (S.powersetCard 2).image fun p => ∑ i ∈ p, i
  have hsub : outcomes F (2*t) ⊆ insert 0 T := by
    intro y hy
    apply mem_insert.mpr
    by_cases hz : y = 0
    · exact Or.inl hz
    right
    rw [mem_outcomes,two_mul] at hy
    obtain ⟨u,v,hu,hv,rfl⟩ := split_ball hy
    have hp (a b : V K l) (ha : a ∈ syndromeBall F t) (hb : b ∈ syndromeBall F t)
        (hn : a ≠ b) : a+b ∈ T := by
      apply mem_image.mpr
      refine ⟨{a,b},mem_powersetCard.mpr ⟨?_,by simp [hn]⟩,by simp [hn]⟩
      apply insert_subset (mem_outcomes.mpr ha)
      exact singleton_subset_iff.mpr (mem_outcomes.mpr hb)
    by_cases he : u = v
    · subst v
      have h2 : u+u ∈ syndromeBall F t := by simpa [two_smul] using ball_smul hu (2:K)
      simpa using hp _ _ h2 (ball_zero F t) hz
    exact hp _ _ hu hv he
  apply (card_le_card hsub).trans
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (card_image_le.trans (card_powersetCard _ _).le) _

theorem outcomes_comp (F : V K k →ₗ[K] V K l) (G : V K l →ₗ[K] V K r) (s : ℕ) :
    (outcomes (G.comp F) s).card ≤ (outcomes F s).card := by
  suffices outcomes (G.comp F) s ⊆ (outcomes F s).image G from
    (card_le_card this).trans card_image_le
  intro y hy
  obtain ⟨x,rfl,hx⟩ := mem_outcomes.mp hy
  exact mem_image.mpr ⟨_,mem_outcomes.mpr ⟨x,rfl,hx⟩,rfl⟩

omit [Fintype K] in
theorem drop_line {F : V K k →ₗ[K] V K (l+1)} (z : V K (l+1))
    (hz : z ∉ syndromeBall F t) :
    ∃ G : V K (l+1) →ₗ[K] V K l, ∀ y ∈ syndromeBall F t, y ≠ 0 → G y ≠ 0 := by
  have hn : z ≠ 0 := by rintro rfl; exact hz (ball_zero _ _)
  let U := K ∙ z
  have hd : finrank K (V K (l+1) ⧸ U) = finrank K (V K l) := by
    have h := U.finrank_quotient_add_finrank
    rw [show finrank K U = 1 from finrank_span_singleton hn] at h
    simp only [V,finrank_pi,Fintype.card_fin] at h ⊢
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hd
  refine ⟨e.toLinearMap.comp U.mkQ,fun y hy hne hg => ?_⟩
  have hu : y ∈ U := (Submodule.Quotient.mk_eq_zero U).mp
    (e.injective (hg.trans (map_zero e).symm))
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  have ha : a ≠ 0 := by rintro rfl; simp at hne
  exact hz (by simpa [smul_smul,ha] using ball_smul hy a⁻¹)

theorem project {F : V K k →ₗ[K] V K l} (hr : r ≤ l)
    (h : (outcomes F t).card < Fintype.card K^(r+1)) :
    ∃ G : V K l →ₗ[K] V K r, ∀ y ∈ syndromeBall F t, y ≠ 0 → G y ≠ 0 := by
  induction l with
  | zero =>
    obtain rfl : r = 0 := by omega
    exact ⟨LinearMap.id,fun _ _ h => h⟩
  | succ l ih =>
    by_cases he : r = l+1
    · subst r; exact ⟨LinearMap.id,fun _ _ h => h⟩
    have hz : ∃ z, z ∉ syndromeBall F t := by
      by_contra! hh
      have hu : outcomes F t = univ := eq_univ_of_forall fun z => mem_outcomes.mpr (hh z)
      rw [hu,card_univ] at h
      simp only [V,Fintype.card_fun,Fintype.card_fin] at h
      exact h.not_ge (Nat.pow_le_pow_right Fintype.card_pos (by omega))
    obtain ⟨z,hz⟩ := hz
    obtain ⟨G,hG⟩ := drop_line z hz
    obtain ⟨L,hL⟩ := ih (F := G.comp F) (by omega) ((outcomes_comp _ _ _).trans_lt h)
    refine ⟨L.comp G,fun y hy hn => hL _ ?_ (hG y hy hn)⟩
    obtain ⟨x,rfl,hx⟩ := hy
    exact ⟨x,rfl,hx⟩

end InfoTheory.PaperProofs.LinearFccStructuralGaps
