module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.FiniteEnds

/-! Systematic gap maxima at radius two. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k : ℕ}

theorem binary_low (hq : Fintype.card K = 2) {l : ℕ} (hl : l = 2 ∨ l = 3)
    {F : V K k →ₗ[K] V K l} (hf : Function.Surjective F) : (gaps F 2).2 = 0 := by
  rcases hl with rfl|rfl
  · rw [(collapse_two (t := 2) hf (by rw [hq];decide)).2.2.2.2.2]
  · rw [(collapse_three (t := 2) hf hq (by decide)).2.2.2.2.2]

theorem binary_four (hq : Fintype.card K = 2) (h₇ : packingNumber K 7 2 = 8)
    (h : LinearAt K 11 4 5) :
    (∀ k, ∀ F : V K k →ₗ[K] V K 4, Function.Surjective F → (gaps F 2).2 ≤ 1) ∧
    ∃ k > 4, ∃ F : V K k →ₗ[K] V K 4, Function.Surjective F ∧ (gaps F 2).2 = 1 := by
  have he : linearLength K 4 5 = 11 := (four_optimal hq h).2.2
  constructor
  · intro k F hf
    have h₁ := systematic_gap_bound (t := 2) hf
    have h₂ := linear_at_le (hamming_four hq)
    norm_num at h₁
    omega
  obtain ⟨k,hk,F,hb⟩ := full_map K 4
  have hf := full_surj hb
  have hl := (four_exact hq h₇ (F := F) (by rw [full_iff_card.mp hb,hq];decide)).2.1
  have h₁ := free_length (t := 2) hf
  norm_num at h₁
  exact ⟨k,hk,F,hf,by simp only [gaps,hl];omega⟩

theorem binary_five (hq : Fintype.card K = 2) (h₈ : packingNumber K 8 2 = 19)
    (h₁ : ¬LinearAt K 12 5 5) (h₂ : LinearAt K 13 5 5) :
    (∀ k, ∀ F : V K k →ₗ[K] V K 5, Function.Surjective F → (gaps F 2).2 ≤ 2) ∧
    ∃ k > 5, ∃ F : V K k →ₗ[K] V K 5, Function.Surjective F ∧ 1 ≤ (gaps F 2).2 := by
  constructor
  · intro k F hf
    have h₃ := systematic_gap_bound (t := 2) hf
    have h₄ := linear_at_le (hamming_five hq)
    have h₅ : ¬linearLength K 5 5 ≤ 12 := fun hh => h₁ (linear_pad hh)
    norm_num at h₃
    omega
  obtain ⟨k,hk,F,hb⟩ := full_map K 5
  have hf := full_surj hb
  exact ⟨k,hk,F,hf,(five_necessary hq h₈ h₂ hf (by rw [full_iff_card.mp hb,hq];decide)).2⟩

theorem ternary_bound (hq : Fintype.card K = 3) {G : V K 4 →ₗ[K] V K 2}
    (hg : syndromeBall G 1 = Set.univ) (hp : Feasible G 2 5 .linear)
    {F : V K k →ₗ[K] V K 2} (hf : Function.Surjective F) :
    red F 2 .free = 5 ∧ red F 2 .unrestricted = 5 ∧ red F 2 .linear = 5 ∧
    (gaps F 2).2 = 0 := by
  have hc : Covered F G := by
    intro i
    obtain ⟨x,hx,hw⟩ := (show F (axis i) ∈ syndromeBall G 1 by rw [hg];trivial)
    rcases hw.eq_or_lt with he|he
    · obtain ⟨j,a,_,rfl⟩ := one_axis he
      rw [map_smul] at hx
      exact ⟨j,a,hx.symm⟩
    rw [hammingNorm_eq_zero.mp (show hammingNorm x = 0 by omega),map_zero] at hx
    exact ⟨0,0,by rw [zero_smul];exact hx.symm⟩
  have hu : red F 2 .linear ≤ 5 := red_le (transfer hc (by intro h;cases h) hp)
  have hl : 7 ≤ classicalLength K 2 5 := by
    by_contra! hh
    obtain ⟨f,h⟩ := classical_pad (show classicalLength K 2 5 ≤ 6 by omega)
    have hb := plotkin f h
    rw [show Fintype.card (V K 2) = 9 by simp [V,hq],hq] at hb
    omega
  have h₁ := free_length (t := 2) hf
  have h₂ := unrestricted_class_lower (t := 2) hf
  have h₃ := length_systematic (K := K) (k := 2) (t := 2)
  have h₄ := (basic_order F 2).2.1
  have h₅ := (le_min_iff.mp (basic_order F 2).1).1
  norm_num at h₁ h₂ h₃
  simp only [gaps]
  omega

theorem ternary_full (hq : Fintype.card K = 3) {G : V K 4 →ₗ[K] V K 2}
    (hg : syndromeBall G 1 = Set.univ) (hp : Feasible G 2 5 .linear) :
    red G 2 .coset = 6 := by
  have h := free_length (t := 2) (full_surj hg)
  rw [(ternary_bound hq hg hp (full_surj hg)).1] at h
  rw [coset_full hg]
  obtain ⟨f,hf⟩ := linear_puncture (linear_pad (show linearLength K 2 (4+1) ≤ 6+1 from h.symm.le))
  apply le_antisymm (classical_at_le ⟨f,hf⟩)
  by_contra! hh
  obtain ⟨g,hg'⟩ := classical_pad (show classicalLength K 2 4 ≤ 5 by omega)
  have hb := plotkin g hg'
  rw [show Fintype.card (V K 2) = 9 by simp [V,hq],hq] at hb
  omega

end InfoTheory.PaperProofs.LinearFccStructuralGaps
