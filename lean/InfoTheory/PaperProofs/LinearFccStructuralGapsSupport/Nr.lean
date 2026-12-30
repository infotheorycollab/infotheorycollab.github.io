module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Shortening

/-! Full-column exactness for radius three. The finite inputs are the
Nordstrom–Robinson code, a linear length-17 witness and the length-12 exclusion. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k l t : ℕ}
    {F : V K k →ₗ[K] V K l}

omit [Fintype K] in
theorem coset_full (hb : syndromeBall F 1 = Set.univ) :
    red F t .coset = classicalLength K l (2*t) := by
  apply le_antisymm (classical_upper F _)
  obtain ⟨p,hp⟩ := attained F t .coset
  apply classical_at_le
  refine ⟨p,fun x y hxy => ?_⟩
  have hh := coset_distance (full_surj hb) hp (i := 1) (by rw [hb];trivial) hxy
  omega

omit [Fintype K] in
theorem linear_six (h₁ : ¬LinearAt K 12 5 5) (h₂ : LinearAt K 17 8 6)
    (hl : 5 ≤ l) (hu : l ≤ 8) : linearLength K l 6 = l+9 := by
  apply le_antisymm (linear_at_le (linear_shorter (r := 9) (by decide) hu h₂))
  by_contra! hh
  have h := linear_pad (show linearLength K l 6 ≤ l+8 by omega)
  exact h₁ (linear_puncture (linear_shorter (r := 8) (by decide) hl h))

theorem nr_five (hq : Fintype.card K = 2) (h₁ : ¬LinearAt K 12 5 5)
    (h₂ : LinearAt K 17 8 6) (h₃ : ClassicalAt K 16 8 6)
    {F : V K k →ₗ[K] V K 5} (hb : syndromeBall F 1 = Set.univ) :
    red F 3 .coset = 13 ∧ red F 3 .cosetLinear = 14 := by
  rw [coset_full hb,coset_linear_full (full_surj hb) hb]
  refine ⟨le_antisymm (classical_at_le (classical_shorter (r := 8) (k := 5)
    (by decide) h₃)) ?_,linear_six h₁ h₂ (by decide) (by decide)⟩
  by_contra! hh
  obtain ⟨g,hg⟩ := one_shorter (n := 11) (k := 4)
    (classical_pad (show classicalLength K 5 (2*3) ≤ 12 by omega))
  have h := plotkin g hg
  rw [show Fintype.card (V K 4) = 16 by simp [V,hq],hq] at h
  omega

theorem nr_nonlinear (hq : Fintype.card K = 2)
    (h₃ : ClassicalAt K 16 8 6) (hl : 6 ≤ l) (hu : l ≤ 8)
    (hν : (points F).card = 2^l-1) :
    red F 3 .unrestricted = l+8 ∧ red F 3 .coset = l+8 ∧ (gaps F 3).1 = 0 := by
  have h : packingNumber K (l+7) 3 < (Fintype.card K-1)*(points F).card := by
    rw [hν,hq]
    interval_cases l
    · exact Nat.lt_succ_of_le (pack_13 hq)
    · exact Nat.lt_succ_of_le (pack_14 hq)
    · exact Nat.lt_succ_of_le (pack_15 hq)
  have h₁ := force_packing (F := F) (t := 3) (by decide) h
  have h₂ := (classical_upper F 3).trans (classical_at_le
    (classical_shorter (r := 8) hu h₃))
  have h₄ := (le_min_iff.mp (basic_order F 3).1).2
  simp only [gaps]
  omega

theorem nr_exact (hq : Fintype.card K = 2) (h₁ : ¬LinearAt K 12 5 5)
    (h₂ : LinearAt K 17 8 6) (h₃ : ClassicalAt K 16 8 6) (hl : 6 ≤ l) (hu : l ≤ 8)
    (hν : (points F).card = 2^l-1) :
    red F 3 .unrestricted = l+8 ∧ red F 3 .coset = l+8 ∧
      red F 3 .cosetLinear = l+9 ∧ (gaps F 3).1 = 0 := by
  have hb := (full_iff_card (F := F)).mpr (by
    rw [projective_eq Fintype.one_lt_card,hq,hν];simp)
  have he := (coset_linear_full (t := 3) (full_surj hb) hb).trans
    (linear_six h₁ h₂ (by omega) hu)
  obtain ⟨ha,hc,hg⟩ := nr_nonlinear hq h₃ hl hu hν
  exact ⟨ha,hc,he,hg⟩

end InfoTheory.PaperProofs.LinearFccStructuralGaps
