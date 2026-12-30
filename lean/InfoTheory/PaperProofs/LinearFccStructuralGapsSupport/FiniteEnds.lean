module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Zetterberg

/-! Endpoints obtained from the small binary generator matrices in the supplement. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k : ℕ}

theorem four_optimal (hq : Fintype.card K = 2) (h : LinearAt K 11 4 5) :
    EndpointOptimal K 4 2 7 :=
  endpoint_optimal (plotkin_lower (n := 10) hq (by decide)) h

theorem other_optimal (hq : Fintype.card K = 2) (h : LinearAt K 23 14 5) :
    EndpointOptimal K 13 2 9 ∧ EndpointOptimal K 14 2 9 :=
  ⟨endpoint_optimal (dist_five_lp hq).1 (linear_shorter (by decide) (by decide) h),
    endpoint_optimal (dist_five_lp hq).2 h⟩

theorem hamming_four (hq : Fintype.card K = 2) : LinearAt K 8 4 4 := by
  have h := bch_family K 2
  unfold Family at h
  rw [hq] at h
  exact linear_pad (h 3 (by decide) 4 (by decide))

theorem hamming_five (hq : Fintype.card K = 2) : LinearAt K 10 5 4 := by
  have h := bch_family K 2
  unfold Family at h
  rw [hq] at h
  exact linear_pad (h 4 (by decide) 5 (by decide))

theorem four_exact (hq : Fintype.card K = 2) (h₇ : packingNumber K 7 2 = 8)
    {F : V K k →ₗ[K] V K 4} (hν : 9 ≤ (points F).card) :
    red F 2 .unrestricted = 8 ∧ red F 2 .linear = 8 ∧ red F 2 .coset = 8 ∧
      (gaps F 2).1 = 0 :=
  exact_packing (r := 7) (by decide) (by rw [hq,h₇];simp;omega) (hamming_four hq)

theorem five_necessary (hq : Fintype.card K = 2) (h₈ : packingNumber K 8 2 = 19)
    (h₅ : LinearAt K 13 5 5) {F : V K k →ₗ[K] V K 5}
    (hf : Function.Surjective F) (hν : 20 ≤ (points F).card) :
    9 ≤ red F 2 .unrestricted ∧ 1 ≤ (gaps F 2).2 := by
  have h := force_packing (F := F) (r := 8) (t := 2) (by decide)
    (by rw [hq,h₈];simp;omega)
  have h₁ := free_length (t := 2) hf
  have h₂ := linear_at_le h₅
  change 5 + red F 2 .free = linearLength K 5 5 at h₁
  have h₃ := (le_min_iff.mp (basic_order F 2).1).1
  exact ⟨h,by unfold gaps;dsimp;omega⟩

theorem short_seven (hq : Fintype.card K = 2) (h₁ : LinearAt K 7 1 7)
    (h₂ : LinearAt K 11 2 7) (h₃ : LinearAt K 13 3 7)
    (h₄ : LinearAt K 14 4 7) (h₅ : LinearAt K 15 5 7) :
    EndpointOptimal K 1 3 6 ∧ EndpointOptimal K 2 3 9 ∧ EndpointOptimal K 3 3 10 ∧
      EndpointOptimal K 4 3 10 ∧ EndpointOptimal K 5 3 10 :=
  ⟨endpoint_optimal (plotkin_lower (n := 6) hq (by decide)) h₁,
   endpoint_optimal (plotkin_lower (n := 10) hq (by decide)) h₂,
   endpoint_optimal (plotkin_lower (n := 12) hq (by decide)) h₃,
   endpoint_optimal (plotkin_lower (n := 13) hq (by decide)) h₄,
   endpoint_optimal (plotkin_lower (n := 14) hq (by decide)) h₅⟩

theorem golay_optimal (hq : Fintype.card K = 2) (hg : LinearAt K 23 12 7)
    (hl : 6 ≤ k) (hu : k ≤ 12) : EndpointOptimal K k 3 11 := by
  apply endpoint_optimal _ (linear_shorter (by decide) hu hg)
  rcases (show k = 6 ∨ k = 7 ∨ k = 8 ∨ 9 ≤ k by omega) with rfl|rfl|rfl|hk
  · exact (dist_seven_lp hq).1
  · exact (dist_seven_lp hq).2.1
  · exact (dist_seven_lp hq).2.2
  by_contra! hh
  obtain ⟨f,hf⟩ := classical_pad (show classicalLength K k (2*3+1) ≤ k+10 by omega)
  have h := hamming_count (t := 3) f hf
  rw [hq,pow_add] at h
  have h' : 2^10 < volume 2 (k+10) 3 := by
    interval_cases k <;> simp [volume,Finset.sum_range_succ] <;> decide
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left h' (by positivity))

end InfoTheory.PaperProofs.LinearFccStructuralGaps
