import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialCandidates

/-! Count partial bijections by the overlap of their two supports. -/

noncomputable section

open scoped Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private abbrev LengthTwoOtherSupport {n m : ℕ} (A : lengthTwoSupports n m) (b : ℕ) :=
  {B : lengthTwoSupports n m // (B.val ∩ A.val).card = b}

private theorem lengthTwoOtherSupport_card_le {n m : ℕ} (A : lengthTwoSupports n m) (b : ℕ) :
    Fintype.card (LengthTwoOtherSupport A b) ≤ m.choose b * (n - m).choose (m - b) := by
  let F := (Finset.univ : Finset (Fin n)) \ A.val
  have hA : A.val.card = m := (Finset.mem_powersetCard.mp A.property).2
  let e (B : LengthTwoOtherSupport A b) : (A.val.powersetCard b) × (F.powersetCard (m - b)) :=
    (⟨B.val.val ∩ A.val, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, B.property⟩⟩,
      ⟨B.val.val \ A.val, Finset.mem_powersetCard.mpr ⟨
        fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩,
        by have h := Finset.card_sdiff_add_card_inter B.val.val A.val
           rw [B.property, (Finset.mem_powersetCard.mp B.val.property).2] at h
           omega⟩⟩)
  have he : Function.Injective e := by
    intro B B' h
    have hI : B.val.val ∩ A.val = B'.val.val ∩ A.val := congrArg (fun v => v.1.val) h
    have hD : B.val.val \ A.val = B'.val.val \ A.val := congrArg (fun v => v.2.val) h
    apply Subtype.ext
    apply Subtype.ext
    rw [← Finset.sdiff_union_inter B.val.val A.val, ← Finset.sdiff_union_inter B'.val.val A.val, hI, hD]
  have hF : F.card = n - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]
  simpa only [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, hA, hF]
    using Fintype.card_le_of_injective e he

/-- Counting both supports and their bijection gives the binomial product
used in the non-involutive union bound. -/
theorem lengthTwoPartialCandidate_overlap_card_le (n m b : ℕ) :
    Fintype.card {a : LengthTwoPartialCandidate n m // (a.2.1.val ∩ a.1.val).card = b} ≤
      n.choose m * (m.choose b * (n - m).choose (m - b)) * m.factorial := by
  let S := {a : LengthTwoPartialCandidate n m // (a.2.1.val ∩ a.1.val).card = b}
  let T := (Σ A : lengthTwoSupports n m, LengthTwoOtherSupport A b) × Equiv.Perm (Fin m)
  let e (a : S) : T := (⟨a.val.1, ⟨a.val.2.1, a.property⟩⟩, a.val.2.2)
  have he : Function.Injective e := by
    intro a a' h
    have hA := congrArg (fun x : T => x.1.1) h
    have hB := congrArg (fun x : T => x.1.2.val) h
    have hσ := congrArg (fun x : T => x.2) h
    exact Subtype.ext (Prod.ext hA (Prod.ext hB hσ))
  apply (Fintype.card_le_of_injective e he).trans
  simp only [T, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_sigma]
  apply Nat.mul_le_mul_right _
  calc
    _ ≤ ∑ _A : lengthTwoSupports n m, m.choose b * (n - m).choose (m - b) :=
      Finset.sum_le_sum fun A _ => lengthTwoOtherSupport_card_le A b
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, lengthTwoSupports,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl

/-- The same count after replacing the falling factorials by powers.
Multiplication by `m!` states the bound without natural-number division. -/
theorem lengthTwoPartialCandidate_overlap_card_le_powers {n m b : ℕ} (hb : b ≤ m) :
    Fintype.card {a : LengthTwoPartialCandidate n m // (a.2.1.val ∩ a.1.val).card = b} * m.factorial ≤
      n ^ (2 * m - b) * m ^ (2 * b) := by
  have hN : n.choose m * m.factorial ≤ n ^ m := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n m
  have hComp : (n - m).choose (m - b) * (m - b).factorial ≤ n ^ (m - b) := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n m) _)
  have hChoose := Nat.choose_le_pow m b
  have hDesc := Nat.descFactorial_le_pow m b
  calc
    _ ≤ (n.choose m * (m.choose b * (n - m).choose (m - b)) * m.factorial) * m.factorial :=
      Nat.mul_le_mul_right _ (lengthTwoPartialCandidate_overlap_card_le n m b)
    _ = (n.choose m * m.factorial) * ((n - m).choose (m - b) * m.choose b) *
          ((m - b).factorial * m.descFactorial b) := by rw [Nat.factorial_mul_descFactorial hb]; ac_rfl
    _ = (n.choose m * m.factorial) * ((n - m).choose (m - b) * (m - b).factorial) *
          (m.choose b * m.descFactorial b) := by ac_rfl
    _ ≤ (n ^ m * n ^ (m - b)) * (m ^ b * m ^ b) := by gcongr
    _ = _ := by
      rw [← pow_add, ← pow_add, show m + (m - b) = 2 * m - b by omega, show b + b = 2 * b by omega]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
