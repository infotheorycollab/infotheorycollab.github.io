import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationExposureCount

/-! The exposure bound when the conditioning assignment fixes a leaf. -/

noncomputable section

open scoped Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A fixed leaf first limits the center images. The remaining fresh leaves
contribute the other factors in the exposure bound. -/
theorem perm_exposure_with_fixed_leaf {V : Type*} [Fintype V] (base : Equiv.Perm V)
    (L : Finset V) (v x : V) (hx : x ∈ L) (hv : v ∉ L)
    (A : V → V → Finset V) {q : ℝ} (hq : 0 ≤ q)
    (hCenter : ((Finset.univ.filter (fun y => base x ∈ A y x)).card : ℝ) ≤
      q * ((Fintype.card V - 1 : ℕ) : ℝ))
    (hLeaves : ∀ y : V, ∀ u ∈ L.erase x,
      ((A y u).card : ℝ) ≤ q * ((Fintype.card V - (L.card + 1) : ℕ) : ℝ)) :
    let S := agreementPerms base ({x} : Finset V)
    ((S.filter (fun π => ∀ u ∈ L, π u ∈ A (π v) u)).card : ℝ) ≤ q ^ L.card * (S.card : ℝ) := by
  intro S
  let B := Finset.univ.filter (fun y => base x ∈ A y x)
  let R := L.erase x
  have hvx : v ≠ x := fun h => hv (h.symm ▸ hx)
  have hd : Disjoint (insert v ({x} : Finset V)) R := by
    apply Finset.disjoint_left.mpr
    intro u hu hR
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hv (Finset.mem_of_mem_erase hR)
    · exact (Finset.ne_of_mem_erase hR) (Finset.mem_singleton.mp hu)
  have hSize : (insert v ({x} : Finset V)).card + R.card - 1 = L.card := by
    have hCard : R.card = L.card - 1 := Finset.card_erase_of_mem hx
    have hpos := Finset.card_pos.mpr ⟨x, hx⟩
    rw [Finset.card_insert_of_notMem (by simpa using hvx), Finset.card_singleton, hCard]
    omega
  have hAllowed : ∀ y ∈ B, ∀ u ∈ R,
      ((A y u).card : ℝ) ≤
        q * ((Fintype.card V - ((insert v ({x} : Finset V)).card + R.card - 1) : ℕ) : ℝ) := by
    intro y _ u hu
    rw [hSize]
    exact (hLeaves y u hu).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ L.card) _) hq)
  have hFixed (π : Equiv.Perm V) (hπ : π ∈ S) : π x = base x :=
    (Finset.mem_filter.mp hπ).2 x (Finset.mem_singleton_self x)
  have hEq : S.filter (fun π => ∀ u ∈ L, π u ∈ A (π v) u) =
      S.filter (fun π => π v ∈ B ∧ ∀ u ∈ R, π u ∈ A (π v) u) := by
    ext π
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hπ, h⟩
      have hBase : base x ∈ A (π v) x := by simpa only [hFixed π hπ] using h x hx
      exact ⟨hπ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBase⟩,
        fun u hu => h u (Finset.mem_of_mem_erase hu)⟩
    · rintro ⟨hπ, hB, hR⟩
      refine ⟨hπ, fun u hu => ?_⟩
      by_cases h : u = x
      · subst u
        rw [hFixed π hπ]
        exact (Finset.mem_filter.mp hB).2
      · exact hR u (Finset.mem_erase.mpr ⟨h, hu⟩)
  have hCenters := agreementPerms_filter_le base {x} v (by simpa using hvx) B hq
    (by simpa only [Finset.card_singleton] using hCenter)
  rw [hEq]
  calc
    _ ≤ q ^ R.card * ((S.filter (fun π => π v ∈ B)).card : ℝ) :=
      perm_exposure_with_center base {x} R v hd B A hq hAllowed
    _ ≤ q ^ R.card * (q * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hCenters (pow_nonneg hq _)
    _ = _ := by
      have hCard : R.card + 1 = L.card := by
        change (L.erase x).card + 1 = L.card
        rw [Finset.card_erase_of_mem hx]
        have := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      rw [← mul_assoc, ← pow_succ, hCard]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
