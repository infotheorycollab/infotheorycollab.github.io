import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStarLabels

/-! The single-permutation star bound after fixing at most one assignment. -/

noncomputable section

open scoped Classical
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A uniform directional degree bound gives the same star exposure estimate
under any restriction to at most one permutation coordinate. -/
theorem perm_oriented_star_filter_le {V : Type*} [Fintype V]
    (T : DiGraph V) (base : Equiv.Perm V) (D L : Finset V) (v : V)
    (hD : D.card ≤ 1) (hv : v ∉ L) (hSize : L.card + 1 < Fintype.card V)
    (direction : V → Bool) {C : ℝ} (hC : 0 ≤ C)
    (hOut : ∀ y, ((Finset.univ.filter (T.edge y)).card : ℝ) ≤ C)
    (hIn : ∀ y, ((Finset.univ.filter (fun z => T.edge z y)).card : ℝ) ≤ C) :
    let S := agreementPerms base D
    let q := C / ((Fintype.card V - (L.card + 1) : ℕ) : ℝ)
    ((S.filter (fun π => ∀ u ∈ L, π u ∈ starReverseLabels T direction (π v) u)).card : ℝ) ≤
      q ^ L.card * (S.card : ℝ) := by
  intro S q
  have hDen : 0 < ((Fintype.card V - (L.card + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hSize
  have hq : 0 ≤ q := div_nonneg hC hDen.le
  have hMul : q * ((Fintype.card V - (L.card + 1) : ℕ) : ℝ) = C :=
    div_mul_cancel₀ _ hDen.ne'
  have hLeaves (y u : V) : ((starReverseLabels T direction y u).card : ℝ) ≤
      q * ((Fintype.card V - (L.card + 1) : ℕ) : ℝ) := by
    rw [hMul]
    exact starReverseLabels_card_le T hOut hIn direction y u
  by_cases hDL : Disjoint D L
  · exact perm_exposure_star_le_of_fresh_leaves base D L v hv hDL hD
      (starReverseLabels T direction) hq (fun y u _ => hLeaves y u)
  · obtain ⟨x, hxD, hxL⟩ := Finset.not_disjoint_iff.mp hDL
    have hDx : D = {x} := by
      ext a
      simp only [Finset.mem_singleton]
      exact ⟨fun ha => Finset.card_le_one_iff.mp hD ha hxD, fun h => h.symm ▸ hxD⟩
    have hCenter : ((Finset.univ.filter (fun y => base x ∈ starReverseLabels T direction y x)).card : ℝ) ≤
        q * ((Fintype.card V - 1 : ℕ) : ℝ) := by
      refine (starReverseCenterLabels_card_le T hOut hIn direction x (base x)).trans ?_
      rw [← hMul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_left (by omega : 1 ≤ L.card + 1) _) hq
    change (((agreementPerms base D).filter (fun π =>
      ∀ u ∈ L, π u ∈ starReverseLabels T direction (π v) u)).card : ℝ) ≤
      q ^ L.card * ((agreementPerms base D).card : ℝ)
    rw [hDx]
    exact perm_exposure_with_fixed_leaf base L v x hxL hv
      (starReverseLabels T direction) hq hCenter (fun y u _ => hLeaves y u)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
