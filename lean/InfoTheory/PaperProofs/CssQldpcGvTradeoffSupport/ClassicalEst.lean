import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.IncidenceMoore
import InfoTheory.Problems.QuantumLdpcRateDistance
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Weighted classical estimate (`lem:classical-est`)

Starting from a full-row-rank binary parity-check matrix `H : Matrix (Fin p) (Fin l) (ZMod 2)`
with `l ≤ n`, row weights `≤ w` (`w ≥ 3`), positive site costs summing to at most `B n`, and
minimum nonzero codeword cost `≥ d ≥ 8 (w + 1)^(4T) ln(2n)`, `T` rounds of deleting light
weight-`1` columns with their unique check rows followed by `IncidenceMoore.lem_graph_moore_classical`
yield `3 * (l - p) ≤ (w - 2) * p + 4 * E + 2 * n / T`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.ClassicalEst

open InfoTheory.Problems.QuantumLdpcRateDistance
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.IncidenceMoore

/-- A valid weighted classical parity-check state during deletion rounds. -/
structure ClassState (w : ℕ) (d : ℝ) where
  l : ℕ
  p : ℕ
  H : Matrix (Fin p) (Fin l) (ZMod 2)
  c : Fin l → ℝ
  c_pos : ∀ j, 0 < c j
  full_rank : H.rank = p
  row_wt : ∀ i, binWeight (fun j => H i j) ≤ w
  dist_ok : ∀ v : Fin l → ZMod 2, v ≠ 0 → H *ᵥ v = 0 → d ≤ ∑ j ∈ Finset.univ.filter (fun j => v j ≠ 0), c j

/-- Total site cost of a classical state. -/
def ClassState.totalCost {w : ℕ} {d : ℝ} (st : ClassState w d) : ℝ :=
  ∑ j : Fin st.l, st.c j

/-- One round of deleting all light weight-1 columns and their distinct unique check rows. -/
theorem classical_deletion_step {w : ℕ} {d M : ℝ}
    (h2M : 2 * M < d)
    (st : ClassState w d)
    (W : Finset (Fin st.l))
    (hW : ∀ j ∈ W, st.c j ≤ M ∧ binWeight (fun i => st.H i j) = 1)
    (hW_ne : W.Nonempty) :
    ∃ st' : ClassState w d,
      st'.l + W.card = st.l ∧
      st'.p + W.card = st.p ∧
      st'.totalCost ≤ ((w + 1 : ℕ) : ℝ) * st.totalCost := by
  classical
  -- Each `j ∈ W` has a unique nonzero check row `piv j`
  have hpiv_ex : ∀ j ∈ W, ∃ i : Fin st.p, ∀ a : Fin st.p, st.H a j ≠ 0 ↔ a = i := by
    intro j hj
    have hcard : (Finset.univ.filter fun i : Fin st.p => st.H i j ≠ 0).card = 1 := (hW j hj).2
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    refine ⟨i, fun a => ?_⟩
    have hmem : a ∈ Finset.univ.filter (fun i : Fin st.p => st.H i j ≠ 0) ↔ a ∈ ({i} : Finset (Fin st.p)) := by
      rw [hi]
    simpa using hmem
  let piv : W → Fin st.p := fun j => (hpiv_ex j.val j.property).choose
  have hpiv_spec : ∀ (j : W) (a : Fin st.p), st.H a j.val ≠ 0 ↔ a = piv j :=
    fun j => (hpiv_ex j.val j.property).choose_spec
  have hH_piv : ∀ j : W, st.H (piv j) j.val = 1 := fun j =>
    zmod2_eq_one_of_ne_zero ((hpiv_spec j (piv j)).mpr rfl)
  -- No two distinct `j₁, j₂ ∈ W` share the same pivot row (else `e_{j₁} + e_{j₂}` has cost `≤ 2M < d`)
  have hpiv_inj : Function.Injective piv := by
    intro j₁ j₂ heq
    by_contra hne
    have hne_val : j₁.val ≠ j₂.val := fun h => hne (Subtype.ext h)
    let v : Fin st.l → ZMod 2 := Pi.single j₁.val 1 + Pi.single j₂.val 1
    have hv_ne : v ≠ 0 := by
      intro h0
      have := congrFun h0 j₁.val
      simp [v, hne_val] at this
    have hv_ker : st.H *ᵥ v = 0 := by
      funext a
      simp only [Matrix.mulVec, dotProduct, v, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Pi.zero_apply]
      by_cases ha : a = piv j₁
      · rw [ha, hH_piv j₁, heq, hH_piv j₂]
        exact CharTwo.add_self_eq_zero 1
      · have h1 : st.H a j₁.val = 0 := by
          by_contra hnz; exact ha ((hpiv_spec j₁ a).mp hnz)
        have h2 : st.H a j₂.val = 0 := by
          by_contra hnz; exact ha (((hpiv_spec j₂ a).mp hnz).trans heq.symm)
        simp [h1, h2]
    have hcost : ∑ j ∈ Finset.univ.filter (fun j => v j ≠ 0), st.c j ≤ 2 * M := by
      have hsub : Finset.univ.filter (fun j => v j ≠ 0) ⊆ {j₁.val, j₂.val} := by
        intro j hj
        have hnz : v j ≠ 0 := (Finset.mem_filter.mp hj).2
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [v, hnot.1, hnot.2] at hnz
      calc ∑ j ∈ Finset.univ.filter (fun j => v j ≠ 0), st.c j
          ≤ ∑ j ∈ ({j₁.val, j₂.val} : Finset (Fin st.l)), st.c j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (st.c_pos j).le
        _ = st.c j₁.val + st.c j₂.val := Finset.sum_pair hne_val
        _ ≤ M + M := add_le_add (hW j₁.val j₁.property).1 (hW j₂.val j₂.property).1
        _ = 2 * M := by ring
    linarith [st.dist_ok v hv_ne hv_ker]
  let P : Finset (Fin st.p) := Finset.univ.image piv
  have hP_card : P.card = W.card := by
    rw [Finset.card_image_of_injective _ hpiv_inj, Finset.card_univ, Fintype.card_coe]
  let K : Finset (Fin st.l) := Wᶜ
  let A : Finset (Fin st.p) := Pᶜ
  have hK_card : K.card + W.card = st.l := by simp [K]
  have hA_card : A.card + W.card = st.p := by rw [← hP_card]; simp [A]
  let eK : Fin K.card ≃ K := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let H' : Matrix (Fin A.card) (Fin K.card) (ZMod 2) := fun a j => st.H (eA a).val (eK j).val
  let c' : Fin K.card → ℝ := fun j =>
    st.c (eK j).val + ∑ i : W, if st.H (piv i) (eK j).val ≠ 0 then st.c i.val else 0
  have hc'_pos : ∀ j, 0 < c' j := fun j =>
    add_pos_of_pos_of_nonneg (st.c_pos _)
      (Finset.sum_nonneg fun i _ => by split_ifs; exact (st.c_pos _).le; exact le_rfl)
  -- Every surviving row vanishes on `W`
  have hsurv_zero : ∀ (a : Fin A.card) (i : W), st.H (eA a).val i.val = 0 := by
    intro a i
    by_contra hnz
    have heq : (eA a).val = piv i := (hpiv_spec i (eA a).val).mp hnz
    have hmem : (eA a).val ∈ P := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩
    exact (Finset.mem_compl.mp (eA a).property) hmem
  -- Full row rank of `H'`
  have hfull' : H'.rank = A.card := by
    have hrows_li : LinearIndependent (ZMod 2) (fun a : Fin st.p => st.H a) := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
        show (fun a : Fin st.p => st.H a) = st.H.row from rfl,
        ← Matrix.rank_eq_finrank_span_row, st.full_rank, Fintype.card_fin]
    have hli' : LinearIndependent (ZMod 2) (fun a : Fin A.card => H' a) := by
      rw [Fintype.linearIndependent_iff]
      intro α hα
      let β : Fin st.p → ZMod 2 := fun r =>
        if hr : r ∈ A then α (eA.symm ⟨r, hr⟩) else 0
      have hβ : ∑ r : Fin st.p, β r • st.H r = 0 := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        by_cases hj : j ∈ W
        · apply Finset.sum_eq_zero; intro r _
          by_cases hr : r ∈ A
          · have h0 : st.H r j = 0 := by
              have := hsurv_zero (eA.symm ⟨r, hr⟩) ⟨j, hj⟩
              simpa [Equiv.apply_symm_apply] using this
            simp [h0]
          · simp [β, hr]
        · have hjK : j ∈ K := Finset.mem_compl.mpr hj
          have h0 := congrFun hα (eK.symm ⟨j, hjK⟩)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, H',
            Equiv.apply_symm_apply] at h0
          rw [← h0]
          rw [← Finset.sum_subset (Finset.subset_univ A) fun r _ hr => by simp [β, hr]]
          rw [← Finset.sum_coe_sort A, ← eA.sum_comp]
          exact Finset.sum_congr rfl fun a _ => by simp [β, (eA a).property]
      have hβ0 := Fintype.linearIndependent_iff.mp hrows_li β hβ
      intro a
      have := hβ0 (eA a).val
      simpa [β, (eA a).property] using this
    rw [Matrix.rank_eq_finrank_span_row]
    have := linearIndependent_iff_card_eq_finrank_span.mp hli'
    rw [Fintype.card_fin] at this
    exact this.symm
  -- Row weights ≤ w
  have hrow' : ∀ a : Fin A.card, binWeight (fun j => H' a j) ≤ w := fun a =>
    (Finset.card_le_card_of_injOn (fun j => (eK j).val)
      (fun j hj => by
        rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hj.2⟩)
      (fun _ _ _ _ h => eK.injective (Subtype.ext h))).trans (st.row_wt _)
  -- Minimum nonzero codeword cost ≥ d
  have hdist' : ∀ v' : Fin K.card → ZMod 2, v' ≠ 0 → H' *ᵥ v' = 0 →
      d ≤ ∑ j ∈ Finset.univ.filter (fun j => v' j ≠ 0), c' j := by
    intro v' hv' hker'
    let v : Fin st.l → ZMod 2 := fun j =>
      if hj : j ∈ K then v' (eK.symm ⟨j, hj⟩)
      else ∑ r : Fin K.card, st.H (piv ⟨j, not_not.mp (by simpa [K] using hj)⟩) (eK r).val * v' r
    have hv_ne : v ≠ 0 := by
      intro h0
      apply hv'; funext r
      have := congrFun h0 (eK r).val
      simpa [v, (eK r).property] using this
    have hv_ker : st.H *ᵥ v = 0 := by
      funext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases hr : r ∈ A
      · have h0 := congrFun hker' (eA.symm ⟨r, hr⟩)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, H', Equiv.apply_symm_apply] at h0
        rw [← h0]
        rw [← Finset.sum_subset (Finset.subset_univ K) fun j _ hj => by
          have hjW : j ∈ W := not_not.mp (by simpa [K] using hj)
          have hzero : st.H r j = 0 := by
            have := hsurv_zero (eA.symm ⟨r, hr⟩) ⟨j, hjW⟩
            simpa [Equiv.apply_symm_apply] using this
          simp [hzero]]
        rw [← Finset.sum_coe_sort K, ← eK.sum_comp]
        exact Finset.sum_congr rfl fun j _ => by simp [v, (eK j).property]
      · have hrP : r ∈ P := not_not.mp (by simpa [A] using hr)
        obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp hrP
        rw [← hi₀]
        have hsplit : ∑ j : Fin st.l, st.H (piv i₀) j * v j =
            (∑ j ∈ K, st.H (piv i₀) j * v j) + (∑ j ∈ W, st.H (piv i₀) j * v j) := by
          rw [← Finset.sum_union (disjoint_compl_left : Disjoint K W),
            show K ∪ W = Finset.univ by simp [K]]
        rw [hsplit]
        have hWsum : ∑ j ∈ W, st.H (piv i₀) j * v j = v i₀.val := by
          rw [Finset.sum_eq_single i₀.val]
          · rw [hH_piv i₀, one_mul]
          · intro j hj hne
            have h0 : st.H (piv i₀) j = 0 := by
              by_contra hnz
              have heq := (hpiv_spec ⟨j, hj⟩ (piv i₀)).mp hnz
              exact hne (congrArg Subtype.val (hpiv_inj heq.symm))
            simp [h0]
          · intro h; exact absurd i₀.property h
        have hKsum : ∑ j ∈ K, st.H (piv i₀) j * v j = v i₀.val := by
          rw [← Finset.sum_coe_sort K, ← eK.sum_comp]
          have hvi : v i₀.val = ∑ r : Fin K.card, st.H (piv i₀) (eK r).val * v' r := by
            simp [v, K, i₀.property]
          rw [hvi]
          exact Finset.sum_congr rfl fun r _ => by simp [v, (eK r).property]
        rw [hKsum, hWsum]
        exact CharTwo.add_self_eq_zero _
    have hcost_le : ∑ j ∈ Finset.univ.filter (fun j => v j ≠ 0), st.c j ≤
        ∑ j ∈ Finset.univ.filter (fun j => v' j ≠ 0), c' j := by
      have hsplit : ∑ j ∈ Finset.univ.filter (fun j => v j ≠ 0), st.c j =
          (∑ j ∈ (Finset.univ.filter fun j => v j ≠ 0) ∩ K, st.c j) +
          (∑ j ∈ (Finset.univ.filter fun j => v j ≠ 0) ∩ W, st.c j) := by
        rw [← Finset.sum_union (Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right disjoint_compl_left))]
        congr 1; ext j
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, K]
        by_cases hj : j ∈ W <;> simp [hj]
      have hpartK : ∑ j ∈ (Finset.univ.filter fun j => v j ≠ 0) ∩ K, st.c j =
          ∑ j ∈ Finset.univ.filter (fun j => v' j ≠ 0), st.c (eK j).val := by
        symm
        refine Finset.sum_bij (fun r _ => (eK r).val) ?_ ?_ ?_ ?_
        · intro r hr
          have hr' : v' r ≠ 0 := (Finset.mem_filter.mp hr).2
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [v, (eK r).property] using hr'⟩, (eK r).property⟩
        · intro _ _ _ _ h; exact eK.injective (Subtype.ext h)
        · intro j hj
          have ⟨hjf, hjK⟩ := Finset.mem_inter.mp hj
          refine ⟨eK.symm ⟨j, hjK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          simpa [v, hjK] using (Finset.mem_filter.mp hjf).2
        · intro _ _; rfl
      have hpartW : ∑ j ∈ (Finset.univ.filter fun j => v j ≠ 0) ∩ W, st.c j ≤
          ∑ j ∈ Finset.univ.filter (fun j => v' j ≠ 0),
            ∑ i : W, if st.H (piv i) (eK j).val ≠ 0 then st.c i.val else 0 := by
        rw [Finset.sum_comm]
        have hW_sub : ∀ i : W, v i.val ≠ 0 →
            ∃ j ∈ Finset.univ.filter (fun j => v' j ≠ 0), st.H (piv i) (eK j).val ≠ 0 := by
          intro i hi
          have hvi : ∑ r : Fin K.card, st.H (piv i) (eK r).val * v' r ≠ 0 := by
            simpa [v, K, i.property] using hi
          obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvi
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hr⟩,
            left_ne_zero_of_mul hr⟩
        calc ∑ j ∈ (Finset.univ.filter fun j => v j ≠ 0) ∩ W, st.c j
            = ∑ i : W, if v i.val ≠ 0 then st.c i.val else 0 := by
              rw [← Finset.sum_filter]
              symm
              refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
              · intro i hi
                exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hi).2⟩, i.property⟩
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro j hj
                have ⟨hjf, hjW⟩ := Finset.mem_inter.mp hj
                exact ⟨⟨j, hjW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hjf).2⟩, rfl⟩
              · intro _ _; rfl
          _ ≤ ∑ i : W, ∑ j ∈ Finset.univ.filter (fun j => v' j ≠ 0),
                if st.H (piv i) (eK j).val ≠ 0 then st.c i.val else 0 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hvi : v i.val ≠ 0
              · obtain ⟨j, hj, hnz⟩ := hW_sub i hvi
                rw [ite_eq_left hvi]
                calc st.c i.val
                    = (if st.H (piv i) (eK j).val ≠ 0 then st.c i.val else 0) := (ite_eq_left hnz).symm
                  _ ≤ _ := Finset.single_le_sum
                      (f := fun k : Fin K.card => if st.H (piv i) (eK k).val ≠ 0 then st.c i.val else 0)
                      (fun _ _ => by split_ifs; exact (st.c_pos _).le; exact le_rfl) hj
              · simp only [hvi, ite_false]
                exact Finset.sum_nonneg fun _ _ => by split_ifs; exact (st.c_pos _).le; exact le_rfl
      rw [hsplit]
      calc (∑ j ∈ (Finset.univ.filter fun j => v j ≠ 0) ∩ K, st.c j) +
            (∑ j ∈ (Finset.univ.filter fun j => v j ≠ 0) ∩ W, st.c j)
          ≤ (∑ j ∈ Finset.univ.filter (fun j => v' j ≠ 0), st.c (eK j).val) +
            (∑ j ∈ Finset.univ.filter (fun j => v' j ≠ 0),
              ∑ i : W, if st.H (piv i) (eK j).val ≠ 0 then st.c i.val else 0) :=
            add_le_add hpartK.le hpartW
        _ = ∑ j ∈ Finset.univ.filter (fun j => v' j ≠ 0), c' j := by
            rw [← Finset.sum_add_distrib]
    exact (st.dist_ok v hv_ne hv_ker).trans hcost_le
  -- Total cost bound `≤ (w + 1) * st.totalCost`
  have hcost_tot : (∑ j : Fin K.card, c' j) ≤ ((w + 1 : ℕ) : ℝ) * st.totalCost := by
    simp only [c', Finset.sum_add_distrib]
    have hK_le : ∑ j : Fin K.card, st.c (eK j).val ≤ st.totalCost := by
      rw [eK.sum_comp (fun j : K => st.c j.val), Finset.sum_coe_sort K]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) fun j _ _ => (st.c_pos j).le
    have hW_le : ∑ j : Fin K.card, ∑ i : W, (if st.H (piv i) (eK j).val ≠ 0 then st.c i.val else 0) ≤
        (w : ℝ) * st.totalCost := by
      rw [Finset.sum_comm]
      calc ∑ i : W, ∑ j : Fin K.card, (if st.H (piv i) (eK j).val ≠ 0 then st.c i.val else 0)
          = ∑ i : W, ((Finset.univ.filter fun j : Fin K.card => st.H (piv i) (eK j).val ≠ 0).card : ℝ) *
              st.c i.val := Finset.sum_congr rfl fun i _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : W, (w : ℝ) * st.c i.val := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (by
              exact_mod_cast (Finset.card_le_card_of_injOn (fun j => (eK j).val)
                (fun j hj => by
                  rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
                  exact ⟨Finset.mem_univ _, hj.2⟩)
                (fun _ _ _ _ h => eK.injective (Subtype.ext h))).trans (st.row_wt (piv i)))
              (st.c_pos _).le
        _ = (w : ℝ) * ∑ i : W, st.c i.val := (Finset.mul_sum ..).symm
        _ ≤ (w : ℝ) * st.totalCost := mul_le_mul_of_nonneg_left (by
              rw [Finset.sum_coe_sort W]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun j _ _ => (st.c_pos j).le)
              (Nat.cast_nonneg w)
    push_cast; linarith
  exact ⟨{ l := K.card, p := A.card, H := H', c := c', c_pos := hc'_pos,
           full_rank := hfull', row_wt := hrow', dist_ok := hdist' },
    hK_card, hA_card, hcost_tot⟩

/-- **Lemma `lem:classical-est` (Weighted Classical Estimate).** -/
theorem lem_classical_est {w T n : ℕ} {d : ℝ}
    (hw : 3 ≤ w) (hT : 1 ≤ T) (hn : 1 ≤ n)
    (hdist : 8 * ((w + 1 : ℕ) : ℝ) ^ (4 * T) * Real.log (2 * (n : ℝ)) ≤ d)
    (st0 : ClassState w d)
    (hl0 : st0.l ≤ n)
    (hc0 : st0.totalCost ≤ ((w + 1 : ℕ) : ℝ) ^ T * (n : ℝ)) :
    let B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
    let E : ℝ := (n : ℝ) / B
    let F : ℝ := 4 * E + 2 * (n : ℝ) / (T : ℝ)
    3 * ((st0.l - st0.p : ℕ) : ℝ) ≤ ((w - 2 : ℕ) : ℝ) * (st0.p : ℝ) + F := by
  classical
  dsimp only
  set B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
  set M : ℝ := B ^ 3
  set E : ℝ := (n : ℝ) / B
  set F : ℝ := 4 * E + 2 * (n : ℝ) / (T : ℝ)
  set g : ℝ := 8 * B * Real.log (2 * (n : ℝ))
  have hB_ge4 : 4 ≤ B := by
    calc (4 : ℝ) = ((4 : ℕ) : ℝ) ^ 1 := by norm_num
      _ ≤ ((w + 1 : ℕ) : ℝ) ^ T := by
          have : (4 : ℕ) ^ 1 ≤ (w + 1) ^ T :=
            (Nat.pow_le_pow_left (by omega : 4 ≤ w + 1) 1).trans
              (Nat.pow_le_pow_right (by omega : 1 ≤ w + 1) hT)
          exact_mod_cast this
  have hB_pos : 0 < B := by linarith
  have hM_pos : 0 < M := pow_pos hB_pos 3
  have hgM_le : g * M ≤ d := by
    have hB4 : ((w + 1 : ℕ) : ℝ) ^ (4 * T) = B ^ 4 := by
      rw [show B = ((w + 1 : ℕ) : ℝ) ^ T from rfl, ← pow_mul, mul_comm]
    rw [hB4] at hdist
    simpa [g, M, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hdist
  have h2M_lt : 2 * M < d := by
    have hlog2 : (0.69 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
      calc (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
        _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith)
    have h2_lt_g : 2 < g := by nlinarith
    nlinarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hloop : ∀ (rem : ℕ), rem ≤ T → ∀ (st : ClassState w d),
      st.l ≤ n → st.p ≤ st0.p → st.l + st0.p = st0.l + st.p →
      st.totalCost ≤ B * ((w + 1 : ℕ) : ℝ) ^ (T - rem) * (n : ℝ) →
      ((T - rem : ℕ) : ℝ) * ((n : ℝ) / (T : ℝ)) ≤ ((st0.l - st.l : ℕ) : ℝ) →
      3 * ((st0.l - st0.p : ℕ) : ℝ) ≤ ((w - 2 : ℕ) : ℝ) * (st0.p : ℝ) + F := by
    intro rem
    induction rem with
    | zero =>
      intro _ st hl hp hdim _ hdel
      have h0 : st.l = 0 := by
        rw [Nat.sub_zero, mul_div_cancel₀ _ hT_pos.ne'] at hdel
        have : n ≤ st0.l - st.l := by exact_mod_cast hdel
        omega
      have : st0.l - st0.p = 0 := by omega
      rw [this, Nat.cast_zero, mul_zero]
      positivity
    | succ r ih =>
      intro hrem st hl hp hdim hcost hdel
      let W : Finset (Fin st.l) := Finset.univ.filter fun j =>
        st.c j ≤ M ∧ binWeight (fun i => st.H i j) = 1
      by_cases hstop : (W.card : ℝ) ≤ (n : ℝ) / (T : ℝ)
      · -- Stop here and count ones + apply `lem_graph_moore_classical`
        let heavy : Finset (Fin st.l) := Finset.univ.filter fun j => M < st.c j
        let col2 : Finset (Fin st.l) := Finset.univ.filter fun j =>
          st.c j ≤ M ∧ binWeight (fun i => st.H i j) = 2
        let col3 : Finset (Fin st.l) := Finset.univ.filter fun j =>
          st.c j ≤ M ∧ 3 ≤ binWeight (fun i => st.H i j)
        have hcost_B2 : st.totalCost ≤ B ^ 2 * (n : ℝ) := by
          calc st.totalCost
              ≤ B * ((w + 1 : ℕ) : ℝ) ^ (T - (r + 1)) * (n : ℝ) := hcost
            _ ≤ B * B * (n : ℝ) := by
                have : ((w + 1 : ℕ) : ℝ) ^ (T - (r + 1)) ≤ B :=
                  pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ w + 1)) (Nat.sub_le _ _)
                have hmul1 : B * ((w + 1 : ℕ) : ℝ) ^ (T - (r + 1)) ≤ B * B :=
                  mul_le_mul_of_nonneg_left this hB_pos.le
                exact mul_le_mul_of_nonneg_right hmul1 hn_pos.le
            _ = B ^ 2 * (n : ℝ) := by ring
        have hheavy_le : (heavy.card : ℝ) ≤ E := by
          have hmark : (heavy.card : ℝ) * M ≤ st.totalCost := by
            calc (heavy.card : ℝ) * M = ∑ _j ∈ heavy, M := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ j ∈ heavy, st.c j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
              _ ≤ st.totalCost := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun j _ _ => (st.c_pos j).le
          have h1 : (heavy.card : ℝ) * B ^ 3 ≤ B ^ 2 * (n : ℝ) := hmark.trans hcost_B2
          rw [show E = (n : ℝ) / B from rfl, le_div_iff₀ hB_pos]
          have hB2_pos : 0 < B ^ 2 := pow_pos hB_pos 2
          nlinarith
        -- No light zero columns
        have hno0 : ∀ j : Fin st.l, st.c j ≤ M → binWeight (fun i => st.H i j) ≠ 0 := by
          intro j hj h0
          let v : Fin st.l → ZMod 2 := Pi.single j 1
          have hv_ne : v ≠ 0 := fun h => by have := congrFun h j; simp [v] at this
          have hv_ker : st.H *ᵥ v = 0 := by
            funext i
            simp only [Matrix.mulVec, dotProduct, v, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply]
            by_contra hnz
            have : i ∈ Finset.univ.filter (fun i : Fin st.p => st.H i j ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
            simp [Finset.card_eq_zero.mp h0] at this
          have hcost_v : ∑ t ∈ Finset.univ.filter (fun t => v t ≠ 0), st.c t ≤ M := by
            have : Finset.univ.filter (fun t => v t ≠ 0) = {j} := by
              ext t; simp [v, Pi.single_apply]
            rw [this, Finset.sum_singleton]; exact hj
          linarith [st.dist_ok v hv_ne hv_ker]
        -- Partition `Fin st.l` into `heavy ∪ W ∪ col2 ∪ col3`
        have hpart : heavy.card + W.card + col2.card + col3.card = st.l := by
          have h1 : ∀ j : Fin st.l,
              (j ∈ heavy) ∨ (j ∈ W) ∨ (j ∈ col2) ∨ (j ∈ col3) := by
            intro j
            by_cases hc : M < st.c j
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
            · have hle : st.c j ≤ M := le_of_not_gt hc
              have hne0 := hno0 j hle
              by_cases hw1 : binWeight (fun i => st.H i j) = 1
              · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hw1⟩))
              · by_cases hw2 : binWeight (fun i => st.H i j) = 2
                · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hw2⟩)))
                · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, by omega⟩)))
          have hcov : ((heavy ∪ W) ∪ col2) ∪ col3 = Finset.univ := by
            ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
            rcases h1 j with h | h | h | h
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          have hd1 : Disjoint heavy W := Finset.disjoint_left.mpr fun j h1 h2 => by
            linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]
          have hd2 : Disjoint (heavy ∪ W) col2 := Finset.disjoint_left.mpr fun j h1 h2 => by
            rcases Finset.mem_union.mp h1 with h1 | h1
            · linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]
            · have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
          have hd3 : Disjoint ((heavy ∪ W) ∪ col2) col3 := Finset.disjoint_left.mpr fun j h1 h2 => by
            rcases Finset.mem_union.mp h1 with h1 | h1
            · rcases Finset.mem_union.mp h1 with h1 | h1
              · linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]
              · have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
            · have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
          calc heavy.card + W.card + col2.card + col3.card
              = (((heavy ∪ W) ∪ col2) ∪ col3).card := by
                rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
                  Finset.card_union_of_disjoint hd1]
            _ = st.l := by rw [hcov, Finset.card_univ, Fintype.card_fin]
        -- Apply `lem_graph_moore_classical` to `col2`
        have hcol2_le : (col2.card : ℝ) ≤ (st.p : ℝ) + E := by
          let e2 : Fin col2.card ≃ col2 := (Fintype.equivFinOfCardEq (Fintype.card_coe col2)).symm
          let H2 : Matrix (Fin st.p) (Fin col2.card) (ZMod 2) := fun i j => st.H i (e2 j).val
          have hpn : st.p ≤ n := by
            have := st.full_rank
            have hle : st.H.rank ≤ st.l :=
              st.H.rank_le_card_width.trans_eq (Fintype.card_fin st.l)
            omega
          have hgm := lem_graph_moore_classical hn (Or.inl hpn) H2
            (fun j => (Finset.mem_filter.mp (e2 j).property).2.2)
            hB_ge4 (le_refl g)
            (fun c hc_ne hc_ker => by
              let v : Fin st.l → ZMod 2 := fun j =>
                if hj : j ∈ col2 then c (e2.symm ⟨j, hj⟩) else 0
              have hv_ne : v ≠ 0 := fun h0 => hc_ne (funext fun j => by
                have := congrFun h0 (e2 j).val; simpa [v, (e2 j).property] using this)
              have hv_ker : st.H *ᵥ v = 0 := by
                funext i
                have hi := congrFun hc_ker i
                simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, H2] at hi ⊢
                rw [← hi]
                rw [← Finset.sum_subset (Finset.subset_univ col2) fun j _ hj => by simp [v, hj]]
                rw [← Finset.sum_coe_sort col2, ← e2.sum_comp]
                exact Finset.sum_congr rfl fun j _ => by simp [v, (e2 j).property]
              have hcost_v : ∑ j ∈ Finset.univ.filter (fun j => v j ≠ 0), st.c j ≤
                  (binWeight c : ℝ) * M := by
                have hcard_eq : (Finset.univ.filter fun j => v j ≠ 0).card = binWeight c := by
                  unfold binWeight
                  symm
                  refine Finset.card_bij (fun r _ => (e2 r).val) ?_ ?_ ?_
                  · intro r hr
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      by simpa [v, (e2 r).property] using (Finset.mem_filter.mp hr).2⟩
                  · intro _ _ _ _ h; exact e2.injective (Subtype.ext h)
                  · intro j hj
                    have hj_ne : v j ≠ 0 := (Finset.mem_filter.mp hj).2
                    have hj2 : j ∈ col2 := by
                      by_contra hnot; simp [v, hnot] at hj_ne
                    refine ⟨e2.symm ⟨j, hj2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
                    simpa [v, hj2] using hj_ne
                calc ∑ j ∈ Finset.univ.filter (fun j => v j ≠ 0), st.c j
                    ≤ ∑ _j ∈ Finset.univ.filter (fun j => v j ≠ 0), M :=
                      Finset.sum_le_sum fun j hj => by
                        have : j ∈ col2 := by
                          by_contra hnot; have := (Finset.mem_filter.mp hj).2; simp [v, hnot] at this
                        exact (Finset.mem_filter.mp this).2.1
                  _ = (binWeight c : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]
              have hdm : d ≤ (binWeight c : ℝ) * M := (st.dist_ok v hv_ne hv_ker).trans hcost_v
              have hg_le : g ≤ (binWeight c : ℝ) := by nlinarith
              exact Nat.floor_le_of_le hg_le)
          have hrank_le : H2.rank ≤ st.p := by
            rw [Matrix.rank]
            exact (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_fin])
          have hsub_le : ((col2.card - H2.rank : ℕ) : ℝ) < E := hgm.2
          have hsub_eq : ((col2.card - H2.rank : ℕ) : ℝ) = (col2.card : ℝ) - (H2.rank : ℝ) := by
            exact_mod_cast Nat.cast_sub hgm.1
          have hrank_leR : (H2.rank : ℝ) ≤ (st.p : ℝ) := by exact_mod_cast hrank_le
          linarith
        -- Double-count ones in `st.H`
        have hones : W.card + 2 * col2.card + 3 * col3.card ≤ w * st.p := by
          have hrow_sum : ∑ i : Fin st.p, binWeight (fun j => st.H i j) ≤ w * st.p := by
            calc ∑ i : Fin st.p, binWeight (fun j => st.H i j)
                ≤ ∑ _i : Fin st.p, w := Finset.sum_le_sum fun i _ => st.row_wt i
              _ = w * st.p := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          have hswap : ∑ i : Fin st.p, binWeight (fun j => st.H i j) =
              ∑ j : Fin st.l, binWeight (fun i => st.H i j) := by
            simp only [binWeight, Finset.card_eq_sum_ones, ← Finset.sum_filter]
            simp_rw [Finset.sum_filter]
            exact Finset.sum_comm
          rw [hswap] at hrow_sum
          refine le_trans ?_ hrow_sum
          calc W.card + 2 * col2.card + 3 * col3.card
              = (∑ _j ∈ W, 1) + (∑ _j ∈ col2, 2) + (∑ _j ∈ col3, 3) := by
                  simp [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ (∑ j ∈ W, binWeight (fun i => st.H i j)) +
                (∑ j ∈ col2, binWeight (fun i => st.H i j)) +
                (∑ j ∈ col3, binWeight (fun i => st.H i j)) :=
                  add_le_add (add_le_add
                    (Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.2.ge)
                    (Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.2.ge))
                    (Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.2)
            _ = ∑ j ∈ (W ∪ col2) ∪ col3, binWeight (fun i => st.H i j) := by
                  have hd1 : Disjoint W col2 := Finset.disjoint_left.mpr fun j h1 h2 => by
                    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
                  have hd2 : Disjoint (W ∪ col2) col3 := Finset.disjoint_left.mpr fun j h1 h2 => by
                    rcases Finset.mem_union.mp h1 with h1 | h1
                    · have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
                    · have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
                  rw [Finset.sum_union hd2, Finset.sum_union hd1]
            _ ≤ ∑ j : Fin st.l, binWeight (fun i => st.H i j) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
        have hpartR : (heavy.card : ℝ) + (W.card : ℝ) + (col2.card : ℝ) + (col3.card : ℝ) = (st.l : ℝ) := by
          exact_mod_cast hpart
        have honesR : (W.card : ℝ) + 2 * (col2.card : ℝ) + 3 * (col3.card : ℝ) ≤ (w : ℝ) * (st.p : ℝ) := by
          exact_mod_cast hones
        have hK_eq : ((st0.l - st0.p : ℕ) : ℝ) + (st.p : ℝ) = (st.l : ℝ) := by
          have hp_le_l : st0.p ≤ st0.l := by
            have := st0.full_rank
            have hle : st0.H.rank ≤ st0.l :=
              st0.H.rank_le_card_width.trans_eq (Fintype.card_fin st0.l)
            omega
          have : (st0.l - st0.p) + st.p = st.l := by omega
          exact_mod_cast this
        have hw2_cast : ((w - 2 : ℕ) : ℝ) = (w : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega : 2 ≤ w)
        have hp_leR : (st.p : ℝ) ≤ (st0.p : ℝ) := by exact_mod_cast hp
        have hw2_nn : (0 : ℝ) ≤ (w : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
          linarith
        have hW_stop : (W.card : ℝ) ≤ (n : ℝ) / (T : ℝ) := hstop
        have hcomb : 3 * ((st0.l - st0.p : ℕ) : ℝ) ≤
            ((w : ℝ) - 2) * (st.p : ℝ) + 3 * (heavy.card : ℝ) + 2 * (W.card : ℝ) + ((col2.card : ℝ) - (st.p : ℝ)) := by
          linarith
        have hwp : ((w : ℝ) - 2) * (st.p : ℝ) ≤ ((w : ℝ) - 2) * (st0.p : ℝ) :=
          mul_le_mul_of_nonneg_left hp_leR hw2_nn
        have hE_nn : 0 ≤ E := div_nonneg hn_pos.le hB_pos.le
        have hF_eq : F = 4 * E + 2 * ((n : ℝ) / (T : ℝ)) := by dsimp [F]; ring
        rw [hw2_cast, hF_eq]
        linarith
      · push Not at hstop
        have hW_ne : W.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he; rw [he, Finset.card_empty, Nat.cast_zero] at hstop
          linarith [div_pos hn_pos hT_pos]
        obtain ⟨st1, hl1, hp1, hcost1⟩ :=
          classical_deletion_step h2M_lt st W (fun j hj => (Finset.mem_filter.mp hj).2) hW_ne
        have hcost1' : st1.totalCost ≤ B * ((w + 1 : ℕ) : ℝ) ^ (T - r) * (n : ℝ) := by
          have hsub : T - r = (T - (r + 1)) + 1 := by omega
          calc st1.totalCost ≤ ((w + 1 : ℕ) : ℝ) * st.totalCost := hcost1
            _ ≤ ((w + 1 : ℕ) : ℝ) * (B * ((w + 1 : ℕ) : ℝ) ^ (T - (r + 1)) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hcost (by positivity)
            _ = B * ((w + 1 : ℕ) : ℝ) ^ (T - r) * (n : ℝ) := by rw [hsub, pow_succ]; ring
        have hdel1 : ((T - r : ℕ) : ℝ) * ((n : ℝ) / (T : ℝ)) ≤ ((st0.l - st1.l : ℕ) : ℝ) := by
          have hsub : T - r = (T - (r + 1)) + 1 := by omega
          have hnat : ((st0.l - st1.l : ℕ) : ℝ) = ((st0.l - st.l : ℕ) : ℝ) + (W.card : ℝ) := by
            have : st0.l - st1.l = (st0.l - st.l) + W.card := by omega
            exact_mod_cast this
          rw [hsub, Nat.cast_add, Nat.cast_one, add_mul, one_mul, hnat]
          exact add_le_add hdel hstop.le
        exact ih (by omega) st1 (by omega) (by omega) (by omega) hcost1' hdel1
  exact hloop T le_rfl st0 hl0 le_rfl rfl (by simpa using hc0) (by simp)

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.ClassicalEst
