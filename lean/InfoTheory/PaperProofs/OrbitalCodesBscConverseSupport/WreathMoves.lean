import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.WreathCount

/-! Disjointly supported moves inside the wreath product (Theorem 5, Regime 1).

* `eMove i h` acts as `h` on block `i` and fixes everything else;
  its displacement is `d(w_i, w_i ∘ h)`.
* `swapMove i j h` is the aligned swap `(i, a) ↦ (j, h a)`, `(j, a) ↦ (i, h⁻¹ a)`;
  its displacement is `2 d(w_i, w_j ∘ h)`.

Both lie in `N ≀ S_m` when `h ∈ N` and are supported on the blocks they touch. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory
open scoped BigOperators

variable {m B : ℕ}

/-- Hamming distance is the sum of the blockwise Hamming distances. -/
theorem hammingDist_eq_sum_blocks (x y : Fin m × Fin B → Bool) :
    hammingDist x y = ∑ i, hammingDist (blockWord x i) (blockWord y i) := by
  unfold hammingDist
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]
  rfl

/-- The base element acting as `h` on block `i` only. -/
def eMove (i : Fin m) (h : Equiv.Perm (Fin B)) : Equiv.Perm (Fin m × Fin B) :=
  shear 1 (fun j => if j = i then h else 1)

theorem eMove_mem_wreath {N : Subgroup (Equiv.Perm (Fin B))} (i : Fin m) {h : Equiv.Perm (Fin B)}
    (hh : h ∈ N) : eMove i h ∈ wreath N :=
  mem_wreath.mpr ⟨1, _, fun j => by split_ifs <;> first | exact hh | exact N.one_mem, rfl⟩

theorem eMove_mem_outsideFix (i : Fin m) (h : Equiv.Perm (Fin B)) :
    eMove i h ∈ outsideFix (blocks {i}) := by
  intro x hx
  rw [mem_blocks, Finset.mem_singleton] at hx
  ext <;> simp [eMove, hx]

theorem blockWord_comp_eMove (w : Fin m × Fin B → Bool) (i j : Fin m) (h : Equiv.Perm (Fin B)) :
    blockWord (w ∘ eMove i h) j = if j = i then blockWord w i ∘ h else blockWord w j := by
  funext a
  by_cases hj : j = i
  · subst hj; simp [blockWord, eMove]
  · simp [blockWord, eMove, hj]

theorem hammingDist_eMove (w : Fin m × Fin B → Bool) (i : Fin m) (h : Equiv.Perm (Fin B)) :
    hammingDist w (w ∘ eMove i h) = hammingDist (blockWord w i) (blockWord w i ∘ h) := by
  rw [hammingDist_eq_sum_blocks, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [Finset.sum_eq_zero fun j hj => ?_]
  · rw [blockWord_comp_eMove, if_pos rfl, add_zero]
  · rw [blockWord_comp_eMove, if_neg (Finset.ne_of_mem_erase hj), hammingDist_self]

/-- The aligned swap of blocks `i` and `j` twisted by `h`. -/
def swapMove (i j : Fin m) (h : Equiv.Perm (Fin B)) : Equiv.Perm (Fin m × Fin B) :=
  shear (Equiv.swap i j) (fun k => if k = i then h else if k = j then h⁻¹ else 1)

theorem swapMove_mem_wreath {N : Subgroup (Equiv.Perm (Fin B))} (i j : Fin m)
    {h : Equiv.Perm (Fin B)} (hh : h ∈ N) : swapMove i j h ∈ wreath N := by
  refine mem_wreath.mpr ⟨Equiv.swap i j, _, fun k => ?_, rfl⟩
  split_ifs
  · exact hh
  · exact N.inv_mem hh
  · exact N.one_mem

theorem swapMove_mem_outsideFix (i j : Fin m) (h : Equiv.Perm (Fin B)) :
    swapMove i j h ∈ outsideFix (blocks {i, j}) := by
  intro x hx
  rw [mem_blocks, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  ext
  · simp [swapMove, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · simp [swapMove, hx.1, hx.2]

theorem blockWord_comp_swapMove (w : Fin m × Fin B → Bool) {i j : Fin m} (hij : i ≠ j)
    (h : Equiv.Perm (Fin B)) (k : Fin m) :
    blockWord (w ∘ swapMove i j h) k =
      if k = i then blockWord w j ∘ h else if k = j then blockWord w i ∘ ⇑h⁻¹
        else blockWord w k := by
  funext a
  by_cases hki : k = i
  · subst hki; simp [blockWord, swapMove]
  · by_cases hkj : k = j
    · subst hkj; simp [blockWord, swapMove, hki]
    · simp [blockWord, swapMove, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem hammingDist_comp_perm_right {n : Type*} [Fintype n] (x y : n → Bool) (σ : Equiv.Perm n) :
    hammingDist (x ∘ σ) (y ∘ σ) = hammingDist x y := by
  unfold hammingDist
  refine Finset.card_nbij' (fun k => σ k) (fun i => σ.symm i) ?_ ?_ ?_ ?_
  · intro k hk; simpa using hk
  · intro i hi; simpa using hi
  · intro k _; simp
  · intro i _; simp

/-- The aligned swap moves the seed by `2 d(w_i, w_j ∘ h)`. -/
theorem hammingDist_swapMove (w : Fin m × Fin B → Bool) {i j : Fin m} (hij : i ≠ j)
    (h : Equiv.Perm (Fin B)) :
    hammingDist w (w ∘ swapMove i j h) = 2 * hammingDist (blockWord w i) (blockWord w j ∘ h) := by
  rw [hammingDist_eq_sum_blocks, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  rw [Finset.sum_eq_zero fun k hk => ?_]
  · rw [blockWord_comp_swapMove w hij, if_pos rfl, blockWord_comp_swapMove w hij,
      if_neg hij.symm, if_pos rfl, add_zero]
    have : hammingDist (blockWord w j) (blockWord w i ∘ ⇑h⁻¹) =
        hammingDist (blockWord w i) (blockWord w j ∘ h) := by
      rw [← hammingDist_comp_perm_right _ _ h, hammingDist_comm]
      congr 1
      funext a
      simp
    rw [this]
    ring
  · have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    rw [blockWord_comp_swapMove w hij, if_neg hki, if_neg hkj, hammingDist_self]

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
