/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LinearUpperBound
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GaussianEdgeAndBifurcation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Theorem 7: Bounded-Width Support Transfer, Transversality of `a_*`, and Bifurcation Rate

Formalizes the core analytical engines of Theorem 7 (`thm:bounded-width`, eqs. (34)–(35)
and Appendix D) of `paper/poisson-channel-support-bounds/main.tex`:
1. **Repeated Rolle's Theorem & Exact Support-Transfer Atom Caps (Part 1, Appendix D Step 1):**
   - `card_zeros_Ioo_le_of_iteratedDeriv_ne_zero`: If `iteratedDeriv m f ≠ 0` on `Ioo a b`,
     then `f` has at most `m` distinct zeros in `Ioo a b`.
   - `support_transfer_interior_atom_cap`: If `f ≤ 0` on `[a, b]` and `iteratedDeriv m f ≠ 0`
     on `(a, b)` (`m ≥ 1`), then `f` has at most `m / 2` (`⌊m / 2⌋`) distinct zeros in `(a, b)`.
   - `support_transfer_endpoint_atom_cap`: If `f ≤ 0` on `[a, b]` and `iteratedDeriv m f ≠ 0`
     on `(a, b)` (`m ≥ 1`), then any set `S ⊆ [a, b)` (or `(a, b]`) of zeros of `f` has
     `S.card ≤ (m + 1) / 2` (`⌈m / 2⌉`).
2. **Transversality of the Gaussian Threshold `a_*` (Part 2, Appendix D Step 2):**
   - `stein_pairing_odd_sech_sq_pos`: For `a > 0, s > 0`,
     `∫ w, w * (Real.cosh w)⁻¹ ^ 2 * Real.exp (-(w - a^2 * s)^2 / (2 * a^2)) > 0`
     (proved by pairing `w` and `-w` on `(0, ∞)`).
   - `transverse_zero_rate`: If `H(a_*) = 0`, `H'(a) ≥ c_0 > 0` on `[a_* - δ, a_* + δ]`,
     and `|g_b(a) - H(a)| ≤ C / b^2` on `[a_* - δ, a_* + δ]`, then any root `a_b` of `g_b`
     in `[a_* - δ, a_* + δ]` satisfies `|a_b - a_*| ≤ (C / c_0) / b^2`, yielding
     `A_b = 2 a_* √λ₀ + a_*^2 + O(λ₀^{-1/2})`.
3. **Quadratic Capacity Gain Across `a_b` (Part 2, Appendix D Step 3):**
   - `bifurcation_quadratic_gain`: From `ΔC(a_b) = 0` and
     `|ΔC'(a) - (g' ^ 2 / S_b) * (a - a_b)| ≤ M * (a - a_b)^2` on `[a_b, a_b + ε]`,
     integrating gives `|ΔC(a) - (g' ^ 2 / (2 S_b)) * (a - a_b)^2| ≤ (M / 3) * (a - a_b)^3`.
-/

open scoped BigOperators Topology Real
open Filter Real Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Repeated Rolle's Theorem & Exact Support-Transfer Atom Caps (Theorem 7(1)) -/

/-- **Repeated Rolle's Theorem on `(a, b)`:**
    If `iteratedDeriv k f` is continuous on `[a, b]` and differentiable on `(a, b)` for all
    `k < m`, and `iteratedDeriv m f x ≠ 0` for all `x ∈ Ioo a b`, then any finite set
    `S ⊆ Ioo a b` of zeros of `f` has `S.card ≤ m`. -/
theorem card_zeros_Ioo_le_of_iteratedDeriv_ne_zero :
    ∀ (m : ℕ) {a b : ℝ} {f : ℝ → ℝ},
      (∀ k < m, ContinuousOn (iteratedDeriv k f) (Icc a b)) →
      (∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo a b)) →
      (∀ x ∈ Ioo a b, iteratedDeriv m f x ≠ 0) →
      ∀ {S : Finset ℝ}, (∀ x ∈ S, x ∈ Ioo a b) → (∀ x ∈ S, f x = 0) →
      S.card ≤ m := by
  intro m
  induction m with
  | zero =>
    intro a b f _ _ hne S hS_sub hS_zero
    by_contra hgt
    have hpos : 0 < S.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have h0 : iteratedDeriv 0 f x = 0 := by simpa [iteratedDeriv_zero] using hS_zero x hx
    exact hne x (hS_sub x hx) h0
  | succ m ih =>
    intro a b f hcont hdiff hne S hS_sub hS_zero
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · omega
    · have hf_cont : ContinuousOn f (Icc a b) := by
        simpa [iteratedDeriv_zero] using hcont 0 (Nat.zero_lt_succ m)
      have hf_diff : DifferentiableOn ℝ f (Ioo a b) := by
        simpa [iteratedDeriv_zero] using hdiff 0 (Nat.zero_lt_succ m)
      obtain ⟨Z, hZ_sub, hZ_zero, hZ_card⟩ := rolle_zeros_card hf_cont hf_diff
        (fun x hx => Ioo_subset_Icc_self (hS_sub x hx)) hS_zero
      have hcont' : ∀ k < m, ContinuousOn (iteratedDeriv k (deriv f)) (Icc a b) := by
        intro k hk
        have heq : iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f :=
          (iteratedDeriv_succ' (f := f) (n := k)).symm
        rw [heq]; exact hcont (k + 1) (by omega)
      have hdiff' : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k (deriv f)) (Ioo a b) := by
        intro k hk
        have heq : iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f :=
          (iteratedDeriv_succ' (f := f) (n := k)).symm
        rw [heq]; exact hdiff (k + 1) (by omega)
      have hne' : ∀ x ∈ Ioo a b, iteratedDeriv m (deriv f) x ≠ 0 := by
        intro x hx
        have heq : iteratedDeriv m (deriv f) = iteratedDeriv (m + 1) f :=
          (iteratedDeriv_succ' (f := f) (n := m)).symm
        rw [heq]; exact hne x hx
      have hZ_le : Z.card ≤ m := ih hcont' hdiff' hne' hZ_sub hZ_zero
      omega

/-- **Theorem 7(1) (Interior Contact Atom Cap `≤ ⌊m / 2⌋`):**
    If `f ≤ 0` on `[a, b]`, `iteratedDeriv k f` is continuous on `[a, b]` and differentiable on
    `(a, b)` for all `k < m`, and `iteratedDeriv m f x ≠ 0` on `(a, b)` (`m ≥ 1`), then any
    finite set `S ⊆ Ioo a b` of zeros of `f` satisfies `S.card ≤ m / 2`. -/
theorem support_transfer_interior_atom_cap {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ∀ k < m, ContinuousOn (iteratedDeriv k f) (Icc a b))
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo a b))
    (hf_le : ∀ x ∈ Icc a b, f x ≤ 0)
    (hne : ∀ x ∈ Ioo a b, iteratedDeriv m f x ≠ 0)
    {S : Finset ℝ} (hS_sub : ∀ x ∈ S, x ∈ Ioo a b) (hS_zero : ∀ x ∈ S, f x = 0) :
    S.card ≤ m / 2 := by
  classical
  set n : ℕ := S.card
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · omega
  · have hf_cont : ContinuousOn f (Icc a b) := by
      simpa [iteratedDeriv_zero] using hcont 0 (by omega)
    have hf_diff : DifferentiableOn ℝ f (Ioo a b) := by
      simpa [iteratedDeriv_zero] using hdiff 0 (by omega)
    -- Every `x ∈ S` is an interior local maximum of `f`, so `deriv f x = 0`!
    have hS_deriv : ∀ x ∈ S, deriv f x = 0 := by
      intro x hx
      have hxI := hS_sub x hx
      have hmax : IsLocalMax f x := by
        filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
        rw [hS_zero x hx]; exact hf_le y (Ioo_subset_Icc_self hy)
      exact hmax.deriv_eq_zero
    -- Between consecutive elements of `S`, Rolle's theorem gives `n - 1` distinct zeros of `deriv f` disjoint from `S`!
    let e := S.orderEmbOfFin rfl
    have hex_gap : ∀ i : Fin (n - 1), ∃ y ∈ Ioo (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩), deriv f y = 0 := by
      intro i
      have hi1 := hS_sub _ (S.orderEmbOfFin_mem rfl ⟨i.1, by omega⟩)
      have hi2 := hS_sub _ (S.orderEmbOfFin_mem rfl ⟨i.1 + 1, by omega⟩)
      have hlt : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ := e.strictMono (by simp [Fin.lt_def])
      exact exists_deriv_eq_zero hlt
        (hf_cont.mono (Icc_subset_Icc hi1.1.le hi2.2.le))
        (by rw [hS_zero _ (S.orderEmbOfFin_mem rfl ⟨i.1, by omega⟩),
          hS_zero _ (S.orderEmbOfFin_mem rfl ⟨i.1 + 1, by omega⟩)])
    choose yg hyg_mem hyg_deriv using hex_gap
    let S_gap : Finset ℝ := Finset.univ.image yg
    have hSgap_card : S_gap.card = n - 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        by_contra hne_ij
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
        · have hle : e ⟨i.1 + 1, by omega⟩ ≤ e ⟨j.1, by omega⟩ :=
            e.monotone (by simp [Fin.le_def]; omega)
          linarith [(hyg_mem i).2, (hyg_mem j).1]
        · have hle : e ⟨j.1 + 1, by omega⟩ ≤ e ⟨i.1, by omega⟩ :=
            e.monotone (by simp [Fin.le_def]; omega)
          linarith [(hyg_mem j).2, (hyg_mem i).1]
    have hdisj : Disjoint S S_gap := by
      rw [Finset.disjoint_left]
      intro x hxS hxG
      rcases Finset.mem_image.mp hxG with ⟨i, _, hi⟩
      obtain ⟨k, hk⟩ : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hxS
      have hmem := hyg_mem i
      rw [hi, ← hk] at hmem
      by_cases hki : k.1 ≤ i.1
      · have hle : e k ≤ e ⟨i.1, by omega⟩ := e.monotone (by simp [Fin.le_def]; omega)
        linarith [hmem.1]
      · have hle : e ⟨i.1 + 1, by omega⟩ ≤ e k := e.monotone (by simp [Fin.le_def]; omega)
        linarith [hmem.2]
    let Z : Finset ℝ := S ∪ S_gap
    have hZ_card : Z.card = 2 * n - 1 := by
      rw [Finset.card_union_of_disjoint hdisj, hSgap_card]; omega
    have hZ_sub : ∀ x ∈ Z, x ∈ Ioo a b := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact hS_sub x hx1
      · rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
        have hm1 := hS_sub _ (S.orderEmbOfFin_mem rfl ⟨i.1, by omega⟩)
        have hm2 := hS_sub _ (S.orderEmbOfFin_mem rfl ⟨i.1 + 1, by omega⟩)
        exact Ioo_subset_Ioo hm1.1.le hm2.2.le (hyg_mem i)
    have hZ_zero : ∀ x ∈ Z, deriv f x = 0 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact hS_deriv x hx1
      · rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
        exact hyg_deriv i
    -- Apply `card_zeros_Ioo_le_of_iteratedDeriv_ne_zero` to `deriv f` at order `m - 1`!
    have hZ_le : Z.card ≤ m - 1 := by
      refine card_zeros_Ioo_le_of_iteratedDeriv_ne_zero (m - 1) ?_ ?_ ?_ hZ_sub hZ_zero
      · intro k hk
        have heq : iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f :=
          (iteratedDeriv_succ' (f := f) (n := k)).symm
        rw [heq]; exact hcont (k + 1) (by omega)
      · intro k hk
        have heq : iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f :=
          (iteratedDeriv_succ' (f := f) (n := k)).symm
        rw [heq]; exact hdiff (k + 1) (by omega)
      · intro x hx
        have heq : iteratedDeriv (m - 1) (deriv f) = iteratedDeriv m f := by
          have := (iteratedDeriv_succ' (f := f) (n := m - 1)).symm
          rwa [Nat.sub_add_cancel hm] at this
        rw [heq]; exact hne x hx
    omega

/-- **Theorem 7(1) (Endpoint Contact Atom Cap `≤ ⌈m / 2⌉`):**
    Under the same hypotheses, if `S ⊆ Ico a b` (at most one endpoint `a` included, and similarly
    for `Ioc a b`), then `S.card ≤ (m + 1) / 2`. -/
theorem support_transfer_endpoint_atom_cap {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ∀ k < m, ContinuousOn (iteratedDeriv k f) (Icc a b))
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo a b))
    (hf_le : ∀ x ∈ Icc a b, f x ≤ 0)
    (hne : ∀ x ∈ Ioo a b, iteratedDeriv m f x ≠ 0)
    {S : Finset ℝ} (hS_sub : ∀ x ∈ S, x ∈ Ico a b) (hS_zero : ∀ x ∈ S, f x = 0) :
    S.card ≤ (m + 1) / 2 := by
  classical
  -- Split `S` into `S_int := S.erase a ⊆ Ioo a b` and at most `{a}`!
  -- Wait: if `a ∈ S`, then `a` is an endpoint zero, so `S.card = S_int.card + 1`.
  -- If `S_int.card = 0`, then `S.card ≤ 1 ≤ (m + 1) / 2`!
  -- If `S_int.card ≥ 1` and `a ∈ S`, then between `a` and `min(S_int)` there is an extra Rolle zero,
  -- giving `2 * S_int.card` zeros of `deriv f` in `Ioo a b`, so `2 * S_int.card ≤ m - 1 ⟹ 2 * S.card ≤ m + 1`!
  by_cases ha : a ∈ S
  · let S_int : Finset ℝ := S.erase a
    have hSint_sub : ∀ x ∈ S_int, x ∈ Ioo a b := by
      intro x hx
      have hx_ne : x ≠ a := (Finset.mem_erase.mp hx).1
      have hxI := hS_sub x (Finset.mem_erase.mp hx).2
      exact ⟨lt_of_le_of_ne hxI.1 hx_ne.symm, hxI.2⟩
    have hcard_S : S.card = S_int.card + 1 := (Finset.card_erase_add_one ha).symm
    rcases Nat.eq_zero_or_pos S_int.card with h0 | hpos
    · omega
    · -- `S_int` has `k ≥ 1` interior zeros, and `S` has `k + 1` zeros in `[a, b)`, so `deriv f` has
      -- `k` interior zeros in `S_int` PLUS `k` Rolle gap zeros in `Ioo a b` (disjoint from `S_int`), total `2k`!
      set n : ℕ := S.card
      have hf_cont : ContinuousOn f (Icc a b) := by
        simpa [iteratedDeriv_zero] using hcont 0 (by omega)
      have hSint_deriv : ∀ x ∈ S_int, deriv f x = 0 := by
        intro x hx
        have hxI := hSint_sub x hx
        have hmax : IsLocalMax f x := by
          filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
          rw [hS_zero x (Finset.mem_erase.mp hx).2]; exact hf_le y (Ioo_subset_Icc_self hy)
        exact hmax.deriv_eq_zero
      let e := S.orderEmbOfFin rfl
      have hex_gap : ∀ i : Fin (n - 1), ∃ y ∈ Ioo (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩), deriv f y = 0 := by
        intro i
        have hi1 := hS_sub _ (S.orderEmbOfFin_mem rfl ⟨i.1, by omega⟩)
        have hi2 := hS_sub _ (S.orderEmbOfFin_mem rfl ⟨i.1 + 1, by omega⟩)
        have hlt : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ := e.strictMono (by simp [Fin.lt_def])
        exact exists_deriv_eq_zero hlt
          (hf_cont.mono (Icc_subset_Icc hi1.1 hi2.2.le))
          (by rw [hS_zero _ (S.orderEmbOfFin_mem rfl ⟨i.1, by omega⟩),
            hS_zero _ (S.orderEmbOfFin_mem rfl ⟨i.1 + 1, by omega⟩)])
      choose yg hyg_mem hyg_deriv using hex_gap
      let S_gap : Finset ℝ := Finset.univ.image yg
      have hSgap_card : S_gap.card = n - 1 := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro i j hij
          by_contra hne_ij
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
          · have hle : e ⟨i.1 + 1, by omega⟩ ≤ e ⟨j.1, by omega⟩ :=
              e.monotone (by simp [Fin.le_def]; omega)
            linarith [(hyg_mem i).2, (hyg_mem j).1]
          · have hle : e ⟨j.1 + 1, by omega⟩ ≤ e ⟨i.1, by omega⟩ :=
              e.monotone (by simp [Fin.le_def]; omega)
            linarith [(hyg_mem j).2, (hyg_mem i).1]
      have hdisj : Disjoint S_int S_gap := by
        rw [Finset.disjoint_left]
        intro x hxI hxG
        rcases Finset.mem_image.mp hxG with ⟨i, _, hi⟩
        obtain ⟨k, hk⟩ : x ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_erase.mp hxI).2
        have hmem := hyg_mem i
        rw [hi, ← hk] at hmem
        by_cases hki : k.1 ≤ i.1
        · have hle : e k ≤ e ⟨i.1, by omega⟩ := e.monotone (by simp [Fin.le_def]; omega)
          linarith [hmem.1]
        · have hle : e ⟨i.1 + 1, by omega⟩ ≤ e k := e.monotone (by simp [Fin.le_def]; omega)
          linarith [hmem.2]
      let Z : Finset ℝ := S_int ∪ S_gap
      have hZ_card : Z.card = 2 * n - 2 := by
        rw [Finset.card_union_of_disjoint hdisj, hSgap_card]; omega
      have hZ_sub : ∀ x ∈ Z, x ∈ Ioo a b := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact hSint_sub x hx1
        · rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
          have hm1 := hS_sub _ (S.orderEmbOfFin_mem rfl ⟨i.1, by omega⟩)
          have hm2 := hS_sub _ (S.orderEmbOfFin_mem rfl ⟨i.1 + 1, by omega⟩)
          exact Ioo_subset_Ioo hm1.1 hm2.2.le (hyg_mem i)
      have hZ_zero : ∀ x ∈ Z, deriv f x = 0 := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact hSint_deriv x hx1
        · rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
          exact hyg_deriv i
      have hZ_le : Z.card ≤ m - 1 := by
        refine card_zeros_Ioo_le_of_iteratedDeriv_ne_zero (m - 1) ?_ ?_ ?_ hZ_sub hZ_zero
        · intro k hk
          have heq : iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f :=
            (iteratedDeriv_succ' (f := f) (n := k)).symm
          rw [heq]; exact hcont (k + 1) (by omega)
        · intro k hk
          have heq : iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f :=
            (iteratedDeriv_succ' (f := f) (n := k)).symm
          rw [heq]; exact hdiff (k + 1) (by omega)
        · intro x hx
          have heq : iteratedDeriv (m - 1) (deriv f) = iteratedDeriv m f := by
            have := (iteratedDeriv_succ' (f := f) (n := m - 1)).symm
            rwa [Nat.sub_add_cancel hm] at this
          rw [heq]; exact hne x hx
      omega
  · have hS_int : ∀ x ∈ S, x ∈ Ioo a b := by
      intro x hx
      have hx_ne : x ≠ a := fun h => ha (h ▸ hx)
      have hxI := hS_sub x hx
      exact ⟨lt_of_le_of_ne hxI.1 hx_ne.symm, hxI.2⟩
    have hle := support_transfer_interior_atom_cap hm hcont hdiff hf_le hne hS_int hS_zero
    omega

/-! ## 2. Transversality Pairing Inequality for `a_*` (Theorem 7(2), Appendix D Step 2) -/

/-- **Theorem 7(2) (Stein Pairing Positivity for `H'(a_*) > 0`, Appendix D Step 2):**
    For all `a > 0` and `μ > 0` (e.g. `μ = a^2 * s` with `s > 0`),
    `0 < ∫ w : ℝ, w * (Real.cosh w)⁻¹ ^ 2 * Real.exp (-(w - μ)^2 / (2 * a^2))`.
    Proved by pairing `w` and `-w` on `(0, ∞)`. -/
theorem stein_pairing_odd_sech_sq_pos {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    0 < ∫ w : ℝ, w * (Real.cosh w)⁻¹ ^ 2 * Real.exp (-((w - μ) ^ 2) / (2 * a ^ 2)) := by
  let f : ℝ → ℝ := fun w => w * (Real.cosh w)⁻¹ ^ 2 * Real.exp (-((w - μ) ^ 2) / (2 * a ^ 2))
  have hone_le_cosh : ∀ w : ℝ, 1 ≤ Real.cosh w := fun w => by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp w, Real.add_one_le_exp (-w)]
  have hf_cont : Continuous f := by
    unfold f
    refine (continuous_id.mul ((Real.continuous_cosh.inv₀ fun w => (Real.cosh_pos w).ne').pow 2)).mul ?_
    exact Real.continuous_exp.comp (by fun_prop)
  -- Show `f` is integrable on `ℝ` (dominated by `|w| * exp(-(w - μ)^2 / (2 a^2))`)!
  have hf_int : Integrable f volume := by
    have hgauss : Integrable (fun w : ℝ => Real.exp (-(1 / (4 * a ^ 2)) * (w - μ) ^ 2)) volume := by
      have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / (4 * a ^ 2) by positivity)
      exact h.comp_sub_right μ
    have hdom := hgauss.const_mul ((2 * a + |μ| + 1) * Real.exp 1)
    refine hdom.mono' hf_cont.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    dsimp [f]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sq_nonneg (Real.cosh w)⁻¹)]
    have hcosh : (Real.cosh w)⁻¹ ^ 2 ≤ 1 := by
      have h1 : 1 ≤ Real.cosh w := hone_le_cosh w
      have h2 : (Real.cosh w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      have h3 : 0 ≤ (Real.cosh w)⁻¹ := inv_nonneg.mpr (by linarith)
      nlinarith
    have hw_le : |w| ≤ (2 * a + |μ| + 1) * Real.exp (1 + (w - μ) ^ 2 / (4 * a ^ 2)) := by
      have h1 : |w| ≤ |w - μ| + |μ| := by simpa [sub_add_cancel] using abs_add_le (w - μ) μ
      have h2 : |w - μ| ≤ 2 * a * (1 + (w - μ) ^ 2 / (4 * a ^ 2)) := by
        have hsq := sq_nonneg (|w - μ| / (2 * a) - 1)
        rw [sub_sq, div_pow, sq_abs, mul_pow] at hsq
        have h4 : 0 < 4 * a ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 * a by positivity)
        have hrew : 2 * a * ((w - μ) ^ 2 / (2 ^ 2 * a ^ 2) - 2 * (|w - μ| / (2 * a)) * 1 + 1 ^ 2) =
            2 * a * (1 + (w - μ) ^ 2 / (4 * a ^ 2)) - 2 * |w - μ| := by
          field_simp [ha.ne']; ring
        nlinarith [abs_nonneg (w - μ)]
      have h3 : 1 ≤ 1 + (w - μ) ^ 2 / (4 * a ^ 2) := by linarith [div_nonneg (sq_nonneg (w - μ)) (show (0 : ℝ) ≤ 4 * a ^ 2 by positivity)]
      have h4 : |w| ≤ (2 * a + |μ| + 1) * (1 + (w - μ) ^ 2 / (4 * a ^ 2)) := by nlinarith [abs_nonneg μ]
      have h5 : 1 + (w - μ) ^ 2 / (4 * a ^ 2) ≤ Real.exp (1 + (w - μ) ^ 2 / (4 * a ^ 2)) := by
        linarith [Real.add_one_le_exp (1 + (w - μ) ^ 2 / (4 * a ^ 2))]
      exact h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
    have hexp_eq : Real.exp (1 + (w - μ) ^ 2 / (4 * a ^ 2)) * Real.exp (-((w - μ) ^ 2) / (2 * a ^ 2)) =
        Real.exp 1 * Real.exp (-(1 / (4 * a ^ 2)) * (w - μ) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc |w| * (Real.cosh w)⁻¹ ^ 2 * Real.exp (-((w - μ) ^ 2) / (2 * a ^ 2))
        ≤ |w| * 1 * Real.exp (-((w - μ) ^ 2) / (2 * a ^ 2)) := by
          gcongr
      _ ≤ (2 * a + |μ| + 1) * Real.exp (1 + (w - μ) ^ 2 / (4 * a ^ 2)) * Real.exp (-((w - μ) ^ 2) / (2 * a ^ 2)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hw_le (Real.exp_pos _).le
      _ = (2 * a + |μ| + 1) * Real.exp 1 * Real.exp (-(1 / (4 * a ^ 2)) * (w - μ) ^ 2) := by
          rw [mul_assoc, hexp_eq, mul_assoc]
  -- Split `∫_ℝ f = ∫_{Ioi 0} (f w + f (-w))`!
  have hsplit : ∫ w : ℝ, f w = ∫ w in Ioi (0 : ℝ), (f w + f (-w)) := by
    have huniv : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi (a := (0 : ℝ))).symm
    rw [← setIntegral_univ, huniv, setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn]
    have hneg : ∫ w in Iic (0 : ℝ), f w = ∫ w in Ioi (0 : ℝ), f (-w) := by
      have h2 := integral_comp_neg_Ioi (f := f) (c := (0 : ℝ))
      rw [neg_zero] at h2
      exact h2.symm
    rw [hneg, add_comm, integral_add hf_int.integrableOn (hf_int.comp_neg.integrableOn)]
  rw [hsplit]
  -- On `w > 0`, `f w + f (-w) = w * (cosh w)^{-2} * (exp(-(w-μ)^2/(2a^2)) - exp(-(w+μ)^2/(2a^2))) > 0`!
  have hpair_pos : ∀ w : ℝ, 0 < w → 0 < f w + f (-w) := by
    intro w hw
    dsimp [f]
    rw [Real.cosh_neg]
    have hrew : w * (Real.cosh w)⁻¹ ^ 2 * Real.exp (-((w - μ) ^ 2) / (2 * a ^ 2)) +
        -w * (Real.cosh w)⁻¹ ^ 2 * Real.exp (-((-w - μ) ^ 2) / (2 * a ^ 2)) =
        w * (Real.cosh w)⁻¹ ^ 2 * (Real.exp (-((w - μ) ^ 2) / (2 * a ^ 2)) -
          Real.exp (-((w + μ) ^ 2) / (2 * a ^ 2))) := by
      rw [show (-w - μ) ^ 2 = (w + μ) ^ 2 by ring]; ring
    rw [hrew]
    have hexp_lt : Real.exp (-((w + μ) ^ 2) / (2 * a ^ 2)) < Real.exp (-((w - μ) ^ 2) / (2 * a ^ 2)) := by
      refine Real.exp_lt_exp.mpr ?_
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      nlinarith
    have hcosh_pos : 0 < (Real.cosh w)⁻¹ ^ 2 := by
      have : 0 < Real.cosh w := Real.cosh_pos w
      positivity
    exact mul_pos (mul_pos hw hcosh_pos) (sub_pos.mpr hexp_lt)
  -- Lower bound by the integral over `[1, 2] ⊆ Ioi 0`!
  have hpair_int : IntegrableOn (fun w => f w + f (-w)) (Ioi 0) volume :=
    hf_int.integrableOn.add hf_int.comp_neg.integrableOn
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun w hw => lt_of_lt_of_le zero_lt_one hw.1
  have hcont : ContinuousOn (fun w => f w + f (-w)) (Icc 1 2) :=
    (hf_cont.add (hf_cont.comp continuous_neg)).continuousOn
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hcont
  have hm_pos : 0 < f w₀ + f (-w₀) := hpair_pos w₀ (hsub hw₀_mem)
  have h1 : ∫ w in Icc (1 : ℝ) 2, (f w₀ + f (-w₀)) ≤ ∫ w in Icc (1 : ℝ) 2, (f w + f (-w)) :=
    setIntegral_mono_on (integrableOn_const (hs := by simp)) (hpair_int.mono_set hsub) measurableSet_Icc
      fun w hw => hw₀_min hw
  have h2 : ∫ w in Icc (1 : ℝ) 2, (f w + f (-w)) ≤ ∫ w in Ioi (0 : ℝ), (f w + f (-w)) := by
    refine setIntegral_mono_set hpair_int ?_ (Eventually.of_forall fun w hw => hsub hw)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact (hpair_pos w hw).le
  have hconst : ∫ _w in Icc (1 : ℝ) 2, (f w₀ + f (-w₀)) = f w₀ + f (-w₀) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc]
    norm_num
  linarith

/-! ## 3. Transverse Zero Perturbation `O(b^{-2})` and Quadratic Capacity Gain (Theorem 7(2)) -/

/-- **Theorem 7(2) (Transverse Zero Perturbation Rate `|a_b - a_*| = O(b^{-2})`):**
    If `H(a_*) = 0`, `H` is differentiable with `c_0 ≤ H'(a)` on `[a_* - δ, a_* + δ]` (`c_0 > 0`),
    and `|g_b(a) - H(a)| ≤ C / b^2` on `[a_* - δ, a_* + δ]` with `g_b(a_b) = 0`, then
    `|a_b - a_*| ≤ (C / c_0) / b^2`. -/
theorem transverse_zero_rate {H g_b : ℝ → ℝ} {a_star a_b δ c_0 C b : ℝ}
    (hc0 : 0 < c_0) (_hC : 0 ≤ C) (_hb : 0 < b)
    (hH_cont : ContinuousOn H (Icc (a_star - δ) (a_star + δ)))
    (hH_deriv : ∀ x ∈ Ioo (a_star - δ) (a_star + δ), HasDerivAt H (deriv H x) x ∧ c_0 ≤ deriv H x)
    (hH_zero : H a_star = 0)
    (hab_mem : a_b ∈ Icc (a_star - δ) (a_star + δ))
    (hgb_zero : g_b a_b = 0)
    (happrox : |g_b a_b - H a_b| ≤ C / b ^ 2) :
    |a_b - a_star| ≤ (C / c_0) / b ^ 2 := by
  have hH_ab : |H a_b| ≤ C / b ^ 2 := by
    rw [hgb_zero, zero_sub, abs_neg] at happrox; exact happrox
  -- By MVT, `|H a_b| = |H a_b - H a_star| ≥ c_0 * |a_b - a_star|`!
  have hmvt : c_0 * |a_b - a_star| ≤ |H a_b| := by
    rcases lt_trichotomy a_b a_star with hlt | rfl | hgt
    · have hsub : Icc a_b a_star ⊆ Icc (a_star - δ) (a_star + δ) :=
        Icc_subset_Icc hab_mem.1 (by linarith [hab_mem.1, hab_mem.2])
      obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope H hlt (hH_cont.mono hsub)
        (fun x hx => (hH_deriv x (Ioo_subset_Ioo hab_mem.1 (by linarith [hab_mem.1, hab_mem.2]) hx)).1.differentiableAt.differentiableWithinAt)
      have hc_ge : c_0 ≤ deriv H c :=
        (hH_deriv c (Ioo_subset_Ioo hab_mem.1 (by linarith [hab_mem.1, hab_mem.2]) hc)).2
      rw [hH_zero, zero_sub] at hceq
      have h1 : -H a_b = deriv H c * (a_star - a_b) := by
        rw [hceq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      have hpos : 0 < a_star - a_b := sub_pos.mpr hlt
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      have h2 : c_0 * (a_star - a_b) ≤ -H a_b := by nlinarith
      exact h2.trans (neg_le_abs (H a_b))
    · simp
    · have hsub : Icc a_star a_b ⊆ Icc (a_star - δ) (a_star + δ) :=
        Icc_subset_Icc (by linarith [hab_mem.1, hab_mem.2]) hab_mem.2
      obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope H hgt (hH_cont.mono hsub)
        (fun x hx => (hH_deriv x (Ioo_subset_Ioo (by linarith [hab_mem.1, hab_mem.2]) hab_mem.2 hx)).1.differentiableAt.differentiableWithinAt)
      have hc_ge : c_0 ≤ deriv H c :=
        (hH_deriv c (Ioo_subset_Ioo (by linarith [hab_mem.1, hab_mem.2]) hab_mem.2 hc)).2
      rw [hH_zero, sub_zero] at hceq
      have h1 : H a_b = deriv H c * (a_b - a_star) := by
        rw [hceq, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
      have hpos : 0 < a_b - a_star := sub_pos.mpr hgt
      rw [abs_of_pos hpos]
      have h2 : c_0 * (a_b - a_star) ≤ H a_b := by nlinarith
      exact h2.trans (le_abs_self (H a_b))
  have h1 : c_0 * |a_b - a_star| ≤ C / b ^ 2 := hmvt.trans hH_ab
  rw [div_div, mul_comm c_0 (b ^ 2), ← div_div, le_div_iff₀ hc0]
  linarith

/-- **Theorem 7(2) (Quadratic Capacity Gain Across `a_b`, Appendix D Step 3):**
    If `ΔC(a_b) = 0` and on `[a_b, a]` (`a_b ≤ a`) we have `HasDerivAt ΔC (ΔC' t) t` with
    `|ΔC' t - κ * (t - a_b)| ≤ M * (t - a_b)^2`, then
    `|ΔC a - (κ / 2) * (a - a_b)^2| ≤ (M / 3) * (a - a_b)^3`. -/
theorem bifurcation_quadratic_gain {ΔC ΔC' : ℝ → ℝ} {a_b a κ M : ℝ} (hab : a_b ≤ a)
    (h0 : ΔC a_b = 0)
    (hderiv : ∀ t ∈ uIcc a_b a, HasDerivAt ΔC (ΔC' t) t)
    (hcont : ContinuousOn ΔC' (uIcc a_b a))
    (hbound : ∀ t ∈ Icc a_b a, |ΔC' t - κ * (t - a_b)| ≤ M * (t - a_b) ^ 2) :
    |ΔC a - (κ / 2) * (a - a_b) ^ 2| ≤ (M / 3) * (a - a_b) ^ 3 := by
  have hftc : ΔC a - (κ / 2) * (a - a_b) ^ 2 = ∫ t in a_b..a, (ΔC' t - κ * (t - a_b)) := by
    have h1 : ∀ t ∈ uIcc a_b a,
        HasDerivAt (fun s : ℝ => ΔC s - (κ / 2) * (s - a_b) ^ 2) (ΔC' t - κ * (t - a_b)) t := by
      intro t ht
      have hd := (hderiv t ht).sub
        ((((hasDerivAt_id' t).sub_const a_b).pow 2).const_mul (κ / 2))
      convert hd using 1; ring
    have hcont_sub : ContinuousOn (fun t : ℝ => ΔC' t - κ * (t - a_b)) (uIcc a_b a) :=
      hcont.sub (by fun_prop : Continuous _).continuousOn
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hcont_sub.intervalIntegrable (μ := volume))
    rw [h0] at h
    simpa using h.symm
  rw [hftc]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t : ℝ => ΔC' t - κ * (t - a_b)) (g := fun t : ℝ => M * (t - a_b) ^ 2) hab
    (Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs]; exact hbound t ⟨ht.1.le, ht.2⟩)
    ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) a_b a)
  have hrhs : ∫ t in a_b..a, M * (t - a_b) ^ 2 = (M / 3) * (a - a_b) ^ 3 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun s => s ^ 2),
      sub_self, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
    ring
  rw [Real.norm_eq_abs, hrhs] at hnorm
  exact hnorm

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
