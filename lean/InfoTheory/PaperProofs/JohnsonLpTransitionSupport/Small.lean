import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Entries

/-!
# Finite sign facts: the three retained rows and the size of the candidate
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

section
variable {n w k : ℕ}

lemma sum_pstar (hs : Std n w k) (c : ℕ → ℝ) :
    ∑ h ∈ range (k + 1), c h * pstar n w k h =
      c 0 * (1 - xc n w k - yc n w k) + c 1 * yc n w k + c k * xc n w k := by
  have hk := hs.hk
  have hterm : ∀ h ∈ range (k + 1), c h * pstar n w k h =
      ((if h = 0 then c 0 * (1 - xc n w k - yc n w k) else 0) +
        (if h = 1 then c 1 * yc n w k else 0)) + (if h = k then c k * xc n w k else 0) := by
    intro h _
    unfold pstar
    by_cases hk' : h = k
    · subst hk'; rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl]; ring
    by_cases h1 : h = 1
    · subst h1; rw [if_neg hk', if_pos rfl, if_neg (by omega), if_pos rfl, if_neg hk']; ring
    by_cases h0 : h = 0
    · subst h0; rw [if_neg hk', if_neg (by omega), if_pos rfl, if_pos rfl, if_neg (by omega),
        if_neg hk']; ring
    rw [if_neg hk', if_neg h1, if_neg h0, if_neg h0, if_neg h1, if_neg hk']; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (range (k + 1)) 0, Finset.sum_ite_eq' (range (k + 1)) 1,
    Finset.sum_ite_eq' (range (k + 1)) k]
  simp only [mem_range]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]

/-- On the mixed branch both retained rows are tight. -/
lemma tight_mixed (hs : Std n w k) (hbr : ¬ zc n w k ≤ bc n w k)
    (hmix : mc n w k < Ac n w k k / Gc n w k k) :
    Ac n w k k * xc n w k + Ac n w k 1 * yc n w k = 1 ∧
      Gc n w k k * xc n w k + Gc n w k 1 * yc n w k = fc n w k := by
  have hk1 : 1 ≤ k := by have := hs.hk; omega
  have hG1 := Gc_pos hs (le_refl 1)
  have hGk := Gc_pos hs hk1
  have hden : 0 < Ac n w k k - mc n w k * Gc n w k k := by
    rw [lt_div_iff₀ hGk] at hmix; linarith
  have hx : xc n w k * (Ac n w k k - mc n w k * Gc n w k k) = 1 - mc n w k * fc n w k := by
    unfold xc; rw [if_neg hbr]; field_simp
  have hy : Gc n w k 1 * yc n w k = fc n w k - Gc n w k k * xc n w k := by
    have : yc n w k = (fc n w k - Gc n w k k * xc n w k) / Gc n w k 1 := by
      unfold yc; rw [if_neg hbr]
    rw [this]; field_simp
  have hm : mc n w k * Gc n w k 1 = Ac n w k 1 := by unfold mc; field_simp
  refine ⟨?_, by linarith⟩
  have : Ac n w k 1 * yc n w k = mc n w k * (fc n w k - Gc n w k k * xc n w k) := by
    rw [← hy, ← hm]; ring
  rw [this]; linarith

lemma branch1_xy (hbr : zc n w k ≤ bc n w k) : xc n w k = bc n w k ∧ yc n w k = 0 := by
  unfold xc yc; rw [if_pos hbr, if_pos hbr]; exact ⟨rfl, rfl⟩

/-- `p = 1`: the first row. -/
lemma sign_row1 (hI : InclusionExpansion) (hs : Std n w k) (hb : BranchOK n w k) :
    0 ≤ aP n w k (pstar n w k) (k - 2) := by
  rw [row1 hI hs (pstar_sum hs), sum_pstar hs, Ac_zero]
  have hD := hs.D_ge
  have hC := ch_pos (a := w) (b := k - 2) (by have := hs.hkw; omega)
  apply mul_nonneg (by positivity)
  by_cases hbr : zc n w k ≤ bc n w k
  · obtain ⟨hx, hy⟩ := branch1_xy hbr
    rw [hy]
    have hxP : xc n w k ≤ Pc n w k := hx ▸ min_le_left _ _
    have hM : 0 < max 1 (Ac n w k k) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1 : xc n w k * max 1 (Ac n w k k) ≤ 1 := by
      unfold Pc at hxP; rw [le_div_iff₀ hM] at hxP; linarith
    have h2 : Ac n w k k * xc n w k ≤ max 1 (Ac n w k k) * xc n w k :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hb.x_nonneg
    nlinarith
  · have := (tight_mixed hs hbr (hb.mixed (lt_of_not_ge hbr))).1
    nlinarith

/-- `l = 1`: the second row. -/
lemma sign_row2 (hI : InclusionExpansion) (hH : HahnExpansion) (hs : Std n w k)
    (hb : BranchOK n w k) : 0 ≤ Bt n w (aP n w k (pstar n w k)) (k + 1) := by
  rw [row2 hI hH hs (pstar_sum hs), sum_pstar hs, Gc_zero]
  have hC := ch_pos (a := w) (b := k) (by have := hs.hkw; omega)
  have hcc := cc_diag_pos (n := n) (w := w) (j := k + 1) hs.hn (by have := hs.hkw; omega)
  apply mul_nonneg (by positivity)
  have hk1 : 1 ≤ k := by have := hs.hk; omega
  have hGk := Gc_pos hs hk1
  by_cases hbr : zc n w k ≤ bc n w k
  · obtain ⟨hx, hy⟩ := branch1_xy hbr
    rw [hy]
    have : zc n w k ≤ xc n w k := hx ▸ hbr
    unfold zc at this; rw [div_le_iff₀ hGk] at this
    nlinarith
  · have := (tight_mixed hs hbr (hb.mixed (lt_of_not_ge hbr))).2
    nlinarith

/-- `l = 2` on the first branch: the third row. -/
lemma sign_row3_b1 (hI : InclusionExpansion) (hH : HahnExpansion) (hs : Std n w k)
    (hbr : zc n w k ≤ bc n w k) : 0 ≤ Bt n w (aP n w k (pstar n w k)) (k + 2) := by
  rw [row3 hI hH hs (pstar_sum hs), sum_pstar hs]
  have hC := ch_pos (a := w) (b := k) (by have := hs.hkw; omega)
  have hcc := cc_diag_pos (n := n) (w := w) (j := k + 2) hs.hn hs.hkw
  apply mul_nonneg (by positivity)
  obtain ⟨hx, hy⟩ := branch1_xy hbr
  rw [hy]
  have hV := Vc_lt hs (h := 0) (h' := k) (by have := hs.hk; omega)
  have hxS : xc n w k ≤ Sc n w k := hx ▸ min_le_right _ _
  unfold Sc at hxS
  rw [le_div_iff₀ (by linarith)] at hxS
  nlinarith

/-- Size of the candidate: `x ≥ σ / max(1, A_k)`. -/
lemma x_lower (hs : Std n w k) (hb : BranchOK n w k) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hS : σ ≤ Sc n w k) (hmf : σ ≤ 1 - mc n w k * fc n w k) :
    σ / max 1 (Ac n w k k) ≤ xc n w k := by
  have hM : 0 < max 1 (Ac n w k k) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM1 : 1 ≤ max 1 (Ac n w k k) := le_max_left _ _
  by_cases hbr : zc n w k ≤ bc n w k
  · obtain ⟨hx, -⟩ := branch1_xy hbr
    rw [hx]; unfold bc Pc
    apply le_min
    · exact div_le_div_of_nonneg_right hσ1 hM.le
    · calc σ / max 1 (Ac n w k k) ≤ σ := div_le_self hσ0.le hM1
        _ ≤ Sc n w k := hS
  · have hmix := hb.mixed (lt_of_not_ge hbr)
    have hk1 : 1 ≤ k := by have := hs.hk; omega
    have hGk := Gc_pos hs hk1
    have hG1 := Gc_pos hs (le_refl 1)
    have hden : 0 < Ac n w k k - mc n w k * Gc n w k k := by
      rw [lt_div_iff₀ hGk] at hmix; linarith
    have hm : 0 < mc n w k := div_pos (Ac_one_pos hs) hG1
    have hx : xc n w k = (1 - mc n w k * fc n w k) / (Ac n w k k - mc n w k * Gc n w k k) := by
      unfold xc; rw [if_neg hbr]
    rw [hx]
    have hle : Ac n w k k - mc n w k * Gc n w k k ≤ max 1 (Ac n w k k) := by
      have := le_max_right 1 (Ac n w k k); nlinarith
    calc σ / max 1 (Ac n w k k) ≤ σ / (Ac n w k k - mc n w k * Gc n w k k) :=
          div_le_div_of_nonneg_left hσ0.le hden hle
      _ ≤ _ := div_le_div_of_nonneg_right hmf hden.le

/-- `y ≤ max(0, f/G_1)` in both branches. -/
lemma y_upper (hs : Std n w k) (hb : BranchOK n w k) :
    yc n w k ≤ max 0 (fc n w k / Gc n w k 1) := by
  by_cases hbr : zc n w k ≤ bc n w k
  · rw [(branch1_xy hbr).2]; exact le_max_left _ _
  · have hk1 : 1 ≤ k := by have := hs.hk; omega
    have hGk := Gc_pos hs hk1
    have hG1 := Gc_pos hs (le_refl 1)
    have hy : yc n w k = (fc n w k - Gc n w k k * xc n w k) / Gc n w k 1 := by
      unfold yc; rw [if_neg hbr]
    rw [hy]
    refine le_trans ?_ (le_max_right _ _)
    apply div_le_div_of_nonneg_right _ hG1.le
    nlinarith [hb.x_nonneg]

end

end InfoTheory.PaperProofs.JohnsonLpTransition
