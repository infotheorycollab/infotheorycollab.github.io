import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Fixed

/-!
# Theorem 1: assembly
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Filter Topology Finset

/-- `s(u) = 1 - 2 (u-1)_+ / u²`. -/
noncomputable def sfun (u : ℝ) : ℝ := 1 - 2 * max (u - 1) 0 / u ^ 2

/-- `K = λ² / ((1-t)(λ-1))`. -/
noncomputable def Kc (t c : ℝ) : ℝ := lam t c ^ 2 / ((1 - t) * (lam t c - 1))

namespace Regime

variable {n w k : ℕ → ℕ} {t c : ℝ} (R : Regime n w k t c)
include R

lemma sfun_eq : sfun (xi t c) = min (S0 t c) 1 := by
  have hx := R.xi_pos
  unfold sfun S0
  rcases le_or_gt (xi t c) 1 with h | h
  · rw [max_eq_right (by linarith), min_eq_right]
    · ring
    · have : 2 * (xi t c - 1) / xi t c ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      linarith
  · rw [max_eq_left (by linarith), min_eq_left]
    have : 0 ≤ 2 * (xi t c - 1) / xi t c ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- All omitted signs of the candidate are eventually nonnegative. -/
theorem ev_signs (hI : InclusionExpansion) (hH : HahnExpansion) (hlam : lam t c < 2)
    (hξ : xi t c < 2) : ∀ᶠ m in atTop,
    (∀ s, s < k m → 0 ≤ aP (n m) (w m) (k m) (pstar (n m) (w m) (k m)) s) ∧
    (∀ j, k m < j → j ≤ w m →
      0 ≤ Bt (n m) (w m) (aP (n m) (w m) (k m) (pstar (n m) (w m) (k m))) j) := by
  obtain ⟨P, hP⟩ := R.unifI hξ
  obtain ⟨Lb, hLb⟩ := R.unifH hξ
  have hfI : ∀ᶠ m in atTop, ∀ p ∈ range P, p ≠ 1 →
      0 < PhiI (n m) (w m) (k m) (k m - 1 - p) := by
    rw [Filter.eventually_all_finset]
    intro p _
    by_cases hp : p = 1
    · exact Eventually.of_forall (fun m h => absurd hp h)
    · exact (R.fixedI hξ hlam hp).mono (fun m h _ => h)
  have hfH : ∀ᶠ m in atTop, ∀ l ∈ range Lb, 2 ≤ l →
      (l = 2 → ¬ zc (n m) (w m) (k m) ≤ bc (n m) (w m) (k m)) →
      0 < PhiH (n m) (w m) (k m) (k m + l) := by
    rw [Filter.eventually_all_finset]
    intro l _
    by_cases hl : 2 ≤ l
    · exact (R.fixedH hξ hl).mono (fun m h _ hc => h hc)
    · exact Eventually.of_forall (fun m h => absurd h hl)
  filter_upwards [R.std, R.ev_branchOK hξ, hP, hLb, hfI, hfH] with m hs hb hPm hLm hIm hHm
  refine ⟨fun s hsk => ?_, fun j hkj hjw => ?_⟩
  · have hpos : ∀ s', s' < k m → 0 < PhiI (n m) (w m) (k m) s' →
        0 ≤ aP (n m) (w m) (k m) (pstar (n m) (w m) (k m)) s' := by
      intro s' hs' h
      rw [entryI' hs hs']
      have h1 := ch_pos (a := w m) (b := s') (by have := hs.hkw; omega)
      have h2 := Rr_pos (n := n m) (w := w m) (k := k m) (r := s') (by have := hs.hn; omega)
        (by have := hs.hkw; omega) (by have := hs.hkw; omega)
      exact (mul_pos (mul_pos h1 h2) h).le
    by_cases hbig : P ≤ k m - 1 - s
    · exact hpos s hsk (hPm s hsk hbig)
    · by_cases h1 : k m - 1 - s = 1
      · have : s = k m - 2 := by omega
        rw [this]; exact sign_row1 hI hs hb
      · have := hIm (k m - 1 - s) (by simp; omega) h1
        rw [show k m - 1 - (k m - 1 - s) = s by omega] at this
        exact hpos s hsk this
  · have hpos : 0 < PhiH (n m) (w m) (k m) j →
        0 ≤ Bt (n m) (w m) (aP (n m) (w m) (k m) (pstar (n m) (w m) (k m))) j := by
      intro h
      rw [entryH' hI hH hs hkj hjw]
      have h1 := ch_pos (a := w m) (b := j) hjw
      have h2 := cc_diag_pos (n := n m) (w := w m) (j := j) hs.hn hjw
      exact (mul_pos (mul_pos h2 h1) h).le
    by_cases hbig : Lb ≤ j - k m
    · exact hpos (hLm j hkj hjw hbig)
    · obtain ⟨l, rfl⟩ : ∃ l, j = k m + l := ⟨j - k m, by omega⟩
      rw [Nat.add_sub_cancel_left] at hbig
      by_cases hl1 : l = 1
      · subst hl1; exact sign_row2 hI hH hs hb
      by_cases hl2 : l = 2
      · subst hl2
        by_cases hbr : zc (n m) (w m) (k m) ≤ bc (n m) (w m) (k m)
        · exact sign_row3_b1 hI hH hs hbr
        · exact hpos (hHm 2 (by simp; omega) le_rfl (fun _ => hbr))
      · exact hpos (hHm l (by simp; omega) (by omega) (fun h => absurd h hl2))

/-- **Theorem 1** (exact optimum and uniqueness, eventually). -/
theorem main (hI : InclusionExpansion) (hH : HahnExpansion) (hlam : lam t c < 2)
    (hξ : xi t c < 2) : ∀ᶠ m in atTop,
    Feasible (n m) (w m) (k m) (aP (n m) (w m) (k m) (pstar (n m) (w m) (k m))) ∧
    Bt (n m) (w m) (aP (n m) (w m) (k m) (pstar (n m) (w m) (k m))) 0 =
      Jb (n m) (w m) (k m) * xc (n m) (w m) (k m) ∧
    ∀ a, Feasible (n m) (w m) (k m) a →
      Bt (n m) (w m) a 0 ≤ Jb (n m) (w m) (k m) * xc (n m) (w m) (k m) ∧
      (Bt (n m) (w m) a 0 = Jb (n m) (w m) (k m) * xc (n m) (w m) (k m) →
        ∀ s, s ≤ w m → a s = aP (n m) (w m) (k m) (pstar (n m) (w m) (k m)) s) := by
  filter_upwards [R.std, R.ev_branchOK hξ, R.ev_signs hI hH hlam hξ] with m hs hb hsg
  exact finite_main hI hH hs hb hsg.1 hsg.2

/-- `x → s(ξ)` when `λ < 1`. -/
theorem x_lim_small (hξ : xi t c < 2) (hl : lam t c < 1) :
    Tendsto (fun m => xc (n m) (w m) (k m)) atTop (𝓝 (sfun (xi t c))) := by
  rw [R.sfun_eq]
  have hκ : (1 - t) * (lam t c - 1) / lam t c ^ 2 < 0 := by
    have := R.lam_pos
    apply div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [R.ht1]) (by linarith))
      (by positivity)
  have hmin : Tendsto (fun m => min (Sc (n m) (w m) (k m)) 1) atTop (𝓝 (min (S0 t c) 1)) :=
    R.S_lim.min tendsto_const_nhds
  have hz : z0 t c < min (S0 t c) 1 := by
    have := R.S0_sub_z0; have := R.xi_pos
    have h1 : 0 < (2 - xi t c) / xi t c ^ 2 := by apply div_pos <;> nlinarith
    have h2 : z0 t c < 1 := by unfold z0; have : 0 < 1 / xi t c := by positivity
                               linarith
    exact lt_min (by linarith) h2
  refine hmin.congr' ?_
  filter_upwards [R.Ak_lim.eventually (gt_mem_nhds hκ), R.w_pos,
    (hmin.sub R.z_lim).eventually (lt_mem_nhds (show 0 < min (S0 t c) 1 - z0 t c by linarith))]
    with m hA hw hgap
  have hA1 : Ac (n m) (w m) (k m) (k m) < 1 := by
    have : Ac (n m) (w m) (k m) (k m) < 0 := by
      have := (div_neg_iff.1 hA); rcases this with h | h
      · exact absurd h.2 (not_lt.2 hw.le)
      · exact h.1
    linarith
  have hP : Pc (n m) (w m) (k m) = 1 := by unfold Pc; rw [max_eq_left hA1.le]; norm_num
  have hb : bc (n m) (w m) (k m) = min (Sc (n m) (w m) (k m)) 1 := by
    unfold bc; rw [hP, min_comm]
  have hbr : zc (n m) (w m) (k m) ≤ bc (n m) (w m) (k m) := by rw [hb]; linarith
  rw [(branch1_xy hbr).1, hb]

/-- `y → 2 (z₀)_+` when `λ > 1`. -/
lemma y_lim_large (hξ : xi t c < 2) (hl : 1 < lam t c) :
    Tendsto (fun m => yc (n m) (w m) (k m)) atTop (𝓝 (2 * max (z0 t c) 0)) := by
  have hxi := R.xi_pos
  -- x → 0 since `x ≤ 1/A_k` on both branches
  have hx0 : Tendsto (fun m => xc (n m) (w m) (k m)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m => 1 / Ac (n m) (w m) (k m) (k m)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (R.Ak_atTop hl)
    apply squeeze_zero' _ _ hinv
    · filter_upwards [R.ev_branchOK hξ] with m hb; exact hb.x_nonneg
    · filter_upwards [R.ev_tight hξ hl, R.ev_branchOK hξ, R.std] with m ht hb hs
      obtain ⟨ht, hA1⟩ := ht
      rw [le_div_iff₀ (by linarith)]
      have := mul_nonneg (Ac_one_pos hs).le hb.y_nonneg
      linarith
  rcases lt_trichotomy (xi t c) 1 with h1 | h1 | h1
  · -- ξ < 1 : eventually the first branch
    have hz0 : z0 t c < 0 := by
      unfold z0; have : 1 < 1 / xi t c := by rw [lt_div_iff₀ hxi]; linarith
      linarith
    rw [max_eq_right hz0.le, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [R.z_lim.eventually (gt_mem_nhds hz0), R.ev_basic hξ, R.std] with m hz hbas hs
    obtain ⟨-, hS, -⟩ := hbas
    have hb0 : 0 ≤ bc (n m) (w m) (k m) := by
      unfold bc Pc
      apply le_min _ hS.le
      have : 0 < max 1 (Ac (n m) (w m) (k m) (k m)) := lt_of_lt_of_le one_pos (le_max_left _ _)
      positivity
    exact ((branch1_xy (by linarith : zc (n m) (w m) (k m) ≤ bc (n m) (w m) (k m))).2).symm
  · -- ξ = 1 : squeeze
    have hz0 : z0 t c = 0 := by unfold z0; rw [h1]; norm_num
    rw [hz0, max_self, mul_zero]
    have hup : Tendsto (fun m => max 0 (fc (n m) (w m) (k m) / Gc (n m) (w m) (k m) 1)) atTop
        (𝓝 0) := by
      have := (tendsto_const_nhds (x := (0 : ℝ))).max R.fG1_lim
      rwa [hz0, zero_mul, max_self] at this
    apply squeeze_zero' _ _ hup
    · filter_upwards [R.ev_branchOK hξ] with m hb; exact hb.y_nonneg
    · filter_upwards [R.ev_branchOK hξ, R.std] with m hb hs; exact y_upper hs hb
  · -- ξ > 1 : eventually the mixed branch
    have hz0 : 0 < z0 t c := by
      unfold z0; rw [sub_pos, div_lt_one hxi]; exact h1
    rw [max_eq_left hz0.le]
    have hlim := R.fG1_lim.sub (R.G_ratio_lim.mul hx0)
    rw [mul_zero, sub_zero, mul_comm] at hlim
    refine hlim.congr' ?_
    have hP0 : Tendsto (fun m => 1 / Ac (n m) (w m) (k m) (k m)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (R.Ak_atTop hl)
    filter_upwards [R.ev_tight hξ hl, R.z_lim.eventually (lt_mem_nhds (half_lt_self hz0)),
      hP0.eventually (gt_mem_nhds (half_pos hz0)), R.ev_branchOK hξ, R.std]
      with m ht hz hP hb hs
    obtain ⟨-, hA1⟩ := ht
    have hbP : bc (n m) (w m) (k m) ≤ 1 / Ac (n m) (w m) (k m) (k m) := by
      unfold bc Pc; rw [max_eq_right hA1]; exact min_le_left _ _
    have hbr : ¬ zc (n m) (w m) (k m) ≤ bc (n m) (w m) (k m) := by intro h; linarith
    have hG1 := Gc_pos hs (le_refl 1)
    have hy : yc (n m) (w m) (k m) =
        (fc (n m) (w m) (k m) - Gc (n m) (w m) (k m) (k m) * xc (n m) (w m) (k m)) /
          Gc (n m) (w m) (k m) 1 := by unfold yc; rw [if_neg hbr]
    rw [hy]; field_simp
    try ring

/-- `w x → K s(ξ)` when `λ > 1`. -/
theorem wx_lim_large (hξ : xi t c < 2) (hl : 1 < lam t c) :
    Tendsto (fun m => (w m : ℝ) * xc (n m) (w m) (k m)) atTop (𝓝 (Kc t c * sfun (xi t c))) := by
  have hxi := R.xi_pos
  have hlam := R.lam_pos
  have h1t : 0 < 1 - t := by linarith [R.ht1]
  have hκ : 0 < (1 - t) * (lam t c - 1) / lam t c ^ 2 :=
    div_pos (mul_pos h1t (by linarith)) (by positivity)
  have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub (R.A1_lim.mul (R.y_lim_large hξ hl))
  have h := hnum.div R.Ak_lim hκ.ne'
  have hval : (1 - 1 / xi t c * (2 * max (z0 t c) 0)) / ((1 - t) * (lam t c - 1) / lam t c ^ 2) =
      Kc t c * sfun (xi t c) := by
    have hxne : xi t c ≠ 0 := hxi.ne'
    have hlne : lam t c - 1 ≠ 0 := by linarith
    have h1tne : 1 - t ≠ 0 := h1t.ne'
    unfold Kc sfun z0
    rcases le_or_gt (xi t c) 1 with hx | hx
    · have hz : 1 - 1 / xi t c ≤ 0 := by
        have : 1 ≤ 1 / xi t c := by rw [le_div_iff₀ hxi]; linarith
        linarith
      rw [max_eq_right hz, max_eq_right (by linarith)]
      field_simp
      try ring
    · have hz : 0 ≤ 1 - 1 / xi t c := by
        have : 1 / xi t c < 1 := by rw [div_lt_one hxi]; exact hx
        linarith
      rw [max_eq_left hz, max_eq_left (by linarith)]
      field_simp
      try ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [R.ev_tight hξ hl, R.w_pos] with m ht hw
  obtain ⟨ht, hA1⟩ := ht
  try simp only [Pi.div_apply]
  rw [show (1 : ℝ) - Ac (n m) (w m) (k m) 1 * yc (n m) (w m) (k m) =
    Ac (n m) (w m) (k m) (k m) * xc (n m) (w m) (k m) by linarith]
  have : Ac (n m) (w m) (k m) (k m) ≠ 0 := by linarith
  have hwne : (w m : ℝ) ≠ 0 := hw.ne'
  field_simp
  try ring

end Regime

end InfoTheory.PaperProofs.JohnsonLpTransition
