import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Limits

/-!
# Branch selection and size of the candidate (Section III, "Size of the candidate")
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Filter Topology Finset

/-- `z_0 = 1 - 1/ξ`. -/
noncomputable def z0 (t c : ℝ) : ℝ := 1 - 1 / xi t c
/-- `S_0 = 1 - 2(ξ-1)/ξ²`. -/
noncomputable def S0 (t c : ℝ) : ℝ := 1 - 2 * (xi t c - 1) / xi t c ^ 2

lemma Gc_mono {n' w' k' : ℕ} (hs : Std n' w' k') {h h' : ℕ} (hle : h ≤ h') : Gc n' w' k' h ≤ Gc n' w' k' h' := by
  rcases eq_or_lt_of_le hle with he | hl
  · rw [he]
  · unfold Gc
    have hX := Xh_lt hs hl
    have hX0 := Xh_nonneg hs h
    have hQ := hs.Q_ge
    have hU := Uc_pos hs
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hU (show 0 < Qr n' k' by linarith)]

namespace Regime

variable {n w k : ℕ → ℕ} {t c : ℝ} (R : Regime n w k t c)
include R

lemma f_lim : Tendsto (fun m => fc (n m) (w m) (k m)) atTop (𝓝 (lam t c - (1 - t) / t)) :=
  R.U_lim.sub R.r1_lim

lemma z_lim : Tendsto (fun m => zc (n m) (w m) (k m)) atTop (𝓝 (z0 t c)) := by
  have h := R.f_lim.div R.Gk_lim R.lam_pos.ne'
  rw [show (lam t c - (1 - t) / t) / lam t c = z0 t c by
    unfold z0 lam xi; have := R.hc; have := R.ht0; have : 1 - t ≠ 0 := by linarith [R.ht1]
    field_simp; try ring] at h
  exact h

lemma S_lim : Tendsto (fun m => Sc (n m) (w m) (k m)) atTop (𝓝 (S0 t c)) := by
  have hl := R.lam_pos
  have h := ((R.r2_lim.sub (R.H_lim.mul R.r1_lim)).add R.V0_lim).div (R.V0_lim.sub R.Vk_lim)
    (by rw [sub_zero]; positivity)
  rw [show (((1 - t) / t) ^ 2 - lam t c * ((1 - t) / t) + lam t c ^ 2 / 2) /
      (lam t c ^ 2 / 2 - 0) = S0 t c by
    unfold S0 lam xi; have := R.hc; have := R.ht0; have : 1 - t ≠ 0 := by linarith [R.ht1]
    field_simp; try ring] at h
  exact h

lemma m_lim : Tendsto (fun m => mc (n m) (w m) (k m)) atTop (𝓝 ((1 / xi t c) / (lam t c / 2))) :=
  R.A1_lim.div R.G1_lim (by have := R.lam_pos; positivity)

lemma mf_lim : Tendsto (fun m => mc (n m) (w m) (k m) * fc (n m) (w m) (k m)) atTop
    (𝓝 (1 - S0 t c)) := by
  have h := R.m_lim.mul R.f_lim
  rw [show (1 / xi t c) / (lam t c / 2) * (lam t c - (1 - t) / t) = 1 - S0 t c by
    unfold S0 lam xi; have := R.hc; have := R.ht0; have : 1 - t ≠ 0 := by linarith [R.ht1]
    field_simp; try ring] at h
  exact h

lemma G1Gk_lim : Tendsto (fun m => Gc (n m) (w m) (k m) 1 / Gc (n m) (w m) (k m) (k m)) atTop
    (𝓝 (1 / 2)) := by
  have h := R.G1_lim.div R.Gk_lim R.lam_pos.ne'
  rw [show lam t c / 2 / lam t c = 1 / 2 by field_simp [R.lam_pos.ne']] at h
  exact h

lemma S0_pos : 0 < S0 t c := by
  have hx := R.xi_pos
  unfold S0
  have : 2 * (xi t c - 1) / xi t c ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg (xi t c - 1)]
  linarith

lemma S0_sub_z0 : S0 t c - z0 t c = (2 - xi t c) / xi t c ^ 2 := by
  unfold S0 z0; have := R.xi_pos; field_simp; ring

/-- Eventual branch facts for `ξ < 2`. -/
lemma ev_basic (hξ : xi t c < 2) : ∀ᶠ m in atTop,
    zc (n m) (w m) (k m) < Sc (n m) (w m) (k m) ∧ 0 < Sc (n m) (w m) (k m) ∧
    zc (n m) (w m) (k m) < 3 / 4 ∧ mc (n m) (w m) (k m) * fc (n m) (w m) (k m) < 1 ∧
    Gc (n m) (w m) (k m) (k m) * zc (n m) (w m) (k m) < Gc (n m) (w m) (k m) 1 ∧
    S0 t c / 2 < Sc (n m) (w m) (k m) ∧
    S0 t c / 2 < 1 - mc (n m) (w m) (k m) * fc (n m) (w m) (k m) := by
  have hx := R.xi_pos
  have hS0 := R.S0_pos
  have hgap : 0 < S0 t c - z0 t c := by rw [R.S0_sub_z0]; apply div_pos <;> nlinarith
  have hz0 : z0 t c < 1 / 2 := by
    unfold z0; rw [show (1 : ℝ) - 1 / xi t c < 1 / 2 ↔ 1 / 2 < 1 / xi t c by constructor <;> intro <;> linarith]
    rw [lt_div_iff₀ hx]; linarith
  have h1 : Tendsto (fun m => Sc (n m) (w m) (k m) - zc (n m) (w m) (k m)) atTop
      (𝓝 (S0 t c - z0 t c)) := R.S_lim.sub R.z_lim
  -- G_k z / G_1 → 2 z_0 < 1
  have h2 : Tendsto (fun m => Gc (n m) (w m) (k m) (k m) * zc (n m) (w m) (k m) -
      Gc (n m) (w m) (k m) 1) atTop (𝓝 (lam t c * z0 t c - lam t c / 2)) :=
    (R.Gk_lim.mul R.z_lim).sub R.G1_lim
  have hl := R.lam_pos
  filter_upwards [h1.eventually (lt_mem_nhds hgap), R.S_lim.eventually (lt_mem_nhds (half_lt_self hS0)),
    R.z_lim.eventually (gt_mem_nhds (show z0 t c < 3 / 4 by linarith)),
    R.mf_lim.eventually (gt_mem_nhds (show 1 - S0 t c < 1 - S0 t c / 2 by linarith)),
    h2.eventually (gt_mem_nhds (show lam t c * z0 t c - lam t c / 2 < 0 by nlinarith))]
    with m a1 a2 a3 a4 a5
  refine ⟨by linarith, by linarith, a3, by linarith, by linarith, a2, by linarith⟩

/-- On the mixed branch: `A_k > 1`, `b = 1/A_k`, `f > 0` and `A_k/G_k > 1/f > m`. -/
lemma ev_mixed (hξ : xi t c < 2) : ∀ᶠ m in atTop,
    bc (n m) (w m) (k m) < zc (n m) (w m) (k m) →
      1 < Ac (n m) (w m) (k m) (k m) ∧ bc (n m) (w m) (k m) = 1 / Ac (n m) (w m) (k m) (k m) ∧
      0 < fc (n m) (w m) (k m) ∧
      Gc (n m) (w m) (k m) (k m) < Ac (n m) (w m) (k m) (k m) * fc (n m) (w m) (k m) ∧
      mc (n m) (w m) (k m) < Ac (n m) (w m) (k m) (k m) / Gc (n m) (w m) (k m) (k m) := by
  filter_upwards [R.ev_basic hξ, R.std] with m hb hs hbz
  obtain ⟨hzS, hS, hz34, hmf, -, -, -⟩ := hb
  set N := n m; set W := w m; set K := k m
  have hbP : bc N W K = Pc N W K := by
    unfold bc
    rcases le_total (Pc N W K) (Sc N W K) with h | h
    · exact min_eq_left h
    · exfalso; unfold bc at hbz; rw [min_eq_right h] at hbz; linarith
  have hA : 1 < Ac N W K K := by
    by_contra hA; push_neg at hA
    have : Pc N W K = 1 := by unfold Pc; rw [max_eq_left hA]; norm_num
    rw [hbP, this] at hbz; linarith
  have hP : Pc N W K = 1 / Ac N W K K := by unfold Pc; rw [max_eq_right hA.le]
  have hGk := Gc_pos hs (show 1 ≤ K by have := hs.hk; omega)
  have hzpos : 0 < zc N W K := by
    rw [hbP, hP] at hbz; have : 0 < 1 / Ac N W K K := by positivity
    linarith
  have hf : 0 < fc N W K := by
    unfold zc at hzpos; exact (div_pos_iff_of_pos_right hGk).1 hzpos
  have hGA : Gc N W K K < Ac N W K K * fc N W K := by
    rw [hbP, hP] at hbz; unfold zc at hbz
    rw [div_lt_div_iff₀ (by linarith) hGk] at hbz; linarith
  refine ⟨hA, hbP.trans hP, hf, hGA, ?_⟩
  have hm1 : mc N W K * fc N W K < 1 := hmf
  have : mc N W K < 1 / fc N W K := by rw [lt_div_iff₀ hf]; exact hm1
  have : 1 / fc N W K < Ac N W K K / Gc N W K K := by
    rw [div_lt_div_iff₀ hf hGk]; linarith
  linarith

/-- The branch hypotheses of the finite theorem hold eventually. -/
lemma ev_branchOK (hξ : xi t c < 2) : ∀ᶠ m in atTop, BranchOK (n m) (w m) (k m) := by
  filter_upwards [R.ev_basic hξ, R.ev_mixed hξ, R.std] with m hb hmix hs
  obtain ⟨hzS, hS, hz34, hmf, hGz, -, -⟩ := hb
  set N := n m; set W := w m; set K := k m
  have hk1 : 1 ≤ K := by have := hs.hk; omega
  have hG1 := Gc_pos hs (show 1 ≤ 1 by norm_num)
  have hGk := Gc_pos hs hk1
  have hPpos : 0 < Pc N W K := by unfold Pc; have : (0 : ℝ) < max 1 (Ac N W K K) := by
                                    exact lt_of_lt_of_le one_pos (le_max_left _ _)
                                  positivity
  have hPle : Pc N W K ≤ 1 := by
    unfold Pc; rw [div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]; exact le_max_left _ _
  by_cases hbr : zc N W K ≤ bc N W K
  · have hx : xc N W K = bc N W K := by unfold xc; rw [if_pos hbr]
    have hy : yc N W K = 0 := by unfold yc; rw [if_pos hbr]
    have hb0 : 0 ≤ bc N W K := le_min hPpos.le hS.le
    have hb1 : bc N W K ≤ 1 := (min_le_left _ _).trans hPle
    refine ⟨by rw [hx]; exact hb0, by rw [hy], by rw [hx, hy]; linarith, fun h => absurd hbr (not_le.2 h)⟩
  · push_neg at hbr
    obtain ⟨hA, hbA, hf, hGA, hmA⟩ := hmix hbr
    have hx : xc N W K = (1 - mc N W K * fc N W K) / (Ac N W K K - mc N W K * Gc N W K K) := by
      unfold xc; rw [if_neg (not_le.2 hbr)]
    have hy : yc N W K = (fc N W K - Gc N W K K * xc N W K) / Gc N W K 1 := by
      unfold yc; rw [if_neg (not_le.2 hbr)]
    have hden : 0 < Ac N W K K - mc N W K * Gc N W K K := by
      rw [lt_div_iff₀ hGk] at hmA; linarith
    have hxpos : 0 < xc N W K := by rw [hx]; apply div_pos <;> linarith
    have hxA : xc N W K < 1 / Ac N W K K := by
      rw [hx, div_lt_div_iff₀ hden (by linarith)]
      have hm : 0 < mc N W K := div_pos (Ac_one_pos hs) hG1
      nlinarith
    have hxz : xc N W K < zc N W K := by rw [← hbA] at hxA; linarith
    have hypos : 0 < yc N W K := by
      rw [hy]; apply div_pos _ hG1
      unfold zc at hxz; rw [lt_div_iff₀ hGk] at hxz; linarith
    have hGle : Gc N W K 1 ≤ Gc N W K K := Gc_mono hs hk1
    refine ⟨hxpos.le, hypos.le, ?_, fun _ => hmA⟩
    -- x + y ≤ f/G_1 = z G_k/G_1 < 1
    have hkey : yc N W K * Gc N W K 1 = fc N W K - Gc N W K K * xc N W K := by
      rw [hy]; field_simp
    have : xc N W K + yc N W K ≤ fc N W K / Gc N W K 1 := by
      rw [le_div_iff₀ hG1]
      nlinarith [mul_le_mul_of_nonneg_left hGle hxpos.le]
    have hf1 : fc N W K / Gc N W K 1 < 1 := by
      rw [div_lt_one hG1]; unfold zc at hGz; rw [mul_div_cancel₀ _ hGk.ne'] at hGz; exact hGz
    linarith

end Regime

end InfoTheory.PaperProofs.JohnsonLpTransition
