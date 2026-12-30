import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Finite

/-!
# Limits of the finite coefficients on the quadratic scale (eq. (limits))
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Filter Topology Finset

/-- The quadratic packing scale: `w → ∞`, `k/w → t ∈ (0,1)`, `n/w² → c > 0`. -/
structure Regime (n w k : ℕ → ℕ) (t c : ℝ) : Prop where
  ht0 : 0 < t
  ht1 : t < 1
  hc : 0 < c
  hw : Tendsto (fun m => (w m : ℝ)) atTop atTop
  hk : Tendsto (fun m => (k m : ℝ) / w m) atTop (𝓝 t)
  hn : Tendsto (fun m => (n m : ℝ) / (w m : ℝ) ^ 2) atTop (𝓝 c)

/-- `λ = (1-t)^2/c`. -/
noncomputable def lam (t c : ℝ) : ℝ := (1 - t) ^ 2 / c
/-- `ξ = t(1-t)/c`. -/
noncomputable def xi (t c : ℝ) : ℝ := t * (1 - t) / c

lemma ch_succ_ratio (w k : ℕ) (hk : k < w) : ch w (k + 1) = ch w k * ((w : ℝ) - k) / ((k : ℝ) + 1) := by
  have hc := Nat.choose_succ_right_eq w k
  have hc' : ch w (k + 1) * ((k : ℝ) + 1) = ch w k * ((w : ℝ) - k) := by
    unfold ch
    have : ((w - k : ℕ) : ℝ) = (w : ℝ) - k := by rw [Nat.cast_sub hk.le]
    rw [← this]; exact_mod_cast hc
  rw [eq_div_iff (by positivity)]; exact hc'

namespace Regime

variable {n w k : ℕ → ℕ} {t c : ℝ} (R : Regime n w k t c)
include R

lemma w_pos : ∀ᶠ m in atTop, (0 : ℝ) < w m := R.hw.eventually (eventually_gt_atTop 0)

lemma inv_w : Tendsto (fun m => 1 / (w m : ℝ)) atTop (𝓝 0) := by
  have := tendsto_inv_atTop_zero.comp R.hw
  simpa [one_div, Function.comp_def] using this

lemma lam_pos : 0 < lam t c := by
  unfold lam; have := R.hc; have : 0 < 1 - t := by linarith [R.ht1]
  positivity

lemma xi_pos : 0 < xi t c := by
  unfold xi; have := R.hc; have := R.ht0; have : 0 < 1 - t := by linarith [R.ht1]
  positivity

/-- normalized basics -/
lemma d_lim : Tendsto (fun m => Dr (w m) (k m) / w m) atTop (𝓝 (1 - t)) := by
  have h : Tendsto (fun m => 1 - (k m : ℝ) / w m + 1 / (w m : ℝ)) atTop (𝓝 (1 - t + 0)) :=
    (tendsto_const_nhds.sub R.hk).add R.inv_w
  rw [add_zero] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos] with m hm
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  unfold Dr; field_simp

lemma q_lim : Tendsto (fun m => Qr (n m) (k m) / (w m : ℝ) ^ 2) atTop (𝓝 c) := by
  have h : Tendsto (fun m => (n m : ℝ) / (w m : ℝ) ^ 2 - 2 * ((k m : ℝ) / w m) * (1 / (w m : ℝ)))
      atTop (𝓝 (c - 2 * t * 0)) := R.hn.sub ((tendsto_const_nhds.mul R.hk).mul R.inv_w)
  rw [mul_zero, sub_zero] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos] with m hm
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  unfold Qr; field_simp

/-- eventually the standing assumptions hold -/
lemma std : ∀ᶠ m in atTop, Std (n m) (w m) (k m) := by
  have hk' : ∀ᶠ m in atTop, t / 2 < (k m : ℝ) / w m := R.hk.eventually (lt_mem_nhds (by linarith [R.ht0]))
  have hk'' : ∀ᶠ m in atTop, (k m : ℝ) / w m < (1 + t) / 2 :=
    R.hk.eventually (gt_mem_nhds (by linarith [R.ht1]))
  have hn' : ∀ᶠ m in atTop, c / 2 < (n m : ℝ) / (w m : ℝ) ^ 2 :=
    R.hn.eventually (lt_mem_nhds (by linarith [R.hc]))
  have hwl : ∀ᶠ m in atTop, 4 / t + 4 / (1 - t) + 4 / c + 4 ≤ (w m : ℝ) :=
    R.hw.eventually (eventually_ge_atTop _)
  filter_upwards [hk', hk'', hn', hwl, R.w_pos] with m h1 h2 h3 h4 h5
  have ht0 := R.ht0; have ht1 := R.ht1; have hc := R.hc
  have h1' : t / 2 * w m < k m := by rwa [lt_div_iff₀ h5] at h1
  have h2' : (k m : ℝ) < (1 + t) / 2 * w m := by rwa [div_lt_iff₀ h5] at h2
  have h3' : c / 2 * (w m : ℝ) ^ 2 < n m := by rwa [lt_div_iff₀ (by positivity)] at h3
  have a1 : 4 / t ≤ (w m : ℝ) := by
    have : 0 ≤ 4 / (1 - t) := by apply div_nonneg <;> linarith
    have : 0 ≤ 4 / c := by positivity
    linarith
  have a2 : 4 / (1 - t) ≤ (w m : ℝ) := by
    have : 0 ≤ 4 / t := by positivity
    have : 0 ≤ 4 / c := by positivity
    linarith
  have a3 : 4 / c ≤ (w m : ℝ) := by
    have : 0 ≤ 4 / t := by positivity
    have : 0 ≤ 4 / (1 - t) := by apply div_nonneg <;> linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- 2w ≤ n
    have : (2 : ℝ) * w m ≤ n m := by
      have : c / 2 * (w m : ℝ) ^ 2 ≥ 2 * w m := by
        rw [div_le_iff₀ hc] at a3
        nlinarith
      linarith
    exact_mod_cast this
  · have : (2 : ℝ) ≤ k m := by
      rw [div_le_iff₀ ht0] at a1
      nlinarith
    exact_mod_cast this
  · have : ((k m : ℝ) + 2) ≤ w m := by
      have : 4 ≤ (1 - t) * w m := by rw [div_le_iff₀ (by linarith)] at a2; linarith
      nlinarith
    exact_mod_cast this

lemma kappa_lim : Tendsto (fun m => (k m : ℝ) / w m) atTop (𝓝 t) := R.hk

/-- `U → λ`. -/
lemma U_lim : Tendsto (fun m => Uc (n m) (w m) (k m)) atTop (𝓝 (lam t c)) := by
  have h := ((R.d_lim.sub R.inv_w).pow 2).div R.q_lim R.hc.ne'
  rw [sub_zero] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have hQ := hs.Q_ge
  unfold Uc; field_simp
  try ring

lemma H_lim : Tendsto (fun m => Hc (n m) (w m) (k m)) atTop (𝓝 (lam t c)) := by
  have h := ((R.d_lim.sub (R.inv_w.const_mul 2)).pow 2).div
    (R.q_lim.sub ((R.inv_w.pow 2).const_mul 2)) (by simpa using R.hc.ne')
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have hQ := hs.Q_ge
  have : Qr (n m) (k m) - 2 ≠ 0 := by linarith
  unfold Hc; field_simp
  try ring

/-- `X_k / w^3 → t c`. -/
lemma Xk_lim : Tendsto (fun m => Xh (n m) (k m) (k m) / (w m : ℝ) ^ 3) atTop (𝓝 (t * c)) := by
  have h := R.hk.mul (R.q_lim.add ((R.hk.mul R.inv_w).add (R.inv_w.pow 2)))
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos] with m hm
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  unfold Xh; field_simp
  try ring

lemma Gk_lim : Tendsto (fun m => Gc (n m) (w m) (k m) (k m)) atTop (𝓝 (lam t c)) := by
  have htc : 0 < t * c := mul_pos R.ht0 R.hc
  have h := (R.U_lim.mul R.Xk_lim).div ((R.q_lim.mul R.inv_w).add R.Xk_lim)
    (by rw [mul_zero, zero_add]; exact htc.ne')
  rw [mul_zero, zero_add, mul_div_assoc, div_self htc.ne', mul_one] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have hX := Xh_nonneg hs (k m)
  have hQ := hs.Q_ge
  have : Qr (n m) (k m) + Xh (n m) (k m) (k m) ≠ 0 := by linarith
  unfold Gc; field_simp
  try ring

lemma G1_lim : Tendsto (fun m => Gc (n m) (w m) (k m) 1) atTop (𝓝 (lam t c / 2)) := by
  have h := (R.U_lim.mul (R.q_lim.add ((R.inv_w.pow 2).const_mul 2))).div
    ((R.q_lim.const_mul 2).add ((R.inv_w.pow 2).const_mul 2)) (by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      exact (mul_pos two_pos R.hc).ne')
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  rw [show lam t c * c / (2 * c) = lam t c / 2 by field_simp [R.hc.ne']] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have hQ := hs.Q_ge
  have : Qr (n m) (k m) + Xh (n m) (k m) 1 ≠ 0 := by rw [Xh_one]; linarith
  unfold Gc; rw [Xh_one]; field_simp; try ring

lemma A1_lim : Tendsto (fun m => Ac (n m) (w m) (k m) 1) atTop (𝓝 (1 / xi t c)) := by
  have h1t : (1 - t) ≠ 0 := by linarith [R.ht1]
  have h := ((R.d_lim.add R.inv_w).mul (R.q_lim.add ((R.inv_w.pow 2).const_mul 2))).div
    ((R.d_lim.pow 2).mul R.hk) (by
      exact mul_ne_zero (pow_ne_zero _ h1t) R.ht0.ne')
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  rw [show (1 - t) * c / ((1 - t) ^ 2 * t) = 1 / xi t c by
    unfold xi; field_simp [R.hc.ne', R.ht0.ne']] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have hD := hs.D_ge; have hk := hs.k_ge; have hQ := hs.Q_ge
  unfold Ac; rw [Xh_one]
  have : 1 - (Qr (n m) (k m) + 2 - Qr (n m) (k m) - 2) /
      (((k m : ℝ) - 1) * (Dr (w m) (k m) + 1) ^ 2) = 1 := by ring
  rw [this, mul_one]
  field_simp
  try ring

/-- `A_k / w → (1-t)(λ-1)/λ²`. -/
lemma Ak_lim : Tendsto (fun m => Ac (n m) (w m) (k m) (k m) / w m) atTop
    (𝓝 ((1 - t) * (lam t c - 1) / lam t c ^ 2)) := by
  have h1t : (1 - t) ≠ 0 := by linarith [R.ht1]
  have hd1 := R.d_lim.add R.inv_w
  rw [add_zero] at hd1
  have hpre := (hd1.mul (R.q_lim.add ((R.hk.mul R.inv_w).add (R.inv_w.pow 2)))).div
    (R.d_lim.pow 2) (pow_ne_zero _ h1t)
  have hbr := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((R.q_lim.add ((R.hk.mul R.inv_w).add ((R.inv_w.pow 2).const_mul 2))).div (hd1.pow 2)
      (pow_ne_zero _ h1t))
  have h := hpre.mul hbr
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  rw [show (1 - t) * c / (1 - t) ^ 2 * (1 - c / (1 - t) ^ 2) =
      (1 - t) * (lam t c - 1) / lam t c ^ 2 by
    unfold lam; field_simp [R.hc.ne']; try ring] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have hD := hs.D_ge; have hk := hs.k_ge; have hQ := hs.Q_ge
  have hk1 : (k m : ℝ) - 1 ≠ 0 := by linarith
  unfold Ac Xh
  field_simp
  try ring

lemma r1_lim : Tendsto (fun m => r1 (w m) (k m)) atTop (𝓝 ((1 - t) / t)) := by
  have h := (R.d_lim.sub R.inv_w).div (R.hk.add R.inv_w) (by rw [add_zero]; exact R.ht0.ne')
  rw [sub_zero, add_zero] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have hk := hs.k_ge
  unfold r1
  rw [ch_succ_ratio _ _ (by have := hs.hkw; omega)]
  have := ch_pos (a := w m) (b := k m) (by have := hs.hkw; omega)
  unfold Dr; field_simp; try ring

lemma r2_lim : Tendsto (fun m => r2 (w m) (k m)) atTop (𝓝 (((1 - t) / t) ^ 2)) := by
  have h := R.r1_lim.mul ((R.d_lim.sub (R.inv_w.const_mul 2)).div (R.hk.add (R.inv_w.const_mul 2))
    (by rw [mul_zero, add_zero]; exact R.ht0.ne'))
  rw [mul_zero, sub_zero, add_zero, ← pow_two] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have hk := hs.k_ge
  unfold r1 r2
  rw [show k m + 2 = (k m + 1) + 1 by ring, ch_succ_ratio (w m) (k m + 1) (by have := hs.hkw; omega),
    ch_succ_ratio (w m) (k m) (by have := hs.hkw; omega)]
  have := ch_pos (a := w m) (b := k m) (by have := hs.hkw; omega)
  unfold Dr; push_cast; field_simp; try ring

lemma V0_lim : Tendsto (fun m => Vc (n m) (w m) (k m) 0) atTop (𝓝 (lam t c ^ 2 / 2)) := by
  have h := (R.H_lim.mul ((R.d_lim.sub R.inv_w).pow 2)).div
    ((R.q_lim.sub (R.inv_w.pow 2)).const_mul 2) (by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      exact (mul_pos two_pos R.hc).ne')
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
  rw [show lam t c * (1 - t) ^ 2 / (2 * c) = lam t c ^ 2 / 2 by
    unfold lam; field_simp [R.hc.ne']] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have hQ := hs.Q_ge
  unfold Vc; rw [Xh_zero, zero_add]
  have : Qr (n m) (k m) - 1 ≠ 0 := by linarith
  have e : Qr (n m) (k m) / (w m : ℝ) ^ 2 - (1 / (w m : ℝ)) ^ 2 = (Qr (n m) (k m) - 1) / (w m : ℝ) ^ 2 := by
    field_simp
  rw [e]; field_simp; try ring

lemma V1_lim : Tendsto (fun m => Vc (n m) (w m) (k m) 1) atTop (𝓝 (lam t c ^ 2 / 3)) := by
  have h := (R.H_lim.mul ((R.d_lim.sub R.inv_w).pow 2)).div (R.q_lim.const_mul 3) (by
      exact (mul_pos three_pos R.hc).ne')
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
  rw [show lam t c * (1 - t) ^ 2 / (3 * c) = lam t c ^ 2 / 3 by
    unfold lam; field_simp [R.hc.ne']] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have hQ := hs.Q_ge
  unfold Vc; rw [Xh_one, show Qr (n m) (k m) + 2 + 2 * (Qr (n m) (k m) - 1) = 3 * Qr (n m) (k m) by ring]
  have : Qr (n m) (k m) ≠ 0 := by linarith
  field_simp; try ring

lemma Vk_lim : Tendsto (fun m => Vc (n m) (w m) (k m) (k m)) atTop (𝓝 0) := by
  have htc : 0 < t * c := mul_pos R.ht0 R.hc
  have h := ((R.H_lim.mul ((R.d_lim.sub R.inv_w).pow 2)).mul R.inv_w).div
    (R.Xk_lim.add (((R.q_lim.sub (R.inv_w.pow 2)).const_mul 2).mul R.inv_w)) (by
      simp only [mul_zero, add_zero]; exact htc.ne')
  simp only [mul_zero, zero_div] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have hQ := hs.Q_ge
  have hX := Xh_nonneg hs (k m)
  have : Xh (n m) (k m) (k m) + 2 * (Qr (n m) (k m) - 1) ≠ 0 := by linarith
  unfold Vc
  field_simp
  try ring

/-- `L = (Q+2)/(D k) → 1/ξ`. -/
lemma L_lim : Tendsto (fun m => (Qr (n m) (k m) + 2) / (Dr (w m) (k m) * k m)) atTop
    (𝓝 (1 / xi t c)) := by
  have h1t : (1 - t) ≠ 0 := by linarith [R.ht1]
  have h := (R.q_lim.add ((R.inv_w.pow 2).const_mul 2)).div (R.d_lim.mul R.hk)
    (mul_ne_zero h1t R.ht0.ne')
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  rw [show c / ((1 - t) * t) = 1 / xi t c by unfold xi; field_simp [R.hc.ne']] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std] with m hm hs
  try simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have hD := hs.D_ge; have hk := hs.k_ge
  field_simp
  try ring

end Regime

end InfoTheory.PaperProofs.JohnsonLpTransition
