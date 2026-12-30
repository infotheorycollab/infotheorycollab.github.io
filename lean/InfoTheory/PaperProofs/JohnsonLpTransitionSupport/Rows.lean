import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Param
import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Coeffs

/-!
# The three retained inequalities (rows) of Section III
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

section
variable {n w k : ℕ}

/-- Standing assumptions `n ≥ 2w`, `2 ≤ k ≤ w - 2`. -/
structure Std (n w k : ℕ) : Prop where
  hn : 2 * w ≤ n
  hk : 2 ≤ k
  hkw : k + 2 ≤ w

lemma Std.D_ge (hs : Std n w k) : 3 ≤ Dr w k := by
  unfold Dr
  have : ((k + 2 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hs.hkw
  push_cast at this; linarith

lemma Std.Q_ge (hs : Std n w k) : 4 ≤ Qr n k := by
  unfold Qr
  have : ((2 * k + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := hs.hn; have := hs.hkw; omega)
  push_cast at this; linarith

lemma Std.k_ge (hs : Std n w k) : (2 : ℝ) ≤ k := by exact_mod_cast hs.hk

lemma Xh_nonneg (hs : Std n w k) (h : ℕ) : 0 ≤ Xh n k h := by
  unfold Xh; have := hs.Q_ge; positivity

lemma Xh_pos (hs : Std n w k) {h : ℕ} (hh : 1 ≤ h) : 0 < Xh n k h := by
  unfold Xh
  have := hs.Q_ge
  have : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have : 0 < Qr n k + h + 1 := by linarith
  positivity

lemma Xh_zero : Xh n k 0 = 0 := by simp [Xh]

lemma Xh_one : Xh n k 1 = Qr n k + 2 := by simp [Xh]; ring

lemma ee_km1 (hs : Std n w k) {h : ℕ} (hh : h ≤ k) :
    ee n w (k - 1) (k - h) = ee n w k (k - h) * Xh n k h / Dr w k ^ 2 := by
  have hD := hs.D_ge
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · subst h0; rw [ee_of_lt (by have := hs.hk; omega), Xh_zero]; ring
  · have he := ee_succ (n := n) (w := w) (r := k - 1) (i := k - h) hs.hn (by omega)
      (by have := hs.hkw; omega)
    rw [show k - 1 + 1 = k by have := hs.hk; omega] at he
    rw [show k - (k - h) = h by omega] at he
    have c2 : ((n - (k - 1) - (k - h) : ℕ) : ℝ) = (n : ℝ) - 2 * k + h + 1 := by
      have e : n - (k - 1) - (k - h) + 2 * k = n + h + 1 := by
        have := hs.hn; have := hs.hkw; have := hs.hk; omega
      have e' : ((n - (k - 1) - (k - h) : ℕ) : ℝ) + 2 * k = n + h + 1 := by exact_mod_cast e
      linarith
    have c3 : ((w - (k - 1) : ℕ) : ℝ) = Dr w k := by
      have e : w - (k - 1) + k = w + 1 := by have := hs.hkw; have := hs.hk; omega
      have e' : ((w - (k - 1) : ℕ) : ℝ) + k = w + 1 := by exact_mod_cast e
      unfold Dr; linarith
    rw [c2, c3] at he
    rw [eq_div_iff (by positivity)]
    unfold Xh Qr
    linear_combination -he

lemma ee_km2 (hs : Std n w k) {h : ℕ} (hh : h ≤ k) :
    ee n w (k - 2) (k - h) = ee n w k (k - h) * (Xh n k h * (Xh n k h - Qr n k - 2)) /
      (Dr w k ^ 2 * (Dr w k + 1) ^ 2) := by
  have hD := hs.D_ge
  by_cases h1 : h ≤ 1
  · rw [ee_of_lt (by have := hs.hk; omega)]
    interval_cases h
    · rw [Xh_zero]; ring
    · rw [Xh_one]; ring
  · have he := ee_succ (n := n) (w := w) (r := k - 2) (i := k - h) hs.hn (by omega)
      (by have := hs.hkw; omega)
    rw [show k - 2 + 1 = k - 1 by have := hs.hk; omega] at he
    rw [show k - 1 - (k - h) = h - 1 by have := hs.hk; omega] at he
    have c1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have c2 : ((n - (k - 2) - (k - h) : ℕ) : ℝ) = (n : ℝ) - 2 * k + h + 2 := by
      have e : n - (k - 2) - (k - h) + 2 * k = n + h + 2 := by
        have := hs.hn; have := hs.hkw; have := hs.hk; omega
      have e' : ((n - (k - 2) - (k - h) : ℕ) : ℝ) + 2 * k = n + h + 2 := by exact_mod_cast e
      linarith
    have c3 : ((w - (k - 2) : ℕ) : ℝ) = Dr w k + 1 := by
      have e : w - (k - 2) + k = w + 2 := by have := hs.hkw; have := hs.hk; omega
      have e' : ((w - (k - 2) : ℕ) : ℝ) + k = w + 2 := by exact_mod_cast e
      unfold Dr; linarith
    rw [c1, c2, c3, ee_km1 hs hh] at he
    rw [eq_div_iff (by positivity)]
    have hD2 : Dr w k ^ 2 ≠ 0 := by positivity
    field_simp at he
    unfold Xh Qr at *
    linear_combination -he

lemma ee_kp1 (hs : Std n w k) {h : ℕ} (hh : h ≤ k) :
    ee n w (k + 1) (k - h) = ee n w k (k - h) * ((Dr w k - 1) ^ 2 / (Qr n k + Xh n k h)) := by
  have hQ := hs.Q_ge
  have he := ee_succ (n := n) (w := w) (r := k) (i := k - h) hs.hn (by omega)
    (by have := hs.hkw; omega)
  rw [show k + 1 - (k - h) = h + 1 by omega] at he
  have c2 : ((n - k - (k - h) : ℕ) : ℝ) = (n : ℝ) - 2 * k + h := by
    have e : n - k - (k - h) + 2 * k = n + h := by
      have := hs.hn; have := hs.hkw; omega
    have e' : ((n - k - (k - h) : ℕ) : ℝ) + 2 * k = n + h := by exact_mod_cast e
    linarith
  have c3 : ((w - k : ℕ) : ℝ) = Dr w k - 1 := by
    have e : w - k + k = w := by have := hs.hkw; omega
    have e' : ((w - k : ℕ) : ℝ) + k = w := by exact_mod_cast e
    unfold Dr; linarith
  rw [c2, c3] at he
  have hX := Xh_nonneg hs h
  have hpos : 0 < Qr n k + Xh n k h := by linarith
  have hQX : Qr n k + Xh n k h = ((h + 1 : ℕ) : ℝ) * ((n : ℝ) - 2 * k + h) := by
    unfold Xh Qr; push_cast; ring
  rw [hQX] at hpos ⊢
  rw [mul_div_assoc', eq_div_iff hpos.ne']
  exact he

lemma ee_kp2 (hs : Std n w k) {h : ℕ} (hh : h ≤ k) :
    ee n w (k + 2) (k - h) = ee n w (k + 1) (k - h) *
      ((Dr w k - 2) ^ 2 / (Xh n k h + 2 * (Qr n k - 1))) := by
  have hQ := hs.Q_ge
  have he := ee_succ (n := n) (w := w) (r := k + 1) (i := k - h) hs.hn (by omega)
    (by have := hs.hkw; omega)
  rw [show k + 1 + 1 - (k - h) = h + 2 by omega, show k + 1 + 1 = k + 2 by omega] at he
  have c2 : ((n - (k + 1) - (k - h) : ℕ) : ℝ) = (n : ℝ) - 2 * k + h - 1 := by
    have e : n - (k + 1) - (k - h) + 2 * k + 1 = n + h := by
      have := hs.hn; have := hs.hkw; omega
    have e' : ((n - (k + 1) - (k - h) : ℕ) : ℝ) + 2 * k + 1 = n + h := by exact_mod_cast e
    linarith
  have c3 : ((w - (k + 1) : ℕ) : ℝ) = Dr w k - 2 := by
    have e : w - (k + 1) + k + 1 = w := by have := hs.hkw; omega
    have e' : ((w - (k + 1) : ℕ) : ℝ) + k + 1 = w := by exact_mod_cast e
    unfold Dr; linarith
  rw [c2, c3] at he
  have hX := Xh_nonneg hs h
  have hpos : 0 < Xh n k h + 2 * (Qr n k - 1) := by linarith
  have hQX : Xh n k h + 2 * (Qr n k - 1) = ((h + 2 : ℕ) : ℝ) * ((n : ℝ) - 2 * k + h - 1) := by
    unfold Xh Qr; push_cast; ring
  rw [hQX] at hpos ⊢
  rw [mul_div_assoc', eq_div_iff hpos.ne']
  exact he

lemma cc_kp2_kp1 (hs : Std n w k) :
    cc n w (k + 2) (k + 1) = -(Hc n w k * cc n w (k + 2) (k + 2)) := by
  have hQ := hs.Q_ge
  have he := cc_succ (n := n) (w := w) (j := k + 2) (r := k + 1) hs.hn (by omega) hs.hkw
  rw [show k + 2 - (k + 1) = 1 by omega, show k + 1 + 1 = k + 2 by omega] at he
  have c2 : ((n + 1 - (k + 2) - (k + 1) : ℕ) : ℝ) = Qr n k - 2 := by
    have e : n + 1 - (k + 2) - (k + 1) + 2 * k + 2 = n := by
      have := hs.hn; have := hs.hkw; omega
    have e' : ((n + 1 - (k + 2) - (k + 1) : ℕ) : ℝ) + 2 * k + 2 = n := by exact_mod_cast e
    unfold Qr; linarith
  have c3 : ((w - (k + 1) : ℕ) : ℝ) = Dr w k - 2 := by
    have e : w - (k + 1) + k + 1 = w := by have := hs.hkw; omega
    have e' : ((w - (k + 1) : ℕ) : ℝ) + k + 1 = w := by exact_mod_cast e
    unfold Dr; linarith
  rw [c2, c3] at he
  unfold Hc
  have : Qr n k - 2 ≠ 0 := by linarith
  field_simp
  push_cast at he
  linear_combination he

lemma ch_km1 (hs : Std n w k) : ch w (k - 1) = ch w (k - 2) * (Dr w k + 1) / ((k : ℝ) - 1) := by
  have hc := Nat.choose_succ_right_eq w (k - 2)
  rw [show k - 2 + 1 = k - 1 by have := hs.hk; omega] at hc
  have hc' : ch w (k - 1) * ((k - 1 : ℕ) : ℝ) = ch w (k - 2) * ((w - (k - 2) : ℕ) : ℝ) := by
    unfold ch; exact_mod_cast hc
  have c1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := hs.hk; omega)]; simp
  have c3 : ((w - (k - 2) : ℕ) : ℝ) = Dr w k + 1 := by
    have e : w - (k - 2) + k = w + 2 := by have := hs.hkw; have := hs.hk; omega
    have e' : ((w - (k - 2) : ℕ) : ℝ) + k = w + 2 := by exact_mod_cast e
    unfold Dr; linarith
  rw [c1, c3] at hc'
  have hk := hs.k_ge
  rw [eq_div_iff (by linarith)]
  linarith

lemma ch_k (hs : Std n w k) : ch w k = ch w (k - 1) * Dr w k / (k : ℝ) := by
  have hc := Nat.choose_succ_right_eq w (k - 1)
  rw [show k - 1 + 1 = k by have := hs.hk; omega] at hc
  have hc' : ch w k * ((k : ℕ) : ℝ) = ch w (k - 1) * ((w - (k - 1) : ℕ) : ℝ) := by
    unfold ch; exact_mod_cast hc
  have c3 : ((w - (k - 1) : ℕ) : ℝ) = Dr w k := by
    have e : w - (k - 1) + k = w + 1 := by have := hs.hkw; have := hs.hk; omega
    have e' : ((w - (k - 1) : ℕ) : ℝ) + k = w + 1 := by exact_mod_cast e
    unfold Dr; linarith
  rw [c3] at hc'
  have hk := hs.k_ge
  rw [eq_div_iff (by linarith)]
  linarith

/-- Row 1: `a_{k-2} = D C(w,k-2) (1 - Σ_h A_h p_h)`. -/
lemma row1 (hI : InclusionExpansion) (hs : Std n w k) {p : ℕ → ℝ}
    (hp : ∑ h ∈ range (k + 1), p h = 1) :
    aP n w k p (k - 2) = Dr w k * ch w (k - 2) * (1 - ∑ h ∈ range (k + 1), Ac n w k h * p h) := by
  have hkw : k ≤ w := by have := hs.hkw; omega
  rw [aP_low hs.hn hkw hp (by have := hs.hk; omega)]
  -- only r = k-2, k-1 contribute
  rw [← Finset.sum_range_add_sum_Ico _ (show k - 2 ≤ k by omega)]
  rw [Finset.sum_eq_zero (s := range (k - 2)) (fun r hr => by
    simp only [mem_range] at hr; rw [ch_eq_zero hr]; ring), zero_add]
  rw [Finset.sum_Ico_eq_sum_range, show k - (k - 2) = 2 by have := hs.hk; omega]
  have two : ∀ f : ℕ → ℝ, ∑ i ∈ range 2, f i = f 0 + f 1 := by
    intro f; simp [Finset.sum_range_succ]
  rw [two]
  rw [show k - 2 + 0 = k - 2 by omega, show k - 2 + 1 = k - 1 by have := hs.hk; omega,
    show k - 2 - (k - 2) = 0 by omega, show k - 1 - (k - 2) = 1 by have := hs.hk; omega]
  have hch1 : ch (k - 1) (k - 2) = (k : ℝ) - 1 := by
    unfold ch
    rw [show k - 1 = (k - 2) + 1 by have := hs.hk; omega, Nat.choose_succ_self_right]
    have e : k - 2 + 1 + 1 = k := by have := hs.hk; omega
    have e' : ((k - 2 + 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast e
    linarith
  have hch0 : ch (k - 2) (k - 2) = 1 := by simp [ch]
  rw [hch1, hch0]
  unfold Mt
  have h1 : ∀ h ∈ range (k + 1), p h * (ee n w (k - 1) (k - h) / ee n w k (k - h)) =
      p h * (Xh n k h / Dr w k ^ 2) := by
    intro h hh; simp only [mem_range] at hh
    rw [ee_km1 hs (by omega)]
    have := ee_pos (n := n) (w := w) (r := k) (i := k - h) hs.hn (by omega) hkw
    field_simp
  have h2 : ∀ h ∈ range (k + 1), p h * (ee n w (k - 2) (k - h) / ee n w k (k - h)) =
      p h * (Xh n k h * (Xh n k h - Qr n k - 2) / (Dr w k ^ 2 * (Dr w k + 1) ^ 2)) := by
    intro h hh; simp only [mem_range] at hh
    rw [ee_km2 hs (by omega)]
    have := ee_pos (n := n) (w := w) (r := k) (i := k - h) hs.hn (by omega) hkw
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  have hD := hs.D_ge
  have hk := hs.k_ge
  have hkm1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hkn : (k : ℝ) ≠ 0 := by linarith
  have hCk : ch w k = ch w (k - 2) * ((Dr w k + 1) * Dr w k / ((k : ℝ) * ((k : ℝ) - 1))) := by
    rw [ch_k hs, ch_km1 hs]; field_simp
  have eq1 : ch w k * ∑ h ∈ range (k + 1),
        p h * (Xh n k h * (Xh n k h - Qr n k - 2) / (Dr w k ^ 2 * (Dr w k + 1) ^ 2)) -
      ((k : ℝ) - 1) * (ch w k * ∑ h ∈ range (k + 1), p h * (Xh n k h / Dr w k ^ 2)) =
      -(Dr w k * ch w (k - 2)) * ∑ h ∈ range (k + 1), Ac n w k h * p h := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    rw [hCk]; unfold Ac; field_simp; ring
  have eq2 : ((k : ℝ) - 1) * ch w (k - 1) = (Dr w k + 1) * ch w (k - 2) := by
    rw [ch_km1 hs]; field_simp
  linear_combination eq1 + eq2

/-- Row 2: `B_{k+1} = C(w,k) c_{k+1,k+1} (Σ G_h p_h - f)`. -/
lemma row2 (hI : InclusionExpansion) (hH : HahnExpansion) (hs : Std n w k) {p : ℕ → ℝ}
    (hp : ∑ h ∈ range (k + 1), p h = 1) :
    Bt n w (aP n w k p) (k + 1) = ch w k * cc n w (k + 1) (k + 1) *
      (∑ h ∈ range (k + 1), Gc n w k h * p h - fc n w k) := by
  have hkw : k ≤ w := by have := hs.hkw; omega
  rw [Bt_aP_high hI hH hs.hn hkw p (by omega) (by have := hs.hkw; omega)]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun r hr => by
    simp only [mem_range] at hr; rw [if_pos (by omega)]; ring), zero_add, if_neg (by omega)]
  unfold Mt
  have hu : ∀ h ∈ range (k + 1), p h * (ee n w (k + 1) (k - h) / ee n w k (k - h)) =
      p h * ((Dr w k - 1) ^ 2 / (Qr n k + Xh n k h)) := by
    intro h hh; simp only [mem_range] at hh
    rw [ee_kp1 hs (by omega)]
    have := ee_pos (n := n) (w := w) (r := k) (i := k - h) hs.hn (by omega) hkw
    field_simp
  rw [Finset.sum_congr rfl hu]
  have hQ := hs.Q_ge
  have eqG : ∑ h ∈ range (k + 1), Gc n w k h * p h = Uc n w k * ∑ h ∈ range (k + 1), p h -
      ∑ h ∈ range (k + 1), p h * ((Dr w k - 1) ^ 2 / (Qr n k + Xh n k h)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    have hX := Xh_nonneg hs h
    have : Qr n k + Xh n k h ≠ 0 := by linarith
    unfold Gc Uc
    field_simp
    ring
  rw [eqG, hp]
  generalize (∑ h ∈ range (k + 1), p h * ((Dr w k - 1) ^ 2 / (Qr n k + Xh n k h))) = Su
  unfold fc r1
  have hC := ch_pos (a := w) (b := k) hkw
  field_simp
  ring

/-- Row 3: `B_{k+2} = C(w,k) c_{k+2,k+2} (r_2 - H r_1 + Σ V_h p_h)`. -/
lemma row3 (hI : InclusionExpansion) (hH : HahnExpansion) (hs : Std n w k) {p : ℕ → ℝ}
    (hp : ∑ h ∈ range (k + 1), p h = 1) :
    Bt n w (aP n w k p) (k + 2) = ch w k * cc n w (k + 2) (k + 2) *
      (r2 w k - Hc n w k * r1 w k + ∑ h ∈ range (k + 1), Vc n w k h * p h) := by
  have hkw : k ≤ w := by have := hs.hkw; omega
  rw [Bt_aP_high hI hH hs.hn hkw p (by omega) hs.hkw]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun r hr => by
    simp only [mem_range] at hr; rw [if_pos (by omega)]; ring), zero_add, if_neg (by omega),
    if_neg (by omega), show k + 1 + 1 = k + 2 by omega, cc_kp2_kp1 hs]
  unfold Mt
  have hu : ∀ h ∈ range (k + 1), p h * (ee n w (k + 1) (k - h) / ee n w k (k - h)) =
      p h * ((Dr w k - 1) ^ 2 / (Qr n k + Xh n k h)) := by
    intro h hh; simp only [mem_range] at hh
    rw [ee_kp1 hs (by omega)]
    have := ee_pos (n := n) (w := w) (r := k) (i := k - h) hs.hn (by omega) hkw
    field_simp
  have hv : ∀ h ∈ range (k + 1), p h * (ee n w (k + 2) (k - h) / ee n w k (k - h)) =
      p h * ((Dr w k - 1) ^ 2 / (Qr n k + Xh n k h) *
        ((Dr w k - 2) ^ 2 / (Xh n k h + 2 * (Qr n k - 1)))) := by
    intro h hh; simp only [mem_range] at hh
    rw [ee_kp2 hs (by omega), ee_kp1 hs (by omega)]
    have := ee_pos (n := n) (w := w) (r := k) (i := k - h) hs.hn (by omega) hkw
    field_simp
  rw [Finset.sum_congr rfl hu, Finset.sum_congr rfl hv]
  have hQ := hs.Q_ge
  have eqV : ∑ h ∈ range (k + 1), Vc n w k h * p h =
      Hc n w k * ∑ h ∈ range (k + 1), p h * ((Dr w k - 1) ^ 2 / (Qr n k + Xh n k h)) -
      ∑ h ∈ range (k + 1), p h * ((Dr w k - 1) ^ 2 / (Qr n k + Xh n k h) *
        ((Dr w k - 2) ^ 2 / (Xh n k h + 2 * (Qr n k - 1)))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    have hX := Xh_nonneg hs h
    have h1 : Qr n k + Xh n k h ≠ 0 := by linarith
    have h2 : Xh n k h + 2 * (Qr n k - 1) ≠ 0 := by linarith
    have h3 : Qr n k - 2 ≠ 0 := by linarith
    unfold Vc Hc
    field_simp
    ring
  rw [eqV]
  generalize (∑ h ∈ range (k + 1), p h * ((Dr w k - 1) ^ 2 / (Qr n k + Xh n k h))) = Su
  generalize (∑ h ∈ range (k + 1), p h * ((Dr w k - 1) ^ 2 / (Qr n k + Xh n k h) *
        ((Dr w k - 2) ^ 2 / (Xh n k h + 2 * (Qr n k - 1))))) = Sv
  unfold r1 r2
  have hC := ch_pos (a := w) (b := k) hkw
  field_simp
  ring

end

end InfoTheory.PaperProofs.JohnsonLpTransition
