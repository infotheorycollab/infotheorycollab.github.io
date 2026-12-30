import Mathlib

/-!
# Lemma 1(a): bounds on `φ(t) = (1+t) ln(1+t) - t`

* `φ(t) ≥ t²/2 - |t|³/6` for every `t ≥ -1`;
* `φ(t) ≤ t²/(2(1-|t|))` for `-1 < t < 1`;
* `φ(t) ≤ t²/2` for `t ≥ 0`;
* consequently `|φ(t) - t²/2| ≤ |t|³` for `|t| ≤ 1/2`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Set

/-- `φ(t) = (1+t) ln(1+t) - t`. -/
noncomputable def phi (t : ℝ) : ℝ := (1 + t) * Real.log (1 + t) - t

lemma hasDerivAt_phi {t : ℝ} (ht : -1 < t) : HasDerivAt phi (Real.log (1 + t)) t := by
  have h1 : (1 + t) ≠ 0 := by linarith
  have hl : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
    have := ((hasDerivAt_id t).const_add 1).log h1
    simpa using this
  have hp : HasDerivAt (fun x => (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t :=
    ((hasDerivAt_id t).const_add 1).mul hl |>.congr_deriv (by simp)
  have := hp.sub (hasDerivAt_id t)
  exact this.congr_deriv (by field_simp <;> ring)

/-- `ln(1+t) ≤ t` and `ln(1+t) ≥ t - t²/2` for `t ≥ 0`. -/
lemma log_one_add_ge (t : ℝ) (ht : 0 ≤ t) : t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  -- g(x) = log(1+x) - x + x²/2 is monotone on [0, ∞)
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - x + x ^ 2 / 2
  have hg : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      have : (1 + x) ≠ 0 := by simp at hx; linarith
      exact ((continuousAt_const.add continuousAt_id).log this |>.sub continuousAt_id
        |>.add ((continuousAt_id.pow 2).div_const 2)).continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have h1 : (1 + x) ≠ 0 := by simp at hx; linarith
      exact (((hasDerivAt_id x).const_add 1).log h1 |>.sub (hasDerivAt_id x)
        |>.add ((hasDerivAt_pow 2 x).div_const 2)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      simp at hx
      have h1 : (1 + x) ≠ 0 := by linarith
      have hd : HasDerivAt g (1 / (1 + x) - 1 + x) x := by
        have := (((hasDerivAt_id x).const_add 1).log h1).sub (hasDerivAt_id x)
          |>.add ((hasDerivAt_pow 2 x).div_const 2)
        exact this.congr_deriv (by simp <;> ring)
      rw [hd.deriv]
      have : 1 / (1 + x) - 1 + x = x ^ 2 / (1 + x) := by field_simp; ring
      rw [this]; positivity
  have := hg (Set.mem_Ici.mpr le_rfl) (show t ∈ Ici (0:ℝ) from ht) ht
  simp [g] at this; linarith

/-- Lower bound for `t ≥ 0`: `φ(t) ≥ t²/2 - t³/6`. -/
lemma phi_lower_nonneg (t : ℝ) (ht : 0 ≤ t) : t ^ 2 / 2 - t ^ 3 / 6 ≤ phi t := by
  let g : ℝ → ℝ := fun x => phi x - x ^ 2 / 2 + x ^ 3 / 6
  have hg : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      simp at hx
      exact ((hasDerivAt_phi (by linarith)).continuousAt.sub
        ((continuousAt_id.pow 2).div_const 2) |>.add
        ((continuousAt_id.pow 3).div_const 6)).continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx; simp at hx
      exact ((hasDerivAt_phi (by linarith)).sub ((hasDerivAt_pow 2 x).div_const 2)
        |>.add ((hasDerivAt_pow 3 x).div_const 6)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx; simp at hx
      have hd : HasDerivAt g (Real.log (1 + x) - x + x ^ 2 / 2) x := by
        have := (hasDerivAt_phi (by linarith : -1 < x)).sub ((hasDerivAt_pow 2 x).div_const 2)
          |>.add ((hasDerivAt_pow 3 x).div_const 6)
        exact this.congr_deriv (by simp <;> ring)
      rw [hd.deriv]
      linarith [log_one_add_ge x hx.le]
  have := hg (Set.mem_Ici.mpr le_rfl) (show t ∈ Ici (0:ℝ) from ht) ht
  simp [g, phi] at this; unfold phi; linarith

/-- Lower bound for `-1 < t ≤ 0`: `φ(t) ≥ t²/2`. -/
lemma phi_lower_neg (t : ℝ) (ht1 : -1 < t) (ht : t ≤ 0) : t ^ 2 / 2 ≤ phi t := by
  let g : ℝ → ℝ := fun x => phi x - x ^ 2 / 2
  have hg : AntitoneOn g (Ioc (-1) 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0)
    · intro x hx
      exact ((hasDerivAt_phi hx.1).continuousAt.sub
        ((continuousAt_id.pow 2).div_const 2)).continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact ((hasDerivAt_phi hx.1).sub ((hasDerivAt_pow 2 x).div_const 2)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hd : HasDerivAt g (Real.log (1 + x) - x) x := by
        have := (hasDerivAt_phi hx.1).sub ((hasDerivAt_pow 2 x).div_const 2)
        exact this.congr_deriv (by simp <;> ring)
      rw [hd.deriv]
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith [hx.1])
      linarith
  have := hg ⟨ht1, ht⟩ ⟨by norm_num, le_refl 0⟩ ht
  simp [g, phi] at this; unfold phi; linarith

/-- **Lemma 1(a), lower bound.** `φ(t) ≥ t²/2 - |t|³/6` for every `t ≥ -1`. -/
theorem phi_lower (t : ℝ) (ht : -1 ≤ t) : t ^ 2 / 2 - |t| ^ 3 / 6 ≤ phi t := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]; exact phi_lower_nonneg t h
  · rcases eq_or_lt_of_le ht with h1 | h1
    · subst h1; norm_num [phi]
    · have := phi_lower_neg t h1 h.le
      have : 0 ≤ |t| ^ 3 / 6 := by positivity
      linarith

/-- **Lemma 1(a), upper bound for `t ≥ 0`.** `φ(t) ≤ t²/2`. -/
theorem phi_upper_nonneg (t : ℝ) (ht : 0 ≤ t) : phi t ≤ t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => x ^ 2 / 2 - phi x
  have hg : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx; simp at hx
      exact (((continuousAt_id.pow 2).div_const 2).sub
        (hasDerivAt_phi (by linarith)).continuousAt).continuousWithinAt
    · intro x hx; rw [interior_Ici] at hx; simp at hx
      exact (((hasDerivAt_pow 2 x).div_const 2).sub
        (hasDerivAt_phi (by linarith))).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ici] at hx; simp at hx
      have hd : HasDerivAt g (x - Real.log (1 + x)) x := by
        have := ((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_phi (by linarith : -1 < x))
        exact this.congr_deriv (by simp <;> ring)
      rw [hd.deriv]
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
      linarith
  have := hg (Set.mem_Ici.mpr le_rfl) (show t ∈ Ici (0:ℝ) from ht) ht
  simp [g, phi] at this; unfold phi; linarith

/-- Upper bound for `-1 < t ≤ 0`: `φ(t) ≤ t²/(2(1+t))`. -/
lemma phi_upper_neg (t : ℝ) (ht1 : -1 < t) (ht : t ≤ 0) : phi t ≤ t ^ 2 / (2 * (1 + t)) := by
  let g : ℝ → ℝ := fun x => x ^ 2 / (2 * (1 + x)) - phi x
  have hg : AntitoneOn g (Ioc (-1) 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0)
    · intro x hx
      have h0 : 2 * (1 + x) ≠ 0 := by linarith [hx.1]
      exact (((continuousAt_id.pow 2).div (continuousAt_const.mul
        (continuousAt_const.add continuousAt_id)) h0).sub
        (hasDerivAt_phi hx.1).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have h0 : 2 * (1 + x) ≠ 0 := by linarith [hx.1]
      exact (((hasDerivAt_pow 2 x).div (((hasDerivAt_id x).const_add 1).const_mul 2) h0).sub
        (hasDerivAt_phi hx.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have h1 : 0 < 1 + x := by linarith [hx.1]
      have h0 : 2 * (1 + x) ≠ 0 := by positivity
      have hd : HasDerivAt g ((x ^ 2 + 2 * x) / (2 * (1 + x) ^ 2) - Real.log (1 + x)) x := by
        have := ((hasDerivAt_pow 2 x).div (((hasDerivAt_id x).const_add 1).const_mul 2) h0).sub
          (hasDerivAt_phi hx.1)
        exact this.congr_deriv (by simp <;> field_simp <;> ring)
      rw [hd.deriv]
      -- log(1+x) ≥ (x² + 2x)/(2(1+x)²), i.e. with y = 1/(1+x) ≥ 1: log y ≤ (y² - 1)/2
      have hy : 1 ≤ 1 / (1 + x) := by rw [le_div_iff₀ h1]; linarith [hx.2]
      have hl := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 + x) by positivity)
      rw [Real.log_div (by norm_num) h1.ne', Real.log_one] at hl
      have key : 1 / (1 + x) - 1 ≤ ((1 / (1 + x)) ^ 2 - 1) / 2 := by nlinarith
      have e : ((1 / (1 + x)) ^ 2 - 1) / 2 = -((x ^ 2 + 2 * x) / (2 * (1 + x) ^ 2)) := by
        field_simp; ring
      linarith
  have := hg ⟨ht1, ht⟩ ⟨by norm_num, le_refl 0⟩ ht
  simp [g, phi] at this; unfold phi; linarith

/-- **Lemma 1(a), upper bound.** `φ(t) ≤ t²/(2(1-|t|))` for `-1 < t < 1`. -/
theorem phi_upper (t : ℝ) (ht1 : -1 < t) (ht2 : t < 1) : phi t ≤ t ^ 2 / (2 * (1 - |t|)) := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
    have h1 := phi_upper_nonneg t h
    have : t ^ 2 / 2 ≤ t ^ 2 / (2 * (1 - t)) := by
      apply div_le_div_of_nonneg_left (sq_nonneg t) (by linarith) (by linarith)
    linarith
  · rw [abs_of_neg h]
    have := phi_upper_neg t ht1 h.le
    simpa using this

/-- Second-order Taylor bound: `|φ(t) - t²/2| ≤ |t|³` for `|t| ≤ 1/2`. -/
theorem phi_taylor (t : ℝ) (ht : |t| ≤ 1 / 2) : |phi t - t ^ 2 / 2| ≤ |t| ^ 3 := by
  have hb := abs_le.mp ht
  have hlo := phi_lower t (by linarith)
  have hup := phi_upper t (by linarith) (by linarith)
  have ha : 0 ≤ |t| := abs_nonneg t
  have hd : 0 < 1 - |t| := by linarith
  have hup' : t ^ 2 / (2 * (1 - |t|)) ≤ t ^ 2 / 2 + |t| ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [this]; nlinarith [pow_nonneg ha 3, pow_nonneg ha 2]
  rw [abs_le]; constructor <;> nlinarith [pow_nonneg ha 3]

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
