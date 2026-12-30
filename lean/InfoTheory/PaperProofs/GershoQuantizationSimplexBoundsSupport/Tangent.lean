import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Kernel

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

noncomputable def signedB (x : ℝ) := 1/(x*(1+x))
noncomputable def signedD (x : ℝ) := (1/x+2)/(2*x^2*(1+x)^2)
noncomputable def signedG (x a : ℝ) :=
  1/(1+a) - a*(signedB x - (a^2-x^2)*signedD x)
noncomputable def signedSlope (x a : ℝ) :=
  -1/(1+a)^2 - signedB x + (3*a^2-x^2)*signedD x

theorem signed_support {x a t : ℝ} (hx : 0 < x) (ha : 0 < a) (ht : 0 < t) :
    signedG x t + (a-t)*signedSlope x t ≤ signedG x a := by
  have he : signedG x a - (signedG x t + (a-t)*signedSlope x t) =
      (a-t)^2*(1/((1+a)*(1+t)^2)+(a+2*t)*signedD x) := by
    unfold signedG signedSlope
    field_simp
    ring
  rw [← sub_nonneg,he]
  unfold signedD
  positivity

theorem signed_min {x : ℝ} (hx : 0 < x) :
    signedG x x = 0 ∧ signedSlope x x = 0 := by
  unfold signedG signedSlope signedB signedD
  constructor <;> field_simp <;> ring

theorem signed_nonneg {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    0 ≤ signedG x a := by
  have h := signed_support hx ha hx
  rwa [(signed_min hx).1,(signed_min hx).2,mul_zero,add_zero] at h

theorem signed_left {x a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbx : b ≤ x) :
    signedG x b ≤ signedG x a := by
  have hb := ha.trans_le hab
  have hx := hb.trans_le hbx
  rcases hbx.eq_or_lt with e|lt
  · rw [e,(signed_min hx).1]
    exact signed_nonneg hx ha
  have h := signed_support hx hx hb
  rw [(signed_min hx).1] at h
  have hn : signedSlope x b ≤ 0 := by
    by_contra! hp
    linarith [mul_pos (sub_pos.mpr lt) hp,signed_nonneg hx hb]
  exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) hn)).trans
    (signed_support hx ha hb)

theorem signed_right {x a b : ℝ} (hx : 0 < x) (hxa : x ≤ a) (hab : a ≤ b) :
    signedG x a ≤ signedG x b := by
  have ha := hx.trans_le hxa
  have hb := ha.trans_le hab
  rcases hxa.eq_or_lt with e|lt
  · rw [← e,(signed_min hx).1]
    exact signed_nonneg hx hb
  have h := signed_support hx hx ha
  rw [(signed_min hx).1] at h
  have hn : 0 ≤ signedSlope x a := by
    by_contra! hp
    linarith [mul_pos_of_neg_of_neg (sub_neg.mpr lt) hp,signed_nonneg hx ha]
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) hn)).trans
    (signed_support hx hb ha)

theorem signed_comparison {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (ord : (x ≤ y ∧ y ≤ a) ∨ (a ≤ y ∧ y ≤ x)) :
    signedG y a ≤ signedG x a := by
  have m : 0 ≤ signedB y - signedB x + (y^2-x^2)*signedD x := by
    apply nonneg_of_mul_nonneg_left _ hy
    have h := signed_nonneg hx hy
    unfold signedG at h
    have eq : signedB y * y = 1/(1+y) := by unfold signedB; field_simp
    rw [← eq] at h
    linarith
  have d : 0 ≤ (a^2-y^2)*(signedD x-signedD y) := by
    rcases ord with h|h
    · exact mul_nonneg (by nlinarith [h.2])
        (sub_nonneg.mpr (by unfold signedD; have := h.1; gcongr))
    · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [h.1])
        (sub_nonpos.mpr (by unfold signedD; have := h.2; gcongr))
  unfold signedG
  linear_combination a*m + a*d

theorem signed_certificate (a : ℝ) :
    0.005 < 0.7*(signedG 0.78 0.67 + (a-0.67)*signedSlope 0.78 0.67) -
      (1-2*a^2)*signedG 0.78 1 := by
  have cert (z h k : ℝ) (p : 0 < k)
      (q : 0.005*8*k < 8*k*(0.7*(z-0.67*h)-k) - (0.7*h)^2) :
      0.005 < 0.7*(z+(a-0.67)*h) - (1-2*a^2)*k := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8*k by positivity)
    nlinarith only [q,sq_nonneg (4*k*a+0.7*h)]
  apply cert <;> norm_num [signedG,signedSlope,signedD,signedB]

theorem obtuse_pair {x a b A B : ℝ} (hx : 0.78 < x) (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ 1) (ha' : a < 0.78)
    (hp : 0.7 ≤ A) (hn : 0 ≤ B) (hc : B ≤ A) (hd : B ≤ 1-2*a^2) :
    B*signedG x b ≤ A*signedG x a := by
  have p : 0 < x := by linarith
  have q := ha.trans_le hab
  by_cases h : b ≤ x
  · exact mul_le_mul hc (signed_left ha hab h) (signed_nonneg p q) (by linarith)
  have h1 := (signed_right p (le_of_not_ge h) hb).trans
    (signed_comparison (by norm_num) p zero_lt_one (Or.inl ⟨hx.le,le_trans (le_of_not_ge h) hb⟩))
  have h2 := signed_comparison p (by norm_num) ha (Or.inr ⟨ha'.le,hx.le⟩)
  have h3 := signed_support (by norm_num : (0:ℝ)<0.78) ha (by norm_num : (0:ℝ)<0.67)
  have h4 := mul_le_mul hd h1 (signed_nonneg p q) (hn.trans hd)
  have h5 := mul_le_mul hp h2 (signed_nonneg (by norm_num) ha) (by linarith)
  linarith [signed_certificate a]

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
