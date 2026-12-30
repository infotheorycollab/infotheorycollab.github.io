import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.ArgPrinciple

/-!
# Boundary integrals over the rectangle `[-L, L] × [0, H]`
-/

open Filter Topology Metric Set Complex MeasureTheory
open scoped Interval

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- Closed rectangle. -/
def Rc (L H : ℝ) : Set ℂ := {w | |w.re| ≤ L ∧ 0 ≤ w.im ∧ w.im ≤ H}
/-- Its boundary. -/
def Rb (L H : ℝ) : Set ℂ := {w | w ∈ Rc L H ∧ (|w.re| = L ∨ w.im = 0 ∨ w.im = H)}

/-- Counterclockwise boundary integral. -/
noncomputable def RI (L H : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x in (-L)..L, f (x : ℂ)) - (∫ x in (-L)..L, f (x + H * I)) +
    I * (∫ y in (0:ℝ)..H, f (L + y * I)) - I * ∫ y in (0:ℝ)..H, f (-L + y * I)

variable {L H : ℝ}

lemma side_mem (hL : 0 ≤ L) (hH : 0 ≤ H) :
    (∀ x ∈ uIcc (-L) L, (x : ℂ) ∈ Rb L H) ∧ (∀ x ∈ uIcc (-L) L, (x + H * I : ℂ) ∈ Rb L H) ∧
    (∀ y ∈ uIcc 0 H, (L + y * I : ℂ) ∈ Rb L H) ∧ (∀ y ∈ uIcc 0 H, (-L + y * I : ℂ) ∈ Rb L H) := by
  rw [uIcc_of_le (by linarith), uIcc_of_le hH]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;>
    simp only [Rb, Rc, mem_ofPred_eq] <;> simp
  · exact ⟨abs_le.mpr hx, hH⟩
  · exact ⟨abs_le.mpr hx, hH⟩
  · exact ⟨⟨(abs_of_nonneg hL).le, hy.1, hy.2⟩, Or.inl hL⟩
  · exact ⟨⟨(abs_of_nonneg hL).le, hy.1, hy.2⟩, Or.inl hL⟩

lemma side_int (hL : 0 ≤ L) (hH : 0 ≤ H) {f : ℂ → ℂ} (hf : ContinuousOn f (Rb L H)) :
    IntervalIntegrable (fun x : ℝ => f x) volume (-L) L ∧
    IntervalIntegrable (fun x : ℝ => f (x + H * I)) volume (-L) L ∧
    IntervalIntegrable (fun y : ℝ => f (L + y * I)) volume 0 H ∧
    IntervalIntegrable (fun y : ℝ => f (-L + y * I)) volume 0 H := by
  obtain ⟨h1, h2, h3, h4⟩ := side_mem hL hH
  exact ⟨(hf.comp (by fun_prop) h1).intervalIntegrable, (hf.comp (by fun_prop) h2).intervalIntegrable,
    (hf.comp (by fun_prop) h3).intervalIntegrable, (hf.comp (by fun_prop) h4).intervalIntegrable⟩

lemma RI_congr (hL : 0 ≤ L) (hH : 0 ≤ H) {f g : ℂ → ℂ} (h : ∀ w ∈ Rb L H, f w = g w) :
    RI L H f = RI L H g := by
  obtain ⟨h1, h2, h3, h4⟩ := side_mem hL hH
  unfold RI
  rw [intervalIntegral.integral_congr fun x hx => h _ (h1 x hx),
    intervalIntegral.integral_congr fun x hx => h _ (h2 x hx),
    intervalIntegral.integral_congr fun x hx => h _ (h3 x hx),
    intervalIntegral.integral_congr fun x hx => h _ (h4 x hx)]

lemma RI_add (hL : 0 ≤ L) (hH : 0 ≤ H) {f g : ℂ → ℂ} (hf : ContinuousOn f (Rb L H))
    (hg : ContinuousOn g (Rb L H)) : RI L H (fun w => f w + g w) = RI L H f + RI L H g := by
  obtain ⟨a1, a2, a3, a4⟩ := side_int hL hH hf
  obtain ⟨b1, b2, b3, b4⟩ := side_int hL hH hg
  unfold RI
  rw [intervalIntegral.integral_add a1 b1, intervalIntegral.integral_add a2 b2,
    intervalIntegral.integral_add a3 b3, intervalIntegral.integral_add a4 b4]
  ring

lemma RI_const_mul (c : ℂ) (f : ℂ → ℂ) : RI L H (fun w => c * f w) = c * RI L H f := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma RI_sum (hL : 0 ≤ L) (hH : 0 ≤ H) {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Rb L H)) :
    RI L H (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, RI L H (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [RI]
  | insert a s ha ih =>
    have h1 := RI_add hL hH (hf a (Finset.mem_insert_self _ _))
      (continuousOn_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, ← ih fun i hi => hf i (Finset.mem_insert_of_mem hi), ← h1]
    congr 1; funext w; rw [Finset.sum_insert ha]

lemma rect_eq (hL : 0 ≤ L) (hH : 0 ≤ H) :
    [[(-L : ℂ).re, (L + H * I : ℂ).re]] ×ℂ [[(-L : ℂ).im, (L + H * I : ℂ).im]] = Rc L H := by
  ext w
  simp only [mem_reProdIm, Rc, mem_ofPred_eq]
  simp [uIcc_of_le hH, uIcc_of_le (show -L ≤ L by linarith), abs_le]

lemma RI_zero (hL : 0 ≤ L) (hH : 0 ≤ H) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Rc L H)) :
    RI L H f = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (-L : ℂ) (L + H * I)
    (by rw [rect_eq hL hH]; exact hf)
  unfold RI
  simpa using h

/-- Green's formula in the form used below. -/
lemma RI_green (hL : 0 ≤ L) (hH : 0 ≤ H) {f : ℂ → ℂ} (hf : DifferentiableOn ℝ f (Rc L H))
    {K : ℝ} (hint : IntegrableOn (fun z => I • fderiv ℝ f z 1 - fderiv ℝ f z I) (Rc L H))
    (hK : ∀ w ∈ Rc L H, ‖I • fderiv ℝ f w 1 - fderiv ℝ f w I‖ ≤ K) :
    ‖RI L H f‖ ≤ K * H * (2 * L) := by
  have h := Complex.integral_boundary_rect_of_differentiableOn_real f (-L : ℂ) (L + H * I)
    (by rw [rect_eq hL hH]; exact hf) (by rw [rect_eq hL hH]; exact hint)
  have h2 : RI L H f = ∫ x : ℝ in (-L)..L, ∫ y : ℝ in (0:ℝ)..H,
      I • fderiv ℝ f (x + y * I) 1 - fderiv ℝ f (x + y * I) I := by
    unfold RI
    simpa using h
  rw [h2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * H) fun x hx => ?_).trans
    (le_of_eq ?_)
  · rw [uIoc_of_le (by linarith)] at hx
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) fun y hy => ?_).trans
      (le_of_eq ?_)
    · rw [uIoc_of_le hH] at hy
      refine hK _ ?_
      simp only [Rc, mem_ofPred_eq]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      exact ⟨abs_le.mpr ⟨hx.1.le, hx.2⟩, hy.1.le, hy.2⟩
    · rw [sub_zero, abs_of_nonneg hH]
  · rw [abs_of_nonneg (by linarith)]; ring

/-! ### The winding number of the rectangle -/

lemma seg_log {p : ℝ → ℂ} {e : ℂ} {a b : ℝ} (hp : ∀ x, HasDerivAt p e x) (ha : p a ≠ 0)
    (h : ∀ x ∈ uIcc a b, p x / p a ∈ slitPlane) :
    ∫ x in a..b, e * (p x)⁻¹ = log (p b / p a) := by
  have h1 : ∀ x ∈ uIcc a b, HasDerivAt (fun x => log (p x / p a)) (e * (p x)⁻¹) x := by
    intro x hx
    have h2 := ((hp x).div_const (p a)).clog_real (h x hx)
    refine h2.congr_deriv ?_
    have : p x ≠ 0 := fun h0 => by
      have := h x hx; rw [h0, zero_div] at this; exact zero_notMem_slitPlane this
    field_simp
  have hc : ContinuousOn (fun x => e * (p x)⁻¹) (uIcc a b) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (fun x _ => ?_) fun x hx h0 => ?_)
    · exact (hp x).continuousAt.continuousWithinAt
    · have := h x hx; rw [h0, zero_div] at this; exact zero_notMem_slitPlane this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hc.intervalIntegrable, div_self ha,
    log_one, sub_zero]

lemma four_logs {z₁ z₂ z₃ z₄ : ℂ} (h₁ : 0 < z₁.im) (h₂ : 0 < z₂.im) (h₃ : 0 < z₃.im)
    (h₄ : 0 < z₄.im) (h : z₁ * z₂ * z₃ * z₄ = 1) :
    log z₁ + log z₂ + log z₃ + log z₄ = 2 * Real.pi * I := by
  have hne : ∀ {z : ℂ}, 0 < z.im → z ≠ 0 := fun h h0 => by rw [h0] at h; simp at h
  have harg : ∀ {z : ℂ}, 0 < z.im → 0 < z.arg ∧ z.arg < Real.pi := fun {z} h => by
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) fun h0 => ?_,
      Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')⟩
    exact h.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
  have hexp : cexp (log z₁ + log z₂ + log z₃ + log z₄) = 1 := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_log (hne h₁),
      Complex.exp_log (hne h₂), Complex.exp_log (hne h₃), Complex.exp_log (hne h₄), h]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have him := congrArg Complex.im hn
  simp [Complex.log_im] at him
  have hπ := Real.pi_pos
  have a1 := harg h₁; have a2 := harg h₂; have a3 := harg h₃; have a4 := harg h₄
  have b1 : 0 < (n : ℝ) := by
    by_contra hcon
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hcon)) hπ.le]
  have b2 : (n : ℝ) < 2 := by
    by_contra hcon
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp hcon) hπ.le]
  have b3 : n = 1 := by
    have c1 : 0 < n := by exact_mod_cast b1
    have c2 : n < 2 := by exact_mod_cast b2
    omega
  rw [hn, b3]; simp

lemma div_im_pos {p q : ℂ} (hp : p ≠ 0) (h : 0 < q.im * p.re - q.re * p.im) : 0 < (q / p).im := by
  have hs : 0 < normSq p := normSq_pos.mpr hp
  rw [Complex.div_im, ← sub_div]
  exact div_pos h hs

lemma ratio_slit {p q : ℂ} (hp : p ≠ 0) (h : 0 < q.im * p.re - q.re * p.im ∨ q = p) :
    q / p ∈ slitPlane := by
  rcases h with h | h
  · exact Or.inr (div_im_pos hp h).ne'
  · rw [h, div_self hp]; exact one_mem_slitPlane

/-- The boundary winds once around each interior point. -/
theorem RI_inv {a : ℂ} (h1 : |a.re| < L) (h2 : 0 < a.im) (h3 : a.im < H) :
    RI L H (fun w => (w - a)⁻¹) = 2 * Real.pi * I := by
  obtain ⟨hl, hr⟩ := abs_lt.mp h1
  have hL : 0 < L := (abs_nonneg _).trans_lt h1
  have hH : 0 < H := h2.trans h3
  set c₁ : ℂ := ((-L : ℝ) : ℂ) - a with hc1
  set c₂ : ℂ := (L : ℂ) - a with hc2
  set c₃ : ℂ := L + H * I - a with hc3
  set c₄ : ℂ := ((-L : ℝ) : ℂ) + H * I - a with hc4
  have r1 : c₁.re = -L - a.re := by simp [hc1]
  have i1 : c₁.im = -a.im := by simp [hc1]
  have r2 : c₂.re = L - a.re := by simp [hc2]
  have i2 : c₂.im = -a.im := by simp [hc2]
  have r3 : c₃.re = L - a.re := by simp [hc3]
  have i3 : c₃.im = H - a.im := by simp [hc3]
  have r4 : c₄.re = -L - a.re := by simp [hc4]
  have i4 : c₄.im = H - a.im := by simp [hc4]
  have n1 : c₁ ≠ 0 := fun h => by have := congrArg Complex.im h; rw [i1] at this; simp at this; linarith
  have n2 : c₂ ≠ 0 := fun h => by have := congrArg Complex.im h; rw [i2] at this; simp at this; linarith
  have n3 : c₃ ≠ 0 := fun h => by have := congrArg Complex.im h; rw [i3] at this; simp at this; linarith
  have n4 : c₄ ≠ 0 := fun h => by have := congrArg Complex.im h; rw [i4] at this; simp at this; linarith
  have dx : ∀ (b : ℂ) (x : ℝ), HasDerivAt (fun x : ℝ => (x : ℂ) + b) 1 x := fun b x =>
    (hasDerivAt_id x).ofReal_comp.add_const b
  have dy : ∀ (b : ℂ) (x : ℝ), HasDerivAt (fun x : ℝ => (x : ℂ) * I + b) I x := fun b x => by
    have := ((hasDerivAt_id x).ofReal_comp.mul_const I).add_const b
    simpa using this
  -- bottom
  have s1 : ∫ x in (-L)..L, ((x : ℂ) - a)⁻¹ = log (c₂ / c₁) := by
    have := seg_log (p := fun x : ℝ => (x : ℂ) + -a) (e := 1) (a := -L) (b := L) (dx _)
      (by rw [← sub_eq_add_neg]; exact n1) (fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx
        rw [← sub_eq_add_neg, ← sub_eq_add_neg]
        refine ratio_slit n1 ?_
        rw [r1, i1]
        simp only [sub_im, sub_re, ofReal_im, ofReal_re]
        rcases eq_or_lt_of_le hx.1 with h | h
        · right; rw [← h]
        · left; nlinarith)
    simp only [one_mul, ← sub_eq_add_neg] at this
    exact this
  -- top, traversed from right to left
  have s2 : -∫ x in (-L)..L, ((x : ℂ) + H * I - a)⁻¹ = log (c₄ / c₃) := by
    rw [← intervalIntegral.integral_symm]
    have := seg_log (p := fun x : ℝ => (x : ℂ) + (H * I - a)) (e := 1) (a := L) (b := -L) (dx _)
      (by rw [← add_sub_assoc]; exact n3) (fun x hx => by
        rw [uIcc_of_ge (by linarith)] at hx
        rw [← add_sub_assoc, ← add_sub_assoc]
        refine ratio_slit n3 ?_
        rw [r3, i3]
        simp only [sub_im, sub_re, add_im, add_re, mul_im, mul_re, ofReal_im, ofReal_re, I_re,
          I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
        rcases eq_or_lt_of_le hx.2 with h | h
        · right; rw [h]
        · left; nlinarith)
    simp only [one_mul, ← add_sub_assoc] at this
    exact this
  have s3 : I * ∫ y in (0:ℝ)..H, ((L : ℂ) + y * I - a)⁻¹ = log (c₃ / c₂) := by
    have := seg_log (p := fun y : ℝ => (y : ℂ) * I + (L - a)) (e := I) (a := 0) (b := H) (dy _)
      (by simpa using n2) (fun y hy => by
        rw [uIcc_of_le hH.le] at hy
        have e0 : ((0:ℝ) : ℂ) * I + (L - a) = c₂ := by simp [hc2]
        rw [e0]
        refine ratio_slit n2 ?_
        rw [r2, i2]
        simp only [sub_im, sub_re, add_im, add_re, mul_im, mul_re, ofReal_im, ofReal_re, I_re,
          I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero, zero_sub]
        rcases eq_or_lt_of_le hy.1 with h | h
        · right; rw [← h]; simp [hc2]
        · left; nlinarith)
    rw [intervalIntegral.integral_const_mul] at this
    have e1 : (H : ℂ) * I + (L - a) = c₃ := by rw [hc3]; ring
    have e0 : ((0:ℝ) : ℂ) * I + (L - a) = c₂ := by simp [hc2]
    rw [e1, e0] at this
    rw [← this]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1; ring
  have s4 : -(I * ∫ y in (0:ℝ)..H, (-(L : ℂ) + y * I - a)⁻¹) = log (c₁ / c₄) := by
    rw [← mul_neg, ← intervalIntegral.integral_symm]
    have e4 : (H : ℂ) * I + (-L - a) = c₄ := by rw [hc4]; push_cast; ring
    have e0 : ((0:ℝ) : ℂ) * I + (-L - a) = c₁ := by simp [hc1]
    have := seg_log (p := fun y : ℝ => (y : ℂ) * I + (-L - a)) (e := I) (a := H) (b := 0) (dy _)
      (by rw [e4]; exact n4) (fun y hy => by
        rw [uIcc_of_ge hH.le] at hy
        rw [e4]
        refine ratio_slit n4 ?_
        rw [r4, i4]
        simp only [sub_im, sub_re, add_im, add_re, mul_im, mul_re, ofReal_im, ofReal_re, I_re,
          I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero, zero_sub, neg_re, neg_im, neg_zero]
        rcases eq_or_lt_of_le hy.2 with h | h
        · right; rw [h, e4]
        · left; nlinarith)
    rw [intervalIntegral.integral_const_mul, e4, e0] at this
    rw [← this]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 1; ring
  have key := four_logs (z₁ := c₂ / c₁) (z₂ := c₃ / c₂) (z₃ := c₄ / c₃) (z₄ := c₁ / c₄)
    (div_im_pos n1 (by rw [r1, i1, r2, i2]; nlinarith))
    (div_im_pos n2 (by rw [r2, i2, r3, i3]; nlinarith))
    (div_im_pos n3 (by rw [r3, i3, r4, i4]; nlinarith))
    (div_im_pos n4 (by rw [r4, i4, r1, i1]; nlinarith))
    (by field_simp)
  unfold RI
  rw [← key, ← s1, ← s2, ← s3, ← s4]; ring

lemma ne_of_interior {a w : ℂ} (h1 : |a.re| < L) (h2 : 0 < a.im) (h3 : a.im < H)
    (hw : w ∈ Rb L H) : w - a ≠ 0 := fun h => by
  rw [sub_eq_zero] at h
  rcases hw.2 with h' | h' | h' <;> rw [h] at h' <;> linarith

/-- Cauchy's formula on the rectangle. -/
lemma RI_pole {a : ℂ} (h1 : |a.re| < L) (h2 : 0 < a.im) (h3 : a.im < H) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) : RI L H (fun w => g w * (w - a)⁻¹) = 2 * Real.pi * I * g a := by
  have hL : 0 ≤ L := (abs_nonneg _).trans h1.le
  have hH : 0 ≤ H := (h2.trans h3).le
  have hd : Differentiable ℂ (dslope g a) := by
    rw [← differentiableOn_univ] at hg ⊢
    exact (differentiableOn_dslope univ_mem).mpr hg
  have e : ∀ w ∈ Rb L H, g w * (w - a)⁻¹ = g a * (w - a)⁻¹ + dslope g a w := fun w hw => by
    have hne := ne_of_interior h1 h2 h3 hw
    rw [dslope_of_ne _ (sub_ne_zero.mp hne), slope_def_field]
    field_simp; ring
  rw [RI_congr hL hH e, RI_add hL hH ?_ hd.continuous.continuousOn, RI_const_mul,
    RI_inv h1 h2 h3, RI_zero hL hH hd.differentiableOn]
  · ring
  · exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop)
      fun w hw => ne_of_interior h1 h2 h3 hw)

/-- **Argument principle** on the rectangle with an entire weight. -/
theorem arg_principle_fac (hL : 0 < L) (hH : 0 < H) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {Z : Finset ℂ} (hZ : ∀ w ∈ Rc L H, D w = 0 ↔ w ∈ Z)
    (hZi : ∀ a ∈ Z, |a.re| < L ∧ 0 < a.im ∧ a.im < H) :
    ∃ d : ℂ → ℕ, (∀ a ∈ Z, 0 < d a) ∧ (∀ a ∈ Z, ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ q a ≠ 0 ∧
      ∀ w, D w = (w - a) ^ d a * q w) ∧ ∀ g : ℂ → ℂ, Differentiable ℂ g →
      RI L H (fun w => g w * (deriv D w / D w)) = 2 * Real.pi * I * ∑ a ∈ Z, (d a : ℂ) * g a := by
  classical
  have hbZ : ∀ w ∈ Rb L H, D w ≠ 0 := fun w hw h0 => by
    have h := hZi w ((hZ w hw.1).mp h0)
    rcases hw.2 with h' | h' | h' <;> linarith [h.1, h.2.1, h.2.2]
  have h0 : D (L : ℂ) ≠ 0 := hbZ _ ((side_mem hL.le hH.le).1 L (by
    rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩))
  obtain ⟨d, K, hK, hKZ, hd, hfac⟩ := factor_zeros Z D hD _ h0
  have hmem : ∀ a ∈ Z, a ∈ Rc L H := fun a ha =>
    ⟨(hZi a ha).1.le, (hZi a ha).2.1.le, (hZi a ha).2.2.le⟩
  have hKR : ∀ w ∈ Rc L H, K w ≠ 0 := fun w hw h => by
    have : D w = 0 := by rw [hfac, h, mul_zero]
    exact hKZ w ((hZ w hw).mp this) h
  refine ⟨d, fun a ha => hd a ha ((hZ a (hmem a ha)).mpr ha), fun a ha =>
    ⟨fun w => (∏ b ∈ Z.erase a, (w - b) ^ d b) * K w, by fun_prop, ?_, fun w => ?_⟩, fun g hg => ?_⟩
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun b hb => pow_ne_zero _ ?_) (hKZ a ha)
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
  · rw [hfac, ← Finset.mul_prod_erase Z _ ha]; ring
  have hdK : DifferentiableOn ℂ (fun w => g w * (deriv K w / K w)) (Rc L H) :=
    hg.differentiableOn.mul (hK.deriv.differentiableOn.div hK.differentiableOn hKR)
  have hcp : ∀ a ∈ Z, ContinuousOn (fun w => (d a : ℂ) * (g w * (w - a)⁻¹)) (Rb L H) :=
    fun a ha => continuousOn_const.mul (hg.continuous.continuousOn.mul
      (ContinuousOn.inv₀ (by fun_prop) fun w hw =>
        ne_of_interior (hZi a ha).1 (hZi a ha).2.1 (hZi a ha).2.2 hw))
  have e : ∀ w ∈ Rb L H, g w * (deriv D w / D w) =
      (∑ a ∈ Z, (d a : ℂ) * (g w * (w - a)⁻¹)) + g w * (deriv K w / K w) := fun w hw => by
    rw [logDeriv_factor hK hfac (hbZ w hw), mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [div_eq_mul_inv]; ring
  rw [RI_congr hL.le hH.le e, RI_add hL.le hH.le (continuousOn_finsetSum Z hcp)
    (hdK.continuousOn.mono fun w hw => hw.1), RI_zero hL.le hH.le hdK, add_zero,
    RI_sum hL.le hH.le Z hcp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [RI_const_mul, RI_pole (hZi a ha).1 (hZi a ha).2.1 (hZi a ha).2.2 hg]; ring

/-- The argument principle with an unspecified multiplicity function. -/
theorem arg_principle (hL : 0 < L) (hH : 0 < H) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {Z : Finset ℂ} (hZ : ∀ w ∈ Rc L H, D w = 0 ↔ w ∈ Z)
    (hZi : ∀ a ∈ Z, |a.re| < L ∧ 0 < a.im ∧ a.im < H) :
    ∃ d : ℂ → ℕ, (∀ a ∈ Z, 0 < d a) ∧ ∀ g : ℂ → ℂ, Differentiable ℂ g →
      RI L H (fun w => g w * (deriv D w / D w)) = 2 * Real.pi * I * ∑ a ∈ Z, (d a : ℂ) * g a := by
  obtain ⟨d, h1, -, h2⟩ := arg_principle_fac hL hH hD hZ hZi
  exact ⟨d, h1, h2⟩

end InfoTheory.PaperProofs.PolygonalGaussianSupport
