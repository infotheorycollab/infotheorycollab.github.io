import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Gfun
import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Moment
import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Dual

/-!
# Complete monotonicity of `e^{b_p}`

All iterated differences of order at least two of `g_p` are nonnegative, by three changes of
variables; hence `e^{b_p(s)}` is the moment sequence of a law on `[0,1]`.
-/

open scoped BigOperators ENNReal
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

variable {p : ℝ}

/-- `b_p(s) = g_p(s) - s h(p)`. -/
noncomputable def bfun (p : ℝ) (s : ℕ) : ℝ := gfun p s - s * Real.binEntropy p

lemma osd {a b : ℝ} (hb : b ≠ 0) : 1 - a / b = (b - a) / b := by
  rw [sub_div, div_self hb]

lemma osm {c a b : ℝ} (hb : b ≠ 0) : 1 - c * (a / b) = (b - c * a) / b := by
  rw [sub_div, div_self hb, mul_div_assoc]

/-- `1/(-log x)`. -/
noncomputable def Lf (x : ℝ) : ℝ := (-Real.log x)⁻¹

lemma Lf_nonneg {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 ≤ Lf x := by
  have := Real.log_neg h0 h1
  exact inv_nonneg.2 (by linarith)

lemma Lf_mono {x y : ℝ} (h0 : 0 < x) (hxy : x ≤ y) (h1 : y < 1) : Lf x ≤ Lf y := by
  have h2 := Real.log_neg (h0.trans_le hxy) h1
  have h3 := Real.log_le_log h0 hxy
  exact inv_anti₀ (by linarith) (by linarith)

lemma Lf_lower {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : x / (1 - x) ≤ Lf x := by
  have h2 := Real.log_neg h0 h1
  have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
  rw [Real.log_inv] at h3
  have h4 : x / (1 - x) = (x⁻¹ - 1)⁻¹ := by
    have : 1 - x ≠ 0 := by linarith
    have h5 : x⁻¹ - 1 = (1 - x) / x := by field_simp
    rw [h5, inv_div]
  rw [h4]; exact inv_anti₀ (by linarith) h3

lemma Lf_upper {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : Lf x ≤ x / (1 - x) + 1 / 2 := by
  have hx : 0 < 1 - x := by linarith
  have h3 := Real.le_log_one_add_of_nonneg (x := (1 - x) / x) (by positivity)
  have e1 : 1 + (1 - x) / x = x⁻¹ := by field_simp; ring
  have e2 : 2 * ((1 - x) / x) / ((1 - x) / x + 2) = (x / (1 - x) + 1 / 2)⁻¹ := by
    have : (1 - x) / x + 2 ≠ 0 := by positivity
    apply eq_inv_of_mul_eq_one_left
    have h5 : (1 - x) / x + 2 = (1 + x) / x := by field_simp; ring
    rw [h5]; have : 1 + x ≠ 0 := by positivity
    field_simp; ring
  rw [e1, Real.log_inv, e2] at h3
  have := inv_anti₀ (by positivity) h3
  rwa [inv_inv] at this

/-- The pointwise density inequality. -/
lemma density_nonneg (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hx : 1 / (1 + p) < x) :
    Lf (((1 + p) * x - 1) / (p * x)) + Lf ((1 - p) * x / (1 - p * x)) ≤ Lf x := by
  have hq : 0 < 1 - p := by linarith
  have hy : 0 < 1 - x := by linarith
  have ha : 0 < (1 + p) * x - 1 := by
    rw [div_lt_iff₀ (by linarith)] at hx; linarith
  have hb : 0 < 1 - p * x := by nlinarith
  have b1 : ((1 + p) * x - 1) / (p * x) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have d1 : (1 - p) * x / (1 - p * x) < 1 := by rw [div_lt_one hb]; linarith
  have u1 := Lf_upper (div_pos ha (mul_pos h0 hx0)) b1
  have u2 := Lf_upper (div_pos (mul_pos hq hx0) hb) d1
  have l := Lf_lower hx0 hx1
  have e1 : ((1 + p) * x - 1) / (p * x) / (1 - ((1 + p) * x - 1) / (p * x)) =
      ((1 + p) * x - 1) / (1 - x) := by
    have : 1 - ((1 + p) * x - 1) / (p * x) = (1 - x) / (p * x) := by field_simp; ring
    rw [this]; field_simp
  have e2 : (1 - p) * x / (1 - p * x) / (1 - (1 - p) * x / (1 - p * x)) =
      (1 - p) * x / (1 - x) := by
    have : 1 - (1 - p) * x / (1 - p * x) = (1 - x) / (1 - p * x) := by
      rw [osd hb.ne']; congr 1; ring
    rw [this]; field_simp
  rw [e1] at u1; rw [e2] at u2
  have e3 : ((1 + p) * x - 1) / (1 - x) + 1 / 2 + ((1 - p) * x / (1 - x) + 1 / 2) =
      x / (1 - x) := by field_simp; ring
  linarith

lemma density_nonneg' (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ Lf ((1 - p) * x / (1 - p * x)) ∧ Lf ((1 - p) * x / (1 - p * x)) ≤ Lf x := by
  have hq : 0 < 1 - p := by linarith
  have hb : 0 < 1 - p * x := by nlinarith
  have d1 : (1 - p) * x / (1 - p * x) < 1 := by rw [div_lt_one hb]; linarith
  have d0 : 0 < (1 - p) * x / (1 - p * x) := by positivity
  refine ⟨Lf_nonneg d0 d1, Lf_mono d0 ?_ hx1⟩
  rw [div_le_iff₀ hb]; nlinarith [mul_pos h0 hx0]

/-! ### Iterated differences -/

lemma nab_iter_pow (y : ℝ) (n s : ℕ) : nab^[n] (fun s => y ^ s) s = y ^ s * (1 - y) ^ n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', nab, ih, ih]; ring

lemma nab_iter_Nn (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (n s : ℕ) :
    nab^[n + 1] (fun s => Nn p s t) s =
      (1 - t)⁻¹ * ((1 - t) ^ s * t ^ (n + 1)) - (1 + p * t)⁻¹ ^ s * (1 - (1 + p * t)⁻¹) ^ (n + 1) -
        (1 - t)⁻¹ * (((1 - t) / (1 - p * t)) ^ s * (1 - (1 - t) / (1 - p * t)) ^ (n + 1)) := by
  have hu : 1 - t ≠ 0 := by linarith [ht.2]
  have a : 1 + p * t ≠ 0 := by have := ht.1; positivity
  have b : 1 - p * t ≠ 0 := by nlinarith [ht.1, ht.2]
  have hN : ∀ s, Nn p s t = 1 - (1 + p * t)⁻¹ ^ s +
      (1 - t)⁻¹ * ((1 - t) ^ s - ((1 - t) / (1 - p * t)) ^ s) := by
    intro s
    rcases s with _ | s
    · simp [Nn]
    · unfold Nn; rw [Nat.add_sub_cancel, div_pow, inv_pow, pow_succ (1 - t) s]; field_simp
  induction n generalizing s with
  | zero =>
    simp only [zero_add, Function.iterate_one, pow_one, nab, hN]
    ring
  | succ n ih => rw [Function.iterate_succ_apply', nab, ih, ih]; ring

lemma gfun_iter (h0 : 0 < p) (h1 : p < 1) (n s : ℕ) :
    IntegrableOn (fun t => nab^[n] (fun s => Nn p s t) s / (-(t * Real.log (1 - t)))) (Set.Ioo 0 1) ∧
    nab^[n] (gfun p) s =
      ∫ t in Set.Ioo (0 : ℝ) 1, nab^[n] (fun s => Nn p s t) s / (-(t * Real.log (1 - t))) := by
  induction n generalizing s with
  | zero => exact ⟨Nn_int h0 h1 s, rfl⟩
  | succ n ih =>
    have e : ∀ t : ℝ, nab^[n + 1] (fun s => Nn p s t) s / (-(t * Real.log (1 - t))) =
        nab^[n] (fun s => Nn p s t) s / (-(t * Real.log (1 - t))) -
          nab^[n] (fun s => Nn p s t) (s + 1) / (-(t * Real.log (1 - t))) := fun t => by
      rw [Function.iterate_succ_apply', nab, sub_div]
    simp_rw [e]
    refine ⟨(ih s).1.sub (ih (s + 1)).1, ?_⟩
    rw [integral_sub (ih s).1 (ih (s + 1)).1, Function.iterate_succ_apply', nab, (ih s).2,
      (ih (s + 1)).2]

/-! ### Change of variables on a truncated domain -/

/-- Common weight after the changes of variables. -/
noncomputable def Hw (n s : ℕ) (x : ℝ) : ℝ := x⁻¹ * (x ^ s * (1 - x) ^ n)

lemma Hw_nonneg (n s : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 ≤ Hw n s x :=
  mul_nonneg (inv_pos.2 h0).le (mul_nonneg (by positivity) (pow_nonneg (by linarith) n))

/-- Generic change of variables for a decreasing map with a left inverse. -/
lemma cov {T c : ℝ} {φ φ' ψ G : ℝ → ℝ} {f : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ (φ' t) t)
    (hinv : ∀ t ∈ Set.Ioo 0 T, ψ (φ t) = t) (hmaps : ∀ t ∈ Set.Ioo 0 T, φ t ∈ Set.Ioo c 1)
    (hsurj : ∀ x ∈ Set.Ioo c 1, ψ x ∈ Set.Ioo 0 T ∧ φ (ψ x) = x)
    (hG : ∀ t ∈ Set.Ioo 0 T, |φ' t| * G (φ t) = f t) (hf : IntegrableOn f (Set.Ioo 0 T)) :
    IntegrableOn G (Set.Ioo c 1) ∧ ∫ x in Set.Ioo c 1, G x = ∫ t in Set.Ioo 0 T, f t := by
  have him : φ '' Set.Ioo 0 T = Set.Ioo c 1 := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact hmaps t ht
    · intro hx; exact ⟨ψ x, (hsurj x hx).1, (hsurj x hx).2⟩
  have hinj : Set.InjOn φ (Set.Ioo 0 T) := fun x hx y hy h => by
    rw [← hinv x hx, ← hinv y hy, h]
  have hd' : ∀ t ∈ Set.Ioo 0 T, HasDerivWithinAt φ (φ' t) (Set.Ioo 0 T) t := fun t ht =>
    (hd t ht).hasDerivWithinAt
  rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd' hinj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd' hinj]
  exact ⟨hf.congr_fun (fun t ht => (hG t ht).symm) measurableSet_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hG⟩

/-- Lower bound of the truncated integral by the density on a fixed interval. -/
lemma trunc_lower (h0 : 0 < p) (h1 : p < 1) (n s : ℕ) {T α β : ℝ} (hT0 : 0 < T) (hT1 : T < 1)
    (hα : 1 - T ≤ α) (hβ : β ≤ (1 + p)⁻¹) :
    ∫ x in Set.Ioo α β, Hw (n + 1) s x * (Lf x - Lf ((1 - p) * x / (1 - p * x))) ≤
    ∫ t in Set.Ioo (0 : ℝ) T,
      nab^[n + 2] (fun s => Nn p s t) s / (-(t * Real.log (1 - t))) := by
  have hq : 0 < 1 - p := by linarith
  have hsub : Set.Ioo 0 T ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right hT1.le
  set f1 : ℝ → ℝ := fun t => (1 + p * t)⁻¹ ^ s * (1 - (1 + p * t)⁻¹) ^ (n + 2) /
    (-(t * Real.log (1 - t))) with hf1
  set f2 : ℝ → ℝ := fun t => (1 - t)⁻¹ * ((1 - t) ^ s * t ^ (n + 2)) /
    (-(t * Real.log (1 - t))) with hf2
  set f3 : ℝ → ℝ := fun t => (1 - t)⁻¹ * (((1 - t) / (1 - p * t)) ^ s *
    (1 - (1 - t) / (1 - p * t)) ^ (n + 2)) / (-(t * Real.log (1 - t))) with hf3
  have hint : ∀ {A : ℝ → ℝ}, Measurable A → (∀ t ∈ Set.Ioo 0 T, |A t| ≤ (1 - T)⁻¹ * t ^ 2) →
      IntegrableOn (fun t => A t / (-(t * Real.log (1 - t)))) (Set.Ioo 0 T) := by
    intro A hA hb
    refine Integrable.of_bound (by fun_prop : Measurable fun t =>
      A t / (-(t * Real.log (1 - t)))).aestronglyMeasurable (1 - T)⁻¹
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_))
    have hd := den_pos (hsub ht)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact (hb t ht).trans (mul_le_mul_of_nonneg_left (den_ge (hsub ht))
      (inv_pos.2 (by linarith)).le)
  have facts : ∀ t ∈ Set.Ioo 0 T, 0 < t ∧ 0 < 1 - t ∧ 0 < 1 + p * t ∧ 0 < 1 - p * t ∧
      (1 - t)⁻¹ ≤ (1 - T)⁻¹ ∧ 1 ≤ (1 - T)⁻¹ := by
    rintro t ⟨t0, t1⟩
    refine ⟨t0, by linarith, by positivity, by nlinarith, inv_anti₀ (by linarith) (by linarith),
      (one_le_inv₀ (by linarith)).2 (by linarith)⟩
  have pw : ∀ {t y : ℝ}, 0 < t → t < 1 → 0 ≤ y → y ≤ 1 → 1 - y ≤ t →
      0 ≤ y ^ s * (1 - y) ^ (n + 2) ∧ y ^ s * (1 - y) ^ (n + 2) ≤ t ^ 2 := by
    intro t y t0 t1 y0 y1 hy
    have h2 : 0 ≤ 1 - y := by linarith
    refine ⟨by positivity, ?_⟩
    calc y ^ s * (1 - y) ^ (n + 2) ≤ 1 * t ^ (n + 2) := by
          apply mul_le_mul (pow_le_one₀ y0 y1) (pow_le_pow_left₀ h2 hy _) (by positivity) zero_le_one
      _ ≤ t ^ 2 := by
          rw [one_mul]; exact pow_le_pow_of_le_one t0.le t1.le (by omega)
  have yb : ∀ t ∈ Set.Ioo 0 T, 0 ≤ (1 + p * t)⁻¹ ∧ (1 + p * t)⁻¹ ≤ 1 ∧ 1 - (1 + p * t)⁻¹ ≤ t := by
    intro t ht
    obtain ⟨t0, u0, a, b, -, -⟩ := facts t ht
    refine ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [mul_pos h0 t0]), ?_⟩
    have : 1 - (1 + p * t)⁻¹ = p * t / (1 + p * t) := by field_simp; ring
    rw [this, div_le_iff₀ a]; nlinarith [mul_pos h0 t0, mul_pos t0 (mul_pos h0 t0)]
  have zb : ∀ t ∈ Set.Ioo 0 T, 0 ≤ (1 - t) / (1 - p * t) ∧ (1 - t) / (1 - p * t) ≤ 1 ∧
      1 - (1 - t) / (1 - p * t) ≤ t := by
    intro t ht
    obtain ⟨t0, u0, a, b, -, -⟩ := facts t ht
    refine ⟨by positivity, by rw [div_le_one b]; nlinarith, ?_⟩
    have : 1 - (1 - t) / (1 - p * t) = (1 - p) * t / (1 - p * t) := by
        rw [osd b.ne']; congr 1; ring
    rw [this, div_le_iff₀ b]; nlinarith [mul_pos h0 t0, mul_pos t0 (mul_pos h0 t0)]
  have i1 : IntegrableOn f1 (Set.Ioo 0 T) := by
    refine hint (by fun_prop) fun t ht => ?_
    obtain ⟨t0, u0, a, b, k1, k2⟩ := facts t ht
    obtain ⟨y0, y1, y2⟩ := yb t ht
    obtain ⟨w0, w1⟩ := pw t0 (by linarith) y0 y1 y2
    rw [abs_of_nonneg w0]; nlinarith [sq_nonneg t]
  have i2 : IntegrableOn f2 (Set.Ioo 0 T) := by
    refine hint (by fun_prop) fun t ht => ?_
    obtain ⟨t0, u0, a, b, k1, k2⟩ := facts t ht
    obtain ⟨w0, w1⟩ := pw (y := 1 - t) t0 (by linarith) u0.le (by linarith) (by linarith)
    rw [sub_sub_cancel] at w0 w1
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul k1 w1 w0 (by linarith)
  have i3 : IntegrableOn f3 (Set.Ioo 0 T) := by
    refine hint (by fun_prop) fun t ht => ?_
    obtain ⟨t0, u0, a, b, k1, k2⟩ := facts t ht
    obtain ⟨z0, z1, z2⟩ := zb t ht
    obtain ⟨w0, w1⟩ := pw t0 (by linarith) z0 z1 z2
    rw [abs_of_nonneg (mul_nonneg (inv_pos.2 u0).le w0)]
    exact mul_le_mul k1 w1 w0 (by linarith)
  have hsplit : ∫ t in Set.Ioo (0 : ℝ) T,
      nab^[n + 2] (fun s => Nn p s t) s / (-(t * Real.log (1 - t))) =
      (∫ t in Set.Ioo 0 T, f2 t) - (∫ t in Set.Ioo 0 T, f1 t) - ∫ t in Set.Ioo 0 T, f3 t := by
    rw [← integral_sub i2 i1]
    refine Eq.trans ?_ (integral_sub (i2.sub i1) i3)
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [hf1, hf2, hf3, Pi.sub_apply]
    rw [show n + 2 = (n + 1) + 1 by ring, nab_iter_Nn h0 h1 (hsub ht) (n + 1) s, sub_div, sub_div]
  have hTT : 0 < 1 + p * T := by positivity
  have hTb : 0 < 1 - p * T := by nlinarith
  -- the three changes of variables
  have c2 := cov (T := T) (c := 1 - T) (φ := fun t => 1 - t) (φ' := fun _ => -1)
    (ψ := fun x => 1 - x) (G := fun x => Hw (n + 1) s x * Lf x) (f := f2)
    (fun t _ => (hasDerivAt_id' t).const_sub 1) (fun t _ => by ring)
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun x hx => ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, by ring⟩)
    (fun t ht => by
      obtain ⟨t0, u0, a, b, -, -⟩ := facts t ht
      have hl : Real.log (1 - t) ≠ 0 := (Real.log_neg u0 (by linarith)).ne
      simp only [hf2, Hw, Lf, abs_neg, abs_one, one_mul, sub_sub_cancel]
      field_simp; try ring) i2
  have c1 := cov (T := T) (c := (1 + p * T)⁻¹) (φ := fun t => (1 + p * t)⁻¹)
    (φ' := fun t => -p / (1 + p * t) ^ 2) (ψ := fun x => (1 - x) / (p * x))
    (G := fun x => Hw (n + 1) s x * Lf (((1 + p) * x - 1) / (p * x))) (f := f1)
    (fun t ht => by
      obtain ⟨t0, u0, a, b, -, -⟩ := facts t ht
      have := (((hasDerivAt_id' t).const_mul p).const_add 1).fun_inv a.ne'
      exact this.congr_deriv (by ring))
    (fun t ht => by
      obtain ⟨t0, u0, a, b, -, -⟩ := facts t ht
      field_simp; ring)
    (fun t ht => by
      obtain ⟨t0, u0, a, b, -, -⟩ := facts t ht
      exact ⟨inv_strictAnti₀ a (by nlinarith [ht.2]),
        inv_lt_one_of_one_lt₀ (by nlinarith [mul_pos h0 t0])⟩)
    (fun x hx => by
      have x0 : 0 < x := (inv_pos.2 hTT).trans hx.1
      have h2 : 1 < x * (1 + p * T) := by
        have := hx.1; rwa [inv_lt_iff_one_lt_mul₀ hTT] at this
      refine ⟨⟨div_pos (by linarith [hx.2]) (by positivity), ?_⟩, ?_⟩
      · rw [div_lt_iff₀ (by positivity)]; nlinarith
      · field_simp; ring)
    (fun t ht => by
      obtain ⟨t0, u0, a, b, -, -⟩ := facts t ht
      have hl : Real.log (1 - t) ≠ 0 := (Real.log_neg u0 (by linarith)).ne
      have e : ((1 + p) * (1 + p * t)⁻¹ - 1) / (p * (1 + p * t)⁻¹) = 1 - t := by field_simp; ring
      have e2 : 1 - (1 + p * t)⁻¹ = p * t * (1 + p * t)⁻¹ := by field_simp; ring
      simp only [hf1, Hw, Lf]
      rw [e, abs_div, abs_neg, abs_of_pos h0, abs_of_pos (by positivity : 0 < (1 + p * t) ^ 2),
        show n + 2 = (n + 1) + 1 by ring, pow_succ (1 - (1 + p * t)⁻¹) (n + 1)]
      nth_rewrite 3 [e2]
      field_simp; try ring) i1
  have c3 := cov (T := T) (c := (1 - T) / (1 - p * T)) (φ := fun t => (1 - t) / (1 - p * t))
    (φ' := fun t => -(1 - p) / (1 - p * t) ^ 2) (ψ := fun x => (1 - x) / (1 - p * x))
    (G := fun x => Hw (n + 1) s x * Lf ((1 - p) * x / (1 - p * x))) (f := f3)
    (fun t ht => by
      obtain ⟨t0, u0, a, b, -, -⟩ := facts t ht
      have := ((hasDerivAt_id' t).const_sub 1).fun_div
        (((hasDerivAt_id' t).const_mul p).const_sub 1) b.ne'
      exact this.congr_deriv (by ring))
    (fun t ht => by
      obtain ⟨t0, u0, a, b, -, -⟩ := facts t ht
      have h2 : 1 - (1 - t) / (1 - p * t) = (1 - p) * t / (1 - p * t) := by
        rw [osd b.ne']; congr 1; ring
      have h3 : 1 - p * ((1 - t) / (1 - p * t)) = (1 - p) / (1 - p * t) := by
        rw [osm b.ne']; congr 1; ring
      rw [h2, h3]; field_simp)
    (fun t ht => by
      obtain ⟨t0, u0, a, b, -, -⟩ := facts t ht
      refine ⟨?_, by rw [div_lt_one b]; nlinarith⟩
      rw [div_lt_div_iff₀ hTb b]; nlinarith [ht.2])
    (fun x hx => by
      have x0 : 0 < x := (div_pos (by linarith) hTb).trans hx.1
      have hb : 0 < 1 - p * x := by nlinarith [hx.2]
      have h2 : 1 - T < x * (1 - p * T) := by have := hx.1; rwa [div_lt_iff₀ hTb] at this
      refine ⟨⟨div_pos (by linarith [hx.2]) hb, ?_⟩, ?_⟩
      · rw [div_lt_iff₀ hb]; nlinarith
      · have h2 : 1 - (1 - x) / (1 - p * x) = (1 - p) * x / (1 - p * x) := by
          rw [osd hb.ne']; congr 1; ring
        have h3 : 1 - p * ((1 - x) / (1 - p * x)) = (1 - p) / (1 - p * x) := by
          rw [osm hb.ne']; congr 1; ring
        rw [h2, h3]; field_simp)
    (fun t ht => by
      obtain ⟨t0, u0, a, b, -, -⟩ := facts t ht
      have hl : Real.log (1 - t) ≠ 0 := (Real.log_neg u0 (by linarith)).ne
      have h2 : 1 - (1 - t) / (1 - p * t) = (1 - p) * t / (1 - p * t) := by
        rw [osd b.ne']; congr 1; ring
      have h3 : 1 - p * ((1 - t) / (1 - p * t)) = (1 - p) / (1 - p * t) := by
        rw [osm b.ne']; congr 1; ring
      have e : (1 - p) * ((1 - t) / (1 - p * t)) / (1 - p * ((1 - t) / (1 - p * t))) = 1 - t := by
        rw [h3]; field_simp
      simp only [hf3, Hw, Lf]
      rw [e, abs_div, abs_neg, abs_of_pos hq, abs_of_pos (by positivity : 0 < (1 - p * t) ^ 2),
        show n + 2 = (n + 1) + 1 by ring, pow_succ (1 - (1 - t) / (1 - p * t)) (n + 1)]
      nth_rewrite 3 [h2]
      field_simp; try ring) i3
  rw [hsplit, ← c1.2, ← c2.2, ← c3.2]
  -- compare on the common interval
  have s1 : Set.Ioo (1 + p * T)⁻¹ 1 ⊆ Set.Ioo (1 - T) 1 := Set.Ioo_subset_Ioo_left (by
    rw [le_inv_comm₀ (by linarith) hTT, inv_eq_one_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_pos h0 hT0, mul_pos hT0 (mul_pos h0 hT0)])
  have s3 : Set.Ioo ((1 - T) / (1 - p * T)) 1 ⊆ Set.Ioo (1 - T) 1 := Set.Ioo_subset_Ioo_left (by
    rw [le_div_iff₀ hTb]; nlinarith [mul_pos h0 hT0])
  have k3 : ∫ x in Set.Ioo ((1 - T) / (1 - p * T)) 1,
      Hw (n + 1) s x * Lf ((1 - p) * x / (1 - p * x)) =
      ∫ x in Set.Ioo (1 - T) 1, (Set.Ioo ((1 - T) / (1 - p * T)) 1).indicator
        (fun x => Hw (n + 1) s x * Lf ((1 - p) * x / (1 - p * x))) x := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.2 s3]
  have k1 : ∫ x in Set.Ioo (1 + p * T)⁻¹ 1,
      Hw (n + 1) s x * Lf (((1 + p) * x - 1) / (p * x)) =
      ∫ x in Set.Ioo (1 - T) 1, (Set.Ioo (1 + p * T)⁻¹ 1).indicator
        (fun x => Hw (n + 1) s x * Lf (((1 + p) * x - 1) / (p * x))) x := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.2 s1]
  have j1 : IntegrableOn ((Set.Ioo (1 + p * T)⁻¹ 1).indicator
      (fun x => Hw (n + 1) s x * Lf (((1 + p) * x - 1) / (p * x)))) (Set.Ioo (1 - T) 1) :=
    ((integrable_indicator_iff measurableSet_Ioo).2 c1.1).integrableOn
  have j3 : IntegrableOn ((Set.Ioo ((1 - T) / (1 - p * T)) 1).indicator
      (fun x => Hw (n + 1) s x * Lf ((1 - p) * x / (1 - p * x)))) (Set.Ioo (1 - T) 1) :=
    ((integrable_indicator_iff measurableSet_Ioo).2 c3.1).integrableOn
  have hβ1 : β ≤ 1 := hβ.trans (inv_le_one_of_one_le₀ (by linarith))
  have s0 : Set.Ioo α β ⊆ Set.Ioo (1 - T) 1 := Set.Ioo_subset_Ioo hα hβ1
  have k0 : ∫ x in Set.Ioo α β, Hw (n + 1) s x * (Lf x - Lf ((1 - p) * x / (1 - p * x))) =
      ∫ x in Set.Ioo (1 - T) 1, (Set.Ioo α β).indicator
        (fun x => Hw (n + 1) s x * (Lf x - Lf ((1 - p) * x / (1 - p * x)))) x := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.2 s0]
  have i0 : IntegrableOn (fun x => Hw (n + 1) s x * (Lf x - Lf ((1 - p) * x / (1 - p * x))))
      (Set.Ioo α β) := by
    refine Integrable.mono' (c2.1.mono_set s0)
      (by unfold Hw Lf; fun_prop : Measurable fun x => Hw (n + 1) s x *
        (Lf x - Lf ((1 - p) * x / (1 - p * x)))).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_))
    have hx := s0 hx
    have x0 : 0 < x := by linarith [hx.1]
    have hH := Hw_nonneg (n + 1) s x0 hx.2
    obtain ⟨d0, d1⟩ := density_nonneg' h0 h1 x0 hx.2
    rw [Real.norm_of_nonneg (mul_nonneg hH (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hH
  have j0 : IntegrableOn ((Set.Ioo α β).indicator
      (fun x => Hw (n + 1) s x * (Lf x - Lf ((1 - p) * x / (1 - p * x))))) (Set.Ioo (1 - T) 1) :=
    ((integrable_indicator_iff measurableSet_Ioo).2 i0).integrableOn
  rw [k0, k1, k3, sub_sub, ← integral_add j1 j3, le_sub_iff_add_le]
  refine le_trans (integral_add j0 (j1.add j3)).ge ?_
  refine setIntegral_mono_on (j0.add (j1.add j3)) c2.1 measurableSet_Ioo fun x hx => ?_
  have x0 : 0 < x := by linarith [hx.1]
  have hH := Hw_nonneg (n + 1) s x0 hx.2
  obtain ⟨d0, d1⟩ := density_nonneg' h0 h1 x0 hx.2
  have hle3 : (Set.Ioo ((1 - T) / (1 - p * T)) 1).indicator
      (fun x => Hw (n + 1) s x * Lf ((1 - p) * x / (1 - p * x))) x ≤
      Hw (n + 1) s x * Lf ((1 - p) * x / (1 - p * x)) :=
    Set.indicator_le_self' (fun _ _ => mul_nonneg hH d0) x
  simp only [Pi.add_apply]
  by_cases hx0 : x ∈ Set.Ioo α β
  · have hx1 : x ∉ Set.Ioo (1 + p * T)⁻¹ 1 := fun h => by
      have h2 : (1 + p)⁻¹ ≤ (1 + p * T)⁻¹ := inv_anti₀ hTT (by nlinarith)
      linarith [h.1, hx0.2]
    rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hx1, zero_add]
    linarith [mul_sub (Hw (n + 1) s x) (Lf x) (Lf ((1 - p) * x / (1 - p * x)))]
  rw [Set.indicator_of_notMem hx0, zero_add]
  by_cases hx1 : x ∈ Set.Ioo (1 + p * T)⁻¹ 1
  · have hx2 : 1 / (1 + p) < x := by
      refine lt_of_le_of_lt ?_ hx1.1
      rw [one_div]; exact inv_anti₀ hTT (by nlinarith)
    have := density_nonneg h0 h1 x0 hx.2 hx2
    rw [Set.indicator_of_mem hx1]
    nlinarith [mul_le_mul_of_nonneg_left this hH]
  · rw [Set.indicator_of_notMem hx1, zero_add]
    exact hle3.trans (mul_le_mul_of_nonneg_left d1 hH)

/-- Differences of order at least two of `g_p` dominate the density on `(α,β)`. -/
theorem gfun_diff_lower (h0 : 0 < p) (h1 : p < 1) {α β : ℝ} (hα : 0 < α) (hβ : β ≤ (1 + p)⁻¹)
    (n s : ℕ) :
    ∫ x in Set.Ioo α β, Hw (n + 1) s x * (Lf x - Lf ((1 - p) * x / (1 - p * x))) ≤
      nab^[n + 2] (gfun p) s := by
  obtain ⟨hi, he⟩ := gfun_iter h0 h1 (n + 2) s
  rw [he]
  have hU : ⋃ k : ℕ, Set.Ioo (0 : ℝ) (1 - 1 / ((k : ℝ) + 2)) = Set.Ioo 0 1 := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨k, a, b⟩
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      exact ⟨a, by linarith⟩
    · rintro ⟨a, b⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 b)
      refine ⟨k, a, ?_⟩
      have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by gcongr; norm_num
      linarith
  have hm : Monotone fun k : ℕ => Set.Ioo (0 : ℝ) (1 - 1 / ((k : ℝ) + 2)) := by
    intro a b hab
    apply Set.Ioo_subset_Ioo_right
    have : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) := by gcongr
    linarith
  have ht := tendsto_setIntegral_of_monotone (μ := volume) (fun k => measurableSet_Ioo) hm
    (by rw [hU]; exact hi)
  rw [hU] at ht
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hα
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 := Nat.cast_nonneg (α := ℝ) K
  refine trunc_lower h0 h1 n s ?_ ?_ ?_ hβ
  · have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith
    linarith
  · have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  · have : 1 / ((k : ℝ) + 2) ≤ 1 / ((K : ℝ) + 1) := by gcongr; linarith
    linarith

/-- **Differences of order at least two of `g_p` are nonnegative**, including at `s = 0`. -/
theorem gfun_diff_nonneg (h0 : 0 < p) (h1 : p < 1) (n s : ℕ) : 0 ≤ nab^[n + 2] (gfun p) s := by
  have h2 : 0 < (1 + p)⁻¹ := by positivity
  have := gfun_diff_lower h0 h1 h2 le_rfl n s
  simpa using this

/-! ### The dual data -/

lemma bfun_zero (p : ℝ) : bfun p 0 = 0 := by simp [bfun, gfun, Nn]

lemma bfun_nab2 (p : ℝ) : nab (nab (bfun p)) = nab (nab (gfun p)) := by
  funext s; simp only [nab, bfun]; push_cast; ring

lemma bfun_row (h0 : 0 < p) (h1 : p < 1) (r : ℕ) :
    ∃ h : ℝ, HasSum (fun s => W p r s * Real.log (W p r s)) h ∧
      HasSum (fun s => W p r s * bfun p (s + 1)) h := by
  have hq : 0 < 1 - p := by linarith
  obtain ⟨m, a1, a2⟩ := cr_identity h0 h1 r
  have hW := W_hasSum h0 h1 r
  have hM := W_mean h0 h1 r
  refine ⟨m - ((r + 1 : ℕ) : ℝ) / (1 - p) * Real.binEntropy p, ?_, ?_⟩
  · have h := (a1.add (hW.mul_right (((r + 1 : ℕ) : ℝ) * Real.log (1 - p)))).add
      ((hM.sub (hW.mul_right ((r + 1 : ℕ) : ℝ))).mul_right (Real.log p))
    have e : m + 1 * (((r + 1 : ℕ) : ℝ) * Real.log (1 - p)) +
        (((r + 1 : ℕ) : ℝ) / (1 - p) - 1 * ((r + 1 : ℕ) : ℝ)) * Real.log p =
        m - ((r + 1 : ℕ) : ℝ) / (1 - p) * Real.binEntropy p := by
      rw [Real.binEntropy, Real.log_inv, Real.log_inv]; field_simp; ring
    rw [e] at h
    refine h.congr_fun fun s => ?_
    by_cases hs : r ≤ s
    · have hc : (0 : ℝ) < s.choose r := by exact_mod_cast Nat.choose_pos hs
      have : Real.log (W p r s) = Real.log (s.choose r) + ((r + 1 : ℕ) : ℝ) * Real.log (1 - p) +
          (((s + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)) * Real.log p := by
        rw [W_eq hs, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          Nat.cast_sub hs]
        push_cast; ring
      rw [this]; ring
    · rw [W_zero (by omega)]; simp
  · have h := a2.sub (hM.mul_right (Real.binEntropy p))
    refine h.congr_fun fun s => ?_
    unfold bfun; ring

lemma bfun_anti (h0 : 0 < p) (h1 : p < 1) (s : ℕ) : 0 ≤ nab (bfun p) s := by
  by_contra hneg
  push_neg at hneg
  set δ := -nab (bfun p) s with hδ
  have hδ0 : 0 < δ := by linarith
  have hconv : Antitone (nab (bfun p)) := antitone_nat_of_succ_le fun k => by
    have h2 := gfun_diff_nonneg h0 h1 0 k
    have h3 : nab^[0 + 2] (gfun p) k = nab (nab (bfun p)) k := by rw [bfun_nab2]; rfl
    rw [h3] at h2
    have : nab (nab (bfun p)) k = nab (bfun p) k - nab (bfun p) (k + 1) := rfl
    linarith
  have hgrow : ∀ k : ℕ, bfun p s + δ * k ≤ bfun p (s + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := hconv (Nat.le_add_right s k)
      have h3 : nab (bfun p) (s + k) = bfun p (s + k) - bfun p (s + k + 1) := rfl
      rw [← add_assoc]; push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (-bfun p s / δ)
  rw [div_lt_iff₀ hδ0] at hk
  obtain ⟨h, a1, a2⟩ := bfun_row h0 h1 (s + k)
  have h2 : h ≤ 0 := hasSum_le (fun j => mul_nonpos_of_nonneg_of_nonpos
    (W_nonneg h0 h1 _ j) (Real.log_nonpos (W_nonneg h0 h1 _ j)
      (InfoTheory.Known.Certificates.BinaryDuplicationChannel.dupRunTrans_le_one h0.le h1 _ j)))
    a1 hasSum_zero
  have h3 := hasSum_le (fun j => ?_) ((W_hasSum h0 h1 (s + k)).mul_right (bfun p s + δ * k)) a2
  · nlinarith
  · by_cases hj : s + k ≤ j
    · apply mul_le_mul_of_nonneg_left _ (W_nonneg h0 h1 _ j)
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      have := hgrow (k + i + 1)
      rw [show s + k + i + 1 = s + (k + i + 1) by ring]
      push_cast at this
      nlinarith [Nat.cast_nonneg (α := ℝ) i, mul_nonneg hδ0.le (Nat.cast_nonneg (α := ℝ) i)]
    · rw [W_zero (by omega)]; simp

/-- **`e^{b_p}` is completely monotone.** -/
theorem bfun_cm (h0 : 0 < p) (h1 : p < 1) : CM (fun s => Real.exp (bfun p s)) := by
  apply CM.exp
  intro j s
  rcases j with _ | j
  · exact bfun_anti h0 h1 s
  · have := gfun_diff_nonneg h0 h1 j s
    rw [Function.iterate_add_apply] at this
    rw [Function.iterate_succ_apply, bfun_nab2]
    exact this

lemma bfun_step (h0 : 0 < p) (h1 : p ≤ 1 / 2) : -Real.binEntropy p ≤ bfun p 2 - bfun p 1 := by
  have h1' : p < 1 := by linarith
  have h2 : gfun p 1 ≤ gfun p 2 := by
    refine setIntegral_mono_on (Nn_int h0 h1' 1) (Nn_int h0 h1' 2) measurableSet_Ioo fun t ht => ?_
    have hd := den_pos ht
    apply div_le_div_of_nonneg_right _ hd.le
    have h3 := Nn_succ h0 h1' ht 0
    obtain ⟨t0, t1⟩ := ht
    have hpt : p * t < 1 := by nlinarith
    have hx : 0 < p * t := by positivity
    have a : 1 - 2 * (p * t) ≤ (1 + p * t)⁻¹ ^ 2 := by
      rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_pos hx hx, mul_pos hx (mul_pos hx hx)]
    have b : 1 + 2 * (p * t) ≤ (1 - p * t)⁻¹ ^ 2 := by
      rw [inv_pow, ← one_div, le_div_iff₀ (by nlinarith)]
      nlinarith [mul_pos hx hx, mul_pos hx (mul_pos hx hx)]
    have c1 := mul_le_mul_of_nonneg_left a h0.le
    have c2 := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 1 - p)
    have c3 : 0 ≤ p * t * (1 - 2 * p) := mul_nonneg hx.le (by linarith)
    simp only [zero_add, pow_zero, one_mul] at h3
    have : 0 ≤ t * (p * (1 + p * t)⁻¹ ^ 2 + ((1 - p) * (1 - p * t)⁻¹ ^ 2 - 1)) :=
      mul_nonneg t0.le (by nlinarith)
    linarith
  unfold bfun; push_cast; linarith

/-- The Cheraghchi--Ribeiro function supplies dual data for every `p`. -/
theorem dualData (h0 : 0 < p) (h1 : p < 1) : ∃ μ : Measure ℝ, DualData p (bfun p) μ := by
  obtain ⟨μ, a1, a2, a3⟩ := hausdorff (bfun_cm h0 h1) (by simp [bfun_zero])
  exact ⟨μ, a1, a2, a3, bfun_row h0 h1, bfun_step h0⟩

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
