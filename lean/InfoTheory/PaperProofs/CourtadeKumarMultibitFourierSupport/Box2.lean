import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Box1

/-!
# The range `2.1 ≤ v ≤ 2.22`: two coordinates with `|w_i| > 1`

When exactly two coordinates `j, k` have `|w_i| > 1`, write `P = c_j c_k P_r` and
`Q = q_j q_k Q_r`, and bound the factors in terms of `v_r = ∑_{i ≠ j,k} w_i²`.
`Box2` packages a box in `(v, v_r)` with its rational certificate.
-/

open Real

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

/-! ### Scalar lemmas -/

/-- Exact minimum of the convex quadratic `aP² + bP + c` on `[0,p]`. -/
def quadLo (a b c p : ℚ) : ℚ :=
  if 2 * a * p + b ≤ 0 then a * p ^ 2 + b * p + c
  else if 0 ≤ b then c else c - b ^ 2 / (4 * a)

theorem quadLo_le {a b c p : ℚ} (ha : 0 < a) {P : ℝ} (hP0 : 0 ≤ P) (hPp : P ≤ p) :
    (quadLo a b c p : ℝ) ≤ a * P ^ 2 + b * P + c := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  unfold quadLo
  split_ifs with h1 h2
  · have h1' : 2 * (a:ℝ) * p + b ≤ 0 := by exact_mod_cast h1
    push_cast
    have hneg : (0:ℝ) ≤ -(a * (P + p) + b) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hPp) hneg]
  · have h2' : (0:ℝ) ≤ b := by exact_mod_cast h2
    push_cast; nlinarith [sq_nonneg P, mul_nonneg h2' hP0]
  · push_cast
    have e : (a:ℝ) * P ^ 2 + b * P + c - (c - b ^ 2 / (4 * a)) =
        a * (P + b / (2 * a)) ^ 2 := by field_simp; ring
    have := mul_nonneg ha'.le (sq_nonneg ((P:ℝ) + b / (2 * a)))
    linarith

theorem cos_half_abs (x : ℝ) : Real.cos (π * x / 2) = Real.cos (π * |x| / 2) := by
  rw [← Real.cos_abs (π * x / 2), abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]

theorem cos_full_abs (x : ℝ) : Real.cos (π * x) = Real.cos (π * |x|) := by
  rw [← Real.cos_abs (π * x), abs_mul, abs_of_pos Real.pi_pos]

/-- For `1 < |x|, |y|` and `(|x|+|y|)/2 ≤ u ≤ 2`:
`cos(πx/2) cos(πy/2) ≤ sin²(π(u-1)/2)`. -/
theorem cc_le {x y u : ℝ} (hx : 1 < |x|) (hy : 1 < |y|) (hu : (|x| + |y|) / 2 ≤ u)
    (hu2 : u ≤ 2) (hx2 : |x| ≤ 2) (hy2 : |y| ≤ 2) :
    Real.cos (π * x / 2) * Real.cos (π * y / 2) ≤ Real.sin (π * (u - 1) / 2) ^ 2 := by
  have hpi := Real.pi_pos
  set a := π * (|x| - 1) / 2
  set b := π * (|y| - 1) / 2
  have hca : Real.cos (π * x / 2) = - Real.sin a := by
    rw [cos_half_abs, show π * |x| / 2 = a + π / 2 by simp only [a]; ring, Real.cos_add_pi_div_two]
  have hcb : Real.cos (π * y / 2) = - Real.sin b := by
    rw [cos_half_abs, show π * |y| / 2 = b + π / 2 by simp only [b]; ring, Real.cos_add_pi_div_two]
  rw [hca, hcb, neg_mul_neg]
  have hprod : Real.sin a * Real.sin b = (Real.cos (a - b) - Real.cos (a + b)) / 2 := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have hhalf : (1 - Real.cos (a + b)) / 2 = Real.sin ((a + b) / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, show 2 * ((a + b) / 2) = a + b by ring]; ring
  have h1 : Real.sin a * Real.sin b ≤ Real.sin ((a + b) / 2) ^ 2 := by
    rw [hprod, ← hhalf]; linarith [Real.cos_le_one (a - b)]
  have ha0 : 0 ≤ a := by simp only [a]; nlinarith
  have hb0 : 0 ≤ b := by simp only [b]; nlinarith
  have hab : (a + b) / 2 ≤ π * (u - 1) / 2 := by
    simp only [a, b]; nlinarith
  have hs0 : 0 ≤ Real.sin ((a + b) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by nlinarith)
  have hmono : Real.sin ((a + b) / 2) ≤ Real.sin (π * (u - 1) / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) hab
  calc Real.sin a * Real.sin b ≤ Real.sin ((a + b) / 2) ^ 2 := h1
    _ ≤ Real.sin (π * (u - 1) / 2) ^ 2 := pow_le_pow_left₀ hs0 hmono 2

/-- For `1 < |x| ≤ am ≤ 3/2`: `cos(π(am-1)) ≤ cos(πx) · (-1)`-type bound in product form. -/
theorem qq_ge {x y am : ℝ} (hx : 1 < |x|) (hxa : |x| ≤ am) (hy : 1 < |y|) (hya : |y| ≤ am)
    (ham : am ≤ 3 / 2) :
    Real.cos (π * (am - 1)) ^ 2 ≤ Real.cos (π * x) * Real.cos (π * y) ∧
      Real.cos (π * x) * Real.cos (π * y) ≤ 1 := by
  have hpi := Real.pi_pos
  have hx' : Real.cos (π * x) = - Real.cos (π * (|x| - 1)) := by
    rw [cos_full_abs, show π * |x| = π * (|x| - 1) + π by ring, Real.cos_add_pi]
  have hy' : Real.cos (π * y) = - Real.cos (π * (|y| - 1)) := by
    rw [cos_full_abs, show π * |y| = π * (|y| - 1) + π by ring, Real.cos_add_pi]
  have hc0 : 0 ≤ Real.cos (π * (am - 1)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hcx : Real.cos (π * (am - 1)) ≤ Real.cos (π * (|x| - 1)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
  have hcy : Real.cos (π * (am - 1)) ≤ Real.cos (π * (|y| - 1)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)
  constructor
  · rw [hx', hy', neg_mul_neg, sq]
    exact mul_le_mul hcx hcy hc0 (hc0.trans hcx)
  · have := abs_le.mp (Real.abs_cos_le_one (π * x))
    have := abs_le.mp (Real.abs_cos_le_one (π * y))
    calc Real.cos (π * x) * Real.cos (π * y) ≤ |Real.cos (π * x) * Real.cos (π * y)| :=
          le_abs_self _
      _ = |Real.cos (π * x)| * |Real.cos (π * y)| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- `Q_r ≥ 2 P_r² - 1` when all `|w_i| ≤ 1/2`. -/
theorem prod_cos_ge_two_sq {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (h : ∀ i ∈ s, |w i| ≤ 1 / 2) :
    2 * (∏ i ∈ s, Real.cos (π * w i / 2)) ^ 2 - 1 ≤ ∏ i ∈ s, Real.cos (π * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hwa := h a (Finset.mem_insert_self a s)
    set A := (∏ i ∈ s, Real.cos (π * w i / 2)) ^ 2
    have hA1 : A ≤ 1 := by
      simp only [A]; rw [← Finset.prod_pow]
      exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) (fun i _ => by
        rw [sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one _)
    set x := Real.cos (π * w a / 2) ^ 2
    have hx1 : x ≤ 1 := by simp only [x]; rw [sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one _
    have hca : Real.cos (π * w a) = 2 * x - 1 := by
      simp only [x]; rw [cos_half_sq]; ring
    have hca0 : 0 ≤ Real.cos (π * w a) := by
      rw [cos_full_abs]
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> nlinarith [Real.pi_pos, abs_nonneg (w a)]
    rw [hca] at hca0 ⊢
    have e : 2 * (Real.cos (π * w a / 2) * ∏ i ∈ s, Real.cos (π * w i / 2)) ^ 2 - 1 =
        2 * x * A - 1 := by simp only [x, A]; ring
    rw [e]
    have h1 : (2 * x - 1) * (2 * A - 1) ≤ (2 * x - 1) * ∏ i ∈ s, Real.cos (π * w i) :=
      mul_le_mul_of_nonneg_left ih' hca0
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hA1)]

theorem abs_prod_cos_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∏ i ∈ s, Real.cos (f i)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)

/-- `Q_r ≥ cos(π √v_r)` when `1/4 ≤ v_r ≤ 1`. -/
theorem prod_cos_ge_cos_sqrt {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (h14 : 1 / 4 ≤ ∑ i ∈ s, w i ^ 2) (h1 : ∑ i ∈ s, w i ^ 2 ≤ 1) :
    Real.cos (π * Real.sqrt (∑ i ∈ s, w i ^ 2)) ≤ ∏ i ∈ s, Real.cos (π * w i) := by
  classical
  have hpi := Real.pi_pos
  set vr := ∑ i ∈ s, w i ^ 2
  have hsq0 : 1 / 2 ≤ Real.sqrt vr := by
    rw [show (1:ℝ)/2 = Real.sqrt (1/4) by
      rw [show (1:ℝ)/4 = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h14
  have hsq1 : Real.sqrt vr ≤ 1 := by rw [Real.sqrt_le_one]; exact h1
  have hγ : Real.cos (π * Real.sqrt vr) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  by_cases hQ : 0 ≤ ∏ i ∈ s, Real.cos (π * w i)
  · linarith
  push_neg at hQ
  obtain ⟨i, hi, hneg⟩ : ∃ i ∈ s, Real.cos (π * w i) < 0 := by
    by_contra hall; push_neg at hall
    exact absurd (Finset.prod_nonneg hall) (not_le.mpr hQ)
  have hwi : w i ^ 2 ≤ vr := Finset.single_le_sum (fun j _ => sq_nonneg (w j)) hi
  have habs : |w i| ≤ Real.sqrt vr := by
    rw [← Real.sqrt_sq (abs_nonneg (w i)), sq_abs]; exact Real.sqrt_le_sqrt hwi
  have hbig : 1 / 2 < |w i| := by
    by_contra hle; push_neg at hle
    have : 0 ≤ Real.cos (π * w i) := by
      rw [cos_full_abs]
      apply Real.cos_nonneg_of_mem_Icc; constructor <;> nlinarith [abs_nonneg (w i)]
    linarith
  have hQi : |∏ j ∈ s, Real.cos (π * w j)| ≤ |Real.cos (π * w i)| := by
    rw [← Finset.mul_prod_erase s _ hi, abs_mul]
    have := abs_prod_cos_le_one (s.erase i) (fun j => π * w j)
    calc |Real.cos (π * w i)| * |∏ j ∈ s.erase i, Real.cos (π * w j)|
        ≤ |Real.cos (π * w i)| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := mul_one _
  have hci : |Real.cos (π * w i)| ≤ - Real.cos (π * Real.sqrt vr) := by
    rw [abs_of_neg hneg, cos_full_abs]
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := π * |w i|) (y := π * Real.sqrt vr)
      (by nlinarith [abs_nonneg (w i)]) (by nlinarith) (by nlinarith)
    linarith
  have := neg_abs_le (∏ j ∈ s, Real.cos (π * w j))
  linarith

/-! ### Decomposition along two coordinates -/

theorem prod_split2 {n : ℕ} (f : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) :
    ∏ i, f i = f j * f k * ∏ i ∈ (Finset.univ.erase j).erase k, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) f
      (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  ring

theorem sum_split2 {n : ℕ} (f : Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) :
    ∑ i, f i = f j + f k + ∑ i ∈ (Finset.univ.erase j).erase k, f i := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) f
      (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  ring

/-! ### Two-parameter boxes -/

/-- A box `[v₁,v₂] × [r₁,r₂]` in `(v, v_r)` with its certificate constants. -/
structure Box2 where
  v1 : ℚ
  v2 : ℚ
  r1 : ℚ
  r2 : ℚ
  am : ℚ
  smax : ℚ
  s : ℚ
  C : ℚ
  pmax : ℚ
  qlo : ℚ
  s2 : ℚ
  kind : ℕ

theorem small_of_sum_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) {i : ι} (hi : i ∈ s)
    (h : ∑ j ∈ s, w j ^ 2 ≤ 1 / 4) : |w i| ≤ 1 / 2 := by
  have hwi : w i ^ 2 ≤ ∑ j ∈ s, w j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (w j)) hi
  have : |w i| ^ 2 ≤ (1 / 2) ^ 2 := by rw [sq_abs]; linarith
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by norm_num)).mp this

theorem delta_kind1 {qq Qr Pr : ℝ} {C pmax qlo : ℚ} (hqlo : (qlo : ℝ) ≤ qq) (hqq1 : qq ≤ 1)
    (hqq0 : 0 ≤ qq) (hq0 : 0 < qlo) (hPr0 : 0 ≤ Pr) (hPr : Pr ≤ pmax)
    (hQr : 2 * Pr ^ 2 - 1 ≤ Qr) :
    ((min (quadLo (2 * qlo) (-12 * C) (1 - qlo) pmax) (quadLo 2 (-12 * C) 0 pmax) : ℚ) : ℝ) ≤
      1 + qq * Qr - 12 * C * Pr := by
  have hA := quadLo_le (a := 2 * qlo) (b := -12 * C) (c := 1 - qlo) (by linarith) hPr0 hPr
  have hB := quadLo_le (a := 2) (b := -12 * C) (c := 0) (by norm_num) hPr0 hPr
  push_cast at hA hB ⊢
  have hqQ : qq * (2 * Pr ^ 2 - 1) ≤ qq * Qr := mul_le_mul_of_nonneg_left hQr hqq0
  rcases le_total (2 * Pr ^ 2 - 1) 0 with hneg | hpos
  · have : 1 * (2 * Pr ^ 2 - 1) ≤ qq * (2 * Pr ^ 2 - 1) :=
      mul_le_mul_of_nonpos_right hqq1 hneg
    have := min_le_right (quadLo (2 * qlo) (-12 * C) (1 - qlo) pmax : ℝ)
      (quadLo 2 (-12 * C) 0 pmax : ℝ)
    linarith
  · have : (qlo : ℝ) * (2 * Pr ^ 2 - 1) ≤ qq * (2 * Pr ^ 2 - 1) :=
      mul_le_mul_of_nonneg_right hqlo hpos
    have := min_le_left (quadLo (2 * qlo) (-12 * C) (1 - qlo) pmax : ℝ)
      (quadLo 2 (-12 * C) 0 pmax : ℝ)
    linarith

theorem delta_kind2 {qq Qr Pr : ℝ} {C pmax s2 : ℚ} (hqq0 : 0 ≤ qq) (hqq1 : qq ≤ 1)
    (hC0 : (0 : ℝ) ≤ C) (hPr0 : 0 ≤ Pr) (hPr : Pr ≤ pmax)
    (hQ : ∃ γ : ℝ, γ ≤ Qr ∧ γ ≤ 0 ∧ (cosPiLo s2 : ℝ) ≤ γ) :
    ((1 + cosPiLo s2 - 12 * C * pmax : ℚ) : ℝ) ≤ 1 + qq * Qr - 12 * C * Pr := by
  obtain ⟨γ, hγQ, hγ0, hcl⟩ := hQ
  have h1 : qq * γ ≤ qq * Qr := mul_le_mul_of_nonneg_left hγQ hqq0
  have h2 : 1 * γ ≤ qq * γ := mul_le_mul_of_nonpos_right hqq1 hγ0
  have h3 : (C : ℝ) * Pr ≤ C * pmax := mul_le_mul_of_nonneg_left hPr hC0
  push_cast
  linarith

theorem delta_kind3 {qq Qr Pr : ℝ} {C pmax : ℚ} (hqq0 : 0 ≤ qq) (hqq1 : qq ≤ 1)
    (hC0 : (0 : ℝ) ≤ C) (hPr0 : 0 ≤ Pr) (hPr : Pr ≤ pmax) (hQr : -1 ≤ Qr) :
    ((-12 * C * pmax : ℚ) : ℝ) ≤ 1 + qq * Qr - 12 * C * Pr := by
  have h1 : qq * (-1) ≤ qq * Qr := mul_le_mul_of_nonneg_left hQr hqq0
  have h3 : (C : ℝ) * Pr ≤ C * pmax := mul_le_mul_of_nonneg_left hPr hC0
  push_cast
  linarith

/-- The `Q_r` bound used for boxes of kind 2. -/
theorem qr_kind2 {ι : Type*} (R : Finset ι) (w : ι → ℝ) {s2 r1 r2 : ℚ} (hs20 : 0 ≤ s2)
    (hs21 : s2 ≤ 1) (hrs2 : (r2 : ℝ) ≤ (s2 : ℝ) ^ 2) (hr14 : ((1 / 4 : ℚ) : ℝ) ≤ r1)
    (hr10 : (0 : ℝ) ≤ r1) (hr1 : (r1 : ℝ) ≤ ∑ i ∈ R, w i ^ 2) (hr2 : ∑ i ∈ R, w i ^ 2 ≤ r2) :
    ∃ γ : ℝ, γ ≤ ∏ i ∈ R, Real.cos (π * w i) ∧ γ ≤ 0 ∧ (cosPiLo s2 : ℝ) ≤ γ := by
  have hpi := Real.pi_pos
  set vr := ∑ i ∈ R, w i ^ 2
  push_cast at hr14
  have hr14' : (1 / 4 : ℝ) ≤ vr := by linarith
  have hs21' : (s2 : ℝ) ≤ 1 := by exact_mod_cast hs21
  have hs20' : (0 : ℝ) ≤ s2 := by exact_mod_cast hs20
  have hvr1 : vr ≤ 1 := by nlinarith
  have hsq : Real.sqrt vr ≤ s2 := by rw [Real.sqrt_le_left hs20']; linarith
  have hsq0 : (1 / 2 : ℝ) ≤ Real.sqrt vr := by
    rw [show (1:ℝ)/2 = Real.sqrt (1/4) by
      rw [show (1:ℝ)/4 = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hr14'
  refine ⟨Real.cos (π * Real.sqrt vr), prod_cos_ge_cos_sqrt R w hr14' hvr1, ?_, ?_⟩
  · exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  · have hγ : Real.cos (π * s2) ≤ Real.cos (π * Real.sqrt vr) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    have hcl := cosPiLo_le hs20
    linarith

namespace Box2

/-- The certified lower bound for `Δ` on the box. -/
def D (b : Box2) : ℚ :=
  if b.kind = 1 then
    min (quadLo (2 * b.qlo) (-12 * b.C) (1 - b.qlo) b.pmax) (quadLo 2 (-12 * b.C) 0 b.pmax)
  else if b.kind = 2 then 1 + cosPiLo b.s2 - 12 * b.C * b.pmax
  else -12 * b.C * b.pmax

/-- The rational checks (all decided by kernel evaluation). -/
@[reducible] def ok (b : Box2) (mu : ℚ) : Prop :=
  2 ≤ b.v1 ∧ b.v1 ≤ b.v2 ∧ 4 ≤ b.am * (b.v1 + 1) ∧ b.am < 3 / 2 ∧
  16 * b.v1 ≤ b.smax * (b.v1 + 1) ^ 2 ∧ 0 ≤ b.r1 ∧ b.r1 ≤ b.r2 ∧
  ((b.r2 * (b.v2 + 1) ^ 2 < 16 * (b.v1 - 2) ∨ b.smax - b.r1 ≤ 2) ∨
   (0 ≤ b.s ∧ b.smax - b.r1 ≤ 2 * b.s ^ 2 ∧ 1 ≤ min b.s b.am ∧
    (1 - cosPiLo (min b.s b.am - 1)) / 2 ≤ b.C ∧ 0 ≤ b.pmax ∧
    1 ≤ b.pmax * (expTay (PL ^ 2 * b.r1 / 8) 24).2 ∧
    mu ≤ bonusLo b.v1 b.v2 + Kc b.v2 * min b.D 0 ∧
    ((b.kind = 1 ∧ b.r2 ≤ 1 / 4 ∧ 0 < b.qlo ∧ 0 ≤ cosPiLo (b.am - 1) ∧
        b.qlo ≤ cosPiLo (b.am - 1) ^ 2) ∨
     (b.kind = 2 ∧ 1 / 4 ≤ b.r1 ∧ 0 ≤ b.s2 ∧ b.s2 ≤ 1 ∧ b.r2 ≤ b.s2 ^ 2) ∨
     (b.kind = 3 ∧ 1 ≤ b.r1))))

set_option maxHeartbeats 1000000 in
/-- **Soundness of a two-parameter box.** -/
theorem sound (b : Box2) {mu : ℚ} (hb : b.ok mu) {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, |m i| ≤ 1) {v : ℝ} (hv : ∑ i, m i ^ 2 = v) (h1 : (b.v1 : ℝ) ≤ v)
    (h2 : v ≤ b.v2) {j k : Fin n} (hjk : j ≠ k) (hj : 1 < |αv v * m j|)
    (hk : 1 < |αv v * m k|)
    (hr : ∀ i ∈ (Finset.univ.erase j).erase k, |αv v * m i| ≤ 1)
    (hr1 : (b.r1 : ℝ) ≤ ∑ i ∈ (Finset.univ.erase j).erase k, (αv v * m i) ^ 2)
    (hr2 : ∑ i ∈ (Finset.univ.erase j).erase k, (αv v * m i) ^ 2 ≤ b.r2) :
    (mu : ℝ) ≤ Mvw v (fun i => αv v * m i) := by
  have hpi := Real.pi_pos
  set w : Fin n → ℝ := fun i => αv v * m i with hw_def
  set R := (Finset.univ.erase j).erase k
  set vr := ∑ i ∈ R, w i ^ 2
  obtain ⟨hv1, -, ham, ham32, hsmax, hr10, -, hcase⟩ := hb
  have hv1' : (2 : ℝ) ≤ b.v1 := by exact_mod_cast hv1
  have ham' : (4 : ℝ) ≤ b.am * (b.v1 + 1) := by exact_mod_cast ham
  have ham32' : (b.am : ℝ) < 3 / 2 := by
    have := qcast_lt ham32; push_cast at this; exact this
  have hsmax' : 16 * (b.v1 : ℝ) ≤ b.smax * (b.v1 + 1) ^ 2 := by exact_mod_cast hsmax
  have hα0 := alpha_pos (v := v) (by linarith)
  have hα := alpha_le (by linarith) h1 ham'
  have hwα : ∀ i, |w i| ≤ αv v := fun i => by
    simp only [hw_def]; rw [abs_mul, abs_of_pos hα0]
    calc αv v * |m i| ≤ αv v * 1 := mul_le_mul_of_nonneg_left (hm i) hα0.le
      _ = _ := mul_one _
  have hsw : ∑ i, w i ^ 2 = 16 * v / (v + 1) ^ 2 := sum_w_sq m hv
  have hsplit : ∑ i, w i ^ 2 = w j ^ 2 + w k ^ 2 + vr := sum_split2 (fun i => w i ^ 2) hjk
  have hswle : ∑ i, w i ^ 2 ≤ b.smax := by rw [hsw]; exact sw_le (by linarith) h1 hsmax'
  have hj2 : 1 < w j ^ 2 := by rw [← sq_abs]; nlinarith
  have hk2 : 1 < w k ^ 2 := by rw [← sq_abs]; nlinarith
  rcases hcase with hinf | ⟨hs0, hs2, hsp1, hC, hp0, hp, hmu, hkind⟩
  · -- infeasible boxes
    exfalso
    rcases hinf with hlow | hsm
    · have hlow' : (b.r2 : ℝ) * (b.v2 + 1) ^ 2 < 16 * (b.v1 - 2) := by exact_mod_cast hlow
      have hjα : w j ^ 2 ≤ αv v ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwα j) 2
      have hkα : w k ^ 2 ≤ αv v ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwα k) 2
      have hα2 : αv v ^ 2 = 16 / (v + 1) ^ 2 := by unfold αv; rw [div_pow]; norm_num
      have hvr : 16 * (v - 2) / (v + 1) ^ 2 ≤ vr := by
        have : 16 * (v - 2) / (v + 1) ^ 2 = 16 * v / (v + 1) ^ 2 - 2 * (16 / (v + 1) ^ 2) := by
          ring
        rw [this, ← hα2, ← hsw]; linarith
      have hmono : 16 * ((b.v1 : ℝ) - 2) / ((b.v2 : ℝ) + 1) ^ 2 ≤ 16 * (v - 2) / (v + 1) ^ 2 := by
        apply div_le_div₀ (by nlinarith) (by nlinarith) (pow_pos (by linarith) 2)
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have : 16 * ((b.v1 : ℝ) - 2) / ((b.v2 : ℝ) + 1) ^ 2 ≤ b.r2 := by linarith
      rw [div_le_iff₀ (pow_pos (by linarith) 2)] at this
      linarith
    · have hsm' : (b.smax : ℝ) - b.r1 ≤ 2 := by exact_mod_cast hsm
      linarith
  -- feasible boxes
  have hs0' : (0 : ℝ) ≤ b.s := by exact_mod_cast hs0
  have hs2' : (b.smax : ℝ) - b.r1 ≤ 2 * b.s ^ 2 := by exact_mod_cast hs2
  have hsp1' : (1 : ℝ) ≤ min (b.s : ℝ) b.am := by exact_mod_cast hsp1
  have hp0' : (0 : ℝ) ≤ b.pmax := by exact_mod_cast hp0
  -- the bound on c_j c_k
  have hu : (|w j| + |w k|) / 2 ≤ min (b.s : ℝ) b.am := by
    apply le_min
    · by_contra hlt; push_neg at hlt
      have h3 : ((|w j| + |w k|) / 2) ^ 2 ≤ (w j ^ 2 + w k ^ 2) / 2 := by
        rw [← sq_abs (w j), ← sq_abs (w k)]; nlinarith [sq_nonneg (|w j| - |w k|)]
      nlinarith
    · linarith [hwα j, hwα k]
  have hcc : Real.cos (π * w j / 2) * Real.cos (π * w k / 2) ≤ b.C := by
    have := cc_le hj hk hu (by linarith [min_le_right (b.s : ℝ) b.am])
      (by linarith [hwα j]) (by linarith [hwα k])
    have hsin := sin_sq_le_of_cosPiLo (t := min b.s b.am - 1) (by linarith)
    have hC' : (((1 - cosPiLo (min b.s b.am - 1)) / 2 : ℚ) : ℝ) ≤ b.C := by exact_mod_cast hC
    push_cast at hsin hC' this
    linarith
  have hC0 : (0 : ℝ) ≤ b.C := by
    have hsin := sin_sq_le_of_cosPiLo (t := min b.s b.am - 1) (by linarith)
    have hC' : (((1 - cosPiLo (min b.s b.am - 1)) / 2 : ℚ) : ℝ) ≤ b.C := by exact_mod_cast hC
    linarith [sq_nonneg (Real.sin (π * ((min b.s b.am - 1 : ℚ) : ℝ) / 2))]
  -- the bound on q_j q_k
  have hamR : (b.am : ℝ) ≤ 3 / 2 := ham32'.le
  obtain ⟨hqq_lo, hqq_hi⟩ := qq_ge hj ((hwα j).trans hα) hk ((hwα k).trans hα) hamR
  have hqq0 : 0 ≤ Real.cos (π * w j) * Real.cos (π * w k) := le_trans (sq_nonneg _) hqq_lo
  -- the remaining product P_r
  have hPr0 : 0 ≤ ∏ i ∈ R, Real.cos (π * w i / 2) :=
    Finset.prod_nonneg fun i hi => cos_half_nonneg (hr i hi)
  have hPr : ∏ i ∈ R, Real.cos (π * w i / 2) ≤ b.pmax := by
    refine (prod_cos_half_le w R hr).trans ?_
    apply exp_neg_le 24 (by positivity) _ hp0 hp
    push_cast
    have := mul_le_mul PL_sq_le_pi_sq hr1 (by exact_mod_cast hr10) (sq_nonneg π)
    linarith
  -- assemble Δ
  set cc := Real.cos (π * w j / 2) * Real.cos (π * w k / 2)
  set qq := Real.cos (π * w j) * Real.cos (π * w k)
  set Pr := ∏ i ∈ R, Real.cos (π * w i / 2)
  set Qr := ∏ i ∈ R, Real.cos (π * w i)
  have hQs : Qw w = qq * Qr := by
    unfold Qw; exact prod_split2 (fun i => Real.cos (π * w i)) hjk
  have hPs : Pw w = cc * Pr := by
    unfold Pw; exact prod_split2 (fun i => Real.cos (π * w i / 2)) hjk
  have hΔeq : Δw w = 1 + qq * Qr - 12 * (cc * Pr) := by
    unfold Δw; rw [hQs, hPs]
  have hΔ1 : 1 + qq * Qr - 12 * b.C * Pr ≤ Δw w := by
    have := mul_le_mul_of_nonneg_right hcc hPr0
    rw [hΔeq]; linarith
  have hΔ : ((min b.D 0 : ℚ) : ℝ) ≤ Δw w := by
    refine le_trans ?_ hΔ1
    have hDle : (b.D : ℝ) ≤ 1 + qq * Qr - 12 * b.C * Pr := by
      rcases hkind with ⟨hk1, hr24, hq0, hcl0, hqlo⟩ | ⟨hk2, hr14, hs20, hs21, hrs2⟩ |
        ⟨hk3, hr11⟩
      · have hD : b.D = min (quadLo (2 * b.qlo) (-12 * b.C) (1 - b.qlo) b.pmax)
            (quadLo 2 (-12 * b.C) 0 b.pmax) := by unfold D; rw [if_pos hk1]
        have hr24' : (b.r2 : ℝ) ≤ 1 / 4 := by
          have := qcast_le hr24; push_cast at this; exact this
        have hsmall : ∀ i ∈ R, |w i| ≤ 1 / 2 := fun i hi =>
          small_of_sum_le R w hi (hr2.trans hr24')
        have hcl := cosPiLo_le (t := b.am - 1) (by linarith [min_le_right b.s b.am])
        have hcl0' : (0 : ℝ) ≤ cosPiLo (b.am - 1) := by exact_mod_cast hcl0
        have hqlo'' : (b.qlo : ℝ) ≤ (cosPiLo (b.am - 1) : ℝ) ^ 2 := by exact_mod_cast hqlo
        push_cast at hcl
        have hqlo' : (b.qlo : ℝ) ≤ qq :=
          hqlo''.trans ((pow_le_pow_left₀ hcl0' hcl 2).trans hqq_lo)
        rw [hD]
        exact delta_kind1 hqlo' hqq_hi hqq0 hq0 hPr0 hPr (prod_cos_ge_two_sq R w hsmall)
      · have hD : b.D = 1 + cosPiLo b.s2 - 12 * b.C * b.pmax := by
          unfold D; rw [if_neg (by omega), if_pos hk2]
        rw [hD]
        exact delta_kind2 hqq0 hqq_hi hC0 hPr0 hPr
          (qr_kind2 R w hs20 hs21 (by have := qcast_le hrs2; push_cast at this; exact this)
            (qcast_le hr14) (by exact_mod_cast hr10) hr1 hr2)
      · have hD : b.D = -12 * b.C * b.pmax := by
          unfold D; rw [if_neg (by omega), if_neg (by omega)]
        rw [hD]
        exact delta_kind3 hqq0 hqq_hi hC0 hPr0 hPr
          ((abs_le.mp (abs_prod_cos_le_one R (fun i => π * w i))).1)
    have : ((min b.D 0 : ℚ) : ℝ) ≤ b.D := by exact_mod_cast min_le_left b.D 0
    linarith
  have hM := M_ge_of_delta w (by linarith : (1:ℚ) ≤ b.v1) h1 h2 hΔ
  have hmu' : (mu : ℝ) ≤ ((bonusLo b.v1 b.v2 + Kc b.v2 * min b.D 0 : ℚ) : ℝ) := by
    exact_mod_cast hmu
  linarith

end Box2

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
