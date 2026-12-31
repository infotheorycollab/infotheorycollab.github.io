import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Curvature
import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Link
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Unbiased Grid Rounding (Lemma 6)

Formalization of **Lemma 6 (`lem:rounding`)**:
With `V ~ Unif[0, 1)` (represented via `∫ v in (0 : ℝ)..1, ...`), `h > 0`, `d / h ∈ ℤ`,
`u'_i(v) = h ⌊u_i / h + v⌋`, and `t'_i(v) = d + u'_{i+1}(v) - u'_i(v)`:
1. `u'_i ∈ h ℤ`, `E[u'_i] = u_i`, `E[(u'_i - u_i)²] ≤ h² / 4`;
2. `t'_i ∈ h ℤ`, `t'_i ∈ {h ⌊t_i / h⌋, h ⌈t_i / h⌉}`, `t'_i ≥ 0`, `|t'_i - t_i| < h`,
   `E[t'_i] = t_i`, `E[(t'_i - t_i)²] ≤ h² / 4`;
3. `E[∑ k² w_i (u'_i)² + ∑ F_i(t'_i)] ≤ ∑ k² w_i u_i² + ∑ F_i(t_i) + (k² / 4 + 3 / 4) h² ∑ w_i`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound

open MeasureTheory Finset Real
open scoped BigOperators

/-- Randomized grid rounding `u'(v) = h ⌊x / h + v⌋` for `v ∈ [0, 1)`. -/
def roundGrid (h v x : ℝ) : ℝ :=
  h * (⌊x / h + v⌋ : ℝ)

/-- Helper: a function constant on `(a, b)` is `IntervalIntegrable` on `a..b` with integral `(b - a) * C`. -/
lemma intervalIntegrable_and_integral_of_eq_on_Ioo {a b C : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : ∀ v ∈ Set.Ioo a b, g v = C) :
    IntervalIntegrable g volume a b ∧ ∫ v in a..b, g v = (b - a) * C := by
  have hne : ∀ᵐ v ∂volume, v ≠ b := by
    rw [ae_iff]; simp
  have hae_res : (fun _ : ℝ => C) =ᵐ[volume.restrict (Set.uIoc a b)] g := by
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with v hvb hv
    rw [Set.uIoc_of_le hab] at hv
    exact (hg v ⟨hv.1, lt_of_le_of_ne hv.2 hvb⟩).symm
  have hint : IntervalIntegrable g volume a b := intervalIntegrable_const.congr_ae hae_res
  have hint_val : ∫ v in a..b, g v = (b - a) * C := by
    have hcongr : ∀ᵐ v ∂volume, v ∈ Set.uIoc a b → g v = C := by
      filter_upwards [hne] with v hvb hv
      rw [Set.uIoc_of_le hab] at hv
      exact hg v ⟨hv.1, lt_of_le_of_ne hv.2 hvb⟩
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]
  exact ⟨hint, hint_val⟩

/-- Two-value integral identity for `v ↦ f (⌊x + v⌋)` on `[0, 1)`. -/
lemma integral_floor_add (x : ℝ) (f : ℤ → ℝ) :
    ∫ v in (0 : ℝ)..1, f ⌊x + v⌋ =
      (1 - Int.fract x) * f ⌊x⌋ + Int.fract x * f (⌊x⌋ + 1) := by
  set α := Int.fract x
  have hα0 : 0 ≤ α := Int.fract_nonneg x
  have hα1 : α < 1 := Int.fract_lt_one x
  set c := 1 - α
  have hc0 : 0 < c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hfx : x = (⌊x⌋ : ℝ) + α := (Int.floor_add_fract x).symm
  have H1 := intervalIntegrable_and_integral_of_eq_on_Ioo (a := 0) (b := c) (C := f ⌊x⌋)
    (g := fun v => f ⌊x + v⌋) hc0.le fun v hv => by
      congr 1; rw [Int.floor_eq_iff]; constructor <;> linarith [hv.1, hv.2]
  have H2 := intervalIntegrable_and_integral_of_eq_on_Ioo (a := c) (b := 1) (C := f (⌊x⌋ + 1))
    (g := fun v => f ⌊x + v⌋) hc1 fun v hv => by
      congr 1; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hv.1, hv.2]
  rw [← intervalIntegral.integral_add_adjacent_intervals H1.1 H2.1, H1.2, H2.2]
  dsimp only [c]
  ring

lemma intervalIntegrable_floor_add (x : ℝ) (f : ℤ → ℝ) :
    IntervalIntegrable (fun v : ℝ => f ⌊x + v⌋) volume 0 1 := by
  set α := Int.fract x
  set c := 1 - α
  have hc0 : 0 < c := by linarith [Int.fract_lt_one x]
  have hc1 : c ≤ 1 := by linarith [Int.fract_nonneg x]
  have hfx : x = (⌊x⌋ : ℝ) + α := (Int.floor_add_fract x).symm
  have H1 := (intervalIntegrable_and_integral_of_eq_on_Ioo (a := 0) (b := c) (C := f ⌊x⌋)
    (g := fun v => f ⌊x + v⌋) hc0.le fun v hv => by
      congr 1; rw [Int.floor_eq_iff]; constructor <;> linarith [hv.1, hv.2]).1
  have H2 := (intervalIntegrable_and_integral_of_eq_on_Ioo (a := c) (b := 1) (C := f (⌊x⌋ + 1))
    (g := fun v => f ⌊x + v⌋) hc1 fun v hv => by
      congr 1; rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hv.1, hv.2]).1
  exact H1.trans H2

/-- **Lemma 6 (`lem:rounding`)**, part 1a: `E[u'_i] = u_i`. -/
theorem grid_rounding_mean {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∫ v in (0 : ℝ)..1, roundGrid h v x = x := by
  unfold roundGrid
  have h1 := integral_floor_add (x / h) (fun m : ℤ => h * (m : ℝ))
  rw [h1]
  have hfx : x / h = (⌊x / h⌋ : ℝ) + Int.fract (x / h) := (Int.floor_add_fract (x / h)).symm
  push_cast
  have : (1 - Int.fract (x / h)) * (h * (⌊x / h⌋ : ℝ)) +
      Int.fract (x / h) * (h * ((⌊x / h⌋ : ℝ) + 1)) =
      h * ((⌊x / h⌋ : ℝ) + Int.fract (x / h)) := by ring
  rw [this, ← hfx, mul_div_cancel₀ _ hh.ne']

/-- **Lemma 6 (`lem:rounding`)**, part 1b: `E[(u'_i - u_i)²] ≤ h² / 4`. -/
theorem grid_rounding_var {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∫ v in (0 : ℝ)..1, (roundGrid h v x - x) ^ 2 ≤ h ^ 2 / 4 := by
  unfold roundGrid
  have h1 := integral_floor_add (x / h) (fun m : ℤ => (h * (m : ℝ) - x) ^ 2)
  rw [h1]
  set α := Int.fract (x / h)
  set m : ℝ := (⌊x / h⌋ : ℝ)
  have hfx : x = h * (m + α) := by
    have := (Int.floor_add_fract (x / h)).symm
    calc x = h * (x / h) := (mul_div_cancel₀ _ hh.ne').symm
      _ = h * (m + α) := by dsimp only [m, α]; rw [← this]
  push_cast
  have h1' : (1 - α) * (h * m - x) ^ 2 + α * (h * (m + 1) - x) ^ 2 = h ^ 2 * (α * (1 - α)) := by
    rw [hfx]; ring
  change (1 - α) * (h * m - x) ^ 2 + α * (h * (m + 1) - x) ^ 2 ≤ h ^ 2 / 4
  rw [h1']
  have hα : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
  nlinarith [sq_nonneg h]

/-- Difference of two dithered floors takes only values `⌊a - b⌋` and `⌈a - b⌉`. -/
lemma floor_sub_floor_mem (a b v : ℝ) :
    ⌊a + v⌋ - ⌊b + v⌋ = ⌊a - b⌋ ∨ ⌊a + v⌋ - ⌊b + v⌋ = ⌈a - b⌉ := by
  have ha1 : (⌊a + v⌋ : ℝ) ≤ a + v := Int.floor_le _
  have ha2 : a + v < (⌊a + v⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hb1 : (⌊b + v⌋ : ℝ) ≤ b + v := Int.floor_le _
  have hb2 : b + v < (⌊b + v⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hlt1 : (⌊a + v⌋ - ⌊b + v⌋ : ℤ) - 1 < a - b := by push_cast; linarith
  have hlt2 : a - b < (⌊a + v⌋ - ⌊b + v⌋ : ℤ) + 1 := by push_cast; linarith
  have hge : ⌊a - b⌋ ≤ ⌊a + v⌋ - ⌊b + v⌋ := by
    have : ⌊a - b⌋ < (⌊a + v⌋ - ⌊b + v⌋) + 1 := by
      exact_mod_cast (Int.floor_le (a - b)).trans_lt hlt2
    omega
  have hle : ⌊a + v⌋ - ⌊b + v⌋ ≤ ⌈a - b⌉ := by
    have : (⌊a + v⌋ - ⌊b + v⌋) - 1 < ⌈a - b⌉ := by
      exact_mod_cast hlt1.trans_le (Int.le_ceil (a - b))
    omega
  have hgap : ⌈a - b⌉ ≤ ⌊a - b⌋ + 1 := by
    have : a - b < (⌊a - b⌋ + 1 : ℤ) := by push_cast; exact Int.lt_floor_add_one _
    exact Int.ceil_le.mpr this.le
  omega

/-- **Lemma 6 (`lem:rounding`)**, part 2a: rounded gap `t'_i(v) = d + u'_{i+1}(v) - u'_i(v)`
lies in `{h ⌊t_i / h⌋, h ⌈t_i / h⌉}`, is nonnegative when `t_i ≥ 0`, and satisfies `|t'_i - t_i| < h`. -/
theorem grid_rounding_gap_values {h d : ℝ} {K : ℤ} (hh : 0 < h) (hd : d = (K : ℝ) * h)
    (u_i u_j v : ℝ) :
    let t := d + u_j - u_i
    let t' := d + roundGrid h v u_j - roundGrid h v u_i
    (t' = h * (⌊t / h⌋ : ℝ) ∨ t' = h * (⌈t / h⌉ : ℝ)) ∧
    (0 ≤ t → 0 ≤ t') ∧
    |t' - t| < h := by
  intro t t'
  have ht_div : t / h = (K : ℝ) + (u_j / h - u_i / h) := by
    dsimp only [t]; rw [hd]; field_simp; ring
  have ht'_eq : t' = h * ((K + (⌊u_j / h + v⌋ - ⌊u_i / h + v⌋) : ℤ) : ℝ) := by
    dsimp only [t', roundGrid]; rw [hd]; push_cast; ring
  have hmem := floor_sub_floor_mem (u_j / h) (u_i / h) v
  have hfloor : ⌊t / h⌋ = K + ⌊u_j / h - u_i / h⌋ := by
    rw [ht_div, add_comm, Int.floor_add_intCast, add_comm]
  have hceil : ⌈t / h⌉ = K + ⌈u_j / h - u_i / h⌉ := by
    rw [ht_div, add_comm, Int.ceil_add_intCast, add_comm]
  have hcases : t' = h * (⌊t / h⌋ : ℝ) ∨ t' = h * (⌈t / h⌉ : ℝ) := by
    rw [ht'_eq, hfloor, hceil]
    rcases hmem with h1 | h1
    · left; rw [h1]
    · right; rw [h1]
  refine ⟨hcases, ?_, ?_⟩
  · intro ht0
    have hdiv0 : 0 ≤ t / h := div_nonneg ht0 hh.le
    rcases hcases with h1 | h1
    · rw [h1]
      have h0 : (0 : ℤ) ≤ ⌊t / h⌋ := Int.floor_nonneg.mpr hdiv0
      exact mul_nonneg hh.le (by exact_mod_cast h0)
    · rw [h1]
      have h0 : (0 : ℤ) ≤ ⌈t / h⌉ := (Int.floor_nonneg.mpr hdiv0).trans (Int.floor_le_ceil (t / h))
      exact mul_nonneg hh.le (by exact_mod_cast h0)
  · rcases hcases with h1 | h1
    · rw [h1]
      have hfl1 : (⌊t / h⌋ : ℝ) ≤ t / h := Int.floor_le _
      have hfl2 : t / h < (⌊t / h⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      rw [abs_lt]
      have hm1 : h * (⌊t / h⌋ : ℝ) ≤ t := by
        calc h * (⌊t / h⌋ : ℝ) ≤ h * (t / h) := mul_le_mul_of_nonneg_left hfl1 hh.le
          _ = t := mul_div_cancel₀ _ hh.ne'
      have hm2 : t < h * ((⌊t / h⌋ : ℝ) + 1) := by
        calc t = h * (t / h) := (mul_div_cancel₀ _ hh.ne').symm
          _ < h * ((⌊t / h⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left hfl2 hh
      constructor <;> linarith
    · rw [h1]
      have hce1 : t / h ≤ (⌈t / h⌉ : ℝ) := Int.le_ceil _
      have hce2 : (⌈t / h⌉ : ℝ) - 1 < t / h := by linarith [Int.ceil_lt_add_one (t / h)]
      rw [abs_lt]
      have hm1 : t ≤ h * (⌈t / h⌉ : ℝ) := by
        calc t = h * (t / h) := (mul_div_cancel₀ _ hh.ne').symm
          _ ≤ h * (⌈t / h⌉ : ℝ) := mul_le_mul_of_nonneg_left hce1 hh.le
      have hm2 : h * ((⌈t / h⌉ : ℝ) - 1) < t := by
        calc h * ((⌈t / h⌉ : ℝ) - 1) < h * (t / h) := mul_lt_mul_of_pos_left hce2 hh
          _ = t := mul_div_cancel₀ _ hh.ne'
      constructor <;> linarith

lemma intervalIntegrable_gap_fn {h d : ℝ} (hh : 0 < h) (u_i u_j : ℝ) (f : ℝ → ℝ) :
    IntervalIntegrable (fun v : ℝ => f (d + roundGrid h v u_j - roundGrid h v u_i)) volume 0 1 := by
  set c1 := 1 - Int.fract (u_j / h)
  set c2 := 1 - Int.fract (u_i / h)
  have hc1_0 : 0 < c1 := by linarith [Int.fract_lt_one (u_j / h)]
  have hc1_1 : c1 ≤ 1 := by linarith [Int.fract_nonneg (u_j / h)]
  have hc2_0 : 0 < c2 := by linarith [Int.fract_lt_one (u_i / h)]
  have hc2_1 : c2 ≤ 1 := by linarith [Int.fract_nonneg (u_i / h)]
  set a := min c1 c2
  set b := max c1 c2
  have ha0 : 0 ≤ a := le_min hc1_0.le hc2_0.le
  have hab : a ≤ b := min_le_max
  have hb1 : b ≤ 1 := max_le hc1_1 hc2_1
  have hpiece : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 →
      (c1 ≤ p ∨ q ≤ c1) → (c2 ≤ p ∨ q ≤ c2) →
      IntervalIntegrable (fun v : ℝ => f (d + roundGrid h v u_j - roundGrid h v u_i)) volume p q := by
    intro p q hp0 hpq hq1 h1 h2
    rcases hpq.eq_or_lt with rfl | hlt
    · exact IntervalIntegrable.refl
    set m := (p + q) / 2
    have hm1 : p < m := by dsimp only [m]; linarith
    have hm2 : m < q := by dsimp only [m]; linarith
    refine (intervalIntegrable_and_integral_of_eq_on_Ioo hpq
      (C := f (d + roundGrid h m u_j - roundGrid h m u_i)) fun v hv => ?_).1
    have hfl_eq : ∀ (x c : ℝ), c = 1 - Int.fract x → (c ≤ p ∨ q ≤ c) → ⌊x + v⌋ = ⌊x + m⌋ := by
      intro x c hc hor
      have hfx : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
      rcases hor with hle | hge
      · have h1m : ⌊x + m⌋ = ⌊x⌋ + 1 := by
          rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [Int.fract_lt_one x]
        have h1v : ⌊x + v⌋ = ⌊x⌋ + 1 := by
          rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hv.1, hv.2, Int.fract_lt_one x]
        rw [h1m, h1v]
      · have h1m : ⌊x + m⌋ = ⌊x⌋ := by
          rw [Int.floor_eq_iff]; constructor <;> linarith [Int.fract_nonneg x]
        have h1v : ⌊x + v⌋ = ⌊x⌋ := by
          rw [Int.floor_eq_iff]; constructor <;> linarith [hv.1, hv.2, Int.fract_nonneg x]
        rw [h1m, h1v]
    congr 1; unfold roundGrid
    rw [hfl_eq (u_j / h) c1 rfl h1, hfl_eq (u_i / h) c2 rfl h2]
  have I1 := hpiece 0 a le_rfl ha0 (hab.trans hb1) (Or.inr (min_le_left c1 c2)) (Or.inr (min_le_right c1 c2))
  have I2 := hpiece a b ha0 hab hb1
    (by rcases le_total c1 c2 with h | h
        · left; dsimp only [a]; rw [min_eq_left h]
        · right; dsimp only [b]; rw [max_eq_left h])
    (by rcases le_total c1 c2 with h | h
        · right; dsimp only [b]; rw [max_eq_right h]
        · left; dsimp only [a]; rw [min_eq_right h])
  have I3 := hpiece b 1 (ha0.trans hab) hb1 le_rfl (Or.inl (le_max_left c1 c2)) (Or.inl (le_max_right c1 c2))
  exact (I1.trans I2).trans I3

/-- **Lemma 6 (`lem:rounding`)**, part 2b: `E[t'_i] = t_i` and `E[(t'_i - t_i)²] ≤ h² / 4`. -/
theorem grid_rounding_gap_mean_var {h d : ℝ} {K : ℤ} (hh : 0 < h) (hd : d = (K : ℝ) * h)
    (u_i u_j : ℝ) :
    let t := d + u_j - u_i
    (∫ v in (0 : ℝ)..1, (d + roundGrid h v u_j - roundGrid h v u_i)) = t ∧
    (∫ v in (0 : ℝ)..1, (d + roundGrid h v u_j - roundGrid h v u_i - t) ^ 2) ≤ h ^ 2 / 4 := by
  intro t
  have hint_j : IntervalIntegrable (fun v => roundGrid h v u_j) volume 0 1 :=
    intervalIntegrable_floor_add (u_j / h) (fun m => h * (m : ℝ))
  have hint_i : IntervalIntegrable (fun v => roundGrid h v u_i) volume 0 1 :=
    intervalIntegrable_floor_add (u_i / h) (fun m => h * (m : ℝ))
  have hmean : ∫ v in (0 : ℝ)..1, (d + roundGrid h v u_j - roundGrid h v u_i) = t := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hint_j) hint_i,
      intervalIntegral.integral_add intervalIntegrable_const hint_j,
      intervalIntegral.integral_const, grid_rounding_mean hh u_j, grid_rounding_mean hh u_i]
    simp only [sub_zero, one_smul]; rfl
  refine ⟨hmean, ?_⟩
  set a := h * (⌊t / h⌋ : ℝ)
  have hquad_le : ∀ v : ℝ,
      (d + roundGrid h v u_j - roundGrid h v u_i - t) ^ 2 ≤
        (t - a) * (a + h - t) + (a + h + a - 2 * t) * ((d + roundGrid h v u_j - roundGrid h v u_i) - t) := by
    intro v
    set t' := d + roundGrid h v u_j - roundGrid h v u_i
    have hcases := (grid_rounding_gap_values hh hd u_i u_j v).1
    have hprod : 0 ≤ (t' - a) * (a + h - t') := by
      rcases hcases with h1 | h1
      · dsimp only [t', a, t]; rw [h1]; ring_nf; exact le_rfl
      · have hce : ⌈t / h⌉ ≤ ⌊t / h⌋ + 1 :=
          Int.ceil_le.mpr (by push_cast; exact (Int.lt_floor_add_one _).le)
        have hfl : ⌊t / h⌋ ≤ ⌈t / h⌉ := Int.floor_le_ceil _
        have h1' : a ≤ t' := by
          dsimp only [t', a]; rw [h1]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hfl) hh.le
        have h2' : t' ≤ a + h := by
          dsimp only [t', a]; rw [h1]
          have : (⌈t / h⌉ : ℝ) ≤ (⌊t / h⌋ : ℝ) + 1 := by exact_mod_cast hce
          nlinarith
        exact mul_nonneg (sub_nonneg.mpr h1') (sub_nonneg.mpr h2')
    nlinarith
  have hint_sq : IntervalIntegrable (fun v => (d + roundGrid h v u_j - roundGrid h v u_i - t) ^ 2)
      volume 0 1 := intervalIntegrable_gap_fn hh u_i u_j (fun x => (x - t) ^ 2)
  have hint_lin : IntervalIntegrable (fun v =>
      (t - a) * (a + h - t) + (a + h + a - 2 * t) * ((d + roundGrid h v u_j - roundGrid h v u_i) - t))
      volume 0 1 :=
    intervalIntegrable_const.add (((intervalIntegrable_const.add hint_j).sub hint_i |>.sub intervalIntegrable_const).const_mul _)
  have hint_mono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint_sq hint_lin
    (fun v _ => hquad_le v)
  have hlin_val : ∫ v in (0 : ℝ)..1,
      ((t - a) * (a + h - t) + (a + h + a - 2 * t) * ((d + roundGrid h v u_j - roundGrid h v u_i) - t)) =
      (t - a) * (a + h - t) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (((intervalIntegrable_const.add hint_j).sub hint_i |>.sub intervalIntegrable_const).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((intervalIntegrable_const.add hint_j).sub hint_i) intervalIntegrable_const,
      hmean, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul, sub_self, mul_zero, add_zero]
  rw [hlin_val] at hint_mono
  have hamgm : (t - a) * (a + h - t) ≤ h ^ 2 / 4 := by
    nlinarith [sq_nonneg ((t - a) - (a + h - t))]
  exact hint_mono.trans hamgm

/-- Single-link expected binary-risk rounding bound (helper for Lemma 6, part 3). -/
lemma grid_rounding_single_F_bound {d h a b : ℝ} {K : ℤ}
    (hh : 0 < h) (hd : d = (K : ℝ) * h) (ha : 0 < a) (hb : 0 < b)
    {u_i u_j : ℝ} (ht0 : 0 ≤ d + u_j - u_i) :
    ∫ v in (0 : ℝ)..1, F_bin a b (d + roundGrid h v u_j - roundGrid h v u_i) ≤
      F_bin a b (d + u_j - u_i) + (3 / 4) * h ^ 2 * Real.sqrt (a * b) := by
  set t := d + u_j - u_i
  set D := deriv (F_bin a b) t
  set C := Real.sqrt (a * b)
  have hint_F : IntervalIntegrable (fun v => F_bin a b (d + roundGrid h v u_j - roundGrid h v u_i))
      volume 0 1 := intervalIntegrable_gap_fn hh u_i u_j (F_bin a b)
  have hi1 : IntervalIntegrable (fun v => D * ((d + roundGrid h v u_j - roundGrid h v u_i) - t))
      volume 0 1 := (intervalIntegrable_gap_fn hh u_i u_j (fun x => x - t)).const_mul D
  have hi2 : IntervalIntegrable (fun v => 3 * C * ((d + roundGrid h v u_j - roundGrid h v u_i) - t) ^ 2)
      volume 0 1 := (intervalIntegrable_gap_fn hh u_i u_j (fun x => (x - t) ^ 2)).const_mul (3 * C)
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint_F
    ((intervalIntegrable_const.add hi1).add hi2)
    fun v _ => F_bin_taylor_upper ha hb
      ((grid_rounding_gap_values hh hd u_i u_j v).2.1 ht0) ht0
  have hmv := grid_rounding_gap_mean_var hh hd u_i u_j
  have hlin0 : ∫ v in (0 : ℝ)..1, ((d + roundGrid h v u_j - roundGrid h v u_i) - t) = 0 := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_gap_fn hh u_i u_j (fun x => x)) intervalIntegrable_const,
      hmv.1, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]; dsimp only [t]; ring
  have hrhs : ∫ v in (0 : ℝ)..1,
      (F_bin a b t + D * ((d + roundGrid h v u_j - roundGrid h v u_i) - t) +
       3 * C * ((d + roundGrid h v u_j - roundGrid h v u_i) - t) ^ 2) =
      F_bin a b t + 3 * C * ∫ v in (0 : ℝ)..1, ((d + roundGrid h v u_j - roundGrid h v u_i) - t) ^ 2 := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi1) hi2,
      intervalIntegral.integral_add intervalIntegrable_const hi1,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hlin0]
    simp only [sub_zero, one_smul, mul_zero, add_zero]
  rw [hrhs] at hmono
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  nlinarith [hmv.2]

/-- Single-vertex expected squared-displacement rounding bound (helper for Lemma 6, part 3). -/
lemma grid_rounding_sq_bound {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∫ v in (0 : ℝ)..1, (roundGrid h v x) ^ 2 ≤ x ^ 2 + h ^ 2 / 4 := by
  have hsq_id : ∀ v, (roundGrid h v x) ^ 2 =
      x ^ 2 + 2 * x * (roundGrid h v x - x) + (roundGrid h v x - x) ^ 2 := fun v => by ring
  have hint_lin : IntervalIntegrable (fun v => 2 * x * (roundGrid h v x - x)) volume 0 1 :=
    ((intervalIntegrable_floor_add (x / h) (fun m => h * (m : ℝ))).sub intervalIntegrable_const).const_mul _
  have hint_var : IntervalIntegrable (fun v => (roundGrid h v x - x) ^ 2) volume 0 1 :=
    intervalIntegrable_floor_add (x / h) (fun m => (h * (m : ℝ) - x) ^ 2)
  have hint_rg : IntervalIntegrable (fun v => roundGrid h v x) volume 0 1 :=
    intervalIntegrable_floor_add (x / h) (fun m => h * (m : ℝ))
  have hlin0 : ∫ v in (0 : ℝ)..1, (roundGrid h v x - x) = 0 := by
    rw [intervalIntegral.integral_sub hint_rg intervalIntegrable_const,
      grid_rounding_mean hh x, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul, sub_self]
  have hEu2 : ∫ v in (0 : ℝ)..1, (roundGrid h v x) ^ 2 =
      x ^ 2 + ∫ v in (0 : ℝ)..1, (roundGrid h v x - x) ^ 2 := by
    simp_rw [hsq_id]
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add hint_lin) hint_var,
      intervalIntegral.integral_add intervalIntegrable_const hint_lin,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hlin0]
    simp only [sub_zero, one_smul, mul_zero, add_zero]
  rw [hEu2]
  linarith [grid_rounding_var hh x]

lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun v => ∑ i ∈ s, f i v) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (mem_insert_self x t)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ v in a..b, (∑ i ∈ s, f i v) = ∑ i ∈ s, ∫ v in a..b, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (mem_insert_self x t))
      (intervalIntegrable_sum_finset t f fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- **Lemma 6 (`lem:rounding`)**, part 3: expected rounded control + binary-risk cost bound. -/
theorem grid_rounding_cost_bound {k d h : ℝ} {K : ℤ} {n : ℕ}
    (hh : 0 < h) (hd : d = (K : ℝ) * h)
    (w u : ℤ → ℝ)
    (hw : ∀ i ∈ chainIdx n, 0 < w i)
    (hu : u ∈ feasibleDisp d n) :
    ∫ v in (0 : ℝ)..1,
      (∑ i ∈ chainIdx n, k ^ 2 * w i * (roundGrid h v (u i)) ^ 2 +
       ∑ i ∈ linkIdx n, F_bin (w i) (w (i + 1)) (d + roundGrid h v (u (i + 1)) - roundGrid h v (u i))) ≤
      ∑ i ∈ chainIdx n, k ^ 2 * w i * (u i) ^ 2 +
      ∑ i ∈ linkIdx n, F_bin (w i) (w (i + 1)) (d + u (i + 1) - u i) +
      (k ^ 2 / 4 + 3 / 4) * h ^ 2 * ∑ i ∈ chainIdx n, w i := by
  have hint_ctrl : ∀ i ∈ chainIdx n,
      IntervalIntegrable (fun v => k ^ 2 * w i * (roundGrid h v (u i)) ^ 2) volume 0 1 := fun i _ =>
    (intervalIntegrable_floor_add (u i / h) (fun m => (h * (m : ℝ)) ^ 2)).const_mul _
  have hint_F : ∀ i ∈ linkIdx n,
      IntervalIntegrable (fun v =>
        F_bin (w i) (w (i + 1)) (d + roundGrid h v (u (i + 1)) - roundGrid h v (u i))) volume 0 1 :=
    fun i _ => intervalIntegrable_gap_fn hh (u i) (u (i + 1)) (F_bin (w i) (w (i + 1)))
  rw [intervalIntegral.integral_add (intervalIntegrable_sum_finset _ _ hint_ctrl)
    (intervalIntegrable_sum_finset _ _ hint_F),
    intervalIntegral_sum_finset _ _ hint_ctrl,
    intervalIntegral_sum_finset _ _ hint_F]
  have hctrl : ∑ i ∈ chainIdx n, ∫ v in (0 : ℝ)..1, k ^ 2 * w i * (roundGrid h v (u i)) ^ 2 ≤
      ∑ i ∈ chainIdx n, k ^ 2 * w i * (u i) ^ 2 + (k ^ 2 / 4) * h ^ 2 * ∑ i ∈ chainIdx n, w i := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [intervalIntegral.integral_const_mul]
    have hkw : 0 ≤ k ^ 2 * w i := mul_nonneg (sq_nonneg k) (hw i hi).le
    nlinarith [grid_rounding_sq_bound hh (u i)]
  have hsqrt_sum : ∑ i ∈ linkIdx n, Real.sqrt (w i * w (i + 1)) ≤ ∑ i ∈ chainIdx n, w i := by
    have h1 : ∑ i ∈ linkIdx n, Real.sqrt (w i * w (i + 1)) ≤
        ∑ i ∈ linkIdx n, (w i + w (i + 1)) / 2 := by
      refine sum_le_sum fun i hi => ?_
      have hi0 : i ∈ chainIdx n := by simp only [linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
      have hi1 : i + 1 ∈ chainIdx n := by simp only [linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
      rw [Real.sqrt_mul (hw i hi0).le]
      nlinarith [sq_nonneg (Real.sqrt (w i) - Real.sqrt (w (i + 1))),
        Real.sq_sqrt (hw i hi0).le, Real.sq_sqrt (hw (i + 1) hi1).le]
    refine h1.trans ?_
    have hsplit : ∑ i ∈ linkIdx n, (w i + w (i + 1)) / 2 =
        (1 / 2) * ∑ i ∈ linkIdx n, w i + (1 / 2) * ∑ i ∈ linkIdx n, w (i + 1) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => by ring
    rw [hsplit]
    have hsub1 : ∑ i ∈ linkIdx n, w i ≤ ∑ i ∈ chainIdx n, w i := by
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i hi _ => (hw i hi).le)
      simp only [linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
    have hsub2 : ∑ i ∈ linkIdx n, w (i + 1) ≤ ∑ i ∈ chainIdx n, w i := by
      have himg : ∑ i ∈ linkIdx n, w (i + 1) = ∑ j ∈ (linkIdx n).image (· + 1), w j := by
        rw [Finset.sum_image (f := w) (g := fun i : ℤ => i + 1)]
        intro a _ b _ hab; exact add_right_cancel hab
      rw [himg]
      refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j hj _ => (hw j hj).le)
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      simp only [linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
    linarith
  have hF : ∑ i ∈ linkIdx n,
      ∫ v in (0 : ℝ)..1, F_bin (w i) (w (i + 1)) (d + roundGrid h v (u (i + 1)) - roundGrid h v (u i)) ≤
      ∑ i ∈ linkIdx n, F_bin (w i) (w (i + 1)) (d + u (i + 1) - u i) +
      (3 / 4) * h ^ 2 * ∑ i ∈ chainIdx n, w i := by
    have hstep : ∑ i ∈ linkIdx n,
        ∫ v in (0 : ℝ)..1, F_bin (w i) (w (i + 1)) (d + roundGrid h v (u (i + 1)) - roundGrid h v (u i)) ≤
        ∑ i ∈ linkIdx n, (F_bin (w i) (w (i + 1)) (d + u (i + 1) - u i) +
          (3 / 4) * h ^ 2 * Real.sqrt (w i * w (i + 1))) := by
      refine sum_le_sum fun i hi => ?_
      have hi0 : i ∈ chainIdx n := by simp only [linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
      have hi1 : i + 1 ∈ chainIdx n := by simp only [linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
      exact grid_rounding_single_F_bound hh hd (hw i hi0) (hw (i + 1) hi1) (hu i hi)
    rw [sum_add_distrib, ← mul_sum] at hstep
    have hmul := mul_le_mul_of_nonneg_left hsqrt_sum (show 0 ≤ (3 / 4 : ℝ) * h ^ 2 by positivity)
    linarith
  have hcomb : (k ^ 2 / 4) * h ^ 2 * ∑ i ∈ chainIdx n, w i +
      (3 / 4) * h ^ 2 * ∑ i ∈ chainIdx n, w i =
      (k ^ 2 / 4 + 3 / 4) * h ^ 2 * ∑ i ∈ chainIdx n, w i := by ring
  linarith

end InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound
