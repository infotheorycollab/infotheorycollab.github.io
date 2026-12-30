import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.ZChannelOpt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Section III.B: Biased-Input Gallager Comparison `E_0(w, ρ; B_p) > E_0(w, ρ; Z_b)`

Formalizes Section III.B of `main.tex`:
- Pure-input column subtraction reducing `p = p_*` to `H(v + d) > (H(v - u) + H(v + u)) / 2`
- ODE `H'' - H = -C f` and improper-integral representation of `-H'(y)`
- Monotonicity and positivity of `H'(y) / f'(y)` on `(0, ∞)`, proving `H` is an increasing
  concave function of `f(y) = (cosh(α y))^{-δ}`
- Two Jensen applications + secant inequality `(1 - V^2 t) √(1 + t) > 1 + V t`
- Monotonicity of `E_0(w, ρ; B_p)` in `p` via superadditivity of `(∑ P_i c_i^α)^{1/α}`
- Strict inequality `E_0(w, ρ; B_p) > E_0(w, ρ; Z_b)` for `0 < ρ < 1`,
  `1 / (2√2) ≤ w ≤ 1 / 2`, `0 < p ≤ p_*`
- Order-one comparison and non-degradation of `{Z_b, B_p}`
-/

noncomputable section

namespace InfoTheory.PaperProofs.CompoundBscZReliability

open Real Filter Topology MeasureTheory

/-! ### Auxiliary Functions `H` and `f` for `1 < β < 2` -/

/-- `H(β, y) = (2 cosh(y / β))^β - 2 cosh y`. -/
def H_fn (β y : ℝ) : ℝ :=
  (2 * Real.cosh (y / β)) ^ β - 2 * Real.cosh y

/-- Derivative `H'(β, y) = 2 (2 cosh(y / β))^{β - 1} sinh(y / β) - 2 sinh y`. -/
def H'_fn (β y : ℝ) : ℝ :=
  2 * (2 * Real.cosh (y / β)) ^ (β - 1) * Real.sinh (y / β) - 2 * Real.sinh y

/-- `f(β, y) = (cosh(y / β))^{-(2 - β)}`. -/
def f_fn (β y : ℝ) : ℝ :=
  (Real.cosh (y / β)) ^ (-(2 - β))

lemma H_fn_even (β y : ℝ) : H_fn β (-y) = H_fn β y := by
  unfold H_fn; rw [neg_div, Real.cosh_neg, Real.cosh_neg]

lemma H'_fn_odd (β y : ℝ) : H'_fn β (-y) = -H'_fn β y := by
  unfold H'_fn; rw [neg_div, Real.cosh_neg, Real.sinh_neg, Real.sinh_neg]; ring

lemma f_fn_even (β y : ℝ) : f_fn β (-y) = f_fn β y := by
  unfold f_fn; rw [neg_div, Real.cosh_neg]

lemma f_fn_pos (β y : ℝ) : 0 < f_fn β y :=
  Real.rpow_pos_of_pos (Real.cosh_pos _) _

lemma f_fn_le_one {β : ℝ} (hβ2 : β ≤ 2) (y : ℝ) : f_fn β y ≤ 1 := by
  unfold f_fn
  rw [Real.rpow_neg (Real.cosh_pos _).le]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (Real.one_le_cosh _) (by linarith))

lemma H_fn_hasDerivAt {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    HasDerivAt (H_fn β) (H'_fn β y) y := by
  have hlin : HasDerivAt (fun t : ℝ => t / β) (1 / β) y := by
    simpa using (hasDerivAt_id' y).div_const β
  have hcosh : HasDerivAt (fun t : ℝ => 2 * Real.cosh (t / β))
      (2 * (Real.sinh (y / β) * (1 / β))) y := by
    have hc : HasDerivAt (fun t : ℝ => Real.cosh (t / β)) (Real.sinh (y / β) * (1 / β)) y := by
      simpa only [Function.comp_def] using HasDerivAt.comp y (Real.hasDerivAt_cosh (y / β)) hlin
    exact hc.const_mul 2
  have hpos : 2 * Real.cosh (y / β) ≠ 0 := by linarith [Real.cosh_pos (y / β)]
  have hpow := hcosh.rpow_const (Or.inl hpos) (p := β)
  have h2 : HasDerivAt (fun t : ℝ => 2 * Real.cosh t) (2 * Real.sinh y) y :=
    (Real.hasDerivAt_cosh y).const_mul 2
  have hsub := hpow.fun_sub h2
  have hH_eq : H_fn β = fun t => (2 * Real.cosh (t / β)) ^ β - 2 * Real.cosh t := rfl
  rw [hH_eq]
  convert hsub using 1
  unfold H'_fn
  field_simp [hβ.ne']

lemma H'_fn_hasDerivAt {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    HasDerivAt (H'_fn β) (H_fn β y - (1 - 1 / β) * (2 : ℝ) ^ β * f_fn β y) y := by
  have hlin : HasDerivAt (fun t : ℝ => t / β) (1 / β) y := by
    simpa using (hasDerivAt_id' y).div_const β
  have hc : HasDerivAt (fun t : ℝ => Real.cosh (t / β)) (Real.sinh (y / β) * (1 / β)) y := by
    simpa only [Function.comp_def] using HasDerivAt.comp y (Real.hasDerivAt_cosh (y / β)) hlin
  have hs : HasDerivAt (fun t : ℝ => Real.sinh (t / β)) (Real.cosh (y / β) * (1 / β)) y := by
    simpa only [Function.comp_def] using HasDerivAt.comp y (Real.hasDerivAt_sinh (y / β)) hlin
  have hpos : 0 < 2 * Real.cosh (y / β) := by linarith [Real.cosh_pos (y / β)]
  have hpow : HasDerivAt (fun t : ℝ => 2 * (2 * Real.cosh (t / β)) ^ (β - 1))
      (2 * ((β - 1) * (2 * Real.cosh (y / β)) ^ (β - 2) * (2 * (Real.sinh (y / β) * (1 / β))))) y := by
    have h1 := (hc.const_mul 2).rpow_const (Or.inl hpos.ne') (p := β - 1)
    convert h1.const_mul 2 using 1
    congr 1; ring_nf
  have hprod := hpow.fun_mul hs
  have h2 : HasDerivAt (fun t : ℝ => 2 * Real.sinh t) (2 * Real.cosh y) y :=
    (Real.hasDerivAt_sinh y).const_mul 2
  have hsub := hprod.fun_sub h2
  have hH'_eq : H'_fn β = fun t => 2 * (2 * Real.cosh (t / β)) ^ (β - 1) * Real.sinh (t / β) - 2 * Real.sinh t := rfl
  rw [hH'_eq]
  convert hsub using 1
  unfold H_fn f_fn
  have hcs : (Real.sinh (y / β)) ^ 2 = (Real.cosh (y / β)) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (y / β)]
  have hp1 : (2 * Real.cosh (y / β)) ^ (β - 1) =
      (2 * Real.cosh (y / β)) ^ (β - 2) * (2 * Real.cosh (y / β)) := by
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  have hp2 : (2 * Real.cosh (y / β)) ^ β =
      (2 * Real.cosh (y / β)) ^ (β - 2) * (2 * Real.cosh (y / β)) ^ 2 := by
    rw [← Real.rpow_natCast (2 * Real.cosh (y / β)) 2, ← Real.rpow_add hpos]
    congr 1; norm_num
  have hp3 : (2 : ℝ) ^ β * (Real.cosh (y / β)) ^ (-(2 - β)) =
      4 * (2 * Real.cosh (y / β)) ^ (β - 2) := by
    rw [show -(2 - β) = β - 2 by ring, Real.mul_rpow two_pos.le (Real.cosh_pos _).le]
    have h2b : (2 : ℝ) ^ β = 4 * (2 : ℝ) ^ (β - 2) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_add two_pos]; congr 1; ring
    rw [h2b]; ring
  rw [hp1, hp2, mul_assoc (1 - 1 / β), hp3]
  field_simp [hβ.ne']
  rw [hcs]; ring

/-! ### Decay of `H` and `H'` at `+∞` and Integral Representation -/

lemma H_fn_tendsto_zero {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    Tendsto (H_fn β) atTop (𝓝 0) := by
  have h1 : 1 - 2 / β < 0 := by
    have : 1 < 2 / β := (one_lt_div (by linarith)).mpr hβ2
    linarith
  have hlim_hi : Tendsto (fun y : ℝ => 3 * Real.exp ((1 - 2 / β) * y)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun y : ℝ => (1 - 2 / β) * y) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg h1 tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 3
  have hlim_lo : Tendsto (fun y : ℝ => -Real.exp (-y)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
    unfold H_fn
    rw [Real.cosh_eq, Real.cosh_eq]
    have h2c : 2 * ((Real.exp (y / β) + Real.exp (-(y / β))) / 2) =
        Real.exp (y / β) + Real.exp (-(y / β)) := by ring
    have h2c' : 2 * ((Real.exp y + Real.exp (-y)) / 2) = Real.exp y + Real.exp (-y) := by ring
    rw [h2c, h2c']
    have hge : Real.exp y ≤ (Real.exp (y / β) + Real.exp (-(y / β))) ^ β := by
      have h1' : Real.exp y = (Real.exp (y / β)) ^ β := by
        rw [← Real.exp_mul, div_mul_cancel₀ y (by linarith)]
      rw [h1']
      exact Real.rpow_le_rpow (Real.exp_pos _).le (by linarith [Real.exp_pos (-(y / β))]) (by linarith)
    linarith
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
    unfold H_fn
    rw [Real.cosh_eq, Real.cosh_eq]
    have h2c : 2 * ((Real.exp (y / β) + Real.exp (-(y / β))) / 2) =
        Real.exp (y / β) + Real.exp (-(y / β)) := by ring
    have h2c' : 2 * ((Real.exp y + Real.exp (-y)) / 2) = Real.exp y + Real.exp (-y) := by ring
    rw [h2c, h2c']
    set u := Real.exp (-(2 / β * y))
    have hu0 : 0 < u := Real.exp_pos _
    have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hy])
    have hfac : Real.exp (y / β) + Real.exp (-(y / β)) = Real.exp (y / β) * (1 + u) := by
      dsimp only [u]
      rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hfac, Real.mul_rpow (Real.exp_pos _).le (by positivity)]
    have he1 : (Real.exp (y / β)) ^ β = Real.exp y := by
      rw [← Real.exp_mul, div_mul_cancel₀ y (by linarith)]
    rw [he1]
    have hpow2 : (1 + u) ^ β ≤ (1 + u) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hβ2.le
    have hsq : (1 + u) ^ (2 : ℝ) = (1 + u) ^ (2 : ℕ) := Real.rpow_two (1 + u)
    rw [hsq] at hpow2
    have h3u : (1 + u) ^ β - 1 ≤ 3 * u := by nlinarith [hpow2, hu0, hu1]
    have hprod : Real.exp y * u = Real.exp ((1 - 2 / β) * y) := by
      dsimp only [u]
      rw [← Real.exp_add]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left h3u (Real.exp_pos y).le
    linarith [Real.exp_pos (-y)]

lemma H'_fn_tendsto_zero {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    Tendsto (H'_fn β) atTop (𝓝 0) := by
  have h1 : 1 - 2 / β < 0 := by
    have : 1 < 2 / β := (one_lt_div (by linarith)).mpr hβ2
    linarith
  have hlim_lo : Tendsto (fun y : ℝ => -Real.exp ((1 - 2 / β) * y)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun y : ℝ => (1 - 2 / β) * y) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg h1 tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  have hlim_hi : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
    unfold H'_fn
    rw [Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
    have h2c : 2 * ((Real.exp (y / β) + Real.exp (-(y / β))) / 2) =
        Real.exp (y / β) + Real.exp (-(y / β)) := by ring
    have h2s : 2 * ((Real.exp y - Real.exp (-y)) / 2) = Real.exp y - Real.exp (-y) := by ring
    rw [h2c, h2s]
    set u := Real.exp (-(2 / β * y))
    have hu0 : 0 < u := Real.exp_pos _
    have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hy])
    have hfac1 : Real.exp (y / β) + Real.exp (-(y / β)) = Real.exp (y / β) * (1 + u) := by
      dsimp only [u]
      rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
    have hfac2 : Real.exp (y / β) - Real.exp (-(y / β)) = Real.exp (y / β) * (1 - u) := by
      dsimp only [u]
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hrew : 2 * (Real.exp (y / β) + Real.exp (-(y / β))) ^ (β - 1) *
        ((Real.exp (y / β) - Real.exp (-(y / β))) / 2) =
        (Real.exp (y / β) * (1 + u)) ^ (β - 1) * (Real.exp (y / β) * (1 - u)) := by
      rw [← hfac1, ← hfac2]; ring
    rw [hrew, Real.mul_rpow (Real.exp_pos _).le (by positivity)]
    have he1 : (Real.exp (y / β)) ^ (β - 1) * Real.exp (y / β) = Real.exp y := by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; field_simp [show β ≠ 0 by linarith]; ring
    have hrew2 : (Real.exp (y / β)) ^ (β - 1) * (1 + u) ^ (β - 1) * (Real.exp (y / β) * (1 - u)) =
        Real.exp y * ((1 + u) ^ (β - 1) * (1 - u)) := by
      rw [← he1]; ring
    rw [hrew2]
    have hge1 : 1 ≤ (1 + u) ^ (β - 1) := Real.one_le_rpow (by linarith) (by linarith)
    have hprod_ge : 1 - u ≤ (1 + u) ^ (β - 1) * (1 - u) := by nlinarith
    have hprod : Real.exp y * u = Real.exp ((1 - 2 / β) * y) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left hprod_ge (Real.exp_pos y).le
    linarith [Real.exp_pos (-y)]
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
    unfold H'_fn
    rw [Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
    have h2c : 2 * ((Real.exp (y / β) + Real.exp (-(y / β))) / 2) =
        Real.exp (y / β) + Real.exp (-(y / β)) := by ring
    have h2s : 2 * ((Real.exp y - Real.exp (-y)) / 2) = Real.exp y - Real.exp (-y) := by ring
    rw [h2c, h2s]
    set u := Real.exp (-(2 / β * y))
    have hu0 : 0 < u := Real.exp_pos _
    have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hy])
    have hfac1 : Real.exp (y / β) + Real.exp (-(y / β)) = Real.exp (y / β) * (1 + u) := by
      dsimp only [u]
      rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
    have hfac2 : Real.exp (y / β) - Real.exp (-(y / β)) = Real.exp (y / β) * (1 - u) := by
      dsimp only [u]
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hrew : 2 * (Real.exp (y / β) + Real.exp (-(y / β))) ^ (β - 1) *
        ((Real.exp (y / β) - Real.exp (-(y / β))) / 2) =
        (Real.exp (y / β) * (1 + u)) ^ (β - 1) * (Real.exp (y / β) * (1 - u)) := by
      rw [← hfac1, ← hfac2]; ring
    rw [hrew, Real.mul_rpow (Real.exp_pos _).le (by positivity)]
    have he1 : (Real.exp (y / β)) ^ (β - 1) * Real.exp (y / β) = Real.exp y := by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; field_simp [show β ≠ 0 by linarith]; ring
    have hrew2 : (Real.exp (y / β)) ^ (β - 1) * (1 + u) ^ (β - 1) * (Real.exp (y / β) * (1 - u)) =
        Real.exp y * ((1 + u) ^ (β - 1) * (1 - u)) := by
      rw [← he1]; ring
    rw [hrew2]
    have hle1 : (1 + u) ^ (β - 1) ≤ (1 + u) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at hle1
    have hprod_le : (1 + u) ^ (β - 1) * (1 - u) ≤ 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos y).le
    linarith

lemma neg_H'_eq_integral {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) (y : ℝ) :
    -H'_fn β y =
      ((1 - 1 / β) * (2 : ℝ) ^ β / 2) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t)) := by
  have hβ0 : 0 < β := by linarith
  set C := (1 - 1 / β) * (2 : ℝ) ^ β
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hint_plus : IntegrableOn (fun t : ℝ => Real.exp (-t) * f_fn β (y + t)) (Set.Ioi 0) := by
    refine hint_exp.mono' ?_ ?_
    · exact (Real.continuous_exp.comp continuous_neg |>.mul
        (Continuous.rpow_const (Real.continuous_cosh.comp ((continuous_const.add continuous_id).div_const β))
          (fun t => Or.inl (Real.cosh_pos _).ne'))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (f_fn_pos β _).le)]
      have hle := f_fn_le_one hβ2.le (y + t)
      nlinarith [Real.exp_pos (-t)]
  have hint_minus : IntegrableOn (fun t : ℝ => Real.exp (-t) * f_fn β (y - t)) (Set.Ioi 0) := by
    refine hint_exp.mono' ?_ ?_
    · exact (Real.continuous_exp.comp continuous_neg |>.mul
        (Continuous.rpow_const (Real.continuous_cosh.comp ((continuous_const.sub continuous_id).div_const β))
          (fun t => Or.inl (Real.cosh_pos _).ne'))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (f_fn_pos β _).le)]
      have hle := f_fn_le_one hβ2.le (y - t)
      nlinarith [Real.exp_pos (-t)]
  let g₁ : ℝ → ℝ := fun t => Real.exp (-t) * (H'_fn β (y + t) + H_fn β (y + t))
  have hg₁_d : ∀ t : ℝ, HasDerivAt g₁ (-C * (Real.exp (-t) * f_fn β (y + t))) t := by
    intro t
    have hde : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
      convert hneg.exp using 1; ring
    have hshift : HasDerivAt (fun s : ℝ => y + s) 1 t := by
      simpa using (hasDerivAt_const t y).fun_add (hasDerivAt_id' t)
    have hH1 : HasDerivAt (fun s => H'_fn β (y + s))
        (H_fn β (y + t) - C * f_fn β (y + t)) t := by
      simpa only [Function.comp_def, mul_one] using HasDerivAt.comp t (H'_fn_hasDerivAt hβ0 (y + t)) hshift
    have hH0 : HasDerivAt (fun s => H_fn β (y + s)) (H'_fn β (y + t)) t := by
      simpa only [Function.comp_def, mul_one] using HasDerivAt.comp t (H_fn_hasDerivAt hβ0 (y + t)) hshift
    convert hde.fun_mul (hH1.fun_add hH0) using 1; ring
  have hg₁_lim : Tendsto g₁ atTop (𝓝 0) := by
    have hshift : Tendsto (fun t : ℝ => y + t) atTop atTop := tendsto_atTop_add_const_left atTop y tendsto_id
    have h1 := (H'_fn_tendsto_zero hβ1 hβ2).comp hshift
    have h2 := (H_fn_tendsto_zero hβ1 hβ2).comp hshift
    have h3 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [g₁] using h3.mul (h1.add h2)
  have hint₁ := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hg₁_d t) (hint_plus.const_mul (-C)) hg₁_lim
  let g₂ : ℝ → ℝ := fun t => Real.exp (-t) * (H'_fn β (y - t) - H_fn β (y - t))
  have hg₂_d : ∀ t : ℝ, HasDerivAt g₂ (C * (Real.exp (-t) * f_fn β (y - t))) t := by
    intro t
    have hde : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
      convert hneg.exp using 1; ring
    have hshift : HasDerivAt (fun s : ℝ => y - s) (-1) t := by
      simpa using (hasDerivAt_const t y).fun_sub (hasDerivAt_id' t)
    have hH1 : HasDerivAt (fun s => H'_fn β (y - s))
        (-(H_fn β (y - t) - C * f_fn β (y - t))) t := by
      have hcomp : HasDerivAt (fun s => H'_fn β (y - s))
          ((H_fn β (y - t) - C * f_fn β (y - t)) * (-1)) t := by
        simpa only [Function.comp_def] using HasDerivAt.comp t (H'_fn_hasDerivAt hβ0 (y - t)) hshift
      convert hcomp using 1; ring
    have hH0 : HasDerivAt (fun s => H_fn β (y - s)) (-H'_fn β (y - t)) t := by
      have hcomp : HasDerivAt (fun s => H_fn β (y - s)) (H'_fn β (y - t) * (-1)) t := by
        simpa only [Function.comp_def] using HasDerivAt.comp t (H_fn_hasDerivAt hβ0 (y - t)) hshift
      convert hcomp using 1; ring
    convert hde.fun_mul (hH1.fun_sub hH0) using 1; ring
  have hg₂_lim : Tendsto g₂ atTop (𝓝 0) := by
    have hshift : Tendsto (fun t : ℝ => t - y) atTop atTop := by
      have := tendsto_atTop_add_const_right atTop (-y) tendsto_id
      simpa [sub_eq_add_neg] using this
    have h1 : Tendsto (fun t : ℝ => H'_fn β (y - t)) atTop (𝓝 0) := by
      have h := ((H'_fn_tendsto_zero hβ1 hβ2).comp hshift).neg
      rw [neg_zero] at h
      refine h.congr fun t => ?_
      have hrew : y - t = -(t - y) := by ring
      show -H'_fn β (t - y) = H'_fn β (y - t)
      rw [hrew, H'_fn_odd]
    have h2 : Tendsto (fun t : ℝ => H_fn β (y - t)) atTop (𝓝 0) := by
      have h := (H_fn_tendsto_zero hβ1 hβ2).comp hshift
      refine h.congr fun t => ?_
      have hrew : y - t = -(t - y) := by ring
      show H_fn β (t - y) = H_fn β (y - t)
      rw [hrew, H_fn_even]
    have h3 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [g₂] using h3.mul (h1.sub h2)
  have hint₂ := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hg₂_d t) (hint_minus.const_mul C) hg₂_lim
  simp only [g₁, g₂, neg_zero, Real.exp_zero, one_mul, add_zero, sub_zero, zero_sub] at hint₁ hint₂
  rw [integral_const_mul] at hint₁ hint₂
  have hsub_int : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t)) =
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * f_fn β (y - t)) -
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * f_fn β (y + t)) := by
    have hrew : (fun t : ℝ => Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t))) =
        fun t => Real.exp (-t) * f_fn β (y - t) - Real.exp (-t) * f_fn β (y + t) := by
      ext t; ring
    rw [hrew, integral_sub hint_minus hint_plus]
  rw [hsub_int]
  linarith

/-! ### Monotonicity of `H'/f'` and Concave Transform `H = Φ(f)` -/

private lemma ratio_kernel_pos_and_strictMono {δ : ℝ} (hδ : 0 < δ) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ((1 - x) ^ (-δ) - (1 + x) ^ (-δ)) / x) ∧
    StrictMonoOn (fun x : ℝ => ((1 - x) ^ (-δ) - (1 + x) ^ (-δ)) / x) (Set.Ioo 0 1) := by
  let g : ℝ → ℝ := fun x => ((1 - x) ^ (-δ) - (1 + x) ^ (-δ)) / x
  let q : ℝ → ℝ := fun x =>
    δ * x * ((1 - x) ^ (-δ - 1) + (1 + x) ^ (-δ - 1)) - ((1 - x) ^ (-δ) - (1 + x) ^ (-δ))
  have hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < g x := by
    intro x hx
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have hlt : (1 + x) ^ (-δ) < (1 - x) ^ (-δ) := by
      rw [Real.rpow_neg h1px.le, Real.rpow_neg h1mx.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1mx δ)
        (Real.rpow_lt_rpow h1mx.le (by linarith [hx.1]) hδ)
    exact div_pos (by linarith) hx.1
  refine ⟨hpos, ?_⟩
  have hq_d : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt q (δ * (δ + 1) * x * ((1 - x) ^ (-δ - 2) - (1 + x) ^ (-δ - 2))) x := by
    intro x hx
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have hm1 : HasDerivAt (fun t : ℝ => (1 - t) ^ (-δ - 1)) ((δ + 1) * (1 - x) ^ (-δ - 2)) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      convert hlin.rpow_const (Or.inl h1mx.ne') (p := -δ - 1) using 1
      have : -δ - 1 - 1 = -δ - 2 := by ring
      rw [this]; ring
    have hp1 : HasDerivAt (fun t : ℝ => (1 + t) ^ (-δ - 1)) (-(δ + 1) * (1 + x) ^ (-δ - 2)) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
      convert hlin.rpow_const (Or.inl h1px.ne') (p := -δ - 1) using 1
      have : -δ - 1 - 1 = -δ - 2 := by ring
      rw [this]; ring
    have hm0 : HasDerivAt (fun t : ℝ => (1 - t) ^ (-δ)) (δ * (1 - x) ^ (-δ - 1)) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      convert hlin.rpow_const (Or.inl h1mx.ne') (p := -δ) using 1; ring
    have hp0 : HasDerivAt (fun t : ℝ => (1 + t) ^ (-δ)) (-δ * (1 + x) ^ (-δ - 1)) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
      convert hlin.rpow_const (Or.inl h1px.ne') (p := -δ) using 1; ring
    have hprod := ((hasDerivAt_id' x).const_mul δ).fun_mul (hm1.fun_add hp1)
    convert hprod.fun_sub (hm0.fun_sub hp0) using 1; ring
  have hq_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < q x := by
    have hmono : StrictMonoOn q (Set.Ico 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      · intro x hx; exact (hq_d x hx).continuousAt.continuousWithinAt
      · intro x hx; rw [interior_Ico] at hx
        rw [(hq_d x ⟨hx.1.le, hx.2⟩).deriv]
        have h1mx : 0 < 1 - x := by linarith [hx.2]
        have h1px : 0 < 1 + x := by linarith [hx.1]
        have hlt : (1 + x) ^ (-δ - 2) < (1 - x) ^ (-δ - 2) := by
          have he : -δ - 2 = -(δ + 2) := by ring
          rw [he, Real.rpow_neg h1px.le, Real.rpow_neg h1mx.le]
          exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1mx (δ + 2))
            (Real.rpow_lt_rpow h1mx.le (by linarith [hx.1]) (by linarith))
        have hdiff : 0 < (1 - x) ^ (-δ - 2) - (1 + x) ^ (-δ - 2) := by linarith
        exact mul_pos (mul_pos (mul_pos hδ (by linarith)) hx.1) hdiff
    intro x hx
    have h0 := hmono ⟨le_refl _, one_pos⟩ ⟨hx.1.le, hx.2⟩ hx.1
    simp only [q, mul_zero, zero_mul, sub_zero, add_zero, Real.one_rpow, sub_self] at h0
    exact h0
  have hg_d : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (q x / x ^ 2) x := by
    intro x hx
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have hm0 : HasDerivAt (fun t : ℝ => (1 - t) ^ (-δ)) (δ * (1 - x) ^ (-δ - 1)) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      convert hlin.rpow_const (Or.inl h1mx.ne') (p := -δ) using 1; ring
    have hp0 : HasDerivAt (fun t : ℝ => (1 + t) ^ (-δ)) (-δ * (1 + x) ^ (-δ - 1)) x := by
      have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
      convert hlin.rpow_const (Or.inl h1px.ne') (p := -δ) using 1; ring
    convert (hm0.fun_sub hp0).fun_div (hasDerivAt_id' x) hx.1.ne' using 1
    dsimp only [q]; ring
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro x hx; exact (hg_d x hx).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ioo] at hx
    rw [(hg_d x hx).deriv]
    exact div_pos (hq_pos x hx) (sq_pos_of_pos hx.1)

lemma f_fn_hasDerivAt {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    HasDerivAt (f_fn β) (-(2 - β) / β * Real.tanh (y / β) * f_fn β y) y := by
  have hlin : HasDerivAt (fun t : ℝ => t / β) (1 / β) y := by
    simpa using (hasDerivAt_id' y).div_const β
  have hc : HasDerivAt (fun t : ℝ => Real.cosh (t / β)) (Real.sinh (y / β) * (1 / β)) y := by
    simpa only [Function.comp_def] using HasDerivAt.comp y (Real.hasDerivAt_cosh (y / β)) hlin
  have hpow := hc.rpow_const (Or.inl (Real.cosh_pos _).ne') (p := -(2 - β))
  have hf_eq : f_fn β = fun t => (Real.cosh (t / β)) ^ (-(2 - β)) := rfl
  rw [hf_eq]
  convert hpow using 1
  dsimp only
  rw [Real.tanh_eq_sinh_div_cosh]
  have hpow_sub : (Real.cosh (y / β)) ^ (-(2 - β) - 1) =
      (Real.cosh (y / β)) ^ (-(2 - β)) / Real.cosh (y / β) := by
    rw [Real.rpow_sub (Real.cosh_pos _), Real.rpow_one]
  rw [hpow_sub]
  field_simp [hβ.ne', (Real.cosh_pos (y / β)).ne']

lemma tanh_bounds_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x ∧ Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  have hlt : Real.sinh x < Real.cosh x := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-x)]
  exact ⟨div_pos hsh hch, (div_lt_one hch).mpr hlt⟩

lemma tanh_strictMono : StrictMono Real.tanh := by
  have hd : ∀ x : ℝ, HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
    intro x
    have hrew : Real.tanh = fun t => Real.sinh t / Real.cosh t := by
      ext t; exact Real.tanh_eq_sinh_div_cosh t
    rw [hrew]
    convert (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
    have h1 := Real.cosh_sq_sub_sinh_sq x
    field_simp [(Real.cosh_pos x).ne']
    linarith
  apply strictMono_of_deriv_pos
  intro x
  rw [(hd x).deriv]
  exact inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos x))

lemma f_fn_strictAntiOn {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    StrictAntiOn (f_fn β) (Set.Ici 0) := by
  have hβ0 : 0 < β := by linarith
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · intro y _; exact (f_fn_hasDerivAt hβ0 y).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    rw [(f_fn_hasDerivAt hβ0 y).deriv]
    have ht := (tanh_bounds_pos (div_pos hy hβ0)).1
    have hf := f_fn_pos β y
    have hneg : -(2 - β) / β < 0 := div_neg_of_neg_of_pos (by linarith) hβ0
    nlinarith [mul_pos ht hf]

lemma H'_div_f'_pos_and_mono {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    (∀ y > 0, 0 < -H'_fn β y) ∧
    MonotoneOn (fun y : ℝ => H'_fn β y / (-(2 - β) / β * Real.tanh (y / β) * f_fn β y)) (Set.Ioi 0) := by
  have hβ0 : 0 < β := by linarith
  set δ := 2 - β
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  set C := (1 - 1 / β) * (2 : ℝ) ^ β
  have hC0 : 0 < C := by
    have : 0 < 1 - 1 / β := by
      have : 1 / β < 1 := (div_lt_one hβ0).mpr hβ1
      linarith
    positivity
  -- Key identity for any y > 0 and t > 0:
  -- f(y - t) - f(y + t) = f(y) * f(t) * ((1 - Y U)^{-δ} - (1 + Y U)^{-δ})
  have hdiff_eq : ∀ y t : ℝ, 0 < y → 0 < t →
      f_fn β (y - t) - f_fn β (y + t) =
        f_fn β y * f_fn β t *
          ((1 - Real.tanh (y / β) * Real.tanh (t / β)) ^ (-δ) -
           (1 + Real.tanh (y / β) * Real.tanh (t / β)) ^ (-δ)) := by
    intro y t hy ht
    set Y := Real.tanh (y / β)
    set U := Real.tanh (t / β)
    have hY := tanh_bounds_pos (div_pos hy hβ0)
    have hU := tanh_bounds_pos (div_pos ht hβ0)
    have h1m : 0 < 1 - Y * U := by nlinarith
    have h1p : 0 < 1 + Y * U := by nlinarith
    have hch_sub : Real.cosh ((y - t) / β) = Real.cosh (y / β) * Real.cosh (t / β) * (1 - Y * U) := by
      rw [sub_div, Real.cosh_sub]
      dsimp only [Y, U]
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos (y / β)).ne', (Real.cosh_pos (t / β)).ne']
    have hch_add : Real.cosh ((y + t) / β) = Real.cosh (y / β) * Real.cosh (t / β) * (1 + Y * U) := by
      rw [add_div, Real.cosh_add]
      dsimp only [Y, U]
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos (y / β)).ne', (Real.cosh_pos (t / β)).ne']
    unfold f_fn
    rw [hch_sub, hch_add,
      Real.mul_rpow (mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le) h1m.le,
      Real.mul_rpow (Real.cosh_pos _).le (Real.cosh_pos _).le,
      Real.mul_rpow (mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le) h1p.le,
      Real.mul_rpow (Real.cosh_pos _).le (Real.cosh_pos _).le]
    dsimp only [δ]; ring
  -- Integral formula for H'/f'
  have hratio_eq : ∀ y : ℝ, 0 < y →
      H'_fn β y / (-(2 - β) / β * Real.tanh (y / β) * f_fn β y) =
        (C / (2 * (δ / β))) *
          ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-t) * f_fn β t *
              (((1 - Real.tanh (y / β) * Real.tanh (t / β)) ^ (-δ) -
                (1 + Real.tanh (y / β) * Real.tanh (t / β)) ^ (-δ)) / Real.tanh (y / β)) := by
    intro y hy
    set Y := Real.tanh (y / β)
    have hY0 : 0 < Y := (tanh_bounds_pos (div_pos hy hβ0)).1
    have hf0 : 0 < f_fn β y := f_fn_pos β y
    have h1 := neg_H'_eq_integral hβ1 hβ2 y
    have hrew : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t)) =
        (Y * f_fn β y) * ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t) * f_fn β t *
            (((1 - Y * Real.tanh (t / β)) ^ (-δ) - (1 + Y * Real.tanh (t / β)) ^ (-δ)) / Y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hdiff_eq y t hy ht]
      dsimp only [Y] at hY0 ⊢
      field_simp [hY0.ne']
    rw [hrew] at h1
    have hH'_eq : H'_fn β y = -(C / 2 * (Y * f_fn β y *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * f_fn β t *
          (((1 - Y * Real.tanh (t / β)) ^ (-δ) - (1 + Y * Real.tanh (t / β)) ^ (-δ)) / Y))) := by
      dsimp only [C]; linarith
    rw [hH'_eq]
    have hden_ne : δ / β ≠ 0 := (div_pos hδ0 hβ0).ne'
    dsimp only [Y, δ] at hY0 hδ0 ⊢
    field_simp [hY0.ne', hf0.ne', hβ0.ne', hδ0.ne']
  have hint_ker : ∀ y : ℝ, 0 < y →
      IntegrableOn (fun t : ℝ => Real.exp (-t) * f_fn β t *
        (((1 - Real.tanh (y / β) * Real.tanh (t / β)) ^ (-δ) -
          (1 + Real.tanh (y / β) * Real.tanh (t / β)) ^ (-δ)) / Real.tanh (y / β))) (Set.Ioi 0) := by
    intro y hy
    set Y := Real.tanh (y / β)
    have hY0 : 0 < Y := (tanh_bounds_pos (div_pos hy hβ0)).1
    have hf0 : 0 < f_fn β y := f_fn_pos β y
    have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have hint_diff : IntegrableOn (fun t : ℝ => Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t))) (Set.Ioi 0) := by
      refine hint_exp.mono' ?_ ?_
      · exact (Real.continuous_exp.comp continuous_neg |>.mul
          ((Continuous.rpow_const (Real.continuous_cosh.comp ((continuous_const.sub continuous_id).div_const β))
            (fun t => Or.inl (Real.cosh_pos _).ne')).sub
           (Continuous.rpow_const (Real.continuous_cosh.comp ((continuous_const.add continuous_id).div_const β))
            (fun t => Or.inl (Real.cosh_pos _).ne')))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 := f_fn_pos β (y - t)
        have h2 := f_fn_le_one hβ2.le (y - t)
        have h3 := f_fn_pos β (y + t)
        have h4 := f_fn_le_one hβ2.le (y + t)
        have habs : |f_fn β (y - t) - f_fn β (y + t)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        nlinarith [Real.exp_pos (-t)]
    have hscaled : IntegrableOn (fun t : ℝ => (Y * f_fn β y)⁻¹ * (Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t)))) (Set.Ioi 0) :=
      hint_diff.const_mul (Y * f_fn β y)⁻¹
    refine hscaled.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    rw [hdiff_eq y t hy ht]
    dsimp only [Y] at hY0 ⊢
    field_simp [hY0.ne', hf0.ne']
  constructor
  · intro y hy
    rw [neg_H'_eq_integral hβ1 hβ2 y]
    have hpos_int : 0 < ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t)) := by
      -- Continuous, nonnegative on (0, ∞), and strictly positive at t = y > 0
      have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t))) (Set.Ioi 0) :=
        (Real.continuous_exp.comp continuous_neg |>.mul
          ((Continuous.rpow_const (Real.continuous_cosh.comp ((continuous_const.sub continuous_id).div_const β))
            (fun t => Or.inl (Real.cosh_pos _).ne')).sub
           (Continuous.rpow_const (Real.continuous_cosh.comp ((continuous_const.add continuous_id).div_const β))
            (fun t => Or.inl (Real.cosh_pos _).ne')))).continuousOn
      have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t)) := by
        intro t ht
        rw [hdiff_eq y t hy ht]
        have hY := tanh_bounds_pos (div_pos hy hβ0)
        have hU := tanh_bounds_pos (div_pos ht hβ0)
        have hker := (ratio_kernel_pos_and_strictMono hδ0).1 (Real.tanh (y / β) * Real.tanh (t / β))
          ⟨mul_pos hY.1 hU.1, by nlinarith⟩
        have hpos_d : 0 < (1 - Real.tanh (y / β) * Real.tanh (t / β)) ^ (-δ) -
            (1 + Real.tanh (y / β) * Real.tanh (t / β)) ^ (-δ) := by
          have := (div_pos_iff_of_pos_right (mul_pos hY.1 hU.1)).mp hker
          exact this
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (f_fn_pos β y).le (f_fn_pos β t).le) hpos_d.le)
      have hstrict_at : 0 < Real.exp (-y) * (f_fn β (y - y) - f_fn β (y + y)) := by
        rw [hdiff_eq y y hy hy]
        have hY := tanh_bounds_pos (div_pos hy hβ0)
        have hker := (ratio_kernel_pos_and_strictMono hδ0).1 (Real.tanh (y / β) * Real.tanh (y / β))
          ⟨mul_pos hY.1 hY.1, by nlinarith⟩
        have hpos_d : 0 < (1 - Real.tanh (y / β) * Real.tanh (y / β)) ^ (-δ) -
            (1 + Real.tanh (y / β) * Real.tanh (y / β)) ^ (-δ) :=
          (div_pos_iff_of_pos_right (mul_pos hY.1 hY.1)).mp hker
        exact mul_pos (Real.exp_pos _) (mul_pos (mul_pos (f_fn_pos β y) (f_fn_pos β y)) hpos_d)
      have hint_d : IntegrableOn (fun t : ℝ => Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t))) (Set.Ioi 0) := by
        have hsc : IntegrableOn (fun t : ℝ => (Real.tanh (y / β) * f_fn β y) * (Real.exp (-t) * f_fn β t *
            (((1 - Real.tanh (y / β) * Real.tanh (t / β)) ^ (-δ) -
              (1 + Real.tanh (y / β) * Real.tanh (t / β)) ^ (-δ)) / Real.tanh (y / β)))) (Set.Ioi 0) :=
          (hint_ker y hy).const_mul (Real.tanh (y / β) * f_fn β y)
        refine hsc.congr_fun (fun t ht => ?_) measurableSet_Ioi
        rw [hdiff_eq y t hy ht]
        have hY0 := (tanh_bounds_pos (div_pos hy hβ0)).1
        field_simp [hY0.ne']
      exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi hnn) hint_d).mpr
        (by
          have hcont_g : Continuous (fun t : ℝ => Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t))) :=
            Real.continuous_exp.comp continuous_neg |>.mul
              ((Continuous.rpow_const (Real.continuous_cosh.comp ((continuous_const.sub continuous_id).div_const β))
                (fun t => Or.inl (Real.cosh_pos _).ne')).sub
               (Continuous.rpow_const (Real.continuous_cosh.comp ((continuous_const.add continuous_id).div_const β))
                (fun t => Or.inl (Real.cosh_pos _).ne')))
          have hopen : IsOpen (Set.Ioi (0 : ℝ) ∩ {t : ℝ | 0 < Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t))}) :=
            isOpen_Ioi.inter (isOpen_lt continuous_const hcont_g)
          have hne : (Set.Ioi (0 : ℝ) ∩ {t : ℝ | 0 < Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t))}).Nonempty :=
            ⟨y, hy, hstrict_at⟩
          have hsub : Set.Ioi (0 : ℝ) ∩ {t : ℝ | 0 < Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t))} ⊆
              Function.support (fun t : ℝ => Real.exp (-t) * (f_fn β (y - t) - f_fn β (y + t))) ∩ Set.Ioi 0 :=
            fun t ⟨ht1, ht2⟩ => ⟨ne_of_gt ht2, ht1⟩
          exact lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hsub))
    exact mul_pos (by positivity) hpos_int
  · intro y₁ hy₁ y₂ hy₂ hle
    have hy₁pos : 0 < y₁ := hy₁
    have hy₂pos : 0 < y₂ := hy₂
    show H'_fn β y₁ / (-(2 - β) / β * Real.tanh (y₁ / β) * f_fn β y₁) ≤
      H'_fn β y₂ / (-(2 - β) / β * Real.tanh (y₂ / β) * f_fn β y₂)
    rw [hratio_eq y₁ hy₁pos, hratio_eq y₂ hy₂pos]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine setIntegral_mono_on (hint_ker y₁ hy₁pos) (hint_ker y₂ hy₂pos) measurableSet_Ioi fun t ht => ?_
    have htpos : 0 < t := ht
    have hY₁ := tanh_bounds_pos (div_pos hy₁pos hβ0)
    have hY₂ := tanh_bounds_pos (div_pos hy₂pos hβ0)
    have hU := tanh_bounds_pos (div_pos htpos hβ0)
    have hY_le : Real.tanh (y₁ / β) ≤ Real.tanh (y₂ / β) :=
      tanh_strictMono.monotone (div_le_div_of_nonneg_right hle hβ0.le)
    have hker_mono :
        ((1 - Real.tanh (y₁ / β) * Real.tanh (t / β)) ^ (-δ) -
          (1 + Real.tanh (y₁ / β) * Real.tanh (t / β)) ^ (-δ)) / Real.tanh (y₁ / β) ≤
        ((1 - Real.tanh (y₂ / β) * Real.tanh (t / β)) ^ (-δ) -
          (1 + Real.tanh (y₂ / β) * Real.tanh (t / β)) ^ (-δ)) / Real.tanh (y₂ / β) := by
      have h1 := (ratio_kernel_pos_and_strictMono hδ0).2.monotoneOn
        ⟨mul_pos hY₁.1 hU.1, by nlinarith⟩ ⟨mul_pos hY₂.1 hU.1, by nlinarith⟩
        (mul_le_mul_of_nonneg_right hY_le hU.1.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hU.1.le
      have hrew1 : ((1 - Real.tanh (y₁ / β) * Real.tanh (t / β)) ^ (-δ) -
          (1 + Real.tanh (y₁ / β) * Real.tanh (t / β)) ^ (-δ)) /
          (Real.tanh (y₁ / β) * Real.tanh (t / β)) * Real.tanh (t / β) =
          ((1 - Real.tanh (y₁ / β) * Real.tanh (t / β)) ^ (-δ) -
          (1 + Real.tanh (y₁ / β) * Real.tanh (t / β)) ^ (-δ)) / Real.tanh (y₁ / β) := by
        field_simp [hY₁.1.ne', hU.1.ne']
      have hrew2 : ((1 - Real.tanh (y₂ / β) * Real.tanh (t / β)) ^ (-δ) -
          (1 + Real.tanh (y₂ / β) * Real.tanh (t / β)) ^ (-δ)) /
          (Real.tanh (y₂ / β) * Real.tanh (t / β)) * Real.tanh (t / β) =
          ((1 - Real.tanh (y₂ / β) * Real.tanh (t / β)) ^ (-δ) -
          (1 + Real.tanh (y₂ / β) * Real.tanh (t / β)) ^ (-δ)) / Real.tanh (y₂ / β) := by
        field_simp [hY₂.1.ne', hU.1.ne']
      linarith
    exact mul_le_mul_of_nonneg_left hker_mono (mul_nonneg (Real.exp_pos _).le (f_fn_pos β t).le)

/-- For `1 < β < 2`, `H_fn β` is a strictly increasing, concave function of `f_fn β`:
    if `f_fn β y₀ > (f_fn β y₁ + f_fn β y₂) / 2`, then `H_fn β y₀ > (H_fn β y₁ + H_fn β y₂) / 2`. -/
lemma H_fn_jensen_of_f_fn {β y₀ y₁ y₂ : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (hf : (f_fn β y₁ + f_fn β y₂) / 2 < f_fn β y₀) :
    (H_fn β y₁ + H_fn β y₂) / 2 < H_fn β y₀ := by
  have hβ0 : 0 < β := by linarith
  -- Replace y₀, y₁, y₂ by |y₀|, |y₁|, |y₂| ≥ 0 using evenness
  have hH_abs : ∀ y : ℝ, H_fn β |y| = H_fn β y := fun y => by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, H_fn_even]
  have hf_abs : ∀ y : ℝ, f_fn β |y| = f_fn β y := fun y => by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, f_fn_even]
  rw [← hH_abs y₀, ← hH_abs y₁, ← hH_abs y₂]
  rw [← hf_abs y₀, ← hf_abs y₁, ← hf_abs y₂] at hf
  set a₀ := |y₀|
  set a₁ := |y₁|
  set a₂ := |y₂|
  have ha₀ : 0 ≤ a₀ := abs_nonneg _
  have ha₁ : 0 ≤ a₁ := abs_nonneg _
  have ha₂ : 0 ≤ a₂ := abs_nonneg _
  -- H is strictly decreasing on [0, ∞)
  have hH_anti : StrictAntiOn (H_fn β) (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · intro y _; exact (H_fn_hasDerivAt hβ0 y).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(H_fn_hasDerivAt hβ0 y).deriv]
      have := (H'_div_f'_pos_and_mono hβ1 hβ2).1 y hy
      linarith
  have hf_anti := f_fn_strictAntiOn hβ1 hβ2
  clear_value a₁ a₂
  wlog h12 : a₁ ≤ a₂ generalizing a₁ a₂
  · have := this a₂ a₁ (by linarith) ha₂ ha₁ (le_of_not_ge h12)
    linarith
  rcases eq_or_lt_of_le h12 with heq12 | h12_lt
  · rw [heq12] at hf ⊢
    have hf_lt : f_fn β a₂ < f_fn β a₀ := by linarith
    have ha_lt : a₀ < a₂ := by
      by_contra hge
      exact not_le.mpr hf_lt (hf_anti.antitoneOn ha₂ ha₀ (le_of_not_gt hge))
    have hH_lt : H_fn β a₂ < H_fn β a₀ := hH_anti ha₀ ha₂ ha_lt
    linarith
  · -- a₁ < a₂: pick y_* ∈ (a₁, a₂) with f(y_*) = (f(a₁) + f(a₂)) / 2 by IVT
    have hf12 : f_fn β a₂ < f_fn β a₁ := hf_anti ha₁ ha₂ h12_lt
    have hf_cont : ContinuousOn (f_fn β) (Set.Icc a₁ a₂) :=
      fun y _ => (f_fn_hasDerivAt hβ0 y).continuousAt.continuousWithinAt
    have hmid_mem : (f_fn β a₁ + f_fn β a₂) / 2 ∈ Set.Icc (f_fn β a₂) (f_fn β a₁) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨ys, hys_mem, hys_eq⟩ := intermediate_value_Icc' h12_lt.le hf_cont hmid_mem
    have hys_gt : a₁ < ys := by
      rcases eq_or_lt_of_le hys_mem.1 with rfl | h
      · linarith
      · exact h
    have hys_lt : ys < a₂ := by
      rcases eq_or_lt_of_le hys_mem.2 with rfl | h
      · linarith
      · exact h
    have ha0_lt_ys : a₀ < ys := by
      by_contra hge
      have h1 : f_fn β a₀ ≤ f_fn β ys := hf_anti.antitoneOn (le_trans ha₁ hys_gt.le) ha₀ (le_of_not_gt hge)
      linarith
    have hH_strict : H_fn β ys < H_fn β a₀ := hH_anti ha₀ (le_trans ha₁ hys_gt.le) ha0_lt_ys
    -- Apply Cauchy MVT on [a₁, ys] and [ys, a₂]
    obtain ⟨c₁, hc₁, hratio₁⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (f_fn β) (fun y => -(2 - β) / β * Real.tanh (y / β) * f_fn β y) hys_gt
      (fun y _ => (f_fn_hasDerivAt hβ0 y).continuousAt.continuousWithinAt)
      (fun y _ => f_fn_hasDerivAt hβ0 y)
      (H_fn β) (H'_fn β)
      (fun y _ => (H_fn_hasDerivAt hβ0 y).continuousAt.continuousWithinAt)
      (fun y _ => H_fn_hasDerivAt hβ0 y)
    obtain ⟨c₂, hc₂, hratio₂⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (f_fn β) (fun y => -(2 - β) / β * Real.tanh (y / β) * f_fn β y) hys_lt
      (fun y _ => (f_fn_hasDerivAt hβ0 y).continuousAt.continuousWithinAt)
      (fun y _ => f_fn_hasDerivAt hβ0 y)
      (H_fn β) (H'_fn β)
      (fun y _ => (H_fn_hasDerivAt hβ0 y).continuousAt.continuousWithinAt)
      (fun y _ => H_fn_hasDerivAt hβ0 y)
    have hc₁_pos : 0 < c₁ := lt_of_le_of_lt ha₁ hc₁.1
    have hc₂_pos : 0 < c₂ := lt_trans hc₁_pos (lt_trans hc₁.2 hc₂.1)
    have hmono := (H'_div_f'_pos_and_mono hβ1 hβ2).2 hc₁_pos hc₂_pos (lt_trans hc₁.2 hc₂.1).le
    have hfc₁_neg : -(2 - β) / β * Real.tanh (c₁ / β) * f_fn β c₁ < 0 := by
      have ht := (tanh_bounds_pos (div_pos hc₁_pos hβ0)).1
      have hneg : -(2 - β) / β < 0 := div_neg_of_neg_of_pos (by linarith) hβ0
      nlinarith [mul_pos ht (f_fn_pos β c₁)]
    have hfc₂_neg : -(2 - β) / β * Real.tanh (c₂ / β) * f_fn β c₂ < 0 := by
      have ht := (tanh_bounds_pos (div_pos hc₂_pos hβ0)).1
      have hneg : -(2 - β) / β < 0 := div_neg_of_neg_of_pos (by linarith) hβ0
      nlinarith [mul_pos ht (f_fn_pos β c₂)]
    have hstep_f : f_fn β ys - f_fn β a₁ = f_fn β a₂ - f_fn β ys := by linarith
    have hstep_neg : f_fn β ys - f_fn β a₁ < 0 := by linarith
    have hr1 : H'_fn β c₁ / (-(2 - β) / β * Real.tanh (c₁ / β) * f_fn β c₁) =
        (H_fn β ys - H_fn β a₁) / (f_fn β ys - f_fn β a₁) := by
      rw [div_eq_div_iff hfc₁_neg.ne hstep_neg.ne]; linarith
    have hr2 : H'_fn β c₂ / (-(2 - β) / β * Real.tanh (c₂ / β) * f_fn β c₂) =
        (H_fn β a₂ - H_fn β ys) / (f_fn β a₂ - f_fn β ys) := by
      rw [div_eq_div_iff hfc₂_neg.ne (by linarith : f_fn β a₂ - f_fn β ys ≠ 0)]; linarith
    dsimp only at hmono
    rw [hr1, hr2, ← hstep_f] at hmono
    have hH_conc : H_fn β a₂ - H_fn β ys ≤ H_fn β ys - H_fn β a₁ := by
      have hmul := mul_le_mul_of_nonpos_right hmono hstep_neg.le
      rwa [div_mul_cancel₀ _ hstep_neg.ne, div_mul_cancel₀ _ hstep_neg.ne] at hmul
    linarith

/-! ### Secant Inequality and Reduction to `sech(α y)` -/

private lemma log_cosh_convex : ConvexOn ℝ Set.univ (fun t : ℝ => Real.log (Real.cosh t)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => -Real.log (Real.cosh x)) (-Real.tanh t) t := by
    intro t
    have := ((Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne').neg
    rwa [← Real.tanh_eq_sinh_div_cosh] at this
  have hsc : StrictConcaveOn ℝ Set.univ (fun t : ℝ => -Real.log (Real.cosh t)) :=
    strictConcaveOn_of_deriv_strictAnti_aux convex_univ
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => hd t)
      (by intro x _ y _ hxy; linarith [tanh_strictMono hxy])
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := hsc.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  linarith

private lemma secant_poly_pos {V t : ℝ} (hV0 : 0 ≤ V) (hV1 : V ≤ 1 - 1 / Real.sqrt 2)
    (ht0 : 0 < t) (ht1 : t < 1) :
    1 + V * t < (1 - V ^ 2 * t) * Real.sqrt (1 + t) := by
  have hrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_gt : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hV_lt : V < 0.3 := by
    have hlt142 : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hdiv : (0.7 : ℝ) < 1 / Real.sqrt 2 := by
      rw [lt_div_iff₀ hrt2_pos]; linarith
    linarith
  have hpos_lhs : 0 < 1 + V * t := by nlinarith
  have hpos_rhs1 : 0 < 1 - V ^ 2 * t := by nlinarith
  have hpos_rhs : 0 < (1 - V ^ 2 * t) * Real.sqrt (1 + t) :=
    mul_pos hpos_rhs1 (Real.sqrt_pos.mpr (by linarith))
  -- Square both sides: need (1 + V t)^2 < (1 - V^2 t)^2 (1 + t)
  suffices hsq : (1 + V * t) ^ 2 < (1 - V ^ 2 * t) ^ 2 * (1 + t) by
    have hsq_rhs : ((1 - V ^ 2 * t) * Real.sqrt (1 + t)) ^ 2 = (1 - V ^ 2 * t) ^ 2 * (1 + t) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  -- At t = 1: P(1) = 1 - 2 V - 5 V^2 + 2 V^4 = (√2 (1 - V^2) - (1 + V)) (√2 (1 - V^2) + (1 + V)) ≥ 0
  have hP1 : 0 ≤ 1 - 2 * V - 5 * V ^ 2 + 2 * V ^ 4 := by
    have hfac : 1 - 2 * V - 5 * V ^ 2 + 2 * V ^ 4 =
        (Real.sqrt 2 * (1 - V ^ 2) - (1 + V)) * (Real.sqrt 2 * (1 - V ^ 2) + (1 + V)) := by
      have h1 : (Real.sqrt 2 * (1 - V ^ 2) - (1 + V)) * (Real.sqrt 2 * (1 - V ^ 2) + (1 + V)) =
          (Real.sqrt 2) ^ 2 * (1 - V ^ 2) ^ 2 - (1 + V) ^ 2 := by ring
      rw [h1, hrt2]; ring
    rw [hfac]
    have hlin_ge : 0 ≤ Real.sqrt 2 * (1 - V ^ 2) - (1 + V) := by
      -- At V = 1 - 1/√2, √2(1 - V^2) - (1 + V) = 0; factor out (1 - 1/√2 - V):
      -- √2(1 - V^2) - (1 + V) = (1 - 1/√2 - V) * (√2 * V + √2 + 1 - 1)? Wait:
      -- Let V_0 = 1 - 1/√2. Quadratic -√2 V^2 - V + (√2 - 1) = (V_0 - V) * (√2 V + √2 V_0 + 1)!
      set V0 := 1 - 1 / Real.sqrt 2
      have hV0_id : Real.sqrt 2 * (1 - V0 ^ 2) - (1 + V0) = 0 := by
        dsimp only [V0]
        field_simp [hrt2_pos.ne']
        nlinarith [hrt2]
      have hquad : Real.sqrt 2 * (1 - V ^ 2) - (1 + V) =
          (V0 - V) * (Real.sqrt 2 * (V0 + V) + 1) := by
        nlinarith [hV0_id]
      rw [hquad]
      have hV0_pos : 0 < V0 := by
        dsimp only [V0]
        have : 1 / Real.sqrt 2 < 1 := (div_lt_one hrt2_pos).mpr (by linarith)
        linarith
      exact mul_nonneg (by linarith) (by positivity)
    exact mul_nonneg hlin_ge (by nlinarith)
  -- Expand: (1 - V^2 t)^2 (1 + t) - (1 + V t)^2 = t * (P(1) + (1 - t) * (3 V^2 - V^4 * (2 + t)))
  rcases eq_or_lt_of_le hV0 with rfl | hVpos
  · nlinarith
  · have hrem : (1 - V ^ 2 * t) ^ 2 * (1 + t) - (1 + V * t) ^ 2 =
        t * ((1 - 2 * V - 5 * V ^ 2 + 2 * V ^ 4) + (1 - t) * V ^ 2 * (3 - V ^ 2 * (2 + t))) := by
      ring
    have hinner : 0 < (1 - t) * V ^ 2 * (3 - V ^ 2 * (2 + t)) := by
      have h3 : 0 < 3 - V ^ 2 * (2 + t) := by nlinarith
      exact mul_pos (mul_pos (by linarith) (sq_pos_of_pos hVpos)) h3
    nlinarith

lemma H_fn_ineq_matched {b w ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hw_lo : 1 / (2 * Real.sqrt 2) ≤ w) (hw_hi : w ≤ 1 / 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let β := 1 + ρ
    let u := Real.log ((1 + Real.sqrt (1 - b)) / zParam b)
    let v := (β / 2) * Real.log ((1 - w) / w)
    (H_fn β (v - u) + H_fn β (v + u)) / 2 < H_fn β (v + dParam b) := by
  intro β u v
  have hβ1 : 1 < β := by dsimp only [β]; linarith
  have hβ2 : β < 2 := by dsimp only [β]; linarith
  have hβ0 : 0 < β := by linarith
  have hz0 : 0 < zParam b := zParam_pos hb0
  have hz1 : zParam b < 1 := zParam_lt_one hb1
  have hrt1b : 0 < Real.sqrt (1 - b) := Real.sqrt_pos.mpr (by linarith)
  have hu_pos : 0 < u := by
    dsimp only [u]
    apply Real.log_pos
    rw [one_lt_div hz0]; linarith
  have hcosh_u : Real.cosh u = (zParam b)⁻¹ := by
    dsimp only [u]
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (div_pos (by linarith) hz0)]
    have hinv : ((1 + Real.sqrt (1 - b)) / zParam b)⁻¹ = (1 - Real.sqrt (1 - b)) / zParam b := by
      have hsq1 : (Real.sqrt (1 - b)) ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
      have hsq2 : (zParam b) ^ 2 = b := zParam_sq hb0.le
      field_simp [hz0.ne', (by linarith : 1 + Real.sqrt (1 - b) ≠ 0)]
      nlinarith
    rw [hinv]
    field_simp [hz0.ne']; ring
  have hd_eq : dParam b = Real.log (Real.cosh u) := by
    rw [hcosh_u, Real.log_inv]; rfl
  -- Step 1: apply H_fn_jensen_of_f_fn, reducing to f_fn β (v + d) > (f_fn β (v - u) + f_fn β (v + u)) / 2
  apply H_fn_jensen_of_f_fn hβ1 hβ2
  -- Step 2: apply strict concavity of t ↦ t^δ (δ = 2 - β ∈ (0, 1)) to reduce to sech(y / β)
  set δ := 2 - β
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  suffices hsech : ((Real.cosh ((v - u) / β))⁻¹ + (Real.cosh ((v + u) / β))⁻¹) / 2 <
      (Real.cosh ((v + dParam b) / β))⁻¹ by
    -- f_fn β y = ((cosh (y / β))⁻¹) ^ δ
    have hf_rew : ∀ y : ℝ, f_fn β y = ((Real.cosh (y / β))⁻¹) ^ δ := fun y => by
      unfold f_fn; rw [Real.inv_rpow (Real.cosh_pos _).le, Real.rpow_neg (Real.cosh_pos _).le]
    rw [hf_rew (v - u), hf_rew (v + u), hf_rew (v + dParam b)]
    have hconc_rpow : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ => t ^ δ) :=
      Real.concaveOn_rpow hδ0.le hδ1.le
    have hjen := @hconc_rpow.2 (Real.cosh ((v - u) / β))⁻¹ (inv_nonneg.mpr (Real.cosh_pos _).le)
      (Real.cosh ((v + u) / β))⁻¹ (inv_nonneg.mpr (Real.cosh_pos _).le)
      (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hjen
    have hmono : (((Real.cosh ((v - u) / β))⁻¹ + (Real.cosh ((v + u) / β))⁻¹) / 2) ^ δ <
        ((Real.cosh ((v + dParam b) / β))⁻¹) ^ δ :=
      Real.rpow_lt_rpow (by positivity) hsech hδ0
    have hrew_avg : (1 / 2 : ℝ) * (Real.cosh ((v - u) / β))⁻¹ +
        (1 / 2) * (Real.cosh ((v + u) / β))⁻¹ =
        ((Real.cosh ((v - u) / β))⁻¹ + (Real.cosh ((v + u) / β))⁻¹) / 2 := by ring
    rw [hrew_avg] at hjen
    linarith
  -- Step 3: prove the sech inequality via V = tanh(v/β) = 1 - 2w and Y₀ = tanh^2(u/β)
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw_lo
  have h1mw : 0 < 1 - w := by linarith
  set V := 1 - 2 * w
  have hV0 : 0 ≤ V := by dsimp only [V]; linarith
  have hV1 : V ≤ 1 - 1 / Real.sqrt 2 := by
    dsimp only [V]
    have h1 : 1 / Real.sqrt 2 = 2 * (1 / (2 * Real.sqrt 2)) := by ring
    linarith
  have hV_eq_tanh : Real.tanh (v / β) = V := by
    have hvβ : v / β = (1 / 2) * Real.log ((1 - w) / w) := by
      dsimp only [v]; field_simp [hβ0.ne']
    rw [hvβ, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he1 : Real.exp ((1 / 2) * Real.log ((1 - w) / w)) = Real.sqrt ((1 - w) / w) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (div_pos h1mw hw0), ← Real.sqrt_eq_rpow]
    have he2 : Real.exp (-((1 / 2) * Real.log ((1 - w) / w))) = (Real.sqrt ((1 - w) / w))⁻¹ := by
      rw [Real.exp_neg, he1]
    rw [he1, he2]
    set r := Real.sqrt ((1 - w) / w)
    have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos h1mw hw0)
    have hr_sq : r ^ 2 = (1 - w) / w := Real.sq_sqrt (div_nonneg h1mw.le hw0.le)
    have hden : r + r⁻¹ ≠ 0 := by positivity
    have hsimp : (r - r⁻¹) / 2 / ((r + r⁻¹) / 2) = (r ^ 2 - 1) / (r ^ 2 + 1) := by
      field_simp [hr0.ne', hden]
    rw [hsimp, hr_sq]
    dsimp only [V]
    field_simp [hw0.ne']; ring
  set Y0 := (Real.tanh (u / β)) ^ 2
  have htu := tanh_bounds_pos (div_pos hu_pos hβ0)
  have hY0_pos : 0 < Y0 := sq_pos_of_pos htu.1
  have hY0_lt1 : Y0 < 1 := by dsimp only [Y0]; nlinarith [htu.1, htu.2]
  have h1mVY : 0 < 1 - V ^ 2 * Y0 := by
    have hV_lt1 : V < 1 := by
      have : 0 < 1 / Real.sqrt 2 := by positivity
      linarith
    nlinarith [hV0, hV_lt1, hY0_lt1]
  -- Express LHS and RHS in terms of cosh(v/β), cosh(u/β), V, Y0
  have hlhs_eq : ((Real.cosh ((v - u) / β))⁻¹ + (Real.cosh ((v + u) / β))⁻¹) / 2 =
      (Real.cosh (v / β) * Real.cosh (u / β) * (1 - V ^ 2 * Y0))⁻¹ := by
    have hsub : Real.cosh ((v - u) / β) =
        Real.cosh (v / β) * Real.cosh (u / β) * (1 - V * Real.tanh (u / β)) := by
      rw [sub_div, Real.cosh_sub, ← hV_eq_tanh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos (v / β)).ne', (Real.cosh_pos (u / β)).ne']
    have hadd : Real.cosh ((v + u) / β) =
        Real.cosh (v / β) * Real.cosh (u / β) * (1 + V * Real.tanh (u / β)) := by
      rw [add_div, Real.cosh_add, ← hV_eq_tanh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos (v / β)).ne', (Real.cosh_pos (u / β)).ne']
    have h1m : 1 - V * Real.tanh (u / β) ≠ 0 := by nlinarith [h1mVY, htu.1, hV0]
    have h1p : 1 + V * Real.tanh (u / β) ≠ 0 := by nlinarith [htu.1, hV0]
    rw [hsub, hadd]
    dsimp only [Y0] at h1mVY ⊢
    field_simp [(Real.cosh_pos (v / β)).ne', (Real.cosh_pos (u / β)).ne', h1m, h1p, h1mVY.ne']
    ring
  have hrhs_eq : Real.cosh ((v + dParam b) / β) =
      Real.cosh (v / β) * (Real.cosh (dParam b / β) + V * Real.sinh (dParam b / β)) := by
    rw [add_div, Real.cosh_add, ← hV_eq_tanh, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos (v / β)).ne']
  rw [hlhs_eq, hrhs_eq]
  have hden_rhs : 0 < Real.cosh (dParam b / β) + V * Real.sinh (dParam b / β) := by
    have hdpos : 0 < dParam b / β := div_pos (dParam_pos hb0 hb1) hβ0
    have hsh : 0 < Real.sinh (dParam b / β) := Real.sinh_pos_iff.mpr hdpos
    nlinarith [Real.cosh_pos (dParam b / β)]
  rw [inv_lt_inv₀ (mul_pos (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)) h1mVY)
    (mul_pos (Real.cosh_pos _) hden_rhs)]
  -- Cancel cosh(v/β) > 0: suffices to show (cosh(d/β) + V sinh(d/β)) / cosh(u/β) < 1 - V^2 Y0
  suffices hbound : (Real.cosh (dParam b / β) + V * Real.sinh (dParam b / β)) / Real.cosh (u / β) <
      1 - V ^ 2 * Y0 by
    have h1 := (div_lt_iff₀ (Real.cosh_pos (u / β))).mp hbound
    have h2 := mul_lt_mul_of_pos_left h1 (Real.cosh_pos (v / β))
    linarith
  -- Convexity of log cosh gives d/β ≤ (1/2) log(cosh(2u/β)) since β / 2 < 1
  have hd_le : dParam b / β ≤ (1 / 2) * Real.log (Real.cosh (2 * u / β)) := by
    rw [hd_eq]
    have hconv := @log_cosh_convex.2 0 trivial (2 * u / β) trivial (1 - β / 2) (β / 2)
      (by linarith) (by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.cosh_zero, Real.log_one] at hconv
    have harg : β / 2 * (2 * u / β) = u := by field_simp [hβ0.ne']
    rw [harg] at hconv
    rw [div_le_iff₀ hβ0]
    linarith
  -- Monotonicity of t ↦ cosh t + V sinh t for t ≥ 0
  have hmono_cs : MonotoneOn (fun t : ℝ => Real.cosh t + V * Real.sinh t) (Set.Ici 0) := by
    have hd_cs : ∀ t : ℝ, HasDerivAt (fun x => Real.cosh x + V * Real.sinh x)
        (Real.sinh t + V * Real.cosh t) t := fun t =>
      (Real.hasDerivAt_cosh t).fun_add ((Real.hasDerivAt_sinh t).const_mul V)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t _; exact (hd_cs t).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht; exact (hd_cs t).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht; rw [(hd_cs t).deriv]
      have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
      nlinarith [Real.cosh_pos t]
  set t1 := (1 / 2) * Real.log (Real.cosh (2 * u / β))
  have ht1_nn : 0 ≤ t1 := by
    dsimp only [t1]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (Real.one_le_cosh _))
  have hcs_le : Real.cosh (dParam b / β) + V * Real.sinh (dParam b / β) ≤
      Real.cosh t1 + V * Real.sinh t1 :=
    hmono_cs (Set.mem_Ici.mpr (div_nonneg (dParam_pos hb0 hb1).le hβ0.le))
      (Set.mem_Ici.mpr ht1_nn) hd_le
  -- Evaluate (cosh t1 + V sinh t1) / cosh(u/β) = (1 + V Y0) / √(1 + Y0)
  have hcs_t1 : (Real.cosh t1 + V * Real.sinh t1) / Real.cosh (u / β) =
      (1 + V * Y0) / Real.sqrt (1 + Y0) := by
    set c2 := Real.cosh (2 * u / β)
    have hc2_pos : 0 < c2 := Real.cosh_pos _
    have het1 : Real.exp t1 = Real.sqrt c2 := by
      dsimp only [t1]
      rw [mul_comm, ← Real.rpow_def_of_pos hc2_pos, ← Real.sqrt_eq_rpow]
    have het1_neg : Real.exp (-t1) = (Real.sqrt c2)⁻¹ := by
      rw [Real.exp_neg, het1]
    have hch_t1 : Real.cosh t1 = (c2 + 1) / (2 * Real.sqrt c2) := by
      rw [Real.cosh_eq, het1, het1_neg]
      have hsq : (Real.sqrt c2) ^ 2 = c2 := Real.sq_sqrt hc2_pos.le
      field_simp [(Real.sqrt_pos.mpr hc2_pos).ne']
      rw [hsq]
    have hsh_t1 : Real.sinh t1 = (c2 - 1) / (2 * Real.sqrt c2) := by
      rw [Real.sinh_eq, het1, het1_neg]
      have hsq : (Real.sqrt c2) ^ 2 = c2 := Real.sq_sqrt hc2_pos.le
      field_simp [(Real.sqrt_pos.mpr hc2_pos).ne']
      rw [hsq]
    have hc2_id : c2 = (Real.cosh (u / β)) ^ 2 * (1 + Y0) := by
      dsimp only [c2, Y0]
      have h2u : 2 * u / β = 2 * (u / β) := by ring
      rw [h2u, Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos (u / β)).ne']
    have hc2_add : c2 + 1 = 2 * (Real.cosh (u / β)) ^ 2 := by
      dsimp only [c2]
      have h2u : 2 * u / β = 2 * (u / β) := by ring
      rw [h2u, Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq (u / β)]
    have hc2_sub : c2 - 1 = 2 * (Real.cosh (u / β)) ^ 2 * Y0 := by
      dsimp only [c2, Y0]
      have h2u : 2 * u / β = 2 * (u / β) := by ring
      rw [h2u, Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
      have hcs : (Real.sinh (u / β)) ^ 2 = (Real.cosh (u / β)) ^ 2 - 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (u / β)]
      field_simp [(Real.cosh_pos (u / β)).ne']
      rw [hcs]; ring
    have hrt_c2 : Real.sqrt c2 = Real.cosh (u / β) * Real.sqrt (1 + Y0) := by
      rw [hc2_id, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.cosh_pos _).le]
    rw [hch_t1, hsh_t1, hc2_add, hc2_sub, hrt_c2]
    field_simp [(Real.cosh_pos (u / β)).ne', (Real.sqrt_pos.mpr (by linarith : 0 < 1 + Y0)).ne']
  have hsec := secant_poly_pos hV0 hV1 hY0_pos hY0_lt1
  have hdiv_le : (Real.cosh (dParam b / β) + V * Real.sinh (dParam b / β)) / Real.cosh (u / β) ≤
      (1 + V * Y0) / Real.sqrt (1 + Y0) := by
    rw [← hcs_t1]
    exact div_le_div_of_nonneg_right hcs_le (Real.cosh_pos _).le
  have hdiv_lt : (1 + V * Y0) / Real.sqrt (1 + Y0) < 1 - V ^ 2 * Y0 := by
    rwa [div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith))]
  linarith

/-! ### Pure-Input Column Subtraction and Biased-Input Comparison (eq. (3)) -/

private lemma col_subtract_identity {w β P0 P1 : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hβ0 : 0 < β) (hP0 : 0 < P0) (hP1 : 0 < P1) :
    let v := (β / 2) * Real.log ((1 - w) / w)
    ((1 - w) * P0 ^ (1 / β) + w * P1 ^ (1 / β)) ^ β - (1 - w) ^ β * P0 - w ^ β * P1 =
      (w * (1 - w)) ^ (β / 2) * Real.sqrt (P0 * P1) * H_fn β (v + (1 / 2) * Real.log (P0 / P1)) := by
  intro v
  have h1w : 0 < 1 - w := by linarith
  set y := v + (1 / 2) * Real.log (P0 / P1)
  have he_y : Real.exp y = ((1 - w) / w) ^ (β / 2) * (P0 / P1) ^ (1 / 2 : ℝ) := by
    dsimp only [y, v]
    rw [Real.exp_add, Real.rpow_def_of_pos (div_pos h1w hw0),
      Real.rpow_def_of_pos (div_pos hP0 hP1), mul_comm (β / 2), mul_comm (1 / 2 : ℝ)]
  have he_ny : Real.exp (-y) = (w / (1 - w)) ^ (β / 2) * (P1 / P0) ^ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, he_y, mul_inv, ← Real.inv_rpow (div_nonneg h1w.le hw0.le), inv_div,
      ← Real.inv_rpow (div_nonneg hP0.le hP1.le), inv_div]
  have he_yα : Real.exp (y / β) = ((1 - w) / w) ^ (1 / 2 : ℝ) * (P0 / P1) ^ (1 / (2 * β)) := by
    have hyβ : y / β = (1 / 2) * Real.log ((1 - w) / w) + (1 / (2 * β)) * Real.log (P0 / P1) := by
      dsimp only [y, v]; field_simp [hβ0.ne']
    rw [hyβ, Real.exp_add, Real.rpow_def_of_pos (div_pos h1w hw0),
      Real.rpow_def_of_pos (div_pos hP0 hP1), mul_comm (1 / 2 : ℝ), mul_comm (1 / (2 * β))]
  have he_nyα : Real.exp (-(y / β)) = (w / (1 - w)) ^ (1 / 2 : ℝ) * (P1 / P0) ^ (1 / (2 * β)) := by
    rw [Real.exp_neg, he_yα, mul_inv, ← Real.inv_rpow (div_nonneg h1w.le hw0.le), inv_div,
      ← Real.inv_rpow (div_nonneg hP0.le hP1.le), inv_div]
  -- Check the two terms of H_fn β y
  have hterm2 : (w * (1 - w)) ^ (β / 2) * Real.sqrt (P0 * P1) * (2 * Real.cosh y) =
      (1 - w) ^ β * P0 + w ^ β * P1 := by
    rw [Real.cosh_eq, show 2 * ((Real.exp y + Real.exp (-y)) / 2) = Real.exp y + Real.exp (-y) by ring,
      he_y, he_ny, Real.sqrt_eq_rpow]
    rw [Real.mul_rpow hw0.le h1w.le, Real.mul_rpow hP0.le hP1.le,
      Real.div_rpow h1w.le hw0.le, Real.div_rpow hw0.le h1w.le,
      Real.div_rpow hP0.le hP1.le, Real.div_rpow hP1.le hP0.le]
    have hw_ne : w ^ (β / 2) ≠ 0 := (Real.rpow_pos_of_pos hw0 _).ne'
    have h1w_ne : (1 - w) ^ (β / 2) ≠ 0 := (Real.rpow_pos_of_pos h1w _).ne'
    have hP0_ne : P0 ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP0 _).ne'
    have hP1_ne : P1 ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP1 _).ne'
    have h1w_sq : (1 - w) ^ (β / 2) * (1 - w) ^ (β / 2) = (1 - w) ^ β := by
      rw [← Real.rpow_add h1w]; congr 1; ring
    have hw_sq : w ^ (β / 2) * w ^ (β / 2) = w ^ β := by
      rw [← Real.rpow_add hw0]; congr 1; ring
    have hP0_sq : P0 ^ (1 / 2 : ℝ) * P0 ^ (1 / 2 : ℝ) = P0 := by
      rw [← Real.rpow_add hP0]; norm_num
    have hP1_sq : P1 ^ (1 / 2 : ℝ) * P1 ^ (1 / 2 : ℝ) = P1 := by
      rw [← Real.rpow_add hP1]; norm_num
    rw [mul_add]
    congr 1
    · calc w ^ (β / 2) * (1 - w) ^ (β / 2) * (P0 ^ (1 / 2 : ℝ) * P1 ^ (1 / 2 : ℝ)) *
            ((1 - w) ^ (β / 2) / w ^ (β / 2) * (P0 ^ (1 / 2 : ℝ) / P1 ^ (1 / 2 : ℝ)))
          = ((1 - w) ^ (β / 2) * (1 - w) ^ (β / 2)) * (P0 ^ (1 / 2 : ℝ) * P0 ^ (1 / 2 : ℝ)) := by
            field_simp [hw_ne, hP1_ne]
        _ = (1 - w) ^ β * P0 := by rw [h1w_sq, hP0_sq]
    · calc w ^ (β / 2) * (1 - w) ^ (β / 2) * (P0 ^ (1 / 2 : ℝ) * P1 ^ (1 / 2 : ℝ)) *
            (w ^ (β / 2) / (1 - w) ^ (β / 2) * (P1 ^ (1 / 2 : ℝ) / P0 ^ (1 / 2 : ℝ)))
          = (w ^ (β / 2) * w ^ (β / 2)) * (P1 ^ (1 / 2 : ℝ) * P1 ^ (1 / 2 : ℝ)) := by
            field_simp [h1w_ne, hP0_ne]
        _ = w ^ β * P1 := by rw [hw_sq, hP1_sq]
  have hterm1 : (w * (1 - w)) ^ (β / 2) * Real.sqrt (P0 * P1) * (2 * Real.cosh (y / β)) ^ β =
      ((1 - w) * P0 ^ (1 / β) + w * P1 ^ (1 / β)) ^ β := by
    have hfac : (w * (1 - w)) ^ (β / 2) * Real.sqrt (P0 * P1) =
        ((w * (1 - w)) ^ (1 / 2 : ℝ) * (P0 * P1) ^ (1 / (2 * β))) ^ β := by
      rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hw0.le h1w.le) _)
          (Real.rpow_nonneg (mul_nonneg hP0.le hP1.le) _),
        ← Real.rpow_mul (mul_nonneg hw0.le h1w.le),
        ← Real.rpow_mul (mul_nonneg hP0.le hP1.le),
        Real.sqrt_eq_rpow]
      congr 2
      · ring
      · field_simp [hβ0.ne']
    rw [hfac, ← Real.mul_rpow (by positivity) (by linarith [Real.cosh_pos (y / β)])]
    congr 1
    rw [Real.cosh_eq,
      show 2 * ((Real.exp (y / β) + Real.exp (-(y / β))) / 2) = Real.exp (y / β) + Real.exp (-(y / β)) by ring,
      he_yα, he_nyα,
      Real.mul_rpow hw0.le h1w.le, Real.mul_rpow hP0.le hP1.le,
      Real.div_rpow h1w.le hw0.le, Real.div_rpow hw0.le h1w.le,
      Real.div_rpow hP0.le hP1.le, Real.div_rpow hP1.le hP0.le]
    have hw_ne : w ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hw0 _).ne'
    have h1w_ne : (1 - w) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1w _).ne'
    have hP0_ne : P0 ^ (1 / (2 * β)) ≠ 0 := (Real.rpow_pos_of_pos hP0 _).ne'
    have hP1_ne : P1 ^ (1 / (2 * β)) ≠ 0 := (Real.rpow_pos_of_pos hP1 _).ne'
    have h1w_sq : (1 - w) ^ (1 / 2 : ℝ) * (1 - w) ^ (1 / 2 : ℝ) = 1 - w := by
      rw [← Real.rpow_add h1w]; norm_num
    have hw_sq : w ^ (1 / 2 : ℝ) * w ^ (1 / 2 : ℝ) = w := by
      rw [← Real.rpow_add hw0]; norm_num
    have hP0_sq : P0 ^ (1 / (2 * β)) * P0 ^ (1 / (2 * β)) = P0 ^ (1 / β) := by
      rw [← Real.rpow_add hP0]; congr 1; ring
    have hP1_sq : P1 ^ (1 / (2 * β)) * P1 ^ (1 / (2 * β)) = P1 ^ (1 / β) := by
      rw [← Real.rpow_add hP1]; congr 1; ring
    rw [mul_add]
    congr 1
    · calc w ^ (1 / 2 : ℝ) * (1 - w) ^ (1 / 2 : ℝ) * (P0 ^ (1 / (2 * β)) * P1 ^ (1 / (2 * β))) *
            ((1 - w) ^ (1 / 2 : ℝ) / w ^ (1 / 2 : ℝ) * (P0 ^ (1 / (2 * β)) / P1 ^ (1 / (2 * β))))
          = ((1 - w) ^ (1 / 2 : ℝ) * (1 - w) ^ (1 / 2 : ℝ)) *
            (P0 ^ (1 / (2 * β)) * P0 ^ (1 / (2 * β))) := by field_simp [hw_ne, hP1_ne]
        _ = (1 - w) * P0 ^ (1 / β) := by rw [h1w_sq, hP0_sq]
    · calc w ^ (1 / 2 : ℝ) * (1 - w) ^ (1 / 2 : ℝ) * (P0 ^ (1 / (2 * β)) * P1 ^ (1 / (2 * β))) *
            (w ^ (1 / 2 : ℝ) / (1 - w) ^ (1 / 2 : ℝ) * (P1 ^ (1 / (2 * β)) / P0 ^ (1 / (2 * β))))
          = (w ^ (1 / 2 : ℝ) * w ^ (1 / 2 : ℝ)) *
            (P1 ^ (1 / (2 * β)) * P1 ^ (1 / (2 * β))) := by field_simp [h1w_ne, hP0_ne]
        _ = w * P1 ^ (1 / β) := by rw [hw_sq, hP1_sq]
  unfold H_fn
  rw [mul_sub, hterm1, hterm2]
  ring

lemma E0_bsc_pStar_gt_zChannel {b w ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hw_lo : 1 / (2 * Real.sqrt 2) ≤ w) (hw_hi : w ≤ 1 / 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    E0 w ρ (zChannel b) < E0 w ρ (bscChannel (pStar b)) := by
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw_lo
  have hw1 : w < 1 := by linarith
  have hp0 : 0 < pStar b := pStar_pos hb0 hb1
  have hp1 : pStar b < 1 / 2 := pStar_lt_half hb1
  set β := 1 + ρ
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  -- Write both E0 as -log(sum) and compare sums
  unfold E0
  have hsum_pos_B : 0 < ∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (bscChannel (pStar b) i y) ^ (1 / β)) ^ β := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [inputProb, bscChannel, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    have h1 : 0 < (1 - w) * (1 - pStar b) ^ (1 / β) + w * (pStar b) ^ (1 / β) :=
      add_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _))
        (mul_pos hw0 (Real.rpow_pos_of_pos hp0 _))
    have h2 : 0 < (1 - w) * (pStar b) ^ (1 / β) + w * (1 - pStar b) ^ (1 / β) :=
      add_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hp0 _))
        (mul_pos hw0 (Real.rpow_pos_of_pos (by linarith) _))
    linarith [Real.rpow_pos_of_pos h1 β, Real.rpow_pos_of_pos h2 β]
  have hsum_lt : ∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (bscChannel (pStar b) i y) ^ (1 / β)) ^ β <
      ∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (zChannel b i y) ^ (1 / β)) ^ β := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [inputProb, bscChannel, zChannel, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    have h0rpow : (0 : ℝ) ^ (1 / β) = 0 := Real.zero_rpow (by positivity)
    rw [h0rpow, mul_zero, zero_add]
    have hterm_z1 : (w * (1 - b) ^ (1 / β)) ^ β = w ^ β * (1 - b) := by
      rw [Real.mul_rpow hw0.le (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith),
        one_div_mul_cancel hβ0.ne', Real.rpow_one]
    rw [hterm_z1]
    have hcZ := col_subtract_identity hw0 hw1 hβ0 one_pos hb0
    have hcB0 := col_subtract_identity hw0 hw1 hβ0 (by linarith : 0 < 1 - pStar b) hp0
    have hcB1 := col_subtract_identity hw0 hw1 hβ0 hp0 (by linarith : 0 < 1 - pStar b)
    set u := Real.log ((1 + Real.sqrt (1 - b)) / zParam b)
    have haffB : Real.sqrt ((1 - pStar b) * pStar b) = zParam b / 2 := by
      have := two_sqrt_pStar_eq_z hb0.le hb1.le
      rw [mul_comm (1 - pStar b)]; linarith
    have haffB' : Real.sqrt (pStar b * (1 - pStar b)) = zParam b / 2 := by
      have := two_sqrt_pStar_eq_z hb0.le hb1.le; linarith
    have haffZ : Real.sqrt (1 * b) = zParam b := by rw [one_mul]; rfl
    have hlogZ : (1 / 2) * Real.log (1 / b) = dParam b := by
      rw [one_div b, Real.log_inv]; unfold dParam zParam; rw [Real.log_sqrt hb0.le]; ring
    have hlogB0 : (1 / 2) * Real.log ((1 - pStar b) / pStar b) = u := by
      dsimp only [u]
      have hsq : ((1 + Real.sqrt (1 - b)) / zParam b) ^ 2 = (1 - pStar b) / pStar b := by
        have h3 : 1 - Real.sqrt (1 - b) ≠ 0 := by
          have hp_pos := pStar_pos hb0 hb1
          unfold pStar at hp_pos; linarith
        unfold pStar
        have h1 : (Real.sqrt (1 - b)) ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
        have h2 : (zParam b) ^ 2 = b := zParam_sq hb0.le
        field_simp [h3, (zParam_pos hb0).ne']
        nlinarith
      rw [← hsq, Real.log_pow]
      ring
    have hlogB1 : (1 / 2) * Real.log (pStar b / (1 - pStar b)) = -u := by
      rw [← hlogB0, show pStar b / (1 - pStar b) = ((1 - pStar b) / pStar b)⁻¹ by rw [inv_div],
        Real.log_inv]; ring
    rw [haffZ, hlogZ, mul_one] at hcZ
    rw [haffB, hlogB0] at hcB0
    rw [haffB', hlogB1] at hcB1
    have hH_lt := H_fn_ineq_matched hb0 hb1 hw_lo hw_hi hρ0 hρ1
    have hfac_pos : 0 < (w * (1 - w)) ^ (β / 2) * zParam b :=
      mul_pos (Real.rpow_pos_of_pos (mul_pos hw0 (by linarith)) _) (zParam_pos hb0)
    have hmul := mul_lt_mul_of_pos_left hH_lt hfac_pos
    dsimp only [β, u] at hcZ hcB0 hcB1 hmul
    rw [← sub_eq_add_neg] at hcB1
    linarith [hcZ, hcB0, hcB1, hmul]
  have hlog := Real.log_lt_log hsum_pos_B hsum_lt
  linarith

/-! ### Superadditivity and Monotonicity of `E_0(w, ρ; B_p)` in `p` -/

private lemma column_superadditive {w α a₀ a₁ b₀ b₁ : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    ((1 - w) * a₀ ^ α + w * a₁ ^ α) ^ (1 / α) + ((1 - w) * b₀ ^ α + w * b₁ ^ α) ^ (1 / α) ≤
      ((1 - w) * (a₀ + b₀) ^ α + w * (a₁ + b₁) ^ α) ^ (1 / α) := by
  set A := ((1 - w) * a₀ ^ α + w * a₁ ^ α) ^ (1 / α)
  set B := ((1 - w) * b₀ ^ α + w * b₁ ^ α) ^ (1 / α)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · rw [← hA0, zero_add]
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb₀ (by linarith) hα0.le) (by linarith))
                  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb₁ (by linarith) hα0.le) hw0))
      (by positivity)
  · rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
    · rw [← hB0, add_zero]
      exact Real.rpow_le_rpow (by positivity)
        (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha₀ (by linarith) hα0.le) (by linarith))
                    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha₁ (by linarith) hα0.le) hw0))
        (by positivity)
    · have hAB : 0 < A + B := add_pos hApos hBpos
      have hAα : (1 - w) * (a₀ / A) ^ α + w * (a₁ / A) ^ α = 1 := by
        rw [Real.div_rpow ha₀ hApos.le, Real.div_rpow ha₁ hApos.le]
        have hA_pow : A ^ α = (1 - w) * a₀ ^ α + w * a₁ ^ α := by
          dsimp only [A]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
        have hAα_ne : A ^ α ≠ 0 := (Real.rpow_pos_of_pos hApos _).ne'
        field_simp [hAα_ne]; linarith
      have hBα : (1 - w) * (b₀ / B) ^ α + w * (b₁ / B) ^ α = 1 := by
        rw [Real.div_rpow hb₀ hBpos.le, Real.div_rpow hb₁ hBpos.le]
        have hB_pow : B ^ α = (1 - w) * b₀ ^ α + w * b₁ ^ α := by
          dsimp only [B]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
        have hBα_ne : B ^ α ≠ 0 := (Real.rpow_pos_of_pos hBpos _).ne'
        field_simp [hBα_ne]; linarith
      set lam := A / (A + B)
      have hlam0 : 0 ≤ lam := by positivity
      have h1mlam : 1 - lam = B / (A + B) := by dsimp only [lam]; field_simp [hAB.ne']; ring
      have hconc := Real.concaveOn_rpow hα0.le hα1
      have hc0 := @hconc.2 (a₀ / A) (Set.mem_Ici.mpr (by positivity))
        (b₀ / B) (Set.mem_Ici.mpr (by positivity)) lam (1 - lam)
        hlam0 (by rw [h1mlam]; positivity) (by ring)
      have hc1 := @hconc.2 (a₁ / A) (Set.mem_Ici.mpr (by positivity))
        (b₁ / B) (Set.mem_Ici.mpr (by positivity)) lam (1 - lam)
        hlam0 (by rw [h1mlam]; positivity) (by ring)
      simp only [smul_eq_mul] at hc0 hc1
      have hcomb0 : lam * (a₀ / A) + (1 - lam) * (b₀ / B) = (a₀ + b₀) / (A + B) := by
        rw [h1mlam]; dsimp only [lam]; field_simp [hApos.ne', hBpos.ne', hAB.ne']
      have hcomb1 : lam * (a₁ / A) + (1 - lam) * (b₁ / B) = (a₁ + b₁) / (A + B) := by
        rw [h1mlam]; dsimp only [lam]; field_simp [hApos.ne', hBpos.ne', hAB.ne']
      rw [hcomb0] at hc0; rw [hcomb1] at hc1
      have hsum_ge : 1 ≤ (1 - w) * ((a₀ + b₀) / (A + B)) ^ α + w * ((a₁ + b₁) / (A + B)) ^ α := by
        have h1 := add_le_add (mul_le_mul_of_nonneg_left hc0 (by linarith : 0 ≤ 1 - w))
          (mul_le_mul_of_nonneg_left hc1 hw0)
        have h2 : (1 - w) * (lam * (a₀ / A) ^ α + (1 - lam) * (b₀ / B) ^ α) +
            w * (lam * (a₁ / A) ^ α + (1 - lam) * (b₁ / B) ^ α) =
            lam * ((1 - w) * (a₀ / A) ^ α + w * (a₁ / A) ^ α) +
            (1 - lam) * ((1 - w) * (b₀ / B) ^ α + w * (b₁ / B) ^ α) := by ring
        rw [h2, hAα, hBα] at h1
        linarith
      rw [Real.div_rpow (by linarith) hAB.le, Real.div_rpow (by linarith) hAB.le] at hsum_ge
      have hmul := mul_le_mul_of_nonneg_right hsum_ge (Real.rpow_pos_of_pos hAB α).le
      have hAB_ne : (A + B) ^ α ≠ 0 := (Real.rpow_pos_of_pos hAB α).ne'
      have hsimp : ((1 - w) * ((a₀ + b₀) ^ α / (A + B) ^ α) +
          w * ((a₁ + b₁) ^ α / (A + B) ^ α)) * (A + B) ^ α =
          (1 - w) * (a₀ + b₀) ^ α + w * (a₁ + b₁) ^ α := by
        field_simp [hAB_ne]
      rw [one_mul, hsimp] at hmul
      have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hAB.le _) hmul (by positivity : 0 ≤ 1 / α)
      rwa [← Real.rpow_mul hAB.le, mul_one_div_cancel hα0.ne', Real.rpow_one] at hfinal

lemma E0_bsc_antitone_in_p {w ρ p₁ p₂ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hρ : 0 ≤ ρ)
    (hp₁0 : 0 ≤ p₁) (hp12 : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1 / 2) :
    E0 w ρ (bscChannel p₂) ≤ E0 w ρ (bscChannel p₁) := by
  set β := 1 + ρ
  set α := 1 / β
  have hβ1 : 1 ≤ β := by dsimp only [β]; linarith
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by dsimp only [α]; exact (div_le_one (by linarith)).mpr hβ1
  rcases eq_or_lt_of_le (show p₁ ≤ 1 / 2 by linarith) with rfl | hp₁_lt
  · have : p₂ = 1 / 2 := by linarith
    rw [this]
  · set q := (p₂ - p₁) / (1 - 2 * p₁)
    have h1m2p : 0 < 1 - 2 * p₁ := by linarith
    have hq0 : 0 ≤ q := div_nonneg (by linarith) h1m2p.le
    have hq1 : q ≤ 1 / 2 := by
      dsimp only [q]; rw [div_le_div_iff₀ h1m2p two_pos]; linarith
    have h1mq : 0 ≤ 1 - q := by linarith
    have hp2_eq : p₂ = (1 - q) * p₁ + q * (1 - p₁) := by
      have hmul : ((1 - q) * p₁ + q * (1 - p₁)) * (1 - 2 * p₁) = p₂ * (1 - 2 * p₁) := by
        dsimp only [q]
        rw [add_mul, sub_mul, one_mul, sub_mul, mul_right_comm _ p₁, div_mul_cancel₀ _ h1m2p.ne',
          mul_right_comm _ (1 - p₁), div_mul_cancel₀ _ h1m2p.ne']
        ring
      exact (mul_right_cancel₀ h1m2p.ne' hmul).symm
    have h1mp2_eq : 1 - p₂ = (1 - q) * (1 - p₁) + q * p₁ := by linarith
    unfold E0
    have hsum1_pos : 0 < ∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (bscChannel p₁ i y) ^ α) ^ β := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [inputProb, bscChannel, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
      have h1 : 0 < (1 - w) * (1 - p₁) ^ α + w * p₁ ^ α + ((1 - w) * p₁ ^ α + w * (1 - p₁) ^ α) := by
        have : 0 < (1 - p₁) ^ α := Real.rpow_pos_of_pos (by linarith) _
        have : 0 ≤ p₁ ^ α := Real.rpow_nonneg hp₁0 _
        nlinarith
      rcases lt_or_ge 0 ((1 - w) * (1 - p₁) ^ α + w * p₁ ^ α) with h | h
      · linarith [Real.rpow_pos_of_pos h β,
          Real.rpow_nonneg (show 0 ≤ (1 - w) * p₁ ^ α + w * (1 - p₁) ^ α by
            have := Real.rpow_nonneg (by linarith : 0 ≤ 1 - p₁) α
            have := Real.rpow_nonneg hp₁0 α
            nlinarith) β]
      · have hpos2 : 0 < (1 - w) * p₁ ^ α + w * (1 - p₁) ^ α := by linarith
        linarith [Real.rpow_pos_of_pos hpos2 β,
          Real.rpow_nonneg (show 0 ≤ (1 - w) * (1 - p₁) ^ α + w * p₁ ^ α by
            have := Real.rpow_nonneg (by linarith : 0 ≤ 1 - p₁) α
            have := Real.rpow_nonneg hp₁0 α
            nlinarith) β]
    have hsum_le : ∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (bscChannel p₁ i y) ^ α) ^ β ≤
        ∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (bscChannel p₂ i y) ^ α) ^ β := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [inputProb, bscChannel, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
      have hscale : ∀ c x y : ℝ, 0 ≤ c → 0 ≤ x → 0 ≤ y →
          ((1 - w) * (c * x) ^ α + w * (c * y) ^ α) ^ (1 / α) =
          c * ((1 - w) * x ^ α + w * y ^ α) ^ (1 / α) := by
        intro c x y hc hx hy
        rw [Real.mul_rpow hc hx, Real.mul_rpow hc hy,
          show (1 - w) * (c ^ α * x ^ α) + w * (c ^ α * y ^ α) =
            c ^ α * ((1 - w) * x ^ α + w * y ^ α) by ring,
          Real.mul_rpow (Real.rpow_nonneg hc _) (by positivity),
          ← Real.rpow_mul hc, mul_one_div_cancel hα0.ne', Real.rpow_one]
      have h1α : 1 / α = β := one_div_one_div β
      have hc0 := column_superadditive hw0 hw1 hα0 hα1
        (mul_nonneg h1mq (by linarith : 0 ≤ 1 - p₁)) (mul_nonneg h1mq hp₁0)
        (mul_nonneg hq0 hp₁0) (mul_nonneg hq0 (by linarith : 0 ≤ 1 - p₁))
      have hc1 := column_superadditive hw0 hw1 hα0 hα1
        (mul_nonneg hq0 (by linarith : 0 ≤ 1 - p₁)) (mul_nonneg hq0 hp₁0)
        (mul_nonneg h1mq hp₁0) (mul_nonneg h1mq (by linarith : 0 ≤ 1 - p₁))
      rw [hscale (1 - q) (1 - p₁) p₁ h1mq (by linarith) hp₁0,
          hscale q p₁ (1 - p₁) hq0 hp₁0 (by linarith), ← h1mp2_eq, ← hp2_eq, h1α] at hc0
      rw [hscale q (1 - p₁) p₁ hq0 (by linarith) hp₁0,
          hscale (1 - q) p₁ (1 - p₁) h1mq hp₁0 (by linarith),
          show q * (1 - p₁) + (1 - q) * p₁ = p₂ by linarith,
          show q * p₁ + (1 - q) * (1 - p₁) = 1 - p₂ by linarith, h1α] at hc1
      linarith
    have hlog := Real.log_le_log hsum1_pos hsum_le
    linarith

/-- Theorem 1 biased-input Gallager comparison (eq. (3)):
    For `0 < b < 1`, `0 < p ≤ p_*`, `0 < ρ < 1`, and `1 / (2√2) ≤ w ≤ 1 / 2`,
    `E_0(w, ρ; B_p) > E_0(w, ρ; Z_b)`. -/
theorem E0_bsc_gt_zChannel {b p w ρ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b)
    (hw_lo : 1 / (2 * Real.sqrt 2) ≤ w) (hw_hi : w ≤ 1 / 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    E0 w ρ (zChannel b) < E0 w ρ (bscChannel p) := by
  have h1 := E0_bsc_pStar_gt_zChannel hb0 hb1 hw_lo hw_hi hρ0 hρ1
  have h2 := E0_bsc_antitone_in_p (le_trans (by positivity) hw_lo) (by linarith) hρ0.le
    hp0.le hp_le (pStar_lt_half hb1).le
  exact lt_of_lt_of_le h1 h2

lemma E0_at_one_eq_and_lt {b p w : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    E0 w 1 (bscChannel (pStar b)) = E0 w 1 (zChannel b) ∧
    E0 w 1 (zChannel b) ≤ E0 w 1 (bscChannel p) ∧
    (p < pStar b → 0 < w → w < 1 → E0 w 1 (zChannel b) < E0 w 1 (bscChannel p)) := by
  have hsum_Z : ∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (zChannel b i y) ^ (1 / (1 + (1 : ℝ)))) ^ (1 + (1 : ℝ)) =
      (1 - w) ^ 2 + w ^ 2 + 2 * w * (1 - w) * zParam b := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [inputProb, zChannel, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [show (1 + (1 : ℝ)) = 2 by norm_num, Real.one_rpow, Real.zero_rpow (by norm_num),
      mul_zero, zero_add, mul_one, Real.rpow_two, Real.rpow_two, mul_pow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith)]
    unfold zParam
    have hsqb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb0.le
    nlinarith [hsqb]
  have hsum_B : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 →
      ∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (bscChannel v i y) ^ (1 / (1 + (1 : ℝ)))) ^ (1 + (1 : ℝ)) =
      (1 - w) ^ 2 + w ^ 2 + 2 * w * (1 - w) * (2 * Real.sqrt (v * (1 - v))) := by
    intro v hv0 hv1
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [inputProb, bscChannel, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    rw [show (1 + (1 : ℝ)) = 2 by norm_num, Real.rpow_two, Real.rpow_two,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hs1 : (Real.sqrt (1 - v)) ^ 2 = 1 - v := Real.sq_sqrt (by linarith)
    have hs2 : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv0
    have hmul : Real.sqrt (1 - v) * Real.sqrt v = Real.sqrt (v * (1 - v)) := by
      rw [← Real.sqrt_mul (by linarith), mul_comm]
    nlinarith [hs1, hs2, hmul]
  have haff_eq : 2 * Real.sqrt (pStar b * (1 - pStar b)) = zParam b :=
    two_sqrt_pStar_eq_z hb0.le hb1.le
  refine ⟨?_, ?_, ?_⟩
  · unfold E0
    rw [hsum_B (pStar b) (pStar_pos hb0 hb1).le (pStar_lt_half hb1).le, hsum_Z, haff_eq]
  · exact le_trans (by
      unfold E0
      rw [hsum_B (pStar b) (pStar_pos hb0 hb1).le (pStar_lt_half hb1).le, hsum_Z, haff_eq])
      (E0_bsc_antitone_in_p hw0 hw1 zero_le_one hp0.le hp_le (pStar_lt_half hb1).le)
  · intro hp_lt hw0' hw1'
    have haff_lt : 2 * Real.sqrt (p * (1 - p)) < zParam b := by
      rw [← haff_eq]
      have hprod_lt : p * (1 - p) < pStar b * (1 - pStar b) := by
        have := pStar_lt_half hb1; nlinarith
      linarith [Real.sqrt_lt_sqrt (mul_nonneg hp0.le (by linarith [pStar_lt_half hb1])) hprod_lt]
    unfold E0
    rw [hsum_B p hp0.le (le_trans hp_le (pStar_lt_half hb1).le), hsum_Z]
    have hpos : 0 < (1 - w) ^ 2 + w ^ 2 + 2 * w * (1 - w) * (2 * Real.sqrt (p * (1 - p))) := by
      positivity
    have hlt : (1 - w) ^ 2 + w ^ 2 + 2 * w * (1 - w) * (2 * Real.sqrt (p * (1 - p))) <
        (1 - w) ^ 2 + w ^ 2 + 2 * w * (1 - w) * zParam b := by
      nlinarith [mul_pos hw0' (sub_pos.mpr hw1')]
    linarith [Real.log_lt_log hpos hlt]

/-- Non-degradation of `{Z_b, B_p}` throughout (1): neither state can be simulated from the other
    by stochastic output post-processing. -/
lemma non_degraded_bsc_zChannel {b p : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp0 : 0 < p) (hp_le : p ≤ pStar b) :
    (¬ ∃ K : Fin 2 → Fin 2 → ℝ, (∀ y z, 0 ≤ K y z) ∧ (∀ y, ∑ z, K y z = 1) ∧
      ∀ i z, ∑ y, bscChannel p i y * K y z = zChannel b i z) ∧
    (¬ ∃ K : Fin 2 → Fin 2 → ℝ, (∀ y z, 0 ≤ K y z) ∧ (∀ y, ∑ z, K y z = 1) ∧
      ∀ i z, ∑ y, zChannel b i y * K y z = bscChannel p i z) := by
  have hp1 : p < 1 / 2 := lt_of_le_of_lt hp_le (pStar_lt_half hb1)
  constructor
  · rintro ⟨K, hKnn, hKsum, hKeq⟩
    have h01 := hKeq 0 1
    rw [Fin.sum_univ_two] at h01
    simp only [bscChannel, zChannel, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] at h01
    have hK01 : K 0 1 = 0 := by nlinarith [hKnn 0 1, hKnn 1 1]
    have hK11 : K 1 1 = 0 := by nlinarith [hKnn 0 1, hKnn 1 1]
    have h11 := hKeq 1 1
    rw [Fin.sum_univ_two] at h11
    simp only [bscChannel, zChannel, Fin.isValue, ↓reduceIte, one_ne_zero, hK01, hK11, mul_zero, add_zero] at h11
    linarith
  · rintro ⟨K, hKnn, hKsum, hKeq⟩
    have h01 := hKeq 0 1
    have h11 := hKeq 1 1
    rw [Fin.sum_univ_two] at h01 h11
    simp only [bscChannel, zChannel, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, add_zero, one_mul] at h01 h11
    have hK11_le : K 1 1 ≤ 1 := by
      have := hKsum 1; rw [Fin.sum_univ_two] at this; linarith [hKnn 1 0]
    -- h01: K 0 1 = p; h11: b * K 0 1 + (1 - b) * K 1 1 = 1 - p
    -- So (1 - b) * K 1 1 = 1 - p - b * p, whence K 1 1 ≤ 1 => b * (1 - p) ≤ p
    have hbp : b * (1 - p) ≤ p := by nlinarith [h01, h11, hK11_le]
    -- Contradicts p ≤ p_* < b / (1 + b) (since 4 p_* (1 - p_*) = b and p_* < 1/2 => p_* / (1 - p_*) < b)
    have hp_sq : p * (1 - p) ≤ b / 4 := by
      have h1 : 4 * pStar b * (1 - pStar b) = b := four_mul_pStar_mul_one_sub hb1.le
      have h2 := pStar_lt_half hb1
      nlinarith
    -- From b(1 - p) ≤ p and p(1 - p) ≤ b/4: b(1 - p)^2 ≤ p(1 - p) ≤ b/4 => (1 - p)^2 ≤ 1/4 => 1 - p ≤ 1/2 => p ≥ 1/2!
    have h1mp_sq : b * (1 - p) ^ 2 ≤ b / 4 := by nlinarith
    nlinarith

end InfoTheory.PaperProofs.CompoundBscZReliability
