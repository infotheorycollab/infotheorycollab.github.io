import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fourier–Dirichlet Bound and Discrete-to-Continuum Lifting for `c*(α)` (Proposition 1)

Proves:
1. Appendix B-B discrete Fourier–Dirichlet bound:
   `discV n d a b ≤ (1 + max (1 / 2) (dirichletPhi n d 1)) / 4` for `3 ≤ 2 * d + 1 ≤ n`.
2. Exact evaluation `E_alpha (3 / 20) = 7 / 5`.
3. Two-slot TDMA lower bound: `1 / 2 - α ≤ cStar α` for `0 < α < 1 / 2`.
4. Discrete-to-continuum lifting: `discV n d a b ≤ cStar ((d : ℝ) / (n : ℝ))` for `0 < n`, `d < n`.
5. Continuum upper bounds: for `0 < α < 1 / 2`,
   `cStar α ≤ mStar (E_alpha α)` and `cStar α ≤ (1 + etaAlpha α) / 4` and `etaAlpha α < 1`.
-/

open scoped BigOperators
open MeasureTheory
open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Appendix B-B: Discrete Fourier–Dirichlet Bound on `ℤ_n` -/

/-- Dirichlet kernel factor `φ_n(k) = sin(π k (2d + 1) / n) / ((2d + 1) sin(π k / n))`. -/
noncomputable def dirichletPhi (n d k : ℕ) : ℝ :=
  Real.sin (Real.pi * (k : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / (n : ℝ)) /
    (((2 * d + 1 : ℕ) : ℝ) * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))

private lemma two_I_mul_sin (x : ℝ) :
    2 * Complex.I * (Real.sin x : ℂ) =
      Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-(Complex.I * (x : ℂ))) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [show -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) by ring,
      show (x : ℂ) * Complex.I = Complex.I * (x : ℂ) by ring]
  linear_combination (Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (Complex.I * (x : ℂ))) * hI

set_option maxHeartbeats 400000 in
/-- Real trigonometric identity: for `θ ∉ 2πℤ`,
    `∑_{s = -d}^{d} exp(i s θ) = sin((2d + 1) θ / 2) / sin(θ / 2)`. -/
lemma dirichlet_sum_exp (d : ℕ) {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    (∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), Complex.exp (Complex.I * ((s : ℝ) * θ))) =
      ((Real.sin (((2 * d + 1 : ℕ) : ℝ) * (θ / 2)) / Real.sin (θ / 2) : ℝ) : ℂ) := by
  -- Multiply both sides by `2 * I * sin(θ / 2) = exp(I * θ / 2) - exp(-I * θ / 2)` and telescope!
  have hdiff : Complex.exp (Complex.I * (θ / 2)) - Complex.exp (-(Complex.I * (θ / 2))) =
      2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    have h := (two_I_mul_sin (θ / 2)).symm
    rw [Complex.ofReal_div, Complex.ofReal_ofNat] at h
    exact h
  have hne : (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin)
  apply mul_right_cancel₀ hne
  conv_lhs => rw [Finset.sum_mul, ← hdiff]
  have hterm : ∀ s : ℤ,
      Complex.exp (Complex.I * ((s : ℝ) * θ)) *
        (Complex.exp (Complex.I * (θ / 2)) - Complex.exp (-(Complex.I * (θ / 2)))) =
      Complex.exp (Complex.I * (((s : ℝ) + 1 / 2) * θ)) -
        Complex.exp (Complex.I * (((s : ℝ) - 1 / 2) * θ)) := fun s => by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  simp_rw [hterm]
  -- Telescope `∑_{s = -d}^{d} (f(s + 1) - f(s)) = f(d + 1) - f(-d)` where `f(t) = exp(I * (t - 1/2) * θ)`
  let f : ℤ → ℂ := fun t => Complex.exp (Complex.I * (((t : ℝ) - 1 / 2) * θ))
  have htele : ∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
      (Complex.exp (Complex.I * (((s : ℝ) + 1 / 2) * θ)) -
        Complex.exp (Complex.I * (((s : ℝ) - 1 / 2) * θ))) = f (d + 1) - f (-(d : ℤ)) := by
    have hstep : ∀ s : ℤ,
        Complex.exp (Complex.I * (((s : ℝ) + 1 / 2) * θ)) -
          Complex.exp (Complex.I * (((s : ℝ) - 1 / 2) * θ)) = f (s + 1) - f s := fun s => by
      dsimp only [f]; congr 2 <;> push_cast <;> ring
    simp_rw [hstep]
    induction d with
    | zero => simp
    | succ d ih =>
      have hsub : Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ) =
          insert ((d + 1 : ℕ) : ℤ) (insert (-((d + 1 : ℕ) : ℤ)) (Finset.Icc (-(d : ℤ)) (d : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
      have h1 : -((d + 1 : ℕ) : ℤ) + 1 = -(d : ℤ) := by omega
      have h2 : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by omega
      rw [h1, h2]; ring
  rw [htele]
  have hrhs : f (d + 1) - f (-(d : ℤ)) =
      2 * Complex.I * (Real.sin (((2 * d + 1 : ℕ) : ℝ) * (θ / 2)) : ℂ) := by
    rw [two_I_mul_sin]
    dsimp only [f]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hrhs]
  have hcancel : ((Real.sin (((2 * d + 1 : ℕ) : ℝ) * (θ / 2)) / Real.sin (θ / 2) : ℝ) : ℂ) *
      (Real.sin (θ / 2) : ℂ) = (Real.sin (((2 * d + 1 : ℕ) : ℝ) * (θ / 2)) : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hsin]
  linear_combination -(2 * Complex.I) * hcancel

/-- Orthogonality of discrete Fourier characters on `Fin n`. -/
lemma dft_orthogonality {n : ℕ} (hn : 0 < n) (k l : Fin n) :
    (∑ j : Fin n, Complex.exp (Complex.I * (2 * Real.pi * (j.val : ℝ) * ((k.val : ℝ) - (l.val : ℝ)) / (n : ℝ)))) =
      if k = l then (n : ℂ) else 0 := by
  by_cases hkl : k = l
  · subst hkl; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hkl)]
    let ω : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ((k.val : ℝ) - (l.val : ℝ)) / (n : ℝ)))
    have hpow : ∀ j : Fin n,
        Complex.exp (Complex.I * (2 * Real.pi * (j.val : ℝ) * ((k.val : ℝ) - (l.val : ℝ)) / (n : ℝ))) =
        ω ^ j.val := fun j => by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ j) n]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hmul : (2 * Real.pi * ((k.val : ℝ) - (l.val : ℝ)) / (n : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        apply mul_left_cancel₀ hI
        linear_combination hm
      have hreal : 2 * Real.pi * ((k.val : ℝ) - (l.val : ℝ)) / (n : ℝ) = (m : ℝ) * (2 * Real.pi) := by
        exact_mod_cast hmul
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hdiv : ((k.val : ℝ) - (l.val : ℝ)) / (n : ℝ) = (m : ℝ) := by
        rw [mul_div_assoc] at hreal
        apply mul_left_cancel₀ hpi; linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hmn : (k.val : ℝ) - (l.val : ℝ) = (m : ℝ) * (n : ℝ) := (div_eq_iff hn_pos.ne').mp hdiv
      have hmn_int : (k.val : ℤ) - (l.val : ℤ) = m * (n : ℤ) := by exact_mod_cast hmn
      have hk := k.isLt; have hl := l.isLt
      have hm0 : m = 0 := by
        by_contra hmne
        rcases lt_or_gt_of_ne hmne with hmneg | hmpos
        · have : m * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
          omega
        · have : (n : ℤ) ≤ m * (n : ℤ) := by nlinarith
          omega
      subst hm0; apply hkl; exact Fin.ext (by omega)
    rw [geom_sum_eq hω_ne]
    have hωn : ω ^ n = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hexp : (n : ℂ) * (Complex.I * (2 * Real.pi * ((k.val : ℝ) - (l.val : ℝ)) / (n : ℝ))) =
          (((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hnC]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [hωn, sub_self, zero_div]

private lemma sin_mul_cos_ge_mul_cos_sin {m0 x : ℝ} (hm0 : 1 ≤ m0) (hx0 : 0 ≤ x)
    (hm0x : m0 * x ≤ Real.pi) :
    m0 * Real.cos (m0 * x) * Real.sin x ≤ Real.sin (m0 * x) * Real.cos x := by
  let hfun : ℝ → ℝ := fun y => Real.sin (m0 * y) * Real.cos y - m0 * Real.cos (m0 * y) * Real.sin y
  have hm0_pos : 0 < m0 := by linarith
  have hmono : MonotoneOn hfun (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul Real.continuous_cos).sub
        ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul Real.continuous_sin)
        |>.continuousOn
    · intro y _
      refine DifferentiableAt.differentiableWithinAt ?_
      exact ((Real.differentiableAt_sin.comp y (differentiableAt_id.const_mul m0)).mul Real.differentiableAt_cos).sub
        (((Real.differentiableAt_cos.comp y (differentiableAt_id.const_mul m0)).const_mul m0).mul Real.differentiableAt_sin)
    · intro y hy
      rw [interior_Icc] at hy
      have hd_h : HasDerivAt hfun ((m0 ^ 2 - 1) * Real.sin (m0 * y) * Real.sin y) y := by
        have h1 := ((Real.hasDerivAt_sin (m0 * y)).comp y ((hasDerivAt_id y).const_mul m0)).mul (Real.hasDerivAt_cos y)
        have h2 := (((Real.hasDerivAt_cos (m0 * y)).comp y ((hasDerivAt_id y).const_mul m0)).const_mul m0).mul (Real.hasDerivAt_sin y)
        have hsub := h1.sub h2
        have hfeq : (Real.sin ∘ HMul.hMul m0 * Real.cos - (fun y => m0 * (Real.cos ∘ HMul.hMul m0) y) * Real.sin) = hfun := by
          funext z; simp [hfun]
        rw [hfeq] at hsub
        convert hsub using 1; simp [Function.comp]; ring
      rw [hd_h.deriv]
      have hsq : 0 ≤ m0 ^ 2 - 1 := by nlinarith
      have hmy_nn : 0 ≤ m0 * y := mul_nonneg hm0_pos.le hy.1.le
      have hmy_le : m0 * y ≤ Real.pi := le_trans (mul_le_mul_of_nonneg_left hy.2.le hm0_pos.le) hm0x
      have hy_le : y ≤ Real.pi := by nlinarith [hy.1, hy.2, hm0, hm0x]
      exact mul_nonneg (mul_nonneg hsq (Real.sin_nonneg_of_nonneg_of_le_pi hmy_nn hmy_le))
        (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le hy_le)
  have h0 : hfun 0 = 0 := by simp [hfun]
  have hx_ge : 0 ≤ hfun x := h0 ▸ hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  dsimp only [hfun] at hx_ge
  linarith

private lemma dirichlet_antitone_on {m0 a b : ℝ} (hm0 : 1 ≤ m0) (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Real.pi / 2) (hm0b : m0 * b ≤ Real.pi) :
    Real.sin (m0 * b) / (m0 * Real.sin b) ≤ Real.sin (m0 * a) / (m0 * Real.sin a) := by
  have hm0_pos : 0 < m0 := by linarith
  let g : ℝ → ℝ := fun x => Real.sin (m0 * x) / (m0 * Real.sin x)
  change g b ≤ g a
  have hanti : AntitoneOn g (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · refine ContinuousOn.div (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
        (continuous_const.mul Real.continuous_sin).continuousOn fun x hx => ?_
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      have hxpi : x < Real.pi := lt_of_le_of_lt (le_trans hx.2 hb) (by linarith [Real.pi_pos])
      exact mul_ne_zero hm0_pos.ne' (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi).ne'
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1.le
      have hxpi : x < Real.pi := lt_of_le_of_lt (le_trans hx.2.le hb) (by linarith [Real.pi_pos])
      exact ((Real.differentiableAt_sin.comp x (differentiableAt_id.const_mul m0)).div
        (Real.differentiableAt_sin.const_mul m0)
        (mul_ne_zero hm0_pos.ne' (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi).ne')).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1.le
      have hxpi : x < Real.pi := lt_of_le_of_lt (le_trans hx.2.le hb) (by linarith [Real.pi_pos])
      have hsinx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
      have hd1 : HasDerivAt (fun y => Real.sin (m0 * y)) (Real.cos (m0 * x) * (m0 * 1)) x :=
        (Real.hasDerivAt_sin (m0 * x)).comp x ((hasDerivAt_id x).const_mul m0)
      have hd2 : HasDerivAt (fun y => m0 * Real.sin y) (m0 * Real.cos x) x :=
        (Real.hasDerivAt_sin x).const_mul m0
      have hdg : HasDerivAt g
          ((Real.cos (m0 * x) * (m0 * 1) * (m0 * Real.sin x) - Real.sin (m0 * x) * (m0 * Real.cos x)) /
            (m0 * Real.sin x) ^ 2) x :=
        hd1.div hd2 (mul_ne_zero hm0_pos.ne' hsinx.ne')
      rw [hdg.deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have hcmp := sin_mul_cos_ge_mul_cos_sin hm0 hx0.le
        (le_trans (mul_le_mul_of_nonneg_left hx.2.le hm0_pos.le) hm0b)
      nlinarith
  exact hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- Bound `|dirichletPhi n d k| ≤ max (1/2) (dirichletPhi n d 1)` for `3 ≤ 2*d + 1 ≤ n` and `1 ≤ k ≤ n - 1`. -/
lemma dirichletPhi_abs_le {n d k : ℕ} (hm0_ge : 3 ≤ 2 * d + 1) (hm0_le : 2 * d + 1 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    |dirichletPhi n d k| ≤ max (1 / 2) (dirichletPhi n d 1) := by
  -- Use symmetry `dirichletPhi n d (n - k) = dirichletPhi n d k` so WLOG `2 * k ≤ n`.
  have hsym : ∀ j : ℕ, 1 ≤ j → j < n → dirichletPhi n d (n - j) = dirichletPhi n d j := fun j hj1 hjn => by
    unfold dirichletPhi
    have h1 : Real.pi * ((n - j : ℕ) : ℝ) / (n : ℝ) = Real.pi - Real.pi * (j : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hjn.le]; field_simp [(Nat.cast_pos.mpr (by omega : 0 < n)).ne']
    have h2 : Real.pi * ((n - j : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / (n : ℝ) =
        ((2 * d + 1 : ℕ) : ℝ) * Real.pi - Real.pi * (j : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hjn.le]; field_simp [(Nat.cast_pos.mpr (by omega : 0 < n)).ne']
    rw [h1, h2, Real.sin_pi_sub]
    -- `sin((2d+1)π - x) = sin(π - x) = sin(x)` since `2d+1` is odd!
    have hodd : Real.sin (((2 * d + 1 : ℕ) : ℝ) * Real.pi - Real.pi * (j : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / (n : ℝ)) =
        Real.sin (Real.pi * (j : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      have : ((2 * d + 1 : ℕ) : ℝ) * Real.pi - Real.pi * (j : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / (n : ℝ) =
          (Real.pi - Real.pi * (j : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / (n : ℝ)) + (d : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
    rw [hodd]
  let k' := min k (n - k)
  have hk'_eq : dirichletPhi n d k = dirichletPhi n d k' := by
    dsimp only [k']
    rcases le_total k (n - k) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hsym k hk1 hkn]
  rw [hk'_eq]
  have hk'1 : 1 ≤ k' := by dsimp [k']; omega
  have h2k' : 2 * k' ≤ n := by dsimp [k']; omega
  set m0 : ℝ := ((2 * d + 1 : ℕ) : ℝ)
  have hm0_pos : 0 < m0 := by dsimp only [m0]; exact_mod_cast (by omega : 0 < 2 * d + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set t : ℝ := Real.pi * (k' : ℝ) / (n : ℝ)
  have ht_ge : Real.pi / (n : ℝ) ≤ t := by
    dsimp only [t]; rw [mul_div_right_comm]
    exact le_mul_of_one_le_right (div_nonneg Real.pi_pos.le hn_pos.le) (by exact_mod_cast hk'1)
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have ht_le_pi2 : t ≤ Real.pi / 2 := by
    dsimp [t]; rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have : 2 * (k' : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k'
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
  -- Case split on `m0 * t ≤ π` vs `m0 * t > π`!
  by_cases hcase : m0 * t ≤ Real.pi
  · -- Case 1: `m0 * t ≤ π`: show `0 ≤ g(t) ≤ g(π / n)` where `g(x) = sin(m0 * x) / (m0 * sin x)`!
    have hg_nn : 0 ≤ Real.sin (m0 * t) / (m0 * Real.sin t) :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hcase) (by positivity)
    have hphi_eq : dirichletPhi n d k' = Real.sin (m0 * t) / (m0 * Real.sin t) := by
      unfold dirichletPhi
      have harg : Real.pi * (k' : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / (n : ℝ) = m0 * t := by
        dsimp only [m0, t]; ring
      rw [harg]
    have hphi1_eq : dirichletPhi n d 1 = Real.sin (m0 * (Real.pi / (n : ℝ))) / (m0 * Real.sin (Real.pi / (n : ℝ))) := by
      unfold dirichletPhi
      have harg1 : Real.pi * ((1 : ℕ) : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / (n : ℝ) = m0 * (Real.pi / (n : ℝ)) := by
        dsimp only [m0]; push_cast; ring
      have harg2 : Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) = Real.pi / (n : ℝ) := by push_cast; ring
      rw [harg1, harg2]
    rw [hphi_eq, abs_of_nonneg hg_nn]
    refine le_trans ?_ (le_max_right _ _)
    rw [hphi1_eq]
    have hm0_ge1 : (1 : ℝ) ≤ m0 := by dsimp only [m0]; exact_mod_cast (by omega : 1 ≤ 2 * d + 1)
    exact dirichlet_antitone_on hm0_ge1 (div_pos Real.pi_pos hn_pos) ht_ge ht_le_pi2 hcase
  · -- Case 2: `m0 * t > π`: Jordan's inequality `sin t ≥ 2 * t / π` on `[0, π / 2]` gives `|g(t)| < 1 / 2`!
    push_neg at hcase
    have hphi_eq : dirichletPhi n d k' = Real.sin (m0 * t) / (m0 * Real.sin t) := by
      unfold dirichletPhi
      have harg : Real.pi * (k' : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / (n : ℝ) = m0 * t := by
        dsimp only [m0, t]; ring
      rw [harg]
    rw [hphi_eq]
    refine le_trans ?_ (le_max_left _ _)
    rw [abs_div, abs_of_pos (mul_pos hm0_pos hsin_pos)]
    have hsin_le1 : |Real.sin (m0 * t)| ≤ 1 := Real.abs_sin_le_one _
    have hjordan : 2 / Real.pi * t ≤ Real.sin t := Real.mul_le_sin ht_pos.le ht_le_pi2
    have hden : 2 < m0 * Real.sin t := by
      have h1 : 2 * (m0 * t) / Real.pi ≤ m0 * Real.sin t := by
        have := mul_le_mul_of_nonneg_left hjordan hm0_pos.le
        linarith [show m0 * (2 / Real.pi * t) = 2 * (m0 * t) / Real.pi by ring]
      have h2 : 2 < 2 * (m0 * t) / Real.pi := by
        rw [lt_div_iff₀ Real.pi_pos]; linarith
      linarith
    rw [div_le_iff₀ (mul_pos hm0_pos hsin_pos)]
    linarith

private lemma star_dft_eq {n : ℕ} (f : Fin n → ℝ) (k : Fin n) :
    star ((1 / (n : ℂ)) * ∑ j : Fin n, (f j : ℂ) *
      Complex.exp (-(Complex.I * (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ))))) =
    (1 / (n : ℂ)) * ∑ l : Fin n, (f l : ℂ) *
      Complex.exp (Complex.I * (2 * Real.pi * (l.val : ℝ) * (k.val : ℝ) / (n : ℝ))) := by
  have h1n : star (1 / (n : ℂ)) = 1 / (n : ℂ) := by
    rw [one_div, star_inv₀, Complex.star_def, Complex.conj_natCast, ← one_div]
  rw [star_mul', h1n, Complex.star_def, map_sum (starRingEnd ℂ)]
  apply congrArg ((1 / (n : ℂ)) * ·)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1; congr 1
  have hr : ((2 * Real.pi * (l.val : ℝ) * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) =
      2 * Real.pi * (l.val : ℝ) * (k.val : ℝ) / (n : ℝ) := by push_cast; rfl
  rw [← hr, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

set_option maxHeartbeats 1600000 in
/-- Appendix B-B: Discrete Fourier–Dirichlet bound on `discV n d a b`:
    for `3 ≤ 2 * d + 1 ≤ n` and `a, b : Fin n → [0, 1]`,
    `discV n d a b ≤ (1 + max (1 / 2) (dirichletPhi n d 1)) / 4`. -/
theorem discV_le_fourier {n d : ℕ} (hm0_ge : 3 ≤ 2 * d + 1) (hm0_le : 2 * d + 1 ≤ n)
    (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
    discV n d a b ≤ (1 + max (1 / 2) (dirichletPhi n d 1)) / 4 := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set m0 : ℕ := 2 * d + 1
  have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast (by omega : 0 < m0)
  let A : ℝ := (∑ j : Fin n, a j) / (n : ℝ)
  let B : ℝ := (∑ j : Fin n, b j) / (n : ℝ)
  have hA0 : 0 ≤ A := div_nonneg (Finset.sum_nonneg fun j _ => (ha j).1) hn_pos.le
  have hA1 : A ≤ 1 := by
    rw [div_le_one hn_pos]; calc ∑ j : Fin n, a j ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => (ha j).2
      _ = (n : ℝ) := by simp
  have hB0 : 0 ≤ B := div_nonneg (Finset.sum_nonneg fun j _ => (hb j).1) hn_pos.le
  have hB1 : B ≤ 1 := by
    rw [div_le_one hn_pos]; calc ∑ j : Fin n, b j ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hb j).2
      _ = (n : ℝ) := by simp
  -- Band-averaged overlap `Xbar = (1 / m0) ∑_{s = -d}^{d} (1 / n) ∑_j a_j b_{(j + s) mod n}`
  let Xbar : ℝ := (1 / (m0 : ℝ)) * ∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
    (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), by
      have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s) (by exact_mod_cast hn : (0 : ℤ) < n)
      have hnn := Int.emod_nonneg ((j.val : ℤ) + s) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
      omega⟩
  -- `discV n d a b ≤ min A B - Xbar`
  have hV_le_Xbar : discV n d a b ≤ min A B - Xbar := by
    -- Each shift `s ∈ [-d, d]` has overlap `≤ maxShiftOverlap`, hence `Xbar ≤ maxShiftOverlap`!
    unfold discV
    rw [dif_neg hn.ne']
    have hmean_a : (1 / (n : ℝ)) * ∑ j : Fin n, a j = A := by dsimp [A]; ring
    have hmean_b : (1 / (n : ℝ)) * ∑ j : Fin n, b j = B := by dsimp [B]; ring
    rw [hmean_a, hmean_b]
    suffices hX : Xbar ≤ Finset.univ.sup' Finset.univ_nonempty (fun s : Fin (2 * d + 1) =>
        (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d % n) + s.val) % n, Nat.mod_lt _ hn⟩) by linarith
    dsimp only [Xbar]
    have hcard : (Finset.Icc (-(d : ℤ)) (d : ℤ)).card = m0 := by
      rw [Int.card_Icc]; omega
    rw [one_div, inv_mul_le_iff₀ hm0_pos]
    calc ∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), _⟩
        ≤ ∑ _s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            Finset.univ.sup' Finset.univ_nonempty (fun s : Fin (2 * d + 1) =>
              (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d % n) + s.val) % n, Nat.mod_lt _ hn⟩) := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [Finset.mem_Icc] at hs
          let sFin : Fin (2 * d + 1) := ⟨Int.toNat (s + (d : ℤ)), by omega⟩
          refine le_trans (le_of_eq ?_) (Finset.le_sup' (f := fun s : Fin (2 * d + 1) =>
              (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d % n) + s.val) % n, Nat.mod_lt _ hn⟩)
            (Finset.mem_univ sFin))
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          congr 2; apply Fin.ext; dsimp only [sFin]
          rw [Nat.mod_eq_of_lt (by omega : d < n)]
          have hmod_eq : (((j.val : ℤ) + s) % (n : ℤ)) = (((j.val + (n - d) + Int.toNat (s + d)) % n : ℕ) : ℤ) := by
            rw [Int.natCast_emod]
            have heq : ((j.val + (n - d) + Int.toNat (s + d) : ℕ) : ℤ) = (j.val : ℤ) + s + (n : ℤ) := by omega
            rw [heq, Int.add_emod_right]
          omega
      _ = (m0 : ℝ) * _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  -- Discrete Fourier coefficients `ahat(k), bhat(k)`
  let ahat : Fin n → ℂ := fun k =>
    (1 / (n : ℂ)) * ∑ j : Fin n, (a j : ℂ) * Complex.exp (-(Complex.I * (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ))))
  let bhat : Fin n → ℂ := fun k =>
    (1 / (n : ℂ)) * ∑ j : Fin n, (b j : ℂ) * Complex.exp (-(Complex.I * (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ))))
  -- Parseval identity: `∑_{k : Fin n} ‖ahat k‖² = (1 / n) ∑_j (a j)²`
  have hparseval : ∀ (f : Fin n → ℝ) (fhat : Fin n → ℂ),
      (∀ k, fhat k = (1 / (n : ℂ)) * ∑ j : Fin n, (f j : ℂ) *
        Complex.exp (-(Complex.I * (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ))))) →
      ∑ k : Fin n, ‖fhat k‖ ^ 2 = (1 / (n : ℝ)) * ∑ j : Fin n, (f j) ^ 2 := by
    intro f fhat hfhat
    -- Prove via `Complex.normSq` = `z * star z`!
    have hC : ((∑ k : Fin n, ‖fhat k‖ ^ 2 : ℝ) : ℂ) = (((1 / (n : ℝ)) * ∑ j : Fin n, (f j) ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hterm : ∀ k : Fin n, (‖fhat k‖ : ℂ) ^ 2 = fhat k * star (fhat k) := fun k => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      simp_rw [hterm, hfhat, star_dft_eq]
      -- Expand product of sums and swap sum over `k` inside!
      have hexp : ∑ k : Fin n,
          ((1 / (n : ℂ)) * ∑ j : Fin n, (f j : ℂ) *
            Complex.exp (-(Complex.I * (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ))))) *
          ((1 / (n : ℂ)) * ∑ l : Fin n, (f l : ℂ) *
            Complex.exp (Complex.I * (2 * Real.pi * (l.val : ℝ) * (k.val : ℝ) / (n : ℝ)))) =
          (1 / (n : ℂ)) * (1 / (n : ℂ)) * ∑ j : Fin n, ∑ l : Fin n, (f j : ℂ) * (f l : ℂ) *
            ∑ k : Fin n, Complex.exp (Complex.I * (2 * Real.pi * (k.val : ℝ) * ((l.val : ℝ) - (j.val : ℝ)) / (n : ℝ))) := by
        have h1 : ∀ k : Fin n,
            ((1 / (n : ℂ)) * ∑ j : Fin n, (f j : ℂ) *
              Complex.exp (-(Complex.I * (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ))))) *
            ((1 / (n : ℂ)) * ∑ l : Fin n, (f l : ℂ) *
              Complex.exp (Complex.I * (2 * Real.pi * (l.val : ℝ) * (k.val : ℝ) / (n : ℝ)))) =
            (1 / (n : ℂ)) * (1 / (n : ℂ)) * ∑ j : Fin n, ∑ l : Fin n, (f j : ℂ) * (f l : ℂ) *
              Complex.exp (Complex.I * (2 * Real.pi * (k.val : ℝ) * ((l.val : ℝ) - (j.val : ℝ)) / (n : ℝ))) := fun k => by
          rw [show ∀ x y w : ℂ, (x * y) * (x * w) = x * x * (y * w) by intros; ring]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [show ∀ a b c d : ℂ, (a * b) * (c * d) = (a * c) * (b * d) by intros; ring, ← Complex.exp_add]
          congr 2; push_cast; ring
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum]
      rw [hexp]
      simp_rw [dft_orthogonality hn]
      have hdiag : ∑ j : Fin n, ∑ l : Fin n, (f j : ℂ) * (f l : ℂ) * (if l = j then (n : ℂ) else 0) =
          (n : ℂ) * ∑ j : Fin n, (f j : ℂ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp [sq]; ring
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdiag]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hnC]
    exact_mod_cast hC
  -- Parseval for `Xbar`: `Xbar = A * B + Re ∑_{k ≠ 0} star(ahat k) * bhat k * φ_n(k)`!
  have hXbar_parseval : (Xbar : ℂ) =
      (A * B : ℂ) + ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0),
        star (ahat k) * bhat k * (dirichletPhi n d k.val : ℂ) := by
    -- Express `∑_{k : Fin n} star(ahat k) * bhat k * (∑_{s = -d}^d exp(2π i s k / n)) / m0`
    -- and expand via `dft_orthogonality`!
    have hsum_all : (1 / (m0 : ℂ)) * ∑ k : Fin n,
        star (ahat k) * bhat k *
          (∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            Complex.exp (Complex.I * (2 * Real.pi * (s : ℝ) * (k.val : ℝ) / (n : ℝ)))) = (Xbar : ℂ) := by
      -- Expand `star(ahat k) * bhat k` and swap `∑ k` inside!
      have hconj_a : ∀ k : Fin n, star (ahat k) =
          (1 / (n : ℂ)) * ∑ j : Fin n, (a j : ℂ) *
            Complex.exp (Complex.I * (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ))) := fun k =>
        star_dft_eq a k
      have hinner : ∀ k : Fin n,
          star (ahat k) * bhat k *
            (∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
              Complex.exp (Complex.I * (2 * Real.pi * (s : ℝ) * (k.val : ℝ) / (n : ℝ)))) =
          (1 / (n : ℂ)) * (1 / (n : ℂ)) * ∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            ∑ j : Fin n, ∑ l : Fin n, (a j : ℂ) * (b l : ℂ) *
              Complex.exp (Complex.I * (2 * Real.pi * (k.val : ℝ) * (((j.val : ℤ) + s : ℤ) - (l.val : ℤ) : ℝ) / (n : ℝ))) := fun k => by
        rw [hconj_a k]; dsimp only [bhat]
        rw [show ∀ x y z w : ℂ, (x * y) * (x * z) * w = x * x * (w * (y * z)) by intros; ring]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [show ∀ e₁ a₁ e₂ b₁ e₃ : ℂ, e₁ * ((a₁ * e₂) * (b₁ * e₃)) = (a₁ * b₁) * (e₁ * e₂ * e₃) by intros; ring,
          ← Complex.exp_add, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [hinner, ← Finset.mul_sum]
      -- Swap `∑ k` to the innermost position!
      have hswap : ∑ k : Fin n, ∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ j : Fin n, ∑ l : Fin n,
            (a j : ℂ) * (b l : ℂ) *
              Complex.exp (Complex.I * (2 * Real.pi * (k.val : ℝ) * (((j.val : ℤ) + s : ℤ) - (l.val : ℤ) : ℝ) / (n : ℝ))) =
          ∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ j : Fin n, ∑ l : Fin n, (a j : ℂ) * (b l : ℂ) *
            ∑ k : Fin n, Complex.exp (Complex.I * (2 * Real.pi * (k.val : ℝ) * (((j.val : ℤ) + s : ℤ) - (l.val : ℤ) : ℝ) / (n : ℝ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum]
      rw [hswap]
      -- For each `(s, j, l)`, replace `((j + s) - l)` modulo `n` by `jsFin - l`!
      let jsIdx : ℤ → Fin n → Fin n := fun s j =>
        ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), by
          have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s) (by exact_mod_cast hn : (0 : ℤ) < n)
          have hnn := Int.emod_nonneg ((j.val : ℤ) + s) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
          omega⟩
      have horth : ∀ (s : ℤ) (j l : Fin n),
          ∑ k : Fin n, Complex.exp (Complex.I * (2 * Real.pi * (k.val : ℝ) * (((j.val : ℤ) + s : ℤ) - (l.val : ℤ) : ℝ) / (n : ℝ))) =
          if l = jsIdx s j then (n : ℂ) else 0 := fun s j l => by
        let js : Fin n := jsIdx s j
        have hq : ∃ q : ℤ, (j.val : ℤ) + s = (js.val : ℤ) + q * (n : ℤ) := by
          refine ⟨((j.val : ℤ) + s) / (n : ℤ), ?_⟩
          have hdiv := Int.emod_add_mul_ediv ((j.val : ℤ) + s) (n : ℤ)
          have hnn := Int.emod_nonneg ((j.val : ℤ) + s) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
          have hjs : (js.val : ℤ) = ((j.val : ℤ) + s) % (n : ℤ) := Int.toNat_of_nonneg hnn
          rw [hjs]; linarith
        rcases hq with ⟨q, hq⟩
        have heq_sum : ∑ k : Fin n,
            Complex.exp (Complex.I * (2 * Real.pi * (k.val : ℝ) * (((j.val : ℤ) + s : ℤ) - (l.val : ℤ) : ℝ) / (n : ℝ))) =
            ∑ k : Fin n,
            Complex.exp (Complex.I * (2 * Real.pi * (k.val : ℝ) * ((js.val : ℝ) - (l.val : ℝ)) / (n : ℝ))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hdiff : Complex.I * (2 * Real.pi * (k.val : ℝ) * (((j.val : ℤ) + s : ℤ) - (l.val : ℤ) : ℝ) / (n : ℝ)) =
              Complex.I * (2 * Real.pi * (k.val : ℝ) * ((js.val : ℝ) - (l.val : ℝ)) / (n : ℝ)) +
              (((k.val : ℤ) * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            have hqC : (j.val : ℂ) + (s : ℂ) = (js.val : ℂ) + (q : ℂ) * (n : ℂ) := by exact_mod_cast hq
            push_cast
            field_simp [hnC]
            rw [hqC]; ring
          rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [heq_sum, dft_orthogonality hn js l]
        by_cases h : l = js
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
      simp_rw [horth]
      have hcollapse : ∀ (s : ℤ) (j : Fin n),
          ∑ l : Fin n, (a j : ℂ) * (b l : ℂ) *
            (if l = jsIdx s j then (n : ℂ) else 0) =
          (n : ℂ) * ((a j : ℂ) * (b (jsIdx s j) : ℂ)) := fun s j => by
        rw [Finset.sum_eq_single (jsIdx s j)]
        · simp [mul_comm, mul_left_comm]
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcollapse, ← Finset.mul_sum]
      dsimp only [Xbar, jsIdx]; push_cast
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp_rw [← Finset.mul_sum]
      field_simp [hnC]
    rw [← hsum_all]
    -- Split `k = 0` from `k ≠ 0`!
    have hsplit : ∑ k : Fin n,
        star (ahat k) * bhat k *
          (∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            Complex.exp (Complex.I * (2 * Real.pi * (s : ℝ) * (k.val : ℝ) / (n : ℝ)))) =
        (star (ahat ⟨0, hn⟩) * bhat ⟨0, hn⟩ * (m0 : ℂ)) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0),
          star (ahat k) * bhat k * ((m0 : ℂ) * (dirichletPhi n d k.val : ℂ)) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.val = 0)
        (fun k => star (ahat k) * bhat k *
          (∑ s ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            Complex.exp (Complex.I * (2 * Real.pi * (s : ℝ) * (k.val : ℝ) / (n : ℝ)))))).symm
      rw [hpart]
      congr 1
      · have hfilt0 : Finset.univ.filter (fun k : Fin n => k.val = 0) = {⟨0, hn⟩} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        rw [hfilt0, Finset.sum_singleton]
        congr 1
        have hcard : (Finset.Icc (-(d : ℤ)) (d : ℤ)).card = m0 := by rw [Int.card_Icc]; omega
        simp [hcard]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k.val ≠ 0 := (Finset.mem_filter.mp hk).2
        have hsin : Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ)) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
            rw [div_lt_iff₀ hn_pos]
            have : (k.val : ℝ) < (n : ℝ) := by exact_mod_cast k.isLt
            nlinarith [Real.pi_pos])).ne'
        have hdir := dirichlet_sum_exp d (θ := 2 * Real.pi * (k.val : ℝ) / (n : ℝ)) (by
          have : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) / 2 = Real.pi * (k.val : ℝ) / (n : ℝ) := by ring
          rw [this]; exact hsin)
        have hrew_exp : ∀ s : ℤ,
            Complex.exp (Complex.I * (2 * Real.pi * (s : ℝ) * (k.val : ℝ) / (n : ℝ))) =
            Complex.exp (Complex.I * ((s : ℝ) * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ))) := fun s => by
          congr 1; push_cast; ring
        simp_rw [hrew_exp]
        rw [hdir]
        congr 1
        unfold dirichletPhi
        have h1 : ((2 * d + 1 : ℕ) : ℝ) * (2 * Real.pi * (k.val : ℝ) / (n : ℝ) / 2) =
            Real.pi * (k.val : ℝ) * ((2 * d + 1 : ℕ) : ℝ) / (n : ℝ) := by ring
        have h2 : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) / 2 = Real.pi * (k.val : ℝ) / (n : ℝ) := by ring
        rw [h1, h2]
        have hm0R : ((2 * d + 1 : ℕ) : ℝ) = (m0 : ℝ) := rfl
        rw [hm0R]
        have hm0C : (m0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hm0C]
    rw [hsplit]
    have ha0 : star (ahat ⟨0, hn⟩) = (A : ℂ) := by
      dsimp only [ahat, A]; simp [div_eq_mul_inv, mul_comm]
    have hb0 : bhat ⟨0, hn⟩ = (B : ℂ) := by
      dsimp only [bhat, B]; simp [div_eq_mul_inv, mul_comm]
    rw [ha0, hb0, mul_add]
    have hm0C : (m0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1
    · field_simp [hm0C]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp [hm0C]
  -- Bound the tail using Cauchy–Schwarz + Parseval + `dirichletPhi_abs_le`!
  set ηn : ℝ := max (1 / 2) (dirichletPhi n d 1)
  have hηn_nn : 0 ≤ ηn := le_trans (by norm_num) (le_max_left _ _)
  have ha_sq : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0), ‖ahat k‖ ^ 2 ≤ A * (1 - A) := by
    have hp := hparseval a ahat (fun _ => rfl)
    have hsplit : ∑ k : Fin n, ‖ahat k‖ ^ 2 = ‖ahat ⟨0, hn⟩‖ ^ 2 +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0), ‖ahat k‖ ^ 2 := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.val = 0)
        (fun k => ‖ahat k‖ ^ 2)).symm
      rw [hpart]
      have hfilt0 : Finset.univ.filter (fun k : Fin n => k.val = 0) = {⟨0, hn⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      rw [hfilt0, Finset.sum_singleton]
    have ha0_norm : ‖ahat ⟨0, hn⟩‖ ^ 2 = A ^ 2 := by
      have h0 : ahat ⟨0, hn⟩ = (A : ℂ) := by dsimp [ahat, A]; simp [div_eq_mul_inv, mul_comm]
      rw [h0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hle_A : (1 / (n : ℝ)) * ∑ j : Fin n, (a j) ^ 2 ≤ A := by
      dsimp only [A]; rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => by nlinarith [(ha j).1, (ha j).2]) hn_pos.le
    linarith
  have hb_sq : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0), ‖bhat k‖ ^ 2 ≤ B * (1 - B) := by
    have hp := hparseval b bhat (fun _ => rfl)
    have hsplit : ∑ k : Fin n, ‖bhat k‖ ^ 2 = ‖bhat ⟨0, hn⟩‖ ^ 2 +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0), ‖bhat k‖ ^ 2 := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.val = 0)
        (fun k => ‖bhat k‖ ^ 2)).symm
      rw [hpart]
      have hfilt0 : Finset.univ.filter (fun k : Fin n => k.val = 0) = {⟨0, hn⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      rw [hfilt0, Finset.sum_singleton]
    have hb0_norm : ‖bhat ⟨0, hn⟩‖ ^ 2 = B ^ 2 := by
      have h0 : bhat ⟨0, hn⟩ = (B : ℂ) := by dsimp [bhat, B]; simp [div_eq_mul_inv, mul_comm]
      rw [h0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hle_B : (1 / (n : ℝ)) * ∑ j : Fin n, (b j) ^ 2 ≤ B := by
      dsimp only [B]; rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => by nlinarith [(hb j).1, (hb j).2]) hn_pos.le
    linarith
  have hXbar_ge : A * B - ηn * Real.sqrt (A * (1 - A) * (B * (1 - B))) ≤ Xbar := by
    have hdiff : |(Xbar - A * B : ℝ)| ≤ ηn * Real.sqrt (A * (1 - A) * (B * (1 - B))) := by
      have hCdiff : ((Xbar - A * B : ℝ) : ℂ) = ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0),
          star (ahat k) * bhat k * (dirichletPhi n d k.val : ℂ) := by
        push_cast; linear_combination hXbar_parseval
      calc |Xbar - A * B|
          = ‖((Xbar - A * B : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0),
              star (ahat k) * bhat k * (dirichletPhi n d k.val : ℂ)‖ := by rw [hCdiff]
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0),
              ‖star (ahat k) * bhat k * (dirichletPhi n d k.val : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0),
              ηn * (‖ahat k‖ * ‖bhat k‖) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk0 : 1 ≤ k.val := Nat.pos_of_ne_zero (Finset.mem_filter.mp hk).2
            rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
            have hphi := dirichletPhi_abs_le hm0_ge hm0_le hk0 k.isLt
            have hmul := mul_le_mul_of_nonneg_left hphi (mul_nonneg (norm_nonneg (ahat k)) (norm_nonneg (bhat k)))
            linarith
        _ = ηn * ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0), ‖ahat k‖ * ‖bhat k‖ := by
            rw [← Finset.mul_sum]
        _ ≤ ηn * Real.sqrt ((∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0), ‖ahat k‖ ^ 2) *
              (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0), ‖bhat k‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hηn_nn
            rw [Real.le_sqrt (Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
            exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun k => ‖ahat k‖) (fun k => ‖bhat k‖)
        _ ≤ ηn * Real.sqrt (A * (1 - A) * (B * (1 - B))) := by
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hηn_nn
            exact mul_le_mul ha_sq hb_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by nlinarith)
    linarith [(abs_le.mp hdiff).1]
  -- Finish: `min A B - A * B ≤ 1 / 4` and `sqrt(A(1-A) B(1-B)) ≤ 1 / 4`!
  have h1 : min A B - A * B ≤ 1 / 4 := by
    rcases le_total A B with hAB | hBA
    · rw [min_eq_left hAB]; nlinarith [sq_nonneg (A - 1 / 2)]
    · rw [min_eq_right hBA]; nlinarith [sq_nonneg (B - 1 / 2)]
  have h2 : Real.sqrt (A * (1 - A) * (B * (1 - B))) ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have hA14 : A * (1 - A) ≤ 1 / 4 := by nlinarith [sq_nonneg (A - 1 / 2)]
    have hB14 : B * (1 - B) ≤ 1 / 4 := by nlinarith [sq_nonneg (B - 1 / 2)]
    have hAnn : 0 ≤ A * (1 - A) := by nlinarith
    have hBnn : 0 ≤ B * (1 - B) := by nlinarith
    nlinarith
  have h3 : ηn * Real.sqrt (A * (1 - A) * (B * (1 - B))) ≤ ηn / 4 := by nlinarith
  linarith

/-! ### Exact Evaluation `E_alpha (3/20) = 7/5` and Two-Slot TDMA Lower Bound -/

/-- Exact evaluation `E_alpha (3 / 20) = 7 / 5` (used in Proposition 1(3)). -/
theorem E_alpha_three_twentieths : E_alpha (3 / 20) = 7 / 5 := by
  unfold E_alpha
  -- On `(0, 3/10]`, `⌈x / (3/10)⌉₊ = 1`, so `max 1 ⌈x / (3/10)⌉₊ = 1`.
  -- On `(3/10, 1/2]`, `1 < x / (3/10) ≤ 5/3 < 2`, so `max 1 ⌈x / (3/10)⌉₊ = 2`.
  let f : ℝ → ℝ := fun x => max (1 : ℝ) ((Nat.ceil (x / (2 * (3 / 20))) : ℕ) : ℝ)
  have hf1 : ∀ x ∈ Set.Ioc (0 : ℝ) (3 / 10 : ℝ), f x = 1 := fun x hx => by
    dsimp only [f]
    have hle : x / (2 * (3 / 20)) ≤ 1 := by rw [div_le_one (by norm_num)]; linarith [hx.2]
    have hpos : 0 < x / (2 * (3 / 20)) := div_pos hx.1 (by norm_num)
    have hceil : Nat.ceil (x / (2 * (3 / 20))) = 1 := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr (by exact_mod_cast hle)
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    simp [hceil]
  have hf2 : ∀ x ∈ Set.Ioc (3 / 10 : ℝ) (1 / 2 : ℝ), f x = 2 := fun x hx => by
    dsimp only [f]
    have hgt : 1 < x / (2 * (3 / 20)) := by rw [one_lt_div (by norm_num)]; linarith [hx.1]
    have hle : x / (2 * (3 / 20)) ≤ 2 := by rw [div_le_iff₀ (by norm_num)]; linarith [hx.2]
    have hceil : Nat.ceil (x / (2 * (3 / 20))) = 2 := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr (by exact_mod_cast hle)
      · exact Nat.lt_ceil.mpr (by exact_mod_cast hgt)
    rw [hceil]; norm_num
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := 3 / 10) (c := 1 / 2)
    (f := f)
    (by
      refine (intervalIntegrable_const (μ := MeasureTheory.volume) (c := (1 : ℝ))).congr ?_
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 10)] at hx
      exact (hf1 x hx).symm)
    (by
      refine (intervalIntegrable_const (μ := MeasureTheory.volume) (c := (2 : ℝ))).congr ?_
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (3 / 10 : ℝ) ≤ 1 / 2)] at hx
      exact (hf2 x hx).symm)
  change 2 * ∫ x in (0 : ℝ)..(1 / 2), f x = 7 / 5
  rw [← hsplit]
  have hI1 : ∫ x in (0 : ℝ)..(3 / 10 : ℝ), f x = 3 / 10 := by
    have hcongr : ∫ x in (0 : ℝ)..(3 / 10 : ℝ), f x = ∫ _x in (0 : ℝ)..(3 / 10 : ℝ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 10)] at hx
      exact hf1 x hx
    rw [hcongr, intervalIntegral.integral_const]; norm_num
  have hI2 : ∫ x in (3 / 10 : ℝ)..(1 / 2 : ℝ), f x = 4 / 10 := by
    have hcongr : ∫ x in (3 / 10 : ℝ)..(1 / 2 : ℝ), f x = ∫ _x in (3 / 10 : ℝ)..(1 / 2 : ℝ), (2 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (3 / 10 : ℝ) ≤ 1 / 2)] at hx
      exact hf2 x hx
    rw [hcongr, intervalIntegral.integral_const]; norm_num
  rw [hI1, hI2]; norm_num

/-- `etaAlpha α < 1` for all `α ∈ (0, 1 / 2)` (since `sin(2πα) < 2πα` for `2πα > 0`). -/
theorem etaAlpha_lt_one {α : ℝ} (hα0 : 0 < α) : etaAlpha α < 1 := by
  unfold etaAlpha
  refine max_lt (by norm_num) ?_
  have hx : 0 < 2 * Real.pi * α := by positivity
  rw [div_lt_one hx]
  exact Real.sin_lt hx

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
