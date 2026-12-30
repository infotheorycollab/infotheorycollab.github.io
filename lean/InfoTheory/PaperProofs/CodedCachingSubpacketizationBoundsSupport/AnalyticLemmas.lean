import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Analytic Lemmas (Appendices A and B)

Proves:
- **Lemma 6** (`lem:app-psi`): monotonicity of `ψ` on `Δ` and exact antiderivative `F_r`.
- **Lemma 7** (`lem:app-finite`): secant bound on `e^{-tλ}`, strict convexity of `φ`,
  upper bound on `φ'(e^{-2t})`, exact improper integrals `log 2` and `(log 2)/2`,
  and the elementary `K ≥ 16` threshold.
-/

namespace InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ## Lemma 6 (`lem:app-psi`): Monotonicity of `ψ` and Exact Antiderivative `F_r` -/

/-- The function `ψ(α, β) = (1 - α - β) log(((1 - α)(1 - β)) / (α β))`. -/
noncomputable def psi (α β : ℝ) : ℝ :=
  (1 - α - β) * Real.log (((1 - α) * (1 - β)) / (α * β))

lemma psi_comm (α β : ℝ) : psi α β = psi β α := by
  unfold psi
  have h1 : 1 - α - β = 1 - β - α := by ring
  have h2 : ((1 - α) * (1 - β)) / (α * β) = ((1 - β) * (1 - α)) / (β * α) := by ring
  rw [h1, h2]

lemma hasDerivAt_psi_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β < 1) :
    HasDerivAt (fun a => psi a β)
      (-Real.log (((1 - α) * (1 - β)) / (α * β)) -
        (1 - α - β) * (1 / (1 - α) + 1 / α)) α := by
  have h1α : 0 < 1 - α := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hq_pos : 0 < ((1 - α) * (1 - β)) / (α * β) := by positivity
  have hlin : HasDerivAt (fun a : ℝ => 1 - a - β) (-1) α := by
    have h1 : HasDerivAt (fun a : ℝ => 1 - a) (0 - 1) α :=
      (hasDerivAt_const α (1 : ℝ)).fun_sub (hasDerivAt_id' α)
    have h2 : HasDerivAt (fun a : ℝ => 1 - a - β) ((0 - 1) - 0) α :=
      h1.fun_sub (hasDerivAt_const α β)
    convert h2 using 1; ring
  have hnum : HasDerivAt (fun a : ℝ => (1 - a) * (1 - β)) (-(1 - β)) α := by
    have h1 : HasDerivAt (fun a : ℝ => 1 - a) (0 - 1) α :=
      (hasDerivAt_const α (1 : ℝ)).fun_sub (hasDerivAt_id' α)
    convert h1.mul_const (1 - β) using 1; ring
  have hden : HasDerivAt (fun a : ℝ => a * β) β α := by
    convert (hasDerivAt_id' α).mul_const β using 1; ring
  have hdiv : HasDerivAt (fun a : ℝ => ((1 - a) * (1 - β)) / (a * β))
      ((-(1 - β) * (α * β) - ((1 - α) * (1 - β)) * β) / (α * β) ^ 2) α :=
    hnum.fun_div hden (by positivity)
  have hlog : HasDerivAt (fun a : ℝ => Real.log (((1 - a) * (1 - β)) / (a * β)))
      (((-(1 - β) * (α * β) - ((1 - α) * (1 - β)) * β) / (α * β) ^ 2) /
        (((1 - α) * (1 - β)) / (α * β))) α :=
    hdiv.log hq_pos.ne'
  have hmul : HasDerivAt (fun a : ℝ => psi a β)
      ((-1) * Real.log (((1 - α) * (1 - β)) / (α * β)) +
        (1 - α - β) * (((-(1 - β) * (α * β) - ((1 - α) * (1 - β)) * β) / (α * β) ^ 2) /
          (((1 - α) * (1 - β)) / (α * β)))) α :=
    hlin.fun_mul hlog
  convert hmul using 1
  field_simp [hα.ne', hβ.ne', h1α.ne', h1β.ne']
  ring

lemma psi_deriv_left_neg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β < 1) :
    -Real.log (((1 - α) * (1 - β)) / (α * β)) -
      (1 - α - β) * (1 / (1 - α) + 1 / α) < 0 := by
  have h1α : 0 < 1 - α := by linarith
  have h1β : 0 < 1 - β := by linarith
  have h1ab : 0 < 1 - α - β := by linarith
  have hgt1 : 1 < ((1 - α) * (1 - β)) / (α * β) := by
    rw [one_lt_div (by positivity)]
    nlinarith
  have hlog_pos : 0 < Real.log (((1 - α) * (1 - β)) / (α * β)) := Real.log_pos hgt1
  have hterm_pos : 0 < (1 - α - β) * (1 / (1 - α) + 1 / α) := by positivity
  linarith

/-- Lemma 6 (monotonicity): `ψ` is strictly decreasing in each coordinate on the open triangle `Δ`,
hence antitone on `Δ`. -/
lemma psi_anti_left {α₁ α₂ β : ℝ} (hα₁ : 0 < α₁) (hβ : 0 < β) (hα : α₁ ≤ α₂)
    (hsum : α₂ + β < 1) : psi α₂ β ≤ psi α₁ β := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn (fun a => psi a β) (Set.Icc α₁ α₂) := by
      intro a ha
      have ha_pos : 0 < a := lt_of_lt_of_le hα₁ ha.1
      have hasum : a + β < 1 := by linarith [ha.2, hsum]
      exact (hasDerivAt_psi_left ha_pos hβ hasum).continuousAt.continuousWithinAt
    have hderiv : ∀ a ∈ Set.Ioo α₁ α₂,
        ∃ d, HasDerivAt (fun x => psi x β) d a ∧ d < 0 := by
      intro a ha
      have ha_pos : 0 < a := lt_trans hα₁ ha.1
      have hasum : a + β < 1 := by linarith [ha.2, hsum]
      exact ⟨_, hasDerivAt_psi_left ha_pos hβ hasum, psi_deriv_left_neg ha_pos hβ hasum⟩
    have hanti : AntitoneOn (fun a => psi a β) (Set.Icc α₁ α₂) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc α₁ α₂) hcont
      · intro a ha
        rw [interior_Icc] at ha
        obtain ⟨d, hd, _⟩ := hderiv a ha
        exact hd.differentiableAt.differentiableWithinAt
      · intro a ha
        rw [interior_Icc] at ha
        obtain ⟨d, hd, hneg⟩ := hderiv a ha
        rw [hd.deriv]
        exact hneg.le
    exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le

lemma psi_anti {α₁ α₂ β₁ β₂ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) (hsum : α₂ + β₂ < 1) :
    psi α₂ β₂ ≤ psi α₁ β₁ := by
  have h1 : psi α₂ β₂ ≤ psi α₁ β₂ := psi_anti_left hα₁ (lt_of_lt_of_le hβ₁ hβ) hα hsum
  have h2 : psi α₁ β₂ ≤ psi α₁ β₁ := by
    rw [psi_comm α₁ β₂, psi_comm α₁ β₁]
    exact psi_anti_left hβ₁ hα₁ hβ (by linarith)
  exact le_trans h1 h2

/-- Antiderivative `F_r(s) = (1 - r) h(r (1 - e^{-s})) + r h((1 - r)(1 - e^{-s}))`. -/
noncomputable def Fr (r s : ℝ) : ℝ :=
  (1 - r) * hNat (r * (1 - Real.exp (-s))) + r * hNat ((1 - r) * (1 - Real.exp (-s)))

lemma hasDerivAt_hNat {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt hNat (Real.log ((1 - x) / x)) x := by
  have h1x : 0 < 1 - x := by linarith
  have h1 : HasDerivAt (fun y : ℝ => -y * Real.log y) ((-1) * Real.log x + (-x) * x⁻¹) x :=
    (hasDerivAt_id' x).fun_neg.fun_mul (Real.hasDerivAt_log hx0.ne')
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x) using 1; ring
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
    hsub.log h1x.ne'
  have h2 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y))
      ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x))) x :=
    hsub.fun_mul hlog
  have h3 : HasDerivAt hNat
      (((-1) * Real.log x + (-x) * x⁻¹) - ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x)))) x :=
    h1.fun_sub h2
  convert h3 using 1
  rw [Real.log_div h1x.ne' hx0.ne']
  field_simp [hx0.ne', h1x.ne']
  ring

/-- Lemma 6 (`eq:Fr-deriv`): `F_r'(s) = r(1 - r) ψ((1 - r)(1 - e^{-s}), r(1 - e^{-s}))`. -/
lemma hasDerivAt_Fr {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs : 0 < s) :
    HasDerivAt (Fr r)
      (r * (1 - r) * psi ((1 - r) * (1 - Real.exp (-s))) (r * (1 - Real.exp (-s)))) s := by
  set u := Real.exp (-s)
  have hu0 : 0 < u := Real.exp_pos (-s)
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1u : 0 < 1 - u := by linarith
  have hx1_pos : 0 < r * (1 - u) := by positivity
  have hx1_lt1 : r * (1 - u) < 1 := by nlinarith
  have hx2_pos : 0 < (1 - r) * (1 - u) := by positivity
  have hx2_lt1 : (1 - r) * (1 - u) < 1 := by nlinarith
  have h_eu : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) u s := by
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id' s).fun_neg
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-s) * (-1)) s := hneg.exp
    convert (hasDerivAt_const s (1 : ℝ)).fun_sub hexp using 1
    dsimp [u]; ring
  have hterm1 : HasDerivAt (fun t : ℝ => (1 - r) * hNat (r * (1 - Real.exp (-t))))
      ((1 - r) * (Real.log ((1 - r * (1 - u)) / (r * (1 - u))) * (r * u))) s := by
    have hc : HasDerivAt (fun t : ℝ => r * (1 - Real.exp (-t))) (r * u) s := h_eu.const_mul r
    simpa [Function.comp] using ((hasDerivAt_hNat hx1_pos hx1_lt1).comp s hc).const_mul (1 - r)
  have hterm2 : HasDerivAt (fun t : ℝ => r * hNat ((1 - r) * (1 - Real.exp (-t))))
      (r * (Real.log ((1 - (1 - r) * (1 - u)) / ((1 - r) * (1 - u))) * ((1 - r) * u))) s := by
    have hc : HasDerivAt (fun t : ℝ => (1 - r) * (1 - Real.exp (-t))) ((1 - r) * u) s :=
      h_eu.const_mul (1 - r)
    simpa [Function.comp] using ((hasDerivAt_hNat hx2_pos hx2_lt1).comp s hc).const_mul r
  have hsum : HasDerivAt (Fr r)
      ((1 - r) * (Real.log ((1 - r * (1 - u)) / (r * (1 - u))) * (r * u)) +
        r * (Real.log ((1 - (1 - r) * (1 - u)) / ((1 - r) * (1 - u))) * ((1 - r) * u))) s :=
    hterm1.fun_add hterm2
  convert hsum using 1
  unfold psi
  have hA : 0 < 1 - r * (1 - u) := by linarith
  have hB : 0 < 1 - (1 - r) * (1 - u) := by linarith
  have hmul_log :
      Real.log ((1 - r * (1 - u)) / (r * (1 - u))) +
        Real.log ((1 - (1 - r) * (1 - u)) / ((1 - r) * (1 - u))) =
      Real.log (((1 - (1 - r) * (1 - u)) * (1 - r * (1 - u))) /
        ((1 - r) * (1 - u) * (r * (1 - u)))) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [hx1_pos.ne', hx2_pos.ne']
  have hcoef : 1 - (1 - r) * (1 - u) - r * (1 - u) = u := by ring
  rw [hcoef, ← hmul_log]
  ring

lemma continuous_hNat : Continuous hNat := by
  unfold hNat
  have h1 : Continuous (fun x : ℝ => -x * Real.log x) := by
    have := Real.continuous_mul_log.fun_neg
    simpa [neg_mul] using this
  have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact h1.sub h2

/-- Lemma 6 (integral): `∫_0^∞ F_r'(s) ds = h(r)`. -/
lemma integral_Fr_deriv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ s in Set.Ioi (0 : ℝ),
      r * (1 - r) * psi ((1 - r) * (1 - Real.exp (-s))) (r * (1 - Real.exp (-s))) = hNat r := by
  have hFr_cont : Continuous (Fr r) := by
    unfold Fr
    have h1 : Continuous (fun s : ℝ => r * (1 - Real.exp (-s))) :=
      continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg))
    have h2 : Continuous (fun s : ℝ => (1 - r) * (1 - Real.exp (-s))) :=
      continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg))
    exact (continuous_const.mul (continuous_hNat.comp h1)).add
      (continuous_const.mul (continuous_hNat.comp h2))
  have hFr0 : Fr r 0 = 0 := by simp [Fr, hNat_zero]
  have htendInf : Tendsto (Fr r) atTop (𝓝 (hNat r)) := by
    have hexp : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h1 : Tendsto (fun s : ℝ => r * (1 - Real.exp (-s))) atTop (𝓝 r) := by
      have := (tendsto_const_nhds (x := (1 : ℝ)).sub hexp).const_mul r
      simpa using this
    have h2 : Tendsto (fun s : ℝ => (1 - r) * (1 - Real.exp (-s))) atTop (𝓝 (1 - r)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ)).sub hexp).const_mul (1 - r)
      simpa using this
    have hsum : Tendsto (Fr r) atTop (𝓝 ((1 - r) * hNat r + r * hNat (1 - r))) :=
      ((continuous_hNat.tendsto r).comp h1 |>.const_mul (1 - r)).add
        ((continuous_hNat.tendsto (1 - r)).comp h2 |>.const_mul r)
    have heq : (1 - r) * hNat r + r * hNat (1 - r) = hNat r := by
      rw [hNat_symm]; ring
    rwa [heq] at hsum
  have hnonneg : ∀ s ∈ Set.Ioi (0 : ℝ),
      0 ≤ r * (1 - r) * psi ((1 - r) * (1 - Real.exp (-s))) (r * (1 - Real.exp (-s))) := by
    intro s hs
    have hu0 : 0 < Real.exp (-s) := Real.exp_pos (-s)
    have hu1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hs])
    unfold psi
    have hcoef : 1 - (1 - r) * (1 - Real.exp (-s)) - r * (1 - Real.exp (-s)) = Real.exp (-s) := by ring
    rw [hcoef]
    have hgt1 : 1 ≤ ((1 - (1 - r) * (1 - Real.exp (-s))) * (1 - r * (1 - Real.exp (-s)))) /
        ((1 - r) * (1 - Real.exp (-s)) * (r * (1 - Real.exp (-s)))) := by
      rw [one_le_div (by positivity)]
      nlinarith
    have hlog : 0 ≤ Real.log _ := Real.log_nonneg hgt1
    positivity
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg (a := 0)
    hFr_cont.continuousWithinAt (fun s hs => hasDerivAt_Fr hr0 hr1 hs) hnonneg htendInf
  rw [hFr0, sub_zero] at hint
  exact hint

/-! ## Lemma 7 (`lem:app-finite`): Secant Bound, Strict Convexity of `φ`, and Improper Integrals -/

/-- `φ(x) = x log((1 + x)/(1 - x))` on `(-1, 1)`. -/
noncomputable def phi (x : ℝ) : ℝ :=
  x * Real.log ((1 + x) / (1 - x))

/-- Derivative `φ'(x) = log((1 + x)/(1 - x)) + 2x / (1 - x^2)`. -/
noncomputable def phiDeriv (x : ℝ) : ℝ :=
  Real.log ((1 + x) / (1 - x)) + 2 * x / (1 - x ^ 2)

/-- Lemma 7(a): `|e^{-tλ} - e^{-tK}| ≤ |λ - K| min(t, 1/K)` for `λ ≥ 0`, `t > 0`, `K > 0`. -/
lemma lemma_app_finite_a {lam t K : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hK : 0 < K) :
    |Real.exp (-t * lam) - Real.exp (-t * K)| ≤ |lam - K| * min t (1 / K) := by
  rw [mul_min_of_nonneg _ _ (abs_nonneg _)]
  refine le_min ?_ ?_
  · let g : ℝ → ℝ := fun x => Real.exp (-t * x)
    have hderiv : ∀ x : ℝ, HasDerivAt g (-t * Real.exp (-t * x)) x := fun x => by
      have h1 : HasDerivAt (fun y : ℝ => -t * y) (-t) x := by
        simpa using (hasDerivAt_id x).const_mul (-t)
      convert h1.exp using 1; ring
    have hbound : ∀ x ∈ Set.Ici (0 : ℝ), ‖-t * Real.exp (-t * x)‖ ≤ t := fun x hx => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-t * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp hx])
      nlinarith
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun x => -t * Real.exp (-t * x))
      (fun x _ => (hderiv x).hasDerivWithinAt) hbound (convex_Ici 0) hK.le hlam
    simpa [g, Real.norm_eq_abs, mul_comm] using hlip
  · rcases le_total lam K with hle | hge
    · have hnonneg : 0 ≤ Real.exp (-t * lam) - Real.exp (-t * K) := by
        linarith [Real.exp_le_exp.mpr (by nlinarith : -t * K ≤ -t * lam)]
      rw [abs_of_nonneg hnonneg, abs_of_nonpos (by linarith : lam - K ≤ 0), neg_sub]
      have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (-t * x)) := by
        have hcomp : (fun x : ℝ => Real.exp (-t * x)) = Real.exp ∘ (fun x : ℝ => -t * x) := rfl
        rw [hcomp]
        exact convexOn_exp.comp_affineMap (LinearMap.toAffineMap (LinearMap.mulLeft ℝ (-t)))
      have ha : 0 ≤ 1 - lam / K := by
        have : lam / K ≤ 1 := (div_le_one hK).mpr hle
        linarith
      have hb : 0 ≤ lam / K := div_nonneg hlam hK.le
      have hab : (1 - lam / K) + lam / K = 1 := by ring
      have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ K) ha hb hab
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hineq
      have heq : lam / K * K = lam := div_mul_cancel₀ lam hK.ne'
      rw [heq] at hineq
      have h1 : Real.exp (-t * lam) - Real.exp (-t * K) ≤
          (1 - lam / K) * (1 - Real.exp (-t * K)) := by
        linarith
      have h2 : 1 - Real.exp (-t * K) ≤ 1 := by linarith [Real.exp_pos (-t * K)]
      have h3 : (1 - lam / K) * (1 - Real.exp (-t * K)) ≤ (1 - lam / K) * 1 :=
        mul_le_mul_of_nonneg_left h2 ha
      have h4 : 1 - lam / K = (K - lam) * (1 / K) := by field_simp [hK.ne']
      linarith
    · have hnonpos : Real.exp (-t * lam) - Real.exp (-t * K) ≤ 0 := by
        linarith [Real.exp_le_exp.mpr (by nlinarith : -t * lam ≤ -t * K)]
      rw [abs_of_nonpos hnonpos, neg_sub, abs_of_nonneg (by linarith : 0 ≤ lam - K)]
      have h1 : 1 - Real.exp (-t * (lam - K)) ≤ t * (lam - K) := by
        have := Real.add_one_le_exp (-t * (lam - K))
        linarith
      have hfactor : Real.exp (-t * K) - Real.exp (-t * lam) =
          Real.exp (-t * K) * (1 - Real.exp (-t * (lam - K))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      have hte : t * K * Real.exp (-t * K) ≤ 1 := by
        have hpos : 0 < Real.exp (t * K) := Real.exp_pos (t * K)
        have hle1 : t * K ≤ Real.exp (t * K) := by linarith [Real.add_one_le_exp (t * K)]
        calc t * K * Real.exp (-t * K)
            = t * K / Real.exp (t * K) := by
                rw [show -t * K = -(t * K) by ring, Real.exp_neg, div_eq_mul_inv]
          _ ≤ 1 := (div_le_one hpos).mpr hle1
      rw [hfactor]
      calc Real.exp (-t * K) * (1 - Real.exp (-t * (lam - K)))
          ≤ Real.exp (-t * K) * (t * (lam - K)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (t * K * Real.exp (-t * K)) * ((lam - K) * (1 / K)) := by field_simp [hK.ne']
        _ ≤ 1 * ((lam - K) * (1 / K)) :=
            mul_le_mul_of_nonneg_right hte (by positivity)
        _ = (lam - K) * (1 / K) := one_mul _

lemma hasDerivAt_phi {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt phi (phiDeriv x) x := by
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have hq : 0 < (1 + x) / (1 - x) := by positivity
  have hnum : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x) using 1; ring
  have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x) using 1; ring
  have hdiv := hnum.fun_div hden h1m.ne'
  have hlog := hdiv.log hq.ne'
  have hmul : HasDerivAt phi
      (1 * Real.log ((1 + x) / (1 - x)) +
        x * ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x)))) x :=
    (hasDerivAt_id' x).fun_mul hlog
  convert hmul using 1
  unfold phiDeriv
  field_simp [h1p.ne', h1m.ne', show (1 : ℝ) - x ^ 2 ≠ 0 by nlinarith]
  ring

lemma hasDerivAt_phiDeriv {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt phiDeriv (4 / (1 - x ^ 2) ^ 2) x := by
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have hq : 0 < (1 + x) / (1 - x) := by positivity
  have hsq : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith
  have hnum : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x) using 1; ring
  have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x) using 1; ring
  have hlog := (hnum.fun_div hden h1m.ne').log hq.ne'
  have h2x : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    convert (hasDerivAt_id' x).const_mul 2 using 1; ring
  have h1x2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert (hasDerivAt_const x (1 : ℝ)).fun_sub hpow using 1; ring
  have hfrac := h2x.fun_div h1x2 hsq
  have hsum : HasDerivAt phiDeriv
      (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x))) +
        ((2 * (1 - x ^ 2) - 2 * x * -(2 * x)) / (1 - x ^ 2) ^ 2)) x :=
    hlog.fun_add hfrac
  convert hsum using 1
  field_simp [h1p.ne', h1m.ne', hsq]
  ring

/-- Lemma 7(b), part 1: `φ` is strictly convex on `(-1, 1)`. -/
lemma strictConvexOn_phi : StrictConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) phi := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioo (-1 : ℝ) 1)
  · intro x hx
    exact (hasDerivAt_phi hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    have h1 : deriv phi =ᶠ[𝓝 x] phiDeriv := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx] with y hy
      exact (hasDerivAt_phi hy).deriv
    have h2 : deriv (deriv phi) x = deriv phiDeriv x := h1.deriv_eq
    change 0 < deriv (deriv phi) x
    rw [h2, (hasDerivAt_phiDeriv hx).deriv]
    have hsq : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    positivity

/-- Supporting tangent inequality for `φ` on `(-1, 1)`. -/
lemma phi_ge_tangent {x u : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    phi u + phiDeriv u * (x - u) ≤ phi x := by
  have hmono : StrictMonoOn phiDeriv (Set.Ioo (-1 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1)
    · intro y hy; exact (hasDerivAt_phiDeriv hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioo] at hy
      rw [(hasDerivAt_phiDeriv hy).deriv]
      have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      positivity
  rcases lt_trichotomy x u with hlt | rfl | hgt
  · have hcont : ContinuousOn phi (Set.Icc x u) := fun y hy =>
      (hasDerivAt_phi ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 hu.2⟩).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ phi (Set.Ioo x u) := fun y hy =>
      (hasDerivAt_phi ⟨lt_trans hx.1 hy.1, lt_trans hy.2 hu.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hEq⟩ := exists_deriv_eq_slope phi hlt hcont hdiff
    have hc_mem : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_trans hx.1 hc.1, lt_trans hc.2 hu.2⟩
    have hcd : phiDeriv c < phiDeriv u := hmono hc_mem hu hc.2
    rw [(hasDerivAt_phi hc_mem).deriv] at hEq
    have hsub : phi u - phi x = phiDeriv c * (u - x) := by
      rw [hEq, div_mul_cancel₀ _ (by linarith)]
    nlinarith
  · linarith
  · have hcont : ContinuousOn phi (Set.Icc u x) := fun y hy =>
      (hasDerivAt_phi ⟨lt_of_lt_of_le hu.1 hy.1, lt_of_le_of_lt hy.2 hx.2⟩).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ phi (Set.Ioo u x) := fun y hy =>
      (hasDerivAt_phi ⟨lt_trans hu.1 hy.1, lt_trans hy.2 hx.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hEq⟩ := exists_deriv_eq_slope phi hgt hcont hdiff
    have hc_mem : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_trans hu.1 hc.1, lt_trans hc.2 hx.2⟩
    have hcd : phiDeriv u < phiDeriv c := hmono hu hc_mem hc.1
    rw [(hasDerivAt_phi hc_mem).deriv] at hEq
    have hsub : phi x - phi u = phiDeriv c * (x - u) := by
      rw [hEq, div_mul_cancel₀ _ (by linarith)]
    nlinarith

/-- Elementary inequality: for `u ∈ [0, 1)`, `log((1 + u)/(1 - u)) ≤ 2u / (1 - u^2)`. -/
lemma log_one_add_div_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u / (1 - u ^ 2) := by
  let f : ℝ → ℝ := fun x => 2 * x / (1 - x ^ 2) - Real.log ((1 + x) / (1 - x))
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt f (4 * x ^ 2 / (1 - x ^ 2) ^ 2) x := fun x hx => by
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith [hx.2]
    have hq : 0 < (1 + x) / (1 - x) := by positivity
    have hsq : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith
    have h2x : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      convert (hasDerivAt_id' x).const_mul 2 using 1; ring
    have h1x2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
      have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      convert (hasDerivAt_const x (1 : ℝ)).fun_sub hpow using 1; ring
    have hnum : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      convert (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x) using 1; ring
    have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x) using 1; ring
    have hlog := (hnum.fun_div hden h1m.ne').log hq.ne'
    have hdiff := (h2x.fun_div h1x2 hsq).fun_sub hlog
    convert hdiff using 1
    field_simp [h1p.ne', h1m.ne', hsq]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · intro x hx
      exact (hderiv x ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hu1⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨by linarith [hx.1], lt_trans hx.2 hu1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨by linarith [hx.1], lt_trans hx.2 hu1⟩).deriv]
      positivity
  have hge : 0 ≤ f u := by
    rw [← hf0]
    exact hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  dsimp [f] at hge
  linarith

/-- Lemma 7(b), part 2 (`eq:phiprime-ub`): for `t > 0`,
`0 < φ'(e^{-2t}) = log(coth t) + 1/sinh(2t) ≤ 2/sinh(2t)`. -/
lemma lemma_app_finite_b {t : ℝ} (ht : 0 < t) :
    0 < phiDeriv (Real.exp (-2 * t)) ∧
    phiDeriv (Real.exp (-2 * t)) =
      Real.log (Real.cosh t / Real.sinh t) + 1 / Real.sinh (2 * t) ∧
    phiDeriv (Real.exp (-2 * t)) ≤ 2 / Real.sinh (2 * t) := by
  set u := Real.exp (-2 * t)
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfrac1 : (1 + u) / (1 - u) = Real.cosh t / Real.sinh t := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have h1 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have h2 : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    have h3 : u = (Real.exp t)⁻¹ * (Real.exp t)⁻¹ := by
      dsimp [u]
      rw [show -2 * t = -t + -t by ring, Real.exp_add, Real.exp_neg]
    have hgt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have hinv_lt : (Real.exp t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hsub_ne : Real.exp t - (Real.exp t)⁻¹ ≠ 0 := by linarith
    have h1mu : 1 - (Real.exp t)⁻¹ * (Real.exp t)⁻¹ ≠ 0 := by nlinarith [inv_pos.mpr (Real.exp_pos t)]
    rw [h2, h3]
    field_simp [h1, hsub_ne, h1mu]
  have hfrac2 : 2 * u / (1 - u ^ 2) = 1 / Real.sinh (2 * t) := by
    rw [Real.sinh_eq, Real.exp_neg]
    have h1 : Real.exp (2 * t) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : u = (Real.exp (2 * t))⁻¹ := by
      dsimp [u]; rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
    have hgt : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
    have hinv_lt : (Real.exp (2 * t))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hsub_ne : Real.exp (2 * t) - (Real.exp (2 * t))⁻¹ ≠ 0 := by linarith
    have h1mu2 : 1 - (Real.exp (2 * t))⁻¹ ^ 2 ≠ 0 := by nlinarith [inv_pos.mpr (Real.exp_pos (2 * t))]
    rw [h2]
    field_simp [h1, hsub_ne, h1mu2]
  have hEq : phiDeriv u = Real.log (Real.cosh t / Real.sinh t) + 1 / Real.sinh (2 * t) := by
    unfold phiDeriv
    rw [hfrac1, hfrac2]
  have hlog_pos : 0 < Real.log ((1 + u) / (1 - u)) := by
    apply Real.log_pos
    rw [one_lt_div (by linarith)]
    linarith
  have hpos : 0 < phiDeriv u := by
    unfold phiDeriv
    have h2 : 0 < 2 * u / (1 - u ^ 2) := div_pos (by linarith) (by nlinarith)
    linarith
  have hle : phiDeriv u ≤ 2 / Real.sinh (2 * t) := by
    have h1 := log_one_add_div_one_sub_le hu0.le hu1
    unfold phiDeriv
    have h2 : 2 / Real.sinh (2 * t) = 2 * (1 / Real.sinh (2 * t)) := by ring
    rw [h2, ← hfrac2]
    linarith
  exact ⟨hpos, hEq, hle⟩

/-- Explicit antiderivative of `φ(e^{-2t})`. -/
noncomputable def Gphi (t : ℝ) : ℝ :=
  -(1 / 2) * ((1 + Real.exp (-2 * t)) * Real.log (1 + Real.exp (-2 * t)) +
    (1 - Real.exp (-2 * t)) * Real.log (1 - Real.exp (-2 * t)))

lemma hasDerivAt_Gphi {t : ℝ} (ht : 0 < t) :
    HasDerivAt Gphi (phi (Real.exp (-2 * t))) t := by
  set u := Real.exp (-2 * t)
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1p : 0 < 1 + u := by linarith
  have h1m : 0 < 1 - u := by linarith
  have hu_deriv : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * u) t := by
    have hlin : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2)
    convert hlin.exp using 1; ring
  have ha : HasDerivAt (fun s : ℝ => 1 + Real.exp (-2 * s)) (-2 * u) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_add hu_deriv using 1; ring
  have hterm1 : HasDerivAt (fun s : ℝ => (1 + Real.exp (-2 * s)) * Real.log (1 + Real.exp (-2 * s)))
      ((-2 * u) * Real.log (1 + u) + (1 + u) * ((-2 * u) / (1 + u))) t :=
    ha.fun_mul (ha.log h1p.ne')
  have hb : HasDerivAt (fun s : ℝ => 1 - Real.exp (-2 * s)) (2 * u) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub hu_deriv using 1; ring
  have hterm2 : HasDerivAt (fun s : ℝ => (1 - Real.exp (-2 * s)) * Real.log (1 - Real.exp (-2 * s)))
      ((2 * u) * Real.log (1 - u) + (1 - u) * ((2 * u) / (1 - u))) t :=
    hb.fun_mul (hb.log h1m.ne')
  have hsum : HasDerivAt Gphi
      (-(1 / 2) * (((-2 * u) * Real.log (1 + u) + (1 + u) * ((-2 * u) / (1 + u))) +
        ((2 * u) * Real.log (1 - u) + (1 - u) * ((2 * u) / (1 - u))))) t :=
    (hterm1.fun_add hterm2).const_mul (-(1 / 2 : ℝ))
  convert hsum using 1
  unfold phi
  rw [Real.log_div h1p.ne' h1m.ne']
  field_simp [h1p.ne', h1m.ne']
  ring

lemma continuous_Gphi : Continuous Gphi := by
  unfold Gphi
  have hu : Continuous (fun t : ℝ => Real.exp (-2 * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have h1 : Continuous (fun t : ℝ => (1 + Real.exp (-2 * t)) * Real.log (1 + Real.exp (-2 * t))) :=
    Real.continuous_mul_log.comp (continuous_const.add hu)
  have h2 : Continuous (fun t : ℝ => (1 - Real.exp (-2 * t)) * Real.log (1 - Real.exp (-2 * t))) :=
    Real.continuous_mul_log.comp (continuous_const.sub hu)
  exact continuous_const.mul (h1.add h2)

lemma Gphi_zero : Gphi 0 = -Real.log 2 := by
  unfold Gphi
  norm_num
  ring

lemma tendsto_Gphi_atTop : Tendsto Gphi atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ => -2 * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    exact Real.tendsto_exp_atBot.comp hneg
  have h1 : Tendsto (fun t : ℝ => (1 + Real.exp (-2 * t)) * Real.log (1 + Real.exp (-2 * t)))
      atTop (𝓝 ((1 + 0) * Real.log (1 + 0))) :=
    (Real.continuous_mul_log.tendsto (1 + 0)).comp (tendsto_const_nhds.add hu)
  have h2 : Tendsto (fun t : ℝ => (1 - Real.exp (-2 * t)) * Real.log (1 - Real.exp (-2 * t)))
      atTop (𝓝 ((1 - 0) * Real.log (1 - 0))) :=
    (Real.continuous_mul_log.tendsto (1 - 0)).comp (tendsto_const_nhds.sub hu)
  have h3 := (h1.add h2).const_mul (-(1 / 2 : ℝ))
  have h0 : -(1 / 2 : ℝ) * ((1 + 0) * Real.log (1 + 0) + (1 - 0) * Real.log (1 - 0)) = 0 := by simp
  rw [h0] at h3
  exact h3

/-- Lemma 7(c), part 1: `∫_0^∞ φ(e^{-2t}) dt = log 2`. -/
lemma integral_phi_exp :
    ∫ t in Set.Ioi (0 : ℝ), phi (Real.exp (-2 * t)) = Real.log 2 := by
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ phi (Real.exp (-2 * t)) := by
    intro t ht
    have hu0 : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hu1 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])
    unfold phi
    have hgt1 : 1 ≤ (1 + Real.exp (-2 * t)) / (1 - Real.exp (-2 * t)) := by
      rw [one_le_div (by linarith)]; linarith
    exact mul_nonneg hu0.le (Real.log_nonneg hgt1)
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg (a := 0)
    continuous_Gphi.continuousWithinAt (fun t ht => hasDerivAt_Gphi ht) hnonneg tendsto_Gphi_atTop
  rw [Gphi_zero] at hint
  linarith

/-- Lemma 7(c), part 2: `∫_0^∞ t e^{-2t} φ'(e^{-2t}) dt = (log 2)/2`. -/
lemma integral_t_exp_phiDeriv :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-2 * t) * phiDeriv (Real.exp (-2 * t)) =
      Real.log 2 / 2 := by
  let H : ℝ → ℝ := fun t => -(1 / 2) * (t * phi (Real.exp (-2 * t))) + (1 / 2) * Gphi t
  have hH_zero : H 0 = -(Real.log 2 / 2) := by
    dsimp [H]; rw [Gphi_zero]; ring
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt H (t * Real.exp (-2 * t) * phiDeriv (Real.exp (-2 * t))) t := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    set u := Real.exp (-2 * t)
    have hu_mem : u ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [Real.exp_pos (-2 * t)], Real.exp_lt_one_iff.mpr (by linarith)⟩
    have hu_deriv : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * u) t := by
      have hlin : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2)
      convert hlin.exp using 1; ring
    have hphi_u : HasDerivAt (fun s : ℝ => phi (Real.exp (-2 * s))) (phiDeriv u * (-2 * u)) t := by
      change HasDerivAt (phi ∘ fun s : ℝ => Real.exp (-2 * s)) (phiDeriv u * (-2 * u)) t
      exact (hasDerivAt_phi hu_mem).comp t hu_deriv
    have htphi : HasDerivAt (fun s : ℝ => s * phi (Real.exp (-2 * s)))
        (1 * phi u + t * (phiDeriv u * (-2 * u))) t :=
      (hasDerivAt_id' t).fun_mul hphi_u
    have hH := (htphi.const_mul (-(1 / 2 : ℝ))).fun_add ((hasDerivAt_Gphi ht0).const_mul (1 / 2 : ℝ))
    convert hH using 1
    ring
  have htphi_zero : Tendsto (fun t : ℝ => t * phi (Real.exp (-2 * t))) (𝓝[≥] 0) (𝓝 0) := by
    have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≥] 0) (𝓝 0) := tendsto_const_nhds
    have hhi : Tendsto (fun t : ℝ => t * Real.log 2 - t * Real.log t) (𝓝[≥] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t * Real.log 2) (𝓝[≥] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => t * Real.log 2) := continuous_id.mul continuous_const
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
      have h2 : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[≥] 0) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
      simpa using h1.sub h2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hhi
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht0
      · simp
      · have hu0 : 0 < Real.exp (-2 * t) := Real.exp_pos _
        have hu1 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        unfold phi
        have hgt1 : 1 ≤ (1 + Real.exp (-2 * t)) / (1 - Real.exp (-2 * t)) := by
          rw [one_le_div (by linarith)]; linarith
        exact mul_nonneg ht0.le (mul_nonneg hu0.le (Real.log_nonneg hgt1))
    · filter_upwards [Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp
      · have ht1 : t < 1 / 2 := ht.2
        have hu0 : 0 < Real.exp (-2 * t) := Real.exp_pos _
        have hu1 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have h1mu : t ≤ 1 - Real.exp (-2 * t) := by
          have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
          have hinv : Real.exp (-2 * t) ≤ 1 / (1 + 2 * t) := by
            rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, one_div]
            exact inv_anti₀ (by linarith) hexp
          have hfrac : 1 / (1 + 2 * t) ≤ 1 - t := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith
        have hquot : (1 + Real.exp (-2 * t)) / (1 - Real.exp (-2 * t)) ≤ 2 / t := by
          calc (1 + Real.exp (-2 * t)) / (1 - Real.exp (-2 * t))
              ≤ 2 / (1 - Real.exp (-2 * t)) := div_le_div_of_nonneg_right (by linarith) (by linarith)
            _ ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) ht0 h1mu
        have hlog : Real.log ((1 + Real.exp (-2 * t)) / (1 - Real.exp (-2 * t))) ≤ Real.log (2 / t) :=
          Real.log_le_log (by positivity) hquot
        have hlog2 : Real.log (2 / t) = Real.log 2 - Real.log t := Real.log_div (by norm_num) ht0.ne'
        unfold phi
        have hle1 : Real.exp (-2 * t) * Real.log ((1 + Real.exp (-2 * t)) / (1 - Real.exp (-2 * t))) ≤
            1 * (Real.log 2 - Real.log t) := by
          have hln_nn : 0 ≤ Real.log ((1 + Real.exp (-2 * t)) / (1 - Real.exp (-2 * t))) :=
            Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
          rw [← hlog2]
          calc Real.exp (-2 * t) * Real.log _ ≤ 1 * Real.log _ :=
                mul_le_mul_of_nonneg_right hu1.le hln_nn
            _ ≤ 1 * Real.log (2 / t) := mul_le_mul_of_nonneg_left hlog zero_le_one
        nlinarith
  have hH_cont0 : ContinuousWithinAt H (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, hH_zero]
    have hG0 : Tendsto Gphi (𝓝[≥] 0) (𝓝 (-Real.log 2)) := by
      rw [← Gphi_zero]
      exact continuous_Gphi.continuousWithinAt
    have h1 := (htphi_zero.const_mul (-(1 / 2 : ℝ))).add (hG0.const_mul (1 / 2 : ℝ))
    convert h1 using 1
    ring
  have htphi_atTop : Tendsto (fun t : ℝ => t * phi (Real.exp (-2 * t))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hhi : Tendsto (fun t : ℝ => 4 * (t * Real.exp (-2 * t))) atTop (𝓝 0) := by
      have hte : Tendsto (fun t : ℝ => (2 * t) * Real.exp (-(2 * t))) atTop (𝓝 0) := by
        have hbase : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        exact hbase.comp (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
      have h2 := hte.const_mul (2 : ℝ)
      have heq : (fun t : ℝ => 2 * (2 * t * Real.exp (-(2 * t)))) =
          fun t : ℝ => 4 * (t * Real.exp (-2 * t)) := by
        ext t; rw [show -(2 * t) = -2 * t by ring]; ring
      rw [heq] at h2
      simpa using h2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hhi
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hu0 : 0 < Real.exp (-2 * t) := Real.exp_pos _
      have hu1 : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      unfold phi
      exact mul_nonneg (by linarith) (mul_nonneg hu0.le
        (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      set u := Real.exp (-2 * t)
      have hu0 : 0 < u := Real.exp_pos _
      have hu_half : u ≤ 1 / 2 := by
        have hexp : 2 ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
        rw [show u = (Real.exp (2 * t))⁻¹ by dsimp [u]; rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]]
        rw [one_div]
        exact inv_anti₀ (by norm_num) hexp
      have hlog : Real.log ((1 + u) / (1 - u)) ≤ 4 := by
        have h1mu : 0 < 1 - u := by linarith
        have h1 : (1 + u) / (1 - u) ≤ 3 := by
          rw [div_le_iff₀ h1mu]; linarith
        calc Real.log ((1 + u) / (1 - u)) ≤ (1 + u) / (1 - u) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos (by linarith) h1mu)
          _ ≤ 4 := by linarith
      unfold phi
      have htu : 0 ≤ t * u := by positivity
      calc t * (u * Real.log ((1 + u) / (1 - u)))
          = (t * u) * Real.log ((1 + u) / (1 - u)) := by ring
        _ ≤ (t * u) * 4 := mul_le_mul_of_nonneg_left hlog htu
        _ = 4 * (t * u) := by ring
  have hHInf : Tendsto H atTop (𝓝 0) := by
    have h1 := (htphi_atTop.const_mul (-(1 / 2 : ℝ))).add (tendsto_Gphi_atTop.const_mul (1 / 2 : ℝ))
    simpa [H] using h1
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ t * Real.exp (-2 * t) * phiDeriv (Real.exp (-2 * t)) := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    exact mul_nonneg (mul_nonneg ht0.le (Real.exp_pos _).le) (lemma_app_finite_b ht0).1.le
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hH_cont0 hderiv hnonneg hHInf
  rw [hH_zero] at hint
  linarith

/-- Helper: `log(tanh t)` has derivative `2 / sinh(2t)` on `(0, ∞)` and tends to `0` at `∞`. -/
lemma hasDerivAt_log_tanh {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Real.log (Real.sinh s / Real.cosh s)) (2 / Real.sinh (2 * t)) t := by
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hdiv := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) hc.ne'
  have hlog := hdiv.log (by positivity)
  convert hlog using 1
  rw [Real.sinh_two_mul]
  have hid : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  field_simp [hs.ne', hc.ne']
  nlinarith

lemma tendsto_log_tanh_atTop :
    Tendsto (fun t : ℝ => Real.log (Real.sinh t / Real.cosh t)) atTop (𝓝 0) := by
  have hrat : Tendsto (fun t : ℝ => Real.sinh t / Real.cosh t) atTop (𝓝 1) := by
    have hrew : ∀ t : ℝ, Real.sinh t / Real.cosh t =
        (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)) := by
      intro t
      rw [Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      have h2 : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
      have h3 : Real.exp (-2 * t) = (Real.exp t)⁻¹ * (Real.exp t)⁻¹ := by
        rw [show -2 * t = -t + -t by ring, Real.exp_add, Real.exp_neg]
      have hadd : Real.exp t + (Real.exp t)⁻¹ ≠ 0 := by positivity
      have hadd2 : 1 + (Real.exp t)⁻¹ * (Real.exp t)⁻¹ ≠ 0 := by positivity
      rw [h2, h3]
      field_simp [h1, hadd, hadd2]
    have hu : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
    have hlim : Tendsto (fun t : ℝ => (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)))
        atTop (𝓝 ((1 - 0) / (1 + 0))) :=
      (tendsto_const_nhds.sub hu).div (tendsto_const_nhds.add hu) (by norm_num)
    simpa [hrew] using hlim
  have hlog : Tendsto (fun t : ℝ => Real.log (Real.sinh t / Real.cosh t)) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
  simpa using hlog

/-- Exact improper integral `∫_a^∞ 2 / sinh(2t) dt = log(coth a)` for `a > 0`. -/
lemma integral_two_div_sinh {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => 2 / Real.sinh (2 * t)) (Set.Ioi a) ∧
    ∫ t in Set.Ioi a, 2 / Real.sinh (2 * t) = Real.log (Real.cosh a / Real.sinh a) := by
  have hderiv : ∀ t ∈ Set.Ioi a,
      HasDerivAt (fun s : ℝ => Real.log (Real.sinh s / Real.cosh s)) (2 / Real.sinh (2 * t)) t :=
    fun t ht => hasDerivAt_log_tanh (lt_trans ha (Set.mem_Ioi.mp ht))
  have hnonneg : ∀ t ∈ Set.Ioi a, 0 ≤ 2 / Real.sinh (2 * t) := fun t ht => by
    have : 0 < Real.sinh (2 * t) := Real.sinh_pos_iff.mpr (by linarith [lt_trans ha (Set.mem_Ioi.mp ht)])
    positivity
  have hcont : ContinuousWithinAt (fun s : ℝ => Real.log (Real.sinh s / Real.cosh s)) (Set.Ici a) a :=
    (hasDerivAt_log_tanh ha).continuousAt.continuousWithinAt
  have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg tendsto_log_tanh_atTop
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg tendsto_log_tanh_atTop
  have hEq : Real.log (Real.sinh a / Real.cosh a) = -Real.log (Real.cosh a / Real.sinh a) := by
    rw [← Real.log_inv, inv_div]
  rw [hEq] at hval
  exact ⟨hint, by linarith⟩

/-- Elementary bound: `coth(1/K) ≤ 2K` for `K ≥ 1`. -/
lemma coth_inv_le_two_mul {K : ℝ} (hK : 1 ≤ K) :
    Real.cosh (1 / K) / Real.sinh (1 / K) ≤ 2 * K := by
  have hKpos : 0 < K := by linarith
  have hx : 0 < 1 / K := by positivity
  have hrew : Real.cosh (1 / K) / Real.sinh (1 / K) = 1 + 2 / (Real.exp (2 / K) - 1) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have h1 : Real.exp (1 / K) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : Real.exp (-(1 / K)) = (Real.exp (1 / K))⁻¹ := Real.exp_neg _
    have h3 : Real.exp (2 / K) = Real.exp (1 / K) * Real.exp (1 / K) := by
      rw [← Real.exp_add]; congr 1; ring
    have hgt1 : 1 < Real.exp (1 / K) := Real.one_lt_exp_iff.mpr hx
    have hsub1 : Real.exp (1 / K) - (Real.exp (1 / K))⁻¹ ≠ 0 := by
      have : (Real.exp (1 / K))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
      linarith
    have hsub2 : Real.exp (1 / K) * Real.exp (1 / K) - 1 ≠ 0 := by nlinarith
    rw [h2, h3]
    set E := Real.exp (1 / K)
    have hsub2' : E ^ 2 - 1 ≠ 0 := by nlinarith
    have hEq : (E + E⁻¹) / 2 / ((E - E⁻¹) / 2) = (E ^ 2 + 1) / (E ^ 2 - 1) := by
      field_simp [h1, hsub1, hsub2']
    rw [hEq]
    have hEq2 : 1 + 2 / (E * E - 1) = (E ^ 2 + 1) / (E ^ 2 - 1) := by
      field_simp [hsub2, hsub2']; ring
    rw [hEq2]
  rw [hrew]
  have hexp : 2 / K ≤ Real.exp (2 / K) - 1 := by linarith [Real.add_one_le_exp (2 / K)]
  have hdiv : 2 / (Real.exp (2 / K) - 1) ≤ 2 / (2 / K) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hexp
  have hsimp : 2 / (2 / K) = K := by field_simp [hKpos.ne']
  linarith

/-- Elementary threshold: `(1 + log(2K)) / K < (log 2) / 2` for every integer `K ≥ 16`. -/
lemma one_add_log_two_mul_div_lt {K : ℕ} (hK : 16 ≤ K) :
    (1 + Real.log (2 * (K : ℝ))) / (K : ℝ) < Real.log 2 / 2 := by
  have hKR : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  let f : ℝ → ℝ := fun x => (1 + Real.log (2 * x)) / x
  have hderiv_f : ∀ x : ℝ, 0 < x → HasDerivAt f (-Real.log (2 * x) / x ^ 2) x := fun x hx0 => by
    have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      convert (hasDerivAt_id' x).const_mul 2 using 1; ring
    have hnum : HasDerivAt (fun y : ℝ => 1 + Real.log (2 * y)) (2 / (2 * x)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).fun_add (h2.log (by positivity)) using 1; ring
    have hd : HasDerivAt f ((2 / (2 * x) * x - (1 + Real.log (2 * x)) * 1) / x ^ 2) x :=
      hnum.fun_div (hasDerivAt_id' x) hx0.ne'
    convert hd using 1
    field_simp [hx0.ne']
    ring
  have hf_anti : AntitoneOn f (Set.Ici (1 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · intro x hx
      exact (hderiv_f x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv_f x (by linarith [Set.mem_Ioi.mp hx])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      rw [(hderiv_f x hx0).deriv]
      have hlog_pos : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith [Set.mem_Ioi.mp hx])
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)
  have hle16 : f (K : ℝ) ≤ f 16 :=
    hf_anti (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hKR
  have hf16 : f 16 < Real.log 2 / 2 := by
    dsimp [f]
    have hlog32 : Real.log (2 * (16 : ℝ)) = 5 * Real.log 2 := by
      have : (2 * (16 : ℝ)) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [hlog32]
    have he : (1 : ℝ) < 3 * Real.log 2 := by
      have h8 : Real.exp 1 < 8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hlog8 : 1 < Real.log 8 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) h8
      have h8pow : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [this, Real.log_pow]; norm_num
      linarith
    linarith
  exact lt_of_le_of_lt hle16 hf16

/-- Elementary inequality `x ≤ sinh x` for `x ≥ 0`. -/
lemma le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun y : ℝ => Real.sinh y - y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro y _
      exact ((Real.hasDerivAt_sinh y).fun_sub (hasDerivAt_id' y)).differentiableAt.differentiableWithinAt
    · intro y _
      rw [((Real.hasDerivAt_sinh y).fun_sub (hasDerivAt_id' y)).deriv]
      linarith [Real.one_le_cosh y]
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only at h
  rw [Real.sinh_zero, sub_zero] at h
  linarith

/-- Lemma 7(d) (`eq:min-integral`): For every integer `K ≥ 16`,
`∫_0^∞ min(t, 1/K) φ'(e^{-2t}) dt ≤ (1 + log(coth(1/K)))/K ≤ (1 + log(2K))/K < (log 2)/2`. -/
lemma lemma_app_finite_d {K : ℕ} (hK : 16 ≤ K) :
    IntegrableOn (fun t : ℝ => min t (1 / (K : ℝ)) * phiDeriv (Real.exp (-2 * t))) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), min t (1 / (K : ℝ)) * phiDeriv (Real.exp (-2 * t))) ≤
      (1 + Real.log (Real.cosh (1 / (K : ℝ)) / Real.sinh (1 / (K : ℝ)))) / (K : ℝ) ∧
    (1 + Real.log (Real.cosh (1 / (K : ℝ)) / Real.sinh (1 / (K : ℝ)))) / (K : ℝ) ≤
      (1 + Real.log (2 * (K : ℝ))) / (K : ℝ) ∧
    (1 + Real.log (2 * (K : ℝ))) / (K : ℝ) < Real.log 2 / 2 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  set a : ℝ := 1 / (K : ℝ)
  have ha : 0 < a := by positivity
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := (Set.Ioc_union_Ioi_eq_Ioi ha.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioi a) := Set.Ioc_disjoint_Ioi_same
  let g : ℝ → ℝ := fun t => min t a * phiDeriv (Real.exp (-2 * t))
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    have h1 : Continuous (fun s : ℝ => min s a) := continuous_id.min continuous_const
    have h2 : ContinuousOn (fun s : ℝ => phiDeriv (Real.exp (-2 * s))) (Set.Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hu_mem : Real.exp (-2 * t) ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [Real.exp_pos (-2 * t)], Real.exp_lt_one_iff.mpr (by linarith)⟩
      have hexp : ContinuousAt (fun s : ℝ => Real.exp (-2 * s)) t :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      exact (ContinuousAt.comp (g := phiDeriv) (f := fun s : ℝ => Real.exp (-2 * s))
        (hasDerivAt_phiDeriv hu_mem).continuousAt hexp).continuousWithinAt
    exact h1.continuousOn.mul h2
  have hg_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := fun t ht =>
    mul_nonneg (le_min (Set.mem_Ioi.mp ht).le ha.le) (lemma_app_finite_b ht).1.le
  have hbound_left : ∀ t ∈ Set.Ioc (0 : ℝ) a, g t ≤ 1 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hmin : min t a = t := min_eq_left ht.2
    have hphi := (lemma_app_finite_b ht0).2.2
    have hsinh : 2 * t ≤ Real.sinh (2 * t) := le_sinh_of_nonneg (by linarith)
    have hdiv : 2 / Real.sinh (2 * t) ≤ 2 / (2 * t) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hsinh
    calc g t = t * phiDeriv (Real.exp (-2 * t)) := by dsimp [g]; rw [hmin]
      _ ≤ t * (2 / Real.sinh (2 * t)) := mul_le_mul_of_nonneg_left hphi ht0.le
      _ ≤ t * (2 / (2 * t)) := mul_le_mul_of_nonneg_left hdiv ht0.le
      _ = 1 := by field_simp [ht0.ne']
  have hbound_right : ∀ t ∈ Set.Ioi a, g t ≤ a * (2 / Real.sinh (2 * t)) := by
    intro t ht
    have hta : a < t := Set.mem_Ioi.mp ht
    have ht0 : 0 < t := lt_trans ha hta
    have hmin : min t a = a := min_eq_right hta.le
    dsimp [g]; rw [hmin]
    exact mul_le_mul_of_nonneg_left (lemma_app_finite_b ht0).2.2 ha.le
  have hint_left : IntegrableOn g (Set.Ioc 0 a) := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      (hg_cont.mono Set.Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (hg_nonneg t ht.1)]
    exact hbound_left t ht
  obtain ⟨hint_sinh, hval_sinh⟩ := integral_two_div_sinh ha
  have hint_right : IntegrableOn g (Set.Ioi a) := by
    refine Integrable.mono' (hint_sinh.const_mul a)
      (hg_cont.mono (Set.Ioi_subset_Ioi ha.le) |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hg_nonneg t (lt_trans ha ht))]
    exact hbound_right t ht
  have hint_all : IntegrableOn g (Set.Ioi 0) := by
    rw [hsplit]
    exact hint_left.union hint_right
  have hint_le : ∫ t in Set.Ioi (0 : ℝ), g t ≤
      (1 + Real.log (Real.cosh a / Real.sinh a)) / (K : ℝ) := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_left hint_right]
    have hI1 : ∫ t in Set.Ioc (0 : ℝ) a, g t ≤ a := by
      calc ∫ t in Set.Ioc (0 : ℝ) a, g t
          ≤ ∫ _ in Set.Ioc (0 : ℝ) a, (1 : ℝ) :=
            setIntegral_mono_on hint_left (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc hbound_left
        _ = a := by simp [Real.volume_Ioc, ha.le]
    have hI2 : ∫ t in Set.Ioi a, g t ≤ a * Real.log (Real.cosh a / Real.sinh a) := by
      calc ∫ t in Set.Ioi a, g t
          ≤ ∫ t in Set.Ioi a, a * (2 / Real.sinh (2 * t)) :=
            setIntegral_mono_on hint_right (hint_sinh.const_mul a) measurableSet_Ioi hbound_right
        _ = a * ∫ t in Set.Ioi a, 2 / Real.sinh (2 * t) := integral_const_mul _ _
        _ = a * Real.log (Real.cosh a / Real.sinh a) := by rw [hval_sinh]
    have hsum : a + a * Real.log (Real.cosh a / Real.sinh a) =
        (1 + Real.log (Real.cosh a / Real.sinh a)) / (K : ℝ) := by
      dsimp [a]; ring
    linarith
  have hlog_le : (1 + Real.log (Real.cosh a / Real.sinh a)) / (K : ℝ) ≤
      (1 + Real.log (2 * (K : ℝ))) / (K : ℝ) := by
    apply div_le_div_of_nonneg_right _ hKpos.le
    have hpos : 0 < Real.cosh a / Real.sinh a :=
      div_pos (Real.cosh_pos a) (Real.sinh_pos_iff.mpr ha)
    linarith [Real.log_le_log hpos (coth_inv_le_two_mul hKge1)]
  exact ⟨hint_all, hint_le, hlog_le, one_add_log_two_mul_div_lt hK⟩

end InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds
