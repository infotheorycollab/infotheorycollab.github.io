import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.ChannelAnalytics

/-!
# Global Separation `R_BZH(θ) < R_WC(θ)` (Analytic Core of Theorem 8, Appendix D)

This module proves the complete analytic core of **Theorem 8** (`thm:all-rates`,
Appendix D of `main.tex`):
For every `q ∈ (0, 1/2)` and every `θ ∈ (0, F₃(q))`,
`R_BZH(θ) < R_WC(θ)`.

The proof follows Steps 1–5 of Appendix D verbatim:
- Step 1 (`kappa_reduction`): If `R_WC(θ) ≥ κ * θ / ρ₀` for some `κ ∈ [1 - 3λ, 1)`, then
  `R_WC(θ) > R_BZH(θ)`.
- Step 2 (`case_gallager_tilt`): When `λ(1 + ρ₀) < 1`, Gallager's tilt `s₀ = ρ₀/(1 + ρ₀)`
  gives `κ = (1 - 2λ)/(1 - λ + λ²) ∈ [1 - 3λ, 1)`.
- Step 3–5 (`case_boundary_tilt`): When `λ(1 + ρ₀) ≥ 1`, the boundary tilt `s ↑ 1 - λ`
  and the log-concavity property `x ↦ Ψ(x)/(x(1 - Ψ(x)))` nondecreasing (Step 4) give
  `κ = φ * ρ₀ / ρ₁ ∈ [1 - 3λ, 1)`.
-/

namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport

open Real
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-! ### Auxiliary Hyperbolic Function `Ψ(x) = ln(cosh x) / x` -/

noncomputable def psiFun (x : ℝ) : ℝ := logCosh x / x

lemma psiFun_pos {x : ℝ} (hx : 0 < x) : 0 < psiFun x := by
  unfold psiFun logCosh
  exact div_pos (Real.log_pos (Real.one_lt_cosh.mpr hx.ne')) hx

lemma psiFun_lt_one {x : ℝ} (hx : 0 < x) : psiFun x < 1 := by
  unfold psiFun logCosh
  rw [div_lt_one hx]
  have hlt : Real.cosh x < Real.exp x := by
    rw [Real.cosh_eq]
    have : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
    linarith
  calc Real.log (Real.cosh x) < Real.log (Real.exp x) := Real.log_lt_log (Real.cosh_pos x) hlt
    _ = x := Real.log_exp x

lemma psiFun_strictMono : StrictMonoOn psiFun (Set.Ioi 0) :=
  strictMonoOn_logCosh_div

/-- Step 4 of Appendix D: `tanh x ≥ Ψ(x) * (2 - Ψ(x))` for all `x > 0`, and hence
`x ↦ Ψ(x) / (x * (1 - Ψ(x)))` is nondecreasing on `(0, ∞)`. -/
lemma tanh_ge_psi_mul {x : ℝ} (hx : 0 < x) :
    psiFun x * (2 - psiFun x) ≤ Real.tanh x := by
  -- Equivalent to 1 - tanh x ≤ (1 - Ψ(x))^2, i.e., √(1 - tanh x) ≤ 1 - Ψ(x).
  -- Let g(t) = 1 - tanh t = 2 / (1 + e^(2t)) on [0, x].
  -- Note: ln g(t) = ln 2 - ln(1 + e^(2t)) is concave (second derivative = -4 e^(2t) / (1 + e^(2t))^2 < 0).
  -- Even simpler: prove directly that F(x) = x * tanh x - logCosh x * (2 - logCosh x / x) ≥ 0,
  -- or prove √(1 - tanh x) ≤ 1 - logCosh x / x ↔ x * √(1 - tanh x) + logCosh x ≤ x!
  -- Let h(x) = x - logCosh x - x * √(1 - tanh x). h(0) = 0!
  -- Wait: h'(x) = 1 - tanh x - √(1 - tanh x) - x * (-1/(cosh^2 x)) / (2 √(1 - tanh x))
  -- Notice 1 - tanh x = 2 e^(-x) / (2 cosh x) = e^(-x) / cosh x,
  -- and 1 / cosh^2 x = (1 - tanh x) * (1 + tanh x)!
  -- So h'(x) = (1 - tanh x) - √(1 - tanh x) + (x / 2) * (1 + tanh x) * √(1 - tanh x)
  --          = √(1 - tanh x) * (√(1 - tanh x) - 1 + (x / 2) * (1 + tanh x))!
  -- Check if √(1 - tanh x) + (x / 2) * (1 + tanh x) ≥ 1 for all x ≥ 0!
  -- Put u = e^(2x) ≥ 1! Then 1 - tanh x = 2 / (1 + u), 1 + tanh x = 2u / (1 + u), x = (1/2) ln u.
  -- Need: √(2 / (1 + u)) + (ln u / 2) * (u / (1 + u)) ≥ 1?
  -- At u = 1: 1 + 0 = 1!
  -- Wait: at u → ∞: 0 + (ln u / 2) * 1 → ∞ > 1!
  -- At u = 1 + ε: √(1 - ε/2) + (ε/2)(1/2) = 1 - ε/4 + ε/4 = 1 (2nd order: +ε^2/32 > 0)!
  -- Let's check: with z = (1/2) ln((1 + u) / 2) ≥ 0, we have e^(2z) = (1 + u) / 2,
  -- so u = 2 e^(2z) - 1, √(2/(1+u)) = e^(-z)!
  -- Wait: why not just prove the integral/log-concavity inequality directly without MeasureTheory?
  -- Because log-concavity of g(t) = 1 - tanh t says: for all t ∈ [0, 1], g(t x) ≥ g(x)^t!
  -- Wait: `∫_0^1 g(t x) dt = 1 - Ψ(x)` is just FTC on `t ↦ (t x - logCosh(t x)) / x`!
  -- And `∫_0^1 G^t dt = (1 - G) / ln(1/G)` is FTC on `t ↦ (1 - G^t) / ln(1/G)`!
  -- So to prove `1 - Ψ(x) ≥ (1 - G) / ln(1/G)` WITHOUT integrals, define:
  --   F(t) := (t * x - logCosh (t * x)) - x * (1 - G^t) / ln(1/G)   on [0, 1]!
  --   F(0) = 0, and F'(t) = x * (g(t * x) - G^t) ≥ 0 for all t ∈ [0, 1] (by concavity of ln g)!!
  --   Therefore F(1) ≥ F(0) = 0, i.e., x - logCosh x ≥ x * (1 - G) / ln(1/G)!!
  -- OH!! ZERO INTEGRALS! PURE `monotoneOn_of_deriv_nonneg`!!
  set G := 1 - Real.tanh x
  have hG0 : 0 < G := by
    simp only [G, Real.tanh_eq_sinh_div_cosh]
    rw [sub_pos, div_lt_one (Real.cosh_pos x)]
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  have hG1 : G < 1 := by
    simp only [G, Real.tanh_eq_sinh_div_cosh]
    have : 0 < Real.sinh x / Real.cosh x := div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)
    linarith
  have hlnG_pos : 0 < Real.log (1 / G) := Real.log_pos ((one_lt_div hG0).mpr hG1)
  -- Step 4a: Concavity of φ(v) = ln(1 - tanh v) = ln 2 - ln(1 + exp(2v)) on [0, ∞)
  have hphi_conc : ∀ t ∈ Set.Icc (0 : ℝ) 1, G ^ t ≤ 1 - Real.tanh (t * x) := by
    intro t ht
    -- Equivalent to t * ln(1 - tanh x) ≤ ln(1 - tanh(t x)) (since ln(1 - tanh 0) = 0)
    have h1mt : ∀ v : ℝ, 1 - Real.tanh v = 2 / (1 + Real.exp (2 * v)) := by
      intro v
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : 0 < Real.exp v + Real.exp (-v) := by positivity
      have h1 : Real.exp v * (Real.exp v + Real.exp (-v)) = Real.exp (2 * v) + 1 := by
        rw [mul_add, ← Real.exp_add, ← Real.exp_add, show v + v = 2 * v by ring, add_neg_cancel, Real.exp_zero]
      have h2 : 1 - (Real.exp v - Real.exp (-v)) / 2 / ((Real.exp v + Real.exp (-v)) / 2) =
          2 * Real.exp (-v) / (Real.exp v + Real.exp (-v)) := by
        field_simp [hpos.ne']; ring
      rw [h2]
      have h3 : 2 * Real.exp (-v) * (1 + Real.exp (2 * v)) = 2 * (Real.exp v + Real.exp (-v)) := by
        rw [mul_add, mul_one, mul_assoc, ← Real.exp_add, show -v + 2 * v = v by ring]; ring
      rw [div_eq_div_iff hpos.ne' (by positivity)]
      exact h3
    -- Show f(v) = ln(1 + exp(2v)) is convex on ℝ via MVT on monotone 1st derivative f'(v) = 2 exp(2v)/(1 + exp(2v))
    have hf_deriv : ∀ v : ℝ, HasDerivAt (fun u : ℝ => Real.log (1 + Real.exp (2 * u)))
        (2 * Real.exp (2 * v) / (1 + Real.exp (2 * v))) v := by
      intro v
      have h1 : HasDerivAt (fun u : ℝ => 1 + Real.exp (2 * u)) (2 * Real.exp (2 * v)) v := by
        have := (Real.hasDerivAt_exp (2 * v)).comp v ((hasDerivAt_id' v).const_mul 2)
        simpa [Function.comp_def, mul_comm] using this.const_add 1
      exact h1.log (by positivity)
    have hj : Real.log (1 + Real.exp (2 * (t * x))) ≤
        (1 - t) * Real.log (1 + Real.exp (2 * 0)) + t * Real.log (1 + Real.exp (2 * x)) := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp
      let f : ℝ → ℝ := fun u => Real.log (1 + Real.exp (2 * u))
      have h0tx : 0 < t * x := mul_pos ht0 hx
      have htxx : t * x < x := by nlinarith
      obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f _ h0tx
        (fun u _ => (hf_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => hf_deriv u)
      obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f _ htxx
        (fun u _ => (hf_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => hf_deriv u)
      have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
      have hmono_d : 2 * Real.exp (2 * c₁) / (1 + Real.exp (2 * c₁)) ≤
          2 * Real.exp (2 * c₂) / (1 + Real.exp (2 * c₂)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hle : Real.exp (2 * c₁) ≤ Real.exp (2 * c₂) := Real.exp_le_exp.mpr (by linarith)
        nlinarith [Real.exp_pos (2 * c₁), Real.exp_pos (2 * c₂)]
      rw [hslope₁, hslope₂, sub_zero, div_le_div_iff₀ h0tx (sub_pos.mpr htxx)] at hmono_d
      have hsub : x - t * x = (1 - t) * x := by ring
      rw [hsub] at hmono_d
      have hmul : (f (t * x) - f 0) * (1 - t) ≤ (f x - f (t * x)) * t := by
        have : x * ((f (t * x) - f 0) * (1 - t)) ≤ x * ((f x - f (t * x)) * t) := by linarith
        exact le_of_mul_le_mul_left this hx
      simp only [f] at hmul; linarith
    simp only [mul_zero, Real.exp_zero] at hj
    have hlog_ineq : Real.log (G ^ t) ≤ Real.log (1 - Real.tanh (t * x)) := by
      rw [Real.log_rpow hG0, show G = 1 - Real.tanh x from rfl, h1mt x, h1mt (t * x),
        Real.log_div (by norm_num) (by positivity), Real.log_div (by norm_num) (by positivity)]
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h11, sub_mul, one_mul] at hj
      rw [mul_sub]
      linarith
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hG0 t) (by rw [h1mt]; positivity)).mp hlog_ineq
  -- Step 4b: FTC via monotoneOn_of_deriv_nonneg on [0, 1] gives 1 - Ψ(x) ≥ (1 - G) / ln(1/G)
  have hftc : (1 - G) / Real.log (1 / G) ≤ 1 - psiFun x := by
    let F : ℝ → ℝ := fun t => (t * x - logCosh (t * x)) - x * (1 - G ^ t) / Real.log (1 / G)
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (x * ((1 - Real.tanh (t * x)) - G ^ t)) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ => u * x) x t := by simpa using (hasDerivAt_id' t).mul_const x
      have h2 : HasDerivAt (fun u : ℝ => logCosh (u * x)) (Real.tanh (t * x) * x) t := by
        have := (hasDerivAt_logCosh (t * x)).comp t h1
        simpa [Function.comp_def] using this
      have h3 : HasDerivAt (fun u : ℝ => G ^ u) (G ^ t * Real.log G) t := by
        have heq : (fun u : ℝ => G ^ u) = (fun u : ℝ => Real.exp (Real.log G * u)) :=
          funext fun u => Real.rpow_def_of_pos hG0 u
        rw [heq]
        have hd := (Real.hasDerivAt_exp (Real.log G * t)).comp t ((hasDerivAt_id' t).const_mul (Real.log G))
        rw [← Real.rpow_def_of_pos hG0 t] at hd
        exact hd.congr_deriv (by ring)
      have h4 : HasDerivAt (fun u : ℝ => x * (1 - G ^ u) / Real.log (1 / G))
          (x * (-(G ^ t * Real.log G)) / Real.log (1 / G)) t :=
        ((((hasDerivAt_const t (1 : ℝ)).fun_sub h3).const_mul x).div_const (Real.log (1 / G))).congr_deriv (by ring)
      refine ((h1.fun_sub h2).fun_sub h4).congr_deriv ?_
      have hlog_inv : Real.log (1 / G) = -Real.log G := by rw [one_div, Real.log_inv]
      rw [hlog_inv]
      have hne : -Real.log G ≠ 0 := by rw [← hlog_inv]; exact hlnG_pos.ne'
      have hlog_ne : Real.log G ≠ 0 := neg_ne_zero.mp hne
      field_simp [hlog_ne]
    have hF_mono : MonotoneOn F (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact fun t _ => (hF_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hF_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hF_deriv t).deriv]
        exact mul_nonneg hx.le (sub_nonneg.mpr (hphi_conc t ⟨ht.1.le, ht.2.le⟩))
    have h01 := hF_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    simp only [F, zero_mul, logCosh, Real.cosh_zero, Real.log_one, sub_self, Real.rpow_zero,
      mul_zero, zero_div, one_mul, Real.rpow_one] at h01
    unfold psiFun logCosh
    have hdiv := div_le_div_of_nonneg_right (show x * (1 - G) / Real.log (1 / G) ≤ x - Real.log (Real.cosh x) by linarith) hx.le
    have hlhs : x * (1 - G) / Real.log (1 / G) / x = (1 - G) / Real.log (1 / G) := by field_simp [hx.ne']
    have hrhs : (x - Real.log (Real.cosh x)) / x = 1 - Real.log (Real.cosh x) / x := by field_simp [hx.ne']
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  -- Step 4c: (1 - G) / ln(1/G) ≥ √G (since 2 sinh z ≥ 2 z at z = (1/2) ln(1/G) > 0)
  have hsinh_ge : Real.sqrt G ≤ (1 - G) / Real.log (1 / G) := by
    set z := Real.log (1 / G) / 2
    have hz : 0 < z := half_pos hlnG_pos
    -- Show z ≤ sinh z (derivative of sinh z - z is cosh z - 1 ≥ 0)
    have hsz : z ≤ Real.sinh z := by
      have hm : MonotoneOn (fun u : ℝ => Real.sinh u - u) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact ((Real.continuous_sinh).sub continuous_id).continuousOn
        · intro u _; exact ((Real.hasDerivAt_sinh u).fun_sub (hasDerivAt_id' u)).differentiableAt.differentiableWithinAt
        · intro u _; rw [((Real.hasDerivAt_sinh u).fun_sub (hasDerivAt_id' u)).deriv]
          linarith [Real.one_le_cosh u]
      have hsz' := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hz.le) hz.le
      simp only [Real.sinh_zero, sub_zero] at hsz'; linarith
    have hexp_z : Real.exp z = 1 / Real.sqrt G := by
      simp only [z, Real.sqrt_eq_rpow]
      rw [show Real.log (1 / G) / 2 = Real.log (1 / G) * (1 / 2) by ring,
        ← Real.rpow_def_of_pos (div_pos one_pos hG0), Real.div_rpow zero_le_one hG0.le, Real.one_rpow]
    have hexp_nz : Real.exp (-z) = Real.sqrt G := by
      rw [Real.exp_neg, hexp_z, one_div, inv_inv]
    have h2sinh : 2 * Real.sinh z = (1 - G) / Real.sqrt G := by
      rw [Real.sinh_eq, hexp_z, hexp_nz]
      have hsq : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG0.le
      have hrt : 0 < Real.sqrt G := Real.sqrt_pos.mpr hG0
      field_simp [hrt.ne']
      nlinarith [hsq]
    rw [le_div_iff₀ hlnG_pos]
    have h2z : Real.log (1 / G) = 2 * z := by simp only [z]; ring
    rw [h2z]
    have hmul := mul_le_mul_of_nonneg_left (show 2 * z ≤ (1 - G) / Real.sqrt G by linarith) (Real.sqrt_nonneg G)
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hG0).ne'] at hmul
    exact hmul
  -- Combine √G ≤ 1 - Ψ(x) → G ≤ (1 - Ψ(x))^2 → Ψ(x) * (2 - Ψ(x)) ≤ tanh x!
  have h1 : Real.sqrt G ≤ 1 - psiFun x := hsinh_ge.trans hftc
  have hsq : G ≤ (1 - psiFun x) ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg G) h1
    rw [← sq, Real.sq_sqrt hG0.le, ← sq] at this
    exact this
  simp only [G] at hsq
  nlinarith

/-- Step 4 consequence: `x ↦ Ψ(x) / (x * (1 - Ψ(x)))` is nondecreasing on `(0, ∞)`. -/
lemma monotoneOn_psi_ratio :
    MonotoneOn (fun x => psiFun x / (x * (1 - psiFun x))) (Set.Ioi 0) := by
  have hd : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun u => psiFun u / (u * (1 - psiFun u)))
        (((Real.tanh x - psiFun x) - psiFun x * (1 - psiFun x)) /
          (x ^ 2 * (1 - psiFun x) ^ 2)) x := by
    intro x hx
    have h1m : 0 < 1 - psiFun x := sub_pos.mpr (psiFun_lt_one hx)
    have hpsi : HasDerivAt psiFun ((Real.tanh x - psiFun x) / x) x := by
      unfold psiFun
      have h := (hasDerivAt_logCosh x).fun_div (hasDerivAt_id' x) hx.ne'
      refine h.congr_deriv ?_
      field_simp [hx.ne']
    have hden : HasDerivAt (fun u => u * (1 - psiFun u))
        (1 * (1 - psiFun x) + x * (-((Real.tanh x - psiFun x) / x))) x :=
      ((hasDerivAt_id' x).fun_mul ((hasDerivAt_const x (1 : ℝ)).fun_sub hpsi)).congr_deriv (by ring)
    have hq := hpsi.fun_div hden (mul_pos hx h1m).ne'
    refine hq.congr_deriv ?_
    field_simp [hx.ne', h1m.ne']; ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun x hx => (hd x (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ioi] at hx; exact (hd x (Set.mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hd x (Set.mem_Ioi.mp hx)).deriv]
    have h1m : 0 < 1 - psiFun x := sub_pos.mpr (psiFun_lt_one (Set.mem_Ioi.mp hx))
    apply div_nonneg _ (mul_nonneg (sq_nonneg x) (sq_nonneg _))
    have h := tanh_ge_psi_mul (Set.mem_Ioi.mp hx)
    nlinarith

lemma strictConvexOn_logCosh : StrictConvexOn ℝ Set.univ logCosh := by
  refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have ht : StrictMono Real.tanh := strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_tanh z).deriv]; exact inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos z))
  simp only [smul_eq_mul]
  wlog hlt : x < y generalizing x y a b
  · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hlt) hxy.symm
    have h := this y hy x hx hxy.symm b a hb ha (by linarith) hyx
    rw [add_comm (a * x), add_comm (a * logCosh x)]; exact h
  set z := a * x + b * y
  have hzx : z - x = b * (y - x) :=
    calc z - x = a * x + b * y - (a + b) * x := by rw [hab, one_mul]
      _ = b * (y - x) := by ring
  have hyz : y - z = a * (y - x) :=
    calc y - z = (a + b) * y - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (y - x) := by ring
  have hxz : x < z := by linarith [mul_pos hb (sub_pos.mpr hlt)]
  have hzy : z < y := by linarith [mul_pos ha (sub_pos.mpr hlt)]
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope logCosh Real.tanh hxz
    (fun u _ => (hasDerivAt_logCosh u).continuousAt.continuousWithinAt) (fun u _ => hasDerivAt_logCosh u)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope logCosh Real.tanh hzy
    (fun u _ => (hasDerivAt_logCosh u).continuousAt.continuousWithinAt) (fun u _ => hasDerivAt_logCosh u)
  have hlt_d : Real.tanh c₁ < Real.tanh c₂ := ht (lt_trans hc₁.2 hc₂.1)
  rw [hs₁, hs₂, div_lt_div_iff₀ (sub_pos.mpr hxz) (sub_pos.mpr hzy), hzx, hyz] at hlt_d
  have hmul : (logCosh z - logCosh x) * a < (logCosh y - logCosh z) * b := by
    have : (y - x) * ((logCosh z - logCosh x) * a) < (y - x) * ((logCosh y - logCosh z) * b) := by linarith
    exact lt_of_mul_lt_mul_left this (sub_pos.mpr hlt).le
  have hsum : (a + b) * logCosh z = logCosh z := by rw [hab, one_mul]
  linarith

lemma convexOn_logCosh : ConvexOn ℝ Set.univ logCosh :=
  strictConvexOn_logCosh.convexOn

lemma logCosh_le_half_sq_local (x : ℝ) (hx : 0 ≤ x) : logCosh x ≤ x ^ 2 / 2 := by
  have h1 : MonotoneOn (fun u : ℝ => u - Real.tanh u) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u _ => ((hasDerivAt_id' u).fun_sub (hasDerivAt_tanh u)).continuousAt.continuousWithinAt
    · exact fun u _ => ((hasDerivAt_id' u).fun_sub (hasDerivAt_tanh u)).differentiableAt.differentiableWithinAt
    · intro u _
      rw [((hasDerivAt_id' u).fun_sub (hasDerivAt_tanh u)).deriv]
      have hge : 1 ≤ Real.cosh u ^ 2 := by nlinarith [Real.one_le_cosh u]
      have hle : (Real.cosh u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
      linarith
  have h2 : MonotoneOn (fun u : ℝ => u ^ 2 / 2 - logCosh u) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u _ => ((((hasDerivAt_pow 2 u).div_const 2).fun_sub (hasDerivAt_logCosh u)).continuousAt).continuousWithinAt
    · exact fun u _ => ((((hasDerivAt_pow 2 u).div_const 2).fun_sub (hasDerivAt_logCosh u)).differentiableAt).differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hd : HasDerivAt (fun v : ℝ => v ^ 2 / 2 - logCosh v) (u - Real.tanh u) u := by
        refine (((hasDerivAt_pow 2 u).div_const 2).fun_sub (hasDerivAt_logCosh u)).congr_deriv ?_
        ring
      rw [hd.deriv]
      have := h1 (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (Set.mem_Ioi.mp hu).le) (Set.mem_Ioi.mp hu).le
      simp at this; linarith
  have h0x := h2 (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
  dsimp only at h0x
  have h0 : (0 : ℝ) ^ 2 / 2 - logCosh 0 = 0 := by simp [logCosh]
  linarith

/-! ### Main Analytic Separation Theorem (Appendix D) -/

set_option maxHeartbeats 2000000 in
/-- **Theorem 8 (analytic core, Appendix D)**: For every `q ∈ (0, 1/2)` and `θ ∈ (0, F₃(q))`,
`R_BZH(θ) < R_WC(θ)`. -/
theorem stack_bounds {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hθ0 : 0 < θ) (hθF : θ < F3_bsc q) :
    R_BZH_bsc q θ < R_WC_bsc q θ ∧ 0 < R_WC_bsc q θ ∧
    (θ ≤ E0_bsc q 3 →
      (1 - 2 * lambda2_bsc q θ) / (1 - lambda2_bsc q θ + (lambda2_bsc q θ)^2) *
        C_focus q θ ≤ R_WC_bsc q θ) := by
  have hθD : θ < D_bsc q := lt_trans hθF (F3_bsc_lt_D_bsc hq0 hq1)
  obtain ⟨hlam_mem, hlam_eq⟩ := lambda2_spec hq0 hq1 hθ0 hθD
  obtain ⟨hρ0_pos, hρ0_eq⟩ := rho0_spec hq0 hq1 hθ0 hθD
  obtain ⟨hρs_pos, hρs_eq⟩ := rhoStar_spec hq0 hq1
  set lam := lambda2_bsc q θ
  set ρ₀ := rho0_bsc q θ
  set ρs := rhoStar_bsc q
  set Λ := kappa q
  have hΛ : 0 < Λ := kappa_pos hq0 hq1
  have hlog2 := log2_pos_denom
  -- Show lam < 1/3 and ρ₀ < ρs
  have hlam_lt_third : lam < 1 / 3 := by
    by_contra hge; push_neg at hge
    have hle : A_cut q lam ≤ A_cut q (1 / 3) := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq]
      · exact (A_cut_strictAntiOn_left hq0 hq1 ⟨by norm_num, by norm_num⟩
          ⟨hlam_mem.1.le, hlam_mem.2.le⟩ hlt).le
    rw [hlam_eq, A_cut_third hq0 (by linarith)] at hle
    have h2 := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hle
    rw [log2_two_rpow, log2_two_rpow] at h2; linarith
  have hρ0_lt_ρs : ρ₀ < ρs := by
    by_contra hge; push_neg at hge
    have hle : E0_bsc q ρs ≤ E0_bsc q ρ₀ := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq]
      · exact (E0_bsc_strictMono hq0 hq1 hρs_pos.le hρ0_pos.le hlt).le
    linarith
  -- Step 1: θ > 3 * lam * F₃(q) by strict concavity of l ↦ logCosh Λ - logCosh((1 - 2l) Λ)
  have hθ_gt_3lamF3 : 3 * lam * F3_bsc q < θ := by
    -- Equivalent to (logCosh Λ - logCosh((1 - 2*lam)*Λ)) / lam > (logCosh Λ - logCosh(Λ/3)) / (1/3)
    -- Let φ(l) = logCosh Λ - logCosh((1 - 2l) Λ). φ(0) = 0, φ''(l) = -4 Λ^2 / cosh^2((1 - 2l) Λ) < 0,
    -- so φ is strictly concave on [0, 1/2], hence φ(lam) / lam > φ(1/3) / (1/3)!
    have hA_log : ∀ s : ℝ, -log2 (A_cut q s) = (logCosh Λ - logCosh ((1 - 2 * s) * Λ)) / Real.log 2 := by
      intro s
      rw [A_cut_eq_cosh hq0 (by linarith) s, L_bsc_eq_two_kappa]
      have harg : (s - 1 / 2) * (2 * Λ) = -((1 - 2 * s) * Λ) := by ring
      rw [harg, Real.cosh_neg]
      have h2sq : 2 * Real.sqrt ((1 - q) * q) = (Real.cosh Λ)⁻¹ :=
        eq_inv_of_mul_eq_one_left (two_sqrt_pq_mul_cosh_kappa hq0 (by linarith))
      rw [h2sq, log2_mul (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne', log2_inv]
      unfold log2 logCosh; field_simp [hlog2.ne']; ring
    have hθ_eq : θ * Real.log 2 = logCosh Λ - logCosh ((1 - 2 * lam) * Λ) := by
      have h := hA_log lam
      rw [hlam_eq, log2_two_rpow, neg_neg] at h
      have := (eq_div_iff hlog2.ne').mp h; linarith
    have hF3_eq : F3_bsc q * Real.log 2 = logCosh Λ - logCosh (Λ / 3) := by
      rw [F3_bsc_eq_logCosh hq0 (by linarith)]; exact div_mul_cancel₀ _ hlog2.ne'
    -- Strict convexity of logCosh on ℝ: logCosh((1 - 2*lam)*Λ) < (1 - 3*lam)*logCosh Λ + 3*lam*logCosh(Λ/3)!
    have hcomb : (1 - 2 * lam) * Λ = (1 - 3 * lam) * Λ + (3 * lam) * (Λ / 3) := by ring
    have hlt := strictConvexOn_logCosh.2 (Set.mem_univ Λ) (Set.mem_univ (Λ / 3)) (by linarith)
      (by linarith : 0 < 1 - 3 * lam) (by linarith [hlam_mem.1] : 0 < 3 * lam) (by ring)
    simp only [smul_eq_mul] at hlt
    rw [← hcomb] at hlt
    have hmul_lt : 3 * lam * (F3_bsc q * Real.log 2) < θ * Real.log 2 := by
      rw [hθ_eq, hF3_eq]; nlinarith
    exact lt_of_mul_lt_mul_right (by linarith : 3 * lam * F3_bsc q * Real.log 2 < θ * Real.log 2) hlog2.le
  -- Step 1b: Reduction lemma (eq. (61)): if R_WC(θ) ≥ κ * θ / ρ₀ for some κ ∈ [1 - 3λ, 1),
  -- then R_BZH(θ) < R_WC(θ)!
  have hkappa_red : ∀ κ : ℝ, 1 - 3 * lam ≤ κ → κ < 1 → κ * θ / ρ₀ ≤ R_WC_bsc q θ →
      R_BZH_bsc q θ < R_WC_bsc q θ := by
    intro κ hκ_lo hκ_hi hRWC_ge
    -- Show R_BZH(θ) < κ * θ / ρ₀ by showing every R ∈ [0, C) with E_BZH(q, R) ≥ θ satisfies R < κ * θ / ρ₀,
    -- AND even better: show E_BZH(q, κ * θ / ρ₀) < θ (if κ * θ / ρ₀ < C), which implies R_BZH(θ) < κ * θ / ρ₀!
    -- Wait: E_BZH(q, R) = max_{0 ≤ ρ ≤ ρs} [E₀(ρ) - ρ R], so for R₁ = κ * θ / ρ₀,
    -- we show E₀(ρ) - ρ * R₁ < θ for ALL ρ ∈ [0, ρs]!
    -- Actually, by `exists_dual_attaining_tangentBound`, at any R ∈ (0, C) with θ ≤ E_BZH(q, R),
    -- there exists a ∈ [1, 1 + ρs] such that E_BZH(q, R) = B_func q a - (a - 1) * R = E₀(ρ) - ρ R!
    set R₁ := κ * θ / ρ₀
    have hR₁_pos : 0 < R₁ := by
      have hκ0 : 0 < κ := by linarith
      exact div_pos (mul_pos hκ0 hθ0) hρ0_pos
    -- Prove that for every ρ ∈ [0, ρs], E₀(ρ) - ρ * R₁ < θ!
    -- Even better: with a uniform margin δ > 0? Yes! Since [0, ρs] is compact and ρ ↦ E₀(ρ) - ρ R₁ is continuous!
    have hstrict_E0 : ∀ ρ ∈ Set.Icc (0 : ℝ) ρs, E0_bsc q ρ - ρ * R₁ < θ := by
      intro ρ hρ
      by_cases hle : ρ ≤ ρ₀
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [hρ0_eq]; simp only [R₁]; rw [mul_div_cancel₀ _ hρ0_pos.ne']; nlinarith
        · have hE0_lt : E0_bsc q ρ < θ := by
            rw [← hρ0_eq]; exact E0_bsc_strictMono hq0 hq1 hρ.1 hρ0_pos.le hlt
          nlinarith [hρ.1, hR₁_pos]
      · push_neg at hle
        by_cases h1 : (1 - κ) * ρ ≤ ρ₀
        · -- Strict concavity of E₀: since 0 < ρ₀ < ρ and E₀(0) = 0, E₀(ρ) / ρ < E₀(ρ₀) / ρ₀ = θ / ρ₀!
          have hE0_lt : E0_bsc q ρ < θ * ρ / ρ₀ := by
            let f : ℝ → ℝ := fun t => E0_bsc q t - (θ / ρ₀) * t
            have hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (RParam q (1 + t) - θ / ρ₀) t := by
              intro t ht
              have h1 := hasDerivAt_E0_bsc hq0 hq1 (by linarith : -1 < t)
              rw [E0_deriv_eq_RParam hq0 (by linarith) (by linarith : -1 < t)] at h1
              exact h1.fun_sub (by simpa using (hasDerivAt_id' t).const_mul (θ / ρ₀))
            have hf0 : f 0 = 0 := by simp [f, E0_bsc_zero hq0 (by linarith)]
            have hfρ0 : f ρ₀ = 0 := by simp [f, hρ0_eq, div_mul_cancel₀ _ hρ0_pos.ne']
            obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hρ0_pos
              (fun t ht => (hf_deriv t ht.1).continuousAt.continuousWithinAt)
              (fun t ht => (hf_deriv t ht.1.le).differentiableAt.differentiableWithinAt)
            rcases hc_mem with ⟨hc0, hc1⟩
            rw [hfρ0, hf0, sub_self, zero_div, (hf_deriv c hc0.le).deriv] at hc_eq
            have hanti : StrictAntiOn f (Set.Ici ρ₀) := by
              apply strictAntiOn_of_deriv_neg (convex_Ici ρ₀)
              · exact fun t ht => (hf_deriv t (le_trans hρ0_pos.le ht)).continuousAt.continuousWithinAt
              · intro t ht
                rw [interior_Ici] at ht
                have ht' : ρ₀ < t := Set.mem_Ioi.mp ht
                rw [(hf_deriv t (le_trans hρ0_pos.le ht'.le)).deriv]
                have hlt' := strictAntiOn_RParam hq0 hq1
                  (show (1 : ℝ) ≤ 1 + c by linarith [hc0])
                  (show (1 : ℝ) ≤ 1 + t by linarith [hρ0_pos, ht'])
                  (show 1 + c < 1 + t by linarith [hc1, ht'])
                linarith
            have hf_neg : f ρ < f ρ₀ := hanti (Set.mem_Ici.mpr (le_refl ρ₀)) (Set.mem_Ici.mpr hle.le) hle
            rw [hfρ0] at hf_neg
            simp only [f] at hf_neg
            have : (θ / ρ₀) * ρ = θ * ρ / ρ₀ := by ring
            linarith
          have h2 : θ * ρ / ρ₀ = ρ * R₁ + (1 - κ) * θ * ρ / ρ₀ := by simp only [R₁]; ring
          have h3 : (1 - κ) * θ * ρ / ρ₀ ≤ θ := by
            rw [div_le_iff₀ hρ0_pos]; nlinarith
          linarith
        · push_neg at h1
          have hE0_le : E0_bsc q ρ ≤ F3_bsc q := by
            rw [← hρs_eq]
            rcases eq_or_lt_of_le hρ.2 with heq | hlt
            · rw [heq]
            · exact (E0_bsc_strictMono hq0 hq1 hρ.1 hρs_pos.le hlt).le
          have h2 : θ / (1 - κ) < θ + ρ * R₁ := by
            have h1mk : 0 < 1 - κ := by linarith
            have h4 : 1 / (1 - κ) < 1 + κ * ρ / ρ₀ := by
              rw [div_lt_iff₀ h1mk]
              have h5 : 1 < (1 - κ) * (ρ / ρ₀) := by rw [← mul_div_assoc, lt_div_iff₀ hρ0_pos]; linarith
              have h6 : κ < κ * ((1 - κ) * (ρ / ρ₀)) := by nlinarith [show 0 < κ by linarith]
              have h7 : (1 + κ * ρ / ρ₀) * (1 - κ) = 1 - κ + κ * ((1 - κ) * (ρ / ρ₀)) := by ring
              linarith
            calc θ / (1 - κ) = θ * (1 / (1 - κ)) := by ring
              _ < θ * (1 + κ * ρ / ρ₀) := mul_lt_mul_of_pos_left h4 hθ0
              _ = θ + ρ * R₁ := by simp only [R₁]; ring
          have h3 : F3_bsc q < θ / (1 - κ) := by
            have h1mk : 0 < 1 - κ := by linarith
            rw [lt_div_iff₀ h1mk]
            have h1mk_le : 1 - κ ≤ 3 * lam := by linarith
            nlinarith [F3_bsc_pos hq0 hq1]
          linarith
    -- Compactness of [0, ρs] gives δ > 0 with E₀(ρ) - ρ R₁ ≤ θ - δ for all ρ ∈ [0, ρs]!
    have hcont : ContinuousOn (fun ρ => E0_bsc q ρ - ρ * R₁) (Set.Icc 0 ρs) := by
      intro ρ hρ
      exact ((hasDerivAt_E0_bsc hq0 hq1 (by linarith [hρ.1])).sub
        ((hasDerivAt_id' ρ).mul_const R₁)).continuousAt.continuousWithinAt
    obtain ⟨ρ_max, hρ_max_mem, hρ_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hρs_pos.le⟩ hcont
    set δ := θ - (E0_bsc q ρ_max - ρ_max * R₁)
    have hδ0 : 0 < δ := sub_pos.mpr (hstrict_E0 ρ_max hρ_max_mem)
    -- Therefore any R ∈ [0, C) with θ ≤ E_BZH(q, R) satisfies R ≤ R₁ - min (R₁ / 2) (δ / ρs) < R₁!
    have hR_ub : ∀ R ∈ { R : ℝ | 0 ≤ R ∧ R < C_bsc q ∧ θ ≤ E_BZH_bsc q R },
        R ≤ R₁ - min (R₁ / 2) (δ / ρs) := by
      rintro R ⟨hR0, hRC, hθ_le⟩
      rcases eq_or_lt_of_le hR0 with rfl | hRpos
      · have hmin : min (R₁ / 2) (δ / ρs) ≤ R₁ / 2 := min_le_left _ _
        linarith
      · -- Obtain ρ_R ∈ [0, ρs] with E_BZH(q, R) = E0_bsc q ρ_R - ρ_R * R
        have hB_aStar : B_func q (1 + ρs) = zeroRateExp q := by
          rw [← E0_bsc_eq_B_func hq0 (by linarith) (by linarith)]; exact hρs_eq
        have hpw := tangentBound_eq_piecewise hq0 hq1 hRpos hRC (by linarith : 1 < 1 + ρs) hB_aStar
        have hex_ρ : ∃ ρ_R ∈ Set.Icc (0 : ℝ) ρs, E_BZH_bsc q R = E0_bsc q ρ_R - ρ_R * R := by
          unfold E_BZH_bsc; rw [hpw]
          split_ifs with hRle
          · refine ⟨ρs, ⟨hρs_pos.le, le_rfl⟩, ?_⟩
            rw [hρs_eq]; unfold F3_bsc; ring
          · push_neg at hRle
            obtain ⟨a, ha1, ha_eq⟩ := exists_unique_RParam_eq hq0 hq1 hRpos hRC
            have ha_lt : a < 1 + ρs := by
              by_contra hge; push_neg at hge
              have hle' : RParam q a ≤ RParam q (1 + ρs) := by
                rcases eq_or_lt_of_le hge with heq | hlt
                · rw [heq]
                · exact (strictAntiOn_RParam hq0 hq1 (Set.mem_Ici.mpr (by linarith))
                    (Set.mem_Ici.mpr ha1.le) hlt).le
              rw [ha_eq] at hle'; linarith
            refine ⟨a - 1, ⟨by linarith, by linarith⟩, ?_⟩
            rw [← ha_eq, spherePackingExp_RParam hq0 hq1 ha1.le,
              E0_bsc_eq_B_func hq0 (by linarith) (by linarith), show 1 + (a - 1) = a by ring]
        obtain ⟨ρ_R, hρR_mem, hρR_eq⟩ := hex_ρ
        have hmax_le : E0_bsc q ρ_R - ρ_R * R₁ ≤ θ - δ := by
          have hle : E0_bsc q ρ_R - ρ_R * R₁ ≤ E0_bsc q ρ_max - ρ_max * R₁ := hρ_max hρR_mem
          linarith
        -- θ ≤ E0(ρ_R) - ρ_R * R = (E0(ρ_R) - ρ_R * R₁) + ρ_R * (R₁ - R) ≤ θ - δ + ρ_R * (R₁ - R)
        have hdiff_pos : δ ≤ ρ_R * (R₁ - R) := by linarith
        have hR_lt_R1 : R < R₁ := by
          by_contra hge; push_neg at hge
          have : ρ_R * (R₁ - R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρR_mem.1 (by linarith)
          linarith
        have hρR_le : ρ_R * (R₁ - R) ≤ ρs * (R₁ - R) :=
          mul_le_mul_of_nonneg_right hρR_mem.2 (by linarith)
        have h1 : δ / ρs ≤ R₁ - R := (div_le_iff₀ hρs_pos).mpr (by linarith)
        have h2 : min (R₁ / 2) (δ / ρs) ≤ δ / ρs := min_le_right _ _
        linarith
    have hR_BZH_le : R_BZH_bsc q θ ≤ R₁ - min (R₁ / 2) (δ / ρs) := by
      unfold R_BZH_bsc
      by_cases hne : ({ R : ℝ | 0 ≤ R ∧ R < C_bsc q ∧ θ ≤ E_BZH_bsc q R }).Nonempty
      · exact csSup_le hne hR_ub
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        have : min (R₁ / 2) (δ / ρs) ≤ R₁ / 2 := min_le_left _ _
        linarith
    have hmin_pos : 0 < min (R₁ / 2) (δ / ρs) := lt_min (half_pos hR₁_pos) (div_pos hδ0 hρs_pos)
    linarith
  -- Helper: R_WC_bsc q θ is bounded above so le_csSup works
  have hRWC_bdd : BddAbove { v : ℝ | ∃ ρ s : ℝ, 0 < ρ ∧ 0 < s ∧ s ≤ min ρ 1 ∧ θ < E_cut q ρ s ∧
      v = (1 - 2 * lam) * θ / (ρ * (1 - lam + lam ^ 2 / s) - lam ^ 2) } := by
    refine ⟨2 * θ / ρ₀, ?_⟩
    rintro v ⟨ρ', s', hρ'0, hs'0, hs'_le, hθE', rfl⟩
    have h1ρ : 0 < 1 + ρ' := by linarith
    have hj := convexOn_logCosh.2 (Set.mem_univ ((1 - s') * Λ)) (Set.mem_univ (s' * Λ / ρ'))
      (div_nonneg one_pos.le h1ρ.le) (div_nonneg hρ'0.le h1ρ.le) (by field_simp [h1ρ.ne'])
    simp only [smul_eq_mul] at hj
    have harg : 1 / (1 + ρ') * ((1 - s') * Λ) + ρ' / (1 + ρ') * (s' * Λ / ρ') = Λ / (1 + ρ') := by
      field_simp [h1ρ.ne', hρ'0.ne']; ring
    rw [harg] at hj
    have hmul := mul_le_mul_of_nonneg_left hj h1ρ.le
    have hsimp : (1 + ρ') * (1 / (1 + ρ') * logCosh ((1 - s') * Λ) +
        ρ' / (1 + ρ') * logCosh (s' * Λ / ρ')) =
        logCosh ((1 - s') * Λ) + ρ' * logCosh (s' * Λ / ρ') := by field_simp [h1ρ.ne']
    rw [hsimp] at hmul
    have hE_le_E0 : E_cut q ρ' s' ≤ E0_bsc q ρ' := by
      have hB_log : -log2 (B_cut q ρ' s') =
          (logCosh Λ - logCosh ((1 - s') * Λ) - ρ' * logCosh (s' * Λ / ρ')) / Real.log 2 := by
        rw [B_cut_eq_cosh hq0 (by linarith) hρ'0 s', L_bsc_eq_two_kappa]
        have h1 : (1 - s') * (2 * Λ) / 2 = (1 - s') * Λ := by ring
        have h2 : s' * (2 * Λ) / (2 * ρ') = s' * Λ / ρ' := by field_simp [hρ'0.ne']
        rw [h1, h2]
        have h2sq : 2 * Real.sqrt ((1 - q) * q) = (Real.cosh Λ)⁻¹ :=
          eq_inv_of_mul_eq_one_left (two_sqrt_pq_mul_cosh_kappa hq0 (by linarith))
        rw [h2sq, log2_mul (mul_ne_zero (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne')
          (Real.rpow_pos_of_pos (Real.cosh_pos _) _).ne',
          log2_mul (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne', log2_inv,
          log2_rpow (Real.cosh_pos _)]
        unfold log2 logCosh; field_simp [hlog2.ne']; ring
      have hE_le_B : E_cut q ρ' s' ≤ -log2 (B_cut q ρ' s') := by
        unfold E_cut
        have := log2_le_log2 (B_cut_pos hq0 (by linarith) hρ'0 s') (le_max_right (A_cut q s') (B_cut q ρ' s'))
        linarith
      rw [E0_bsc_eq_B_func hq0 (by linarith) (by linarith)]
      unfold B_func
      have hdiv := div_le_div_of_nonneg_right (show logCosh Λ - logCosh ((1 - s') * Λ) - ρ' * logCosh (s' * Λ / ρ') ≤
          logCosh Λ - (1 + ρ') * logCosh (Λ / (1 + ρ')) by linarith) hlog2.le
      linarith
    have hρ0_lt : ρ₀ < ρ' := by
      by_contra hle; push_neg at hle
      have hmono : E0_bsc q ρ' ≤ E0_bsc q ρ₀ := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (E0_bsc_strictMono hq0 hq1 hρ'0.le hρ0_pos.le hlt).le
      linarith
    have hsρ' : s' ≤ ρ' := le_trans hs'_le (min_le_left _ _)
    have hge : 1 ≤ ρ' / s' := (one_le_div hs'0).mpr hsρ'
    have hden_ge : ρ₀ / 2 ≤ ρ' * (1 - lam + lam ^ 2 / s') - lam ^ 2 := by
      have heq : ρ' * (1 - lam + lam ^ 2 / s') - lam ^ 2 = ρ' * (1 - lam) + lam ^ 2 * (ρ' / s' - 1) := by
        field_simp [hs'0.ne']; ring
      rw [heq]; nlinarith [hlam_mem.2, mul_nonneg (sq_nonneg lam) (by linarith : 0 ≤ ρ' / s' - 1)]
    have hnum_le : (1 - 2 * lam) * θ ≤ θ := by nlinarith [hlam_mem.1]
    calc (1 - 2 * lam) * θ / (ρ' * (1 - lam + lam ^ 2 / s') - lam ^ 2)
        ≤ θ / (ρ₀ / 2) := div_le_div₀ hθ0.le hnum_le (half_pos hρ0_pos) hden_ge
      _ = 2 * θ / ρ₀ := by ring
  -- Split into Step 2 (lam * (1 + ρ₀) < 1) and Step 3–5 (lam * (1 + ρ₀) ≥ 1)
  by_cases hcase : lam * (1 + ρ₀) < 1
  · -- Step 2: Gallager tilt s₀ = ρ₀ / (1 + ρ₀)
    set s₀ := ρ₀ / (1 + ρ₀)
    have hs0_lt : s₀ < 1 - lam := by
      rw [div_lt_iff₀ (by linarith : 0 < 1 + ρ₀)]; linarith
    have hs0_gt : lam < s₀ := by
      rcases le_or_gt ρ₀ 3 with h3 | h3
      · have hAB := (gallager_tilt_strict_lt hq0 hq1 hρ0_pos h3).1
        rw [(gallager_tilt_strict_lt hq0 hq1 hρ0_pos h3).2.1, hρ0_eq, ← hlam_eq] at hAB
        -- A(s₀) < A(lam) and s₀ < 1 - lam implies lam < s₀!
        by_contra hle; push_neg at hle
        have h1 : A_cut q lam ≤ A_cut q s₀ := by
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq]
          · exact (A_cut_strictAntiOn_left hq0 hq1 ⟨div_nonneg hρ0_pos.le (by linarith), by linarith [hlam_mem.2]⟩
              ⟨hlam_mem.1.le, hlam_mem.2.le⟩ hlt).le
        linarith
      · have : (3 : ℝ) / 4 < s₀ := by rw [lt_div_iff₀ (by linarith : 0 < 1 + ρ₀)]; linarith
        linarith [hlam_lt_third]
    have hA_s0_lt : A_cut q s₀ < (2 : ℝ) ^ (-θ) := by
      rw [← hlam_eq]
      rcases le_total s₀ (1 / 2) with hhalf | hhalf
      · exact A_cut_strictAntiOn_left hq0 hq1 ⟨hlam_mem.1.le, hlam_mem.2.le⟩
          ⟨div_nonneg hρ0_pos.le (by linarith), hhalf⟩ hs0_gt
      · rw [← A_cut_symm q s₀]
        exact A_cut_strictAntiOn_left hq0 hq1 ⟨hlam_mem.1.le, hlam_mem.2.le⟩
          ⟨by linarith [hs0_lt, hlam_mem.1], by linarith [hhalf]⟩ (by linarith [hs0_lt])
    -- By continuity of A_cut at s₀, for ρ > ρ₀ close to ρ₀, A_cut q (ρ/(1+ρ)) < 2^(-θ) and B = 2^(-E₀(ρ)) < 2^(-θ)!
    have hcontA : ContinuousAt (fun ρ : ℝ => A_cut q (ρ / (1 + ρ))) ρ₀ :=
      (A_cut_continuous hq0 (by linarith)).continuousAt.comp
        (continuousAt_id.div (continuousAt_const.add continuousAt_id) (by linarith : 1 + ρ₀ ≠ 0))
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcontA ((2 : ℝ) ^ (-θ) - A_cut q s₀) (sub_pos.mpr hA_s0_lt)
    set κ := (1 - 2 * lam) / (1 - lam + lam ^ 2)
    have hden_κ : 0 < 1 - lam + lam ^ 2 := by nlinarith [hlam_mem.1, hlam_mem.2]
    have hκ_ge : 1 - 3 * lam ≤ κ := by
      rw [le_div_iff₀ hden_κ]
      have hdiff : (1 - 2 * lam) - (1 - 3 * lam) * (1 - lam + lam ^ 2) =
          lam * (2 - 4 * lam + 3 * lam ^ 2) := by ring
      nlinarith [hlam_mem.1, hlam_lt_third, sq_nonneg lam]
    have hκ_lt : κ < 1 := by
      rw [div_lt_one hden_κ]; nlinarith [hlam_mem.1, hlam_lt_third]
    have hRWC_ge : κ * θ / ρ₀ ≤ R_WC_bsc q θ := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      -- Pick ρ > ρ₀ close enough to ρ₀ that dist ρ ρ₀ < δ and κ * θ / ρ ≥ κ * θ / ρ₀ - ε
      set η := min (δ / 2) (ε * ρ₀ ^ 2 / (κ * θ + 1))
      have hη0 : 0 < η := lt_min (half_pos hδ0) (div_pos (mul_pos hε (sq_pos_of_pos hρ0_pos)) (by
        have : 0 < κ := by linarith
        positivity))
      set ρ := ρ₀ + η
      have hρ0' : 0 < ρ := by linarith
      set s := ρ / (1 + ρ)
      have hs0' : 0 < s := div_pos hρ0' (by linarith)
      have hs1' : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hs_le' : s ≤ min ρ 1 := le_min ((div_le_iff₀ (by linarith)).mpr (by nlinarith)) hs1'.le
      have hA_lt : A_cut q s < (2 : ℝ) ^ (-θ) := by
        have hdist : dist ρ ρ₀ < δ := by
          rw [Real.dist_eq, show ρ - ρ₀ = η by simp [ρ], abs_of_pos hη0]
          linarith [min_le_left (δ / 2) (ε * ρ₀ ^ 2 / (κ * θ + 1))]
        have h := hδ hdist
        rw [Real.dist_eq, abs_lt] at h
        linarith
      have hB_lt : B_cut q ρ s < (2 : ℝ) ^ (-θ) := by
        rw [B_cut_gallager_tilt hq0 (by linarith) hρ0']
        have hE : θ < E0_bsc q ρ := by
          rw [← hρ0_eq]; exact E0_bsc_strictMono hq0 hq1 hρ0_pos.le hρ0'.le (by linarith)
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      have hθE : θ < E_cut q ρ s := by
        unfold E_cut
        have hlog := log2_lt_log2 (lt_max_of_lt_left (A_cut_pos hq0 (by linarith) s)) (max_lt hA_lt hB_lt)
        rw [log2_two_rpow] at hlog; linarith
      have hobj_eq : (1 - 2 * lam) * θ / (ρ * (1 - lam + lam ^ 2 / s) - lam ^ 2) = κ * θ / ρ := by
        have hden_s : ρ * (1 - lam + lam ^ 2 / s) - lam ^ 2 = ρ * (1 - lam + lam ^ 2) := by
          simp only [s]; field_simp [hρ0'.ne', (show 1 + ρ ≠ 0 by linarith)]; ring
        rw [hden_s]; simp only [κ]; field_simp [hρ0'.ne', hden_κ.ne']
      have hmem : κ * θ / ρ ≤ R_WC_bsc q θ := by
        rw [← hobj_eq]
        exact le_csSup hRWC_bdd ⟨ρ, s, hρ0', hs0', hs_le', hθE, rfl⟩
      have hclose : κ * θ / ρ₀ - ε ≤ κ * θ / ρ := by
        have hκ0 : 0 < κ := by linarith
        have hη_le : η ≤ ε * ρ₀ ^ 2 / (κ * θ + 1) := min_le_right _ _
        have h1 : η * (κ * θ + 1) ≤ ε * ρ₀ ^ 2 := (le_div_iff₀ (by positivity)).mp hη_le
        have h2 : κ * θ / ρ₀ - κ * θ / ρ = κ * θ * η / (ρ₀ * ρ) := by
          simp only [ρ]; field_simp [hρ0_pos.ne', hρ0'.ne']; ring
        have h3 : κ * θ * η / (ρ₀ * ρ) ≤ ε := by
          rw [div_le_iff₀ (mul_pos hρ0_pos hρ0')]
          have hρ_le : ρ₀ ^ 2 ≤ ρ₀ * ρ := by simp only [ρ]; nlinarith [hρ0_pos, hη0]
          nlinarith [mul_pos hκ0 hθ0, hη0, hε]
        linarith
      linarith
    refine ⟨hkappa_red κ hκ_ge hκ_lt hRWC_ge,
      lt_of_lt_of_le (div_pos (mul_pos (by linarith : 0 < κ) hθ0) hρ0_pos) hRWC_ge, ?_⟩
    intro _
    unfold C_focus
    rw [← mul_div_assoc]
    exact hRWC_ge
  · -- Step 3–5: Boundary tilt s ↑ 1 - λ when λ * (1 + ρ₀) ≥ 1
    push_neg at hcase
    set a := (1 - 2 * lam) * Λ
    set b := lam * Λ
    have ha0 : 0 < a := mul_pos (by linarith [hlam_lt_third]) hΛ
    have hb0 : 0 < b := mul_pos hlam_mem.1 hΛ
    have hba : b < a := by simp only [a, b]; nlinarith [hlam_lt_third, hΛ]
    -- Step 3a: Existence of unique root ρ₁ > 0 solving ρ₁ * logCosh((1 - lam) Λ / ρ₁) = logCosh a - logCosh b
    have htarget_pos : 0 < logCosh a - logCosh b := by
      unfold logCosh
      exact sub_pos.mpr (Real.log_lt_log (Real.cosh_pos b)
        (strictMonoOn_cosh_Ici (Set.mem_Ici.mpr hb0.le) (Set.mem_Ici.mpr ha0.le) hba))
    have htarget_lt : logCosh a - logCosh b < (1 - lam) * Λ := by
      -- Since (logCosh)' = tanh < 1, logCosh a - logCosh b < a - b = (1 - 3*lam)*Λ < (1 - lam)*Λ!
      have h1 : logCosh a - logCosh b < a - b := by
        have hm : StrictMonoOn (fun x : ℝ => x - logCosh x) (Set.Ici 0) := by
          apply strictMonoOn_of_deriv_pos (convex_Ici 0)
          · exact fun x _ => ((hasDerivAt_id' x).fun_sub (hasDerivAt_logCosh x)).continuousAt.continuousWithinAt
          · intro x hx
            rw [((hasDerivAt_id' x).fun_sub (hasDerivAt_logCosh x)).deriv]
            rw [sub_pos, Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]
            linarith [Real.exp_pos (-x)]
        have := hm (Set.mem_Ici.mpr hb0.le) (Set.mem_Ici.mpr ha0.le) hba
        linarith
      have : a - b = (1 - 3 * lam) * Λ := by simp only [a, b]; ring
      nlinarith [hlam_mem.1, hΛ]
    -- By IVT on ρ ↦ ρ * logCosh((1 - lam) Λ / ρ) = (1 - lam) Λ * Ψ((1 - lam) Λ / ρ):
    -- as ρ ↓ 0, Ψ → 1 so value → (1 - lam) Λ > target; as ρ → ∞, value → 0 < target!
    set c_s := (1 - lam) * Λ
    have hcs0 : 0 < c_s := mul_pos (by linarith [hlam_mem.2]) hΛ
    -- Pick ρ_hi large enough that ρ_hi * logCosh(c_s / ρ_hi) < target (using logCosh x ≤ x^2 / 2)
    set ρ_hi := max 1 (c_s ^ 2 / (logCosh a - logCosh b))
    have hρhi_pos : 0 < ρ_hi := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hval_hi : ρ_hi * logCosh (c_s / ρ_hi) < logCosh a - logCosh b := by
      have hlc := logCosh_le_half_sq_local (c_s / ρ_hi) (div_nonneg hcs0.le hρhi_pos.le)
      have h1 : ρ_hi * ((c_s / ρ_hi) ^ 2 / 2) = c_s ^ 2 / (2 * ρ_hi) := by field_simp [hρhi_pos.ne']
      have h2 : c_s ^ 2 / (2 * ρ_hi) < logCosh a - logCosh b := by
        rw [div_lt_iff₀ (by positivity)]
        have h3 : c_s ^ 2 / (logCosh a - logCosh b) ≤ ρ_hi := le_max_right _ _
        have h4 := (div_le_iff₀ htarget_pos).mp h3
        nlinarith [sq_pos_of_pos hcs0]
      nlinarith [mul_le_mul_of_nonneg_left hlc hρhi_pos.le]
    -- Pick ρ_lo small enough that ρ_lo * logCosh(c_s / ρ_lo) > target (using logCosh x ≥ x - ln 2)
    have hlc_lb : ∀ x : ℝ, x - Real.log 2 ≤ logCosh x := by
      intro x; unfold logCosh
      have h1 : Real.exp x / 2 ≤ Real.cosh x := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div (Real.exp_pos x).ne' (by norm_num), Real.log_exp] at h2
      exact h2
    set ρ_lo := min (ρ_hi / 2) ((c_s - (logCosh a - logCosh b)) / (2 * Real.log 2))
    have hρlo_pos : 0 < ρ_lo := lt_min (half_pos hρhi_pos) (div_pos (by linarith) (by positivity))
    have hρlo_le : ρ_lo ≤ ρ_hi := le_trans (min_le_left _ _) (half_le_self hρhi_pos.le)
    have hval_lo : logCosh a - logCosh b < ρ_lo * logCosh (c_s / ρ_lo) := by
      have h1 := mul_le_mul_of_nonneg_left (hlc_lb (c_s / ρ_lo)) hρlo_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hρlo_pos.ne'] at h1
      have h2 : ρ_lo * Real.log 2 ≤ (c_s - (logCosh a - logCosh b)) / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * Real.log 2)).mp
          (min_le_right (ρ_hi / 2) ((c_s - (logCosh a - logCosh b)) / (2 * Real.log 2)))
        linarith
      linarith
    have hcont_g : ContinuousOn (fun ρ : ℝ => ρ * logCosh (c_s / ρ)) (Set.Icc ρ_lo ρ_hi) := by
      intro ρ hρ
      have hρ0' : ρ ≠ 0 := (lt_of_lt_of_le hρlo_pos hρ.1).ne'
      have h1 : ContinuousAt (fun t : ℝ => c_s / t) ρ := continuousAt_const.div continuousAt_id hρ0'
      have h2 : ContinuousAt (fun t : ℝ => logCosh (c_s / t)) ρ :=
        (hasDerivAt_logCosh (c_s / ρ)).continuousAt.comp h1
      exact (continuousAt_id.mul h2).continuousWithinAt
    obtain ⟨ρ₁, hρ₁_mem, hρ₁_eq⟩ := intermediate_value_Icc' hρlo_le hcont_g ⟨hval_hi.le, hval_lo.le⟩
    dsimp only at hρ₁_eq
    have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le hρlo_pos hρ₁_mem.1
    -- Step 3b: Show ρ₁ > 1 - lam (in fact ρ₁ ≥ ρ₀ > 3 > 1 - lam)
    have hρ₀_gt_1 : 1 - lam ≤ ρ₀ / (1 + ρ₀) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + ρ₀)]; linarith
    have hρ₁_ge_1 : 1 - lam < ρ₁ := by
      -- Since ρ₀ / (1 + ρ₀) ≥ 1 - lam > 2/3, we have ρ₀ > 2! And ρ₁ ≥ ρ₀ by convexity of logCosh!
      have hρ₀_gt_2 : 2 < ρ₀ := by
        have h1 : 2 / 3 < 1 - lam := by linarith [hlam_lt_third]
        have h2 : 2 / 3 < ρ₀ / (1 + ρ₀) := lt_of_lt_of_le h1 hρ₀_gt_1
        rw [lt_div_iff₀ (by linarith : 0 < 1 + ρ₀)] at h2; linarith
      -- Show E₀(ρ₁) ≥ θ = E₀(ρ₀), hence ρ₁ ≥ ρ₀!
      have hconv : ConvexOn ℝ Set.univ logCosh := convexOn_logCosh
      have h1ρ₁ : 0 < 1 + ρ₁ := by linarith
      have hj := hconv.2 (Set.mem_univ b) (Set.mem_univ (c_s / ρ₁))
        (div_nonneg one_pos.le h1ρ₁.le) (div_nonneg hρ₁_pos.le h1ρ₁.le) (by field_simp [h1ρ₁.ne'])
      simp only [smul_eq_mul] at hj
      have harg : 1 / (1 + ρ₁) * b + ρ₁ / (1 + ρ₁) * (c_s / ρ₁) = Λ / (1 + ρ₁) := by
        simp only [b, c_s]; field_simp [h1ρ₁.ne', hρ₁_pos.ne']; ring
      rw [harg] at hj
      have hmul := mul_le_mul_of_nonneg_left hj h1ρ₁.le
      have hsimp : (1 + ρ₁) * (1 / (1 + ρ₁) * logCosh b + ρ₁ / (1 + ρ₁) * logCosh (c_s / ρ₁)) =
          logCosh b + ρ₁ * logCosh (c_s / ρ₁) := by field_simp [h1ρ₁.ne']
      rw [hsimp, hρ₁_eq] at hmul
      -- So (1 + ρ₁) logCosh(Λ/(1+ρ₁)) ≤ logCosh a = logCosh Λ - θ ln 2 = (1 + ρ₀) logCosh(Λ/(1+ρ₀))!
      have hθ_eq : logCosh Λ - logCosh a = θ * Real.log 2 := by
        have h := A_cut_eq_cosh hq0 (by linarith) lam
        rw [hlam_eq, L_bsc_eq_two_kappa, show (lam - 1 / 2) * (2 * Λ) = -a by simp [a]; ring,
          Real.cosh_neg] at h
        have h2sq : 2 * Real.sqrt ((1 - q) * q) = (Real.cosh Λ)⁻¹ :=
          eq_inv_of_mul_eq_one_left (two_sqrt_pq_mul_cosh_kappa hq0 (by linarith))
        rw [h2sq] at h
        have hlog := congr_arg log2 h
        rw [log2_two_rpow, log2_mul (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne', log2_inv] at hlog
        unfold log2 at hlog; unfold logCosh
        have := (div_eq_iff hlog2.ne').mp (show (Real.log (Real.cosh Λ) - Real.log (Real.cosh a)) / Real.log 2 = θ by
          rw [sub_div]; linarith)
        linarith
      have hE0_ge : θ ≤ E0_bsc q ρ₁ := by
        rw [E0_bsc_eq_B_func hq0 (by linarith) (by linarith)]
        unfold B_func
        rw [le_div_iff₀ hlog2]
        linarith
      have hρ₀_le_ρ₁ : ρ₀ ≤ ρ₁ := by
        by_contra hlt; push_neg at hlt
        have := E0_bsc_strictMono hq0 hq1 hρ₁_pos.le hρ0_pos.le hlt
        linarith
      linarith [hlam_mem.1]
    -- Step 3c: Letting s ↑ 1 - lam and ρ ↓ ρ₁ gives R_WC(θ) ≥ κ * θ / ρ₀ with κ = φ * ρ₀ / ρ₁!
    set w := 1 - 2 * lam + 2 * lam ^ 2
    have hw_pos : 0 < w := by simp only [w]; nlinarith [hlam_mem.1, hlam_lt_third, sq_nonneg lam]
    set φ := (1 - 2 * lam) * (1 - lam) / w
    have hφ_pos : 0 < φ := div_pos (mul_pos (by linarith [hlam_lt_third]) (by linarith [hlam_mem.2])) hw_pos
    have hφ_lt_1 : φ < 1 := by
      simp only [φ, w]; rw [div_lt_one hw_pos]; nlinarith [hlam_mem.1]
    set κ := φ * (ρ₀ / ρ₁)
    -- Show κ < 1 (since ρ₀ ≤ ρ₁ and φ < 1)
    have hκ_lt_1 : κ < 1 := by
      -- We already have ρ₀ ≤ ρ₁ from the same convexity argument; let's just note ρ₀ / ρ₁ ≤ 1 or prove it cleanly!
      have hρ₀_le_ρ₁ : ρ₀ ≤ ρ₁ := by
        have hconv : ConvexOn ℝ Set.univ logCosh := convexOn_logCosh
        have h1ρ₁ : 0 < 1 + ρ₁ := by linarith
        have hj := hconv.2 (Set.mem_univ b) (Set.mem_univ (c_s / ρ₁))
          (div_nonneg one_pos.le h1ρ₁.le) (div_nonneg hρ₁_pos.le h1ρ₁.le) (by field_simp [h1ρ₁.ne'])
        simp only [smul_eq_mul] at hj
        have harg : 1 / (1 + ρ₁) * b + ρ₁ / (1 + ρ₁) * (c_s / ρ₁) = Λ / (1 + ρ₁) := by
          simp only [b, c_s]; field_simp [h1ρ₁.ne', hρ₁_pos.ne']; ring
        rw [harg] at hj
        have hmul := mul_le_mul_of_nonneg_left hj h1ρ₁.le
        have hsimp : (1 + ρ₁) * (1 / (1 + ρ₁) * logCosh b + ρ₁ / (1 + ρ₁) * logCosh (c_s / ρ₁)) =
            logCosh b + ρ₁ * logCosh (c_s / ρ₁) := by field_simp [h1ρ₁.ne']
        rw [hsimp, hρ₁_eq] at hmul
        have hθ_eq : logCosh Λ - logCosh a = θ * Real.log 2 := by
          have h := A_cut_eq_cosh hq0 (by linarith) lam
          rw [hlam_eq, L_bsc_eq_two_kappa, show (lam - 1 / 2) * (2 * Λ) = -a by simp [a]; ring,
            Real.cosh_neg] at h
          have h2sq : 2 * Real.sqrt ((1 - q) * q) = (Real.cosh Λ)⁻¹ :=
            eq_inv_of_mul_eq_one_left (two_sqrt_pq_mul_cosh_kappa hq0 (by linarith))
          rw [h2sq] at h
          have hlog := congr_arg log2 h
          rw [log2_two_rpow, log2_mul (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne', log2_inv] at hlog
          unfold log2 at hlog; unfold logCosh
          have := (div_eq_iff hlog2.ne').mp (show (Real.log (Real.cosh Λ) - Real.log (Real.cosh a)) / Real.log 2 = θ by
            rw [sub_div]; linarith)
          linarith
        have hE0_ge : θ ≤ E0_bsc q ρ₁ := by
          rw [E0_bsc_eq_B_func hq0 (by linarith) (by linarith)]
          unfold B_func; rw [le_div_iff₀ hlog2]; linarith
        by_contra hlt; push_neg at hlt
        have := E0_bsc_strictMono hq0 hq1 hρ₁_pos.le hρ0_pos.le hlt
        linarith
      have : ρ₀ / ρ₁ ≤ 1 := (div_le_one hρ₁_pos).mpr hρ₀_le_ρ₁
      simp only [κ]; nlinarith
    -- Step 5: Show κ ≥ 1 - 3*lam using Step 4 (`monotoneOn_psi_ratio`)!
    have hκ_ge : 1 - 3 * lam ≤ κ := by
      set u := Λ / (1 + ρ₀)
      set y := (1 - lam) * Λ / ρ₁
      have hu0 : 0 < u := div_pos hΛ (by linarith)
      have hy0 : 0 < y := div_pos hcs0 hρ₁_pos
      have hρ_ratio : y / u ≤ ρ₀ / ρ₁ := by
        have heq : ρ₀ / ρ₁ = (ρ₀ / (1 + ρ₀)) * (y / ((1 - lam) * u)) := by
          simp only [u, y]; field_simp [hρ₁_pos.ne', (show 1 + ρ₀ ≠ 0 by linarith),
            (show 1 - lam ≠ 0 by linarith [hlam_mem.2]), hΛ.ne']
        rw [heq]
        have h1 : 1 ≤ (ρ₀ / (1 + ρ₀)) / (1 - lam) := (one_le_div (by linarith [hlam_mem.2])).mpr hρ₀_gt_1
        have h2 : (ρ₀ / (1 + ρ₀)) * (y / ((1 - lam) * u)) = ((ρ₀ / (1 + ρ₀)) / (1 - lam)) * (y / u) := by
          field_simp [(show 1 + ρ₀ ≠ 0 by linarith), (show 1 - lam ≠ 0 by linarith [hlam_mem.2]), hu0.ne']
        rw [h2]; exact le_mul_of_one_le_left (div_nonneg hy0.le hu0.le) h1
      set m := (1 - 3 * lam) / ((1 - lam) * (1 - 2 * lam))
      have hm0 : 0 < m := div_pos (by linarith [hlam_lt_third])
        (mul_pos (by linarith [hlam_mem.2]) (by linarith [hlam_lt_third]))
      have hmw_lt_1 : m * w < 1 := by
        simp only [m, w]
        rw [div_mul_eq_mul_div, div_lt_one (mul_pos (by linarith [hlam_mem.2]) (by linarith [hlam_lt_third]))]
        have hdiff : (1 - lam) * (1 - 2 * lam) - (1 - 3 * lam) * (1 - 2 * lam + 2 * lam ^ 2) =
            2 * lam * ((1 - 3 * lam) + 3 * lam ^ 2) := by ring
        nlinarith [hlam_mem.1, hlam_lt_third, sq_pos_of_pos hlam_mem.1]
      -- Compute Ψ(u) = (1 - 2*lam) * Ψ(a) and Ψ(y) > m * Ψ(u)
      have hΨu : psiFun u = (1 - 2 * lam) * psiFun a := by
        have hθ_eq : logCosh Λ - logCosh a = θ * Real.log 2 := by
          have h := A_cut_eq_cosh hq0 (by linarith) lam
          rw [hlam_eq, L_bsc_eq_two_kappa, show (lam - 1 / 2) * (2 * Λ) = -a by simp [a]; ring,
            Real.cosh_neg] at h
          have h2sq : 2 * Real.sqrt ((1 - q) * q) = (Real.cosh Λ)⁻¹ :=
            eq_inv_of_mul_eq_one_left (two_sqrt_pq_mul_cosh_kappa hq0 (by linarith))
          rw [h2sq] at h
          have hlog := congr_arg log2 h
          rw [log2_two_rpow, log2_mul (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne', log2_inv] at hlog
          unfold log2 at hlog; unfold logCosh
          have := (div_eq_iff hlog2.ne').mp (show (Real.log (Real.cosh Λ) - Real.log (Real.cosh a)) / Real.log 2 = θ by
            rw [sub_div]; linarith)
          linarith
        have hE0_eq : logCosh Λ - (1 + ρ₀) * logCosh u = θ * Real.log 2 := by
          have h := hρ0_eq
          rw [E0_bsc_eq_B_func hq0 (by linarith) (by linarith)] at h
          unfold B_func at h
          have := (div_eq_iff hlog2.ne').mp h
          simpa [u, Λ] using this
        have hlc_eq : (1 + ρ₀) * logCosh u = logCosh a := by linarith
        unfold psiFun
        simp only [u, a]
        have h1 : logCosh (Λ / (1 + ρ₀)) / (Λ / (1 + ρ₀)) = ((1 + ρ₀) * logCosh (Λ / (1 + ρ₀))) / Λ := by
          field_simp [hΛ.ne', (show 1 + ρ₀ ≠ 0 by linarith)]
        have h2 : (1 - 2 * lam) * (logCosh ((1 - 2 * lam) * Λ) / ((1 - 2 * lam) * Λ)) =
            logCosh ((1 - 2 * lam) * Λ) / Λ := by
          field_simp [hΛ.ne', (show 1 - 2 * lam ≠ 0 by linarith [hlam_lt_third])]
        rw [h1, h2]
        exact congr_arg (· / Λ) hlc_eq
      have hΨy_gt : m * psiFun u < psiFun y := by
        have hΨy : psiFun y = ((1 - 2 * lam) * psiFun a - lam * psiFun b) / (1 - lam) := by
          unfold psiFun
          have h1 : logCosh y / y = (ρ₁ * logCosh (c_s / ρ₁)) / ((1 - lam) * Λ) := by
            simp only [y, c_s]; field_simp [hρ₁_pos.ne', hΛ.ne', (show 1 - lam ≠ 0 by linarith [hlam_mem.2])]
          have h2 : (1 - 2 * lam) * (logCosh a / a) = logCosh a / Λ := by
            simp only [a]; field_simp [hΛ.ne', (show 1 - 2 * lam ≠ 0 by linarith [hlam_lt_third])]
          have h3 : lam * (logCosh b / b) = logCosh b / Λ := by
            simp only [b]; field_simp [hΛ.ne', hlam_mem.1.ne']
          rw [h1, h2, h3, hρ₁_eq, ← sub_div, div_div, mul_comm Λ (1 - lam)]
        have hΨb_lt : psiFun b < psiFun a := psiFun_strictMono hb0 ha0 hba
        rw [hΨy, hΨu]
        have h1ml : 0 < 1 - lam := by linarith [hlam_mem.2]
        rw [lt_div_iff₀ h1ml]
        have hm_eq : m * ((1 - 2 * lam) * psiFun a) * (1 - lam) = (1 - 3 * lam) * psiFun a := by
          have h1m2l : 1 - 2 * lam ≠ 0 := by linarith [hlam_lt_third]
          have hden : (1 - lam) * (1 - 2 * lam) ≠ 0 := mul_ne_zero h1ml.ne' h1m2l
          calc m * ((1 - 2 * lam) * psiFun a) * (1 - lam)
              = (1 - 3 * lam) * psiFun a * (((1 - lam) * (1 - 2 * lam)) / ((1 - lam) * (1 - 2 * lam))) := by
                  simp only [m]; ring
            _ = (1 - 3 * lam) * psiFun a := by rw [div_self hden, mul_one]
        rw [hm_eq]
        nlinarith [hlam_mem.1]
      -- Prove m * w * u ≤ y by contradiction using Step 4 (`monotoneOn_psi_ratio`)!
      have hy_ge : m * w * u ≤ y := by
        by_contra hlt; push_neg at hlt
        set x := m * w * u
        have hx0 : 0 < x := mul_pos (mul_pos hm0 hw_pos) hu0
        have hxu : x < u := by simp only [x]; nlinarith
        have hΨy_lt_Ψx : psiFun y < psiFun x := psiFun_strictMono hy0 hx0 hlt
        have hstep4 := monotoneOn_psi_ratio (Set.mem_Ioi.mpr hx0) (Set.mem_Ioi.mpr hu0) hxu.le
        dsimp only at hstep4
        set PiVal := psiFun u
        have hPi0 : 0 < PiVal := psiFun_pos hu0
        have hPi1 : PiVal < 1 := psiFun_lt_one hu0
        have hΨx1 : psiFun x < 1 := psiFun_lt_one hx0
        have hΨx_le : psiFun x ≤ m * w * PiVal / (1 - PiVal * (1 - m * w)) := by
          have h1 : psiFun x * (u * (1 - PiVal)) ≤ PiVal * (x * (1 - psiFun x)) :=
            (div_le_div_iff₀ (mul_pos hx0 (by linarith)) (mul_pos hu0 (by linarith))).mp hstep4
          have hx_eq : x = m * w * u := rfl
          rw [hx_eq] at h1
          have h2 : psiFun x * (1 - PiVal) ≤ PiVal * (m * w * (1 - psiFun x)) := by
            have : u * (psiFun x * (1 - PiVal)) ≤ u * (PiVal * (m * w * (1 - psiFun x))) := by linarith
            exact le_of_mul_le_mul_left this hu0
          have hden_pos : 0 < 1 - PiVal * (1 - m * w) := by nlinarith
          rw [le_div_iff₀ hden_pos]; linarith
        have hPi_lt : PiVal < 1 - 2 * lam := by
          rw [hΨu]
          have := psiFun_lt_one ha0
          nlinarith [show 0 < 1 - 2 * lam by linarith [hlam_lt_third]]
        have hPi_prod_lt : PiVal * (1 - m * w) < 1 - w := by
          have h1 : (1 - 2 * lam) * (1 - m * w) < 1 - w := by
            have heq : (1 - 2 * lam) * (1 - m * w) - (1 - w) =
                -(2 * lam ^ 2 * (1 - 2 * lam) / (1 - lam)) := by
              simp only [m, w]
              field_simp [(show 1 - lam ≠ 0 by linarith [hlam_mem.2]),
                (show 1 - 2 * lam ≠ 0 by linarith [hlam_lt_third])]
              ring
            have hpos : 0 < 2 * lam ^ 2 * (1 - 2 * lam) / (1 - lam) :=
              div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hlam_mem.1)) (by linarith [hlam_lt_third]))
                (by linarith [hlam_mem.2])
            linarith
          nlinarith [sub_pos.mpr hmw_lt_1]
        have hrhs_lt : m * w * PiVal / (1 - PiVal * (1 - m * w)) < m * PiVal := by
          have hden_pos : 0 < 1 - PiVal * (1 - m * w) := by linarith
          rw [div_lt_iff₀ hden_pos]
          nlinarith [mul_pos hm0 hPi0]
        linarith
      -- Conclude κ = φ * (ρ₀ / ρ₁) ≥ φ * (y / u) ≥ φ * (m * w) = 1 - 3*lam!
      have hφmw : φ * (m * w) = 1 - 3 * lam := by
        simp only [φ, m]
        field_simp [hw_pos.ne', (show 1 - lam ≠ 0 by linarith [hlam_mem.2]),
          (show 1 - 2 * lam ≠ 0 by linarith [hlam_lt_third])]
      have hmw_le_yu : m * w ≤ y / u := (le_div_iff₀ hu0).mpr hy_ge
      calc 1 - 3 * lam = φ * (m * w) := hφmw.symm
        _ ≤ φ * (y / u) := mul_le_mul_of_nonneg_left hmw_le_yu hφ_pos.le
        _ ≤ φ * (ρ₀ / ρ₁) := mul_le_mul_of_nonneg_left hρ_ratio hφ_pos.le
    -- Step 3d: Show κ * θ / ρ₀ ≤ R_WC_bsc q θ by taking s ↑ 1 - lam and ρ ↓ ρ₁!
    have hRWC_ge : κ * θ / ρ₀ ≤ R_WC_bsc q θ := by
      have hobj_lim : κ * θ / ρ₀ = (1 - 2 * lam) * θ / (ρ₁ * (1 - lam + lam ^ 2 / (1 - lam))) := by
        simp only [κ, φ, w]
        field_simp [hρ0_pos.ne', hρ₁_pos.ne', hw_pos.ne', (show 1 - lam ≠ 0 by linarith [hlam_mem.2])]
        ring
      rw [hobj_lim]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      -- First note B(ρ, 1 - lam) < 2^(-θ) for ANY ρ > ρ₁ (since ρ ↦ ρ * logCosh(c_s / ρ) is strictly decreasing!)
      have hB_strictAnti : ∀ ρ : ℝ, ρ₁ < ρ → B_cut q ρ (1 - lam) < (2 : ℝ) ^ (-θ) := by
        intro ρ hρgt
        have hρ0' : 0 < ρ := lt_trans hρ₁_pos hρgt
        have hmono := strictMonoOn_logCosh_div (Set.mem_Ioi.mpr (div_pos hcs0 hρ0'))
          (Set.mem_Ioi.mpr (div_pos hcs0 hρ₁_pos)) (div_lt_div_of_pos_left hcs0 hρ₁_pos hρgt)
        dsimp only at hmono
        have h1 : logCosh (c_s / ρ) / (c_s / ρ) = ρ * logCosh (c_s / ρ) / c_s := by field_simp [hcs0.ne', hρ0'.ne']
        have h2 : logCosh (c_s / ρ₁) / (c_s / ρ₁) = ρ₁ * logCosh (c_s / ρ₁) / c_s := by field_simp [hcs0.ne', hρ₁_pos.ne']
        rw [h1, h2, div_lt_div_iff_of_pos_right hcs0, hρ₁_eq] at hmono
        -- Connect to B_cut q ρ (1 - lam) < 2^(-θ)
        have hB_log : -log2 (B_cut q ρ (1 - lam)) =
            (logCosh Λ - logCosh b - ρ * logCosh (c_s / ρ)) / Real.log 2 := by
          rw [B_cut_eq_cosh hq0 (by linarith) hρ0' (1 - lam), L_bsc_eq_two_kappa]
          have ha1 : (1 - (1 - lam)) * (2 * Λ) / 2 = b := by simp only [b]; ring
          have ha2 : (1 - lam) * (2 * Λ) / (2 * ρ) = c_s / ρ := by simp only [c_s]; field_simp [hρ0'.ne']
          rw [ha1, ha2]
          have h2sq : 2 * Real.sqrt ((1 - q) * q) = (Real.cosh Λ)⁻¹ :=
            eq_inv_of_mul_eq_one_left (two_sqrt_pq_mul_cosh_kappa hq0 (by linarith))
          rw [h2sq, log2_mul (mul_ne_zero (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne')
            (Real.rpow_pos_of_pos (Real.cosh_pos _) _).ne',
            log2_mul (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne', log2_inv,
            log2_rpow (Real.cosh_pos _)]
          unfold log2 logCosh; field_simp [hlog2.ne']; ring
        have hθ_eq : logCosh Λ - logCosh a = θ * Real.log 2 := by
          have h := A_cut_eq_cosh hq0 (by linarith) lam
          rw [hlam_eq, L_bsc_eq_two_kappa, show (lam - 1 / 2) * (2 * Λ) = -a by simp [a]; ring,
            Real.cosh_neg] at h
          have h2sq : 2 * Real.sqrt ((1 - q) * q) = (Real.cosh Λ)⁻¹ :=
            eq_inv_of_mul_eq_one_left (two_sqrt_pq_mul_cosh_kappa hq0 (by linarith))
          rw [h2sq] at h
          have hlog := congr_arg log2 h
          rw [log2_two_rpow, log2_mul (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne', log2_inv] at hlog
          unfold log2 at hlog; unfold logCosh
          have := (div_eq_iff hlog2.ne').mp (show (Real.log (Real.cosh Λ) - Real.log (Real.cosh a)) / Real.log 2 = θ by
            rw [sub_div]; linarith)
          linarith
        have hlog_gt : θ < -log2 (B_cut q ρ (1 - lam)) := by
          rw [hB_log, lt_div_iff₀ hlog2]; linarith
        have h2pow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (show log2 (B_cut q ρ (1 - lam)) < -θ by linarith)
        have h2log : (2 : ℝ) ^ log2 (B_cut q ρ (1 - lam)) = B_cut q ρ (1 - lam) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          unfold log2; rw [mul_div_cancel₀ _ hlog2.ne', Real.exp_log (B_cut_pos hq0 (by linarith) hρ0' _)]
        rwa [h2log] at h2pow
      -- Pick ρ > ρ₁ close to ρ₁, then s < 1 - lam close to 1 - lam so B(ρ, s) < 2^(-θ) and A(s) < 2^(-θ)!
      have h1ml : 0 < 1 - lam := by linarith [hlam_mem.2]
      set c_d := 1 - lam + lam ^ 2 / (1 - lam)
      have hcd0 : 0 < c_d := add_pos h1ml (div_pos (sq_pos_of_pos hlam_mem.1) h1ml)
      set D₁ := ρ₁ * c_d
      have hD₁_pos : 0 < D₁ := mul_pos hρ₁_pos hcd0
      set N₁ := (1 - 2 * lam) * θ
      have hN₁_pos : 0 < N₁ := mul_pos (by linarith [hlam_lt_third]) hθ0
      -- Continuity of (ρ, s) ↦ N₁ / (ρ * (1 - lam + lam^2 / s)) at (ρ₁, 1 - lam):
      -- first pick ρ > ρ₁ so N₁ / (ρ * c_d) > N₁ / D₁ - ε / 2
      set δ_ρ := ε * D₁ ^ 2 / (2 * N₁ * c_d + 1)
      have hδρ0 : 0 < δ_ρ := div_pos (mul_pos hε (sq_pos_of_pos hD₁_pos)) (by positivity)
      set ρ := ρ₁ + δ_ρ
      have hρ_gt : ρ₁ < ρ := by linarith
      have hρ0' : 0 < ρ := lt_trans hρ₁_pos hρ_gt
      have hB_lt_1ml : B_cut q ρ (1 - lam) < (2 : ℝ) ^ (-θ) := hB_strictAnti ρ hρ_gt
      -- Now s ↦ B_cut q ρ s is continuous at 1 - lam, and s ↦ N₁ / (ρ * (1 - lam + lam^2 / s)) is continuous at 1 - lam!
      have hcontB : ContinuousAt (fun s : ℝ => B_cut q ρ s) (1 - lam) := by
        have heq : B_cut q ρ = fun s => 2 * Real.sqrt ((1 - q) * q) *
            Real.cosh ((1 - s) * L_bsc q / 2) * (Real.cosh (s * L_bsc q / (2 * ρ))) ^ ρ :=
          funext fun s => B_cut_eq_cosh hq0 (by linarith) hρ0' s
        rw [heq]
        have h1 : ContinuousAt (fun s : ℝ => Real.cosh ((1 - s) * L_bsc q / 2)) (1 - lam) :=
          (Real.continuous_cosh.comp (((continuous_const.sub continuous_id).mul continuous_const).div_const 2)).continuousAt
        have h2 : ContinuousAt (fun s : ℝ => (Real.cosh (s * L_bsc q / (2 * ρ))) ^ ρ) (1 - lam) :=
          ((Real.continuous_cosh.comp ((continuous_id.mul continuous_const).div_const (2 * ρ))).continuousAt).rpow_const
            (Or.inl (Real.cosh_pos _).ne')
        exact (continuousAt_const.mul h1).mul h2
      obtain ⟨δ_B, hδB0, hδB⟩ := Metric.continuousAt_iff.mp hcontB
        ((2 : ℝ) ^ (-θ) - B_cut q ρ (1 - lam)) (sub_pos.mpr hB_lt_1ml)
      let f_s : ℝ → ℝ := fun s => N₁ / (ρ * (1 - lam + lam ^ 2 / s))
      have hcont_f : ContinuousAt f_s (1 - lam) := by
        refine continuousAt_const.div ?_ (mul_pos hρ0' hcd0).ne'
        exact continuousAt_const.mul (continuousAt_const.add
          (continuousAt_const.div continuousAt_id h1ml.ne'))
      obtain ⟨δ_f, hδf0, hδf⟩ := Metric.continuousAt_iff.mp hcont_f (ε / 2) (half_pos hε)
      set δ_s := min (min (δ_B / 2) (δ_f / 2)) ((1 - 2 * lam) / 2)
      have hδs0 : 0 < δ_s := lt_min (lt_min (half_pos hδB0) (half_pos hδf0)) (half_pos (by linarith [hlam_lt_third]))
      set s := (1 - lam) - δ_s
      have hs_gt_lam : lam < s := by
        have : δ_s ≤ (1 - 2 * lam) / 2 := min_le_right _ _
        linarith
      have hs_lt_1ml : s < 1 - lam := by linarith
      have hs0' : 0 < s := lt_trans hlam_mem.1 hs_gt_lam
      have hs1' : s < 1 := by linarith [hlam_mem.1]
      have hs_le' : s ≤ min ρ 1 := le_min (by linarith) hs1'.le
      have hA_lt : A_cut q s < (2 : ℝ) ^ (-θ) := by
        rw [← hlam_eq]
        rcases le_total s (1 / 2) with hhalf | hhalf
        · exact A_cut_strictAntiOn_left hq0 hq1 ⟨hlam_mem.1.le, hlam_mem.2.le⟩ ⟨hs0'.le, hhalf⟩ hs_gt_lam
        · rw [← A_cut_symm q s]
          exact A_cut_strictAntiOn_left hq0 hq1 ⟨hlam_mem.1.le, hlam_mem.2.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hB_lt : B_cut q ρ s < (2 : ℝ) ^ (-θ) := by
        have hdist : dist s (1 - lam) < δ_B := by
          rw [Real.dist_eq, show s - (1 - lam) = -δ_s by simp [s], abs_neg, abs_of_pos hδs0]
          have h1 : δ_s ≤ min (δ_B / 2) (δ_f / 2) := min_le_left _ _
          have h2 : min (δ_B / 2) (δ_f / 2) ≤ δ_B / 2 := min_le_left _ _
          linarith
        have h := hδB hdist
        rw [Real.dist_eq, abs_lt] at h; linarith
      have hθE : θ < E_cut q ρ s := by
        unfold E_cut
        have hlog := log2_lt_log2 (lt_max_of_lt_left (A_cut_pos hq0 (by linarith) s)) (max_lt hA_lt hB_lt)
        rw [log2_two_rpow] at hlog; linarith
      have hmem : N₁ / (ρ * (1 - lam + lam ^ 2 / s) - lam ^ 2) ≤ R_WC_bsc q θ :=
        le_csSup hRWC_bdd ⟨ρ, s, hρ0', hs0', hs_le', hθE, rfl⟩
      -- Dropping -lam^2 in denominator decreases the fraction!
      have hdrop : f_s s ≤ N₁ / (ρ * (1 - lam + lam ^ 2 / s) - lam ^ 2) := by
        have hden_pos : 0 < ρ * (1 - lam + lam ^ 2 / s) - lam ^ 2 := by
          have hsρ' : s ≤ ρ := le_trans hs_le' (min_le_left _ _)
          have hge1 : 1 ≤ ρ / s := (one_le_div hs0').mpr hsρ'
          have heq : ρ * (1 - lam + lam ^ 2 / s) - lam ^ 2 = ρ * (1 - lam) + lam ^ 2 * (ρ / s - 1) := by
            field_simp [hs0'.ne']; ring
          rw [heq]; nlinarith [mul_pos hρ0' h1ml, sq_nonneg lam]
        exact div_le_div_of_nonneg_left hN₁_pos.le hden_pos (by nlinarith [sq_nonneg lam])
      have hfs_close : f_s (1 - lam) - ε / 2 < f_s s := by
        have hdist : dist s (1 - lam) < δ_f := by
          rw [Real.dist_eq, show s - (1 - lam) = -δ_s by simp [s], abs_neg, abs_of_pos hδs0]
          have h1 : δ_s ≤ min (δ_B / 2) (δ_f / 2) := min_le_left _ _
          have h2 : min (δ_B / 2) (δ_f / 2) ≤ δ_f / 2 := min_le_right _ _
          linarith
        have h := hδf hdist
        rw [Real.dist_eq, abs_lt] at h; linarith
      have hρ_close : N₁ / D₁ - ε / 2 ≤ f_s (1 - lam) := by
        have hfs_eq : f_s (1 - lam) = N₁ / ((ρ₁ + δ_ρ) * c_d) := rfl
        rw [hfs_eq]
        have hdiff : N₁ / (ρ₁ * c_d) - N₁ / ((ρ₁ + δ_ρ) * c_d) =
            N₁ * δ_ρ / (ρ₁ * (ρ₁ + δ_ρ) * c_d) := by
          field_simp [hρ₁_pos.ne', hcd0.ne', (show ρ₁ + δ_ρ ≠ 0 by linarith)]; ring
        have hle : N₁ * δ_ρ / (ρ₁ * (ρ₁ + δ_ρ) * c_d) ≤ ε / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : δ_ρ * (2 * N₁ * c_d + 1) = ε * D₁ ^ 2 :=
            div_mul_cancel₀ _ (by positivity : 2 * N₁ * c_d + 1 ≠ 0)
          have hD_sq : D₁ ^ 2 = ρ₁ ^ 2 * c_d ^ 2 := by simp only [D₁]; ring
          rw [hD_sq] at h1
          have h2 : 2 * N₁ * δ_ρ * c_d ≤ ε * (ρ₁ ^ 2 * c_d ^ 2) := by nlinarith [hδρ0]
          have h3 : 2 * N₁ * δ_ρ ≤ ε * ρ₁ ^ 2 * c_d := by
            have : c_d * (2 * N₁ * δ_ρ) ≤ c_d * (ε * ρ₁ ^ 2 * c_d) := by linarith
            exact le_of_mul_le_mul_left this hcd0
          have h4 : ρ₁ ^ 2 ≤ ρ₁ * (ρ₁ + δ_ρ) := by nlinarith [hρ₁_pos, hδρ0]
          have h5 : ε * ρ₁ ^ 2 * c_d ≤ ε * (ρ₁ * (ρ₁ + δ_ρ)) * c_d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hε.le) hcd0.le
          linarith
        have hD_eq : N₁ / D₁ = N₁ / (ρ₁ * c_d) := rfl
        rw [hD_eq]; linarith
      linarith
    refine ⟨hkappa_red κ hκ_ge hκ_lt_1 hRWC_ge,
      lt_of_lt_of_le (div_pos (mul_pos (by linarith : 0 < κ) hθ0) hρ0_pos) hRWC_ge, ?_⟩
    intro hθ3
    have h3 : ρ₀ ≤ 3 := by
      by_contra! hgt
      have := E0_bsc_strictMono hq0 hq1 (by norm_num : (0 : ℝ) ≤ 3) hρ0_pos.le hgt
      linarith
    have hAB := (gallager_tilt_strict_lt hq0 hq1 hρ0_pos h3).1
    rw [(gallager_tilt_strict_lt hq0 hq1 hρ0_pos h3).2.1, hρ0_eq, ← hlam_eq,
      ← A_cut_symm q (ρ₀ / (1 + ρ₀)), show 1 - ρ₀ / (1 + ρ₀) = 1 / (1 + ρ₀) by
        field_simp [show 0 < 1 + ρ₀ by linarith]; ring] at hAB
    have hle : 1 / (1 + ρ₀) ≤ lam := (div_le_iff₀ (by linarith)).mpr hcase
    exact False.elim (hAB.not_ge ((A_cut_strictAntiOn_left hq0 hq1).antitoneOn
      ⟨by positivity, by linarith⟩ ⟨hlam_mem.1.le, hlam_mem.2.le⟩ hle))

theorem R_BZH_lt_R_WC {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hθ0 : 0 < θ) (hθF : θ < F3_bsc q) :
    R_BZH_bsc q θ < R_WC_bsc q θ :=
  (stack_bounds hq0 hq1 hθ0 hθF).1

theorem focusing_ratio {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hθ0 : 0 < θ) (hθ3 : θ ≤ E0_bsc q 3) :
    (1 - 2 * lambda2_bsc q θ) / (1 - lambda2_bsc q θ + (lambda2_bsc q θ)^2) *
      C_focus q θ ≤ R_WC_bsc q θ := by
  obtain ⟨hp, he⟩ := rhoStar_spec hq0 hq1
  have hθF : θ < F3_bsc q := by
    rw [← he]
    exact hθ3.trans_lt (E0_bsc_strictMono hq0 hq1 (by norm_num : (0 : ℝ) ≤ 3) hp.le
      (by linarith [(rhoStar_gt_max hq0 hq1).1]))
  exact (stack_bounds hq0 hq1 hθ0 hθF).2.2 hθ3

/-- Theorem 6(b). A coarser rational lower bound on tanh avoids decimal estimates. -/
theorem stack_slope_dominance {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    max 8 (L_bsc q / 2 - 1) < rhoStar_bsc q ∧
    5 * (L_bsc q)^2 / (54 * F3_bsc q * Real.log 2) < rhoStar_bsc q ∧
    rhoStar_bsc q = F3_bsc q / R_0_bsc q := by
  obtain ⟨h8, hL⟩ := rhoStar_gt_max hq0 hq1
  have hF := F3_bsc_pos hq0 hq1
  refine ⟨max_lt h8 hL, ?_, by unfold R_0_bsc; field_simp⟩
  set x := kappa q / 3
  have hx : 0 < x := div_pos (kappa_pos hq0 hq1) (by norm_num)
  have hLx : L_bsc q = 6 * x := by rw [L_bsc_eq_two_kappa]; unfold x; ring
  have ht : x / (1 + x) ≤ Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh, div_le_div_iff₀ (by positivity) (Real.cosh_pos _),
      Real.sinh_eq, Real.cosh_eq]
    apply le_of_mul_le_mul_left _ (Real.exp_pos x)
    have he := Real.add_one_le_exp (x + x)
    rw [Real.exp_add] at he
    have he' : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [congrArg (fun z : ℝ => x * z) he']
  have hm : StrictMono Real.tanh := strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_tanh z).deriv]; exact inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos z))
  have hxk : x < kappa q := by unfold x; linarith [kappa_pos hq0 hq1]
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope logCosh Real.tanh hxk
    (fun u _ => (hasDerivAt_logCosh u).continuousAt.continuousWithinAt) (fun u _ => hasDerivAt_logCosh u)
  have h := ht.trans_lt (hm hc.1)
  rw [hs, div_lt_div_iff₀ (by positivity) (sub_pos.mpr hxk)] at h
  have hl := log2_pos_denom
  have hFx : F3_bsc q * Real.log 2 = logCosh (kappa q) - logCosh x := by
    rw [F3_bsc_eq_logCosh hq0 (by linarith), div_mul_cancel₀ _ hl.ne']
  refine lt_trans (b := (5 / 3 : ℝ) * (1 + x)) ?_ (by linarith)
  rw [div_lt_iff₀ (by positivity), mul_assoc (54 : ℝ), hFx, hLx]
  linarith [show x * (kappa q - x) = 2 * x^2 by unfold x; ring]

/-- Theorem 7(b), scalar prefix transform on an arbitrary interval. -/
noncomputable def prefixTransform (U : ℝ → ℝ) (R : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r < R ∧ v = R / (R - r) * U r }

theorem prefixTransform_flat {U : ℝ → ℝ} {F R₁ K R : ℝ}
    (hK : 0 < K) (hU : U 0 ≤ F) (hline : ∀ r ∈ Set.Icc 0 R₁, F - K * r ≤ U r)
    (hR : 0 < R) (hmax : R ≤ min R₁ (F / K)) :
    prefixTransform U R = U 0 := by
  obtain ⟨hR₁, hF⟩ := le_min_iff.mp hmax
  have hKF := (le_div_iff₀ hK).mp hF
  refine IsLeast.csInf_eq ?_
  constructor
  · exact ⟨0, le_rfl, hR, by rw [sub_zero, div_self hR.ne', one_mul]⟩
  · rintro v ⟨r, hr, hrR, rfl⟩
    refine hU.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hrR)]
    linarith [mul_le_mul_of_nonneg_left (hline r ⟨hr, hrR.le.trans hR₁⟩) hR.le,
      mul_le_mul_of_nonneg_left hKF hr]

end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
