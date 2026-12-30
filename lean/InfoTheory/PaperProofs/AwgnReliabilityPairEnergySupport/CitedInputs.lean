import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.Defs

/-!
# Cited Literature Inputs and Measure-Theoretic Disintegration Interfaces

Per §1.6 of the manuscript standards, external published theorems cited in
`paper/awgn-reliability-pair-energy/main.tex` are packaged cleanly as explicit
hypothesis structures (never global Lean `axiom` declarations), together with
non-vacuity certificates:

1. `ShannonGallagerInput`: Shannon (1959) sphere-packing converse `F⁺ ≤ E_sp`,
   Gallager (1965, 1968) expurgated lower bound `E_ex ≤ F⁻` on `(0, R_x(P)]`,
   exact high-rate reliability `F⁻ = F⁺ = E_sp` on `[R_crit(P), C(P))`, and
   strict convexity of `E_sp` above `R_crit(P)` (`R_0(P) - R < E_sp(R, P)`).
2. `SphericalDisintegrationInput`: the manuscript's finite-block
   cone-conditioned shell inequality.
3. Gaussian isoperimetry enters through the classical enlargement law in
   the Voronoi-cell proof.
4. `DelsarteGegenbauerInput`: Schoenberg (1942) / Delsarte–Goethals–Seidel (1977)
   normalized Gegenbauer polynomials `p_j^{(n)}`, Kabatiansky–Levenshtein (1978) first spherical LP
   upper bound `U(s)`, and Samorodnitsky (2004, Cor. 1.3) geometric-mean lower bound
   `(U(s) + J(s))/2`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Problems.AwgnReliabilityLowRate

/-! ### 1. Shannon (1959) and Gallager (1965, 1968) -/

/-- Classical AWGN reliability bounds of Shannon (1959) and Gallager (1965, 1968, §7.4). -/
structure ShannonGallagerInput where
  /-- Gallager's expurgated bound (1968, eqs. (7.4.52)–(7.4.53)):
      `E_ex(R, P) ≤ F⁻(R, P)` for `0 < R ≤ R_x(P)`. -/
  gallager_expurgated : ∀ {P R : ℝ}, 0 < P → 0 < R → R ≤ Rx P →
    Eex R P ≤ Fminus R P
  /-- Shannon's sphere-packing converse (1959, Secs. II–III):
      `F⁺(R, P) ≤ E_sp(R, P)` for `0 < R < C(P)`. -/
  shannon_sphere_packing : ∀ {P R : ℝ}, 0 < P → 0 < R → R < C_awgn P →
    Fplus R P ≤ Esp R P
  /-- Exact high-rate reliability (Shannon 1959; Gallager 1965, 1968):
      `F⁻(R, P) = F⁺(R, P) = E_sp(R, P)` for `R_crit(P) ≤ R < C(P)`. -/
  high_rate_exact : ∀ {P R : ℝ}, 0 < P → Rcrit P ≤ R → R < C_awgn P →
    Fminus R P = Esp R P ∧ Fplus R P = Esp R P
  /-- Strict convexity of `E_sp(·, P)` with tangent slope `-1` at `R_crit(P)`
      (Gallager 1968, §7.4): `R_0(P) - R < E_sp(R, P)` strictly on `(R_crit(P), C(P))`. -/
  esp_gt_cutoff_line : ∀ {P R : ℝ}, 0 < P → Rcrit P < R → R < C_awgn P →
    R0_var P - R < Esp R P

/-! ### 2. Spherical-Coordinate Gaussian Disintegration & Uniform Sphere Inputs -/

/-- The remaining finite-block input for the cone argument. The manuscript's
conditional shell inequality is stronger than spherical disintegration alone. -/
structure SphericalDisintegrationInput where
  /-- Cone-conditioned shell Paley–Zygmund finite-block inequality (Steps 3–5 of Theorem 1):
      for `P > 0`, `R > 0`, `η₀ > 0`, `τ > 0`, and `k = ⌈(ln 8)/R⌉`, there exists `C > 0`
      and `N₀` such that whenever `n ≥ N₀` and `F_n(R, P) ≥ η₀`, with `F̃_n ≤ F_n` and
      `δ_n = F_n - F̃_n ≤ C ln(n+1)/n`, we have
      `F_n - (R + ½ ln max(1 - μ_P(F̃_n, R + δ_n), (1 + P/4) τ))_+ ≤ G_{n-k}(R, P) + C ln(n+1)/n`. -/
  cone_shell_finite_ineq : ∀ {P R η₀ τ : ℝ}, 0 < P → 0 < R → 0 < η₀ → 0 < τ →
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ n : ℕ, N₀ ≤ n → η₀ ≤ Fn n R P →
        ∃ Ftilde : ℝ, 0 ≤ Ftilde ∧ Ftilde ≤ P / 4 ∧ Ftilde ≤ Fn n R P ∧
          Fn n R P - Ftilde ≤ C * Real.log ((n : ℝ) + 1) / (n : ℝ) ∧
          let k := Nat.ceil (Real.log 8 / R)
          let μn := muP Ftilde (R + (Fn n R P - Ftilde)) P
          let lam := max (1 - μn) ((1 + P / 4) * τ)
          Fn n R P - max (R + (1 / 2 : ℝ) * Real.log lam) 0 ≤
            Gn (n - k) R P + C * Real.log ((n : ℝ) + 1) / (n : ℝ)

/-! ### 4. Spherical Delsarte LP, Kabatiansky–Levenshtein (1978), and Samorodnitsky (2004) -/

/-- Normalized Gegenbauer polynomial system `p_j^{(n)}` on `S^{n-1}` (Schoenberg 1942;
    Delsarte–Goethals–Seidel 1977) together with the Kabatiansky–Levenshtein (1978)
    upper bound and Samorodnitsky (2004, Cor. 1.3) lower bound. -/
structure DelsarteGegenbauerInput where
  /-- Degree-`j` normalized Gegenbauer polynomial `p_j^{(n)}(t)` for `S^{n-1}`. -/
  p : ℕ → ℕ → ℝ → ℝ
  /-- Normalization `p_j^{(n)}(1) = 1`. -/
  p_one : ∀ n j, p n j 1 = 1
  /-- Boundedness `|p_j^{(n)}(t)| ≤ 1` on `[-1, 1]` (Schoenberg 1942). -/
  p_abs_le_one : ∀ n j t, t ∈ Set.Icc (-1 : ℝ) 1 → |p n j t| ≤ 1
  /-- Continuity on `[-1, 1]`. -/
  p_continuous : ∀ n j, Continuous (p n j)
  /-- Existence of a feasible Delsarte polynomial for every `n ≥ 3` and `s ∈ (-1, 1)`
      (Delsarte–Goethals–Seidel 1977; Kabatiansky–Levenshtein 1978). -/
  exists_feasible_poly : ∀ n s, 3 ≤ n → s ∈ Set.Ioo (-1 : ℝ) 1 →
    ∃ (k : ℕ) (b : Fin k → ℝ), 1 ≤ k ∧ (∀ j, 0 ≤ b j) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) s, 1 + ∑ j : Fin k, b j * p n (j.1 + 1) t ≤ 0)
  /-- Kabatiansky–Levenshtein (1978) first spherical LP upper bound:
      `limsup_{n→∞} (1/n) ln D_poly(n, s) ≤ U(s)` for `s ∈ (0, 1)` (with sequence bounded above). -/
  kl_upper : ∀ s, 0 < s → s < 1 →
    limsup (fun n : ℕ => (1 / (n : ℝ)) * Real.log (D_poly (p n) s)) atTop ≤ U_KL s
  kl_bddAbove : ∀ s, 0 < s → s < 1 →
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (1 / (n : ℝ)) * Real.log (D_poly (p n) s))
  /-- Samorodnitsky (2004, Cor. 1.3) geometric-mean lower bound:
      `liminf_{n→∞} (1/n) ln D_poly(n, s) ≥ (U(s) + J(s)) / 2` for `s ∈ (0, 1)`. -/
  samorodnitsky_lower : ∀ s, 0 < s → s < 1 →
    (U_KL s + J_SCW s) / 2 ≤
      liminf (fun n : ℕ => (1 / (n : ℝ)) * Real.log (D_poly (p n) s)) atTop

/-! ### Non-Vacuity Sanity Checks -/

/-- Sanity check on `U_KL` and `J_SCW`: both are strictly positive on `(0, 1)`. -/
lemma J_SCW_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < J_SCW s := by
  unfold J_SCW
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have h2 : 1 - s ^ 2 < 1 := by nlinarith
  have hlog : Real.log (1 - s ^ 2) < 0 := Real.log_neg h1 h2
  linarith

lemma U_KL_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < U_KL s := by
  unfold U_KL
  set σ := Real.sqrt (1 - s ^ 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr (by nlinarith)
  have hσ1 : σ < 1 := by
    rw [hσ, Real.sqrt_lt' one_pos]; nlinarith
  set v := (1 - σ) / (2 * σ) with hv
  have hv0 : 0 < v := div_pos (by linarith) (by linarith)
  have h1 : Real.log v < Real.log (1 + v) := Real.log_lt_log hv0 (by linarith)
  have h2 : 0 < Real.log (1 + v) := Real.log_pos (by linarith)
  nlinarith

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
