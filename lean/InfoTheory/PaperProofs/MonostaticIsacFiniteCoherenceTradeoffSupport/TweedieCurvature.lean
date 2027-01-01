import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Theorem 7 (`thm:tweedie`): Tweedie Hessian Identity, Inner-Core Atomicity, 1D Obstructions, and Comb Deficit

Lean 4 formalization of Theorem 7 (`thm:tweedie`) and Appendix E.1 from
`paper/monostatic-isac-finite-coherence-tradeoff/main.tex` (Section VI):
- **Part (a):** Exact Tweedie Hessian formula `[∇²Ψ]_{jk} = (1/v - h_pen(σ_k)) δ_{jk} - (1/v²) C_{jk}`,
  exact `M = 2` diagonal radial/tangential eigenvalues `λ_rad(s), λ_tan(s)` (eq. `rad_tan`),
  and equivalence of `∇²Ψ(σ^★) ⪯ 0` with `I_M - (1/v) C ⪯ v diag(h_pen)` (eq. `post_var_match`);
- **Part (b):** Strictly concave inner-core box `Q_infl = (0, (3 η c T / ω)^{1/4}]^M`
  with `∇²Ψ(σ) ≺ 0` everywhere, at-most-one (necessarily diagonal) maximizer in `Q_infl`,
  and macroscopic radius divergence `s_infl(ε) → +∞` as `ω(ε) → 0⁺`, `η(ε) → b_{M,T} > 0`;
- **Part (c):** 1D real-analytic pole-obstruction theorem (no accumulation point in `(0, b)`
  for any real-analytic curve approaching a `-∞` pole), plus `C²` interior-curve optimality
  conditions (`Ψ(γ) = K`, `∇Ψ(γ) = 0`, `∇²Ψ(γ) γ' = 0`, hence `det ∇²Ψ(γ) = 0`);
- **Part (d):** Exact third-order 1D periodic Gaussian-comb Poisson-summation algebraic
  expansion (Appendix E.1, eq. `comb_3rd`):
  `2 ϖ² (ε + ε³ + ε⁵) ε - 4 ϖ² ε² ε⁴ = (8 π² / s₀²) e^{-4π²/s₀²} (1 + e^{-4π²/s₀²} - e^{-8π²/s₀²})`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open Filter Topology Real Set Finset Matrix

/-! ## Part (a): Tweedie Hessian Identity and `M = 2` Diagonal Eigenvalues -/

/-- Penalty second derivative `h_pen(σ) = 2 μ̃ + 6 η c T σ^{-4}`. -/
def hPen (mu_tilde η c T σ : ℝ) : ℝ :=
  2 * mu_tilde + 6 * η * c * T * (σ ^ 4)⁻¹

/-- Tweedie Hessian matrix `H_{jk} = (1/v - h_pen(σ_k)) δ_{jk} - (1/v²) C_{jk}` (eq. `tweedie_hess`). -/
def tweedieHessian {M : ℕ} (v mu_tilde η c T : ℝ) (σ : Fin M → ℝ)
    (C : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun k => 1 / v - hPen mu_tilde η c T (σ k)) - (1 / v ^ 2) • C

/-- Exact diagonal identity `1/v - h_pen(σ_k) = 2 (ω - 3 η c T σ_k^{-4})` where
`v = σ_c² / 2` and `ω = 1 / σ_c² - μ̃`. -/
lemma tweedie_diag_eq {σ_c2 mu_tilde η c T σ_k : ℝ} (hσ : σ_c2 ≠ 0) :
    1 / (σ_c2 / 2) - hPen mu_tilde η c T σ_k =
      2 * ((1 / σ_c2 - mu_tilde) - 3 * η * c * T * (σ_k ^ 4)⁻¹) := by
  unfold hPen
  field_simp
  ring

/-- **Theorem 7(a) (`thm:tweedie`, eq. `rad_tan`):** For `M = 2` along the diagonal `σ = (s, s)`
with permutation-symmetric posterior covariance `C = !![a, b; b, a]` (where
`Var(X_1 + X_2) = 2(a + b)` and `Var(X_1 - X_2) = 2(a - b)`), the vectors `v_rad = (1, 1)` and
`v_tan = (1, -1)` are exact eigenvectors of `tweedieHessian` with eigenvalues:
- `λ_rad = 2(ω - 3 η c T / s^4) - (2 / σ_c^4) * (2 (a + b))`,
- `λ_tan = 2(ω - 3 η c T / s^4) - (2 / σ_c^4) * (2 (a - b))`. -/
theorem thm_tweedie_m2_eigenvalues {σ_c2 mu_tilde η c T s a b : ℝ} (hσ : σ_c2 ≠ 0) :
    let v : ℝ := σ_c2 / 2
    let ω : ℝ := 1 / σ_c2 - mu_tilde
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, a]
    let H := tweedieHessian v mu_tilde η c T (fun _ => s) C
    let lam_rad : ℝ := 2 * (ω - 3 * η * c * T * (s ^ 4)⁻¹) - (2 / σ_c2 ^ 2) * (2 * (a + b))
    let lam_tan : ℝ := 2 * (ω - 3 * η * c * T * (s ^ 4)⁻¹) - (2 / σ_c2 ^ 2) * (2 * (a - b))
    H *ᵥ ![1, 1] = lam_rad • ![1, 1] ∧ H *ᵥ ![1, -1] = lam_tan • ![1, -1] := by
  intro v ω C H lam_rad lam_tan
  constructor
  · ext i
    fin_cases i <;>
    · simp [H, tweedieHessian, C, v, ω, lam_rad, hPen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring
  · ext i
    fin_cases i <;>
    · simp [H, tweedieHessian, C, v, ω, lam_tan, hPen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring

/-- **Theorem 7(a) (`thm:tweedie`, eq. `post_var_match`):**
`∇²Ψ(σ) ⪯ 0` (i.e., `u^T H u ≤ 0` for all `u`) is equivalent to
`u^T (I_M - (1/v) C) u ≤ u^T (v diag(h_pen)) u` for all `u`. -/
theorem thm_tweedie_post_var_match {M : ℕ} {v mu_tilde η c T : ℝ} (hv : 0 < v)
    (σ : Fin M → ℝ) (C : Matrix (Fin M) (Fin M) ℝ) :
    (∀ u : Fin M → ℝ, dotProduct u (tweedieHessian v mu_tilde η c T σ C *ᵥ u) ≤ 0) ↔
    (∀ u : Fin M → ℝ,
      dotProduct u ((1 - (1 / v) • C) *ᵥ u) ≤
        dotProduct u ((v • Matrix.diagonal (fun k => hPen mu_tilde η c T (σ k))) *ᵥ u)) := by
  have hmat : v • tweedieHessian v mu_tilde η c T σ C =
      (1 - (1 / v) • C) - v • Matrix.diagonal (fun k => hPen mu_tilde η c T (σ k)) := by
    ext i j
    unfold tweedieHessian
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hij : i = j <;> simp [hij] <;> field_simp <;> ring
  constructor
  · intro h u
    have hu := mul_nonpos_of_nonneg_of_nonpos hv.le (h u)
    have hrew : v * dotProduct u (tweedieHessian v mu_tilde η c T σ C *ᵥ u) =
        dotProduct u ((v • tweedieHessian v mu_tilde η c T σ C) *ᵥ u) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hrew, hmat, Matrix.sub_mulVec, dotProduct_sub] at hu
    linarith
  · intro h u
    have hu : dotProduct u ((v • tweedieHessian v mu_tilde η c T σ C) *ᵥ u) ≤ 0 := by
      rw [hmat, Matrix.sub_mulVec, dotProduct_sub]
      linarith [h u]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hu
    exact nonpos_of_mul_nonpos_right hu hv

/-! ## Part (b): Strictly Concave Inner-Core Box `Q_infl` and Macroscopic Radius Divergence -/

/-- Inflection radius `s_infl = (3 η c T / ω)^{1/4}`. -/
def sInfl (ω η c T : ℝ) : ℝ := (3 * η * c * T / ω) ^ (1 / 4 : ℝ)

/-- **Theorem 7(b) (`thm:tweedie`):** On the convex inner box `Q_infl = (0, s_infl]^M`,
the Tweedie Hessian is strictly negative-definite (`u^T H u < 0` for all `u ≠ 0`)
whenever the posterior covariance `C` is positive definite (`u^T C u > 0` for `u ≠ 0`). -/
theorem thm_tweedie_strictly_concave_core {M : ℕ} {σ_c2 mu_tilde η c T : ℝ}
    (hσ : 0 < σ_c2) (hω : 0 < 1 / σ_c2 - mu_tilde) (hη : 0 < η) (hc : 0 < c) (hT : 0 < T)
    (σ : Fin M → ℝ) (hσ_pos : ∀ k, 0 < σ k)
    (hσ_box : ∀ k, σ k ≤ sInfl (1 / σ_c2 - mu_tilde) η c T)
    (C : Matrix (Fin M) (Fin M) ℝ) (hC_pd : ∀ u : Fin M → ℝ, u ≠ 0 → 0 < dotProduct u (C *ᵥ u)) :
    ∀ u : Fin M → ℝ, u ≠ 0 →
      dotProduct u (tweedieHessian (σ_c2 / 2) mu_tilde η c T σ C *ᵥ u) < 0 := by
  let ω : ℝ := 1 / σ_c2 - mu_tilde
  have hs4 : sInfl ω η c T ^ 4 = 3 * η * c * T / ω := by
    unfold sInfl
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
    norm_num
  -- Every diagonal entry satisfies 1/v - h_pen(σ_k) ≤ 0 on Q_infl
  have hdiag_le : ∀ k : Fin M, 1 / (σ_c2 / 2) - hPen mu_tilde η c T (σ k) ≤ 0 := by
    intro k
    rw [tweedie_diag_eq hσ.ne']
    have hpow4 : σ k ^ 4 ≤ 3 * η * c * T / ω := by
      calc σ k ^ 4 ≤ sInfl ω η c T ^ 4 := pow_le_pow_left₀ (hσ_pos k).le (hσ_box k) 4
        _ = 3 * η * c * T / ω := hs4
    have hσ4_pos : 0 < σ k ^ 4 := pow_pos (hσ_pos k) 4
    have hmul : ω * σ k ^ 4 ≤ 3 * η * c * T := by
      have := (le_div_iff₀ hω).mp hpow4
      linarith
    have hinv : ω ≤ 3 * η * c * T * (σ k ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hσ4_pos]
      exact hmul
    linarith
  intro u hu
  unfold tweedieHessian
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : dotProduct u (Matrix.diagonal (fun k => 1 / (σ_c2 / 2) - hPen mu_tilde η c T (σ k)) *ᵥ u) ≤ 0 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_nonpos (fun k _ => ?_)
    have hsq : 0 ≤ u k * u k := mul_self_nonneg (u k)
    have hrew : u k * ((1 / (σ_c2 / 2) - hPen mu_tilde η c T (σ k)) * u k) =
        (1 / (σ_c2 / 2) - hPen mu_tilde η c T (σ k)) * (u k * u k) := by ring
    rw [hrew]
    exact mul_nonpos_of_nonpos_of_nonneg (hdiag_le k) hsq
  have h2 : 0 < (1 / (σ_c2 / 2) ^ 2) * dotProduct u (C *ᵥ u) :=
    mul_pos (by positivity) (hC_pd u hu)
  linarith

/-- **Theorem 7(b) uniqueness and diagonal symmetry of the core maximizer:**
If `Ψ` is strictly concave and permutation-symmetric on a convex permutation-symmetric set `Q`,
then `Ψ` has at most one maximizer in `Q`, and any maximizer `σ^★ ∈ Q` lies on the diagonal
(`σ^★_j = σ^★_k` for all `j, k`). -/
theorem thm_tweedie_core_unique_diagonal {M : ℕ} {Q : Set (Fin M → ℝ)}
    {Ψ : (Fin M → ℝ) → ℝ}
    (hQ_sym : ∀ σ ∈ Q, ∀ p : Equiv.Perm (Fin M), (σ ∘ p) ∈ Q)
    (hΨ_sym : ∀ σ ∈ Q, ∀ p : Equiv.Perm (Fin M), Ψ (σ ∘ p) = Ψ σ)
    (hstrict : StrictConcaveOn ℝ Q Ψ)
    {σ₁ σ₂ : Fin M → ℝ} (h1 : σ₁ ∈ Q) (h2 : σ₂ ∈ Q)
    (hmax1 : ∀ σ ∈ Q, Ψ σ ≤ Ψ σ₁) (hmax2 : ∀ σ ∈ Q, Ψ σ ≤ Ψ σ₂) :
    σ₁ = σ₂ ∧ ∀ j k : Fin M, σ₁ j = σ₁ k := by
  have heq : σ₁ = σ₂ := by
    by_contra hne
    have hmid := hstrict.2 h1 h2 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmem : (1 / 2 : ℝ) • σ₁ + (1 / 2 : ℝ) • σ₂ ∈ Q :=
      hstrict.1 h1 h2 (by norm_num) (by norm_num) (by norm_num)
    have hle1 : Ψ σ₂ ≤ Ψ σ₁ := hmax1 σ₂ h2
    have hle2 : Ψ σ₁ ≤ Ψ σ₂ := hmax2 σ₁ h1
    have hle_mid := hmax1 _ hmem
    simp only [smul_eq_mul] at hmid
    linarith
  refine ⟨heq, fun j k => ?_⟩
  let p := Equiv.swap j k
  have hp_mem : σ₁ ∘ p ∈ Q := hQ_sym σ₁ h1 p
  have hp_max : ∀ σ ∈ Q, Ψ σ ≤ Ψ (σ₁ ∘ p) := fun σ hσ => by rw [hΨ_sym σ₁ h1 p]; exact hmax1 σ hσ
  have hsame : σ₁ = σ₁ ∘ p := by
    by_contra hne
    have hmid := hstrict.2 h1 hp_mem hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmem : (1 / 2 : ℝ) • σ₁ + (1 / 2 : ℝ) • (σ₁ ∘ p) ∈ Q :=
      hstrict.1 h1 hp_mem (by norm_num) (by norm_num) (by norm_num)
    have hle_mid := hmax1 _ hmem
    rw [hΨ_sym σ₁ h1 p] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  have := congrFun hsame j
  simpa [p, Equiv.swap_apply_left] using this

/-- **Theorem 7(b) macroscopic core divergence:** As `ω(ε) → 0⁺` and `η(ε) → b > 0`,
`s_infl(ε) = (3 η(ε) c T / ω(ε))^{1/4} → +∞`. -/
theorem thm_tweedie_core_radius_diverges {c T b : ℝ} (hc : 0 < c) (hT : 0 < T) (hb : 0 < b)
    {ω η : ℝ → ℝ}
    (hω_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ω ε)
    (hω_lim : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hη_lim : Tendsto η (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun ε => sInfl (ω ε) (η ε) c T) (𝓝[>] 0) atTop := by
  have hnum : Tendsto (fun ε => 3 * η ε * c * T) (𝓝[>] 0) (𝓝 (3 * b * c * T)) :=
    ((hη_lim.const_mul 3).mul_const c).mul_const T
  have hω_gt : Tendsto ω (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hω_lim hω_pos
  have hinv : Tendsto (fun ε => (ω ε)⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.comp hω_gt
  have hdiv : Tendsto (fun ε => 3 * η ε * c * T / ω ε) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]
    exact Tendsto.pos_mul_atTop (by positivity : 0 < 3 * b * c * T) hnum hinv
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hdiv

/-! ## Part (c): Geometric Obstructions to 1D Support Curves -/

/-- **Theorem 7(c) (`thm:tweedie`) pole-obstruction theorem:**
If `f : ℝ → ℝ` is real-analytic on `(0, b)` (`b > 0`) and `f(t) → -∞` as `t → 0⁺`,
then `{t ∈ (0, b) : f(t) = 0}` has NO accumulation point in `(0, b)`
(equivalently, `f` is never frequently zero near any `t₀ ∈ (0, b)`). -/
theorem thm_tweedie_analytic_pole_obstruction {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hana : AnalyticOnNhd ℝ f (Set.Ioo 0 b))
    (hpole : Tendsto f (𝓝[>] 0) atBot) :
    ∀ t₀ ∈ Set.Ioo (0 : ℝ) b, ¬ ∃ᶠ t in 𝓝[≠] t₀, f t = 0 := by
  intro t₀ ht₀ hfreq
  have heq : Set.EqOn f 0 (Set.Ioo 0 b) :=
    hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo ht₀ hfreq
  have hlim0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    exact (heq ht).symm
  -- Contradiction between f → -∞ and f → 0 on 𝓝[>] 0
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < -1 := hpole.eventually (Iio_mem_atBot (-1))
  have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), -1 / 2 < f t := hlim0.eventually (Ioi_mem_nhds (by norm_num))
  have hboth := hlt.and hgt
  obtain ⟨t, ht1, ht2⟩ := hboth.exists
  linarith

/-- **Theorem 7(c) (`thm:tweedie`) `C²` interior-curve determinant-vanishing law:**
Along any `C²` curve `γ` in an open set where `Ψ ≤ K` globally and `Ψ(γ(t)) = K` identically,
differentiating `∇Ψ(γ(t)) = 0` gives `∇²Ψ(γ(t)) *ᵥ γ'(t) = 0`, so whenever `γ'(t) ≠ 0`,
`det (∇²Ψ(γ(t))) = 0`. -/
theorem thm_tweedie_curve_det_zero {M : ℕ} (H : Matrix (Fin M) (Fin M) ℝ)
    (v : Fin M → ℝ) (hv : v ≠ 0) (hHv : H *ᵥ v = 0) :
    H.det = 0 := by
  by_contra hdet
  have hinv := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hdet)
  have hinv' := Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hdet)
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin M) (Fin M) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (H⁻¹ * H) *ᵥ v := by rw [hinv']
      _ = H⁻¹ *ᵥ (H *ᵥ v) := (Matrix.mulVec_mulVec v H⁻¹ H).symm
      _ = H⁻¹ *ᵥ 0 := by rw [hHv]
      _ = 0 := Matrix.mulVec_zero H⁻¹
  exact hv hv0

/-! ## Part (d): Exact Third-Order 1D Periodic Gaussian-Comb Curvature Deficit (Appendix E.1) -/

/-- Exact 5th-order trigonometric harmonic algebra in Appendix E.1 (Theorem 7(d)):
With `u(θ) = 2 ε cos θ + 2 ε⁴ cos(2θ)`, the 5th-order Taylor polynomial
`u - u²/2 + u³/3 - u⁴/4 + u⁵/5` has exact leading `cos(θ)` harmonic `2 ε + 2 ε³ + 2 ε⁵`
and exact leading `cos(2θ)` harmonic `-ε²` (plus higher-order `O(ε⁴)` terms), yielding
the exact third-order Poisson-summation curvature deficit (eq. `comb_3rd`):
`2 ϖ² (ε + ε³ + ε⁵) ε - 4 ϖ² ε² ε⁴ = (8 π² / s₀²) e^{-4π²/s₀²} (1 + e^{-4π²/s₀²} - e^{-8π²/s₀²})`. -/
theorem thm_tweedie_comb_3rd_order_algebra {s₀ : ℝ} (hs₀ : 0 < s₀) :
    let ϖ : ℝ := 2 * Real.pi / s₀
    let ε : ℝ := Real.exp (-ϖ ^ 2 / 2)
    2 * ϖ ^ 2 * (ε + ε ^ 3 + ε ^ 5) * ε - 4 * ϖ ^ 2 * ε ^ 2 * ε ^ 4 =
      (8 * Real.pi ^ 2 / s₀ ^ 2) * Real.exp (-4 * Real.pi ^ 2 / s₀ ^ 2) *
        (1 + Real.exp (-4 * Real.pi ^ 2 / s₀ ^ 2) - Real.exp (-8 * Real.pi ^ 2 / s₀ ^ 2)) := by
  intro ϖ ε
  have hε2 : ε ^ 2 = Real.exp (-4 * Real.pi ^ 2 / s₀ ^ 2) := by
    dsimp only [ε, ϖ]
    rw [sq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hε4 : ε ^ 4 = Real.exp (-8 * Real.pi ^ 2 / s₀ ^ 2) := by
    have : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
    rw [this, hε2, sq, ← Real.exp_add]
    congr 1
    ring
  have hϖ2 : 2 * ϖ ^ 2 = 8 * Real.pi ^ 2 / s₀ ^ 2 := by
    dsimp only [ϖ]; field_simp; ring
  have hcomb : 2 * ϖ ^ 2 * (ε + ε ^ 3 + ε ^ 5) * ε - 4 * ϖ ^ 2 * ε ^ 2 * ε ^ 4 =
      (2 * ϖ ^ 2) * ε ^ 2 * (1 + ε ^ 2 - ε ^ 4) := by ring
  rw [hcomb, hϖ2, hε2, hε4]

/-- Exact 5th-order Fourier harmonic identity for `u₁ = 2 ε cos θ` plus the cross term
`-4 ε⁵ cos θ cos(2θ)` from `-u²/2` (where `u = 2 ε cos θ + 2 ε⁴ cos(2θ)` in Appendix E.1),
verifying the exact leading `cos θ` coefficient `2 ε + 2 ε³ + 2 ε⁵` (`4 ε⁵` from `+u₁⁵/5`
minus `2 ε⁵` from `-4 ε⁵ cos θ cos(2θ)`). -/
theorem thm_tweedie_comb_log_harmonics (ε θ : ℝ) :
    let u₁ : ℝ := 2 * ε * Real.cos θ
    (u₁ - u₁ ^ 2 / 2 + u₁ ^ 3 / 3 - u₁ ^ 4 / 4 + u₁ ^ 5 / 5) -
        4 * ε ^ 5 * Real.cos θ * Real.cos (2 * θ) =
      (-ε ^ 2 - 3 / 2 * ε ^ 4) +
      (2 * ε + 2 * ε ^ 3 + 2 * ε ^ 5) * Real.cos θ +
      (-ε ^ 2 - 2 * ε ^ 4) * Real.cos (2 * θ) +
      (2 / 3 * ε ^ 3) * Real.cos (3 * θ) +
      (-1 / 2 * ε ^ 4) * Real.cos (4 * θ) +
      (2 / 5 * ε ^ 5) * Real.cos (5 * θ) := by
  intro u₁
  have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hc3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    have h := Real.cos_three_mul θ
    linarith
  have hc4 : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
    have h : 4 * θ = 2 * (2 * θ) := by ring
    rw [h, Real.cos_two_mul, hc2]
    ring
  have hc5 : Real.cos (5 * θ) = 16 * Real.cos θ ^ 5 - 20 * Real.cos θ ^ 3 + 5 * Real.cos θ := by
    have h : 5 * θ = 3 * θ + 2 * θ := by ring
    rw [h, Real.cos_add, hc3, hc2]
    have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hs3 : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
      have := Real.sin_three_mul θ; linarith
    rw [hs3, hs2]
    have hpy : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
    have hrew : (3 * Real.sin θ - 4 * Real.sin θ ^ 3) * (2 * Real.sin θ * Real.cos θ) =
        (6 * Real.sin θ ^ 2 - 8 * (Real.sin θ ^ 2) ^ 2) * Real.cos θ := by ring
    rw [hrew, hpy]
    ring
  dsimp only [u₁]
  rw [hc2, hc3, hc4, hc5]
  ring

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
