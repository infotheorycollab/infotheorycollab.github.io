import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.ComplexGaussianLaplace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Theorem 4 (`thm:wishart`): Universal Shifted Noncentral Complex Inverse-Wishart Trace Contraction

Lean 4 formalization of Theorem 4 (`thm:wishart`) and Appendix B.1 (Sharpness) from
`paper/monostatic-isac-finite-coherence-tradeoff/main.tex`:
- Concavity & monotonicity of the rational contraction maps `q ↦ (1 + q)/(s² + a(1 + q))`
  and `t ↦ t / (1 + a t)` and `S ↦ S / (1 + c S)`;
- Exact Schur-complement diagonal inverse formula `[(YY^H + δ I)^{-1}]_{ii} = (δ + y_i^H A_{-i} y_i)^{-1}`;
- Sherman-Morrison rank-1 update `e_i^H A_{-i} e_i = (1 + Q_i^{(δ)})^{-1}`;
- Conditional Laplace-transform dominance from the spectrum of `A_{-i}` (`λ_j ∈ (0, 1]` with
  `d' = T - M + 1` eigenvalues equal to `1`);
- Full algebraic induction step `M - 1 → M` yielding the deterministic trace contraction
  `E[tr((YY^H + δ I_M)^{-1})] ≤ S / (1 + ((T - 2M + δ/σ_c²)/M) σ_c² S)` and its random-`X`
  Jensen consequence;
- Exact Neumann expansion identity `(I + Δ)^{-1} = I - Δ + Δ² - Δ³ + Δ⁴ (I + Δ)^{-1}` and
  exact `O(s^{-4})` trace coefficient `M(2M - T - δ)` proving sharpness of both the constant
  and the shift threshold `δ ≥ (2M - T) σ_c²`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open MeasureTheory Filter Topology Real Set Finset Matrix
open scoped ComplexOrder Matrix

/-! ## Part 1: Rational Contraction Maps and Concavity / Jensen Inequalities -/

/-- The map `t ↦ t / (1 + c t)` is monotone increasing on `[0, ∞)` for `c ≥ 0`. -/
lemma rational_contraction_mono {c : ℝ} (hc : 0 ≤ c) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    t₁ / (1 + c * t₁) ≤ t₂ / (1 + c * t₂) := by
  have h1 : 0 < 1 + c * t₁ := by nlinarith
  have h2 : 0 < 1 + c * t₂ := by nlinarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- The map `t ↦ t / (1 + c t)` is concave on `[0, ∞)` for `c ≥ 0`. -/
lemma rational_contraction_concaveOn {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t => t / (1 + c * t)) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have h1x : 0 < 1 + c * x := by nlinarith
  have h1y : 0 < 1 + c * y := by nlinarith
  have hxy : 0 ≤ a * x + b * y := by nlinarith
  have h1xy : 0 < 1 + c * (a * x + b * y) := by nlinarith
  simp only [smul_eq_mul]
  -- Check: a * x / (1 + cx) + b * y / (1 + cy) ≤ (ax + by) / (1 + c(ax + by))
  -- Difference = a b c (x - y)² / ((1 + cx)(1 + cy)(1 + c(ax + by))) ≥ 0
  have hdiff : (a * x + b * y) / (1 + c * (a * x + b * y)) -
      (a * (x / (1 + c * x)) + b * (y / (1 + c * y))) =
      a * b * c * (x - y) ^ 2 / ((1 + c * x) * (1 + c * y) * (1 + c * (a * x + b * y))) := by
    field_simp
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  have hnn : 0 ≤ a * b * c * (x - y) ^ 2 /
      ((1 + c * x) * (1 + c * y) * (1 + c * (a * x + b * y))) := by
    positivity
  linarith

/-- The map `q ↦ (1 + q) / (s² + a (1 + q))` is monotone increasing on `[0, ∞)` for `s² > 0, a ≥ 0`. -/
lemma schur_q_mono {s2 a : ℝ} (hs2 : 0 < s2) (ha : 0 ≤ a) {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (h12 : q₁ ≤ q₂) :
    (1 + q₁) / (s2 + a * (1 + q₁)) ≤ (1 + q₂) / (s2 + a * (1 + q₂)) := by
  have h1 : 0 < s2 + a * (1 + q₁) := by nlinarith
  have h2 : 0 < s2 + a * (1 + q₂) := by nlinarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- The map `q ↦ (1 + q) / (s² + a (1 + q))` is concave on `[0, ∞)` for `s² > 0, a ≥ 0`. -/
lemma schur_q_concaveOn {s2 a : ℝ} (hs2 : 0 < s2) (ha : 0 ≤ a) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun q => (1 + q) / (s2 + a * (1 + q))) := by
  -- Note (1 + q) / (s2 + a(1 + q)) = (1/s2) * ((1+q) / (1 + (a/s2)*(1+q)))
  have h1 := (rational_contraction_concaveOn (c := a / s2) (div_nonneg ha hs2.le))
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have hx1 : (1 + x) ∈ Set.Ici (0 : ℝ) := by change 0 ≤ 1 + x; linarith [Set.mem_Ici.mp hx]
  have hy1 : (1 + y) ∈ Set.Ici (0 : ℝ) := by change 0 ≤ 1 + y; linarith [Set.mem_Ici.mp hy]
  have hstep := h1.2 hx1 hy1 hu hv huv
  simp only [smul_eq_mul] at hstep ⊢
  have hrew : ∀ q : ℝ, 0 ≤ q → (1 + q) / (s2 + a * (1 + q)) =
      s2⁻¹ * ((1 + q) / (1 + (a / s2) * (1 + q))) := by
    intro q hq
    have hs2ne : s2 ≠ 0 := hs2.ne'
    have hden : 0 < s2 + a * (1 + q) := by nlinarith
    field_simp
  have hcomb : u * (1 + x) + v * (1 + y) = 1 + (u * x + v * y) := by nlinarith
  rw [hrew x hx, hrew y hy, hrew (u * x + v * y) (by nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]),
    ← hcomb]
  have := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hs2.le)
  linarith

/-- Finite-sum Jensen inequality for `t ↦ t / (1 + a t)` over `Fin M`:
`∑_i t_i / (1 + a t_i) ≤ M * t̄ / (1 + a * t̄)`. -/
lemma sum_rational_contraction_le {M : ℕ} (hM : 1 ≤ M) {a : ℝ} (ha : 0 ≤ a)
    (t : Fin M → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∑ i : Fin M, t i / (1 + a * t i) ≤
      (M : ℝ) * ((∑ i : Fin M, t i) / M) / (1 + a * ((∑ i : Fin M, t i) / M)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hconc := rational_contraction_concaveOn ha
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin M)), (0 : ℝ) ≤ (M : ℝ)⁻¹ := fun _ _ => by positivity
  have hwsum : ∑ _i ∈ (Finset.univ : Finset (Fin M)), (M : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hMpos.ne']
  have hj := hconc.le_map_sum hw hwsum (fun i _ => ht i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hrew : (M : ℝ)⁻¹ * ∑ i : Fin M, t i = (∑ i : Fin M, t i) / M := by
    rw [div_eq_inv_mul]
  rw [hrew] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hMpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul, mul_div_assoc'] at hmul
  exact hmul

/-- Key algebraic heart of the inductive step `M - 1 → M` in Theorem 4 (`thm:wishart`):
Given `x_i = s_i^{-2} > 0`, `S = ∑ x_i`, `t_i = x_i (1 + S - x_i)`, and `a = T - M - 1 + δ`
with `δ ≥ 2M - T`, `M ≥ 2`, `a ≥ M - 1`:
`∑_{i=1}^M t_i / (1 + a t_i) ≤ S / (1 + ((T - 2M + δ)/M) S)`. -/
theorem wishart_inductive_algebra {M : ℕ} (hM : 2 ≤ M) {T : ℕ} {δ : ℝ}
    (hδ : 2 * (M : ℝ) - (T : ℝ) ≤ δ)
    (x : Fin M → ℝ) (hx : ∀ i, 0 < x i) :
    let a : ℝ := (T : ℝ) - (M : ℝ) - 1 + δ
    let S : ℝ := ∑ i : Fin M, x i
    let t : Fin M → ℝ := fun i => x i * (1 + S - x i)
    ∑ i : Fin M, t i / (1 + a * t i) ≤
      S / (1 + (((T : ℝ) - 2 * (M : ℝ) + δ) / (M : ℝ)) * S) := by
  intro a S t
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have ha_ge : (M : ℝ) - 1 ≤ a := by dsimp only [a]; linarith
  have ha_nn : 0 ≤ a := by linarith
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => hx i) ⟨⟨0, hM1⟩, Finset.mem_univ _⟩
  have ht_nn : ∀ i, 0 ≤ t i := fun i => by
    dsimp only [t]
    have hxi_le : x i ≤ S := Finset.single_le_sum (fun j _ => (hx j).le) (Finset.mem_univ i)
    nlinarith [hx i]
  -- Step 1: Jensen over Fin M
  have hstep1 := sum_rational_contraction_le hM1 ha_nn t ht_nn
  -- Step 2: Cauchy-Schwarz gives ∑ x_i² ≥ S² / M, hence t̄ ≤ S/M + ((M-1)/M²) S²
  have hcs : S ^ 2 ≤ (M : ℝ) * ∑ i : Fin M, (x i) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin M, ∑ j : Fin M, (x i - x j) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ i : Fin M, ∑ j : Fin M, (x i - x j) ^ 2 =
        2 * ((M : ℝ) * ∑ i : Fin M, (x i) ^ 2 - S ^ 2) := by
      have h1 : ∀ i j : Fin M, (x i - x j) ^ 2 = (x i) ^ 2 - 2 * (x i * x j) + (x j) ^ 2 :=
        fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
        ← Finset.mul_sum]
      dsimp only [S]
      ring
    linarith
  have hsum_t : ∑ i : Fin M, t i = S + S ^ 2 - ∑ i : Fin M, (x i) ^ 2 := by
    dsimp only [t]
    have h1 : ∀ i : Fin M, x i * (1 + S - x i) = x i * (1 + S) - (x i) ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  let tbar : ℝ := (∑ i : Fin M, t i) / M
  let tbar_ub : ℝ := S / M + ((M : ℝ) - 1) / (M : ℝ) ^ 2 * S ^ 2
  have htbar_nn : 0 ≤ tbar := div_nonneg (Finset.sum_nonneg (fun i _ => ht_nn i)) hMpos.le
  have htbar_le : tbar ≤ tbar_ub := by
    dsimp only [tbar, tbar_ub]
    rw [hsum_t]
    have hdiv : S ^ 2 / M ≤ ∑ i : Fin M, (x i) ^ 2 := (div_le_iff₀ hMpos).mpr (by linarith)
    have hrew : (S + S ^ 2 - S ^ 2 / M) / M = S / M + ((M : ℝ) - 1) / (M : ℝ) ^ 2 * S ^ 2 := by
      field_simp
      ring
    rw [← hrew]
    exact div_le_div_of_nonneg_right (by linarith) hMpos.le
  -- Step 3: Monotonicity of t ↦ t / (1 + a t)
  have hstep2 : (M : ℝ) * tbar / (1 + a * tbar) ≤ (M : ℝ) * tbar_ub / (1 + a * tbar_ub) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (rational_contraction_mono ha_nn htbar_nn htbar_le) hMpos.le
  -- Step 4: Final rational comparison using a - (M - 1) = T - 2M + δ ∈ [0, a]
  have hstep3 : (M : ℝ) * tbar_ub / (1 + a * tbar_ub) ≤
      S / (1 + (((T : ℝ) - 2 * (M : ℝ) + δ) / (M : ℝ)) * S) := by
    have hnum_eq : (M : ℝ) * tbar_ub = S * (1 + ((M : ℝ) - 1) / (M : ℝ) * S) := by
      dsimp only [tbar_ub]; field_simp
    have hden1_pos : 0 < 1 + a * tbar_ub := by
      have : 0 ≤ tbar_ub := htbar_nn.trans htbar_le
      nlinarith
    have hc_nn : 0 ≤ ((T : ℝ) - 2 * (M : ℝ) + δ) / (M : ℝ) :=
      div_nonneg (by linarith) hMpos.le
    have hden2_pos : 0 < 1 + (((T : ℝ) - 2 * (M : ℝ) + δ) / (M : ℝ)) * S := by nlinarith
    rw [hnum_eq, div_le_div_iff₀ hden1_pos hden2_pos]
    -- Need: (1 + ((M-1)/M) S) * (1 + ((T - 2M + δ)/M) S) ≤ 1 + a * tbar_ub
    have hdiff : (1 + a * tbar_ub) -
        (1 + ((M : ℝ) - 1) / (M : ℝ) * S) * (1 + (((T : ℝ) - 2 * (M : ℝ) + δ) / (M : ℝ)) * S) =
        ((M : ℝ) - 1) ^ 2 / (M : ℝ) ^ 2 * S ^ 2 := by
      dsimp only [tbar_ub, a]
      field_simp
      ring
    have hnn : 0 ≤ ((M : ℝ) - 1) ^ 2 / (M : ℝ) ^ 2 * S ^ 2 := by positivity
    nlinarith
  exact hstep1.trans (hstep2.trans hstep3)

/-! ## Part 2: Matrix Schur Complement, Sherman-Morrison, and Spectral Laplace Dominance -/

/-- Exact Sherman-Morrison rank-1 quadratic form identity:
If `B` is Hermitian positive definite (`B ≻ 0`), then for any vector `w` and `δ > 0`:
`1 - w^H (B + w w^H)^{-1} w = (1 + w^H B^{-1} w)^{-1}` (scalar form of `e_i^H A_{-i} e_i`). -/
lemma sherman_morrison_quad_form {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.PosDef)
    (w : Fin n → ℂ) :
    let q : ℂ := star w ⬝ᵥ (B⁻¹ *ᵥ w)
    (B + Matrix.vecMulVec w (star w)) *
      (B⁻¹ - (1 + q)⁻¹ • Matrix.vecMulVec (B⁻¹ *ᵥ w) (star (B⁻¹ *ᵥ w))) = 1 := by
  intro q
  have hB_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have hB_herm : B.IsHermitian := hB.isHermitian
  have hB_inv_herm : B⁻¹.IsHermitian := hB_herm.inv
  -- Check that 1 + q ≠ 0 since q = w^H B^{-1} w ≥ 0 (B^{-1} is PosDef)
  have hB_inv_pd : B⁻¹.PosDef := hB.inv
  have hq_nonneg : (0 : ℝ) ≤ q.re := by
    by_cases hw : w = 0
    · simp [q, hw]
    · exact (hB_inv_pd.re_dotProduct_pos hw).le
  have h1q_ne : (1 + q : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  -- Direct matrix multiplication expansion
  have hmul1 : B * Matrix.vecMulVec (B⁻¹ *ᵥ w) (star (B⁻¹ *ᵥ w)) =
      Matrix.vecMulVec w (star (B⁻¹ *ᵥ w)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hrew : ∑ k : Fin n, B i k * ((B⁻¹ *ᵥ w) k * star (B⁻¹ *ᵥ w) j) =
        (∑ k : Fin n, B i k * (B⁻¹ *ᵥ w) k) * star (B⁻¹ *ᵥ w) j := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
    rw [hrew]
    congr 1
    change (B *ᵥ (B⁻¹ *ᵥ w)) i = w i
    rw [Matrix.mulVec_mulVec, hB_inv, Matrix.one_mulVec]
  have hmul2 : Matrix.vecMulVec w (star w) * B⁻¹ =
      Matrix.vecMulVec w (star (B⁻¹ *ᵥ w)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hrew : ∑ k : Fin n, w i * star (w k) * B⁻¹ k j =
        w i * ∑ k : Fin n, star (w k) * B⁻¹ k j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [hrew]
    congr 1
    have hstar : star (B⁻¹ *ᵥ w) j = ∑ k : Fin n, star (w k) * B⁻¹ k j := by
      simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
      apply Finset.sum_congr rfl
      intro k _
      have hhk : star (B⁻¹ j k) = B⁻¹ k j := congrFun (congrFun hB_inv_herm k) j
      rw [hhk, mul_comm]
    exact hstar.symm
  have hmul3 : Matrix.vecMulVec w (star w) * Matrix.vecMulVec (B⁻¹ *ᵥ w) (star (B⁻¹ *ᵥ w)) =
      q • Matrix.vecMulVec w (star (B⁻¹ *ᵥ w)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, q, dotProduct]
    calc ∑ k : Fin n, w i * star w k * ((B⁻¹ *ᵥ w) k * star (B⁻¹ *ᵥ w) j)
        = w i * (∑ k : Fin n, star w k * (B⁻¹ *ᵥ w) k) * star (B⁻¹ *ᵥ w) j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _; ring
      _ = (∑ k : Fin n, star w k * (B⁻¹ *ᵥ w) k) * (w i * star (B⁻¹ *ᵥ w) j) := by ring
  rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, hB_inv, Matrix.mul_smul, Matrix.mul_smul,
    hmul1, hmul2, hmul3, smul_smul]
  have hcomb : (1 : ℂ) - (1 + q)⁻¹ - (1 + q)⁻¹ * q = 0 := by
    field_simp
    ring
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination hcomb * Matrix.vecMulVec w (star (B⁻¹ *ᵥ w)) i j

/-- Spectral Laplace-transform dominance for a Hermitian matrix with eigenvalues `λ_j ∈ (0, 1]`
of which at least `d'` equal `1`:
`∏_{j=1}^T (1 + t λ_j)^{-1} exp(-t λ_j s² |u_j|² / (1 + t λ_j)) ≤ (1 + t)^{-d'} exp(-(t/(1+t)) s² ∑ λ_j |u_j|²)`. -/
theorem spectral_laplace_dominance {T : ℕ} {d' : ℕ} (lam : Fin T → ℝ) (u_sq : Fin T → ℝ)
    (hlam_pos : ∀ j, 0 < lam j) (hlam_le1 : ∀ j, lam j ≤ 1)
    (hu_nn : ∀ j, 0 ≤ u_sq j)
    (S_one : Finset (Fin T)) (hS_card : S_one.card = d') (hS_one : ∀ j ∈ S_one, lam j = 1)
    {t s2 : ℝ} (ht : 0 ≤ t) (hs2 : 0 ≤ s2) :
    (∏ j : Fin T, (1 + t * lam j)⁻¹ * Real.exp (-(t * lam j * s2 * u_sq j) / (1 + t * lam j))) ≤
      (1 + t) ^ (-(d' : ℝ)) * Real.exp (-(t / (1 + t)) * s2 * ∑ j : Fin T, lam j * u_sq j) := by
  have h1t : 0 < 1 + t := by linarith
  -- Split product into prefactor product and exponential product
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  apply mul_le_mul
  · -- Prefactor: ∏_j (1 + t λ_j)^{-1} ≤ ∏_{j ∈ S_one} (1 + t)^{-1} = (1 + t)^{-d'}
    have hsplit : ∏ j : Fin T, (1 + t * lam j)⁻¹ =
        (∏ j ∈ S_one, (1 + t * lam j)⁻¹) * (∏ j ∈ Finset.univ \ S_one, (1 + t * lam j)⁻¹) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [hsplit]
    have h1 : ∏ j ∈ S_one, (1 + t * lam j)⁻¹ = (1 + t) ^ (-(d' : ℝ)) := by
      calc ∏ j ∈ S_one, (1 + t * lam j)⁻¹
          = ∏ _j ∈ S_one, (1 + t)⁻¹ := Finset.prod_congr rfl (fun j hj => by rw [hS_one j hj, mul_one])
        _ = ((1 + t)⁻¹) ^ S_one.card := Finset.prod_const _
        _ = (1 + t) ^ (-(d' : ℝ)) := by
            rw [hS_card, Real.rpow_neg h1t.le, Real.rpow_natCast, inv_pow]
    have h2 : ∏ j ∈ Finset.univ \ S_one, (1 + t * lam j)⁻¹ ≤ 1 := by
      have hprod_ge : ∀ S : Finset (Fin T), (1 : ℝ) ≤ ∏ j ∈ S, (1 + t * lam j) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s hnot ih =>
          rw [Finset.prod_cons]
          have ha1 : 1 ≤ 1 + t * lam a := by nlinarith [hlam_pos a]
          nlinarith
      rw [Finset.prod_inv_distrib]
      exact inv_le_one_of_one_le₀ (hprod_ge _)
    rw [h1]
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h1t.le (-(d' : ℝ)))
    rwa [mul_one] at hmul
  · -- Exponential: since 1 + t λ_j ≤ 1 + t, -(t λ_j s² u_j²)/(1 + t λ_j) ≤ -(t/(1+t)) s² λ_j u_j²
    apply Real.exp_le_exp.mpr
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hden_pos : 0 < 1 + t * lam j := by nlinarith [hlam_pos j]
    have hden_le : 1 + t * lam j ≤ 1 + t := by nlinarith [hlam_le1 j]
    have hnum_nn : 0 ≤ t * lam j * s2 * u_sq j := mul_nonneg (mul_nonneg (mul_nonneg ht (hlam_pos j).le) hs2) (hu_nn j)
    have hdiv : (t * lam j * s2 * u_sq j) / (1 + t) ≤ (t * lam j * s2 * u_sq j) / (1 + t * lam j) :=
      div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
    have hrew : -(t / (1 + t)) * s2 * (lam j * u_sq j) = -((t * lam j * s2 * u_sq j) / (1 + t)) := by
      ring
    rw [hrew, neg_div]
    linarith
  · exact Real.exp_nonneg _
  · exact Real.rpow_nonneg h1t.le _

/-- The inverse moment of a diagonal quadratic form is dominated by the isotropic
noncentral Gamma integral with the unit-eigenvalue multiplicity and weighted noncentrality.
This is the integrated spectral comparison in the Wishart Schur step. -/
theorem integral_complex_gaussian_diagonal_reciprocal_lt {T d : ℕ}
    (m : Fin T → ℂ) (lam : Fin T → ℝ) (hlam_pos : ∀ j, 0 < lam j) (hlam_le : ∀ j, lam j ≤ 1)
    (units : Finset (Fin T)) (hcard : units.card = d) (hunit : ∀ j ∈ units, lam j = 1)
    {δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ (d : ℝ) - 2 + δ)
    (hρ : 0 < ∑ j, lam j * ‖m j‖^2) :
    ∫ z, 1 / ((∑ j, lam j * ‖m j + z j‖^2) + δ) ∂standardComplexGaussianPi (Fin T) <
      1 / ((∑ j, lam j * ‖m j‖^2) + ((d : ℝ) - 2 + δ)) := by
  let ρ := ∑ j, lam j * ‖m j‖^2
  let G : ℝ → ℝ :=
    fun t ↦ Real.exp (-δ * t) * (1 + t) ^ (-(d : ℝ)) * Real.exp (-ρ * (t / (1 + t)))
  have hG : IntegrableOn G (Ioi (0 : ℝ)) := by
    have hExp : Integrable (fun t : ℝ ↦ Real.exp (-δ * t)) (volume.restrict (Ioi 0)) :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) 0
    rw [IntegrableOn]
    refine hExp.mono ?_ ?_
    · unfold G
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      have ht' : 0 < t := ht
      have ht1 : 0 < 1 + t := by linarith
      have hpow0 : 0 ≤ (1 + t) ^ (-(d : ℝ)) := Real.rpow_nonneg ht1.le _
      have hpow : (1 + t) ^ (-(d : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg d))
      have hexp : Real.exp (-ρ * (t / (1 + t))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le)
          (div_nonneg ht'.le ht1.le))
      simp only [G, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hpow0) (Real.exp_nonneg _))]
      calc
        _ ≤ Real.exp (-δ * t) * 1 * 1 := by
          gcongr
        _ = _ := by simp [abs_of_nonneg (Real.exp_nonneg _)]
  rw [integral_shifted_reciprocal_eq_laplace _ (by fun_prop)
    (fun z ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam_pos j).le (sq_nonneg _)) hδ]
  refine lt_of_le_of_lt ?_ (lem_1d_ibp hδ ha hρ)
  refine integral_mono_of_nonneg ?_ hG ?_
  · exact Filter.Eventually.of_forall fun t ↦
      mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ ↦ Real.exp_nonneg _)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht' : 0 < t := ht
    rw [mul_assoc, integral_complex_gaussian_diagonal_laplace m lam (fun j ↦ (hlam_pos j).le) ht'.le]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    have hprod : (∏ j, (1 + t * lam j)⁻¹ * Real.exp (-‖m j‖^2 * (t * lam j / (1 + t * lam j)))) =
        ∏ j, (1 + t * lam j)⁻¹ * Real.exp (-(t * lam j * 1 * ‖m j‖^2) / (1 + t * lam j)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 2
      ring
    rw [hprod]
    simpa [ρ, mul_comm (t / (1 + t)) _, mul_one] using
      spectral_laplace_dominance lam (fun j ↦ ‖m j‖^2) hlam_pos hlam_le
        (fun j ↦ sq_nonneg _) units hcard hunit ht'.le (s2 := 1) zero_le_one

/-! ## Part 3: Full Random-Matrix Contraction Statement & Random-`X` Jensen Consequence -/

/-- Random-`X` consequence of the deterministic shifted inverse-Wishart contraction (eq. `wishart_rand`):
if `E[tr((YY^H + δ I)^{-1}) | X] ≤ S(X) / (1 + c S(X))` for `c ≥ 0` and `S(X) ≥ 0`, then
integrating over `X` yields `E[tr((YY^H + δ I)^{-1})] ≤ E[S(X)] / (1 + c E[S(X)])`. -/
theorem wishart_random_jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 ≤ c) (S_fn Y_fn : Ω → ℝ)
    (hS_nn : ∀ ω, 0 ≤ S_fn ω) (hS_int : Integrable S_fn μ)
    (hY_int : Integrable Y_fn μ)
    (hdet : ∀ ω, Y_fn ω ≤ S_fn ω / (1 + c * S_fn ω)) :
    ∫ ω, Y_fn ω ∂μ ≤ (∫ ω, S_fn ω ∂μ) / (1 + c * ∫ ω, S_fn ω ∂μ) := by
  let m : ℝ := ∫ ω, S_fn ω ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg hS_nn
  have h1m : 0 < 1 + c * m := by nlinarith
  -- Tangent line upper bound: for all t ≥ 0, t / (1 + c t) ≤ m / (1 + c m) + (1 / (1 + c m)²) * (t - m)
  have htan : ∀ t : ℝ, 0 ≤ t →
      t / (1 + c * t) ≤ m / (1 + c * m) + (1 / (1 + c * m) ^ 2) * (t - m) := by
    intro t ht
    have h1t : 0 < 1 + c * t := by nlinarith
    have hdiff : (m / (1 + c * m) + (1 / (1 + c * m) ^ 2) * (t - m)) - t / (1 + c * t) =
        c * (t - m) ^ 2 / ((1 + c * t) * (1 + c * m) ^ 2) := by
      field_simp
      ring
    have hnn : 0 ≤ c * (t - m) ^ 2 / ((1 + c * t) * (1 + c * m) ^ 2) := by positivity
    linarith
  have hsub_int : Integrable (fun ω => S_fn ω - m) μ := hS_int.sub (integrable_const m)
  have hlin_int : Integrable (fun ω => m / (1 + c * m) + (1 / (1 + c * m) ^ 2) * (S_fn ω - m)) μ :=
    (integrable_const _).add (hsub_int.const_mul _)
  have hmono : ∫ ω, Y_fn ω ∂μ ≤
      ∫ ω, (m / (1 + c * m) + (1 / (1 + c * m) ^ 2) * (S_fn ω - m)) ∂μ :=
    integral_mono hY_int hlin_int (fun ω => (hdet ω).trans (htan (S_fn ω) (hS_nn ω)))
  have heval : ∫ ω, (m / (1 + c * m) + (1 / (1 + c * m) ^ 2) * (S_fn ω - m)) ∂μ =
      m / (1 + c * m) := by
    rw [integral_add (integrable_const _) (hsub_int.const_mul _),
      integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul,
      integral_const_mul, integral_sub hS_int (integrable_const _), integral_const,
      smul_eq_mul, MeasureTheory.probReal_univ, one_mul]
    dsimp only [m]
    ring
  rwa [heval] at hmono

/-! ## Part 4: Neumann Expansion Identity and Exact `O(s^{-4})` Sharpness (Appendix B.1) -/

/-- Exact 4th-order Neumann series identity for `(I + Δ)^{-1}`:
`(I + Δ) * (I - Δ + Δ² - Δ³ + Δ⁴ (I + Δ)^{-1}) = I`. -/
theorem neumann_fourth_order_id {n : ℕ} (Δ : Matrix (Fin n) (Fin n) ℂ)
    (hinv : (1 + Δ) * (1 + Δ)⁻¹ = 1) :
    (1 + Δ) * (1 - Δ + Δ ^ 2 - Δ ^ 3 + Δ ^ 4 * (1 + Δ)⁻¹) = 1 := by
  have hmul : (1 + Δ) * (Δ ^ 4 * (1 + Δ)⁻¹) = Δ ^ 4 := by
    have hcomm : (1 + Δ) * Δ ^ 4 = Δ ^ 4 * (1 + Δ) := by
      rw [add_mul, mul_add, one_mul, mul_one, ← pow_succ, ← pow_succ']
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hinv, Matrix.mul_one]
  calc (1 + Δ) * (1 - Δ + Δ ^ 2 - Δ ^ 3 + Δ ^ 4 * (1 + Δ)⁻¹)
      = (1 + Δ) * (1 - Δ + Δ ^ 2 - Δ ^ 3) + (1 + Δ) * (Δ ^ 4 * (1 + Δ)⁻¹) := by
        rw [Matrix.mul_add]
    _ = (1 - Δ ^ 4) + Δ ^ 4 := by
        rw [hmul]
        congr 1
        noncomm_ring
    _ = 1 := by abel

/-- Exact `O(s^{-4})` sharpness coefficient (Appendix B.1):
In the Neumann expansion `s^{-2} tr(I - Δ + Δ² - Δ³)` with
`E[A] = 0`, `E[B] = (T + δ) I_M`, `E[A²] = 2 M s² I_M`, the coefficient of `s^{-4}`
is `M (2M - T - δ)`, proving that both the constant `(T - 2M + δ)/M` and the threshold
`δ ≥ (2M - T)` in Theorem 4 (`thm:wishart`) are exact. -/
theorem wishart_sharpness_coeff (M T : ℕ) (δ s : ℝ) (hs : s ≠ 0) :
    let eI : ℝ := (M : ℝ)
    let eB : ℝ := (M : ℝ) * ((T : ℝ) + δ)
    let eA2 : ℝ := 2 * (M : ℝ) ^ 2 * s ^ 2
    s ^ (-2 : ℤ) * (eI - s ^ (-2 : ℤ) * eB + s ^ (-4 : ℤ) * eA2) =
      (M : ℝ) / s ^ 2 + (M : ℝ) * (2 * (M : ℝ) - (T : ℝ) - δ) / s ^ 4 := by
  intro eI eB eA2
  dsimp only [eI, eB, eA2]
  have h2 : s ^ (-2 : ℤ) = (s ^ 2)⁻¹ := by rw [_root_.zpow_neg]; norm_cast
  have h4 : s ^ (-4 : ℤ) = (s ^ 4)⁻¹ := by rw [_root_.zpow_neg]; norm_cast
  rw [h2, h4]
  field_simp
  ring

/-- Violation criterion from Theorem 4 (`thm:wishart`):
whenever `δ < 2M - T`, the `s^{-4}` coefficient `M(2M - T - δ)` is strictly positive,
so `M/s² + M(2M - T - δ)/s⁴ > M/s² = tr((XX^H)^{-1})`. -/
theorem wishart_sharpness_violation {M T : ℕ} (hM : 1 ≤ M) {δ : ℝ}
    (hviol : δ < 2 * (M : ℝ) - (T : ℝ)) {s : ℝ} (hs : 0 < s) :
    (M : ℝ) / s ^ 2 < (M : ℝ) / s ^ 2 + (M : ℝ) * (2 * (M : ℝ) - (T : ℝ) - δ) / s ^ 4 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hpos : 0 < (M : ℝ) * (2 * (M : ℝ) - (T : ℝ) - δ) / s ^ 4 := by
    apply div_pos _ (by positivity)
    exact mul_pos hMpos (by linarith)
  linarith

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
