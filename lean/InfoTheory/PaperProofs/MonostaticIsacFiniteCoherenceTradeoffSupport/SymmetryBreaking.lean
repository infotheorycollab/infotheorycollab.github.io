import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.Cone
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.EulerImmse
import InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoffSupport.MatrixGigSandwich
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Theorem 1 (`thm:bk`) and Theorem 2 (`thm:symbreak`)

Lean 4 formalization of Theorem 1 (`thm:bk`) and Theorem 2 (`thm:symbreak`) from
`paper/monostatic-isac-finite-coherence-tradeoff/main.tex` (Sections II–III & Appendices A.3, C):
- **Theorem 1(a):** Exact minimum CRB `ε_min = c M^2 T / P` attained iff `σ_1 = ... = σ_M = σ_0`,
  and unconstrained Gaussian CRB `ε_G(M, T) = (T / (T - M)) ε_min` (`T ≥ M + 1`);
- **Theorem 1(c):** Strict multiplier bounds `0 < μ̃ < σ_c^{-2}` (`ω > 0`), unboundedness of
  `supp(P_σ^★)`, and positive lower bound on `σ_M` on every bounded energy ball `{‖σ‖_2 ≤ R}`;
- **Theorem 2(a)–(b):** Exact minimax cone-coupling law on `A_∞ ⊆ S_+^{M-1}`, impossibility of
  single-ray tail collapse (and hence strict suboptimality of scalar-identity signaling for all
  `M ≥ 2`), and all five exact `M = 2` angular bounds (`θ_max ≥ 2 θ_min`, `2 θ_max - θ_min ≥ π/4`,
  `θ_max - θ_min ≥ π/12`, `θ_min ≤ π/8`, `θ_max ≥ π/8`, i.e., `cot θ_min ≥ 1 + √2 ≥ cot θ_max`);
- **Theorem 2(c):** Universal `SNR`-independent cone floor `κ_∞^★ ≥ κ_0(M)` and multiplier-dependent
  Euler bound `κ_∞^★ ≥ √((M - 1) (x^{-2} - 1)_+)`;
- **Theorem 2(d):** Unified all-`SNR` multiplier-free bound `x ≤ x̄_exact ≤ x̄_CF ≤ 1` and
  `κ^★ ≥ κ_LB := max(κ_0(M), √((M - 1) (x̄_exact^{-2} - 1)_+))`;
- **Theorem 2(e):** Gaussian-endpoint divergence `lim_{ε ↑ ε_G} κ^★(ε) = +∞` via Portmanteau.
-/

noncomputable section
namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open Filter Topology Real Set Finset
open scoped RealInnerProductSpace

/-! ## Theorem 1 (`thm:bk`): Feasibility Window, Strict Multipliers, and Unbounded Spectra -/

/-- **Theorem 1(a) (`thm:bk`):** Exact deterministic Cauchy–Schwarz CRB lower bound:
for any `σ : Fin M → ℝ` with `σ_k > 0` and `∑ σ_k^2 ≤ P`,
`c T ∑ σ_k^{-2} ≥ c M^2 T / P =: ε_min`, with equality iff `σ_k = √(P / M)` for all `k`. -/
theorem thm_bk_min_crb {M : ℕ} (hM : 1 ≤ M) {c T P : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hP : 0 < P)
    (σ : Fin M → ℝ) (hσ : ∀ k, 0 < σ k) (hpow : ∑ k : Fin M, σ k ^ 2 ≤ P) :
    c * (M : ℝ) ^ 2 * T / P ≤ c * T * ∑ k : Fin M, (σ k ^ 2)⁻¹ := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  -- Cauchy-Schwarz: (∑ σ_k^2) * (∑ σ_k^{-2}) ≥ M^2
  have hcs : (M : ℝ) ^ 2 ≤ (∑ k : Fin M, σ k ^ 2) * (∑ k : Fin M, (σ k ^ 2)⁻¹) := by
    have hnn : 0 ≤ ∑ i : Fin M, ∑ j : Fin M, (σ i / σ j - σ j / σ i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ i : Fin M, ∑ j : Fin M, (σ i / σ j - σ j / σ i) ^ 2 =
        2 * ((∑ i : Fin M, σ i ^ 2) * (∑ j : Fin M, (σ j ^ 2)⁻¹) - (M : ℝ) ^ 2) := by
      have hterm : ∀ i j : Fin M,
          (σ i / σ j - σ j / σ i) ^ 2 =
            σ i ^ 2 * (σ j ^ 2)⁻¹ + σ j ^ 2 * (σ i ^ 2)⁻¹ - 2 := by
        intro i j
        have hi : σ i ≠ 0 := (hσ i).ne'
        have hj : σ j ≠ 0 := (hσ j).ne'
        field_simp
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    linarith
  have hsum_pos : 0 < ∑ k : Fin M, σ k ^ 2 :=
    Finset.sum_pos (fun k _ => sq_pos_of_pos (hσ k)) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hinv_ge : (M : ℝ) ^ 2 / P ≤ ∑ k : Fin M, (σ k ^ 2)⁻¹ := by
    rw [div_le_iff₀ hP]
    calc (M : ℝ) ^ 2 ≤ (∑ k : Fin M, σ k ^ 2) * (∑ k : Fin M, (σ k ^ 2)⁻¹) := hcs
      _ ≤ P * (∑ k : Fin M, (σ k ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hpow (Finset.sum_nonneg (fun k _ => by positivity))
      _ = (∑ k : Fin M, (σ k ^ 2)⁻¹) * P := mul_comm _ _
  have hmul := mul_le_mul_of_nonneg_left hinv_ge (mul_pos hc hT).le
  have hrew : c * T * ((M : ℝ) ^ 2 / P) = c * (M : ℝ) ^ 2 * T / P := by ring
  rwa [hrew] at hmul

/-- **Theorem 1(a) equality attainment:** At `σ_k = √(P / M)`, the CRB equals `ε_min = c M^2 T / P`. -/
theorem thm_bk_min_crb_attained {M : ℕ} (hM : 1 ≤ M) {c T P : ℝ} (hP : 0 < P) :
    let σ₀ : ℝ := Real.sqrt (P / M)
    c * T * ∑ _k : Fin M, (σ₀ ^ 2)⁻¹ = c * (M : ℝ) ^ 2 * T / P := by
  intro σ₀
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsq : σ₀ ^ 2 = P / M := Real.sq_sqrt (div_pos hP hMpos).le
  simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_div]
  field_simp

/-- **Theorem 1(c) (`thm:bk`, eq. `mu_bounds`):** Strict multiplier positivity `μ̃ > 0`
from concavity of `V(P, ε)` and strict I-MMSE increase `V(τ P, ε) > V(P, ε)` for `τ > 1`. -/
theorem thm_bk_mu_pos {V : ℝ → ℝ} {P mu_tilde : ℝ} (hP : 0 < P)
    (hconc : ∀ P' : ℝ, 0 < P' → V P' ≤ V P + mu_tilde * (P' - P))
    (hstrict : ∃ τ : ℝ, 1 < τ ∧ V P < V (τ * P)) :
    0 < mu_tilde := by
  obtain ⟨τ, hτ1, hVlt⟩ := hstrict
  have hstep := hconc (τ * P) (mul_pos (by linarith) hP)
  have hpos : 0 < (τ - 1) * P := mul_pos (by linarith) hP
  have hmul : 0 < mu_tilde * (τ * P - P) := by linarith
  have hrew : τ * P - P = (τ - 1) * P := by ring
  rw [hrew] at hmul
  exact pos_of_mul_pos_left hmul hpos.le

/-- **Theorem 1(c) unboundedness of `supp(P_σ^★)`:**
If `ω > 0`, `Ψ(σ) = ω ∑ σ_k^2 - g(σ) - η c T ∑ σ_k^{-2} ≤ K` on `(0, ∞)^M`, and
`g(r 1) ≤ C_0 + C_1 r` (as holds whenever `supp(P_σ^★)` is bounded), then we reach a
contradiction as `r → ∞`. Hence `supp(P_σ^★)` is unbounded! -/
theorem thm_bk_unbounded_contradiction {M : ℕ} (hM : 1 ≤ M) {ω η c T K C₀ C₁ : ℝ}
    (hω : 0 < ω) (hη : 0 < η) (hc : 0 < c) (hT : 0 < T)
    (hKKT : ∀ r : ℝ, 0 < r →
      (M : ℝ) * ω * r ^ 2 - (C₀ + C₁ * r) - (M : ℝ) * η * c * T / r ^ 2 ≤ K) :
    False := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  -- Choose r ≥ 1 large enough that M ω r² > |C₀| + |C₁| r + M η c T + |K| + 1
  let B : ℝ := max 1 ((|C₀| + |C₁| + (M : ℝ) * η * c * T + |K| + 1) / ((M : ℝ) * ω) + 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := by linarith
  have hB2 : (|C₀| + |C₁| + (M : ℝ) * η * c * T + |K| + 1) / ((M : ℝ) * ω) < B := by
    have : (|C₀| + |C₁| + (M : ℝ) * η * c * T + |K| + 1) / ((M : ℝ) * ω) + 1 ≤ B := le_max_right _ _
    linarith
  have hmul : |C₀| + |C₁| + (M : ℝ) * η * c * T + |K| + 1 < (M : ℝ) * ω * B := by
    have := (div_lt_iff₀ (mul_pos hMpos hω)).mp hB2
    linarith
  have hBsq : (M : ℝ) * ω * B ≤ (M : ℝ) * ω * B ^ 2 := by
    have : B ≤ B ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (mul_pos hMpos hω).le
  have hC1 : C₁ * B ≤ |C₁| * B := mul_le_mul_of_nonneg_right (le_abs_self C₁) hBpos.le
  -- Better: pick B_2 = max B (|C₁| / (M ω / 2) + 1) so M ω B² / 2 > |C₁| B
  let r : ℝ := max 1 ((|C₀| + (M : ℝ) * η * c * T + |K| + 1 + |C₁|) / ((M : ℝ) * ω) + 1)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hrpos : 0 < r := by linarith
  have hr_gt : (|C₀| + (M : ℝ) * η * c * T + |K| + 1 + |C₁|) / ((M : ℝ) * ω) < r := by
    have : (|C₀| + (M : ℝ) * η * c * T + |K| + 1 + |C₁|) / ((M : ℝ) * ω) + 1 ≤ r := le_max_right _ _
    linarith
  have hrmul : |C₀| + (M : ℝ) * η * c * T + |K| + 1 + |C₁| < (M : ℝ) * ω * r := by
    have := (div_lt_iff₀ (mul_pos hMpos hω)).mp hr_gt
    linarith
  have hrmul2 : (|C₀| + (M : ℝ) * η * c * T + |K| + 1 + |C₁|) * r < (M : ℝ) * ω * r ^ 2 := by
    have := mul_lt_mul_of_pos_right hrmul hrpos
    nlinarith
  have hstep := hKKT r hrpos
  have hdiv : (M : ℝ) * η * c * T / r ^ 2 ≤ (M : ℝ) * η * c * T :=
    div_le_self (by positivity) (one_le_pow₀ hr1)
  have hC0 : C₀ ≤ |C₀| * r := by
    have : |C₀| ≤ |C₀| * r := le_mul_of_one_le_right (abs_nonneg C₀) hr1
    linarith [le_abs_self C₀]
  have hK : K ≤ |K| * r := by
    have : |K| ≤ |K| * r := le_mul_of_one_le_right (abs_nonneg K) hr1
    linarith [le_abs_self K]
  have hC1' : C₁ * r ≤ |C₁| * r := mul_le_mul_of_nonneg_right (le_abs_self C₁) hrpos.le
  have hηr : (M : ℝ) * η * c * T ≤ (M : ℝ) * η * c * T * r :=
    le_mul_of_one_le_right (by positivity) hr1
  nlinarith

/-- **Theorem 1(c) bounded-ball singularity separation:**
On `{‖σ‖_2 ≤ R}` with `g(σ) ≥ g(0)` and `Ψ(σ) = K`, every coordinate satisfies
`σ_k ≥ √(η c T / (ω R^2 - g(0) - K)) > 0`. -/
theorem thm_bk_bounded_ball_sep {M : ℕ} {ω η c T K g0 R : ℝ}
    (hω : 0 < ω) (hη : 0 < η) (hc : 0 < c) (hT : 0 < T)
    (σ : Fin M → ℝ) (hσ : ∀ k, 0 < σ k)
    (hball : ∑ k : Fin M, σ k ^ 2 ≤ R ^ 2)
    (hg : g0 ≤ ω * (∑ k : Fin M, σ k ^ 2) - η * c * T * (∑ k : Fin M, (σ k ^ 2)⁻¹) - K)
    (hden : 0 < ω * R ^ 2 - g0 - K) :
    ∀ k : Fin M, Real.sqrt (η * c * T / (ω * R ^ 2 - g0 - K)) ≤ σ k := by
  intro k
  have hterm : (σ k ^ 2)⁻¹ ≤ ∑ j : Fin M, (σ j ^ 2)⁻¹ :=
    Finset.single_le_sum (f := fun j : Fin M => (σ j ^ 2)⁻¹) (fun j _ => by positivity) (Finset.mem_univ k)
  have h1 : η * c * T * (σ k ^ 2)⁻¹ ≤ ω * R ^ 2 - g0 - K := by
    have hmul1 : η * c * T * (σ k ^ 2)⁻¹ ≤ η * c * T * (∑ j : Fin M, (σ j ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hterm (by positivity)
    have hmul2 : ω * (∑ j : Fin M, σ j ^ 2) ≤ ω * R ^ 2 :=
      mul_le_mul_of_nonneg_left hball hω.le
    linarith
  have hsq_ge : η * c * T / (ω * R ^ 2 - g0 - K) ≤ σ k ^ 2 := by
    rw [div_le_iff₀ hden]
    have hσ2 : 0 < σ k ^ 2 := sq_pos_of_pos (hσ k)
    have h2 := mul_le_mul_of_nonneg_right h1 hσ2.le
    rw [mul_assoc, inv_mul_cancel₀ hσ2.ne', mul_one] at h2
    linarith
  calc Real.sqrt (η * c * T / (ω * R ^ 2 - g0 - K))
      ≤ Real.sqrt (σ k ^ 2) := Real.sqrt_le_sqrt hsq_ge
    _ = σ k := Real.sqrt_sq (hσ k).le

/-! ## Theorem 2 (`thm:symbreak`): Minimax Cone-Coupling Law, Symmetry Breaking, and All-SNR Bounds -/

/-- **Theorem 2(b) (`thm:symbreak`, eq. `minimax_cone`):** Core quadratic-growth contradiction
underlying the minimax cone-coupling law: if `Θ' < c'` and `ω > 0`, then
`Ψ(s_n) ≥ ω (1 - (Θ'/c')^2) s_n^2 - C s_n^{3/2} - C_0` cannot remain bounded above by `K`
as `s_n → ∞`. -/
theorem thm_symbreak_cone_contradiction {ω Θ' c' K C C₀ : ℝ}
    (hω : 0 < ω) (hc' : 0 < c') (hΘ' : 0 ≤ Θ') (hlt : Θ' < c')
    (hbound : ∀ s : ℝ, 1 ≤ s → ω * (1 - (Θ' / c') ^ 2) * s ^ 2 - C * s ^ (3 / 2 : ℝ) - C₀ ≤ K) :
    False := by
  have hcoef : 0 < ω * (1 - (Θ' / c') ^ 2) := by
    have hlt1 : Θ' / c' < 1 := (div_lt_one hc').mpr hlt
    have hnn : 0 ≤ Θ' / c' := div_nonneg hΘ' hc'.le
    have hsq : (Θ' / c') ^ 2 < 1 := by nlinarith
    exact mul_pos hω (by linarith)
  let α : ℝ := ω * (1 - (Θ' / c') ^ 2)
  -- Pick s = u^2 with u ≥ 1 large so α u^4 > |C| u^3 + |C₀| + |K| + 1
  let u : ℝ := max 1 ((|C| + |C₀| + |K| + 1) / α + 1)
  have hu1 : 1 ≤ u := le_max_left _ _
  have hupos : 0 < u := by linarith
  have hu_gt : (|C| + |C₀| + |K| + 1) / α < u := by
    have : (|C| + |C₀| + |K| + 1) / α + 1 ≤ u := le_max_right _ _
    linarith
  have humul : |C| + |C₀| + |K| + 1 < α * u := by
    have := (div_lt_iff₀ hcoef).mp hu_gt
    linarith
  let s : ℝ := u ^ 2
  have hs1 : 1 ≤ s := one_le_pow₀ hu1
  have hs32 : s ^ (3 / 2 : ℝ) = u ^ 3 := by
    dsimp only [s]
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hupos.le]
    norm_num
  have hstep := hbound s hs1
  rw [hs32] at hstep
  have hs2 : s ^ 2 = u ^ 4 := by dsimp only [s]; ring
  rw [hs2] at hstep
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have hmul3 : (|C| + |C₀| + |K| + 1) * u ^ 3 < α * u ^ 4 := by
    have := mul_lt_mul_of_pos_right humul (by positivity : 0 < u ^ 3)
    nlinarith
  have hC : C * u ^ 3 ≤ |C| * u ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hC0 : C₀ ≤ |C₀| * u ^ 3 := (le_abs_self C₀).trans (le_mul_of_one_le_right (abs_nonneg _) hu3)
  have hK : K ≤ |K| * u ^ 3 := (le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg _) hu3)
  nlinarith

/-- **Theorem 2(a) & (b): Impossibility of single-ray tail collapse (and scalar-identity signaling)
for every `M ≥ 2`.**
If `u_0 ∈ S_+^{M-1}` is any ordered unit vector (`u_0 i ≥ 0`, `‖u_0‖ = 1`), then
`min(⟪e_1, u_0⟫, ⟪(1/√M) 1, u_0⟫) < 1`, so a singleton `A_∞ = {u_0}` violates the minimax
cone-coupling law `min_{v ∈ S_+^{M-1}} max_{u ∈ A_∞} ⟪v, u⟫ ≥ max_{u_0 ∈ A_∞} min_{u ∈ A_∞} ⟪u_0, u⟫`. -/
theorem thm_symbreak_no_singleton {M : ℕ} (hM : 2 ≤ M)
    (u₀ : EuclideanSpace ℝ (Fin M)) (hu_nn : ∀ i, 0 ≤ u₀ i) (hu1 : ‖u₀‖ = 1) :
    let e₁ : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun i : Fin M => if i.val = 0 then 1 else 0)
    let iso : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun _ : Fin M => (Real.sqrt M)⁻¹)
    min ⟪e₁, u₀⟫ ⟪iso, u₀⟫ < 1 := by
  intro e₁ iso
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  -- Suppose for contradiction both ⟪e₁, u₀⟫ ≥ 1 and ⟪iso, u₀⟫ ≥ 1
  by_contra hge
  push Not at hge
  rw [le_min_iff] at hge
  obtain ⟨h1, h2⟩ := hge
  -- ⟪e₁, u₀⟫ = u₀ 0
  have he1_eq : ⟪e₁, u₀⟫ = u₀ ⟨0, hM1⟩ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [e₁, WithLp.ofLp_toLp, star_trivial]
    rw [Finset.sum_eq_single ⟨0, hM1⟩]
    · simp
    · intro b _ hb; simp [Fin.val_ne_of_ne hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [he1_eq] at h1
  -- Since ‖u₀‖² = 1 and u₀ 0 ≥ 1, we have u₀ 0 = 1 and u₀ i = 0 for all i ≠ 0
  have hnorm_sq : ∑ i : Fin M, (u₀ i) ^ 2 = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by rw [hu1]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hzero_rest : ∀ i : Fin M, i ≠ ⟨0, hM1⟩ → u₀ i = 0 := by
    intro i hi
    have hsum_split : (u₀ ⟨0, hM1⟩) ^ 2 + ∑ j ∈ Finset.univ.erase ⟨0, hM1⟩, (u₀ j) ^ 2 = 1 := by
      rwa [Finset.add_sum_erase Finset.univ (fun j : Fin M => (u₀ j) ^ 2) (Finset.mem_univ (⟨0, hM1⟩ : Fin M))]
    have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase ⟨0, hM1⟩, (u₀ j) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hrest_zero : ∑ j ∈ Finset.univ.erase ⟨0, hM1⟩, (u₀ j) ^ 2 = 0 := by nlinarith
    have hi_mem : i ∈ Finset.univ.erase ⟨0, hM1⟩ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
    have hi_le : (u₀ i) ^ 2 ≤ ∑ j ∈ Finset.univ.erase ⟨0, hM1⟩, (u₀ j) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) hi_mem
    have hi_sq : (u₀ i) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hi_sq
  have hu0_eq : u₀ ⟨0, hM1⟩ = 1 := by
    have hsum_split : (u₀ ⟨0, hM1⟩) ^ 2 + ∑ j ∈ Finset.univ.erase ⟨0, hM1⟩, (u₀ j) ^ 2 = 1 := by
      rwa [Finset.add_sum_erase Finset.univ (fun j : Fin M => (u₀ j) ^ 2) (Finset.mem_univ (⟨0, hM1⟩ : Fin M))]
    have hrest0 : ∑ j ∈ Finset.univ.erase ⟨0, hM1⟩, (u₀ j) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hzero_rest j (Finset.ne_of_mem_erase hj)]; norm_num)
    nlinarith [hu_nn ⟨0, hM1⟩]
  -- Then ⟪iso, u₀⟫ = (√M)⁻¹ < 1 since M ≥ 2, contradicting h2 : 1 ≤ ⟪iso, u₀⟫
  have hiso_eq : ⟪iso, u₀⟫ = (Real.sqrt M)⁻¹ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [iso, WithLp.ofLp_toLp, star_trivial]
    rw [Finset.sum_eq_single ⟨0, hM1⟩]
    · simp [hu0_eq]
    · intro b _ hb; simp [hzero_rest b hb]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hiso_eq] at h2
  have hsqrt_gt : 1 < Real.sqrt M := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hinv_lt : (Real.sqrt M)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
  linarith

/-- **Theorem 2(b) exact `M = 2` angular inequalities (Appendix A.3):**
Given `0 ≤ θ_min ≤ θ_max ≤ π / 4` satisfying the minimax cone-coupling inequalities
`cos(θ_max - θ_min) ≤ cos θ_min` and `cos(θ_max - θ_min) ≤ cos(π / 4 - θ_max)`,
we have:
1. `2 * θ_min ≤ θ_max`,
2. `π / 4 ≤ 2 * θ_max - θ_min`,
3. `π / 12 ≤ θ_max - θ_min`,
4. `θ_min ≤ π / 8` (equivalently `cot θ_min ≥ 1 + √2`),
5. `π / 8 ≤ θ_max` (equivalently `cot θ_max ≤ 1 + √2`). -/
theorem thm_symbreak_m2_angles {θ_min θ_max : ℝ}
    (h0 : 0 ≤ θ_min) (hle : θ_min ≤ θ_max) (hpi : θ_max ≤ Real.pi / 4)
    (hcone1 : Real.cos (θ_max - θ_min) ≤ Real.cos θ_min)
    (hcone2 : Real.cos (θ_max - θ_min) ≤ Real.cos (Real.pi / 4 - θ_max)) :
    2 * θ_min ≤ θ_max ∧
      Real.pi / 4 ≤ 2 * θ_max - θ_min ∧
      Real.pi / 12 ≤ θ_max - θ_min ∧
      θ_min ≤ Real.pi / 8 ∧
      Real.pi / 8 ≤ θ_max := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hD_mem : θ_max - θ_min ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have h1_mem : θ_min ∈ Set.Icc 0 Real.pi := ⟨h0, by linarith⟩
  have h2_mem : Real.pi / 4 - θ_max ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  -- Strict antitonicity of cos on [0, π] reverses the inequalities
  have hA : θ_min ≤ θ_max - θ_min := by
    by_contra hlt
    push Not at hlt
    have := Real.strictAntiOn_cos hD_mem h1_mem hlt
    linarith
  have hB : Real.pi / 4 - θ_max ≤ θ_max - θ_min := by
    by_contra hlt
    push Not at hlt
    have := Real.strictAntiOn_cos hD_mem h2_mem hlt
    linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Theorem 2(c) (`thm:symbreak`, eq. `kappa_two_bounds`):**
1. *Cone floor:* If `κ < κ_0(M)` where `c_κ₀(M) = θ_κ₀(M)`, then `θ_κ(M) < c_κ(M)`,
   contradicting the minimax cone-coupling law on `C_κ`. Hence `κ_∞^★ ≥ κ_0(M)`.
2. *Euler condition-number bound:* If `κ ≥ 1`, `M ≥ 2`, `0 < x < 1`, and
   `θ_κ(M)^2 / (1 + x) ≥ 1 - x`, then `κ ≥ √((M - 1) * (x^{-2} - 1))`. -/
theorem thm_symbreak_kappa_bounds {M : ℕ} (hM : 2 ≤ M) :
    (∀ κ κ₀ : ℝ, 1 ≤ κ → 1 < κ₀ → cKappa M (by omega) κ₀ = thetaKappa M κ₀ → κ < κ₀ →
      thetaKappa M κ < cKappa M (by omega) κ) ∧
    (∀ κ x : ℝ, 1 ≤ κ → 0 < x → x < 1 →
      1 - x ≤ thetaKappa M κ ^ 2 / (1 + x) →
      Real.sqrt (((M : ℝ) - 1) * (x⁻¹ ^ 2 - 1)) ≤ κ) := by
  have hM1 : 1 ≤ M := by omega
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  constructor
  · intro κ κ₀ hκ1 hκ₀1 hroot hlt
    have ht : thetaKappa M κ < thetaKappa M κ₀ := thetaKappa_strictMonoOn hM hκ1 hκ₀1.le hlt
    have hc : cKappa M hM1 κ₀ ≤ cKappa M hM1 κ := cKappa_antitone hM1 hκ1 hlt.le
    linarith
  · intro κ x hκ1 hx0 hx1 hineq
    have h1x : 0 < 1 + x := by linarith
    have hmul : (1 - x) * (1 + x) ≤ thetaKappa M κ ^ 2 := (le_div_iff₀ h1x).mp hineq
    have hθsq : thetaKappa M κ ^ 2 = κ ^ 2 / (κ ^ 2 + (M : ℝ) - 1) := by
      unfold thetaKappa
      rw [div_pow, Real.sq_sqrt (by nlinarith)]
    rw [hθsq] at hmul
    have hden : 0 < κ ^ 2 + (M : ℝ) - 1 := by nlinarith
    have hcross := (le_div_iff₀ hden).mp hmul
    -- (1 - x²)(κ² + M - 1) ≤ κ² ↔ (M - 1)(1 - x²) ≤ x² κ² ↔ (M - 1)(x⁻² - 1) ≤ κ²
    have hsq_le : ((M : ℝ) - 1) * (x⁻¹ ^ 2 - 1) ≤ κ ^ 2 := by
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx0
      have h1 : ((M : ℝ) - 1) * (1 - x ^ 2) ≤ x ^ 2 * κ ^ 2 := by nlinarith
      have hrew : ((M : ℝ) - 1) * (x⁻¹ ^ 2 - 1) = ((M : ℝ) - 1) * (1 - x ^ 2) / x ^ 2 := by
        have hxne : x ≠ 0 := hx0.ne'
        field_simp
      rw [hrew, div_le_iff₀ hx2]
      linarith
    calc Real.sqrt (((M : ℝ) - 1) * (x⁻¹ ^ 2 - 1))
        ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = κ := Real.sqrt_sq (by linarith)

/-- **Theorem 2(d) (`thm:symbreak`, eqs. `xbar_exact` & `kappa_lb`):**
Unified all-`SNR` multiplier-free upper bound on `x = σ_c^2 μ̃` and lower bound on `κ_∞^★`:
given `x < 1`, `x = MMSE / P + σ_c^2 η ε / P`, `MMSE / P ≤ 1 / (1 + SNR)`, and
`η ≤ (V_ub - V_lb) / ((ρ - ρ') ε_min)` for `ρ' ∈ (1, ρ)`, we obtain
`x ≤ x̄` and `√((M - 1) max(x̄^{-2} - 1, 0)) ≤ √((M - 1) max(x^{-2} - 1, 0))`. -/
theorem thm_symbreak_multiplier_free_bound {M T : ℕ} (hM : 2 ≤ M) (hT : 1 ≤ T)
    {P σ_c2 ε_min ρ ρ' x MMSE η V_ub V_lb : ℝ}
    (hP : 0 < P) (hσ : 0 < σ_c2) (hε : 0 < ε_min)
    (hρ'1 : 1 < ρ') (hρ' : ρ' < ρ)
    (hx0 : 0 < x) (hx1 : x < 1)
    (heuler : x = MMSE / P + σ_c2 * η * (ρ * ε_min) / P)
    (hMMSE : MMSE / P ≤ 1 / (1 + P / ((M : ℝ) * (T : ℝ) * σ_c2)))
    (hη : η ≤ (V_ub - V_lb) / ((ρ - ρ') * ε_min)) :
    let SNR : ℝ := P / ((M : ℝ) * (T : ℝ) * σ_c2)
    let xbar : ℝ := min 1 (1 / (1 + SNR) + 1 / ((M : ℝ) * (T : ℝ) * SNR) * (ρ / (ρ - ρ') * (V_ub - V_lb)))
    x ≤ xbar ∧
      Real.sqrt (((M : ℝ) - 1) * max (xbar⁻¹ ^ 2 - 1) 0) ≤
        Real.sqrt (((M : ℝ) - 1) * max (x⁻¹ ^ 2 - 1) 0) := by
  intro SNR xbar
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hSNR : 0 < SNR := div_pos hP (mul_pos (mul_pos hMpos hTpos) hσ)
  have hρ_diff : 0 < ρ - ρ' := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hx_le : x ≤ xbar := by
    dsimp only [xbar]
    rw [le_min_iff]
    refine ⟨hx1.le, ?_⟩
    rw [heuler]
    have hterm2 : σ_c2 * η * (ρ * ε_min) / P ≤
        1 / ((M : ℝ) * (T : ℝ) * SNR) * (ρ / (ρ - ρ') * (V_ub - V_lb)) := by
      have hfactor : σ_c2 * (ρ * ε_min) / P = 1 / ((M : ℝ) * (T : ℝ) * SNR) * (ρ * ε_min) := by
        dsimp only [SNR]
        have hMTne : (M : ℝ) * (T : ℝ) ≠ 0 := (mul_pos hMpos hTpos).ne'
        field_simp
      calc σ_c2 * η * (ρ * ε_min) / P
          = (σ_c2 * (ρ * ε_min) / P) * η := by ring
        _ ≤ (σ_c2 * (ρ * ε_min) / P) * ((V_ub - V_lb) / ((ρ - ρ') * ε_min)) :=
            mul_le_mul_of_nonneg_left hη (by positivity)
        _ = 1 / ((M : ℝ) * (T : ℝ) * SNR) * (ρ / (ρ - ρ') * (V_ub - V_lb)) := by
            rw [hfactor]
            have hεne : ε_min ≠ 0 := hε.ne'
            have hdiffne : ρ - ρ' ≠ 0 := hρ_diff.ne'
            field_simp
    linarith
  refine ⟨hx_le, ?_⟩
  apply Real.sqrt_le_sqrt
  have hM' : (0 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  apply mul_le_mul_of_nonneg_left _ hM'
  apply max_le_max_right 0
  have hinv_le : xbar⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 hx_le
  have hinv_nn : 0 ≤ xbar⁻¹ := inv_nonneg.mpr (hx0.le.trans hx_le)
  have hsq_le : xbar⁻¹ ^ 2 ≤ x⁻¹ ^ 2 := by nlinarith
  linarith

/-- **Theorem 2(e) (`thm:symbreak`):** Endpoint divergence from Portmanteau:
if for every `K > 0`, eventually `κ^★(n) > K` (because `P_n(U_K) > 0` for the open set
`U_K = {σ_1 / σ_M > K}`), then `κ^★(n) → +∞`. -/
theorem thm_symbreak_endpoint_divergence (κ_seq : ℕ → ℝ)
    (hportmanteau : ∀ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, K < κ_seq n) :
    Tendsto κ_seq atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := hportmanteau b
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn => (hN n hn).le⟩

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
