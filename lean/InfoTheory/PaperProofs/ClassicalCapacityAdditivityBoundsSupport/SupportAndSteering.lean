import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Basic
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.CitedInputs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Proposition 1 (Support Restriction & Choi-Rank Obstruction) and Lemma 1 (Rescaled Block-Positivity & Directional Covariance)

Formalizes:
- **Proposition 1 (`prop:support`)**:
  1. `prop_support_minOut_ge_max`: `S_min(N ⊗ M) ≥ max(S_min(N), S_min(M))` and `S_min(N) = 0 → δ(N, M) = 0`.
  2. `prop_support_restriction_gap`: restricting to local Schmidt supports preserves `δ > 0` and rules out pure outputs.
  3. `prop_support_choi_rank_ge_succ`: any qubit-output channel on `M_r` (`r ≥ 1`) with no pure output
     has Stinespring environment dimension `e ≥ r + 1`.
- **Lemma 1 (`lem:steering`)**:
  1. `lem_steering_rescaled_blockPositive`: `(D_{1/R} ⊗ D_{1/S})((N ⊗ M)(ρ))` is block-positive.
  2. `lem_steering_blockPositive_iff_ellipsoid`: equivalence of block-positivity of `τ̃` with the
     two-sided steering-ellipsoid inequalities `‖S a + T n‖ ≤ R (S + b·n)` and `‖R b + Tᵀ m‖ ≤ S (R + a·m)`.
  3. `lem_steering_directional_covariance`: directional covariance bounds
     `‖C n‖² ≤ (R² - ‖a‖²)(S² - (b·n)²)` and `‖Cᵀ m‖² ≤ (S² - ‖b‖²)(R² - (a·m)²)`.
-/

open Matrix InfoTheory.Bridge
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

noncomputable section

/-! ### Proposition 1: Support Restriction and Choi-Rank Obstruction -/

/-- **Proposition 1(1a):** Under Gour–Roy (2008) entanglement-of-formation monotonicity,
    `S_min(N ⊗ M) ≥ max(S_min(N), S_min(M))` for all positive-dimensional CPTP channels `N, M`. -/
theorem prop_support_minOut_ge_max {d₁ d₂ e₁ e₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hGR : GourRoyEFMonotonicity)
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂) :
    max (minOutNat N) (minOutNat M) ≤ minOutNatTensor N M := by
  exact max_le (hGR hd₁ hd₂ he₁ he₂ N M)
    (minOutNatTensor_comm N M ▸ hGR he₁ he₂ hd₁ hd₂ M N)

/-- **Proposition 1(1b):** If `S_min(N) = 0` (pure output), then `δ(N, M) = 0`
    for every positive-dimensional CPTP partner `M`. -/
theorem prop_support_pure_output_additive {d₁ d₂ e₁ e₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hGR : GourRoyEFMonotonicity)
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂)
    (hpure : minOutNat N = 0) :
    additivityGap N M = 0 := by
  unfold additivityGap
  have hge := prop_support_minOut_ge_max hd₁ hd₂ he₁ he₂ hGR N M
  have hM : minOutNat M ≤ minOutNatTensor N M := le_trans (le_max_right _ _) hge
  have hsub := minOutNatTensor_le_add hd₁ he₁ N M
  linarith

/-- Restriction of a quantum channel `N : M_d₁ → M_d₂` to an `r`-dimensional subspace
    embedded via an isometry `V : M_{d₁ × r}(ℂ)` (`Vᴴ * V = 1`). -/
def restrictChannel {d₁ d₂ r : ℕ} (N : QuantumChannel d₁ d₂)
    (V : Matrix (Fin d₁) (Fin r) ℂ) (hV : Vᴴ * V = 1) : QuantumChannel r d₂ where
  numKraus := N.numKraus
  kraus := fun a => N.kraus a * V
  tracePreserving := by
    have h : ∑ a : Fin N.numKraus, (N.kraus a * V)ᴴ * (N.kraus a * V) =
        Vᴴ * (∑ a : Fin N.numKraus, (N.kraus a)ᴴ * N.kraus a) * V := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
    rw [h, N.tracePreserving, Matrix.mul_one, hV]

theorem restrictChannel_applyMat {d₁ d₂ r : ℕ} (N : QuantumChannel d₁ d₂)
    (V : Matrix (Fin d₁) (Fin r) ℂ) (hV : Vᴴ * V = 1) (ρ : Matrix (Fin r) (Fin r) ℂ) :
    (restrictChannel N V hV).applyMat ρ = N.applyMat (V * ρ * Vᴴ) := by
  unfold restrictChannel QuantumChannel.applyMat
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem minOutNat_le_restrictChannel {d₁ d₂ r : ℕ} (hr : 0 < r)
    (N : QuantumChannel d₁ d₂) (V : Matrix (Fin d₁) (Fin r) ℂ) (hV : Vᴴ * V = 1) :
    minOutNat N ≤ minOutNat (restrictChannel N V hV) := by
  have hBdd : BddBelow { x : ℝ | ∃ ρ : DensityMatrix d₁, x = natEntropy (N.applyMat ρ.mat) } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ρ, rfl⟩
    exact natEntropy_nonneg_of_posSemidef_trace_one
      (applyMat_posSemidef N ρ.posSemidef) (by rw [applyMat_trace, ρ.trace_one])
  have hne : { x : ℝ | ∃ ρ : DensityMatrix r, x = natEntropy ((restrictChannel N V hV).applyMat ρ.mat) }.Nonempty :=
    ⟨_, basisZeroDensity hr, rfl⟩
  unfold minOutNat
  apply le_csInf hne
  rintro _ ⟨ρ, rfl⟩
  rw [restrictChannel_applyMat]
  let ρ' : DensityMatrix d₁ :=
    ⟨V * ρ.mat * Vᴴ, ρ.posSemidef.mul_mul_conjTranspose_same V, by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, ρ.trace_one]⟩
  exact csInf_le hBdd ⟨ρ', rfl⟩

/-- **Proposition 1(2a):** Restricting `N, M` to `r`-dimensional local Schmidt supports
    via isometries `V_S, V_T` preserves `S_min(N ⊗ M)` when a minimizer lies in `ran(V_S ⊗ V_T)`,
    can only increase single-channel minima, and forces `δ(N_S, M_T) ≥ δ(N, M) > 0`
    and `S_min(N_S) > 0`, `S_min(M_T) > 0`. -/
theorem prop_support_restriction_gap {d₁ e₁ r : ℕ} (hd₁ : 0 < d₁) (he₁ : 0 < e₁) (hr : 0 < r)
    (hGR : GourRoyEFMonotonicity)
    (N : QuantumChannel d₁ 2) (M : QuantumChannel e₁ 2)
    (VS : Matrix (Fin d₁) (Fin r) ℂ) (hVS : VSᴴ * VS = 1)
    (VT : Matrix (Fin e₁) (Fin r) ℂ) (hVT : VTᴴ * VT = 1)
    (ρ₀ : DensityMatrix (r * r))
    (hmin : natEntropy (tensorChannelApply (restrictChannel N VS hVS) (restrictChannel M VT hVT) ρ₀.mat) =
      minOutNatTensor N M)
    (hgap : 0 < additivityGap N M) :
    let NS := restrictChannel N VS hVS
    let MT := restrictChannel M VT hVT
    additivityGap N M ≤ additivityGap NS MT ∧
    0 < additivityGap NS MT ∧
    0 < minOutNat NS ∧ 0 < minOutNat MT := by
  intro NS MT
  have hNS : minOutNat N ≤ minOutNat NS := minOutNat_le_restrictChannel hr N VS hVS
  have hMT : minOutNat M ≤ minOutNat MT := minOutNat_le_restrictChannel hr M VT hVT
  have hTens_le : minOutNatTensor NS MT ≤ minOutNatTensor N M := by
    have hBdd : BddBelow { x : ℝ | ∃ ρ : DensityMatrix (r * r),
        x = natEntropy (tensorChannelApply NS MT ρ.mat) } := by
      refine ⟨0, ?_⟩
      rintro _ ⟨ρ, rfl⟩
      exact natEntropy_nonneg_of_posSemidef_trace_one
        (tensorChannelApply_posSemidef NS MT ρ.posSemidef) (by rw [tensorChannelApply_trace, ρ.trace_one])
    rw [← hmin]
    exact csInf_le hBdd ⟨ρ₀, rfl⟩
  have hge : additivityGap N M ≤ additivityGap NS MT := by
    unfold additivityGap; linarith
  have hpos : 0 < additivityGap NS MT := lt_of_lt_of_le hgap hge
  have hmax := prop_support_minOut_ge_max hr (by norm_num) hr (by norm_num) hGR NS MT
  have hNS_pos : 0 < minOutNat NS := by
    by_contra h
    have h0 : minOutNat NS = 0 := le_antisymm (not_lt.mp h) (minOutNat_nonneg NS)
    unfold additivityGap at hpos
    have : minOutNat MT ≤ minOutNatTensor NS MT := le_trans (le_max_right _ _) hmax
    linarith
  have hMT_pos : 0 < minOutNat MT := by
    by_contra h
    have h0 : minOutNat MT = 0 := le_antisymm (not_lt.mp h) (minOutNat_nonneg MT)
    unfold additivityGap at hpos
    have : minOutNat NS ≤ minOutNatTensor NS MT := le_trans (le_max_left _ _) hmax
    linarith
  exact ⟨hge, hpos, hNS_pos, hMT_pos⟩

/-- Qubit output Gram matrix `G(u)` of a Stinespring isometry `V = |0⟩ F₀ + |1⟩ F₁` on a vector `u`:
    `G(u)_{ab} = ⟨F_b u, F_a u⟩ = (F_b u)ᴴ (F_a u)`. -/
def stinespringOutput {r e : ℕ} (F₀ F₁ : Matrix (Fin e) (Fin r) ℂ) (u : Fin r → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![star (F₀ *ᵥ u) ⬝ᵥ (F₀ *ᵥ u), star (F₁ *ᵥ u) ⬝ᵥ (F₀ *ᵥ u);
     star (F₀ *ᵥ u) ⬝ᵥ (F₁ *ᵥ u), star (F₁ *ᵥ u) ⬝ᵥ (F₁ *ᵥ u)]

/-- If `F₀ u` and `F₁ u` are linearly dependent over `ℂ`, then `det (stinespringOutput F₀ F₁ u) = 0`
    (the qubit output is rank-1, i.e., pure). -/
theorem stinespringOutput_det_eq_zero_of_dep {r e : ℕ}
    (F₀ F₁ : Matrix (Fin e) (Fin r) ℂ) (u : Fin r → ℂ)
    (c₀ c₁ : ℂ) (hc : c₀ ≠ 0 ∨ c₁ ≠ 0)
    (hdep : c₀ • (F₀ *ᵥ u) + c₁ • (F₁ *ᵥ u) = 0) :
    (stinespringOutput F₀ F₁ u).det = 0 := by
  unfold stinespringOutput
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.head_fin_const]
  rcases hc with hc0 | hc1
  · have hF0 : F₀ *ᵥ u = (-(c₁ / c₀)) • (F₁ *ᵥ u) := by
      ext i
      have hi := congr_fun hdep i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      field_simp
      linear_combination hi
    rw [hF0]
    simp only [Pi.star_def, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  · have hF1 : F₁ *ᵥ u = (-(c₀ / c₁)) • (F₀ *ᵥ u) := by
      ext i
      have hi := congr_fun hdep i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      field_simp
      linear_combination hi
    rw [hF1]
    simp only [Pi.star_def, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring

/-- **Proposition 1(2b) (Choi-rank obstruction):**
    Let `F₀, F₁ : M_{e × r}(ℂ)` form a Stinespring isometry of a qubit-output channel on `M_r(ℂ)`
    (`r ≥ 1`). If `e ≤ r`, then there exists a nonzero vector `u ∈ ℂ^r` for which `F₀ u` and `F₁ u`
    are linearly dependent, so `det(stinespringOutput F₀ F₁ u) = 0` (the channel has a pure output).
    Contrapositively, if the channel has no pure output, then `e ≥ r + 1`. -/
theorem prop_support_choi_rank_ge_succ {r e : ℕ} (hr : 1 ≤ r)
    (F₀ F₁ : Matrix (Fin e) (Fin r) ℂ)
    (hNoPure : ∀ u : Fin r → ℂ, u ≠ 0 → (stinespringOutput F₀ F₁ u).det ≠ 0) :
    r + 1 ≤ e := by
  by_contra hlt
  have her : e ≤ r := Nat.lt_succ_iff.mp (not_le.mp hlt)
  -- Case 1: F₀ has a nontrivial kernel vector
  by_cases hker : ∃ u : Fin r → ℂ, u ≠ 0 ∧ F₀ *ᵥ u = 0
  · rcases hker with ⟨u, hu, h0⟩
    have hdet := stinespringOutput_det_eq_zero_of_dep F₀ F₁ u 1 0 (Or.inl one_ne_zero)
      (by simp [h0])
    exact hNoPure u hu hdet
  · -- Case 2: F₀ is injective, forcing e = r
    push_neg at hker
    have hinj : Function.Injective (Matrix.mulVecLin F₀) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      by_contra hne
      exact hker u hne hu
    have hre : r ≤ e := by
      have hcard := LinearMap.finrank_le_finrank_of_injective hinj
      simpa [Module.finrank_fin_fun] using hcard
    have heq : e = r := le_antisymm her hre
    subst heq
    -- Now F₀ is a square invertible complex matrix of size r ≥ 1
    have hdet0 : F₀.det ≠ 0 := by
      intro hdet0
      obtain ⟨u, hu, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      exact hker u hu h0
    let A : Matrix (Fin e) (Fin e) ℂ := F₀⁻¹ * F₁
    -- Since e ≥ 1 and ℂ is algebraically closed, A.charpoly has a complex root μ
    have hdeg : 0 < A.charpoly.natDegree := by
      rw [Matrix.charpoly_natDegree_eq_dim]
      simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hr
    have hnotconst : A.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero]
      exact_mod_cast hdeg.ne'
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root A.charpoly hnotconst
    have hdetA : (μ • (1 : Matrix (Fin e) (Fin e) ℂ) - A).det = 0 := by
      have hsc : Matrix.scalar (Fin e) μ = μ • (1 : Matrix (Fin e) (Fin e) ℂ) := by
        ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, h]
      rw [← hsc, ← Matrix.eval_charpoly]
      exact hμ
    obtain ⟨u, hu, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetA
    -- Multiply (μ I - F₀⁻¹ F₁) u = 0 on the left by F₀
    have hF1u : F₀ *ᵥ ((μ • (1 : Matrix (Fin e) (Fin e) ℂ) - A) *ᵥ u) = 0 := by
      rw [hAu, Matrix.mulVec_zero]
    have hF0inv : F₀ * F₀⁻¹ = 1 := Matrix.mul_nonsing_inv F₀ (isUnit_iff_ne_zero.mpr hdet0)
    have hdep : μ • (F₀ *ᵥ u) + (-1 : ℂ) • (F₁ *ᵥ u) = 0 := by
      have h1 : F₀ * (μ • (1 : Matrix (Fin e) (Fin e) ℂ) - A) = μ • F₀ - F₁ := by
        dsimp only [A]
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hF0inv,
          Matrix.one_mul]
      rw [Matrix.mulVec_mulVec, h1, Matrix.sub_mulVec, Matrix.smul_mulVec] at hF1u
      ext i
      have hi := congr_fun hF1u i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination hi
    have hdet := stinespringOutput_det_eq_zero_of_dep F₀ F₁ u μ (-1) (Or.inr (by norm_num)) hdep
    exact hNoPure u hu hdet

/-- **Proposition 1(2b) directly for `QuantumChannel r 2`:**
    Any qubit-output channel `N : M_r(ℂ) → M_2(ℂ)` (`r ≥ 1`) with `0 < minOutNat N`
    (no pure output) has Kraus count `N.numKraus ≥ r + 1`. -/
theorem prop_support_channel_numKraus_ge_succ {r : ℕ} (hr : 1 ≤ r)
    (N : QuantumChannel r 2) (hpos : 0 < minOutNat N) :
    r + 1 ≤ N.numKraus := by
  let F₀ : Matrix (Fin N.numKraus) (Fin r) ℂ := Matrix.of fun a i => N.kraus a 0 i
  let F₁ : Matrix (Fin N.numKraus) (Fin r) ℂ := Matrix.of fun a i => N.kraus a 1 i
  refine prop_support_choi_rank_ge_succ hr F₀ F₁ fun u hu hdet => ?_
  -- Normalize `u` to a unit vector `v`, then `N(|v⟩⟨v|)` has determinant 0, hence `bNat 1 = 0`!
  have hnorm_pos : 0 < ∑ i : Fin r, ‖u i‖ ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i))
  let nu := Real.sqrt (∑ i : Fin r, ‖u i‖ ^ 2)
  have hnu_pos : 0 < nu := Real.sqrt_pos.mpr hnorm_pos
  let v : Fin r → ℂ := fun i => ((1 / nu : ℝ) : ℂ) * u i
  have hv_unit : ∑ i : Fin r, ‖v i‖ ^ 2 = 1 := by
    simp only [v, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / nu),
      mul_pow, ← Finset.mul_sum]
    have hsq : nu ^ 2 = ∑ i : Fin r, ‖u i‖ ^ 2 := Real.sq_sqrt hnorm_pos.le
    have hne : nu ≠ 0 := hnu_pos.ne'
    field_simp; nlinarith
  let ρ : DensityMatrix r := pureState v hv_unit
  let σ : DensityMatrix 2 := applyDensity N ρ
  -- Show `σ.mat = ((1/nu^2) : ℂ) • (stinespringOutput F₀ F₁ u)` so `σ.mat.det = 0`!
  have hmat : σ.mat = ((1 / nu ^ 2 : ℝ) : ℂ) • stinespringOutput F₀ F₁ u := by
    ext p q
    have hscale : ∀ (b : Fin 2) (a : Fin N.numKraus),
        (∑ i : Fin r, N.kraus a b i * v i) = ((1 / nu : ℝ) : ℂ) * (∑ i : Fin r, N.kraus a b i * u i) := by
      intro b a; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [v]; ring
    have hentry : σ.mat p q = ∑ a : Fin N.numKraus,
        (∑ i : Fin r, N.kraus a p i * v i) * star (∑ j : Fin r, N.kraus a q j * v j) := by
      simp only [σ, applyDensity, QuantumChannel.applyMat, ρ, pureState, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul',
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hentry]
    have hmul : ∀ p q : Fin 2,
        (∑ a : Fin N.numKraus, (∑ i : Fin r, N.kraus a p i * v i) * star (∑ j : Fin r, N.kraus a q j * v j)) =
        ((1 / nu ^ 2 : ℝ) : ℂ) * (∑ a : Fin N.numKraus,
          star (∑ j : Fin r, N.kraus a q j * u j) * (∑ i : Fin r, N.kraus a p i * u i)) := by
      intro p q
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hscale p a, hscale q a, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [hmul p q]
    fin_cases p <;> fin_cases q <;>
      simp [Matrix.smul_apply, stinespringOutput, dotProduct, Matrix.mulVec, F₀, F₁]
  have hdetσ : σ.mat.det = 0 := by
    rw [hmat, Matrix.det_smul, hdet, mul_zero]
  -- `σ.mat = qubitFromBloch (blochVec σ.mat)` has `det = (1 - normSq3 (blochVec σ.mat))/4 = 0`, so `norm3 = 1`!
  have hdet_bloch : σ.mat.det = ((1 - normSq3 (blochVec σ.mat)) / 4 : ℝ) := by
    conv_lhs => rw [densityMatrix_eq_qubitFromBloch σ]
    unfold qubitFromBloch normSq3 dot3
    simp [Matrix.det_fin_two, Fin.sum_univ_three]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hdet_bloch] at hdetσ
  have hnsq1 : normSq3 (blochVec σ.mat) = 1 := by
    have hre := congr_arg Complex.re hdetσ
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hent0 : natEntropy (N.applyMat ρ.mat) = 0 := by
    have h1 := natEntropy_qubit_density σ
    simp only [σ, applyDensity] at h1
    rw [h1]
    have hn1 : norm3 (blochVec (N.applyMat ρ.mat)) = 1 := by
      unfold norm3; rw [show blochVec (N.applyMat ρ.mat) = blochVec σ.mat from rfl, hnsq1, Real.sqrt_one]
    rw [hn1]; unfold bNat hNat; norm_num
  have hBdd : BddBelow { x : ℝ | ∃ τ : DensityMatrix r, x = natEntropy (N.applyMat τ.mat) } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨τ, rfl⟩
    exact natEntropy_nonneg_of_posSemidef_trace_one
      (applyMat_posSemidef N τ.posSemidef) (by rw [applyMat_trace, τ.trace_one])
  have hinf : minOutNat N ≤ natEntropy (N.applyMat ρ.mat) := csInf_le hBdd ⟨ρ, rfl⟩
  linarith

/-! ### Lemma 1: Rescaled Block-Positivity and Directional Pauli Covariance -/

/-- Two-qubit Hermitian matrix constructed from Bloch vectors `a, b ∈ ℝ³` and correlation
    matrix `T ∈ ℝ^{3×3}`:
    `τ = (1/4)(I⊗I + ∑ a_i σ_i⊗I + ∑ b_j I⊗σ_j + ∑ T_{ij} σ_i⊗σ_j)`. -/
def twoQubitFromParams (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • (
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
    (∑ i : Fin 3, (a i : ℂ) • (pauli i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
    (∑ j : Fin 3, (b j : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauli j)) +
    (∑ i : Fin 3, ∑ j : Fin 3, (T i j : ℂ) • (pauli i ⊗ₖ pauli j)))

/-- Rescaled parameters `(a/R, b/S, T/(RS))` correspond to `(D_{1/R} ⊗ D_{1/S})(τ)`. -/
def rescaledTwoQubit (R S : ℝ) (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  twoQubitFromParams (fun i => a i / R) (fun j => b j / S) (fun i j => T i j / (R * S))

/-- Helper: expectation of `pauli j` on a unit vector `u ∈ ℂ²` is real and equals the Bloch vector. -/
def pureBloch (u : Fin 2 → ℂ) : Fin 3 → ℝ :=
  fun j => (star u ⬝ᵥ (pauli j *ᵥ u)).re

theorem pureBloch_normSq (u : Fin 2 → ℂ) (hu : Complex.normSq (u 0) + Complex.normSq (u 1) = 1) :
    normSq3 (pureBloch u) = 1 := by
  unfold normSq3 dot3 pureBloch
  simp [Fin.sum_univ_three, Fin.sum_univ_two, dotProduct, Matrix.mulVec, pauli,
    Complex.normSq_apply] at hu ⊢
  nlinarith [sq_nonneg ((u 0).re * (u 1).re + (u 0).im * (u 1).im),
    sq_nonneg ((u 0).re * (u 1).im - (u 0).im * (u 1).re)]

/-- Every unit vector `m ∈ S²` is the Bloch vector `pureBloch u` of some unit vector `u ∈ ℂ²`. -/
theorem exists_unit_pureBloch (m : Fin 3 → ℝ) (hm : normSq3 m = 1) :
    ∃ u : Fin 2 → ℂ, Complex.normSq (u 0) + Complex.normSq (u 1) = 1 ∧ pureBloch u = m := by
  have hsq : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by
    simpa [normSq3, dot3, Fin.sum_univ_three, sq] using hm
  by_cases hbot : m 2 = -1
  · -- South pole: u = (0, 1)
    have hm0 : m 0 = 0 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)]
    have hm1 : m 1 = 0 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)]
    refine ⟨![0, 1], by simp [Complex.normSq_apply], ?_⟩
    ext j
    fin_cases j <;> simp [pureBloch, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hm0, hm1, hbot]
  · -- General case: 1 + m 2 > 0
    have hpos : 0 < 1 + m 2 := by
      have : -1 ≤ m 2 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)]
      exact lt_of_le_of_ne (by linarith) (Ne.symm (by intro h; exact hbot (by linarith)))
    let r : ℝ := Real.sqrt ((1 + m 2) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_sq : r ^ 2 = (1 + m 2) / 2 := Real.sq_sqrt (by linarith)
    let u : Fin 2 → ℂ := ![(r : ℂ), ⟨m 0 / (2 * r), m 1 / (2 * r)⟩]
    refine ⟨u, ?_, ?_⟩
    · simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Complex.normSq_ofReal, Complex.normSq_mk]
      have hne : 2 * r ≠ 0 := by positivity
      field_simp
      nlinarith
    · ext j
      fin_cases j
      · simp only [pureBloch, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, u,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply,
          Complex.star_def, Matrix.of_apply, Matrix.cons_val', Matrix.head_fin_const]
        have hne : r ≠ 0 := hr_pos.ne'
        simp [Complex.mul_re, Complex.add_re]
        field_simp
        ring
      · simp only [pureBloch, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, u,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply,
          Complex.star_def, Matrix.of_apply, Matrix.cons_val', Matrix.head_fin_const]
        have hne : r ≠ 0 := hr_pos.ne'
        simp [Complex.mul_re, Complex.add_re]
        field_simp
        ring
      · simp only [pureBloch, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, u,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply,
          Complex.star_def, Matrix.of_apply, Matrix.cons_val', Matrix.head_fin_const]
        have hne : 2 * r ≠ 0 := by positivity
        simp [Complex.mul_re, Complex.add_re]
        field_simp
        nlinarith

/-- Product-state expectation of `twoQubitFromParams a b T` equals
    `(1/4)(1 + a·m + b·n + ∑_{i,j} T_{ij} m_i n_j)` for unit vectors `u, v` with Bloch vectors `m, n`. -/
theorem twoQubitFromParams_expect (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ)
    (u v : Fin 2 → ℂ)
    (hu : Complex.normSq (u 0) + Complex.normSq (u 1) = 1)
    (hv : Complex.normSq (v 0) + Complex.normSq (v 1) = 1) :
    (star (fun p : Fin 2 × Fin 2 => u p.1 * v p.2) ⬝ᵥ
      (twoQubitFromParams a b T *ᵥ (fun p : Fin 2 × Fin 2 => u p.1 * v p.2))).re =
    (1 / 4 : ℝ) * (1 + dot3 a (pureBloch u) + dot3 b (pureBloch v) +
      ∑ i : Fin 3, ∑ j : Fin 3, T i j * pureBloch u i * pureBloch v j) := by
  -- Helper for Kronecker product expectation: ⟨u⊗v | A⊗B | u⊗v⟩ = ⟨u|A|u⟩ ⟨v|B|v⟩
  have hkron : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      star (fun p : Fin 2 × Fin 2 => u p.1 * v p.2) ⬝ᵥ
        ((A ⊗ₖ B) *ᵥ (fun p : Fin 2 × Fin 2 => u p.1 * v p.2)) =
      (star u ⬝ᵥ (A *ᵥ u)) * (star v ⬝ᵥ (B *ᵥ v)) := by
    intro A B
    simp only [dotProduct, Matrix.mulVec, Matrix.kronecker_apply, Pi.star_apply,
      Fintype.sum_prod_type, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp only [Fin.sum_univ_two]
    ring
  have h1u : star u ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) = 1 := by
    rw [Matrix.one_mulVec]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def]
    have h0 : (starRingEnd ℂ) (u 0) * u 0 = (Complex.normSq (u 0) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have h1 : (starRingEnd ℂ) (u 1) * u 1 = (Complex.normSq (u 1) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [h0, h1, ← Complex.ofReal_add, hu, Complex.ofReal_one]
  have h1v : star v ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) = 1 := by
    rw [Matrix.one_mulVec]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def]
    have h0 : (starRingEnd ℂ) (v 0) * v 0 = (Complex.normSq (v 0) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have h1 : (starRingEnd ℂ) (v 1) * v 1 = (Complex.normSq (v 1) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [h0, h1, ← Complex.ofReal_add, hv, Complex.ofReal_one]
  have hpu : ∀ j : Fin 3, star u ⬝ᵥ (pauli j *ᵥ u) = (pureBloch u j : ℂ) := fun j =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hermitian_quadForm_im_zero (pauli_isHermitian j) u)
  have hpv : ∀ j : Fin 3, star v ⬝ᵥ (pauli j *ᵥ v) = (pureBloch v j : ℂ) := fun j =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hermitian_quadForm_im_zero (pauli_isHermitian j) v)
  unfold twoQubitFromParams
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec,
    dotProduct_smul, dotProduct_add, dotProduct_sum, hkron, h1u, h1v, hpu, hpv,
    mul_one, one_mul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.add_re, Complex.re_sum, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, zero_mul, sub_zero, mul_zero]
  unfold dot3
  simp only [Fin.sum_univ_three]
  ring

/-- Matrix-vector product `T n` and transpose product `Tᵀ m` on `ℝ³`. -/
def matVec3 (T : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ∑ j : Fin 3, T i j * n j

def matTVec3 (T : Fin 3 → Fin 3 → ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => ∑ i : Fin 3, T i j * m i

/-- `twoQubitFromParams a b T` is always Hermitian. -/
theorem twoQubitFromParams_isHermitian (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) :
    (twoQubitFromParams a b T).IsHermitian := by
  unfold twoQubitFromParams
  rw [Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (pauli_isHermitian _).eq]
  congr 1
  norm_num

/-- **Lemma 1(2) (Block-positivity ↔ two-sided steering-ellipsoid inequalities):**
    For `R > 0, S > 0`, `rescaledTwoQubit R S a b T` is block-positive iff
    both `‖S a + T n‖ ≤ R (S + b·n)` and `‖R b + Tᵀ m‖ ≤ S (R + a·m)` hold for all `m, n ∈ S²`. -/
theorem lem_steering_blockPositive_iff_ellipsoid {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) :
    IsBlockPositive (rescaledTwoQubit R S a b T) ↔
    (∀ n : Fin 3 → ℝ, normSq3 n = 1 →
      norm3 (fun i => S * a i + matVec3 T n i) ≤ R * (S + dot3 b n)) ∧
    (∀ m : Fin 3 → ℝ, normSq3 m = 1 →
      norm3 (fun j => R * b j + matTVec3 T m j) ≤ S * (R + dot3 a m)) := by
  have hbilin : IsBlockPositive (rescaledTwoQubit R S a b T) ↔
      ∀ m n : Fin 3 → ℝ, normSq3 m = 1 → normSq3 n = 1 →
        0 ≤ 1 + dot3 (fun i => a i / R) m + dot3 (fun j => b j / S) n +
          ∑ i : Fin 3, ∑ j : Fin 3, (T i j / (R * S)) * m i * n j := by
    constructor
    · rintro ⟨_, hbp⟩ m n hm hn
      obtain ⟨u, hu, rfl⟩ := exists_unit_pureBloch m hm
      obtain ⟨v, hv, rfl⟩ := exists_unit_pureBloch n hn
      have h := hbp u v
      rw [rescaledTwoQubit, twoQubitFromParams_expect _ _ _ u v hu hv] at h
      linarith
    · intro h
      refine ⟨twoQubitFromParams_isHermitian _ _ _, fun u v => ?_⟩
      -- Scale `u, v` to unit vectors (0 if either is 0)
      by_cases hu0 : Complex.normSq (u 0) + Complex.normSq (u 1) = 0
      · have hu_zero : u = 0 := by
          ext k; fin_cases k
          · exact Complex.normSq_eq_zero.mp (le_antisymm (by dsimp; linarith [Complex.normSq_nonneg (u 1)]) (Complex.normSq_nonneg _))
          · exact Complex.normSq_eq_zero.mp (le_antisymm (by dsimp; linarith [Complex.normSq_nonneg (u 0)]) (Complex.normSq_nonneg _))
        subst hu_zero
        simp [dotProduct, Matrix.mulVec]
      · by_cases hv0 : Complex.normSq (v 0) + Complex.normSq (v 1) = 0
        · have hv_zero : v = 0 := by
            ext k; fin_cases k
            · exact Complex.normSq_eq_zero.mp (le_antisymm (by dsimp; linarith [Complex.normSq_nonneg (v 1)]) (Complex.normSq_nonneg _))
            · exact Complex.normSq_eq_zero.mp (le_antisymm (by dsimp; linarith [Complex.normSq_nonneg (v 0)]) (Complex.normSq_nonneg _))
          subst hv_zero
          simp [dotProduct, Matrix.mulVec]
        · have hu_pos : 0 < Complex.normSq (u 0) + Complex.normSq (u 1) :=
            lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Ne.symm hu0)
          have hv_pos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) :=
            lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Ne.symm hv0)
          let nu := Real.sqrt (Complex.normSq (u 0) + Complex.normSq (u 1))
          let nv := Real.sqrt (Complex.normSq (v 0) + Complex.normSq (v 1))
          let u' : Fin 2 → ℂ := fun k => ((1 / nu : ℝ) : ℂ) * u k
          let v' : Fin 2 → ℂ := fun k => ((1 / nv : ℝ) : ℂ) * v k
          have hu' : Complex.normSq (u' 0) + Complex.normSq (u' 1) = 1 := by
            simp only [u', map_mul, Complex.normSq_ofReal]
            have hnu : nu ^ 2 = Complex.normSq (u 0) + Complex.normSq (u 1) := Real.sq_sqrt hu_pos.le
            have hne : nu ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
            field_simp; nlinarith
          have hv' : Complex.normSq (v' 0) + Complex.normSq (v' 1) = 1 := by
            simp only [v', map_mul, Complex.normSq_ofReal]
            have hnv : nv ^ 2 = Complex.normSq (v 0) + Complex.normSq (v 1) := Real.sq_sqrt hv_pos.le
            have hne : nv ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
            field_simp; nlinarith
          have hscale : (fun p : Fin 2 × Fin 2 => u p.1 * v p.2) =
              ((nu * nv : ℝ) : ℂ) • (fun p : Fin 2 × Fin 2 => u' p.1 * v' p.2) := by
            ext p
            have hnu : (nu : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hu_pos).ne'
            have hnv : (nv : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hv_pos).ne'
            simp only [Pi.smul_apply, smul_eq_mul, u', v']
            push_cast
            field_simp
          rw [hscale, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
          have hpull : ((nu * nv : ℝ) : ℂ) * (((nu * nv : ℝ) : ℂ) *
              (star (fun p => u' p.1 * v' p.2) ⬝ᵥ
                (rescaledTwoQubit R S a b T *ᵥ fun p => u' p.1 * v' p.2))) =
              (((nu * nv) ^ 2 : ℝ) : ℂ) * (star (fun p => u' p.1 * v' p.2) ⬝ᵥ
                (rescaledTwoQubit R S a b T *ᵥ fun p => u' p.1 * v' p.2)) := by
            push_cast; ring
          rw [hpull, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          refine mul_nonneg (sq_nonneg _) ?_
          rw [rescaledTwoQubit, twoQubitFromParams_expect _ _ _ u' v' hu' hv']
          have hge := h (pureBloch u') (pureBloch v') (pureBloch_normSq u' hu') (pureBloch_normSq v' hv')
          linarith
  rw [hbilin]
  -- Equivalence of `1 + ã·m + b̃·n + mᵀ T̃ n ≥ 0` ∀ m, n ∈ S² with the two ellipsoid bounds
  have hrew : ∀ m n : Fin 3 → ℝ,
      R * S * (1 + dot3 (fun i => a i / R) m + dot3 (fun j => b j / S) n +
        ∑ i : Fin 3, ∑ j : Fin 3, (T i j / (R * S)) * m i * n j) =
      R * (S + dot3 b n) + dot3 (fun i => S * a i + matVec3 T n i) m := by
    intro m n
    unfold dot3 matVec3
    simp only [Fin.sum_univ_three]
    field_simp
    ring
  have hrew2 : ∀ m n : Fin 3 → ℝ,
      R * S * (1 + dot3 (fun i => a i / R) m + dot3 (fun j => b j / S) n +
        ∑ i : Fin 3, ∑ j : Fin 3, (T i j / (R * S)) * m i * n j) =
      S * (R + dot3 a m) + dot3 (fun j => R * b j + matTVec3 T m j) n := by
    intro m n
    unfold dot3 matTVec3
    simp only [Fin.sum_univ_three]
    field_simp
    ring
  have hRS : 0 < R * S := mul_pos hR hS
  -- Helper: `(∀ m ∈ S², 0 ≤ c + dot3 v m) ↔ norm3 v ≤ c`
  have hball : ∀ (v : Fin 3 → ℝ) (c : ℝ),
      (∀ m : Fin 3 → ℝ, normSq3 m = 1 → 0 ≤ c + dot3 v m) ↔ norm3 v ≤ c := by
    intro v c
    constructor
    · intro h
      by_cases hv : normSq3 v = 0
      · have hv0 : v = 0 := by
          ext i
          have hle := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
            (Finset.mem_univ i)
          have hsq : v i * v i = 0 := le_antisymm (le_trans hle (le_of_eq hv)) (mul_self_nonneg _)
          exact mul_self_eq_zero.mp hsq
        have h0 := h ![1, 0, 0] (by simp [normSq3, dot3, Fin.sum_univ_three])
        rw [hv0] at h0 ⊢
        simp [norm3, normSq3, dot3] at h0 ⊢
        exact h0
      · have hvpos : 0 < normSq3 v := lt_of_le_of_ne (normSq3_nonneg v) (Ne.symm hv)
        let nv := norm3 v
        have hnv : 0 < nv := Real.sqrt_pos.mpr hvpos
        let m : Fin 3 → ℝ := fun i => -(v i / nv)
        have hm : normSq3 m = 1 := by
          unfold normSq3 dot3 m
          simp only [neg_mul_neg]
          have : ∑ i : Fin 3, v i / nv * (v i / nv) = (∑ i : Fin 3, v i * v i) / nv ^ 2 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, show ∑ i : Fin 3, v i * v i = normSq3 v from rfl, norm3_sq]
          exact div_self hvpos.ne'
        have hdot : dot3 v m = -nv := by
          unfold dot3 m
          have hne : nv ≠ 0 := hnv.ne'
          have hsq : ∑ i : Fin 3, v i * v i = nv ^ 2 := by
            change normSq3 v = norm3 v ^ 2; exact (norm3_sq v).symm
          have h1 : ∑ i : Fin 3, v i * -(v i / nv) = -(∑ i : Fin 3, v i * v i) / nv := by
            simp only [Fin.sum_univ_three]; field_simp; ring
          rw [h1, hsq]
          field_simp
        have h0 := h m hm
        rw [hdot] at h0
        linarith
    · intro hle m hm
      -- Cauchy-Schwarz: |dot3 v m| ≤ norm3 v * norm3 m = norm3 v ≤ c
      have hcs : (dot3 v m) ^ 2 ≤ normSq3 v * normSq3 m := by
        unfold normSq3 dot3
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (v 0 * m 1 - v 1 * m 0),
          sq_nonneg (v 0 * m 2 - v 2 * m 0), sq_nonneg (v 1 * m 2 - v 2 * m 1)]
      rw [hm, mul_one, ← norm3_sq v] at hcs
      have hge : -norm3 v ≤ dot3 v m := by nlinarith [norm3_nonneg v]
      linarith
  constructor
  · intro h
    constructor
    · intro n hn
      rw [← hball]
      intro m hm
      rw [← hrew m n]
      exact mul_nonneg hRS.le (h m n hm hn)
    · intro m hm
      rw [← hball]
      intro n hn
      rw [← hrew2 m n]
      exact mul_nonneg hRS.le (h m n hm hn)
  · rintro ⟨h1, _⟩ m n hm hn
    have h := (hball _ _).mpr (h1 n hn) m hm
    rw [← hrew m n] at h
    exact nonneg_of_mul_nonneg_right h hRS

/-- **Lemma 1(3) (Directional Pauli covariance bounds):**
    Writing `C_{ij} = T_{ij} - a_i b_j`, the steering-ellipsoid inequalities imply
    `‖C n‖² ≤ (R² - ‖a‖²)(S² - (b·n)²)` and `‖Cᵀ m‖² ≤ (S² - ‖b‖²)(R² - (a·m)²)` for all `m, n ∈ S²`. -/
theorem lem_steering_directional_covariance {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (a b : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ)
    (h1 : ∀ n : Fin 3 → ℝ, normSq3 n = 1 →
      norm3 (fun i => S * a i + matVec3 T n i) ≤ R * (S + dot3 b n))
    (h2 : ∀ m : Fin 3 → ℝ, normSq3 m = 1 →
      norm3 (fun j => R * b j + matTVec3 T m j) ≤ S * (R + dot3 a m)) :
    let C : Fin 3 → Fin 3 → ℝ := fun i j => T i j - a i * b j
    (∀ n : Fin 3 → ℝ, normSq3 n = 1 →
      normSq3 (matVec3 C n) ≤ (R ^ 2 - normSq3 a) * (S ^ 2 - (dot3 b n) ^ 2)) ∧
    (∀ m : Fin 3 → ℝ, normSq3 m = 1 →
      normSq3 (matTVec3 C m) ≤ (S ^ 2 - normSq3 b) * (R ^ 2 - (dot3 a m) ^ 2)) := by
  -- Helper proving one direction from `h_ell : ∀ n ∈ S², ‖S a + T n‖ ≤ R (S + b·n)`
  have hone : ∀ (R' S' : ℝ), 0 < R' → 0 < S' →
      ∀ (a' b' : Fin 3 → ℝ) (T' : Fin 3 → Fin 3 → ℝ),
      (∀ n : Fin 3 → ℝ, normSq3 n = 1 →
        norm3 (fun i => S' * a' i + matVec3 T' n i) ≤ R' * (S' + dot3 b' n)) →
      ∀ n : Fin 3 → ℝ, normSq3 n = 1 →
        normSq3 (matVec3 (fun i j => T' i j - a' i * b' j) n) ≤
          (R' ^ 2 - normSq3 a') * (S' ^ 2 - (dot3 b' n) ^ 2) := by
    intro R' S' hR' hS' a' b' T' hell n hn
    have hneg_n : normSq3 (fun i => -n i) = 1 := by
      simpa [normSq3, dot3] using hn
    have hplus := hell n hn
    have hminus := hell (fun i => -n i) hneg_n
    have hdot_neg : dot3 b' (fun i => -n i) = -dot3 b' n := by
      unfold dot3; simp [Fin.sum_univ_three]
    have hT_neg : ∀ i, matVec3 T' (fun j => -n j) i = -matVec3 T' n i := by
      intro i; unfold matVec3; simp [Fin.sum_univ_three]
    rw [hdot_neg] at hminus
    have hminus' : norm3 (fun i => S' * a' i - matVec3 T' n i) ≤ R' * (S' - dot3 b' n) := by
      convert hminus using 2; ext i; rw [hT_neg]; ring
    have hSp : 0 ≤ S' + dot3 b' n := by
      have := le_trans (norm3_nonneg _) hplus
      nlinarith
    have hSm : 0 ≤ S' - dot3 b' n := by
      have := le_trans (norm3_nonneg _) hminus'
      nlinarith
    have hsq_p : normSq3 (fun i => S' * a' i + matVec3 T' n i) ≤ R' ^ 2 * (S' + dot3 b' n) ^ 2 := by
      rw [← norm3_sq]; nlinarith [norm3_nonneg (fun i => S' * a' i + matVec3 T' n i)]
    have hsq_m : normSq3 (fun i => S' * a' i - matVec3 T' n i) ≤ R' ^ 2 * (S' - dot3 b' n) ^ 2 := by
      rw [← norm3_sq]; nlinarith [norm3_nonneg (fun i => S' * a' i - matVec3 T' n i)]
    -- Pure algebraic identity:
    --   (S' - β) ‖S' a' + Tn‖² + (S' + β) ‖S' a' - Tn‖²
    --   = 2 S' ( (S'² - β²) ‖a'‖² + ‖Tn - β a'‖² )
    -- where β = b'·n, while RHS weighted sum is 2 S' R'² (S'² - β²)!
    set β := dot3 b' n
    have hid_lhs : (S' - β) * normSq3 (fun i => S' * a' i + matVec3 T' n i) +
        (S' + β) * normSq3 (fun i => S' * a' i - matVec3 T' n i) =
        2 * S' * ((S' ^ 2 - β ^ 2) * normSq3 a' +
          normSq3 (matVec3 (fun i j => T' i j - a' i * b' j) n)) := by
      have hC : ∀ i, matVec3 (fun i j => T' i j - a' i * b' j) n i = matVec3 T' n i - β * a' i := by
        intro i; unfold matVec3 β dot3; simp [Fin.sum_univ_three]; ring
      unfold normSq3 dot3
      simp only [Fin.sum_univ_three, hC]
      ring
    have hid_rhs : (S' - β) * (R' ^ 2 * (S' + β) ^ 2) + (S' + β) * (R' ^ 2 * (S' - β) ^ 2) =
        2 * S' * (R' ^ 2 * (S' ^ 2 - β ^ 2)) := by ring
    have hineq : (S' - β) * normSq3 (fun i => S' * a' i + matVec3 T' n i) +
        (S' + β) * normSq3 (fun i => S' * a' i - matVec3 T' n i) ≤
        (S' - β) * (R' ^ 2 * (S' + β) ^ 2) + (S' + β) * (R' ^ 2 * (S' - β) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hsq_p hSm) (mul_le_mul_of_nonneg_left hsq_m hSp)
    rw [hid_lhs, hid_rhs] at hineq
    nlinarith
  refine ⟨hone R S hR hS a b T h1, ?_⟩
  intro m hm
  have h2' := hone S R hS hR b a (fun j i => T i j) h2 m hm
  have hmat : matVec3 (fun j i => T i j - b j * a i) m =
      matTVec3 (fun i j => T i j - a i * b j) m := by
    ext j; unfold matVec3 matTVec3; refine Finset.sum_congr rfl fun i _ => by ring
  rwa [hmat] at h2'

/-- Helper: if `N : QuantumChannel d 2` has `maxBlochRadius N = R`, then for any unit vector
    `m ∈ S²`, `(R • 1 + ∑ m_i A_i).PosSemidef`. -/
theorem dirAdjPauli_add_radius_posSemidef {d : ℕ} (N : QuantumChannel d 2)
    (m : Fin 3 → ℝ) (hm : normSq3 m = 1) :
    ((maxBlochRadius N : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
      ∑ i : Fin 3, (m i : ℂ) • adjPauli N i).PosSemidef := by
  have hH_adj : ∀ i : Fin 3, (adjPauli N i).IsHermitian := by
    intro i
    unfold adjPauli QubitOutputEntanglementBreaking.adjPauli
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (pauli_isHermitian i).eq,
      Matrix.mul_assoc]
  have hH : ((maxBlochRadius N : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
      ∑ i : Fin 3, (m i : ℂ) • adjPauli N i).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by
      rw [Matrix.conjTranspose_smul, (hH_adj i).eq]; simp
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  by_cases hx0 : ∑ k : Fin d, ‖x k‖ ^ 2 = 0
  · have hx : x = 0 := by
      ext k
      have hle := Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ k)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (le_trans hle (le_of_eq hx0)) (sq_nonneg _)))
    subst hx; simp
  · have hpos : 0 < ∑ k : Fin d, ‖x k‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hx0)
    let nx := Real.sqrt (∑ k : Fin d, ‖x k‖ ^ 2)
    have hnx : 0 < nx := Real.sqrt_pos.mpr hpos
    let v : Fin d → ℂ := fun k => ((1 / nx : ℝ) : ℂ) * x k
    have hv_unit : ∑ k : Fin d, ‖v k‖ ^ 2 = 1 := by
      simp only [v, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / nx),
        mul_pow, ← Finset.mul_sum]
      have hsq : nx ^ 2 = ∑ k : Fin d, ‖x k‖ ^ 2 := Real.sq_sqrt hpos.le
      have hne : nx ≠ 0 := hnx.ne'
      field_simp; nlinarith
    let ρ : DensityMatrix d := pureState v hv_unit
    have hscale : x = (nx : ℂ) • v := by
      ext k; simp only [Pi.smul_apply, smul_eq_mul, v]
      have hne : (nx : ℂ) ≠ 0 := by exact_mod_cast hnx.ne'
      push_cast; field_simp
    have hquad_v : (star v ⬝ᵥ (((maxBlochRadius N : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        ∑ i : Fin 3, (m i : ℂ) • adjPauli N i) *ᵥ v)).re =
        maxBlochRadius N + dot3 m (blochVec (N.applyMat ρ.mat)) := by
      have h1 : (star v ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ v)).re = 1 := by
        rw [Matrix.one_mulVec]
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        have : ∑ k : Fin d, (star (v k) * v k).re = ∑ k : Fin d, ‖v k‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [this, hv_unit]
      have hA : ∀ i : Fin 3, (star v ⬝ᵥ (adjPauli N i *ᵥ v)).re = blochVec (N.applyMat ρ.mat) i := by
        intro i
        unfold blochVec
        rw [QubitOutputEntanglementBreaking.trace_applyMat_mul_pauli]
        congr 1
        simp only [ρ, pureState, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_sum, smul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.re_sum, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h1, mul_one, hA]
      rfl
    have hcs : |dot3 m (blochVec (N.applyMat ρ.mat))| ≤ norm3 (blochVec (N.applyMat ρ.mat)) := by
      have h1 : (dot3 m (blochVec (N.applyMat ρ.mat))) ^ 2 ≤
          normSq3 m * normSq3 (blochVec (N.applyMat ρ.mat)) := by
        unfold normSq3 dot3
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (m 0 * blochVec (N.applyMat ρ.mat) 1 - m 1 * blochVec (N.applyMat ρ.mat) 0),
          sq_nonneg (m 0 * blochVec (N.applyMat ρ.mat) 2 - m 2 * blochVec (N.applyMat ρ.mat) 0),
          sq_nonneg (m 1 * blochVec (N.applyMat ρ.mat) 2 - m 2 * blochVec (N.applyMat ρ.mat) 1)]
      rw [hm, one_mul, ← norm3_sq] at h1
      exact abs_le_of_sq_le_sq h1 (norm3_nonneg _)
    have hleR := norm3_blochVec_le_maxBlochRadius N ρ
    have hre_v : 0 ≤ (star v ⬝ᵥ (((maxBlochRadius N : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        ∑ i : Fin 3, (m i : ℂ) • adjPauli N i) *ᵥ v)).re := by
      rw [hquad_v]; linarith [(abs_le.mp hcs).1]
    have him_v := hermitian_quadForm_im_zero hH v
    rw [hscale, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    have hv_eq : star v ⬝ᵥ (((maxBlochRadius N : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        ∑ i : Fin 3, (m i : ℂ) • adjPauli N i) *ᵥ v) =
        ((star v ⬝ᵥ (((maxBlochRadius N : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
          ∑ i : Fin 3, (m i : ℂ) • adjPauli N i) *ᵥ v)).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact him_v)
    rw [hv_eq]
    have hnn : (0 : ℝ) ≤ nx * (nx * (star v ⬝ᵥ (((maxBlochRadius N : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        ∑ i : Fin 3, (m i : ℂ) • adjPauli N i) *ᵥ v)).re) := by positivity
    exact_mod_cast hnn

/-- **Lemma 1(1) (Rescaled two-qubit channel output is block-positive):**
    For any qubit-output channels `N : M_{d₁} → M_2` and `M : M_{e₁} → M_2` with
    `R = maxBlochRadius N > 0`, `S = maxBlochRadius M > 0`, and any bipartite input
    `ρ : DensityMatrix (d₁ * e₁)`, the rescaled two-qubit output
    `rescaledTwoQubit R S a b T` is block-positive. -/
theorem lem_steering_rescaled_blockPositive {d₁ e₁ : ℕ}
    (N : QuantumChannel d₁ 2) (M : QuantumChannel e₁ 2)
    (hR : 0 < maxBlochRadius N) (hS : 0 < maxBlochRadius M)
    (ρ : DensityMatrix (d₁ * e₁)) :
    let τ := tensorChannelApply N M ρ.mat
    let a : Fin 3 → ℝ := fun i => (τ * kronMat (pauli i) (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace.re
    let b : Fin 3 → ℝ := fun j => (τ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (pauli j)).trace.re
    let T : Fin 3 → Fin 3 → ℝ := fun i j => (τ * kronMat (pauli i) (pauli j)).trace.re
    IsBlockPositive (rescaledTwoQubit (maxBlochRadius N) (maxBlochRadius M) a b T) := by
  intro τ a b T
  set R := maxBlochRadius N
  set S := maxBlochRadius M
  -- Use `lem_steering_blockPositive_iff_ellipsoid`? Even simpler: prove `IsBlockPositive` directly
  -- by showing `∀ m, n ∈ S², 0 ≤ R*S + S (a·m) + R (b·n) + ∑ T_{ij} m_i n_j = Re Tr(ρ (P_m ⊗ Q_n))`!
  have htr_eq : ∀ (m n : Fin 3 → ℝ),
      let Pm : Matrix (Fin d₁) (Fin d₁) ℂ := (R : ℂ) • 1 + ∑ i : Fin 3, (m i : ℂ) • adjPauli N i
      let Qn : Matrix (Fin e₁) (Fin e₁) ℂ := (S : ℂ) • 1 + ∑ j : Fin 3, (n j : ℂ) • adjPauli M j
      (ρ.mat * kronMat Pm Qn).trace.re =
        R * S + S * dot3 a m + R * dot3 b n + ∑ i : Fin 3, ∑ j : Fin 3, T i j * m i * n j := by
    intro m n Pm Qn
    -- For any `X : M_2`, `Y : M_2`, `Tr(τ (X ⊗ Y)) = Tr(ρ (N†(X) ⊗ M†(Y)))`
    have hadj_tensor : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℂ),
        (τ * kronMat X Y).trace =
        (ρ.mat * kronMat
          (∑ u : Fin N.numKraus, (N.kraus u)ᴴ * X * N.kraus u)
          (∑ v : Fin M.numKraus, (M.kraus v)ᴴ * Y * M.kraus v)).trace := by
      intro X Y
      unfold τ tensorChannelApply
      simp only [Matrix.sum_mul, Matrix.trace_sum]
      have hterm : ∀ u v, (kronMat (N.kraus u) (M.kraus v) * ρ.mat *
          (kronMat (N.kraus u) (M.kraus v))ᴴ * kronMat X Y).trace =
          (ρ.mat * kronMat ((N.kraus u)ᴴ * X * N.kraus u) ((M.kraus v)ᴴ * Y * M.kraus v)).trace := by
        intro u v
        calc (kronMat (N.kraus u) (M.kraus v) * ρ.mat *
              (kronMat (N.kraus u) (M.kraus v))ᴴ * kronMat X Y).trace
            = (kronMat (N.kraus u) (M.kraus v) * (ρ.mat *
              ((kronMat (N.kraus u) (M.kraus v))ᴴ * kronMat X Y))).trace := by
                simp only [Matrix.mul_assoc]
          _ = (ρ.mat * ((kronMat (N.kraus u) (M.kraus v))ᴴ * kronMat X Y) *
              kronMat (N.kraus u) (M.kraus v)).trace := Matrix.trace_mul_comm _ _
          _ = (ρ.mat * ((kronMat (N.kraus u) (M.kraus v))ᴴ * kronMat X Y *
              kronMat (N.kraus u) (M.kraus v))).trace := by simp only [Matrix.mul_assoc]
          _ = (ρ.mat * kronMat ((N.kraus u)ᴴ * X * N.kraus u) ((M.kraus v)ᴴ * Y * M.kraus v)).trace := by
                rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul]
      simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.mul_sum]
      congr 2
      ext p q
      simp only [Matrix.sum_apply, kronMat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have h11 : (τ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 1 := by
      rw [kronMat_one, Matrix.mul_one, tensorChannelApply_trace, ρ.trace_one]
    have hPm : Pm = ∑ u : Fin N.numKraus, (N.kraus u)ᴴ * ((R : ℂ) • 1 + ∑ i : Fin 3, (m i : ℂ) • pauli i) * N.kraus u := by
      simp only [Pm, adjPauli, QubitOutputEntanglementBreaking.adjPauli, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_add_distrib,
        Matrix.mul_one, ← Finset.smul_sum, N.tracePreserving]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
    have hQn : Qn = ∑ v : Fin M.numKraus, (M.kraus v)ᴴ * ((S : ℂ) • 1 + ∑ j : Fin 3, (n j : ℂ) • pauli j) * M.kraus v := by
      simp only [Qn, adjPauli, QubitOutputEntanglementBreaking.adjPauli, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_add_distrib,
        Matrix.mul_one, ← Finset.smul_sum, M.tracePreserving]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum]
    rw [hPm, hQn, ← hadj_tensor]
    -- Expand `kronMat (R•1 + ∑ m_i σ_i) (S•1 + ∑ n_j σ_j)` linearly!
    have hkron_exp : kronMat ((R : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ i : Fin 3, (m i : ℂ) • pauli i)
        ((S : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ j : Fin 3, (n j : ℂ) • pauli j) =
        ((R * S : ℝ) : ℂ) • kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ∑ i : Fin 3, ((S * m i : ℝ) : ℂ) • kronMat (pauli i) (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ∑ j : Fin 3, ((R * n j : ℝ) : ℂ) • kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (pauli j) +
        ∑ i : Fin 3, ∑ j : Fin 3, ((m i * n j : ℝ) : ℂ) • kronMat (pauli i) (pauli j) := by
      ext p q
      simp only [kronMat, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_three]
      push_cast; ring
    rw [hkron_exp, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, h11, smul_eq_mul, mul_one]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    unfold dot3 a b T
    simp only [Fin.sum_univ_three]
    ring
  -- Show `0 ≤ (ρ.mat * kronMat Pm Qn).trace.re` for PSD `ρ.mat`, `Pm`, `Qn`
  have htr_nonneg : ∀ (m n : Fin 3 → ℝ), normSq3 m = 1 → normSq3 n = 1 →
      0 ≤ R * S + S * dot3 a m + R * dot3 b n + ∑ i : Fin 3, ∑ j : Fin 3, T i j * m i * n j := by
    intro m n hm hn
    rw [← htr_eq m n]
    have hP := dirAdjPauli_add_radius_posSemidef N m hm
    have hQ := dirAdjPauli_add_radius_posSemidef M n hn
    have hPQ := kronMat_posSemidef hP hQ
    -- `Tr(ρ * A) ≥ 0` for PSD `ρ, A`: use spectral decomposition of `ρ`
    have hρH := ρ.posSemidef.isHermitian
    have hdiag := hρH.spectral_theorem
    -- `Tr(ρ * A) = ∑_k λ_k ⟨u_k | A | u_k⟩ ≥ 0`
    let U : Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ := hρH.eigenvectorUnitary
    have hspec : ρ.mat = U * Matrix.diagonal (fun k => (hρH.eigenvalues k : ℂ)) * Uᴴ := by
      have h1 : ρ.mat = U * Matrix.diagonal (Complex.ofReal ∘ hρH.eigenvalues) * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply] using hdiag
      simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using h1
    set A := kronMat ((R : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) + ∑ i : Fin 3, (m i : ℂ) • adjPauli N i)
      ((S : ℂ) • (1 : Matrix (Fin e₁) (Fin e₁) ℂ) + ∑ j : Fin 3, (n j : ℂ) • adjPauli M j)
    have htr_rew : (ρ.mat * A).trace =
        (Matrix.diagonal (fun k : Fin (d₁ * e₁) => (hρH.eigenvalues k : ℂ)) * (Uᴴ * A * U)).trace := by
      calc (ρ.mat * A).trace
          = (U * (Matrix.diagonal (fun k => (hρH.eigenvalues k : ℂ)) * Uᴴ * A)).trace := by
              conv_lhs => rw [hspec]
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k => (hρH.eigenvalues k : ℂ)) * Uᴴ * A * U).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun k => (hρH.eigenvalues k : ℂ)) * (Uᴴ * A * U)).trace := by
              simp only [Matrix.mul_assoc]
    rw [htr_rew]
    have hdiag_tr : (Matrix.diagonal (fun k : Fin (d₁ * e₁) => (hρH.eigenvalues k : ℂ)) *
        (Uᴴ * A * U)).trace =
        ∑ k : Fin (d₁ * e₁), (hρH.eigenvalues k : ℂ) * (Uᴴ * A * U) k k := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
    have hUHU : (Uᴴ * A * U).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using hPQ.mul_mul_conjTranspose_same Uᴴ
    rw [hdiag_tr, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hlam := ρ.posSemidef.eigenvalues_nonneg k
    have hdiag_nn : 0 ≤ ((Uᴴ * A * U) k k).re := by
      have hvec := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hUHU).2 (Pi.single k 1)
      have heq : (star (Pi.single k (1 : ℂ)) ⬝ᵥ ((Uᴴ * A * U) *ᵥ Pi.single k 1)) = (Uᴴ * A * U) k k := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [heq] at hvec
      exact (Complex.le_def.mp hvec).1
    exact mul_nonneg hlam hdiag_nn
  -- Convert via `lem_steering_blockPositive_iff_ellipsoid`!
  rw [lem_steering_blockPositive_iff_ellipsoid hR hS a b T]
  -- Both ellipsoid bounds follow from `htr_nonneg` by Cauchy-Schwarz / choosing `m = -v/‖v‖`!
  have hRS : 0 < R * S := mul_pos hR hS
  have hball : ∀ (v : Fin 3 → ℝ) (c : ℝ),
      (∀ m : Fin 3 → ℝ, normSq3 m = 1 → 0 ≤ c + dot3 v m) → norm3 v ≤ c := by
    intro v c h
    by_cases hv : normSq3 v = 0
    · have hv0 : v = 0 := by
        ext i
        have hle := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
          (Finset.mem_univ i)
        exact mul_self_eq_zero.mp (le_antisymm (le_trans hle (le_of_eq hv)) (mul_self_nonneg _))
      have h0 := h ![1, 0, 0] (by simp [normSq3, dot3, Fin.sum_univ_three])
      rw [hv0] at h0 ⊢; simpa [norm3, normSq3, dot3] using h0
    · have hvpos : 0 < normSq3 v := lt_of_le_of_ne (normSq3_nonneg v) (Ne.symm hv)
      let nv := norm3 v
      have hnv : 0 < nv := Real.sqrt_pos.mpr hvpos
      let m : Fin 3 → ℝ := fun i => -(v i / nv)
      have hm : normSq3 m = 1 := by
        unfold normSq3 dot3 m; simp only [neg_mul_neg]
        have : ∑ i : Fin 3, v i / nv * (v i / nv) = (∑ i : Fin 3, v i * v i) / nv ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, show ∑ i : Fin 3, v i * v i = normSq3 v from rfl, norm3_sq]
        exact div_self hvpos.ne'
      have hdot : dot3 v m = -nv := by
        unfold dot3 m
        have hne : nv ≠ 0 := hnv.ne'
        have hsq : ∑ i : Fin 3, v i * v i = nv ^ 2 := (norm3_sq v).symm
        have h1 : ∑ i : Fin 3, v i * -(v i / nv) = -(∑ i : Fin 3, v i * v i) / nv := by
          simp only [Fin.sum_univ_three]; field_simp; ring
        rw [h1, hsq]; field_simp
      linarith [h m hm]
  constructor
  · intro n hn
    apply hball
    intro m hm
    have h := htr_nonneg m n hm hn
    have hrew : R * (S + dot3 b n) + dot3 (fun i => S * a i + matVec3 T n i) m =
        R * S + S * dot3 a m + R * dot3 b n + ∑ i : Fin 3, ∑ j : Fin 3, T i j * m i * n j := by
      unfold dot3 matVec3; simp only [Fin.sum_univ_three]; ring
    linarith
  · intro m hm
    apply hball
    intro n hn
    have h := htr_nonneg m n hm hn
    have hrew : S * (R + dot3 a m) + dot3 (fun j => R * b j + matTVec3 T m j) n =
        R * S + S * dot3 a m + R * dot3 b n + ∑ i : Fin 3, ∑ j : Fin 3, T i j * m i * n j := by
      unfold dot3 matTVec3; simp only [Fin.sum_univ_three]; ring
    linarith

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
