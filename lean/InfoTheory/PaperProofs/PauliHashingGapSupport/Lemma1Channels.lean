import InfoTheory.PaperProofs.PauliHashingGapSupport.Theorem2Actual

/-!
# Lemma 1 for Actual Channels (Hybrid Outputs, Product Additivity, and Partial-Trace DPI)

Closes Handover Item 5:
- Proves `relEntropyNat_product_target`: divergence additivity over a product reference
  `D(ρ_{AR} ‖ ω_A ⊗ τ_R) = D(ρ_{AR} ‖ ω_A ⊗ ρ_R) + D(ρ_R ‖ τ_R)` for diagonal `ω_A, τ_R ≥ 0`.
- Constructs the exact complementary channel `pauliCompChannel : QuantumChannel 2 4`,
  the hybrid outputs `hybridOut p n k η` (`E^{⊗ k} ⊗ B^{⊗ (n - k)}(η)`), and the mid-step
  bipartite states `hybridMid p n k η : DensityMatrix (2 * (4^k * 2^(n - 1 - k)))`.
- Proves **Lemma 1** (`lemma1_channels`): if `D_E - D_B + γ D_B ≤ U` holds for all finite
  references `m > 0` and `ρ : DensityMatrix (2 * m)` (`γ ≥ 0`), then for every `n > 0` and
  `η : DensityMatrix (2 ^ n)`, `G + γ L_B ≤ n U` (conditional on `PartialTraceDPI`).
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Divergence additivity over a product reference -/

private theorem kronMat_one_conj_entry' {k m : ℕ} (hm : 0 < m)
    (U : Matrix (Fin m) (Fin m) ℂ) (A : Matrix (Fin (k * m)) (Fin (k * m)) ℂ)
    (i j : Fin k) (a b : Fin m) :
    (kronMat (1 : Matrix (Fin k) (Fin k) ℂ) Uᴴ * A * kronMat (1 : Matrix (Fin k) (Fin k) ℂ) U)
      ⟨i.1 * m + a.1, by nlinarith [i.2, a.2]⟩ ⟨j.1 * m + b.1, by nlinarith [j.2, b.2]⟩ =
    ∑ y : Fin m, ∑ x : Fin m, Uᴴ a y *
      A ⟨i.1 * m + y.1, by nlinarith [i.2, y.2]⟩ ⟨j.1 * m + x.1, by nlinarith [j.2, x.2]⟩ *
      U x b := by
  let e : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
  have he : ∀ (u : Fin k) (v : Fin m), e (u, v) = ⟨u.1 * m + v.1, by nlinarith [u.2, v.2]⟩ := by
    intro u v; apply Fin.ext; simp [e, finProdFinEquiv]; ring
  have hdiv : ∀ (u : Fin k) (v : Fin m),
      (⟨(u.1 * m + v.1) / m, Nat.div_lt_of_lt_mul (by nlinarith [u.2, v.2])⟩ : Fin k) = u := by
    intro u v; apply Fin.ext; dsimp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt v.2, zero_add]
  have hmod : ∀ (u : Fin k) (v : Fin m),
      (⟨(u.1 * m + v.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = v := by
    intro u v; apply Fin.ext; dsimp only
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]
  simp only [Matrix.mul_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [he j x, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp_rw [he i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [kronMat, Matrix.of_apply]
      rw [hdiv i a, hmod i a, hdiv i y, hmod i y, hdiv j x, hmod j x, hdiv j b, hmod j b]
      simp [Matrix.one_apply]
    · intro u _ hu; refine Finset.sum_eq_zero fun y _ => ?_
      rw [he u y]; simp only [kronMat, Matrix.of_apply]; rw [hdiv i a, hdiv u y]
      simp [Matrix.one_apply, Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro u _ hu; refine Finset.sum_eq_zero fun x _ => ?_
    rw [he u x]; simp only [kronMat, Matrix.of_apply]; rw [hdiv u x, hdiv j b]
    simp [Matrix.one_apply, hu]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Exact product-target additivity of relative entropy:
for any bipartite state `ρ` on `dA * dR` (PSD, trace 1) and diagonal nonnegative targets
`ωA = diag(a)` on `dA`, `τR = diag(b)` on `dR` such that `ρ` has zero diagonal entries
whenever `a i = 0 ∨ b j = 0`,
`D(ρ ‖ ωA ⊗ τR) = D(ρ ‖ ωA ⊗ partialTraceA ρ) + D(partialTraceA ρ ‖ τR)`. -/
theorem relEntropyNat_product_target {dA dR : ℕ} (hdA : 0 < dA) (hdR : 0 < dR)
    {ρ : Matrix (Fin (dA * dR)) (Fin (dA * dR)) ℂ} (hρ : ρ.PosSemidef)
    (a : Fin dA → ℝ) (ha : ∀ i, 0 ≤ a i)
    (b : Fin dR → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hsupp : ∀ (i : Fin dA) (j : Fin dR), a i = 0 ∨ b j = 0 →
      (ρ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩
         ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re = 0) :
    let ωA := Matrix.diagonal (fun i => (a i : ℂ))
    let τR := Matrix.diagonal (fun j => (b j : ℂ))
    let σ := partialTraceA ρ
    relEntropyNat ρ (kronMat ωA τR) =
      relEntropyNat ρ (kronMat ωA σ) + relEntropyNat σ τR := by
  intro ωA τR σ
  have hσ_psd : σ.PosSemidef := partialTraceA_posSemidef hρ
  have hσH : σ.IsHermitian := hσ_psd.isHermitian
  have hωAH : ωA.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [ωA]
    · simp [ωA, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hτRH : τR.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [τR]
    · simp [τR, Matrix.conjTranspose_apply, h, Ne.symm h]
  -- Helper: linear trace term of relEntropyNat for diagonal target diag(f)
  have hlin_diag : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (f : Fin k → ℝ)
      (hD : (Matrix.diagonal (fun i => (f i : ℂ))).IsHermitian),
      (∑ i : Fin k, (((hD.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)ᴴ * A *
        (hD.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)) i i).re * Real.log (hD.eigenvalues i)) =
      ∑ i : Fin k, (A i i).re * Real.log (f i) := by
    intro k A f hD
    let U : Matrix (Fin k) (Fin k) ℂ := hD.eigenvectorUnitary
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.2
    have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hD.eigenvectorUnitary.2
    have hspec : Matrix.diagonal (fun i => (f i : ℂ)) =
        U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ := by
      have h := hD.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    have hinter : Matrix.diagonal (fun i => (f i : ℂ)) * U =
        U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by
      calc Matrix.diagonal (fun i => (f i : ℂ)) * U
          = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * (Uᴴ * U) := by
            conv_lhs => rw [hspec]
            rw [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by rw [hU'U, Matrix.mul_one]
    have hU_zero : ∀ i j : Fin k, f i ≠ hD.eigenvalues j → U i j = 0 := by
      intro i j hne
      have hij := congrFun (congrFun hinter i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have hsub : ((f i : ℂ) - (hD.eigenvalues j : ℂ)) * U i j = 0 := by linear_combination hij
      have hneC : (f i : ℂ) - (hD.eigenvalues j : ℂ) ≠ 0 := fun h =>
        hne (Complex.ofReal_injective (sub_eq_zero.mp h))
      exact (mul_eq_zero.mp hsub).resolve_left hneC
    have hinter_log : Matrix.diagonal (fun i => (Real.log (f i) : ℂ)) * U =
        U * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ)) := by
      ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h : f i = hD.eigenvalues j
      · rw [h]; ring
      · simp [hU_zero i j h]
    have htr : ((Uᴴ * A * U) * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ))).trace =
        (A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ))).trace := by
      calc ((Uᴴ * A * U) * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ))).trace
          = (Uᴴ * A * (U * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Uᴴ * A * (Matrix.diagonal (fun i => (Real.log (f i) : ℂ)) * U)).trace := by
            rw [← hinter_log]
        _ = ((Uᴴ * A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ))) * U).trace := by
            simp only [Matrix.mul_assoc]
        _ = (U * (Uᴴ * A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((U * Uᴴ) * (A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ))).trace := by rw [hUU, Matrix.one_mul]
    have hre := congrArg Complex.re htr
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum] at hre
    have hconv : ∀ (B : Matrix (Fin k) (Fin k) ℂ) (g : Fin k → ℝ),
        (∑ i : Fin k, (B i i * (g i : ℂ)).re) = ∑ i : Fin k, (B i i).re * g i := fun B g =>
      Finset.sum_congr rfl fun i _ => by simp [Complex.mul_re]
    rw [hconv, hconv] at hre
    exact hre
  -- Diagonalize σ by Uσ: conjugate (ρ, ωA ⊗ σ) by (I ⊗ Uσᴴ) so ωA ⊗ σ becomes diagonal!
  let Uσ : Matrix (Fin dR) (Fin dR) ℂ := hσH.eigenvectorUnitary
  have hUσ_U : Uσ * Uσᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hσH.eigenvectorUnitary.2
  have hUσ_U' : Uσᴴ * Uσ = 1 := Matrix.mem_unitaryGroup_iff'.mp hσH.eigenvectorUnitary.2
  let s : Fin dR → ℝ := hσH.eigenvalues
  have hs_nn : ∀ j, 0 ≤ s j := hσ_psd.eigenvalues_nonneg
  have hσ_diag : Uσᴴ * σ * Uσ = Matrix.diagonal (fun j => (s j : ℂ)) := by
    have hspec : σ = Uσ * Matrix.diagonal (fun j => (s j : ℂ)) * Uσᴴ := by
      have h := hσH.spectral_theorem
      simpa [Uσ, s, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    calc Uσᴴ * σ * Uσ = Uσᴴ * (Uσ * Matrix.diagonal (fun j => (s j : ℂ)) * Uσᴴ) * Uσ := by
          conv_lhs => rw [hspec]
      _ = (Uσᴴ * Uσ) * Matrix.diagonal (fun j => (s j : ℂ)) * (Uσᴴ * Uσ) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (s j : ℂ)) := by rw [hUσ_U']; simp
  let W : Matrix (Fin (dA * dR)) (Fin (dA * dR)) ℂ := kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) Uσᴴ
  have hWH_eq : Wᴴ = kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) Uσ := by
    dsimp [W]; rw [kronMat_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
  have hW_unit : Wᴴ * W = 1 := by
    rw [hWH_eq]; dsimp [W]; rw [kronMat_mul, Matrix.one_mul, hUσ_U, kronMat_one]
  let ρ' : Matrix (Fin (dA * dR)) (Fin (dA * dR)) ℂ := W * ρ * Wᴴ
  have hrel_mid : relEntropyNat ρ (kronMat ωA σ) =
      relEntropyNat ρ' (kronMat ωA (Matrix.diagonal (fun j => (s j : ℂ)))) := by
    have hconj : W * kronMat ωA σ * Wᴴ = kronMat ωA (Matrix.diagonal (fun j => (s j : ℂ))) := by
      dsimp [W]; rw [hWH_eq, kronMat_mul, kronMat_mul, Matrix.one_mul, Matrix.mul_one, hσ_diag]
    rw [← hconj]
    exact (relEntropyNat_unitary_conj W ρ (kronMat ωA σ) hW_unit (kronMat_isHermitian hωAH hσH)).symm
  have hS_ρ' : vnEntropyNat ρ' = vnEntropyNat ρ := by
    unfold vnEntropyNat ρ'; rw [matEntropy_unitary_conj W hW_unit ρ]
  -- Express kronMat (diag f) (diag g) as Matrix.diagonal
  have hkron_diag : ∀ (f : Fin dA → ℝ) (g : Fin dR → ℝ),
      kronMat (Matrix.diagonal (fun i => (f i : ℂ))) (Matrix.diagonal (fun j => (g j : ℂ))) =
      Matrix.diagonal (fun idx : Fin (dA * dR) =>
        ((f ⟨idx.1 / dR, Nat.div_lt_of_lt_mul (by linarith [idx.2] : idx.1 < dR * dA)⟩ *
          g ⟨idx.1 % dR, Nat.mod_lt _ hdR⟩ : ℝ) : ℂ)) := by
    intro f g; ext r c
    simp only [kronMat, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp only [hrc, ↓reduceIte]
      by_cases hdiv : r.1 / dR = c.1 / dR
      · have hmod : r.1 % dR ≠ c.1 % dR := by
          intro hmod; apply hrc; ext
          have hr := Nat.div_add_mod r.1 dR
          have hc := Nat.div_add_mod c.1 dR
          rw [hdiv, hmod] at hr; linarith
        have hfin : (⟨r.1 % dR, Nat.mod_lt _ hdR⟩ : Fin dR) ≠ ⟨c.1 % dR, Nat.mod_lt _ hdR⟩ :=
          fun h => hmod (congrArg Fin.val h)
        simp [hfin]
      · have hfin : (⟨r.1 / dR, Nat.div_lt_of_lt_mul (by linarith [r.2] : r.1 < dR * dA)⟩ : Fin dA) ≠
            ⟨c.1 / dR, Nat.div_lt_of_lt_mul (by linarith [c.2] : c.1 < dR * dA)⟩ :=
          fun h => hdiv (congrArg Fin.val h)
        simp [hfin]
  have hreidx : ∀ f : Fin (dA * dR) → ℝ,
      ∑ idx : Fin (dA * dR), f idx =
      ∑ i : Fin dA, ∑ j : Fin dR, f ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ := by
    intro f
    let e : Fin dA × Fin dR ≃ Fin (dA * dR) := finProdFinEquiv
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; ext; simp [e, finProdFinEquiv]; ring
  have hdivmod : ∀ (i : Fin dA) (j : Fin dR),
      (i.1 * dR + j.1) / dR = i.1 ∧ (i.1 * dR + j.1) % dR = j.1 := by
    intro i j
    exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hdR, Nat.div_eq_of_lt j.2, zero_add],
           by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]⟩
  -- Unfold all three relEntropyNat terms!
  rw [hrel_mid]
  have h1 : relEntropyNat ρ (kronMat ωA τR) =
      -vnEntropyNat ρ - ∑ i : Fin dA, ∑ j : Fin dR,
        (ρ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re *
        Real.log (a i * b j) := by
    unfold relEntropyNat
    rw [hkron_diag a b]
    have hH : (Matrix.diagonal (fun idx : Fin (dA * dR) =>
        ((a ⟨idx.1 / dR, Nat.div_lt_of_lt_mul (by linarith [idx.2] : idx.1 < dR * dA)⟩ *
          b ⟨idx.1 % dR, Nat.mod_lt _ hdR⟩ : ℝ) : ℂ))).IsHermitian := by
      ext r c; by_cases h : r = c <;> simp [h, Matrix.conjTranspose_apply, Ne.symm]
    rw [dite_eq_left hH, hlin_diag ρ _ hH, hreidx]
    congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [(hdivmod i j).1, (hdivmod i j).2]
  have h2 : relEntropyNat ρ' (kronMat ωA (Matrix.diagonal (fun j => (s j : ℂ)))) =
      -vnEntropyNat ρ - ∑ i : Fin dA, ∑ j : Fin dR,
        (ρ' ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re *
        Real.log (a i * s j) := by
    unfold relEntropyNat
    rw [hkron_diag a s]
    have hH : (Matrix.diagonal (fun idx : Fin (dA * dR) =>
        ((a ⟨idx.1 / dR, Nat.div_lt_of_lt_mul (by linarith [idx.2] : idx.1 < dR * dA)⟩ *
          s ⟨idx.1 % dR, Nat.mod_lt _ hdR⟩ : ℝ) : ℂ))).IsHermitian := by
      ext r c; by_cases h : r = c <;> simp [h, Matrix.conjTranspose_apply, Ne.symm]
    rw [dite_eq_left hH, hS_ρ', hlin_diag ρ' _ hH, hreidx]
    congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [(hdivmod i j).1, (hdivmod i j).2]
  have h3 : relEntropyNat σ τR =
      -vnEntropyNat σ - ∑ j : Fin dR, (σ j j).re * Real.log (b j) := by
    unfold relEntropyNat; rw [dite_eq_left hτRH, hlin_diag σ b hτRH]
  -- Support condition on ρ' for a i * s j:
  have hρ'_i_sum : ∀ i : Fin dA,
      ∑ j : Fin dR, (ρ' ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩
                        ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re =
      ∑ j : Fin dR, (ρ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩
                       ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re := by
    intro i
    let B : Matrix (Fin dR) (Fin dR) ℂ := Matrix.of fun x y =>
      ρ ⟨i.1 * dR + x.1, by nlinarith [i.2, x.2]⟩ ⟨i.1 * dR + y.1, by nlinarith [i.2, y.2]⟩
    have htr : (Uσᴴ * B * Uσ).trace = B.trace := by
      rw [Matrix.trace_mul_cycle, hUσ_U, Matrix.one_mul]
    have hre := congrArg Complex.re htr
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum] at hre
    have hB_diag : ∑ j : Fin dR, (B j j).re =
        ∑ j : Fin dR, (ρ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩
                         ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re := rfl
    rw [← hB_diag, ← hre]
    refine Finset.sum_congr rfl fun j _ => congrArg Complex.re ?_
    dsimp only [ρ', W]; rw [hWH_eq, kronMat_one_conj_entry' hdR Uσ ρ i i j j]
    simp only [Matrix.mul_apply, B, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hρ'_j_sum : ∀ j : Fin dR,
      ∑ i : Fin dA, (ρ' ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩
                        ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re = s j := by
    intro j
    have hpt : partialTraceA ρ' = Matrix.diagonal (fun j => (s j : ℂ)) := by
      rw [← hσ_diag]
      ext x y
      simp only [ρ', σ, partialTraceA, Matrix.of_apply, W, hWH_eq]
      simp_rw [kronMat_one_conj_entry' hdR Uσ ρ]
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have hjj := congrArg Complex.re (congrFun (congrFun hpt j) j)
    simpa [partialTraceA, Complex.re_sum] using hjj
  have hρ'_diag_nn : ∀ (i : Fin dA) (j : Fin dR),
      0 ≤ (ρ' ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩
              ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re := by
    intro i j
    have hρ'_psd : ρ'.PosSemidef := hρ.mul_mul_conjTranspose_same W
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ'_psd).2
      (Pi.single ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ 1)
    have hdot : star (Pi.single ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ (1 : ℂ)) ⬝ᵥ
        ρ'.mulVec (Pi.single ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ 1) =
        ρ' ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ := by
      simp [Matrix.mulVec_single]
    rw [hdot] at hv; exact (Complex.le_def.mp hv).1
  have hρ'_supp : ∀ (i : Fin dA) (j : Fin dR), a i = 0 ∨ s j = 0 →
      (ρ' ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩
          ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re = 0 := by
    intro i j h
    rcases h with hai | hsj
    · have hsum0 : ∑ k : Fin dR, (ρ' ⟨i.1 * dR + k.1, by nlinarith [i.2, k.2]⟩
          ⟨i.1 * dR + k.1, by nlinarith [i.2, k.2]⟩).re = 0 := by
        rw [hρ'_i_sum i]
        exact Finset.sum_eq_zero fun k _ => hsupp i k (Or.inl hai)
      have hle := Finset.single_le_sum (fun k _ => hρ'_diag_nn i k) (Finset.mem_univ j)
      linarith [hρ'_diag_nn i j]
    · have hsum0 : ∑ u : Fin dA, (ρ' ⟨u.1 * dR + j.1, by nlinarith [u.2, j.2]⟩
          ⟨u.1 * dR + j.1, by nlinarith [u.2, j.2]⟩).re = 0 := by
        rw [hρ'_j_sum j, hsj]
      have hle := Finset.single_le_sum (fun u _ => hρ'_diag_nn u j) (Finset.mem_univ i)
      linarith [hρ'_diag_nn i j]
  -- Split log(a i * b j) and log(a i * s j) using support conditions!
  have hsplit1 : ∑ i : Fin dA, ∑ j : Fin dR,
      (ρ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re *
      Real.log (a i * b j) =
      (∑ i : Fin dA, (∑ j : Fin dR, (ρ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩
        ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re) * Real.log (a i)) +
      (∑ j : Fin dR, (σ j j).re * Real.log (b j)) := by
    have hterm : ∀ (i : Fin dA) (j : Fin dR),
        (ρ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re *
        Real.log (a i * b j) =
        (ρ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re *
        Real.log (a i) +
        (ρ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re *
        Real.log (b j) := by
      intro i j
      by_cases h0 : a i = 0 ∨ b j = 0
      · rw [hsupp i j h0]; simp
      · push_neg at h0
        rw [Real.log_mul h0.1 h0.2]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      congr 1; simp [σ, partialTraceA, Complex.re_sum]
  have hsplit2 : ∑ i : Fin dA, ∑ j : Fin dR,
      (ρ' ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re *
      Real.log (a i * s j) =
      (∑ i : Fin dA, (∑ j : Fin dR, (ρ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩
        ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re) * Real.log (a i)) -
      vnEntropyNat σ := by
    have hterm : ∀ (i : Fin dA) (j : Fin dR),
        (ρ' ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re *
        Real.log (a i * s j) =
        (ρ' ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re *
        Real.log (a i) +
        (ρ' ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re *
        Real.log (s j) := by
      intro i j
      by_cases h0 : a i = 0 ∨ s j = 0
      · rw [hρ'_supp i j h0]; simp
      · push_neg at h0
        rw [Real.log_mul h0.1 h0.2]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hA_eq : ∑ i : Fin dA, ∑ j : Fin dR,
        (ρ' ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re *
        Real.log (a i) =
        ∑ i : Fin dA, (∑ j : Fin dR, (ρ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩
          ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re) * Real.log (a i) := by
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hρ'_i_sum i]
    have hS_eq : ∑ i : Fin dA, ∑ j : Fin dR,
        (ρ' ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩ ⟨i.1 * dR + j.1, by nlinarith only [i.2, j.2]⟩).re *
        Real.log (s j) = -vnEntropyNat σ := by
      rw [Finset.sum_comm, vnEntropyNat_eq_sum_eigenvalues hσH hs_nn, Finset.sum_neg_distrib, neg_neg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hρ'_j_sum j]
    rw [hA_eq, hS_eq]; ring
  rw [h1, h2, h3, hsplit1, hsplit2]
  ring

end

end InfoTheory.PaperProofs.PauliHashingGap
