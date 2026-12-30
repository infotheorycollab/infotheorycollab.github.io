import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.UmegakiChannels

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Finite-sum continuity / limit helper for `Tendsto`. -/
lemma tendsto_finset_sum' {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert b t hb ih =>
    have h1 : (fun x => ∑ i ∈ insert b t, f i x) = fun x => f b x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert hb
    rw [h1, Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Unitary conjugation preserves positive definiteness (`Uᴴ * A * U > 0`). -/
lemma posDef_unitary_conj {d : ℕ} {U A : Matrix (Fin d) (Fin d) ℂ}
    (hU_l : Uᴴ * U = 1) (hA : A.PosDef) : (Uᴴ * A * U).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.isHermitian.eq, Matrix.mul_assoc]
  · have hUx : U.mulVec x ≠ 0 := fun h => hx (by
      have h1 := congrArg Uᴴ.mulVec h
      simpa [Matrix.mulVec_mulVec, hU_l] using h1)
    have hq : star x ⬝ᵥ (Uᴴ * A * U).mulVec x = star (U.mulVec x) ⬝ᵥ A.mulVec (U.mulVec x) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    rw [hq]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hUx

/-- If `E` is Hermitian and every entry satisfies `‖E r c‖ ≤ η / d`, then `η • I - E` is PSD. -/
private lemma posSemidef_of_entry_norm_le {d : ℕ} {E : Matrix (Fin d) (Fin d) ℂ} {η : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hE_H : E.IsHermitian)
    (hnorm : ∀ r c : Fin d, ‖E r c‖ ≤ η / d) :
    ((η : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - E).PosSemidef := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hH : ((η : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - E).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ hE_H
    ext r c; by_cases hrc : r = c <;> simp [hrc, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def, eq_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => ?_⟩
  set M := (η : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - E
  have hquad : star v ⬝ᵥ M.mulVec v =
      (η : ℂ) * (∑ r : Fin d, ((‖v r‖ ^ 2 : ℝ) : ℂ)) - star v ⬝ᵥ E.mulVec v := by
    dsimp only [M]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    congr 2
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  have him0 : (star v ⬝ᵥ M.mulVec v).im = 0 := by
    have hc : star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, star_mul, Pi.star_apply, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      have hrc : star (M c r) = M r c := congrFun (congrFun hH.eq r) c
      rw [hrc]; ring
    have := congrArg Complex.im hc
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hre_ge : 0 ≤ (star v ⬝ᵥ M.mulVec v).re := by
    rw [hquad, Complex.sub_re]
    have h1 : ((η : ℂ) * ∑ r : Fin d, ((‖v r‖ ^ 2 : ℝ) : ℂ)).re = η * ∑ r : Fin d, ‖v r‖ ^ 2 := by
      rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h1]
    have h2 : (star v ⬝ᵥ E.mulVec v).re ≤ ‖star v ⬝ᵥ E.mulVec v‖ := Complex.re_le_norm _
    have h3 : ‖star v ⬝ᵥ E.mulVec v‖ ≤ (η / d) * (∑ r : Fin d, ‖v r‖) ^ 2 := by
      calc ‖star v ⬝ᵥ E.mulVec v‖
          = ‖∑ r : Fin d, ∑ c : Fin d, star (v r) * (E r c * v c)‖ := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rfl
        _ ≤ ∑ r : Fin d, ‖∑ c : Fin d, star (v r) * (E r c * v c)‖ := norm_sum_le _ _
        _ ≤ ∑ r : Fin d, ∑ c : Fin d, ‖star (v r) * (E r c * v c)‖ :=
              Finset.sum_le_sum fun r _ => norm_sum_le _ _
        _ ≤ ∑ r : Fin d, ∑ c : Fin d, (η / d) * (‖v r‖ * ‖v c‖) := by
              refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
              rw [norm_mul, norm_mul, norm_star]
              have : ‖v r‖ * (‖E r c‖ * ‖v c‖) ≤ ‖v r‖ * ((η / d) * ‖v c‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hnorm r c) (norm_nonneg _)) (norm_nonneg _)
              linarith
        _ = (η / d) * (∑ r : Fin d, ‖v r‖) ^ 2 := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hcs : (∑ r : Fin d, ‖v r‖) ^ 2 ≤ (d : ℝ) * ∑ r : Fin d, ‖v r‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ => (1 : ℝ)) (fun r => ‖v r‖)
      simpa [Finset.card_univ, Fintype.card_fin] using this
    have h4 : (η / d) * (∑ r : Fin d, ‖v r‖) ^ 2 ≤ η * ∑ r : Fin d, ‖v r‖ ^ 2 := by
      calc (η / d) * (∑ r : Fin d, ‖v r‖) ^ 2
          ≤ (η / d) * ((d : ℝ) * ∑ r : Fin d, ‖v r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (div_nonneg hη.le hd_pos.le)
        _ = η * ∑ r : Fin d, ‖v r‖ ^ 2 := by field_simp [hd_pos.ne']
    linarith
  rw [Complex.le_def]
  exact ⟨hre_ge, him0.symm⟩

set_option maxHeartbeats 1200000 in
/-- **General Uhlmann–Lindblad Umegaki DPI (`umegakiD_dpi`):**
for every finite-dimensional quantum channel `Φ : d₁ → d₂` and arbitrary (possibly rank-deficient)
density matrices `ρ, σ : DensityMatrix d₁`, `umegakiD (Φ ρ) (Φ σ) ≤ umegakiD ρ σ`. -/
theorem umegakiD_dpi {d₁ d₂ : ℕ} (Φ : QuantumChannel d₁ d₂) (ρ σ : DensityMatrix d₁) :
    umegakiD (applyDensity Φ ρ) (applyDensity Φ σ) ≤ umegakiD ρ σ := by
  -- If `umegakiD ρ σ = ⊤`, trivial.
  by_cases hker : KernelSub ρ.mat σ.mat
  swap
  · unfold umegakiD; simp [hker]
  -- Dimension positivity from `Tr ρ = 1` and `Tr(Φ ρ) = 1`.
  have hd₁ : 0 < d₁ := by
    by_contra h
    have hd : d₁ = 0 := Nat.eq_zero_of_not_pos h
    subst hd
    have htr := ρ.trace_one
    simp [Matrix.trace] at htr
  have hd₂ : 0 < d₂ := by
    by_contra h
    have hd : d₂ = 0 := Nat.eq_zero_of_not_pos h
    subst hd
    have htr := (applyDensity Φ ρ).trace_one
    simp [Matrix.trace] at htr
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr hd₁
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := Nat.cast_pos.mpr hd₂
  -- Perturbed states `ρ_ε, σ_ε` and perturbed outputs `A_ε = Φ_ε(ρ_ε), B_ε = Φ_ε(σ_ε)` for `ε ∈ (0, 1]`.
  let ρ_ε : ℝ → Matrix (Fin d₁) (Fin d₁) ℂ := fun ε =>
    ((1 - ε : ℝ) : ℂ) • ρ.mat + ((ε / d₁ : ℝ) : ℂ) • 1
  let σ_ε : ℝ → Matrix (Fin d₁) (Fin d₁) ℂ := fun ε =>
    ((1 - ε : ℝ) : ℂ) • σ.mat + ((ε / d₁ : ℝ) : ℂ) • 1
  have hρ_tr : ∀ ε : ℝ, (ρ_ε ε).trace = 1 := fun ε => by
    dsimp only [ρ_ε]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_one, Matrix.trace_one,
      Fintype.card_fin]
    simp only [smul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [Nat.cast_ne_zero.mpr hd₁.ne']; ring
  have hσ_tr : ∀ ε : ℝ, (σ_ε ε).trace = 1 := fun ε => by
    dsimp only [σ_ε]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, σ.trace_one, Matrix.trace_one,
      Fintype.card_fin]
    simp only [smul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [Nat.cast_ne_zero.mpr hd₁.ne']; ring
  have hρ_pos : ∀ ε, 0 < ε → ε ≤ 1 → (ρ_ε ε).PosDef := fun ε h0 h1 => mix_id_posDef hd₁ ρ.posSemidef h0 h1
  have hσ_pos : ∀ ε, 0 < ε → ε ≤ 1 → (σ_ε ε).PosDef := fun ε h0 h1 => mix_id_posDef hd₁ σ.posSemidef h0 h1
  let A_ε : ℝ → Matrix (Fin d₂) (Fin d₂) ℂ := fun ε =>
    ((1 - ε : ℝ) : ℂ) • Φ.applyMat (ρ_ε ε) + ((ε / d₂ : ℝ) : ℂ) • 1
  let B_ε : ℝ → Matrix (Fin d₂) (Fin d₂) ℂ := fun ε =>
    ((1 - ε : ℝ) : ℂ) • Φ.applyMat (σ_ε ε) + ((ε / d₂ : ℝ) : ℂ) • 1
  have hA_eq : ∀ ε (h0 : 0 ≤ ε) (h1 : ε ≤ 1),
      (depolarizeChannel hd₂ Φ ε h0 h1).applyMat (ρ_ε ε) = A_ε ε := fun ε h0 h1 => by
    rw [depolarizeChannel_applyMat, hρ_tr ε, mul_one]
  have hB_eq : ∀ ε (h0 : 0 ≤ ε) (h1 : ε ≤ 1),
      (depolarizeChannel hd₂ Φ ε h0 h1).applyMat (σ_ε ε) = B_ε ε := fun ε h0 h1 => by
    rw [depolarizeChannel_applyMat, hσ_tr ε, mul_one]
  have hA_pos : ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1), (A_ε ε).PosDef := fun ε h0 h1 =>
    mix_id_posDef hd₂ (applyMat_posSemidef Φ (hρ_pos ε h0 h1).posSemidef) h0 h1
  have hB_pos : ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1), (B_ε ε).PosDef := fun ε h0 h1 =>
    mix_id_posDef hd₂ (applyMat_posSemidef Φ (hσ_pos ε h0 h1).posSemidef) h0 h1
  -- Positive-definite DPI at every `ε ∈ (0, 1]`:
  have hdpi_ε : ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1),
      umegakiPosDef (A_ε ε) (B_ε ε) (hA_pos ε h0 h1) (hB_pos ε h0 h1) ≤
      umegakiPosDef (ρ_ε ε) (σ_ε ε) (hρ_pos ε h0 h1) (hσ_pos ε h0 h1) := fun ε h0 h1 => by
    have h := umegakiPosDef_dpi (depolarizeChannel hd₂ Φ ε h0.le h1)
      (hρ_pos ε h0 h1) (hσ_pos ε h0 h1) ((hρ_tr ε).trans (hσ_tr ε).symm)
      (by rw [hA_eq]; exact hA_pos ε h0 h1) (by rw [hB_eq]; exact hB_pos ε h0 h1)
    convert h using 1
    · congr 1 <;> [exact (hA_eq ε h0.le h1).symm; exact (hB_eq ε h0.le h1).symm]
  -- RHS convergence as `ε ↓ 0`: `umegakiPosDef (ρ_ε ε) (σ_ε ε) → umegakiDoubleSum U V λ μ`.
  let hρH := ρ.posSemidef.isHermitian
  let hσH := σ.posSemidef.isHermitian
  let U := hermEigUnitary hρH
  let V := hermEigUnitary hσH
  let a := hρH.eigenvalues
  let b := hσH.eigenvalues
  have ha : ∀ i, 0 ≤ a i := fun i => ρ.posSemidef.eigenvalues_nonneg i
  have hb : ∀ j, 0 ≤ b j := fun j => σ.posSemidef.eigenvalues_nonneg j
  have hsub : SpectralSuppSub U V a b :=
    (spectralSuppSub_iff_kernelSub ha hb
      (hermEigUnitary_mul_self hρH) (hermEigUnitary_self_mul hρH)
      (hermEigUnitary_mul_self hσH) (hermEigUnitary_self_mul hσH)
      (hermEig_spectral hρH) (hermEig_spectral hσH)).mpr hker
  have hrhs_eq : ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1),
      umegakiPosDef (ρ_ε ε) (σ_ε ε) (hρ_pos ε h0 h1) (hσ_pos ε h0 h1) =
      ∑ i : Fin d₁, ∑ j : Fin d₁, ‖(Uᴴ * V) i j‖ ^ 2 *
        (((1 - ε) * a i + ε / d₁) * (Real.log ((1 - ε) * a i + ε / d₁) - Real.log ((1 - ε) * b j + ε / d₁))) := by
    intro ε h0 h1
    let ρ_d : DensityMatrix d₁ := ⟨ρ_ε ε, (hρ_pos ε h0 h1).posSemidef, hρ_tr ε⟩
    let σ_d : DensityMatrix d₁ := ⟨σ_ε ε, (hσ_pos ε h0 h1).posSemidef, hσ_tr ε⟩
    have haε : ∀ i, 0 < (1 - ε) * a i + ε / d₁ := fun i => by
      have := mul_nonneg (sub_nonneg.mpr h1) (ha i); linarith [div_pos h0 hd₁_pos]
    have hbε : ∀ j, 0 < (1 - ε) * b j + ε / d₁ := fun j => by
      have := mul_nonneg (sub_nonneg.mpr h1) (hb j); linarith [div_pos h0 hd₁_pos]
    have hρ_sp : ρ_d.mat = U * Matrix.diagonal (fun i => (((1 - ε) * a i + ε / d₁ : ℝ) : ℂ)) * Uᴴ := by
      dsimp only [ρ_d, ρ_ε]
      have h1U : ((ε / d₁ : ℝ) : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) =
          U * Matrix.diagonal (fun _ : Fin d₁ => ((ε / d₁ : ℝ) : ℂ)) * Uᴴ := by
        have hd : Matrix.diagonal (fun _ : Fin d₁ => ((ε / d₁ : ℝ) : ℂ)) =
            ((ε / d₁ : ℝ) : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
          ext r c; by_cases hrc : r = c <;> simp [hrc]
        rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hermEigUnitary_self_mul]
      have h2U : ((1 - ε : ℝ) : ℂ) • ρ.mat =
          U * Matrix.diagonal (fun i : Fin d₁ => (((1 - ε) * a i : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [hermEig_spectral hρH]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul, a]
      rw [h2U, h1U, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_add]
    have hσ_sp : σ_d.mat = V * Matrix.diagonal (fun j => (((1 - ε) * b j + ε / d₁ : ℝ) : ℂ)) * Vᴴ := by
      dsimp only [σ_d, σ_ε]
      have h1V : ((ε / d₁ : ℝ) : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) =
          V * Matrix.diagonal (fun _ : Fin d₁ => ((ε / d₁ : ℝ) : ℂ)) * Vᴴ := by
        have hd : Matrix.diagonal (fun _ : Fin d₁ => ((ε / d₁ : ℝ) : ℂ)) =
            ((ε / d₁ : ℝ) : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
          ext r c; by_cases hrc : r = c <;> simp [hrc]
        rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hermEigUnitary_self_mul]
      have h2V : ((1 - ε : ℝ) : ℂ) • σ.mat =
          V * Matrix.diagonal (fun j : Fin d₁ => (((1 - ε) * b j : ℝ) : ℂ)) * Vᴴ := by
        conv_lhs => rw [hermEig_spectral hσH]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul, b]
      rw [h2V, h1V, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_add]
    -- Direct trace identity avoids any sign ambiguity:
    have htr_eq : umegakiPosDef (ρ_ε ε) (σ_ε ε) (hρ_pos ε h0 h1) (hσ_pos ε h0 h1) =
        umegakiDoubleSum U V (fun i => (1 - ε) * a i + ε / d₁) (fun j => (1 - ε) * b j + ε / d₁) := by
      rw [umegakiDoubleSum_eq_trace_nonneg (ρ := ρ_ε ε) (σ := σ_ε ε)
        (fun i => (haε i).le) (fun j => (hbε j).le)
        (hermEigUnitary_mul_self hρH) (hermEigUnitary_self_mul hρH)
        (hermEigUnitary_mul_self hσH) (hermEigUnitary_self_mul hσH) hρ_sp]
      unfold umegakiPosDef matLog
      have hlog1 := unitary_diag_fun_eq
        (hermEigUnitary_mul_self (hρ_pos ε h0 h1).isHermitian)
        (hermEigUnitary_self_mul (hρ_pos ε h0 h1).isHermitian)
        (hermEigUnitary_mul_self hρH) (hermEigUnitary_self_mul hρH)
        ((hermEig_spectral (hρ_pos ε h0 h1).isHermitian).symm.trans hρ_sp)
        (fun x => (Real.log x : ℂ))
      have hlog2 := unitary_diag_fun_eq
        (hermEigUnitary_mul_self (hσ_pos ε h0 h1).isHermitian)
        (hermEigUnitary_self_mul (hσ_pos ε h0 h1).isHermitian)
        (hermEigUnitary_mul_self hσH) (hermEigUnitary_self_mul hσH)
        ((hermEig_spectral (hσ_pos ε h0 h1).isHermitian).symm.trans hσ_sp)
        (fun x => (Real.log x : ℂ))
      rw [Matrix.mul_sub, hlog1, hlog2]
    rw [htr_eq]
    unfold umegakiDoubleSum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [haε i, ↓reduceIte]
  have hrhs_tendsto : Tendsto
      (fun ε : ℝ => ∑ i : Fin d₁, ∑ j : Fin d₁, ‖(Uᴴ * V) i j‖ ^ 2 *
        (((1 - ε) * a i + ε / d₁) * (Real.log ((1 - ε) * a i + ε / d₁) - Real.log ((1 - ε) * b j + ε / d₁))))
      (𝓝[>] (0 : ℝ)) (𝓝 (umegakiDoubleSum U V a b)) := by
    unfold umegakiDoubleSum
    refine tendsto_finset_sum' Finset.univ fun i _ => tendsto_finset_sum' Finset.univ fun j _ => ?_
    by_cases hW : 0 < ‖(Uᴴ * V) i j‖ ^ 2
    · refine Tendsto.const_mul _ ?_
      by_cases hai : 0 < a i
      · have hbj : 0 < b j := hsub i j hai hW
        simp only [hai, ↓reduceIte]
        have h1 : Tendsto (fun ε : ℝ => (1 - ε) * a i + ε / d₁) (𝓝[>] 0) (𝓝 (a i)) := by
          have hc : Continuous (fun ε : ℝ => (1 - ε) * a i + ε / (d₁ : ℝ)) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun ε : ℝ => (1 - ε) * b j + ε / d₁) (𝓝[>] 0) (𝓝 (b j)) := by
          have hc : Continuous (fun ε : ℝ => (1 - ε) * b j + ε / (d₁ : ℝ)) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        exact h1.mul ((h1.log hai.ne').sub (h2.log hbj.ne'))
      · have ha0 : a i = 0 := le_antisymm (not_lt.mp hai) (ha i)
        simp only [hai, ↓reduceIte]
        by_cases hbj : 0 < b j
        · have h1 : Tendsto (fun ε : ℝ => (ε / d₁) * Real.log (ε / d₁)) (𝓝[>] 0) (𝓝 0) := by
            have hdiv : Tendsto (fun ε : ℝ => ε / (d₁ : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
              have hc : Continuous (fun ε : ℝ => ε / (d₁ : ℝ)) := continuous_id.div_const (d₁ : ℝ)
              simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
            have hcomp := (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.comp hdiv
            simpa [Function.comp_def] using hcomp
          have h2 : Tendsto (fun ε : ℝ => (ε / d₁) * Real.log ((1 - ε) * b j + ε / d₁)) (𝓝[>] 0) (𝓝 0) := by
            have hdiv : Tendsto (fun ε : ℝ => ε / (d₁ : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
              have hc : Continuous (fun ε : ℝ => ε / (d₁ : ℝ)) := continuous_id.div_const (d₁ : ℝ)
              simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
            have hlog : Tendsto (fun ε : ℝ => Real.log ((1 - ε) * b j + ε / d₁)) (𝓝[>] 0) (𝓝 (Real.log (b j))) := by
              have hb' : Tendsto (fun ε : ℝ => (1 - ε) * b j + ε / (d₁ : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (b j)) := by
                have hc : Continuous (fun ε : ℝ => (1 - ε) * b j + ε / (d₁ : ℝ)) :=
                  ((continuous_const.sub continuous_id).mul continuous_const).add
                    (continuous_id.div_const (d₁ : ℝ))
                simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
              exact hb'.log hbj.ne'
            simpa using hdiv.mul hlog
          have hsub' : Tendsto (fun ε : ℝ => (ε / d₁) * Real.log (ε / d₁) -
              (ε / d₁) * Real.log ((1 - ε) * b j + ε / d₁)) (𝓝[>] 0) (𝓝 0) := by
            simpa using h1.sub h2
          exact hsub'.congr fun ε => by simp [ha0]; ring
        · have hb0 : b j = 0 := le_antisymm (not_lt.mp hbj) (hb j)
          have : (fun ε : ℝ => ((1 - ε) * a i + ε / d₁) *
              (Real.log ((1 - ε) * a i + ε / d₁) - Real.log ((1 - ε) * b j + ε / d₁))) = fun _ => 0 := by
            ext ε; simp [ha0, hb0]
          rw [this]; exact tendsto_const_nhds
    · have hW0 : ‖(Uᴴ * V) i j‖ ^ 2 = 0 := le_antisymm (not_lt.mp hW) (sq_nonneg _)
      simp only [hW0, zero_mul]
      exact tendsto_const_nhds
  -- Let's also record the spectral data of `ρ' = Φ(ρ)` and `σ' = Φ(σ)`.
  let ρ' := applyDensity Φ ρ
  let σ' := applyDensity Φ σ
  let hρ'H := ρ'.posSemidef.isHermitian
  let hσ'H := σ'.posSemidef.isHermitian
  let U' := hermEigUnitary hρ'H
  let V' := hermEigUnitary hσ'H
  let a' := hρ'H.eigenvalues
  let b' := hσ'H.eigenvalues
  have ha' : ∀ i, 0 ≤ a' i := fun i => ρ'.posSemidef.eigenvalues_nonneg i
  have hb' : ∀ j, 0 ≤ b' j := fun j => σ'.posSemidef.eigenvalues_nonneg j
  -- Continuity of `A_ε → ρ'.mat` and `B_ε → σ'.mat` entrywise as `ε → 0`.
  have hA_cont : ∀ r c : Fin d₂, Tendsto (fun ε : ℝ => A_ε ε r c) (𝓝[>] 0) (𝓝 (ρ'.mat r c)) := by
    intro r c
    have hcont : Continuous (fun ε : ℝ => A_ε ε r c) := by
      dsimp [A_ε, ρ_ε, QuantumChannel.applyMat]
      fun_prop
    have h0 : A_ε 0 r c = ρ'.mat r c := by
      simp [A_ε, ρ_ε, ρ', applyDensity]
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hB_cont : ∀ r c : Fin d₂, Tendsto (fun ε : ℝ => B_ε ε r c) (𝓝[>] 0) (𝓝 (σ'.mat r c)) := by
    intro r c
    have hcont : Continuous (fun ε : ℝ => B_ε ε r c) := by
      dsimp [B_ε, σ_ε, QuantumChannel.applyMat]
      fun_prop
    have h0 : B_ε 0 r c = σ'.mat r c := by
      simp [B_ε, σ_ε, σ', applyDensity]
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  -- Step A: Prove `KernelSub ρ'.mat σ'.mat` via `binaryMeasChannel` blowup!
  have hker' : KernelSub ρ'.mat σ'.mat := by
    rw [← spectralSuppSub_iff_kernelSub ha' hb'
      (hermEigUnitary_mul_self hρ'H) (hermEigUnitary_self_mul hρ'H)
      (hermEigUnitary_mul_self hσ'H) (hermEigUnitary_self_mul hσ'H)
      (hermEig_spectral hρ'H) (hermEig_spectral hσ'H)]
    intro i j hai' hW'
    by_contra hbj'_le
    have hbj' : b' j = 0 := le_antisymm (not_lt.mp hbj'_le) (hb' j)
    -- `p₀ := (V'ᴴ * ρ'.mat * V') j j = ∑_i W'_{ij} a'_i > 0` and `(V'ᴴ * σ'.mat * V') j j = b' j = 0`.
    have hp0_eq : ((V'ᴴ * ρ'.mat * V') j j).re = ∑ r : Fin d₂, ‖(U'ᴴ * V') r j‖ ^ 2 * a' r := by
      have h1 : (V'ᴴ * ρ'.mat * V') j j =
          ((U'ᴴ * V')ᴴ * Matrix.diagonal (fun r => (a' r : ℂ)) * (U'ᴴ * V')) j j := by
        rw [hermEig_spectral hρ'H, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc, U', a']
      rw [h1, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
      have : (starRingEnd ℂ) ((U'ᴴ * V') r j) * (a' r : ℂ) * (U'ᴴ * V') r j =
          ((‖(U'ᴴ * V') r j‖ ^ 2 * a' r : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']; ring
      rw [this, Complex.ofReal_re]
    have hp0_pos : 0 < ((V'ᴴ * ρ'.mat * V') j j).re := by
      rw [hp0_eq]
      exact lt_of_lt_of_le (mul_pos hW' hai')
        (Finset.single_le_sum (f := fun r : Fin d₂ => ‖(U'ᴴ * V') r j‖ ^ 2 * a' r)
          (fun r _ => mul_nonneg (sq_nonneg _) (ha' r)) (Finset.mem_univ i))
    have hq0_eq : (V'ᴴ * σ'.mat * V') j j = 0 := by
      have hmat : V'ᴴ * σ'.mat * V' = Matrix.diagonal (fun r => (b' r : ℂ)) := by
        calc V'ᴴ * σ'.mat * V' = V'ᴴ * (V' * Matrix.diagonal (fun r => (b' r : ℂ)) * V'ᴴ) * V' := by
                rw [← hermEig_spectral hσ'H]
          _ = (V'ᴴ * V') * Matrix.diagonal (fun r => (b' r : ℂ)) * (V'ᴴ * V') := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun r => (b' r : ℂ)) := by
                rw [hermEigUnitary_mul_self, Matrix.one_mul, Matrix.mul_one]
      rw [hmat, Matrix.diagonal_apply_eq, hbj', Complex.ofReal_zero]
    -- Apply `umegakiPosDef_dpi` to `M := binaryMeasChannel V' j (hermEigUnitary_self_mul hσ'H)`!
    let M := binaryMeasChannel V' j (hermEigUnitary_self_mul hσ'H)
    let p_ε : ℝ → ℝ := fun ε => ((V'ᴴ * A_ε ε * V') j j).re
    let q_ε : ℝ → ℝ := fun ε => ((V'ᴴ * B_ε ε * V') j j).re
    have hp_tendsto : Tendsto p_ε (𝓝[>] 0) (𝓝 ((V'ᴴ * ρ'.mat * V') j j).re) := by
      refine Complex.continuous_re.continuousAt.tendsto.comp ?_
      dsimp only [Matrix.mul_apply]
      refine tendsto_finset_sum' Finset.univ fun r _ => (tendsto_finset_sum' Finset.univ fun c _ =>
        (hA_cont c r).const_mul _).mul_const _
    have hq_tendsto : Tendsto q_ε (𝓝[>] 0) (𝓝 0) := by
      rw [show (𝓝 (0 : ℝ)) = 𝓝 ((V'ᴴ * σ'.mat * V') j j).re by rw [hq0_eq, Complex.zero_re]]
      refine Complex.continuous_re.continuousAt.tendsto.comp ?_
      dsimp only [Matrix.mul_apply]
      refine tendsto_finset_sum' Finset.univ fun r _ => (tendsto_finset_sum' Finset.univ fun c _ =>
        (hB_cont c r).const_mul _).mul_const _
    -- For every `ε ∈ (0, 1]`, `p_ε ε * (log (p_ε ε) - log (q_ε ε)) - 1 ≤ umegakiPosDef (M A_ε) (M B_ε) ≤ umegakiPosDef ρ_ε σ_ε`.
    have htr_A : ∀ ε, (A_ε ε).trace = 1 := fun ε => by
      dsimp only [A_ε]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, applyMat_trace Φ, hρ_tr ε,
        Matrix.trace_one, Fintype.card_fin]
      simp only [smul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_sub, Complex.ofReal_one]
      field_simp [Nat.cast_ne_zero.mpr hd₂.ne']; ring
    have htr_B : ∀ ε, (B_ε ε).trace = 1 := fun ε => by
      dsimp only [B_ε]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, applyMat_trace Φ, hσ_tr ε,
        Matrix.trace_one, Fintype.card_fin]
      simp only [smul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_sub, Complex.ofReal_one]
      field_simp [Nat.cast_ne_zero.mpr hd₂.ne']; ring
    -- Since `b' j = 0` and `∑ k, b' k = 1`, there exists `k0 ≠ j`, so `d₂ ≥ 2`.
    have hex_ne : ∃ k0 : Fin d₂, k0 ≠ j := by
      by_contra hall
      push Not at hall
      have htrσ' := σ'.trace_one
      rw [hermEig_spectral hσ'H, Matrix.trace_mul_cycle, hermEigUnitary_mul_self,
        Matrix.one_mul, Matrix.trace_diagonal] at htrσ'
      have h0 : ∑ k : Fin d₂, (b' k : ℂ) = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, hbj', Complex.ofReal_zero]
      rw [h0] at htrσ'; exact zero_ne_one htrσ'
    rcases hex_ne with ⟨k0, hk0⟩
    have hA_conj_pos : ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1), (V'ᴴ * A_ε ε * V').PosDef := fun ε h0 h1 =>
      posDef_unitary_conj (hermEigUnitary_mul_self hσ'H) (hA_pos ε h0 h1)
    have hB_conj_pos : ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1), (V'ᴴ * B_ε ε * V').PosDef := fun ε h0 h1 =>
      posDef_unitary_conj (hermEigUnitary_mul_self hσ'H) (hB_pos ε h0 h1)
    have hp_bounds : ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1), 0 < p_ε ε ∧ p_ε ε < 1 := fun ε h0 h1 => by
      have hpos := hA_conj_pos ε h0 h1
      have hdiag_pos : ∀ k : Fin d₂, 0 < ((V'ᴴ * A_ε ε * V') k k).re := fun k => by
        have hk := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 (x := Pi.single k (1 : ℂ))
          (by intro h; have := congrFun h k; simp at this)
        have heq : star (Pi.single k (1 : ℂ)) ⬝ᵥ (V'ᴴ * A_ε ε * V').mulVec (Pi.single k (1 : ℂ)) =
            (V'ᴴ * A_ε ε * V') k k := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [heq] at hk
        exact (Complex.lt_def.mp hk).1
      have htr_re : ∑ k : Fin d₂, ((V'ᴴ * A_ε ε * V') k k).re = 1 := by
        have h1' : (V'ᴴ * A_ε ε * V').trace = 1 := by
          rw [Matrix.trace_mul_cycle, hermEigUnitary_self_mul, Matrix.one_mul, htr_A ε]
        simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using congrArg Complex.re h1'
      refine ⟨hdiag_pos j, ?_⟩
      have hlt : ((V'ᴴ * A_ε ε * V') j j).re + ((V'ᴴ * A_ε ε * V') k0 k0).re ≤
          ∑ k : Fin d₂, ((V'ᴴ * A_ε ε * V') k k).re := by
        have hsub' : ({j, k0} : Finset (Fin d₂)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_pair : ∑ k ∈ ({j, k0} : Finset (Fin d₂)), ((V'ᴴ * A_ε ε * V') k k).re =
            ((V'ᴴ * A_ε ε * V') j j).re + ((V'ᴴ * A_ε ε * V') k0 k0).re := by
          rw [Finset.sum_pair hk0.symm]
        rw [← hsum_pair]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub' fun k _ _ => (hdiag_pos k).le
      linarith [hdiag_pos k0]
    have hq_bounds : ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1), 0 < q_ε ε ∧ q_ε ε < 1 := fun ε h0 h1 => by
      have hpos := hB_conj_pos ε h0 h1
      have hdiag_pos : ∀ k : Fin d₂, 0 < ((V'ᴴ * B_ε ε * V') k k).re := fun k => by
        have hk := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 (x := Pi.single k (1 : ℂ))
          (by intro h; have := congrFun h k; simp at this)
        have heq : star (Pi.single k (1 : ℂ)) ⬝ᵥ (V'ᴴ * B_ε ε * V').mulVec (Pi.single k (1 : ℂ)) =
            (V'ᴴ * B_ε ε * V') k k := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [heq] at hk
        exact (Complex.lt_def.mp hk).1
      have htr_re : ∑ k : Fin d₂, ((V'ᴴ * B_ε ε * V') k k).re = 1 := by
        have h1' : (V'ᴴ * B_ε ε * V').trace = 1 := by
          rw [Matrix.trace_mul_cycle, hermEigUnitary_self_mul, Matrix.one_mul, htr_B ε]
        simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using congrArg Complex.re h1'
      refine ⟨hdiag_pos j, ?_⟩
      have hlt : ((V'ᴴ * B_ε ε * V') j j).re + ((V'ᴴ * B_ε ε * V') k0 k0).re ≤
          ∑ k : Fin d₂, ((V'ᴴ * B_ε ε * V') k k).re := by
        have hsub' : ({j, k0} : Finset (Fin d₂)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_pair : ∑ k ∈ ({j, k0} : Finset (Fin d₂)), ((V'ᴴ * B_ε ε * V') k k).re =
            ((V'ᴴ * B_ε ε * V') j j).re + ((V'ᴴ * B_ε ε * V') k0 k0).re := by
          rw [Finset.sum_pair hk0.symm]
        rw [← hsum_pair]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub' fun k _ _ => (hdiag_pos k).le
      linarith [hdiag_pos k0]
    have hblow_le : ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1),
        p_ε ε * (Real.log (p_ε ε) - Real.log (q_ε ε)) - 1 ≤
        umegakiPosDef (ρ_ε ε) (σ_ε ε) (hρ_pos ε h0 h1) (hσ_pos ε h0 h1) := fun ε h0 h1 => by
      have hp_real : (V'ᴴ * A_ε ε * V') j j = (p_ε ε : ℂ) := by
        have hH := (hA_conj_pos ε h0 h1).isHermitian
        have := congrFun (congrFun hH.eq j) j
        simp only [Matrix.conjTranspose_apply] at this
        exact Complex.ext rfl (by
          have := congrArg Complex.im this; simp only [Complex.star_def, Complex.conj_im] at this
          simp only [Complex.ofReal_im]; linarith)
      have hq_real : (V'ᴴ * B_ε ε * V') j j = (q_ε ε : ℂ) := by
        have hH := (hB_conj_pos ε h0 h1).isHermitian
        have := congrFun (congrFun hH.eq j) j
        simp only [Matrix.conjTranspose_apply] at this
        exact Complex.ext rfl (by
          have := congrArg Complex.im this; simp only [Complex.star_def, Complex.conj_im] at this
          simp only [Complex.ofReal_im]; linarith)
      have hMA : M.applyMat (A_ε ε) = Matrix.diagonal (fun r : Fin 2 => (![p_ε ε, 1 - p_ε ε] r : ℂ)) := by
        rw [binaryMeasChannel_applyMat, htr_A ε, hp_real]
        congr 1; ext r; fin_cases r <;> simp
      have hMB : M.applyMat (B_ε ε) = Matrix.diagonal (fun r : Fin 2 => (![q_ε ε, 1 - q_ε ε] r : ℂ)) := by
        rw [binaryMeasChannel_applyMat, htr_B ε, hq_real]
        congr 1; ext r; fin_cases r <;> simp
      have hMA_pos : (M.applyMat (A_ε ε)).PosDef := by
        rw [hMA]
        exact Matrix.PosDef.diagonal fun r => Complex.zero_lt_real.mpr (by
          fin_cases r
          · exact (hp_bounds ε h0 h1).1
          · simp; linarith [(hp_bounds ε h0 h1).2])
      have hMB_pos : (M.applyMat (B_ε ε)).PosDef := by
        rw [hMB]
        exact Matrix.PosDef.diagonal fun r => Complex.zero_lt_real.mpr (by
          fin_cases r
          · exact (hq_bounds ε h0 h1).1
          · simp; linarith [(hq_bounds ε h0 h1).2])
      have hdpi_M := (umegakiPosDef_dpi M (hA_pos ε h0 h1) (hB_pos ε h0 h1)
        ((htr_A ε).trans (htr_B ε).symm) hMA_pos hMB_pos).trans (hdpi_ε ε h0 h1)
      have hval_M : umegakiPosDef (M.applyMat (A_ε ε)) (M.applyMat (B_ε ε)) hMA_pos hMB_pos =
          p_ε ε * (Real.log (p_ε ε) - Real.log (q_ε ε)) +
          (1 - p_ε ε) * (Real.log (1 - p_ε ε) - Real.log (1 - q_ε ε)) := by
        have h1l : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1 := by simp
        have h1r : (1 : Matrix (Fin 2) (Fin 2) ℂ) * 1ᴴ = 1 := by simp
        have hMA_sp : M.applyMat (A_ε ε) = 1 * Matrix.diagonal (fun r : Fin 2 => (![p_ε ε, 1 - p_ε ε] r : ℂ)) * 1ᴴ := by
          simp [hMA]
        have hMB_sp : M.applyMat (B_ε ε) = 1 * Matrix.diagonal (fun r : Fin 2 => (![q_ε ε, 1 - q_ε ε] r : ℂ)) * 1ᴴ := by
          simp [hMB]
        have hlogA := unitary_diag_fun_eq
          (hermEigUnitary_mul_self hMA_pos.isHermitian)
          (hermEigUnitary_self_mul hMA_pos.isHermitian) h1l h1r
          ((hermEig_spectral hMA_pos.isHermitian).symm.trans hMA_sp) (fun x => (Real.log x : ℂ))
        have hlogB := unitary_diag_fun_eq
          (hermEigUnitary_mul_self hMB_pos.isHermitian)
          (hermEigUnitary_self_mul hMB_pos.isHermitian) h1l h1r
          ((hermEig_spectral hMB_pos.isHermitian).symm.trans hMB_sp) (fun x => (Real.log x : ℂ))
        unfold umegakiPosDef matLog
        rw [Matrix.mul_sub, hlogA, hlogB, hMA]
        simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
          Matrix.diagonal_mul_diagonal, Matrix.trace_sub, Matrix.trace_diagonal,
          Complex.sub_re, Fin.sum_univ_two]
        simp [← Complex.ofReal_mul]; ring
      have hkl2 := scalar_klein_nonneg (a := 1 - p_ε ε) (b := 1 - q_ε ε)
        (by linarith [(hp_bounds ε h0 h1).2]) (by linarith [(hq_bounds ε h0 h1).2])
      have h1p_pos : 0 < 1 - p_ε ε := by linarith [(hp_bounds ε h0 h1).2]
      simp only [h1p_pos, ↓reduceIte] at hkl2
      linarith [(hp_bounds ε h0 h1).2, (hq_bounds ε h0 h1).1]
    -- Derive contradiction: for small `ε > 0`, `p_ε ε ≥ p₀ / 2`, `rhs ≤ D + 1`, and `q_ε ε` arbitrarily small.
    set p0 := ((V'ᴴ * ρ'.mat * V') j j).re
    set D0 := umegakiDoubleSum U V a b
    have hev_p : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p0 / 2 ≤ p_ε ε :=
      hp_tendsto.eventually (le_mem_nhds (show p0 / 2 < p0 by linarith))
    have hev_rhs : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∑ i : Fin d₁, ∑ j : Fin d₁, ‖(Uᴴ * V) i j‖ ^ 2 *
          (((1 - ε) * a i + ε / d₁) * (Real.log ((1 - ε) * a i + ε / d₁) - Real.log ((1 - ε) * b j + ε / d₁))) ≤
        D0 + 1 :=
      hrhs_tendsto.eventually (ge_mem_nhds (show D0 < D0 + 1 by linarith))
    have hev_Ioc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε h1 h2
      exact ⟨h1, h2.le⟩
    set B_cut : ℝ := Real.exp (Real.log (p0 / 2) - (2 / p0) * (D0 + 3))
    have hB_pos_cut : 0 < B_cut := Real.exp_pos _
    have hev_q : ∀ᶠ ε in 𝓝[>] (0 : ℝ), q_ε ε < B_cut :=
      hq_tendsto.eventually (gt_mem_nhds hB_pos_cut)
    have hcomb := (hev_p.and hev_rhs).and (hev_Ioc.and hev_q)
    rcases hcomb.exists with ⟨ε, ⟨hp_ge, hrhs_le⟩, ⟨⟨hε0, hε1⟩, hq_lt⟩⟩
    have hlb := hblow_le ε hε0 hε1
    rw [hrhs_eq ε hε0 hε1] at hlb
    have hlog_p : Real.log (p0 / 2) ≤ Real.log (p_ε ε) := Real.log_le_log (by linarith) hp_ge
    have hlog_q : Real.log (q_ε ε) < Real.log B_cut := Real.log_lt_log (hq_bounds ε hε0 hε1).1 hq_lt
    rw [Real.log_exp] at hlog_q
    have hdiff_gt : (2 / p0) * (D0 + 3) < Real.log (p_ε ε) - Real.log (q_ε ε) := by linarith
    have hmul_gt : D0 + 3 ≤ p_ε ε * (Real.log (p_ε ε) - Real.log (q_ε ε)) := by
      have h1 : (p0 / 2) * ((2 / p0) * (D0 + 3)) = D0 + 3 := by field_simp [hp0_pos.ne']
      have h2 : (p0 / 2) * ((2 / p0) * (D0 + 3)) ≤ p_ε ε * (Real.log (p_ε ε) - Real.log (q_ε ε)) := by
        have hpos_diff : 0 < Real.log (p_ε ε) - Real.log (q_ε ε) := by
          have hD0_nn : 0 ≤ D0 := umegakiDoubleSum_nonneg ρ σ ha hb
            (hermEigUnitary_mul_self hρH) (hermEigUnitary_self_mul hρH)
            (hermEigUnitary_mul_self hσH) (hermEigUnitary_self_mul hσH)
            (hermEig_spectral hρH) (hermEig_spectral hσH) hsub
          have : 0 < (2 / p0) * (D0 + 3) := mul_pos (div_pos two_pos hp0_pos) (by linarith)
          linarith
        exact mul_le_mul hp_ge hdiff_gt.le (by nlinarith) (by linarith)
      linarith
    linarith
  -- Step B: With `KernelSub ρ'.mat σ'.mat`, prove `umegakiDoubleSum U' V' a' b' ≤ umegakiDoubleSum U V a b`!
  unfold umegakiD
  have hker'_raw : KernelSub (applyDensity Φ ρ).mat (applyDensity Φ σ).mat := hker'
  simp only [hker, hker'_raw, ↓reduceIte]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub' : SpectralSuppSub U' V' a' b' :=
    (spectralSuppSub_iff_kernelSub ha' hb'
      (hermEigUnitary_mul_self hρ'H) (hermEigUnitary_self_mul hρ'H)
      (hermEigUnitary_mul_self hσ'H) (hermEigUnitary_self_mul hσ'H)
      (hermEig_spectral hρ'H) (hermEig_spectral hσ'H)).mpr hker'
  -- Step B1: For any `η > 0`, show `(∑ k, a' k * log (a' k)) - (ρ'.mat * matLog (σ' + η I)).trace.re ≤ D0`.
  have hη_bound : ∀ (η : ℝ) (hη : 0 < η),
      (∑ k : Fin d₂, a' k * Real.log (a' k)) -
        (ρ'.mat * matLog (σ'.mat + (η : ℂ) • 1)
          (by rw [add_comm]; exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hη)).add_posSemidef σ'.posSemidef)).trace.re ≤
      umegakiDoubleSum U V a b := by
    intro η hη
    let σ'_η := σ'.mat + (η : ℂ) • 1
    have hσ'_η_pos : σ'_η.PosDef := by
      dsimp [σ'_η]; rw [add_comm]
      exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hη)).add_posSemidef σ'.posSemidef
    -- Pinching channel in `U'` basis
    let P := pinchingChannel U' (hermEigUnitary_mul_self hρ'H) (hermEigUnitary_self_mul hρ'H)
    let d_ε : ℝ → Fin d₂ → ℝ := fun ε k => ((U'ᴴ * A_ε ε * U') k k).re
    -- For `ε ∈ (0, 1]` with `‖(B_ε ε - σ'.mat) r c‖ ≤ η / d₂`, we have `(σ'_η - B_ε ε).PosSemidef`.
    have hev_loewner : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < ε ∧ ε ≤ 1 ∧ (σ'_η - B_ε ε).PosSemidef := by
      have hev_ent : ∀ r c : Fin d₂, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖B_ε ε r c - σ'.mat r c‖ ≤ η / d₂ := fun r c => by
        have hsub_t : Tendsto (fun ε => ‖B_ε ε r c - σ'.mat r c‖) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((hB_cont r c).sub (tendsto_const_nhds (x := σ'.mat r c))).norm
        exact hsub_t.eventually (ge_mem_nhds (div_pos hη hd₂_pos))
      have hev_all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r c : Fin d₂, ‖B_ε ε r c - σ'.mat r c‖ ≤ η / d₂ := by
        rw [eventually_all]
        intro r; rw [eventually_all]; exact fun c => hev_ent r c
      have hev_Ioc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε h1 h2
        exact ⟨h1, h2.le⟩
      filter_upwards [hev_Ioc, hev_all] with ε ⟨hε0, hε1⟩ hnorm
      refine ⟨hε0, hε1, ?_⟩
      have hmat : σ'_η - B_ε ε = (η : ℂ) • (1 : Matrix (Fin d₂) (Fin d₂) ℂ) - (B_ε ε - σ'.mat) := by
        dsimp only [σ'_η]; abel
      rw [hmat]
      exact posSemidef_of_entry_norm_le hd₂ hη
        ((hB_pos ε hε0 hε1).isHermitian.sub hσ'H) hnorm
    -- Pinching lower bound + Loewner bound on `A_ε, B_ε`:
    have htr_A : ∀ ε, (A_ε ε).trace = 1 := fun ε => by
      dsimp only [A_ε]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, applyMat_trace Φ, hρ_tr ε,
        Matrix.trace_one, Fintype.card_fin]
      simp only [smul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_sub, Complex.ofReal_one]
      field_simp [Nat.cast_ne_zero.mpr hd₂.ne']; ring
    have hev_ineq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∑ k : Fin d₂, d_ε ε k * Real.log (d_ε ε k)) - (A_ε ε * matLog σ'_η hσ'_η_pos).trace.re ≤
        ∑ i : Fin d₁, ∑ j : Fin d₁, ‖(Uᴴ * V) i j‖ ^ 2 *
          (((1 - ε) * a i + ε / d₁) * (Real.log ((1 - ε) * a i + ε / d₁) - Real.log ((1 - ε) * b j + ε / d₁))) := by
      filter_upwards [hev_loewner] with ε ⟨hε0, hε1, hloew⟩
      rw [← hrhs_eq ε hε0 hε1]
      -- 1. Loewner bound: `(A_ε * matLog B_ε).trace.re ≤ (A_ε * matLog σ'_η).trace.re`
      have hlog_mono := matLog_loewner_mono (hB_pos ε hε0 hε1) hσ'_η_pos hloew
      have htr_log_le : (A_ε ε * matLog (B_ε ε) (hB_pos ε hε0 hε1)).trace.re ≤
          (A_ε ε * matLog σ'_η hσ'_η_pos).trace.re := by
        have hnn := trace_mul_posSemidef_re_nonneg (hA_pos ε hε0 hε1).posSemidef hlog_mono
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
        linarith
      -- 2. Pinching bound via `umegakiPosDef_dpi P` on `(A_ε ε, (1 / d₂) • 1)`:
      let I_d : Matrix (Fin d₂) (Fin d₂) ℂ := ((1 / (d₂ : ℝ) : ℝ) : ℂ) • 1
      have hId_pos : I_d.PosDef := Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by positivity))
      have hId_tr : I_d.trace = 1 := by
        dsimp only [I_d]
        rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
        field_simp [Nat.cast_ne_zero.mpr hd₂.ne']
      have hP_Id : P.applyMat I_d = I_d := by
        rw [pinchingChannel_applyMat]
        have h1 : U'ᴴ * I_d * U' = I_d := by
          dsimp only [I_d]; rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            hermEigUnitary_mul_self]
        rw [h1]
        have hdiag : Matrix.diagonal (fun k : Fin d₂ => I_d k k) = I_d := by
          ext r c; dsimp only [I_d]
          by_cases hrc : r = c
          · subst hrc; simp
          · simp [Matrix.diagonal_apply_ne _ hrc, Matrix.one_apply_ne hrc]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hermEigUnitary_self_mul]
      have hA_conj_pos : (U'ᴴ * A_ε ε * U').PosDef :=
        posDef_unitary_conj (hermEigUnitary_mul_self hρ'H) (hA_pos ε hε0 hε1)
      have hd_pos : ∀ k : Fin d₂, 0 < d_ε ε k := fun k => by
        have hk := (Matrix.posDef_iff_dotProduct_mulVec.mp hA_conj_pos).2 (x := Pi.single k (1 : ℂ))
          (by intro h; have := congrFun h k; simp at this)
        have heq : star (Pi.single k (1 : ℂ)) ⬝ᵥ (U'ᴴ * A_ε ε * U').mulVec (Pi.single k (1 : ℂ)) =
            (U'ᴴ * A_ε ε * U') k k := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [heq] at hk
        exact (Complex.lt_def.mp hk).1
      have hd_real : ∀ k : Fin d₂, (U'ᴴ * A_ε ε * U') k k = (d_ε ε k : ℂ) := fun k => by
        have hH := hA_conj_pos.isHermitian
        have := congrFun (congrFun hH.eq k) k
        simp only [Matrix.conjTranspose_apply] at this
        exact Complex.ext rfl (by
          have := congrArg Complex.im this; simp only [Complex.star_def, Complex.conj_im] at this
          simp only [Complex.ofReal_im]; linarith)
      have hPA_sp : P.applyMat (A_ε ε) = U' * Matrix.diagonal (fun k => (d_ε ε k : ℂ)) * U'ᴴ := by
        rw [pinchingChannel_applyMat]
        congr 3; ext k; exact hd_real k
      have hPA_pos : (P.applyMat (A_ε ε)).PosDef := by
        rw [hPA_sp]
        have h1 := posDef_unitary_conj (U := U'ᴴ)
          (by rw [Matrix.conjTranspose_conjTranspose]; exact hermEigUnitary_self_mul hρ'H)
          (Matrix.PosDef.diagonal fun k => Complex.zero_lt_real.mpr (hd_pos k))
        simpa [Matrix.conjTranspose_conjTranspose] using h1
      have hdpi_P := umegakiPosDef_dpi P (hA_pos ε hε0 hε1) hId_pos ((htr_A ε).trans hId_tr.symm)
        hPA_pos (by rw [hP_Id]; exact hId_pos)
      have hlog_Id : matLog I_d hId_pos = ((Real.log (1 / (d₂ : ℝ)) : ℝ) : ℂ) • 1 := by
        have hId_sp : I_d = 1 * Matrix.diagonal (fun _ : Fin d₂ => ((1 / (d₂ : ℝ) : ℝ) : ℂ)) * 1ᴴ := by
          ext r c; dsimp only [I_d]; by_cases hrc : r = c <;> simp [hrc]
        have h1l : (1 : Matrix (Fin d₂) (Fin d₂) ℂ)ᴴ * 1 = 1 := by simp
        have h1r : (1 : Matrix (Fin d₂) (Fin d₂) ℂ) * 1ᴴ = 1 := by simp
        unfold matLog
        rw [unitary_diag_fun_eq (hermEigUnitary_mul_self hId_pos.isHermitian)
          (hermEigUnitary_self_mul hId_pos.isHermitian) h1l h1r
          ((hermEig_spectral hId_pos.isHermitian).symm.trans hId_sp) (fun x => (Real.log x : ℂ))]
        ext r c; by_cases hrc : r = c <;> simp [hrc]
      have hlog_PA : matLog (P.applyMat (A_ε ε)) hPA_pos =
          U' * Matrix.diagonal (fun k => (Real.log (d_ε ε k) : ℂ)) * U'ᴴ := by
        unfold matLog
        exact unitary_diag_fun_eq (hermEigUnitary_mul_self hPA_pos.isHermitian)
          (hermEigUnitary_self_mul hPA_pos.isHermitian)
          (hermEigUnitary_mul_self hρ'H) (hermEigUnitary_self_mul hρ'H)
          ((hermEig_spectral hPA_pos.isHermitian).symm.trans hPA_sp) (fun x => (Real.log x : ℂ))
      have hP_lhs : umegakiPosDef (P.applyMat (A_ε ε)) (P.applyMat I_d) hPA_pos (by rw [hP_Id]; exact hId_pos) =
          (∑ k : Fin d₂, d_ε ε k * Real.log (d_ε ε k)) - Real.log (1 / (d₂ : ℝ)) := by
        unfold umegakiPosDef
        have hlogPId : matLog (P.applyMat I_d) (by rw [hP_Id]; exact hId_pos) =
            ((Real.log (1 / (d₂ : ℝ)) : ℝ) : ℂ) • 1 := by
          have : matLog (P.applyMat I_d) (by rw [hP_Id]; exact hId_pos) = matLog I_d hId_pos := by
            congr 1
          rw [this, hlog_Id]
        rw [hlog_PA, hlogPId, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
        congr 1
        · rw [hPA_sp]
          have hmul : U' * Matrix.diagonal (fun k => (d_ε ε k : ℂ)) * U'ᴴ *
              (U' * Matrix.diagonal (fun k => (Real.log (d_ε ε k) : ℂ)) * U'ᴴ) =
              U' * Matrix.diagonal (fun k => ((d_ε ε k * Real.log (d_ε ε k) : ℝ) : ℂ)) * U'ᴴ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U'ᴴ U', hermEigUnitary_mul_self, Matrix.one_mul,
              ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
            congr 3; ext k; rw [Complex.ofReal_mul]
          rw [hmul, Matrix.trace_mul_cycle, hermEigUnitary_mul_self, Matrix.one_mul,
            Matrix.trace_diagonal, Complex.re_sum]
          simp
        · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, applyMat_trace P, htr_A ε,
            smul_eq_mul, mul_one, Complex.ofReal_re]
      have hP_rhs : umegakiPosDef (A_ε ε) I_d (hA_pos ε hε0 hε1) hId_pos =
          (A_ε ε * matLog (A_ε ε) (hA_pos ε hε0 hε1)).trace.re - Real.log (1 / (d₂ : ℝ)) := by
        unfold umegakiPosDef
        rw [hlog_Id, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, htr_A ε, smul_eq_mul, mul_one, Complex.ofReal_re]
      have hpinch_le : ∑ k : Fin d₂, d_ε ε k * Real.log (d_ε ε k) ≤
          (A_ε ε * matLog (A_ε ε) (hA_pos ε hε0 hε1)).trace.re := by
        rw [hP_lhs, hP_rhs] at hdpi_P; linarith
      have hdpi_step : (A_ε ε * matLog (A_ε ε) (hA_pos ε hε0 hε1)).trace.re -
          (A_ε ε * matLog (B_ε ε) (hB_pos ε hε0 hε1)).trace.re ≤
          umegakiPosDef (ρ_ε ε) (σ_ε ε) (hρ_pos ε hε0 hε1) (hσ_pos ε hε0 hε1) := by
        have h := hdpi_ε ε hε0 hε1
        conv_lhs at h => unfold umegakiPosDef
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
        exact h
      linarith
    -- Take `ε ↓ 0` in `hev_ineq`!
    have hlhs_tendsto : Tendsto
        (fun ε => (∑ k : Fin d₂, d_ε ε k * Real.log (d_ε ε k)) - (A_ε ε * matLog σ'_η hσ'_η_pos).trace.re)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∑ k : Fin d₂, a' k * Real.log (a' k)) - (ρ'.mat * matLog σ'_η hσ'_η_pos).trace.re)) := by
      refine Tendsto.sub ?_ ?_
      · refine tendsto_finset_sum' Finset.univ fun k _ => ?_
        have hdk : Tendsto (fun ε => d_ε ε k) (𝓝[>] 0) (𝓝 (a' k)) := by
          have ha'k : ((U'ᴴ * ρ'.mat * U') k k).re = a' k := by
            rw [hermEig_spectral hρ'H]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U'ᴴ U', hermEigUnitary_mul_self, Matrix.one_mul,
              Matrix.mul_one, Matrix.diagonal_apply_eq, Complex.ofReal_re]
          rw [← ha'k]
          refine Complex.continuous_re.continuousAt.tendsto.comp ?_
          dsimp only [Matrix.mul_apply]
          refine tendsto_finset_sum' Finset.univ fun r _ => (tendsto_finset_sum' Finset.univ fun c _ =>
            (hA_cont c r).const_mul _).mul_const _
        exact (Real.continuous_mul_log.continuousAt.tendsto).comp hdk
      · refine Complex.continuous_re.continuousAt.tendsto.comp ?_
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact tendsto_finset_sum' Finset.univ fun r _ => tendsto_finset_sum' Finset.univ fun c _ =>
          (hA_cont r c).mul_const _
    exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto hev_ineq
  -- Step B2: Now take `η ↓ 0` in `hη_bound`!
  have hη_eq : ∀ η : ℝ, (hη : 0 < η) →
      (∑ k : Fin d₂, a' k * Real.log (a' k)) -
        (ρ'.mat * matLog (σ'.mat + (η : ℂ) • 1)
          (by rw [add_comm]; exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hη)).add_posSemidef σ'.posSemidef)).trace.re =
      ∑ i : Fin d₂, ∑ j : Fin d₂, ‖(U'ᴴ * V') i j‖ ^ 2 *
        (if 0 < a' i then a' i * (Real.log (a' i) - Real.log (b' j + η)) else 0) := by
    intro η hη
    let σ'_η := σ'.mat + (η : ℂ) • 1
    have hσ'_η_pos : σ'_η.PosDef := by
      dsimp [σ'_η]; rw [add_comm]
      exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hη)).add_posSemidef σ'.posSemidef
    have hσ'_η_sp : σ'_η = V' * Matrix.diagonal (fun j => ((b' j + η : ℝ) : ℂ)) * V'ᴴ := by
      dsimp only [σ'_η]
      have h1V : (η : ℂ) • (1 : Matrix (Fin d₂) (Fin d₂) ℂ) =
          V' * Matrix.diagonal (fun _ : Fin d₂ => (η : ℂ)) * V'ᴴ := by
        have hd : Matrix.diagonal (fun _ : Fin d₂ => (η : ℂ)) =
            (η : ℂ) • (1 : Matrix (Fin d₂) (Fin d₂) ℂ) := by
          ext r c; by_cases hrc : r = c <;> simp [hrc]
        rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hermEigUnitary_self_mul]
      conv_lhs => rw [hermEig_spectral hσ'H]
      rw [h1V, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      congr 2; ext r c; by_cases hrc : r = c <;> simp [hrc, Complex.ofReal_add, b']
    have hlog_η : matLog σ'_η hσ'_η_pos =
        V' * Matrix.diagonal (fun j => (Real.log (b' j + η) : ℂ)) * V'ᴴ := by
      unfold matLog
      exact unitary_diag_fun_eq (hermEigUnitary_mul_self hσ'_η_pos.isHermitian)
        (hermEigUnitary_self_mul hσ'_η_pos.isHermitian)
        (hermEigUnitary_mul_self hσ'H) (hermEigUnitary_self_mul hσ'H)
        ((hermEig_spectral hσ'_η_pos.isHermitian).symm.trans hσ'_η_sp) (fun x => (Real.log x : ℂ))
    have hds := umegakiDoubleSum_eq_trace_nonneg (ρ := ρ'.mat) (σ := σ'_η)
      (a := a') (b := fun j => b' j + η) ha' (fun j => by linarith [hb' j])
      (hermEigUnitary_mul_self hρ'H) (hermEigUnitary_self_mul hρ'H)
      (hermEigUnitary_mul_self hσ'H) (hermEigUnitary_self_mul hσ'H)
      (hermEig_spectral hρ'H)
    unfold umegakiDoubleSum at hds
    rw [hds, Matrix.trace_sub, Complex.sub_re, hlog_η]
    congr 1
    have hmul : ρ'.mat *
        (U' * Matrix.diagonal (fun i => (Real.log (a' i) : ℂ)) * U'ᴴ) =
        U' * Matrix.diagonal (fun i => ((a' i * Real.log (a' i) : ℝ) : ℂ)) * U'ᴴ := by
      conv_lhs => rw [hermEig_spectral hρ'H]
      simp only [Matrix.mul_assoc, U', a']
      rw [← Matrix.mul_assoc U'ᴴ U', hermEigUnitary_mul_self, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 3; ext i; rw [Complex.ofReal_mul]
    rw [hmul, Matrix.trace_mul_cycle, hermEigUnitary_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    simp
  have hη_tendsto : Tendsto
      (fun η : ℝ => ∑ i : Fin d₂, ∑ j : Fin d₂, ‖(U'ᴴ * V') i j‖ ^ 2 *
        (if 0 < a' i then a' i * (Real.log (a' i) - Real.log (b' j + η)) else 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (umegakiDoubleSum U' V' a' b')) := by
    unfold umegakiDoubleSum
    refine tendsto_finset_sum' Finset.univ fun i _ => tendsto_finset_sum' Finset.univ fun j _ => ?_
    by_cases hW : 0 < ‖(U'ᴴ * V') i j‖ ^ 2
    · refine Tendsto.const_mul _ ?_
      by_cases hai : 0 < a' i
      · have hbj : 0 < b' j := hsub' i j hai hW
        simp only [hai, ↓reduceIte]
        have hadd : Tendsto (fun η : ℝ => b' j + η) (𝓝[>] 0) (𝓝 (b' j)) := by
          have hc : Continuous (fun η : ℝ => b' j + η) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (hadd.log hbj.ne'))
      · simp only [hai, ↓reduceIte]; exact tendsto_const_nhds
    · have hW0 : ‖(U'ᴴ * V') i j‖ ^ 2 = 0 := le_antisymm (not_lt.mp hW) (sq_nonneg _)
      simp only [hW0, zero_mul]; exact tendsto_const_nhds
  refine le_of_tendsto hη_tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [← hη_eq η hη]
  exact hη_bound η hη

/-- **Partial-trace DPI (`umegakiD_partialTraceB_dpi`):** direct corollary of `umegakiD_dpi`. -/
theorem umegakiD_partialTraceB_dpi {d₁ d₂ : ℕ} (ρ σ : DensityMatrix (d₁ * d₂))
    (ρA σA : DensityMatrix d₁)
    (hρA : ρA.mat = partialTraceB (dA := d₁) (dB := d₂) ρ.mat)
    (hσA : σA.mat = partialTraceB (dA := d₁) (dB := d₂) σ.mat) :
    umegakiD ρA σA ≤ umegakiD ρ σ := by
  have h1 : ρA = applyDensity (partialTraceBChannel d₁ d₂) ρ := by
    cases ρA; simp only [applyDensity, DensityMatrix.mk.injEq]
    exact hρA.trans (partialTraceBChannel_applyMat d₁ d₂ ρ.mat).symm
  have h2 : σA = applyDensity (partialTraceBChannel d₁ d₂) σ := by
    cases σA; simp only [applyDensity, DensityMatrix.mk.injEq]
    exact hσA.trans (partialTraceBChannel_applyMat d₁ d₂ σ.mat).symm
  rw [h1, h2]
  exact umegakiD_dpi (partialTraceBChannel d₁ d₂) ρ σ

/-- **Lieb's Joint Convexity (`umegakiD_joint_convex_pair`):**
direct corollary of `umegakiD_dpi` on `partialTraceA2Channel` + `umegakiD_block_diag_eq`. -/
theorem umegakiD_joint_convex_pair {d : ℕ} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (ρ₁ ρ₂ σ₁ σ₂ : DensityMatrix d) :
    umegakiD (mixDensity α h0 h1 ρ₁ ρ₂) (mixDensity α h0 h1 σ₁ σ₂) ≤
      ENNReal.ofReal α * umegakiD ρ₁ σ₁ + ENNReal.ofReal (1 - α) * umegakiD ρ₂ σ₂ := by
  let p : Fin 2 → ℝ := ![α, 1 - α]
  let ρs : Fin 2 → DensityMatrix d := ![ρ₁, ρ₂]
  let σs : Fin 2 → DensityMatrix d := ![σ₁, σ₂]
  have hcq_psd : ∀ (xs : Fin 2 → DensityMatrix d), (cqBlockMat p (fun b => (xs b).mat)).PosSemidef := fun xs => by
    have hU := blockDiagMat_one (k := 2) (d := d)
    have hpsd : (blockDiagMat (fun b : Fin 2 => (p b : ℂ) • (xs b).mat)).PosSemidef := by
      have hH : (blockDiagMat (fun b : Fin 2 => (p b : ℂ) • (xs b).mat)).IsHermitian := by
        change (blockDiagMat (fun b : Fin 2 => (p b : ℂ) • (xs b).mat))ᴴ = _
        rw [blockDiagMat_conjTranspose]
        congr 1; ext b i j
        simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (xs b).posSemidef.isHermitian.eq]
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hH, fun v => ?_⟩
      have hquad : star v ⬝ᵥ (blockDiagMat (fun b : Fin 2 => (p b : ℂ) • (xs b).mat)).mulVec v =
          ∑ b : Fin 2, (p b : ℂ) * (star (fun i => v (finProdFinEquiv (b, i))) ⬝ᵥ
            (xs b).mat.mulVec (fun i => v (finProdFinEquiv (b, i)))) := by
        simp only [dotProduct, Matrix.mulVec, blockDiagMat, Matrix.of_apply]
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single b]
        · simp only [Equiv.symm_apply_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
            Finset.mul_sum, Pi.star_apply]
          refine Finset.sum_congr rfl fun j _ => by ring
        · intro b' _ hb'; refine Finset.sum_eq_zero fun j _ => ?_; simp [hb'.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hquad]
      refine Finset.sum_nonneg fun b _ => ?_
      have hpb : 0 ≤ p b := by fin_cases b <;> [exact h0; exact sub_nonneg.mpr h1]
      exact mul_nonneg (Complex.zero_le_real.mpr hpb)
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (xs b).posSemidef).2 _)
    have heq : cqBlockMat p (fun b => (xs b).mat) = blockDiagMat (fun b : Fin 2 => (p b : ℂ) • (xs b).mat) := by
      ext r s; simp [cqBlockMat, blockDiagMat]
    rw [heq]; exact hpsd
  have hcq_tr : ∀ (xs : Fin 2 → DensityMatrix d), (cqBlockMat p (fun b => (xs b).mat)).trace = 1 := fun xs => by
    rw [Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    have htr_b : ∀ b : Fin 2, ∑ i : Fin d, cqBlockMat p (fun b => (xs b).mat)
        (finProdFinEquiv (b, i)) (finProdFinEquiv (b, i)) = (p b : ℂ) := fun b => by
      simp only [cqBlockMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte, ← Finset.mul_sum]
      have htr_x : ∑ i : Fin d, (xs b).mat i i = 1 := (xs b).trace_one
      rw [htr_x, mul_one]
    simp only [Matrix.diag_apply]
    rw [htr_b 0, htr_b 1]
    simp [p]
  let ωρ : DensityMatrix (2 * d) := ⟨cqBlockMat p (fun b => (ρs b).mat), hcq_psd ρs, hcq_tr ρs⟩
  let ωσ : DensityMatrix (2 * d) := ⟨cqBlockMat p (fun b => (σs b).mat), hcq_psd σs, hcq_tr σs⟩
  have hmixρ : mixDensity α h0 h1 ρ₁ ρ₂ = applyDensity (partialTraceA2Channel d) ωρ := by
    change DensityMatrix.mk _ _ _ = DensityMatrix.mk _ _ _
    simp only [DensityMatrix.mk.injEq]
    rw [partialTraceA2Channel_cqBlockMat]
    rfl
  have hmixσ : mixDensity α h0 h1 σ₁ σ₂ = applyDensity (partialTraceA2Channel d) ωσ := by
    change DensityMatrix.mk _ _ _ = DensityMatrix.mk _ _ _
    simp only [DensityMatrix.mk.injEq]
    rw [partialTraceA2Channel_cqBlockMat]
    rfl
  have hkl0 : klDivENN p p = 0 := by
    unfold klDivENN
    have hnot : ¬ ∃ b : Fin 2, 0 < p b ∧ p b ≤ 0 := by rintro ⟨b, h1', h2'⟩; linarith
    simp only [hnot, ↓reduceIte, ENNReal.ofReal_eq_zero]
    have : ∑ b : Fin 2, (if 0 < p b then p b * Real.log (p b / p b) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        by_cases hpb : 0 < p b
        · simp [hpb, div_self hpb.ne']
        · simp [hpb]
    linarith
  calc umegakiD (mixDensity α h0 h1 ρ₁ ρ₂) (mixDensity α h0 h1 σ₁ σ₂)
      = umegakiD (applyDensity (partialTraceA2Channel d) ωρ) (applyDensity (partialTraceA2Channel d) ωσ) := by
          rw [hmixρ, hmixσ]
    _ ≤ umegakiD ωρ ωσ := umegakiD_dpi (partialTraceA2Channel d) ωρ ωσ
    _ = klDivENN p p + ∑ b : Fin 2, ENNReal.ofReal (p b) * umegakiD (ρs b) (σs b) :=
          umegakiD_block_diag_eq p p ρs σs ωρ ωσ rfl rfl
    _ = ENNReal.ofReal α * umegakiD ρ₁ σ₁ + ENNReal.ofReal (1 - α) * umegakiD ρ₂ σ₂ := by
          rw [hkl0, zero_add, Fin.sum_univ_two]; rfl

/-- **Concrete Umegaki Relative Entropy (`umegakiRelEntropy : QuantumRelEntropy`):**
satisfies all six textbook axioms with zero custom Lean axioms! -/
def umegakiRelEntropy : QuantumRelEntropy where
  D := @umegakiD
  eq_zero_iff := @umegakiD_eq_zero_iff
  dpi := @umegakiD_dpi
  joint_convex_pair := @umegakiD_joint_convex_pair
  block_diag_eq := @umegakiD_block_diag_eq
  diag_eq_kl := @umegakiD_diag_eq_kl
  partialTraceB_dpi := @umegakiD_partialTraceB_dpi

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
