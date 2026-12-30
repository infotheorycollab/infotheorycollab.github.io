import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.ResolventCore

/-!
# Operator Monotonicity of Trace-Log, Near-Convexity, and Subadditivity of von Neumann Entropy

Builds directly on `ResolventCore.lean` to prove:
1. `tendsto_matEntropy_mix_id`: `S((1 - ε) ρ + ε (I/d)) → S(ρ)` as `ε → 0⁺` (same eigenvectors).
2. `trace_mul_matLog_mono`: for `0 < A ≤ B` and `P ≥ 0`, `Re Tr(P ln A) ≤ Re Tr(P ln B)`.
3. `vonNeumannEntropy_near_convex`: `S((1 - ε) ρ₀ + ε ρ₁) ≤ (1 - ε) S(ρ₀) + ε S(ρ₁) + H₂(ε)`.
4. `vonNeumannEntropy_subadditive`: `S(ω) ≤ S(ω_A) + S(ω_B)` (`0 ≤ I(A:B)_ω`) for all bipartite `ω`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.QubitHolevoStability

noncomputable section

/-! ### Continuity of `negPLogP` and `matEntropy` along Depolarizing Perturbations -/

lemma continuousOn_negPLogP : ContinuousOn negPLogP (Set.Ici (0 : ℝ)) := by
  intro x hx
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have heq : ∀ y : ℝ, y ∈ Set.Ici (0 : ℝ) → negPLogP y = -(y * Real.log y) / Real.log 2 := by
    intro y hy
    unfold negPLogP log2
    by_cases h0 : y ≤ 0
    · have hy0 : y = 0 := le_antisymm h0 hy
      subst hy0; simp
    · rw [if_neg h0]; ring
  have hcont : Continuous (fun y : ℝ => -(y * Real.log y) / Real.log 2) :=
    (Real.continuous_mul_log.neg).div_const (Real.log 2)
  exact (hcont.continuousOn x hx).congr heq (heq x hx)

lemma matEntropy_eq_sum_of_unitary_diag {d : ℕ} {M U : Matrix (Fin d) (Fin d) ℂ}
    (hUl : Uᴴ * U = 1) (_hUr : U * Uᴴ = 1)
    (μ : Fin d → ℝ) (hdiag : M = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ) :
    matEntropy M = ∑ i : Fin d, negPLogP (μ i) := by
  rw [hdiag, matEntropy_unitary_conj U hUl _, matEntropy_diag_real μ]

/-- Mixing a density matrix with the maximally mixed state preserves its eigenbasis. -/
def mixWithMaxMixed {d : ℕ} (hd : 0 < d) (ρ : DensityMatrix d) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : DensityMatrix d where
  mat := ((1 - ε : ℝ) : ℂ) • ρ.mat + ((ε / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  posSemidef := by
    have h1 : (((1 - ε : ℝ) : ℂ) • ρ.mat).PosSemidef :=
      ρ.posSemidef.smul (Complex.zero_le_real.mpr (by linarith))
    have h2 : (((ε / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (div_nonneg hε0 (Nat.cast_nonneg d)))
    exact h1.add h2
  trace_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_one, Matrix.trace_one,
      smul_eq_mul, smul_eq_mul, mul_one, Fintype.card_fin]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
    push_cast
    field_simp [hd_ne]
    ring

lemma mixWithMaxMixed_posDef {d : ℕ} (hd : 0 < d) (ρ : DensityMatrix d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (mixWithMaxMixed hd ρ ε (le_of_lt hε0) hε1).mat.PosDef := by
  have h1 : (((1 - ε : ℝ) : ℂ) • ρ.mat).PosSemidef :=
    ρ.posSemidef.smul (Complex.zero_le_real.mpr (by linarith))
  have h2 : (((ε / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
    posDef_smul_real Matrix.PosDef.one (div_pos hε0 (Nat.cast_pos.mpr hd))
  exact h2.posSemidef_add h1

lemma matEntropy_mixWithMaxMixed {d : ℕ} (hd : 0 < d) (ρ : DensityMatrix d) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    vonNeumannEntropy (mixWithMaxMixed hd ρ ε hε0 hε1) =
      ∑ i : Fin d, negPLogP ((1 - ε) * ρ.posSemidef.isHermitian.eigenvalues i + ε / d) := by
  rw [← matEntropy_eq_vonNeumannEntropy]
  let U := eigenUnitary ρ.posSemidef.isHermitian
  have hUl : Uᴴ * U = 1 := eigenUnitary_conjTranspose_mul ρ.posSemidef.isHermitian
  have hUr : U * Uᴴ = 1 := eigenUnitary_mul_conjTranspose ρ.posSemidef.isHermitian
  have hspec := eigenUnitary_spectral ρ.posSemidef.isHermitian
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = U * 1 * Uᴴ := by rw [Matrix.mul_one, hUr]
  have hdiag : (mixWithMaxMixed hd ρ ε hε0 hε1).mat =
      U * Matrix.diagonal (fun i => (((1 - ε) * ρ.posSemidef.isHermitian.eigenvalues i + ε / d : ℝ) : ℂ)) * Uᴴ := by
    simp only [mixWithMaxMixed]
    conv_lhs => rw [hspec, h1]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.add_mul, ← Matrix.mul_add]
    apply congrArg (· * Uᴴ); apply congrArg (U * ·)
    ext i j; by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_add, Complex.ofReal_mul]
    · simp [hij]
  exact matEntropy_eq_sum_of_unitary_diag hUl hUr _ hdiag

lemma tendsto_matEntropy_mix_id {d : ℕ} (hd : 0 < d) (ρ : DensityMatrix d) :
    Tendsto (fun ε : ℝ =>
      matEntropy (((1 - ε : ℝ) : ℂ) • ρ.mat + ((ε / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (vonNeumannEntropy ρ)) := by
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      matEntropy (((1 - ε : ℝ) : ℂ) • ρ.mat + ((ε / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ∑ i : Fin d, negPLogP ((1 - ε) * ρ.posSemidef.isHermitian.eigenvalues i + ε / d) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with ε hε
    have h := matEntropy_mixWithMaxMixed hd ρ (le_of_lt hε.1) (le_of_lt hε.2)
    rw [← matEntropy_eq_vonNeumannEntropy] at h
    exact h
  refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
  have hS : vonNeumannEntropy ρ = ∑ i : Fin d, negPLogP (ρ.posSemidef.isHermitian.eigenvalues i) := by
    rw [← matEntropy_eq_vonNeumannEntropy]
    unfold matEntropy
    rw [dif_pos ρ.posSemidef.isHermitian]
  rw [hS]
  have hsum : ∀ (s : Finset (Fin d)),
      Tendsto (fun ε : ℝ => ∑ i ∈ s, negPLogP ((1 - ε) * ρ.posSemidef.isHermitian.eigenvalues i + ε / d))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ i ∈ s, negPLogP (ρ.posSemidef.isHermitian.eigenvalues i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine Tendsto.add ?_ ih
      have hμ_nn : 0 ≤ ρ.posSemidef.isHermitian.eigenvalues a := ρ.posSemidef.eigenvalues_nonneg a
      have hlin : Tendsto (fun ε : ℝ => (1 - ε) * ρ.posSemidef.isHermitian.eigenvalues a + ε / d)
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin (ρ.posSemidef.isHermitian.eigenvalues a) (Set.Ici 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          have h1 : Tendsto (fun ε : ℝ => (1 - ε) * ρ.posSemidef.isHermitian.eigenvalues a + ε / d)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - 0) * ρ.posSemidef.isHermitian.eigenvalues a + 0 / d)) :=
            ((tendsto_const_nhds.sub h0).mul tendsto_const_nhds).add (h0.div_const _)
          simpa using h1
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
          exact add_nonneg (mul_nonneg (by linarith [hε.2]) hμ_nn) (div_nonneg (le_of_lt hε.1) (Nat.cast_nonneg d))
      exact ((continuousOn_negPLogP _ hμ_nn).tendsto).comp hlin
  exact hsum Finset.univ

/-! ### Operator Monotonicity of `Re Tr(P ln Z)` and Near-Convexity of Entropy -/

lemma posSemidef_trace_mul_nonneg {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  let U := eigenUnitary hP.isHermitian
  have hUl : Uᴴ * U = 1 := eigenUnitary_conjTranspose_mul hP.isHermitian
  have hspec := eigenUnitary_spectral hP.isHermitian
  have htr : (P * Q).trace = (Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ)) * (Uᴴ * Q * U)).trace := by
    calc (P * Q).trace
        = (U * Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ)) * Uᴴ * Q).trace :=
          congrArg (fun M => (M * Q).trace) hspec
      _ = (Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ)) * (Uᴴ * Q * U)).trace := by
          rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
  rw [htr]
  let R := Uᴴ * Q * U
  have hdiag_re : (Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ)) * R).trace.re =
      ∑ i : Fin d, hP.isHermitian.eigenvalues i * (R i i).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdiag_re]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hP.eigenvalues_nonneg i) ?_
  have hQ' : R.PosSemidef := hQ.conjTranspose_mul_mul_same U
  have hqii := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ').2 (Pi.single i (1 : ℂ))
  have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ R.mulVec (Pi.single i (1 : ℂ)) = R i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [heq] at hqii
  exact (Complex.le_def.mp hqii).1

/-- Operator monotonicity of trace-log: `0 < A ≤ B` and `P ≥ 0` implies `Re Tr(P ln A) ≤ Re Tr(P ln B)`. -/
lemma trace_mul_matLog_mono {d : ℕ} {A B P : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) (hP : P.PosSemidef) :
    (P * matLog hA).trace.re ≤ (P * matLog hB).trace.re := by
  have htA := tendsto_log_approx hA P
  have htB := tendsto_log_approx hB P
  refine le_of_tendsto_of_tendsto htA htB ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hcont : ∀ {Z : Matrix (Fin d) (Fin d) ℂ}, Z.PosDef →
      IntervalIntegrable (fun u : ℝ => (P * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (Z + (u : ℂ) • 1)⁻¹)).trace.re) volume 0 R := by
    intro Z hZ
    have h1 : ContinuousOn (fun u : ℝ => (((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) (Set.Icc 0 R) := by
      have hsc : ContinuousOn (fun u : ℝ => (((1 + u : ℝ)⁻¹ : ℝ) : ℂ)) (Set.Icc 0 R) := by
        have h1 : ContinuousOn (fun u : ℝ => (1 : ℝ) + u) (Set.Icc 0 R) :=
          continuousOn_const.add continuousOn_id
        exact Complex.continuous_ofReal.comp_continuousOn
          (h1.inv₀ fun u hu => ne_of_gt (by linarith [hu.1]))
      exact hsc.smul continuousOn_const
    have h2 := continuousOn_resolvent_u hZ R hR
    have hmul : ContinuousOn (fun u : ℝ => P * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • 1 - (Z + (u : ℂ) • 1)⁻¹)) (Set.Icc 0 R) :=
      continuousOn_const.mul (h1.sub h2)
    have htr : ContinuousOn (fun u : ℝ => (P * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • 1 - (Z + (u : ℂ) • 1)⁻¹)).trace.re) (Set.Icc 0 R) := by
      refine Complex.continuous_re.comp_continuousOn ?_
      simp only [Matrix.trace, Matrix.diag]
      have hsum : ∀ s : Finset (Fin d), ContinuousOn (fun u : ℝ => ∑ i ∈ s,
          (P * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • 1 - (Z + (u : ℂ) • 1)⁻¹)) i i) (Set.Icc 0 R) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((continuous_apply a).comp_continuousOn ((continuous_apply a).comp_continuousOn hmul)).add ih
      exact hsum Finset.univ
    exact htr.intervalIntegrable_of_Icc hR
  refine intervalIntegral.integral_mono_on hR (hcont hA) (hcont hB) fun u hu => ?_
  have hAu := posDef_add_smul_one hA hu.1
  have hBu := posDef_add_smul_one hB hu.1
  have hsub : (B + (u : ℂ) • 1) - (A + (u : ℂ) • 1) = B - A := by abel
  have hinv := posDef_inv_anti hAu hBu (by rw [hsub]; exact hAB)
  have hdiff : (P * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • 1 - (B + (u : ℂ) • 1)⁻¹)).trace.re -
      (P * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • 1 - (A + (u : ℂ) • 1)⁻¹)).trace.re =
      (P * ((A + (u : ℂ) • 1)⁻¹ - (B + (u : ℂ) • 1)⁻¹)).trace.re := by
    have hmat : P * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • 1 - (B + (u : ℂ) • 1)⁻¹) -
        P * ((((1 + u : ℝ)⁻¹ : ℝ) : ℂ) • 1 - (A + (u : ℂ) • 1)⁻¹) =
        P * ((A + (u : ℂ) • 1)⁻¹ - (B + (u : ℂ) • 1)⁻¹) := by
      rw [← Matrix.mul_sub]; congr 1; abel
    rw [← Complex.sub_re, ← Matrix.trace_sub, hmat]
  have hnn := posSemidef_trace_mul_nonneg hP hinv
  linarith

/-- Binary mixture of two density matrices. -/
def mixDensity {d : ℕ} (ρ₀ ρ₁ : DensityMatrix d) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    DensityMatrix d where
  mat := ((1 - ε : ℝ) : ℂ) • ρ₀.mat + (ε : ℂ) • ρ₁.mat
  posSemidef :=
    (ρ₀.posSemidef.smul (Complex.zero_le_real.mpr (by linarith))).add
      (ρ₁.posSemidef.smul (Complex.zero_le_real.mpr hε0))
  trace_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ₀.trace_one, ρ₁.trace_one,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add]
    norm_num

/-- **Near-convexity of von Neumann entropy**:
`S((1 - ε) ρ₀ + ε ρ₁) ≤ (1 - ε) S(ρ₀) + ε S(ρ₁) + H₂(ε)`. -/
theorem vonNeumannEntropy_near_convex {d : ℕ} (ρ₀ ρ₁ : DensityMatrix d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    vonNeumannEntropy (mixDensity ρ₀ ρ₁ ε (le_of_lt hε0) (le_of_lt hε1)) ≤
      (1 - ε) * vonNeumannEntropy ρ₀ + ε * vonNeumannEntropy ρ₁ + binaryEntropy ε := by
  by_cases hd0 : d = 0
  · subst hd0
    have htr := ρ₀.trace_one
    simp [Matrix.trace] at htr
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  let ρm := mixDensity ρ₀ ρ₁ ε (le_of_lt hε0) (le_of_lt hε1)
  have hstep : ∀ (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1),
      vonNeumannEntropy (mixWithMaxMixed hd ρm δ (le_of_lt hδ0) (le_of_lt hδ1)) ≤
        (1 - ε) * vonNeumannEntropy (mixWithMaxMixed hd ρ₀ δ (le_of_lt hδ0) (le_of_lt hδ1)) +
        ε * vonNeumannEntropy (mixWithMaxMixed hd ρ₁ δ (le_of_lt hδ0) (le_of_lt hδ1)) +
        binaryEntropy ε := by
    intro δ hδ0 hδ1
    let A₀ := ((1 - ε : ℝ) : ℂ) • (mixWithMaxMixed hd ρ₀ δ (le_of_lt hδ0) (le_of_lt hδ1)).mat
    let A₁ := (ε : ℂ) • (mixWithMaxMixed hd ρ₁ δ (le_of_lt hδ0) (le_of_lt hδ1)).mat
    let B := (mixWithMaxMixed hd ρm δ (le_of_lt hδ0) (le_of_lt hδ1)).mat
    have hB_eq : B = A₀ + A₁ := by
      simp only [B, A₀, A₁, mixWithMaxMixed, ρm, mixDensity, smul_add, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have hρ₀_pd := mixWithMaxMixed_posDef hd ρ₀ hδ0 hδ1.le
    have hρ₁_pd := mixWithMaxMixed_posDef hd ρ₁ hδ0 hδ1.le
    have hB_pd := mixWithMaxMixed_posDef hd ρm hδ0 hδ1.le
    have hA₀_pd : A₀.PosDef := posDef_smul_real hρ₀_pd (by linarith)
    have hA₁_pd : A₁.PosDef := posDef_smul_real hρ₁_pd hε0
    have hB_ge_A₀ : (B - A₀).PosSemidef := by
      rw [hB_eq, add_sub_cancel_left]; exact hA₁_pd.posSemidef
    have hB_ge_A₁ : (B - A₁).PosSemidef := by
      rw [hB_eq, add_sub_cancel_right]; exact hA₀_pd.posSemidef
    have hm₀ := trace_mul_matLog_mono hA₀_pd hB_pd hB_ge_A₀ hA₀_pd.posSemidef
    have hm₁ := trace_mul_matLog_mono hA₁_pd hB_pd hB_ge_A₁ hA₁_pd.posSemidef
    have hlog_smul : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosDef) {c : ℝ} (hc : 0 < c)
        (hcM : ((c : ℂ) • M).PosDef),
        matLog hcM = (Real.log c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + matLog hM := by
      intro M hM c hc hcM
      let U := eigenUnitary hM.isHermitian
      have hUl := eigenUnitary_conjTranspose_mul hM.isHermitian
      have hUr := eigenUnitary_mul_conjTranspose hM.isHermitian
      have hdiag : (c : ℂ) • M = U * Matrix.diagonal (fun i => ((c * hM.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [eigenUnitary_spectral hM.isHermitian]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        apply congrArg (· * Uᴴ); apply congrArg (U * ·)
        ext i j; by_cases hij : i = j
        · subst hij; simp [Complex.ofReal_mul]
        · simp [hij]
      rw [matLog_eq_of_unitary_diag hcM U hUl hUr (fun i => c * hM.isHermitian.eigenvalues i)
        (fun i => mul_pos hc (hM.eigenvalues_pos i)) hdiag, matLog_def]
      have h1 : (Real.log c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          U * Matrix.diagonal (fun _ => (Real.log c : ℂ)) * Uᴴ := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUr]
      rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
      apply congrArg (· * Uᴴ); apply congrArg (U * ·)
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.add_apply,
          Real.log_mul (ne_of_gt hc) (ne_of_gt (hM.eigenvalues_pos i)), Complex.ofReal_add]
      · simp [hij]
    have htr₀ : (A₀ * matLog hA₀_pd).trace.re =
        (1 - ε) * Real.log (1 - ε) - Real.log 2 * ((1 - ε) *
          vonNeumannEntropy (mixWithMaxMixed hd ρ₀ δ (le_of_lt hδ0) (le_of_lt hδ1))) := by
      rw [hlog_smul hρ₀_pd (by linarith) hA₀_pd, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      have ht1 : (A₀ * ((Real.log (1 - ε) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))).trace.re =
          (1 - ε) * Real.log (1 - ε) := by
        simp only [A₀, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul,
          (mixWithMaxMixed hd ρ₀ δ (le_of_lt hδ0) (le_of_lt hδ1)).trace_one,
          smul_eq_mul, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      have ht2 : (A₀ * matLog hρ₀_pd).trace.re =
          (1 - ε) * (-Real.log 2 * vonNeumannEntropy (mixWithMaxMixed hd ρ₀ δ (le_of_lt hδ0) (le_of_lt hδ1))) := by
        simp only [A₀, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        rw [trace_mul_matLog_eq_neg_entropy hρ₀_pd, matEntropy_eq_vonNeumannEntropy]
      rw [ht1, ht2]; ring
    have htr₁ : (A₁ * matLog hA₁_pd).trace.re =
        ε * Real.log ε - Real.log 2 * (ε *
          vonNeumannEntropy (mixWithMaxMixed hd ρ₁ δ (le_of_lt hδ0) (le_of_lt hδ1))) := by
      rw [hlog_smul hρ₁_pd hε0 hA₁_pd, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      have ht1 : (A₁ * ((Real.log ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))).trace.re =
          ε * Real.log ε := by
        simp only [A₁, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul,
          (mixWithMaxMixed hd ρ₁ δ (le_of_lt hδ0) (le_of_lt hδ1)).trace_one,
          smul_eq_mul, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      have ht2 : (A₁ * matLog hρ₁_pd).trace.re =
          ε * (-Real.log 2 * vonNeumannEntropy (mixWithMaxMixed hd ρ₁ δ (le_of_lt hδ0) (le_of_lt hδ1))) := by
        simp only [A₁, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        rw [trace_mul_matLog_eq_neg_entropy hρ₁_pd, matEntropy_eq_vonNeumannEntropy]
      rw [ht1, ht2]; ring
    have htrB : (B * matLog hB_pd).trace.re = (A₀ * matLog hB_pd).trace.re + (A₁ * matLog hB_pd).trace.re := by
      rw [hB_eq, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    have hB_ent : (B * matLog hB_pd).trace.re =
        -Real.log 2 * vonNeumannEntropy (mixWithMaxMixed hd ρm δ (le_of_lt hδ0) (le_of_lt hδ1)) := by
      rw [trace_mul_matLog_eq_neg_entropy hB_pd, matEntropy_eq_vonNeumannEntropy]
    have hbin : Real.log 2 * binaryEntropy ε = -(ε * Real.log ε + (1 - ε) * Real.log (1 - ε)) := by
      unfold binaryEntropy negPLogP log2
      have h1 : ¬ (ε ≤ 0) := not_le.mpr hε0
      have h2 : ¬ (1 - ε ≤ 0) := not_le.mpr (by linarith)
      rw [if_neg h1, if_neg h2]
      have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      field_simp [hlog2_ne]; ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hL := tendsto_matEntropy_mix_id hd ρm
  have hR0 := tendsto_matEntropy_mix_id hd ρ₀
  have hR1 := tendsto_matEntropy_mix_id hd ρ₁
  have hR : Tendsto (fun δ : ℝ =>
      (1 - ε) * matEntropy (((1 - δ : ℝ) : ℂ) • ρ₀.mat + ((δ / d : ℝ) : ℂ) • 1) +
      ε * matEntropy (((1 - δ : ℝ) : ℂ) • ρ₁.mat + ((δ / d : ℝ) : ℂ) • 1) +
      binaryEntropy ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - ε) * vonNeumannEntropy ρ₀ + ε * vonNeumannEntropy ρ₁ + binaryEntropy ε)) :=
    ((hR0.const_mul (1 - ε)).add (hR1.const_mul ε)).add tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  have h := hstep δ hδ.1 hδ.2
  simp only [← matEntropy_eq_vonNeumannEntropy] at h
  exact h

/-! ### Subadditivity of von Neumann Entropy (`I(A:B)_ω ≥ 0`) -/

/-- **Subadditivity of von Neumann entropy**: `S(ω) ≤ S(ω_A) + S(ω_B)` for any bipartite density matrix `ω`. -/
theorem vonNeumannEntropy_subadditive {dA dB : ℕ} (ω : DensityMatrix (dA * dB)) :
    vonNeumannEntropy ω ≤ vonNeumannEntropy (marginalA ω) + vonNeumannEntropy (marginalB ω) := by
  by_cases hA0 : dA = 0
  · subst hA0; have htr := ω.trace_one; simp [Matrix.trace] at htr
  by_cases hB0 : dB = 0
  · subst hB0; have htr := ω.trace_one; simp [Matrix.trace] at htr
  have hdA : 0 < dA := Nat.pos_of_ne_zero hA0
  have hdB : 0 < dB := Nat.pos_of_ne_zero hB0
  have hdAB : 0 < dA * dB := Nat.mul_pos hdA hdB
  have hmargA : ∀ (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      (marginalA (mixWithMaxMixed hdAB ω ε hε0 hε1)).mat =
        (mixWithMaxMixed hdA (marginalA ω) ε hε0 hε1).mat := by
    intro ε hε0 hε1
    ext i j
    simp only [marginalA, partialTraceB, mixWithMaxMixed, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    by_cases hij : i = j
    · subst hij
      have hcard : (∑ k : Fin dB, (if (⟨i.1 * dB + k.1, by
            calc i.1 * dB + k.1 < i.1 * dB + dB := Nat.add_lt_add_left k.2 _
              _ = (i.1 + 1) * dB := by ring
              _ ≤ dA * dB := Nat.mul_le_mul_right dB i.2⟩ : Fin (dA * dB)) =
          ⟨i.1 * dB + k.1, by
            calc i.1 * dB + k.1 < i.1 * dB + dB := Nat.add_lt_add_left k.2 _
              _ = (i.1 + 1) * dB := by ring
              _ ≤ dA * dB := Nat.mul_le_mul_right dB i.2⟩ then (1 : ℂ) else 0)) = (dB : ℂ) := by
        simp [Fintype.card_fin]
      rw [hcard, if_pos rfl, mul_one]
      have hdA_ne : (dA : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA0
      have hdB_ne : (dB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB0
      push_cast; field_simp [hdA_ne, hdB_ne]
    · have hzero : (∑ k : Fin dB, (if (⟨i.1 * dB + k.1, by
            calc i.1 * dB + k.1 < i.1 * dB + dB := Nat.add_lt_add_left k.2 _
              _ = (i.1 + 1) * dB := by ring
              _ ≤ dA * dB := Nat.mul_le_mul_right dB i.2⟩ : Fin (dA * dB)) =
          ⟨j.1 * dB + k.1, by
            calc j.1 * dB + k.1 < j.1 * dB + dB := Nat.add_lt_add_left k.2 _
              _ = (j.1 + 1) * dB := by ring
              _ ≤ dA * dB := Nat.mul_le_mul_right dB j.2⟩ then (1 : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg]; intro heq; apply hij; ext
        have hv : i.1 * dB + k.1 = j.1 * dB + k.1 := congrArg Fin.val heq
        exact Nat.eq_of_mul_eq_mul_right hdB (Nat.add_right_cancel hv)
      rw [hzero, if_neg hij, mul_zero, mul_zero]
  have hmargB : ∀ (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      (marginalB (mixWithMaxMixed hdAB ω ε hε0 hε1)).mat =
        (mixWithMaxMixed hdB (marginalB ω) ε hε0 hε1).mat := by
    intro ε hε0 hε1
    ext i j
    simp only [marginalB, partialTraceA, mixWithMaxMixed, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    by_cases hij : i = j
    · subst hij
      have hcard : (∑ k : Fin dA, (if (⟨k.1 * dB + i.1, by
            calc k.1 * dB + i.1 < k.1 * dB + dB := Nat.add_lt_add_left i.2 _
              _ = (k.1 + 1) * dB := by ring
              _ ≤ dA * dB := Nat.mul_le_mul_right dB k.2⟩ : Fin (dA * dB)) =
          ⟨k.1 * dB + i.1, by
            calc k.1 * dB + i.1 < k.1 * dB + dB := Nat.add_lt_add_left i.2 _
              _ = (k.1 + 1) * dB := by ring
              _ ≤ dA * dB := Nat.mul_le_mul_right dB k.2⟩ then (1 : ℂ) else 0)) = (dA : ℂ) := by
        simp [Fintype.card_fin]
      rw [hcard, if_pos rfl, mul_one]
      have hdA_ne : (dA : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA0
      have hdB_ne : (dB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB0
      push_cast; field_simp [hdA_ne, hdB_ne]
    · have hzero : (∑ k : Fin dA, (if (⟨k.1 * dB + i.1, by
            calc k.1 * dB + i.1 < k.1 * dB + dB := Nat.add_lt_add_left i.2 _
              _ = (k.1 + 1) * dB := by ring
              _ ≤ dA * dB := Nat.mul_le_mul_right dB k.2⟩ : Fin (dA * dB)) =
          ⟨k.1 * dB + j.1, by
            calc k.1 * dB + j.1 < k.1 * dB + dB := Nat.add_lt_add_left j.2 _
              _ = (k.1 + 1) * dB := by ring
              _ ≤ dA * dB := Nat.mul_le_mul_right dB k.2⟩ then (1 : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg]; intro heq; apply hij; ext
        have hv : k.1 * dB + i.1 = k.1 * dB + j.1 := congrArg Fin.val heq
        exact Nat.add_left_cancel hv
      rw [hzero, if_neg hij, mul_zero, mul_zero]
  have hL := tendsto_matEntropy_mix_id hdAB ω
  have hR := (tendsto_matEntropy_mix_id hdA (marginalA ω)).add (tendsto_matEntropy_mix_id hdB (marginalB ω))
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  let ωε := mixWithMaxMixed hdAB ω ε (le_of_lt hε.1) (le_of_lt hε.2)
  have hωε_pd : ωε.mat.PosDef := mixWithMaxMixed_posDef hdAB ω hε.1 (le_of_lt hε.2)
  have hAε_pd : (marginalA ωε).mat.PosDef := by
    rw [hmargA ε (le_of_lt hε.1) (le_of_lt hε.2)]
    exact mixWithMaxMixed_posDef hdA (marginalA ω) hε.1 (le_of_lt hε.2)
  have hBε_pd : (marginalB ωε).mat.PosDef := by
    rw [hmargB ε (le_of_lt hε.1) (le_of_lt hε.2)]
    exact mixWithMaxMixed_posDef hdB (marginalB ω) hε.1 (le_of_lt hε.2)
  let σε := kronDensity (marginalA ωε) (marginalB ωε)
  have hσε_pd : σε.mat.PosDef := by
    change (kronMat (marginalA ωε).mat (marginalB ωε).mat).PosDef
    let UA := eigenUnitary hAε_pd.isHermitian
    let UB := eigenUnitary hBε_pd.isHermitian
    let UAB := kronMat UA UB
    have hUAB_r : UAB * UABᴴ = 1 := by
      rw [kronMat_conjTranspose, kronMat_mul, eigenUnitary_mul_conjTranspose,
        eigenUnitary_mul_conjTranspose, kronMat_one]
    have hdiag : kronMat (marginalA ωε).mat (marginalB ωε).mat =
        UAB * Matrix.diagonal (fun idx : Fin (dA * dB) =>
          ((hAε_pd.isHermitian.eigenvalues ⟨idx.1 / dB, Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)⟩ *
            hBε_pd.isHermitian.eigenvalues ⟨idx.1 % dB, Nat.mod_lt _ hdB⟩ : ℝ) : ℂ)) * UABᴴ := by
      conv_lhs => rw [eigenUnitary_spectral hAε_pd.isHermitian, eigenUnitary_spectral hBε_pd.isHermitian]
      calc kronMat (UA * Matrix.diagonal (fun i => (hAε_pd.isHermitian.eigenvalues i : ℂ)) * UAᴴ)
            (UB * Matrix.diagonal (fun j => (hBε_pd.isHermitian.eigenvalues j : ℂ)) * UBᴴ)
          = UAB * kronMat (Matrix.diagonal (fun i => (hAε_pd.isHermitian.eigenvalues i : ℂ)))
              (Matrix.diagonal (fun j => (hBε_pd.isHermitian.eigenvalues j : ℂ))) * UABᴴ := by
            simp only [UAB, kronMat_conjTranspose, kronMat_mul]
        _ = _ := by
          apply congrArg (· * UABᴴ); apply congrArg (UAB * ·)
          ext i j
          by_cases hij : i = j
          · subst hij; simp [kronMat]
          · have hne : (i.1 / dB ≠ j.1 / dB) ∨ (i.1 % dB ≠ j.1 % dB) := by
              by_contra h; push Not at h
              apply hij; ext
              rw [← Nat.div_add_mod i.1 dB, ← Nat.div_add_mod j.1 dB, h.1, h.2]
            simp only [kronMat, Matrix.of_apply, Matrix.diagonal_apply_ne _ hij]
            rcases hne with h1 | h2
            · have hneA : (⟨i.1 / dB, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩ : Fin dA) ≠
                  ⟨j.1 / dB, Nat.div_lt_of_lt_mul (by have := j.2; nlinarith)⟩ := fun he => h1 (congrArg Fin.val he)
              rw [Matrix.diagonal_apply_ne _ hneA, zero_mul]
            · have hneB : (⟨i.1 % dB, Nat.mod_lt _ hdB⟩ : Fin dB) ≠ ⟨j.1 % dB, Nat.mod_lt _ hdB⟩ :=
                fun he => h2 (congrArg Fin.val he)
              rw [Matrix.diagonal_apply_ne _ hneB, mul_zero]
    rw [hdiag]
    have hD : (Matrix.diagonal (fun idx : Fin (dA * dB) =>
        ((hAε_pd.isHermitian.eigenvalues ⟨idx.1 / dB, Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)⟩ *
          hBε_pd.isHermitian.eigenvalues ⟨idx.1 % dB, Nat.mod_lt _ hdB⟩ : ℝ) : ℂ))).PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro idx
      exact Complex.zero_lt_real.mpr (mul_pos (hAε_pd.eigenvalues_pos _) (hBε_pd.eigenvalues_pos _))
    exact posDef_conj_unitary hD UAB hUAB_r
  have hkl := relEntropyPosDef_nonneg hωε_pd hσε_pd ωε.trace_one σε.trace_one
  rw [relEntropyPosDef_eq_mutualInfo hωε_pd hAε_pd hBε_pd hσε_pd] at hkl
  unfold quantumMutualInfo at hkl
  have h1 : matEntropy ωε.mat = vonNeumannEntropy ωε := matEntropy_eq_vonNeumannEntropy ωε
  have h2 : matEntropy (mixWithMaxMixed hdA (marginalA ω) ε (le_of_lt hε.1) (le_of_lt hε.2)).mat =
      vonNeumannEntropy (marginalA ωε) := by
    rw [← hmargA ε (le_of_lt hε.1) (le_of_lt hε.2), matEntropy_eq_vonNeumannEntropy]
  have h3 : matEntropy (mixWithMaxMixed hdB (marginalB ω) ε (le_of_lt hε.1) (le_of_lt hε.2)).mat =
      vonNeumannEntropy (marginalB ωε) := by
    rw [← hmargB ε (le_of_lt hε.1) (le_of_lt hε.2), matEntropy_eq_vonNeumannEntropy]
  change matEntropy ωε.mat ≤ matEntropy (mixWithMaxMixed hdA (marginalA ω) ε (le_of_lt hε.1) (le_of_lt hε.2)).mat +
      matEntropy (mixWithMaxMixed hdB (marginalB ω) ε (le_of_lt hε.1) (le_of_lt hε.2)).mat
  linarith

lemma quantumMutualInfo_nonneg {dA dB : ℕ} (ω : DensityMatrix (dA * dB)) :
    0 ≤ quantumMutualInfo ω := by
  unfold quantumMutualInfo
  linarith [vonNeumannEntropy_subadditive ω]

end

end InfoTheory.PaperProofs.QubitHolevoStability
