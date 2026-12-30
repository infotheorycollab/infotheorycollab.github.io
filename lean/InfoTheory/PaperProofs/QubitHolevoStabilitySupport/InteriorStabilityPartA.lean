import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.Resolvent

/-!
# Interior-Choi Qubit Holevo Stability — Part A (Assumption 1, Theorem 1(a), Table II)

Formalizes:
1. Concavity of von Neumann entropy `matEntropy_concave` and superadditivity of
   `scaledEntropy` (via Klein's inequality `relEntropyPosDef_nonneg`).
2. **Assumption 1** (`WuBlockEntropyInequality : Prop`): the unit-weight 2×2
   Schur-weighted block entropy inequality (Wu 2026, Thm. 3.1, eq. (3.4)).
3. Two-expectation Bloch-chord decomposition (`gram_entropy_ge_convexRoof`).
4. **Theorem 1(a)** (`theorem1a_asymmetric_reserve`, `theorem1a_kstar_surplus`):
   `g_{N,M}(ρ) ≥ (λ₀ + λ₁) h_M(b) ≥ 2 λ h_M(b)` and `g_{N,M}(ρ) ≥ k_*(λ) h_N(a)`
   for `k_*(λ) = 2 λ² / (3 - 4 λ + 2 λ²)`.
5. **Table II** (`table2_constants`): exact rational values and outward-rounded
   decimal lower bounds for `k_one(λ)`, `k_*(λ)`, and `k_*(λ) / k_one(λ)`.
-/

open scoped Matrix ComplexOrder BigOperators
open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.QubitHolevoStability

noncomputable section

/-- Identity quantum channel on `ℂ^d`. -/
def idChannel (d : ℕ) : QuantumChannel d d where
  numKraus := 1
  kraus := fun _ => 1
  tracePreserving := by simp

lemma idChannel_apply {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    (idChannel d).applyMat X = X := by
  change ∑ _ : Fin 1, (1 : Matrix (Fin d) (Fin d) ℂ) * X * (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ = X
  simp

/-! ### Helper: Zero-Trace PSD Matrix and Entropy Concavity -/

lemma posSemidef_eq_zero_of_trace_re_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (htr : A.trace.re = 0) : A = 0 := by
  have hH := hA.isHermitian
  have hsum : ∑ i : Fin d, hH.eigenvalues i = 0 := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    simpa [Complex.re_sum, htr] using h.symm
  have heig : ∀ i : Fin d, hH.eigenvalues i = 0 := fun i =>
    le_antisymm (by
      have hle := Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
      linarith) (hA.eigenvalues_nonneg i)
  rw [eigenUnitary_spectral hH]
  have hD : Matrix.diagonal (fun i : Fin d => (hH.eigenvalues i : ℂ)) = 0 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [heig i]
    · simp [hij]
  rw [hD, Matrix.mul_zero, Matrix.zero_mul]

lemma posSemidef_trace_im_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) : A.trace.im = 0 := by
  have h := congrArg Complex.im hA.isHermitian.trace_eq_sum_eigenvalues
  simpa [Complex.im_sum] using h

lemma posSemidef_trace_eq_re {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) : A.trace = (A.trace.re : ℂ) :=
  Complex.ext rfl (by simp [posSemidef_trace_im_eq_zero hA])

/-- Concavity of von Neumann entropy: `S((1 - t) ρ₀ + t ρ₁) ≥ (1 - t) S(ρ₀) + t S(ρ₁)`. -/
theorem matEntropy_concave {d : ℕ} (ρ₀ ρ₁ : DensityMatrix d) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * matEntropy ρ₀.mat + t * matEntropy ρ₁.mat ≤
      matEntropy (((1 - t : ℝ) : ℂ) • ρ₀.mat + (t : ℂ) • ρ₁.mat) := by
  have hd : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have htr := ρ₀.trace_one
    simp [Matrix.trace] at htr
  let ρ : DensityMatrix d := mixDensity ρ₀ ρ₁ t ht0 ht1
  have hρ_mat : ρ.mat = ((1 - t : ℝ) : ℂ) • ρ₀.mat + (t : ℂ) • ρ₁.mat := by
    ext i j; simp [ρ, mixDensity]
  rw [← hρ_mat]
  have hpt : ∀ ε : ℝ, ∀ hε : ε ∈ Set.Ioo (0 : ℝ) 1,
      (1 - t) * matEntropy (mixWithMaxMixed hd ρ₀ ε (le_of_lt hε.1) (le_of_lt hε.2)).mat +
        t * matEntropy (mixWithMaxMixed hd ρ₁ ε (le_of_lt hε.1) (le_of_lt hε.2)).mat ≤
      matEntropy (mixWithMaxMixed hd ρ ε (le_of_lt hε.1) (le_of_lt hε.2)).mat := by
    intro ε hε
    let ρ₀ε := mixWithMaxMixed hd ρ₀ ε (le_of_lt hε.1) (le_of_lt hε.2)
    let ρ₁ε := mixWithMaxMixed hd ρ₁ ε (le_of_lt hε.1) (le_of_lt hε.2)
    let ρε := mixWithMaxMixed hd ρ ε (le_of_lt hε.1) (le_of_lt hε.2)
    have h0pd : ρ₀ε.mat.PosDef := mixWithMaxMixed_posDef hd ρ₀ hε.1 (le_of_lt hε.2)
    have h1pd : ρ₁ε.mat.PosDef := mixWithMaxMixed_posDef hd ρ₁ hε.1 (le_of_lt hε.2)
    have hρpd : ρε.mat.PosDef := mixWithMaxMixed_posDef hd ρ hε.1 (le_of_lt hε.2)
    have hlin : ρε.mat = ((1 - t : ℝ) : ℂ) • ρ₀ε.mat + (t : ℂ) • ρ₁ε.mat := by
      ext i j
      simp only [ρε, ρ₀ε, ρ₁ε, ρ, mixWithMaxMixed, mixDensity, maxMixedState,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hD0 : 0 ≤ relEntropyPosDef h0pd hρpd := relEntropyPosDef_nonneg h0pd hρpd ρ₀ε.trace_one ρε.trace_one
    have hD1 : 0 ≤ relEntropyPosDef h1pd hρpd := relEntropyPosDef_nonneg h1pd hρpd ρ₁ε.trace_one ρε.trace_one
    have hcomb : 0 ≤ (1 - t) * relEntropyPosDef h0pd hρpd + t * relEntropyPosDef h1pd hρpd :=
      add_nonneg (mul_nonneg (by linarith) hD0) (mul_nonneg ht0 hD1)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hD_expand : (1 - t) * relEntropyPosDef h0pd hρpd + t * relEntropyPosDef h1pd hρpd =
        matEntropy ρε.mat - (1 - t) * matEntropy ρ₀ε.mat - t * matEntropy ρ₁ε.mat := by
      unfold relEntropyPosDef
      have h0tr := trace_mul_matLog_eq_neg_entropy h0pd
      have h1tr := trace_mul_matLog_eq_neg_entropy h1pd
      have hρtr := trace_mul_matLog_eq_neg_entropy hρpd
      have hsum_log : (1 - t) * (ρ₀ε.mat * matLog hρpd).trace.re +
          t * (ρ₁ε.mat * matLog hρpd).trace.re = (ρε.mat * matLog hρpd).trace.re := by
        have hlin_mul : ρε.mat * matLog hρpd =
            ((1 - t : ℝ) : ℂ) • (ρ₀ε.mat * matLog hρpd) + (t : ℂ) • (ρ₁ε.mat * matLog hρpd) := by
          conv_lhs => arg 1; rw [hlin]
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
        have htr := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace.re) hlin_mul
        simpa [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] using htr.symm
      have h0sub : (ρ₀ε.mat * (matLog h0pd - matLog hρpd)).trace.re =
          (ρ₀ε.mat * matLog h0pd).trace.re - (ρ₀ε.mat * matLog hρpd).trace.re := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      have h1sub : (ρ₁ε.mat * (matLog h1pd - matLog hρpd)).trace.re =
          (ρ₁ε.mat * matLog h1pd).trace.re - (ρ₁ε.mat * matLog hρpd).trace.re := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      rw [h0sub, h1sub, h0tr, h1tr]
      have hnum : (1 - t) * (-(Real.log 2 * matEntropy ρ₀ε.mat) - (ρ₀ε.mat * matLog hρpd).trace.re) +
          t * (-(Real.log 2 * matEntropy ρ₁ε.mat) - (ρ₁ε.mat * matLog hρpd).trace.re) =
          (matEntropy ρε.mat - (1 - t) * matEntropy ρ₀ε.mat - t * matEntropy ρ₁ε.mat) * Real.log 2 := by
        linarith [hsum_log, hρtr]
      have hdiv : (1 - t) * ((-(Real.log 2 * matEntropy ρ₀ε.mat) - (ρ₀ε.mat * matLog hρpd).trace.re) / Real.log 2) +
          t * ((-(Real.log 2 * matEntropy ρ₁ε.mat) - (ρ₁ε.mat * matLog hρpd).trace.re) / Real.log 2) =
          ((1 - t) * (-(Real.log 2 * matEntropy ρ₀ε.mat) - (ρ₀ε.mat * matLog hρpd).trace.re) +
            t * (-(Real.log 2 * matEntropy ρ₁ε.mat) - (ρ₁ε.mat * matLog hρpd).trace.re)) / Real.log 2 := by
        ring
      have h0tr' : -Real.log 2 * matEntropy ρ₀ε.mat = -(Real.log 2 * matEntropy ρ₀ε.mat) := by ring
      have h1tr' : -Real.log 2 * matEntropy ρ₁ε.mat = -(Real.log 2 * matEntropy ρ₁ε.mat) := by ring
      rw [h0tr', h1tr', hdiv, hnum, mul_div_cancel_right₀ _ (ne_of_gt hlog2)]
    linarith
  have ht_lhs : Filter.Tendsto
      (fun ε : ℝ => (1 - t) * matEntropy (((1 - ε : ℝ) : ℂ) • ρ₀.mat + ((ε / (d : ℝ) : ℝ) : ℂ) • 1) +
        t * matEntropy (((1 - ε : ℝ) : ℂ) • ρ₁.mat + ((ε / (d : ℝ) : ℝ) : ℂ) • 1))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - t) * vonNeumannEntropy ρ₀ + t * vonNeumannEntropy ρ₁)) :=
    ((tendsto_matEntropy_mix_id hd ρ₀).const_mul (1 - t)).add
      ((tendsto_matEntropy_mix_id hd ρ₁).const_mul t)
  have ht_rhs : Filter.Tendsto
      (fun ε : ℝ => matEntropy (((1 - ε : ℝ) : ℂ) • ρ.mat + ((ε / (d : ℝ) : ℝ) : ℂ) • 1))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (vonNeumannEntropy ρ)) :=
    tendsto_matEntropy_mix_id hd ρ
  rw [matEntropy_eq_vonNeumannEntropy ρ₀, matEntropy_eq_vonNeumannEntropy ρ₁,
    matEntropy_eq_vonNeumannEntropy ρ]
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 - t) * matEntropy (((1 - ε : ℝ) : ℂ) • ρ₀.mat + ((ε / (d : ℝ) : ℝ) : ℂ) • 1) +
        t * matEntropy (((1 - ε : ℝ) : ℂ) • ρ₁.mat + ((ε / (d : ℝ) : ℝ) : ℂ) • 1) ≤
      matEntropy (((1 - ε : ℝ) : ℂ) • ρ.mat + ((ε / (d : ℝ) : ℝ) : ℂ) • 1) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with ε hε
    exact hpt ε hε
  exact le_of_tendsto_of_tendsto ht_lhs ht_rhs hev

/-! ### Scaled Entropy `Tr(M) S(M / Tr(M))` with `0 · S(·/0) := 0` -/

/-- Perspective entropy `Tr(M) S(M / Tr(M))` for PSD matrices, with `0 · S(·/0) := 0`. -/
def scaledEntropy {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  if M.trace.re ≤ 0 then 0 else M.trace.re * matEntropy ((((M.trace.re)⁻¹ : ℝ) : ℂ) • M)

lemma scaledEntropy_zero {d : ℕ} : scaledEntropy (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  simp [scaledEntropy]

lemma scaledEntropy_smul_density {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (ρ : DensityMatrix d) :
    scaledEntropy ((c : ℂ) • ρ.mat) = c * matEntropy ρ.mat := by
  unfold scaledEntropy
  have htr : (((c : ℂ) • ρ.mat).trace).re = c := by
    simp [Matrix.trace_smul, ρ.trace_one]
  rw [htr]
  by_cases hc0 : c ≤ 0
  · have hc_eq : c = 0 := le_antisymm hc0 hc
    simp [hc_eq]
  · rw [if_neg hc0]
    have hc_pos : 0 < c := lt_of_not_ge hc0
    have hsmul : (((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • ρ.mat)) = ρ.mat := by
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hc_pos), Complex.ofReal_one, one_smul]
    rw [hsmul]

lemma scaledEntropy_add_ge {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    scaledEntropy A + scaledEntropy B ≤ scaledEntropy (A + B) := by
  have hA_nn : 0 ≤ A.trace.re := posSemidef_trace_re_nonneg hA
  have hB_nn : 0 ≤ B.trace.re := posSemidef_trace_re_nonneg hB
  by_cases hA0 : A.trace.re ≤ 0
  · have hAz : A = 0 := posSemidef_eq_zero_of_trace_re_eq_zero hA (le_antisymm hA0 hA_nn)
    rw [hAz, zero_add, scaledEntropy_zero, zero_add]
  · by_cases hB0 : B.trace.re ≤ 0
    · have hBz : B = 0 := posSemidef_eq_zero_of_trace_re_eq_zero hB (le_antisymm hB0 hB_nn)
      rw [hBz, add_zero, scaledEntropy_zero, add_zero]
    · have hA_pos : 0 < A.trace.re := lt_of_not_ge hA0
      have hB_pos : 0 < B.trace.re := lt_of_not_ge hB0
      have hAB_pos : 0 < (A + B).trace.re := by
        rw [Matrix.trace_add, Complex.add_re]; linarith
      let tA := A.trace.re
      let tB := B.trace.re
      let ρA : DensityMatrix d :=
        { mat := (((tA⁻¹ : ℝ) : ℂ) • A)
          posSemidef := hA.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hA_pos)))
          trace_one := by
            rw [Matrix.trace_smul, posSemidef_trace_eq_re hA, smul_eq_mul, ← Complex.ofReal_mul,
              inv_mul_cancel₀ (ne_of_gt hA_pos), Complex.ofReal_one] }
      let ρB : DensityMatrix d :=
        { mat := (((tB⁻¹ : ℝ) : ℂ) • B)
          posSemidef := hB.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hB_pos)))
          trace_one := by
            rw [Matrix.trace_smul, posSemidef_trace_eq_re hB, smul_eq_mul, ← Complex.ofReal_mul,
              inv_mul_cancel₀ (ne_of_gt hB_pos), Complex.ofReal_one] }
      let t : ℝ := tB / (tA + tB)
      have ht0 : 0 ≤ t := div_nonneg (le_of_lt hB_pos) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hconc := matEntropy_concave ρA ρB ht0 ht1
      have hmix : (((1 - t : ℝ) : ℂ) • ρA.mat + (t : ℂ) • ρB.mat) =
          ((((A + B).trace.re)⁻¹ : ℝ) : ℂ) • (A + B) := by
        have htr_sum : (A + B).trace.re = tA + tB := by rw [Matrix.trace_add, Complex.add_re]
        rw [htr_sum, smul_add]
        have h1 : ((1 - t : ℝ) : ℂ) • ρA.mat = ((((tA + tB)⁻¹ : ℝ) : ℂ) • A) := by
          dsimp only [ρA, t]
          rw [smul_smul, ← Complex.ofReal_mul]
          congr 2
          have hneA : tA ≠ 0 := ne_of_gt hA_pos
          have hneAB : tA + tB ≠ 0 := by linarith
          field_simp [hneA, hneAB]; ring
        have h2 : (t : ℂ) • ρB.mat = ((((tA + tB)⁻¹ : ℝ) : ℂ) • B) := by
          dsimp only [ρB, t]
          rw [smul_smul, ← Complex.ofReal_mul]
          congr 2
          have hneB : tB ≠ 0 := ne_of_gt hB_pos
          have hneAB : tA + tB ≠ 0 := by linarith
          field_simp [hneB, hneAB]
        rw [h1, h2]
      rw [hmix] at hconc
      have hmul := mul_le_mul_of_nonneg_left hconc (le_of_lt hAB_pos)
      have htr_sum : (A + B).trace.re = tA + tB := by rw [Matrix.trace_add, Complex.add_re]
      unfold scaledEntropy
      rw [if_neg hA0, if_neg hB0, if_neg (not_le.mpr hAB_pos)]
      have hlhs : (A + B).trace.re * ((1 - t) * matEntropy ρA.mat + t * matEntropy ρB.mat) =
          tA * matEntropy ρA.mat + tB * matEntropy ρB.mat := by
        rw [htr_sum]; dsimp only [t]
        field_simp [show tA + tB ≠ 0 by linarith]; ring
      linarith

/-! ### Assumption 1: Wu's Schur-Weighted Block Entropy Inequality -/

/-- Diagonal block `H_{ψ,ψ} = ⟨ψ| H |ψ⟩ ∈ M_{dB'}(ℂ)` of a bipartite operator `H` on `ℂ² ⊗ ℂ^{dB'}`. -/
def blockDiagElem {dB' : ℕ} (ψ : Fin 2 → ℂ) (H : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) :
    Matrix (Fin dB') (Fin dB') ℂ :=
  Matrix.of fun r s =>
    ∑ a : Fin 2, ∑ b : Fin 2,
      star (ψ a) * H ⟨a.1 * dB' + r.1, by nlinarith [a.2, r.2]⟩
                     ⟨b.1 * dB' + s.1, by nlinarith [b.2, s.2]⟩ * ψ b

/-- The `2 × 2` Schur-weighted Gram matrix `G = [[r₀ + y₀, √(r₀ r₁)], [√(r₀ r₁), r₁ + y₁]]`. -/
def wuGramMatrix (r₀ r₁ y₀ y₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![((r₀ + y₀ : ℝ) : ℂ), (Real.sqrt (r₀ * r₁) : ℂ)],
    ![(Real.sqrt (r₀ * r₁) : ℂ), ((r₁ + y₁ : ℝ) : ℂ)]]

/-- **Assumption 1** (Unit-weight `2 × 2` case of Wu 2026, Thm. 3.1, eq. (3.4)):
for any `ω = H + |ψ₀⟩⟨ψ₀| ⊗ W₀ + |ψ₁⟩⟨ψ₁| ⊗ W₁` with `H, W₀, W₁ ≥ 0` and orthonormal `{ψ₀, ψ₁}`,
`S(ω) ≥ S(G) + ∑_i r_i S(H_{ii}/r_i) + ∑_i y_i S(W_i/y_i)`. -/
def WuBlockEntropyInequality : Prop :=
  ∀ {dB' : ℕ} (ψ₀ ψ₁ : Fin 2 → ℂ) (_hON : IsOrthonormalPair ψ₀ ψ₁)
    (ω : DensityMatrix (2 * dB'))
    (H : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ) (W₀ W₁ : Matrix (Fin dB') (Fin dB') ℂ),
    H.PosSemidef → W₀.PosSemidef → W₁.PosSemidef →
    ω.mat = H + kronMat (ketBra ψ₀ ψ₀) W₀ + kronMat (ketBra ψ₁ ψ₁) W₁ →
    let H₀₀ := blockDiagElem ψ₀ H
    let H₁₁ := blockDiagElem ψ₁ H
    let r₀ := H₀₀.trace.re
    let r₁ := H₁₁.trace.re
    let y₀ := W₀.trace.re
    let y₁ := W₁.trace.re
    matEntropy (wuGramMatrix r₀ r₁ y₀ y₁) +
      scaledEntropy H₀₀ + scaledEntropy H₁₁ + scaledEntropy W₀ + scaledEntropy W₁ ≤
    matEntropy ω.mat

/-! ### Two-Expectation Bloch-Chord Bound `S(G) ≥ F_N(a)` -/

/-- Every pure qubit state (`‖v_a‖₂² = 1`) is rank-1: `a = |v⟩⟨v|` for some unit vector `v`. -/
private lemma pure_qubit_eq_ketBra (a : DensityMatrix 2) (hpure : blochNormSq (blochVec a.mat) = 1) :
    ∃ v : Fin 2 → ℂ, (∑ i : Fin 2, star (v i) * v i) = 1 ∧ a.mat = ketBra v v := by
  have hH := a.posSemidef.isHermitian
  have htr : hH.eigenvalues 0 + hH.eigenvalues 1 = 1 := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    rw [a.trace_one] at h; simpa [Fin.sum_univ_two, Complex.re_sum] using h.symm
  have hdet : hH.eigenvalues 0 * hH.eigenvalues 1 = 0 := by
    have h := congrArg Complex.re hH.det_eq_prod_eigenvalues
    rw [det_qubit_eq_bloch, hpure] at h
    simp [Fin.prod_univ_two] at h
    exact mul_eq_zero.mpr h
  have h01 : (hH.eigenvalues 0 = 1 ∧ hH.eigenvalues 1 = 0) ∨
      (hH.eigenvalues 0 = 0 ∧ hH.eigenvalues 1 = 1) := by
    rcases mul_eq_zero.mp hdet with h0 | h1
    · right; exact ⟨h0, by linarith⟩
    · left; exact ⟨by linarith, h1⟩
  let U := eigenUnitary hH
  have hUl := eigenUnitary_conjTranspose_mul hH
  rcases h01 with ⟨he0, he1⟩ | ⟨he0, he1⟩
  · refine ⟨fun i => U i 0, ?_, ?_⟩
    · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hUl
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
    · rw [eigenUnitary_spectral hH]
      ext i j; simp [ketBra, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, he0, he1, U]
  · refine ⟨fun i => U i 1, ?_, ?_⟩
    · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hUl
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
    · rw [eigenUnitary_spectral hH]
      ext i j; simp [ketBra, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, he0, he1, U]

/-- For a pure qubit state `a`, `S(G(a)) = S(N(a))` in any Lemma 1 decomposition of `N`. -/
private lemma pure_gram_entropy_eq {N : QuantumChannel 2 2}
    {ψ₀ ψ₁ : Fin 2 → ℂ} {K E₀ E₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hON : IsOrthonormalPair ψ₀ ψ₁)
    (hE₀_psd : E₀.PosSemidef) (hE₁_psd : E₁.PosSemidef)
    (hN_eq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      N.applyMat X = K * X * Kᴴ + (E₀ * X).trace • ketBra ψ₀ ψ₀ + (E₁ * X).trace • ketBra ψ₁ ψ₁)
    (a : DensityMatrix 2) (hpure : blochNormSq (blochVec a.mat) = 1) :
    let u₀ := Kᴴ.mulVec ψ₀
    let u₁ := Kᴴ.mulVec ψ₁
    let r₀ := (ketBra u₀ u₀ * a.mat).trace.re
    let r₁ := (ketBra u₁ u₁ * a.mat).trace.re
    let y₀ := (E₀ * a.mat).trace.re
    let y₁ := (E₁ * a.mat).trace.re
    matEntropy (wuGramMatrix r₀ r₁ y₀ y₁) = matEntropy (N.applyMat a.mat) := by
  intro u₀ u₁ r₀ r₁ y₀ y₁
  obtain ⟨v, _, hav⟩ := pure_qubit_eq_ketBra a hpure
  -- Unitary `U` with columns `ψ₀, ψ₁`
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then ψ₀ i else ψ₁ i
  have h00_on : (starRingEnd ℂ) (ψ₀ 0) * ψ₀ 0 + (starRingEnd ℂ) (ψ₀ 1) * ψ₀ 1 = 1 := by
    simpa [Fin.sum_univ_two, Complex.star_def] using hON.1
  have h11_on : (starRingEnd ℂ) (ψ₁ 0) * ψ₁ 0 + (starRingEnd ℂ) (ψ₁ 1) * ψ₁ 1 = 1 := by
    simpa [Fin.sum_univ_two, Complex.star_def] using hON.2.1
  have h01_on : (starRingEnd ℂ) (ψ₀ 0) * ψ₁ 0 + (starRingEnd ℂ) (ψ₀ 1) * ψ₁ 1 = 0 := by
    simpa [Fin.sum_univ_two, Complex.star_def] using hON.2.2
  have h10_on : (starRingEnd ℂ) (ψ₁ 0) * ψ₀ 0 + (starRingEnd ℂ) (ψ₁ 1) * ψ₀ 1 = 0 := by
    have := congrArg (starRingEnd ℂ) h01_on
    simpa [mul_comm] using this
  have hUl : Uᴴ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        h00_on, h11_on, h01_on, h10_on]
  have hUr : U * Uᴴ = 1 := by
    rw [← isOrthonormalPair_completeness hON]
    ext i j; simp [U, ketBra, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  -- Compute `M := Uᴴ * N(a) * U`
  let z₀ : ℂ := star u₀ ⬝ᵥ v
  let z₁ : ℂ := star u₁ ⬝ᵥ v
  have hM_entries : Uᴴ * N.applyMat a.mat * U =
      ![![((r₀ + y₀ : ℝ) : ℂ), z₀ * star z₁],
        ![z₁ * star z₀, ((r₁ + y₁ : ℝ) : ℂ)]] := by
    have hy₀_im : (E₀ * a.mat).trace.im = 0 := by
      have hconj : star (E₀ * a.mat).trace = (E₀ * a.mat).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hE₀_psd.isHermitian.eq,
          a.posSemidef.isHermitian.eq, Matrix.trace_mul_comm]
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
    have hy₁_im : (E₁ * a.mat).trace.im = 0 := by
      have hconj : star (E₁ * a.mat).trace = (E₁ * a.mat).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hE₁_psd.isHermitian.eq,
          a.posSemidef.isHermitian.eq, Matrix.trace_mul_comm]
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
    have hy₀_eq : (E₀ * a.mat).trace = (y₀ : ℂ) := Complex.ext rfl (by simp [hy₀_im])
    have hy₁_eq : (E₁ * a.mat).trace = (y₁ : ℂ) := Complex.ext rfl (by simp [hy₁_im])
    have hr₀_eq : (r₀ : ℂ) = z₀ * star z₀ := by
      have htr : (ketBra u₀ u₀ * a.mat).trace = z₀ * star z₀ := by
        rw [hav]
        simp only [ketBra, z₀, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.of_apply, Pi.star_apply, Fin.sum_univ_two, Complex.star_def, map_add, map_mul,
          Complex.conj_conj]
        ring
      have hre : r₀ = (z₀ * star z₀).re := by change (ketBra u₀ u₀ * a.mat).trace.re = _; rw [htr]
      have him : (z₀ * star z₀).im = 0 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
      rw [hre]; exact Complex.ext rfl him.symm
    have hr₁_eq : (r₁ : ℂ) = z₁ * star z₁ := by
      have htr : (ketBra u₁ u₁ * a.mat).trace = z₁ * star z₁ := by
        rw [hav]
        simp only [ketBra, z₁, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.of_apply, Pi.star_apply, Fin.sum_univ_two, Complex.star_def, map_add, map_mul,
          Complex.conj_conj]
        ring
      have hre : r₁ = (z₁ * star z₁).re := by change (ketBra u₁ u₁ * a.mat).trace.re = _; rw [htr]
      have him : (z₁ * star z₁).im = 0 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
      rw [hre]; exact Complex.ext rfl him.symm
    have hproj : ∀ (φ ψ : Fin 2 → ℂ),
        (∑ x : Fin 2, ∑ y : Fin 2, star (φ x) * (K * a.mat * Kᴴ) x y * ψ y) =
        (star (Kᴴ.mulVec φ) ⬝ᵥ v) * star (star (Kᴴ.mulVec ψ) ⬝ᵥ v) := by
      intro φ ψ
      rw [hav]
      simp only [ketBra, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Pi.star_apply, Fin.sum_univ_two, Complex.star_def, map_add, map_mul,
        Complex.conj_conj]
      ring
    have hkb : ∀ (φ χ ψ : Fin 2 → ℂ),
        (∑ x : Fin 2, ∑ y : Fin 2, star (φ x) * (ketBra χ χ) x y * ψ y) =
        (∑ x : Fin 2, star (φ x) * χ x) * (∑ y : Fin 2, star (χ y) * ψ y) := by
      intro φ χ ψ
      simp only [ketBra, Matrix.of_apply, Fin.sum_univ_two]; ring
    rw [hN_eq a.mat, hy₀_eq, hy₁_eq]
    ext i j
    have hform : (Uᴴ * (K * a.mat * Kᴴ + (y₀ : ℂ) • ketBra ψ₀ ψ₀ + (y₁ : ℂ) • ketBra ψ₁ ψ₁) * U) i j =
        (∑ x : Fin 2, ∑ y : Fin 2, star (U x i) * (K * a.mat * Kᴴ) x y * U y j) +
        (y₀ : ℂ) * (∑ x : Fin 2, ∑ y : Fin 2, star (U x i) * (ketBra ψ₀ ψ₀) x y * U y j) +
        (y₁ : ℂ) * (∑ x : Fin 2, ∑ y : Fin 2, star (U x i) * (ketBra ψ₁ ψ₁) x y * U y j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two]; ring
    rw [hform, hproj, hkb, hkb]
    fin_cases i <;> fin_cases j <;>
      simp [U, Fin.sum_univ_two, h00_on, h11_on, h01_on, h10_on, hr₀_eq, hr₁_eq, z₀, z₁, u₀, u₁,
        Complex.star_def, Complex.ofReal_add]
  -- Phase alignment unitary `D = diag(1, ω)` with `|ω| = 1` and `z₀ * star z₁ * star ω = √(r₀ r₁)`
  let c : ℂ := z₀ * star z₁
  have hc_norm : ‖c‖ = Real.sqrt (r₀ * r₁) := by
    have hr₀_eq : r₀ = ‖z₀‖ ^ 2 := by
      have htr : (ketBra u₀ u₀ * a.mat).trace = z₀ * star z₀ := by
        rw [hav]
        simp only [ketBra, z₀, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.of_apply, Pi.star_apply, Fin.sum_univ_two, Complex.star_def, map_add, map_mul,
          Complex.conj_conj]
        ring
      change (ketBra u₀ u₀ * a.mat).trace.re = _
      rw [htr, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hr₁_eq : r₁ = ‖z₁‖ ^ 2 := by
      have htr : (ketBra u₁ u₁ * a.mat).trace = z₁ * star z₁ := by
        rw [hav]
        simp only [ketBra, z₁, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.of_apply, Pi.star_apply, Fin.sum_univ_two, Complex.star_def, map_add, map_mul,
          Complex.conj_conj]
        ring
      change (ketBra u₁ u₁ * a.mat).trace.re = _
      rw [htr, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hr₀_eq, hr₁_eq, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    simp [c, norm_mul]
  let ω : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
  have hω_unit : ω * star ω = 1 := by
    by_cases hc0 : c = 0
    · simp [ω, hc0]
    · have hnorm_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
      simp only [ω, if_neg hc0, Complex.star_def, map_div₀, Complex.conj_ofReal]
      rw [div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
      field_simp [hnorm_ne]
  have hcω : c * star ω = (Real.sqrt (r₀ * r₁) : ℂ) := by
    rw [← hc_norm]
    by_cases hc0 : c = 0
    · simp [ω, hc0]
    · have hnorm_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
      simp only [ω, if_neg hc0, Complex.star_def, map_div₀, Complex.conj_ofReal]
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
      field_simp [hnorm_ne]
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, ω]
  have hDl : Dᴴ * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    simpa [mul_comm] using hω_unit
  have hDr : D * Dᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    exact hω_unit
  have hG_eq : wuGramMatrix r₀ r₁ y₀ y₁ = (D * Uᴴ) * N.applyMat a.mat * (D * Uᴴ)ᴴ := by
    have hassoc : (D * Uᴴ) * N.applyMat a.mat * (D * Uᴴ)ᴴ =
        D * (Uᴴ * N.applyMat a.mat * U) * Dᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp [Matrix.mul_assoc]
    rw [hassoc, hM_entries]
    have hωc : ω * (z₁ * star z₀) = (Real.sqrt (r₀ * r₁) : ℂ) := by
      have h1 : star c = z₁ * star z₀ := by simp [c, mul_comm]
      have h2 := congrArg star hcω
      rw [star_mul', star_star, h1] at h2
      simpa [Complex.star_def, mul_comm] using h2
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      ![![((r₀ + y₀ : ℝ) : ℂ), z₀ * star z₁], ![z₁ * star z₀, ((r₁ + y₁ : ℝ) : ℂ)]]
    let DM : Matrix (Fin 2) (Fin 2) ℂ :=
      ![![((r₀ + y₀ : ℝ) : ℂ), z₀ * star z₁], ![ω * (z₁ * star z₀), ω * ((r₁ + y₁ : ℝ) : ℂ)]]
    have hDM : D * M = DM := by
      ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases a <;> fin_cases b <;> simp [D, M, DM]
    change wuGramMatrix r₀ r₁ y₀ y₁ = D * M * Dᴴ
    rw [hDM]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
      simp [D, DM, wuGramMatrix, Matrix.conjTranspose_apply, Complex.star_def]
    · simpa [c, Complex.star_def] using hcω.symm
    · simpa [Complex.star_def] using hωc.symm
    · calc ((r₁ : ℂ) + (y₁ : ℂ))
          = ((r₁ : ℂ) + (y₁ : ℂ)) * (ω * (starRingEnd ℂ) ω) := by
              rw [show ω * (starRingEnd ℂ) ω = 1 from by simpa [Complex.star_def] using hω_unit, mul_one]
        _ = ω * ((r₁ : ℂ) + (y₁ : ℂ)) * (starRingEnd ℂ) ω := by ring
  have hDUl : (D * Uᴴ)ᴴ * (D * Uᴴ) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Dᴴ D, hDl, Matrix.one_mul, hUr]
  rw [hG_eq]
  exact matEntropy_unitary_conj (D * Uᴴ) hDUl (N.applyMat a.mat)

/-- Existence of a nonzero `d ∈ ℝ³` orthogonal to two given vectors `w₀, w₁ ∈ ℝ³`. -/
private lemma exists_orth_nonzero (w₀ w₁ : Fin 3 → ℝ) :
    ∃ d : Fin 3 → ℝ, blochNormSq d ≠ 0 ∧
      (∑ j : Fin 3, d j * w₀ j = 0) ∧ (∑ j : Fin 3, d j * w₁ j = 0) := by
  let c : Fin 3 → ℝ :=
    ![w₀ 1 * w₁ 2 - w₀ 2 * w₁ 1, w₀ 2 * w₁ 0 - w₀ 0 * w₁ 2, w₀ 0 * w₁ 1 - w₀ 1 * w₁ 0]
  by_cases hc : blochNormSq c ≠ 0
  · refine ⟨c, hc, ?_, ?_⟩ <;>
      (rw [Fin.sum_univ_three]; simp [c]; ring)
  · push Not at hc
    have hc0 : c 0 = 0 := by
      have : (c 0) ^ 2 ≤ blochNormSq c := by
        unfold blochNormSq; rw [Fin.sum_univ_three]; nlinarith [sq_nonneg (c 1), sq_nonneg (c 2)]
      nlinarith [sq_nonneg (c 0)]
    have hc1 : c 1 = 0 := by
      have : (c 1) ^ 2 ≤ blochNormSq c := by
        unfold blochNormSq; rw [Fin.sum_univ_three]; nlinarith [sq_nonneg (c 0), sq_nonneg (c 2)]
      nlinarith [sq_nonneg (c 1)]
    have hc2 : c 2 = 0 := by
      have : (c 2) ^ 2 ≤ blochNormSq c := by
        unfold blochNormSq; rw [Fin.sum_univ_three]; nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      nlinarith [sq_nonneg (c 2)]
    have h01 : w₀ 1 * w₁ 2 = w₀ 2 * w₁ 1 := by simp [c] at hc0; linarith
    have h02 : w₀ 2 * w₁ 0 = w₀ 0 * w₁ 2 := by simp [c] at hc1; linarith
    have h12 : w₀ 0 * w₁ 1 = w₀ 1 * w₁ 0 := by simp [c] at hc2; linarith
    -- Helper: given a single vector `w`, find nonzero `d` orthogonal to `w`
    have hone : ∀ w : Fin 3 → ℝ, ∃ d : Fin 3 → ℝ, blochNormSq d ≠ 0 ∧ ∑ j : Fin 3, d j * w j = 0 := by
      intro w
      by_cases h0 : w 0 ≠ 0
      · refine ⟨![-w 1, w 0, 0], ?_, by rw [Fin.sum_univ_three]; simp; ring⟩
        unfold blochNormSq; rw [Fin.sum_univ_three]
        change (-w 1) ^ 2 + (w 0) ^ 2 + 0 ^ 2 ≠ 0
        have : 0 < (w 0) ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (-w 1)]
      · push Not at h0
        refine ⟨![1, 0, 0], by unfold blochNormSq; rw [Fin.sum_univ_three]; norm_num, ?_⟩
        rw [Fin.sum_univ_three]; simp [h0]
    by_cases hw0 : blochNormSq w₀ ≠ 0
    · obtain ⟨d, hd_nz, hd0⟩ := hone w₀
      refine ⟨d, hd_nz, hd0, ?_⟩
      -- Since `w₀ × w₁ = 0` and `w₀ ≠ 0`, `w₁ = ((w₀·w₁)/‖w₀‖²) w₀`
      have hprop : ∀ j : Fin 3, (blochNormSq w₀) * w₁ j = (∑ k : Fin 3, w₀ k * w₁ k) * w₀ j := by
        intro j; unfold blochNormSq; rw [Fin.sum_univ_three, Fin.sum_univ_three]
        fin_cases j
        · dsimp; linear_combination -w₀ 1 * h12 + w₀ 2 * h02
        · dsimp; linear_combination w₀ 0 * h12 - w₀ 2 * h01
        · dsimp; linear_combination -w₀ 0 * h02 + w₀ 1 * h01
      have hmul : blochNormSq w₀ * ∑ j : Fin 3, d j * w₁ j = 0 := by
        rw [Finset.mul_sum]
        have heq : ∑ j : Fin 3, blochNormSq w₀ * (d j * w₁ j) =
            (∑ k : Fin 3, w₀ k * w₁ k) * ∑ j : Fin 3, d j * w₀ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          linear_combination d j * hprop j
        rw [heq, hd0, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hw0
    · push Not at hw0
      have hw0z : ∀ j : Fin 3, w₀ j = 0 := fun j => by
        have : (w₀ j) ^ 2 ≤ blochNormSq w₀ :=
          Finset.single_le_sum (fun k _ => sq_nonneg (w₀ k)) (Finset.mem_univ j)
        nlinarith [sq_nonneg (w₀ j)]
      obtain ⟨d, hd_nz, hd1⟩ := hone w₁
      exact ⟨d, hd_nz, by simp [hw0z], hd1⟩

/-- Two-expectation Bloch-chord bound: `F_N(a) ≤ S(G)` for every qubit state `a`. -/
lemma gram_entropy_ge_convexRoof {N : QuantumChannel 2 2}
    {ψ₀ ψ₁ : Fin 2 → ℂ} {K E₀ E₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hON : IsOrthonormalPair ψ₀ ψ₁)
    (hE₀_psd : E₀.PosSemidef) (hE₁_psd : E₁.PosSemidef)
    (hN_eq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      N.applyMat X = K * X * Kᴴ + (E₀ * X).trace • ketBra ψ₀ ψ₀ + (E₁ * X).trace • ketBra ψ₁ ψ₁)
    (a : DensityMatrix 2) :
    let u₀ := Kᴴ.mulVec ψ₀
    let u₁ := Kᴴ.mulVec ψ₁
    let r₀ := (ketBra u₀ u₀ * a.mat).trace.re
    let r₁ := (ketBra u₁ u₁ * a.mat).trace.re
    let y₀ := (E₀ * a.mat).trace.re
    let y₁ := (E₁ * a.mat).trace.re
    convexRoof N a ≤ matEntropy (wuGramMatrix r₀ r₁ y₀ y₁) := by
  intro u₀ u₁ r₀ r₁ y₀ y₁
  have hnorm_le : blochNormSq (blochVec a.mat) ≤ 1 := blochNormSq_le_one a
  by_cases hpure : blochNormSq (blochVec a.mat) = 1
  · rw [pure_gram_entropy_eq hON hE₀_psd hE₁_psd hN_eq a hpure]
    exact convexRoof_le_entropy N a
  · have hlt : blochNormSq (blochVec a.mat) < 1 := lt_of_le_of_ne hnorm_le hpure
    let R₀ := ketBra u₀ u₀
    let R₁ := ketBra u₁ u₁
    let w₀ : Fin 3 → ℝ := fun j => (R₀ * pauli j).trace.re
    let w₁ : Fin 3 → ℝ := fun j => (R₁ * pauli j).trace.re
    obtain ⟨d, hd_nz, hd0, hd1⟩ := exists_orth_nonzero w₀ w₁
    have hd_pos : 0 < blochNormSq d := lt_of_le_of_ne (blochNormSq_nonneg d) (Ne.symm hd_nz)
    let e : Fin 3 → ℝ := fun j => d j / blochNorm d
    have he_norm : blochNormSq e = 1 := by
      unfold blochNormSq e
      simp_rw [div_pow, ← Finset.sum_div]
      change blochNormSq d / (blochNorm d) ^ 2 = 1
      rw [blochNorm_sq, div_self (ne_of_gt hd_pos)]
    have he0 : ∑ j : Fin 3, e j * w₀ j = 0 := by
      simp only [e, div_mul_eq_mul_div, ← Finset.sum_div, hd0, zero_div]
    have he1 : ∑ j : Fin 3, e j * w₁ j = 0 := by
      simp only [e, div_mul_eq_mul_div, ← Finset.sum_div, hd1, zero_div]
    -- Intersect `v_a + t e` with the Bloch sphere `‖v‖₂² = 1`
    let va := blochVec a.mat
    let b := ∑ j : Fin 3, va j * e j
    let disc := b ^ 2 + (1 - blochNormSq va)
    have hdisc_pos : 0 < disc := by dsimp only [disc]; nlinarith [sq_nonneg b]
    let tp : ℝ := -b + Real.sqrt disc
    let tm : ℝ := b + Real.sqrt disc
    have hsqrt_gt : |b| < Real.sqrt disc := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg b) (by dsimp only [disc]; linarith)
    have htp_pos : 0 < tp := by dsimp only [tp]; linarith [neg_abs_le b, le_abs_self b]
    have htm_pos : 0 < tm := by dsimp only [tm]; linarith [neg_abs_le b, le_abs_self b]
    let v_p : Fin 3 → ℝ := fun j => va j + tp * e j
    let v_m : Fin 3 → ℝ := fun j => va j - tm * e j
    have hvp_norm : blochNormSq v_p = 1 := by
      have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt (le_of_lt hdisc_pos)
      unfold blochNormSq v_p
      have hexp : ∑ j : Fin 3, (va j + tp * e j) ^ 2 =
          blochNormSq va + 2 * tp * b + tp ^ 2 * blochNormSq e := by
        unfold blochNormSq b
        simp_rw [add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hmid : ∑ j : Fin 3, 2 * va j * (tp * e j) = 2 * tp * ∑ j : Fin 3, va j * e j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hmid]
      rw [hexp, he_norm, mul_one]; dsimp only [tp, disc] at hsq ⊢; linarith
    have hvm_norm : blochNormSq v_m = 1 := by
      have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt (le_of_lt hdisc_pos)
      unfold blochNormSq v_m
      have hexp : ∑ j : Fin 3, (va j - tm * e j) ^ 2 =
          blochNormSq va - 2 * tm * b + tm ^ 2 * blochNormSq e := by
        unfold blochNormSq b
        simp_rw [sub_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hmid : ∑ j : Fin 3, 2 * va j * (tm * e j) = 2 * tm * ∑ j : Fin 3, va j * e j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hmid]
      rw [hexp, he_norm, mul_one]; dsimp only [tm, disc] at hsq ⊢; linarith
    let a_p : DensityMatrix 2 := blochDensity v_p (le_of_eq hvp_norm)
    let a_m : DensityMatrix 2 := blochDensity v_m (le_of_eq hvm_norm)
    let q : ℝ := tm / (tp + tm)
    have hq0 : 0 ≤ q := div_nonneg (le_of_lt htm_pos) (by linarith)
    have hq1 : q ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h1q : 1 - q = tp / (tp + tm) := by
      dsimp only [q]; field_simp [show tp + tm ≠ 0 by linarith]; ring
    have ha_mix : a.mat = (q : ℂ) • a_p.mat + ((1 - q : ℝ) : ℂ) • a_m.mat := by
      rw [← blochMat_blochVec a.posSemidef.isHermitian a.trace_one]
      have hv_mix : ∀ j : Fin 3, va j = q * v_p j + (1 - q) * v_m j := fun j => by
        rw [h1q]; dsimp only [q, v_p, v_m]
        field_simp [show tp + tm ≠ 0 by linarith]; ring
      change blochMat va = (q : ℂ) • blochMat v_p + ((1 - q : ℝ) : ℂ) • blochMat v_m
      unfold blochMat
      ext i k
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul,
        Fin.sum_univ_three, hv_mix, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    -- Both `a_p` and `a_m` preserve `Tr(R₀ ·)` and `Tr(R₁ ·)`
    have htr_shift : ∀ (R : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
        (∑ j : Fin 3, e j * (R * pauli j).trace.re) = 0 →
        (R * blochMat (fun j => va j + t * e j)).trace.re = (R * a.mat).trace.re := by
      intro R t horth
      rw [← blochMat_blochVec a.posSemidef.isHermitian a.trace_one]
      change (R * blochMat (fun j => va j + t * e j)).trace.re = (R * blochMat va).trace.re
      unfold blochMat
      simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum,
        Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re, Complex.re_sum]
      have hsum : ∑ j : Fin 3, (va j + t * e j) * (R * pauli j).trace.re =
          ∑ j : Fin 3, va j * (R * pauli j).trace.re := by
        have : ∑ j : Fin 3, (va j + t * e j) * (R * pauli j).trace.re =
            (∑ j : Fin 3, va j * (R * pauli j).trace.re) +
            t * (∑ j : Fin 3, e j * (R * pauli j).trace.re) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, horth, mul_zero, add_zero]
      rw [hsum]
    have hr₀_p : (R₀ * a_p.mat).trace.re = r₀ := htr_shift R₀ tp he0
    have hr₁_p : (R₁ * a_p.mat).trace.re = r₁ := htr_shift R₁ tp he1
    have hr₀_m : (R₀ * a_m.mat).trace.re = r₀ := by
      have : v_m = fun j => va j + (-tm) * e j := funext fun j => by dsimp [v_m]; ring
      change (R₀ * blochMat v_m).trace.re = r₀
      rw [this]; exact htr_shift R₀ (-tm) he0
    have hr₁_m : (R₁ * a_m.mat).trace.re = r₁ := by
      have : v_m = fun j => va j + (-tm) * e j := funext fun j => by dsimp [v_m]; ring
      change (R₁ * blochMat v_m).trace.re = r₁
      rw [this]; exact htr_shift R₁ (-tm) he1
    let y₀_p := (E₀ * a_p.mat).trace.re
    let y₁_p := (E₁ * a_p.mat).trace.re
    let y₀_m := (E₀ * a_m.mat).trace.re
    let y₁_m := (E₁ * a_m.mat).trace.re
    have hy₀_mix : y₀ = q * y₀_p + (1 - q) * y₀_m := by
      change (E₀ * a.mat).trace.re = _
      rw [ha_mix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul]
      simp [smul_eq_mul, y₀_p, y₀_m]
    have hy₁_mix : y₁ = q * y₁_p + (1 - q) * y₁_m := by
      change (E₁ * a.mat).trace.re = _
      rw [ha_mix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul]
      simp [smul_eq_mul, y₁_p, y₁_m]
    -- Show `G_p` and `G_m` are density matrices with `S(G_p) = S(N(a_p))`, `S(G_m) = S(N(a_m))`
    have hGp_S : matEntropy (wuGramMatrix r₀ r₁ y₀_p y₁_p) = matEntropy (N.applyMat a_p.mat) := by
      rw [← hr₀_p, ← hr₁_p]
      exact pure_gram_entropy_eq hON hE₀_psd hE₁_psd hN_eq a_p (by simp [a_p, blochDensity, blochVec_blochMat, hvp_norm])
    have hGm_S : matEntropy (wuGramMatrix r₀ r₁ y₀_m y₁_m) = matEntropy (N.applyMat a_m.mat) := by
      rw [← hr₀_m, ← hr₁_m]
      exact pure_gram_entropy_eq hON hE₀_psd hE₁_psd hN_eq a_m (by simp [a_m, blochDensity, blochVec_blochMat, hvm_norm])
    -- `wuGramMatrix` is PSD and trace 1 whenever it comes from a pure state
    have hG_dm : ∀ (ap : DensityMatrix 2), blochNormSq (blochVec ap.mat) = 1 →
        (R₀ * ap.mat).trace.re = r₀ → (R₁ * ap.mat).trace.re = r₁ →
        (wuGramMatrix r₀ r₁ (E₀ * ap.mat).trace.re (E₁ * ap.mat).trace.re).PosSemidef ∧
        (wuGramMatrix r₀ r₁ (E₀ * ap.mat).trace.re (E₁ * ap.mat).trace.re).trace = 1 := by
      intro ap _ hr0p hr1p
      have htr_N : (N.applyMat ap.mat).trace = 1 := by rw [applyMat_trace, ap.trace_one]
      have htr_eq : r₀ + (E₀ * ap.mat).trace.re + (r₁ + (E₁ * ap.mat).trace.re) = 1 := by
        have h1 : (N.applyMat ap.mat).trace =
            (K * ap.mat * Kᴴ).trace + (E₀ * ap.mat).trace + (E₁ * ap.mat).trace := by
          rw [hN_eq ap.mat, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
            smul_eq_mul, smul_eq_mul]
          have ht0 : (ketBra ψ₀ ψ₀).trace = 1 := by
            simpa [Matrix.trace, Matrix.diag, ketBra, Fin.sum_univ_two, mul_comm] using hON.1
          have ht1 : (ketBra ψ₁ ψ₁).trace = 1 := by
            simpa [Matrix.trace, Matrix.diag, ketBra, Fin.sum_univ_two, mul_comm] using hON.2.1
          rw [ht0, ht1, mul_one, mul_one]
        have hK_tr : (K * ap.mat * Kᴴ).trace = (R₀ * ap.mat).trace + (R₁ * ap.mat).trace := by
          have hKK : Kᴴ * K = R₀ + R₁ := by
            rw [← Matrix.mul_one Kᴴ, ← isOrthonormalPair_completeness hON, Matrix.mul_add]
            ext i j; simp [R₀, R₁, u₀, u₁, ketBra, Matrix.mulVec, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def]; ring
          rw [Matrix.trace_mul_cycle, hKK, Matrix.add_mul, Matrix.trace_add]
        have hre := congrArg Complex.re (htr_N.symm.trans (h1.trans (by rw [hK_tr])))
        simp only [Complex.one_re, Complex.add_re] at hre
        linarith
      have hr0_nn : 0 ≤ r₀ := by rw [← hr0p]; exact posSemidef_trace_mul_nonneg (ketBra_posSemidef u₀) ap.posSemidef
      have hr1_nn : 0 ≤ r₁ := by rw [← hr1p]; exact posSemidef_trace_mul_nonneg (ketBra_posSemidef u₁) ap.posSemidef
      have hy0_nn : 0 ≤ (E₀ * ap.mat).trace.re := posSemidef_trace_mul_nonneg hE₀_psd ap.posSemidef
      have hy1_nn : 0 ≤ (E₁ * ap.mat).trace.re := posSemidef_trace_mul_nonneg hE₁_psd ap.posSemidef
      refine ⟨?_, ?_⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by
          ext i j; rw [Matrix.conjTranspose_apply]
          fin_cases i <;> fin_cases j <;> simp [wuGramMatrix, Complex.star_def], fun x => ?_⟩
        have hre_ge : 0 ≤ (star x ⬝ᵥ (wuGramMatrix r₀ r₁ (E₀ * ap.mat).trace.re (E₁ * ap.mat).trace.re).mulVec x).re := by
          have hs0 : Real.sqrt r₀ * Real.sqrt r₀ = r₀ := Real.mul_self_sqrt hr0_nn
          have hs1 : Real.sqrt r₁ * Real.sqrt r₁ = r₁ := Real.mul_self_sqrt hr1_nn
          have hsr : Real.sqrt r₀ * Real.sqrt r₁ = Real.sqrt (r₀ * r₁) := (Real.sqrt_mul hr0_nn r₁).symm
          have hid : (star x ⬝ᵥ (wuGramMatrix r₀ r₁ (E₀ * ap.mat).trace.re (E₁ * ap.mat).trace.re).mulVec x).re =
              (Real.sqrt r₀ * (x 0).re + Real.sqrt r₁ * (x 1).re) ^ 2 +
              (Real.sqrt r₀ * (x 0).im + Real.sqrt r₁ * (x 1).im) ^ 2 +
              (E₀ * ap.mat).trace.re * ((x 0).re ^ 2 + (x 0).im ^ 2) +
              (E₁ * ap.mat).trace.re * ((x 1).re ^ 2 + (x 1).im ^ 2) := by
            simp only [dotProduct, Matrix.mulVec, wuGramMatrix, Fin.sum_univ_two, Pi.star_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
              Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
              Complex.ofReal_re, Complex.ofReal_im,
              Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_add]
            linear_combination
              -((x 0).re ^ 2 + (x 0).im ^ 2) * hs0 -
              ((x 1).re ^ 2 + (x 1).im ^ 2) * hs1 -
              2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) * hsr
          rw [hid]; positivity
        have him_eq : (star x ⬝ᵥ (wuGramMatrix r₀ r₁ (E₀ * ap.mat).trace.re (E₁ * ap.mat).trace.re).mulVec x).im = 0 := by
          simp only [dotProduct, Matrix.mulVec, wuGramMatrix, Fin.sum_univ_two, Pi.star_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im,
            Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_add]; ring
        exact Complex.nonneg_iff.mpr ⟨hre_ge, him_eq.symm⟩
      · rw [Matrix.trace_fin_two]
        dsimp only [wuGramMatrix, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]
        rw [← Complex.ofReal_add, htr_eq, Complex.ofReal_one]
    have ⟨hGp_psd, hGp_tr⟩ := hG_dm a_p (by simp [a_p, blochDensity, blochVec_blochMat, hvp_norm]) hr₀_p hr₁_p
    have ⟨hGm_psd, hGm_tr⟩ := hG_dm a_m (by simp [a_m, blochDensity, blochVec_blochMat, hvm_norm]) hr₀_m hr₁_m
    let Gp : DensityMatrix 2 := ⟨wuGramMatrix r₀ r₁ y₀_p y₁_p, hGp_psd, hGp_tr⟩
    let Gm : DensityMatrix 2 := ⟨wuGramMatrix r₀ r₁ y₀_m y₁_m, hGm_psd, hGm_tr⟩
    have hG_mix : wuGramMatrix r₀ r₁ y₀ y₁ = ((1 - q : ℝ) : ℂ) • Gm.mat + (q : ℂ) • Gp.mat := by
      change wuGramMatrix r₀ r₁ y₀ y₁ =
        ((1 - q : ℝ) : ℂ) • wuGramMatrix r₀ r₁ y₀_m y₁_m + (q : ℂ) • wuGramMatrix r₀ r₁ y₀_p y₁_p
      ext i j; fin_cases i <;> fin_cases j
      · change ((r₀ + y₀ : ℝ) : ℂ) = ((1 - q : ℝ) : ℂ) * ((r₀ + y₀_m : ℝ) : ℂ) + (q : ℂ) * ((r₀ + y₀_p : ℝ) : ℂ)
        rw [hy₀_mix]; push_cast; ring
      · change (Real.sqrt (r₀ * r₁) : ℂ) = ((1 - q : ℝ) : ℂ) * (Real.sqrt (r₀ * r₁) : ℂ) + (q : ℂ) * (Real.sqrt (r₀ * r₁) : ℂ)
        push_cast; ring
      · change (Real.sqrt (r₀ * r₁) : ℂ) = ((1 - q : ℝ) : ℂ) * (Real.sqrt (r₀ * r₁) : ℂ) + (q : ℂ) * (Real.sqrt (r₀ * r₁) : ℂ)
        push_cast; ring
      · change ((r₁ + y₁ : ℝ) : ℂ) = ((1 - q : ℝ) : ℂ) * ((r₁ + y₁_m : ℝ) : ℂ) + (q : ℂ) * ((r₁ + y₁_p : ℝ) : ℂ)
        rw [hy₁_mix]; push_cast; ring
    have hconc := matEntropy_concave Gm Gp hq0 hq1
    rw [← hG_mix] at hconc
    have hGm_mat : Gm.mat = wuGramMatrix r₀ r₁ y₀_m y₁_m := rfl
    have hGp_mat : Gp.mat = wuGramMatrix r₀ r₁ y₀_p y₁_p := rfl
    rw [hGm_mat, hGp_mat, hGm_S, hGp_S] at hconc
    let P2 : ProbDist (Fin 2) := ⟨![q, 1 - q], fun i => by fin_cases i <;> simp [hq0, sub_nonneg.mpr hq1],
      by simp [Fin.sum_univ_two]⟩
    let φ2 : Fin 2 → DensityMatrix 2 := ![a_p, a_m]
    have hroof := convexRoof_le_decomp N a P2 φ2 (by
      rw [Fin.sum_univ_two]; simpa [P2, φ2] using ha_mix)
    rw [Fin.sum_univ_two] at hroof
    simp only [P2, φ2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hroof
    linarith

/-! ### Stability Constants `k_*(λ)` and `k_one(λ)` -/

/-- Two-sided interior-Choi stability constant `k_*(λ) = 2 λ² / (3 - 4 λ + 2 λ²)`. -/
def kStar (lam : ℝ) : ℝ := 2 * lam ^ 2 / (3 - 4 * lam + 2 * lam ^ 2)

/-- One-sided baseline constant `k_one(λ) = 2 λ² / (3 + 2 λ²)`. -/
def kOne (lam : ℝ) : ℝ := 2 * lam ^ 2 / (3 + 2 * lam ^ 2)

lemma kStar_pos {lam : ℝ} (h0 : 0 < lam) : 0 < kStar lam := by
  unfold kStar
  apply div_pos (by positivity)
  nlinarith [sq_nonneg (lam - 1)]

lemma kStar_le_one_third {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 2) :
    kStar lam ≤ 1 / 3 := by
  unfold kStar
  rw [div_le_div_iff₀ (by nlinarith [sq_nonneg (lam - 1)]) (by norm_num)]
  nlinarith [sq_nonneg (lam - 1 / 2)]

/-! ### Helper: Subnormalized Partner State `b_D = Tr_A[(D ⊗ I_B) ρ]` -/

/-- Subnormalized partner matrix `b_D = Tr_A[(D ⊗ I_B) ρ] ∈ M_{dB}(ℂ)`. -/
def partnerSubstate {dB : ℕ} (D : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMatrix (2 * dB)) :
    Matrix (Fin dB) (Fin dB) ℂ :=
  partialTraceA (kronMat D (1 : Matrix (Fin dB) (Fin dB) ℂ) * ρ.mat)

lemma partnerSubstate_posSemidef {dB : ℕ} {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : D.PosSemidef)
    (ρ : DensityMatrix (2 * dB)) :
    (partnerSubstate D ρ).PosSemidef := by
  have hdB : 0 < dB := by
    by_contra h0; have hd0 : dB = 0 := by omega
    subst hd0; have htr := ρ.trace_one; simp [Matrix.trace] at htr
  -- Use `√D`: `Tr_A[(D ⊗ I) ρ] = Tr_A[(√D ⊗ I) ρ (√D ⊗ I)]`
  let U := eigenUnitary hD.isHermitian
  let S : Matrix (Fin 2) (Fin 2) ℂ :=
    U * Matrix.diagonal (fun i => (Real.sqrt (hD.isHermitian.eigenvalues i) : ℂ)) * Uᴴ
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    have hdiag : star (fun i : Fin 2 => (Real.sqrt (hD.isHermitian.eigenvalues i) : ℂ)) =
        fun i : Fin 2 => (Real.sqrt (hD.isHermitian.eigenvalues i) : ℂ) := by
      funext i; simp
    rw [hdiag]; simp [S, Matrix.mul_assoc]
  have hS_sq : S * S = D := by
    have hUl := eigenUnitary_conjTranspose_mul hD.isHermitian
    calc S * S
        = U * (Matrix.diagonal (fun i => (Real.sqrt (hD.isHermitian.eigenvalues i) : ℂ)) *
            (Uᴴ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (hD.isHermitian.eigenvalues i) : ℂ))) * Uᴴ := by
            simp [S, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hD.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
            rw [hUl, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
                Real.mul_self_sqrt (hD.eigenvalues_nonneg i)]
            · simp [hij]
      _ = D := (eigenUnitary_spectral hD.isHermitian).symm
  have hcyc : partnerSubstate D ρ =
      partialTraceA (kronMat S (1 : Matrix (Fin dB) (Fin dB) ℂ) * ρ.mat *
        (kronMat S (1 : Matrix (Fin dB) (Fin dB) ℂ))ᴴ) := by
    rw [kronMat_conjTranspose, hS_herm.eq, Matrix.conjTranspose_one]
    have hmul_kron : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin (2 * dB)) (Fin (2 * dB)) ℂ)
        (a : Fin 2) (r : Fin dB) (j : Fin (2 * dB)),
        (kronMat A (1 : Matrix (Fin dB) (Fin dB) ℂ) * X) (qubitIdx a r) j =
        ∑ b : Fin 2, A a b * X (qubitIdx b r) j := by
      intro A X a r j
      simp only [Matrix.mul_apply, kronMat, Matrix.one_apply, qubitIdx_div, qubitIdx_mod]
      let e : Fin 2 × Fin dB ≃ Fin (2 * dB) :=
        { toFun := fun p => qubitIdx p.1 p.2
          invFun := fun k => (⟨k.1 / dB, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩,
            ⟨k.1 % dB, Nat.mod_lt _ hdB⟩)
          left_inv := fun ⟨b, t⟩ => Prod.ext (Fin.ext (qubitIdx_div b t)) (Fin.ext (qubitIdx_mod b t))
          right_inv := fun k => by ext; dsimp [qubitIdx]; exact Nat.div_add_mod' k.1 dB }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single r]
      · simp [e, qubitIdx_div, qubitIdx_mod]
      · intro t _ ht
        have hne : (⟨(qubitIdx a r).1 % dB, Nat.mod_lt _ hdB⟩ : Fin dB) ≠
            ⟨(qubitIdx b t).1 % dB, Nat.mod_lt _ hdB⟩ := fun h => ht (by
          ext; simpa [qubitIdx_mod] using (congrArg Fin.val h).symm)
        simp only [e, Equiv.coe_fn_mk, Matrix.of_apply]
        rw [if_neg hne, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hkron_mul : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin (2 * dB)) (Fin (2 * dB)) ℂ)
        (i : Fin (2 * dB)) (a : Fin 2) (s : Fin dB),
        (X * kronMat A (1 : Matrix (Fin dB) (Fin dB) ℂ)) i (qubitIdx a s) =
        ∑ c : Fin 2, X i (qubitIdx c s) * A c a := by
      intro A X i a s
      simp only [Matrix.mul_apply, kronMat, Matrix.one_apply, qubitIdx_div, qubitIdx_mod]
      let e : Fin 2 × Fin dB ≃ Fin (2 * dB) :=
        { toFun := fun p => qubitIdx p.1 p.2
          invFun := fun k => (⟨k.1 / dB, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩,
            ⟨k.1 % dB, Nat.mod_lt _ hdB⟩)
          left_inv := fun ⟨b, t⟩ => Prod.ext (Fin.ext (qubitIdx_div b t)) (Fin.ext (qubitIdx_mod b t))
          right_inv := fun k => by ext; dsimp [qubitIdx]; exact Nat.div_add_mod' k.1 dB }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single s]
      · simp [e, qubitIdx_div, qubitIdx_mod]
      · intro t _ ht
        have hne : (⟨(qubitIdx c t).1 % dB, Nat.mod_lt _ hdB⟩ : Fin dB) ≠
            ⟨(qubitIdx a s).1 % dB, Nat.mod_lt _ hdB⟩ := fun h => ht (by
          ext; simpa [qubitIdx_mod] using congrArg Fin.val h)
        simp only [e, Equiv.coe_fn_mk, Matrix.of_apply]
        rw [if_neg hne, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext r s
    simp only [partnerSubstate, partialTraceA, Matrix.of_apply]
    have hidx : ∀ (a : Fin 2) (t : Fin dB),
        (⟨a.1 * dB + t.1, by nlinarith [a.2, t.2]⟩ : Fin (2 * dB)) = qubitIdx a t := fun _ _ => rfl
    simp_rw [hidx, hkron_mul, hmul_kron]
    rw [← hS_sq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [hcyc]
  exact partialTraceA_posSemidef (ρ.posSemidef.mul_mul_conjTranspose_same _)

lemma partnerSubstate_trace {dB : ℕ} (D : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMatrix (2 * dB)) :
    (partnerSubstate D ρ).trace = (D * (marginalA ρ).mat).trace := by
  have hdB : 0 < dB := by
    by_contra h0; have hd0 : dB = 0 := by omega
    subst hd0; have htr := ρ.trace_one; simp [Matrix.trace] at htr
  have hmul_kron : ∀ (a : Fin 2) (r : Fin dB),
      (kronMat D (1 : Matrix (Fin dB) (Fin dB) ℂ) * ρ.mat) (qubitIdx a r) (qubitIdx a r) =
      ∑ b : Fin 2, D a b * ρ.mat (qubitIdx b r) (qubitIdx a r) := by
    intro a r
    simp only [Matrix.mul_apply, kronMat, Matrix.one_apply, qubitIdx_div, qubitIdx_mod]
    let e : Fin 2 × Fin dB ≃ Fin (2 * dB) :=
      { toFun := fun p => qubitIdx p.1 p.2
        invFun := fun k => (⟨k.1 / dB, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩,
          ⟨k.1 % dB, Nat.mod_lt _ hdB⟩)
        left_inv := fun ⟨b, t⟩ => Prod.ext (Fin.ext (qubitIdx_div b t)) (Fin.ext (qubitIdx_mod b t))
        right_inv := fun k => by ext; dsimp [qubitIdx]; exact Nat.div_add_mod' k.1 dB }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single r]
    · simp [e, qubitIdx_div, qubitIdx_mod]
    · intro t _ ht
      have hne : (⟨(qubitIdx a r).1 % dB, Nat.mod_lt _ hdB⟩ : Fin dB) ≠
          ⟨(qubitIdx b t).1 % dB, Nat.mod_lt _ hdB⟩ := fun h => ht (by
        ext; simpa [qubitIdx_mod] using (congrArg Fin.val h).symm)
      simp only [e, Equiv.coe_fn_mk, Matrix.of_apply]
      rw [if_neg hne, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [partnerSubstate, marginalA, Matrix.trace, Matrix.diag, partialTraceA, partialTraceB,
    Matrix.of_apply, Matrix.mul_apply]
  change (∑ r : Fin dB, ∑ a : Fin 2,
      (kronMat D (1 : Matrix (Fin dB) (Fin dB) ℂ) * ρ.mat) (qubitIdx a r) (qubitIdx a r)) = _
  simp_rw [hmul_kron, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  rfl

lemma partnerSubstate_add {dB : ℕ} (D₁ D₂ : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMatrix (2 * dB)) :
    partnerSubstate (D₁ + D₂) ρ = partnerSubstate D₁ ρ + partnerSubstate D₂ ρ := by
  ext r s
  simp only [partnerSubstate, partialTraceA, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    kronMat, add_mul, Finset.sum_add_distrib]

lemma partnerSubstate_smul {dB : ℕ} (c : ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : DensityMatrix (2 * dB)) :
    partnerSubstate (c • D) ρ = c • partnerSubstate D ρ := by
  ext r s
  simp only [partnerSubstate, partialTraceA, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
    kronMat, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma partnerSubstate_one {dB : ℕ} (ρ : DensityMatrix (2 * dB)) :
    partnerSubstate 1 ρ = (marginalB ρ).mat := by
  have hdB : 0 < dB := by
    by_contra h0; have hd0 : dB = 0 := by omega
    subst hd0; have htr := ρ.trace_one; simp [Matrix.trace] at htr
  have h1 : kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin dB) (Fin dB) ℂ) = 1 := by
    ext i j
    rcases qubitIdx_surj i with ⟨a, r, rfl⟩
    rcases qubitIdx_surj j with ⟨b, s, rfl⟩
    simp only [kronMat, Matrix.of_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hrs : r = s
      · subst hrs; simp
      · have hne : qubitIdx a r ≠ qubitIdx a s := fun h => hrs (by
          have := congrArg (fun k : Fin (2 * dB) => k.1 % dB) h
          have hm1 : (qubitIdx a r).1 % dB = r.1 := qubitIdx_mod a r
          have hm2 : (qubitIdx a s).1 % dB = s.1 := qubitIdx_mod a s
          ext; omega)
        rw [if_neg hne]
        have hmod_ne : (⟨(qubitIdx a r).1 % dB, Nat.mod_lt _ hdB⟩ : Fin dB) ≠
            ⟨(qubitIdx a s).1 % dB, Nat.mod_lt _ hdB⟩ := fun h => hrs (by
          ext; simpa [qubitIdx_mod] using congrArg Fin.val h)
        rw [if_neg hmod_ne, mul_zero]
    · have hne : qubitIdx a r ≠ qubitIdx b s := fun h => hab (by
        have := congrArg (fun k : Fin (2 * dB) => k.1 / dB) h
        have hd1 : (qubitIdx a r).1 / dB = a.1 := qubitIdx_div a r
        have hd2 : (qubitIdx b s).1 / dB = b.1 := qubitIdx_div b s
        ext; omega)
      rw [if_neg hne]
      have hdiv_ne : (⟨(qubitIdx a r).1 / dB, Nat.div_lt_of_lt_mul (by linarith [(qubitIdx a r).2])⟩ : Fin 2) ≠
          ⟨(qubitIdx b s).1 / dB, Nat.div_lt_of_lt_mul (by linarith [(qubitIdx b s).2])⟩ := fun h => hab (by
        ext; simpa [qubitIdx_div] using congrArg Fin.val h)
      rw [if_neg hdiv_ne, zero_mul]
  simp [partnerSubstate, marginalB, h1]

/-! ### Theorem 1(a): Asymmetric Diagonal Reserve & `k_*(λ)` Bipartite Surplus -/

/-- **Theorem 1(a), Part 1 (Asymmetric diagonal reserve):**
Under Assumption 1, in any Lemma 1 decomposition `N(X) = K X Kᴴ + ∑_i Tr(E_i X) |ψ_i⟩⟨ψ_i|`
with `E_i ≥ λ_i I₂` (`λ_i ≥ 0`), `g_{N,M}(ρ) ≥ (λ₀ + λ₁) h_M(b)`. -/
theorem theorem1a_asymmetric_reserve (hWu : WuBlockEntropyInequality)
    {dB dB' : ℕ} (N : QuantumChannel 2 2) (M : QuantumChannel dB dB')
    (ρ : DensityMatrix (2 * dB))
    {ψ₀ ψ₁ : Fin 2 → ℂ} {K E₀ E₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hON : IsOrthonormalPair ψ₀ ψ₁)
    (hE₀_psd : E₀.PosSemidef) (hE₁_psd : E₁.PosSemidef)
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam₁ : 0 ≤ lam₁)
    (hE₀_ge : (E₀ - (lam₀ : ℂ) • 1).PosSemidef)
    (hE₁_ge : (E₁ - (lam₁ : ℂ) • 1).PosSemidef)
    (htp : Kᴴ * K + E₀ + E₁ = 1)
    (hN_eq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      N.applyMat X = K * X * Kᴴ + (E₀ * X).trace • ketBra ψ₀ ψ₀ + (E₁ * X).trace • ketBra ψ₁ ψ₁) :
    (lam₀ + lam₁) * constrainedHolevo M (marginalB ρ) ≤ additivitySurplus N M ρ := by
  let a := marginalA ρ
  let b := marginalB ρ
  let ω : DensityMatrix (2 * dB') := tensorChannelApplyDensity N M ρ
  let u₀ := Kᴴ.mulVec ψ₀
  let u₁ := Kᴴ.mulVec ψ₁
  let R₀ := ketBra u₀ u₀
  let R₁ := ketBra u₁ u₁
  let bR₀ := partnerSubstate R₀ ρ
  let bR₁ := partnerSubstate R₁ ρ
  let bE₀ := partnerSubstate E₀ ρ
  let bE₁ := partnerSubstate E₁ ρ
  -- Define `H := (K ⊗ I_{B'}) (id_2 ⊗ M)(ρ) (Kᴴ ⊗ I_{B'})` and `W_i := M(b_{E_i})`
  let idMρ := (tensorChannelApplyDensity (idChannel 2) M ρ).mat
  have hidMρ_psd : idMρ.PosSemidef := (tensorChannelApplyDensity (idChannel 2) M ρ).posSemidef
  let KI : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ := kronMat K 1
  let H : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ := KI * idMρ * KIᴴ
  have hH_psd : H.PosSemidef := hidMρ_psd.mul_mul_conjTranspose_same KI
  let W₀ : Matrix (Fin dB') (Fin dB') ℂ := M.applyMat bE₀
  let W₁ : Matrix (Fin dB') (Fin dB') ℂ := M.applyMat bE₁
  have hW₀_psd : W₀.PosSemidef := applyMat_posSemidef M (partnerSubstate_posSemidef hE₀_psd ρ)
  have hW₁_psd : W₁.PosSemidef := applyMat_posSemidef M (partnerSubstate_posSemidef hE₁_psd ρ)
  have hptA_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin (2 * dB)) (Fin (2 * dB)) ℂ),
      partialTraceA (∑ i ∈ s, f i) = ∑ i ∈ s, partialTraceA (f i) := by
    intro ι s f; ext r c
    simp only [partialTraceA, Matrix.of_apply, Matrix.sum_apply]
    exact Finset.sum_comm
  -- Helper: `(N ⊗ M)(ρ) = H + |ψ₀⟩⟨ψ₀| ⊗ M(b_{E₀}) + |ψ₁⟩⟨ψ₁| ⊗ M(b_{E₁})`
  have hω_decomp : ω.mat = H + kronMat (ketBra ψ₀ ψ₀) W₀ + kronMat (ketBra ψ₁ ψ₁) W₁ := by
    have hstep : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin dB) (Fin dB) ℂ),
        tensorChannelApply N M (kronMat X Y) =
          KI * tensorChannelApply (idChannel 2) M (kronMat X Y) * KIᴴ +
          kronMat (ketBra ψ₀ ψ₀) (M.applyMat (partialTraceA (kronMat E₀ 1 * kronMat X Y))) +
          kronMat (ketBra ψ₁ ψ₁) (M.applyMat (partialTraceA (kronMat E₁ 1 * kronMat X Y))) := by
      intro X Y
      rw [tensorChannelApply_kron, tensorChannelApply_kron, idChannel_apply, hN_eq X]
      rw [kronMat_add_left, kronMat_add_left, kronMat_smul_left, kronMat_smul_left]
      have hK_kron : KI * kronMat X (M.applyMat Y) * KIᴴ = kronMat (K * X * Kᴴ) (M.applyMat Y) := by
        dsimp only [KI]
        rw [kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul, kronMat_mul,
          Matrix.one_mul, Matrix.mul_one]
      have hE_kron : ∀ (E : Matrix (Fin 2) (Fin 2) ℂ),
          M.applyMat (partialTraceA (kronMat E (1 : Matrix (Fin dB) (Fin dB) ℂ) * kronMat X Y)) =
          (E * X).trace • M.applyMat Y := by
        intro E
        rw [kronMat_mul, Matrix.one_mul, partialTraceA_kronMat, applyMat_smul]
      rw [hK_kron, hE_kron E₀, hE_kron E₁, kronMat_smul_right, kronMat_smul_right]
    -- Extend by linearity over `ρ.mat = ∑_{i,j} |i⟩⟨j| ⊗ ρ_{ij}`
    change tensorChannelApply N M ρ.mat = _
    conv_lhs => rw [bipartite_mat_decomp ρ.mat]
    rw [tensorChannelApply_sum]
    simp_rw [tensorChannelApply_sum, hstep]
    have hidM_sum : idMρ = ∑ i : Fin 2, ∑ j : Fin 2,
        tensorChannelApply (idChannel 2) M (kronMat (Matrix.single i j 1) (bipartiteBlock ρ.mat i j)) := by
      change tensorChannelApply (idChannel 2) M ρ.mat = _
      conv_lhs => rw [bipartite_mat_decomp ρ.mat]
      rw [tensorChannelApply_sum]; simp_rw [tensorChannelApply_sum]
    have hbE_sum : ∀ (E : Matrix (Fin 2) (Fin 2) ℂ),
        M.applyMat (partnerSubstate E ρ) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          M.applyMat (partialTraceA (kronMat E (1 : Matrix (Fin dB) (Fin dB) ℂ) *
            kronMat (Matrix.single i j 1) (bipartiteBlock ρ.mat i j))) := by
      intro E; dsimp only [partnerSubstate]
      conv_lhs => rw [bipartite_mat_decomp ρ.mat]
      rw [Matrix.mul_sum]; simp_rw [Matrix.mul_sum, hptA_sum, applyMat_sum]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · congr 1
      · dsimp only [H]; rw [hidM_sum, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
      · dsimp only [W₀]; rw [hbE_sum E₀, kronMat_sum_right]
        refine Finset.sum_congr rfl fun i _ => by rw [kronMat_sum_right]
    · dsimp only [W₁]; rw [hbE_sum E₁, kronMat_sum_right]
      refine Finset.sum_congr rfl fun i _ => by rw [kronMat_sum_right]
  -- Compute diagonal blocks `H₀₀ = M(b_{R₀})` and `H₁₁ = M(b_{R₁})`
  have hH_diag : ∀ (ψ : Fin 2 → ℂ),
      blockDiagElem ψ H = M.applyMat (partnerSubstate (ketBra (Kᴴ.mulVec ψ) (Kᴴ.mulVec ψ)) ρ) := by
    intro ψ
    have hstep : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin dB) (Fin dB) ℂ),
        blockDiagElem ψ (KI * tensorChannelApply (idChannel 2) M (kronMat X Y) * KIᴴ) =
        M.applyMat (partialTraceA (kronMat (ketBra (Kᴴ.mulVec ψ) (Kᴴ.mulVec ψ))
          (1 : Matrix (Fin dB) (Fin dB) ℂ) * kronMat X Y)) := by
      intro X Y
      rw [tensorChannelApply_kron, idChannel_apply]
      conv_rhs => rw [kronMat_mul, Matrix.one_mul, partialTraceA_kronMat, applyMat_smul]
      have hK_kron : KI * kronMat X (M.applyMat Y) * KIᴴ = kronMat (K * X * Kᴴ) (M.applyMat Y) := by
        dsimp only [KI]
        rw [kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul, kronMat_mul,
          Matrix.one_mul, Matrix.mul_one]
      rw [hK_kron]
      have hhdB' : 0 < dB' := by
        by_contra h0; have hd0 : dB' = 0 := by omega
        subst hd0; have htr := ω.trace_one; simp [Matrix.trace] at htr
      ext r s
      simp only [blockDiagElem, Matrix.of_apply, kronMat, Matrix.smul_apply, smul_eq_mul]
      have hidx_div : ∀ (a : Fin 2) (t : Fin dB'),
          (⟨(a.1 * dB' + t.1) / dB', Nat.div_lt_of_lt_mul (by nlinarith [a.2, t.2])⟩ : Fin 2) = a :=
        fun a t => Fin.ext (qubitIdx_div a t)
      have hidx_mod : ∀ (a : Fin 2) (t : Fin dB'),
          (⟨(a.1 * dB' + t.1) % dB', Nat.mod_lt _ hhdB'⟩ : Fin dB') = t :=
        fun a t => Fin.ext (qubitIdx_mod a t)
      simp_rw [hidx_div, hidx_mod]
      have hcoeff : ∑ a : Fin 2, ∑ b : Fin 2, star (ψ a) * ((K * X * Kᴴ) a b * M.applyMat Y r s) * ψ b =
          (ketBra (Kᴴ.mulVec ψ) (Kᴴ.mulVec ψ) * X).trace * M.applyMat Y r s := by
        simp only [ketBra, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two, Complex.star_def,
          map_add, map_mul, Complex.conj_conj]; ring
      exact hcoeff
    have hblock_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ),
        blockDiagElem ψ (∑ i ∈ s, f i) = ∑ i ∈ s, blockDiagElem ψ (f i) := by
      intro ι s f; ext r c
      simp only [blockDiagElem, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    change blockDiagElem ψ (KI * tensorChannelApply (idChannel 2) M ρ.mat * KIᴴ) =
      M.applyMat (partialTraceA (kronMat (ketBra (Kᴴ.mulVec ψ) (Kᴴ.mulVec ψ)) 1 * ρ.mat))
    conv_lhs => rw [bipartite_mat_decomp ρ.mat]
    conv_rhs => rw [bipartite_mat_decomp ρ.mat]
    rw [tensorChannelApply_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum]
    simp_rw [tensorChannelApply_sum, Matrix.mul_sum, Matrix.sum_mul, hblock_sum,
      hptA_sum, applyMat_sum, hstep]
  -- Apply Assumption 1 (Wu's inequality)
  have hwu := hWu ψ₀ ψ₁ hON ω H W₀ W₁ hH_psd hW₀_psd hW₁_psd hω_decomp
  dsimp only at hwu
  rw [hH_diag ψ₀, hH_diag ψ₁] at hwu
  -- Trace identifications
  have hr₀_eq : (M.applyMat bR₀).trace.re = (R₀ * a.mat).trace.re := by
    rw [applyMat_trace, partnerSubstate_trace]
  have hr₁_eq : (M.applyMat bR₁).trace.re = (R₁ * a.mat).trace.re := by
    rw [applyMat_trace, partnerSubstate_trace]
  have hy₀_eq : W₀.trace.re = (E₀ * a.mat).trace.re := by
    dsimp only [W₀]; rw [applyMat_trace, partnerSubstate_trace]
  have hy₁_eq : W₁.trace.re = (E₁ * a.mat).trace.re := by
    dsimp only [W₁]; rw [applyMat_trace, partnerSubstate_trace]
  -- Step 1: `S(G) ≥ F_N(a)`
  have hSG : convexRoof N a ≤ matEntropy (wuGramMatrix (M.applyMat bR₀).trace.re
      (M.applyMat bR₁).trace.re W₀.trace.re W₁.trace.re) := by
    rw [hr₀_eq, hr₁_eq, hy₀_eq, hy₁_eq]
    exact gram_entropy_ge_convexRoof hON hE₀_psd hE₁_psd hN_eq a
  -- Step 2: Split `E_i = λ_i I₂ + Ẽ_i` and apply `scaledEntropy_add_ge`
  let E₀t := E₀ - (lam₀ : ℂ) • 1
  let E₁t := E₁ - (lam₁ : ℂ) • 1
  have hW₀_split : W₀ = (lam₀ : ℂ) • M.applyMat b.mat + M.applyMat (partnerSubstate E₀t ρ) := by
    dsimp only [W₀, bE₀, E₀t]
    have hE : E₀ = (lam₀ : ℂ) • 1 + (E₀ - (lam₀ : ℂ) • 1) := by abel
    conv_lhs => rw [hE]
    rw [partnerSubstate_add, partnerSubstate_smul, partnerSubstate_one, applyMat_add, applyMat_smul]
  have hW₁_split : W₁ = (lam₁ : ℂ) • M.applyMat b.mat + M.applyMat (partnerSubstate E₁t ρ) := by
    dsimp only [W₁, bE₁, E₁t]
    have hE : E₁ = (lam₁ : ℂ) • 1 + (E₁ - (lam₁ : ℂ) • 1) := by abel
    conv_lhs => rw [hE]
    rw [partnerSubstate_add, partnerSubstate_smul, partnerSubstate_one, applyMat_add, applyMat_smul]
  have hMb_psd : (M.applyMat b.mat).PosSemidef := applyMat_posSemidef M b.posSemidef
  let hMb_dm : DensityMatrix dB' := ⟨M.applyMat b.mat, hMb_psd, by rw [applyMat_trace, b.trace_one]⟩
  have hW₀_ge : lam₀ * matEntropy (M.applyMat b.mat) +
      scaledEntropy (M.applyMat (partnerSubstate E₀t ρ)) ≤ scaledEntropy W₀ := by
    rw [hW₀_split]
    have h := scaledEntropy_add_ge (hMb_psd.smul (Complex.zero_le_real.mpr hlam₀))
      (applyMat_posSemidef M (partnerSubstate_posSemidef hE₀_ge ρ))
    have hsm : scaledEntropy ((lam₀ : ℂ) • M.applyMat b.mat) = lam₀ * matEntropy (M.applyMat b.mat) :=
      scaledEntropy_smul_density hlam₀ hMb_dm
    rwa [hsm] at h
  have hW₁_ge : lam₁ * matEntropy (M.applyMat b.mat) +
      scaledEntropy (M.applyMat (partnerSubstate E₁t ρ)) ≤ scaledEntropy W₁ := by
    rw [hW₁_split]
    have h := scaledEntropy_add_ge (hMb_psd.smul (Complex.zero_le_real.mpr hlam₁))
      (applyMat_posSemidef M (partnerSubstate_posSemidef hE₁_ge ρ))
    have hsm : scaledEntropy ((lam₁ : ℂ) • M.applyMat b.mat) = lam₁ * matEntropy (M.applyMat b.mat) :=
      scaledEntropy_smul_density hlam₁ hMb_dm
    rwa [hsm] at h
  -- Step 3: Remaining four subnormalized partner states sum to `(1 - λ₀ - λ₁) b`
  have hKK : Kᴴ * K = R₀ + R₁ := by
    rw [← Matrix.mul_one Kᴴ, ← isOrthonormalPair_completeness hON, Matrix.mul_add]
    ext i j; simp [R₀, R₁, u₀, u₁, ketBra, Matrix.mulVec, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def]; ring
  have hrem_mat : R₀ + R₁ + E₀t + E₁t = ((1 - lam₀ - lam₁ : ℝ) : ℂ) • 1 := by
    dsimp only [E₀t, E₁t]
    have : R₀ + R₁ + (E₀ - (lam₀ : ℂ) • 1) + (E₁ - (lam₁ : ℂ) • 1) =
        (Kᴴ * K + E₀ + E₁) - (lam₀ : ℂ) • 1 - (lam₁ : ℂ) • 1 := by rw [hKK]; abel
    rw [this, htp]
    ext i j; simp [Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hrem_sub : bR₀ + bR₁ + partnerSubstate E₀t ρ + partnerSubstate E₁t ρ =
      ((1 - lam₀ - lam₁ : ℝ) : ℂ) • b.mat := by
    rw [← partnerSubstate_add, ← partnerSubstate_add, ← partnerSubstate_add, hrem_mat,
      partnerSubstate_smul, partnerSubstate_one]
  let w : Fin 4 → Matrix (Fin dB) (Fin dB) ℂ :=
    ![bR₀, bR₁, partnerSubstate E₀t ρ, partnerSubstate E₁t ρ]
  have hw_psd : ∀ i : Fin 4, (w i).PosSemidef := fun i => by
    fin_cases i
    · exact partnerSubstate_posSemidef (ketBra_posSemidef u₀) ρ
    · exact partnerSubstate_posSemidef (ketBra_posSemidef u₁) ρ
    · exact partnerSubstate_posSemidef hE₀_ge ρ
    · exact partnerSubstate_posSemidef hE₁_ge ρ
  let c : ℝ := 1 - lam₀ - lam₁
  have hc_sum : ∑ i : Fin 4, (w i).trace.re = c := by
    have htr := congrArg (fun X : Matrix (Fin dB) (Fin dB) ℂ => X.trace.re) hrem_sub
    simp only [Matrix.trace_add, Matrix.trace_smul, b.trace_one, smul_eq_mul, mul_one,
      Complex.add_re, Complex.ofReal_re] at htr
    rw [Fin.sum_univ_four]
    simpa [w, c, add_assoc] using htr
  have hc_nn : 0 ≤ c := by
    rw [← hc_sum]
    exact Finset.sum_nonneg fun i _ => posSemidef_trace_re_nonneg (hw_psd i)
  have hrem_ge : c * convexRoof M b ≤
      scaledEntropy (M.applyMat bR₀) + scaledEntropy (M.applyMat bR₁) +
      scaledEntropy (M.applyMat (partnerSubstate E₀t ρ)) +
      scaledEntropy (M.applyMat (partnerSubstate E₁t ρ)) := by
    by_cases hc0 : c = 0
    · rw [hc0, zero_mul]
      have hnn : ∀ i : Fin 4, 0 ≤ scaledEntropy (M.applyMat (w i)) := fun i => by
        unfold scaledEntropy; split_ifs with h
        · exact le_refl 0
        · have hpos : 0 < (M.applyMat (w i)).trace.re := lt_of_not_ge h
          have hMwi := applyMat_posSemidef M (hw_psd i)
          exact mul_nonneg (le_of_lt hpos) (matEntropy_nonneg_of_posSemidef_trace_one
            (hMwi.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hpos))))
            (by
              rw [Matrix.trace_smul, smul_eq_mul]
              conv_lhs => arg 2; rw [posSemidef_trace_eq_re hMwi]
              rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hpos), Complex.ofReal_one]))
      have := add_nonneg (add_nonneg (add_nonneg (hnn 0) (hnn 1)) (hnn 2)) (hnn 3)
      simpa [w] using this
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
      let P4 : ProbDist (Fin 4) :=
        { pmf := fun i => (w i).trace.re / c
          nonneg := fun i => div_nonneg (posSemidef_trace_re_nonneg (hw_psd i)) (le_of_lt hc_pos)
          sum_one := by rw [← Finset.sum_div, hc_sum, div_self (ne_of_gt hc_pos)] }
      let φ4 : Fin 4 → DensityMatrix dB := fun i =>
        if h : (w i).trace.re ≤ 0 then b
        else
          { mat := ((((w i).trace.re)⁻¹ : ℝ) : ℂ) • w i
            posSemidef := (hw_psd i).smul (Complex.zero_le_real.mpr
              (inv_nonneg.mpr (le_of_lt (lt_of_not_ge h))))
            trace_one := by
              have hpos : 0 < (w i).trace.re := lt_of_not_ge h
              rw [Matrix.trace_smul, smul_eq_mul]
              conv_lhs => arg 2; rw [posSemidef_trace_eq_re (hw_psd i)]
              rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hpos), Complex.ofReal_one] }
      have hdecomp : b.mat = ∑ i : Fin 4, (P4.pmf i : ℂ) • (φ4 i).mat := by
        have hterm : ∀ i : Fin 4, (P4.pmf i : ℂ) • (φ4 i).mat = (((c⁻¹ : ℝ) : ℂ) • w i) := by
          intro i
          by_cases h : (w i).trace.re ≤ 0
          · have hz : (w i).trace.re = 0 := le_antisymm h (posSemidef_trace_re_nonneg (hw_psd i))
            have hwz : w i = 0 := posSemidef_eq_zero_of_trace_re_eq_zero (hw_psd i) hz
            simp [P4, hz, hwz]
          · have hpos : 0 < (w i).trace.re := lt_of_not_ge h
            simp only [P4, φ4, dif_neg h, smul_smul, ← Complex.ofReal_mul]
            congr 2; field_simp [ne_of_gt hpos, ne_of_gt hc_pos]
        simp_rw [hterm, ← Finset.smul_sum]
        have hsum4 : ∑ i : Fin 4, w i = ((c : ℝ) : ℂ) • b.mat := by
          rw [Fin.sum_univ_four]; simpa [w, c, add_assoc] using hrem_sub
        rw [hsum4, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hc_pos),
          Complex.ofReal_one, one_smul]
      have hroof := convexRoof_le_decomp M b P4 φ4 hdecomp
      have hmul := mul_le_mul_of_nonneg_left hroof (le_of_lt hc_pos)
      rw [Finset.mul_sum] at hmul
      have hterm_eq : ∀ i : Fin 4, c * (P4.pmf i * matEntropy (M.applyMat (φ4 i).mat)) =
          scaledEntropy (M.applyMat (w i)) := by
        intro i
        unfold scaledEntropy
        rw [applyMat_trace]
        by_cases h : (w i).trace.re ≤ 0
        · have hz : (w i).trace.re = 0 := le_antisymm h (posSemidef_trace_re_nonneg (hw_psd i))
          simp [P4, hz]
        · have hpos : 0 < (w i).trace.re := lt_of_not_ge h
          rw [if_neg h]
          simp only [P4, φ4, dif_neg h, applyMat_smul]
          have : c * ((w i).trace.re / c * matEntropy (((((w i).trace.re)⁻¹ : ℝ) : ℂ) • M.applyMat (w i))) =
              (w i).trace.re * matEntropy (((((w i).trace.re)⁻¹ : ℝ) : ℂ) • M.applyMat (w i)) := by
            field_simp [ne_of_gt hc_pos]
          exact this
      simp_rw [hterm_eq] at hmul
      rw [Fin.sum_univ_four] at hmul
      simpa [w, add_assoc] using hmul
  -- Combine all bounds
  unfold additivitySurplus constrainedHolevo
  change (lam₀ + lam₁) * (matEntropy (M.applyMat b.mat) - convexRoof M b) ≤
    matEntropy ω.mat - convexRoof N a - convexRoof M b
  dsimp only [c] at hrem_ge
  linarith

/-- **Theorem 1(a), Part 2 (Partner-independent `k_*(λ)` surplus):**
Under Assumption 1, for every qubit channel `N` with `λ = λ_min(J_N) ∈ (0, 1/2]` and every
partner channel `M` and bipartite state `ρ`,
`g_{N,M}(ρ) ≥ 2 λ h_M(b)` and `g_{N,M}(ρ) ≥ k_*(λ) h_N(a)`. -/
theorem theorem1a_kstar_surplus (hWu : WuBlockEntropyInequality)
    {dB dB' : ℕ} (N : QuantumChannel 2 2) (M : QuantumChannel dB dB')
    (ρ : DensityMatrix (2 * dB)) (hlam_pos : 0 < choiMinEig N) :
    2 * choiMinEig N * constrainedHolevo M (marginalB ρ) ≤ additivitySurplus N M ρ ∧
    kStar (choiMinEig N) * constrainedHolevo N (marginalA ρ) ≤ additivitySurplus N M ρ := by
  set lam := choiMinEig N
  have hlam_le : lam ≤ 1 / 2 := choiMinEig_le_half N
  rcases qubit_rank1_normal_form N with
    ⟨ψ₀, ψ₁, K, E₀, E₁, hON, hE₀_psd, hE₁_psd, hE₀_ge, hE₁_ge, htp, hN_eq⟩
  have h2lam : 2 * lam * constrainedHolevo M (marginalB ρ) ≤ additivitySurplus N M ρ := by
    have h := theorem1a_asymmetric_reserve hWu N M ρ hON hE₀_psd hE₁_psd
      (le_of_lt hlam_pos) (le_of_lt hlam_pos) hE₀_ge hE₁_ge htp hN_eq
    linarith
  refine ⟨h2lam, ?_⟩
  -- Combine with Lemma 2 (`pauli_dephasing_resolvent_bound`) and conservation identity
  let ω : DensityMatrix (2 * dB') := tensorChannelApplyDensity N M ρ
  have hI : quantumMutualInfo ω ≤ (3 * (1 - lam) / lam) * constrainedHolevo M (marginalB ρ) :=
    pauli_dephasing_resolvent_bound N M ρ hlam_pos
  -- Conservation identity: `h_N(a) + h_M(b) = g_{N,M}(ρ) + I(A:B')_ω`
  have hcons : constrainedHolevo N (marginalA ρ) + constrainedHolevo M (marginalB ρ) =
      additivitySurplus N M ρ + quantumMutualInfo ω := by
    unfold constrainedHolevo additivitySurplus quantumMutualInfo
    have hA : vonNeumannEntropy (marginalA ω) = matEntropy (N.applyMat (marginalA ρ).mat) := by
      rw [← matEntropy_eq_vonNeumannEntropy]
      change matEntropy (partialTraceB (tensorChannelApply N M ρ.mat)) = _
      rw [partialTraceB_tensorChannelApply]
    have hB : vonNeumannEntropy (marginalB ω) = matEntropy (M.applyMat (marginalB ρ).mat) := by
      rw [← matEntropy_eq_vonNeumannEntropy]
      change matEntropy (partialTraceA (tensorChannelApply N M ρ.mat)) = _
      rw [partialTraceA_tensorChannelApply]
    have hω : vonNeumannEntropy ω = matEntropy (tensorChannelApply N M ρ.mat) :=
      (matEntropy_eq_vonNeumannEntropy ω).symm
    rw [hA, hB, hω]; ring
  have hcoeff_pos : 0 < 3 - 4 * lam := by linarith
  have hden_pos : 0 < 3 - 4 * lam + 2 * lam ^ 2 := by nlinarith [sq_nonneg (lam - 1)]
  -- Eliminate `h_M(b)` using `2 λ h_M(b) ≤ g`
  have hhN_le : constrainedHolevo N (marginalA ρ) ≤
      (3 - 4 * lam + 2 * lam ^ 2) / (2 * lam ^ 2) * additivitySurplus N M ρ := by
    have h1 : constrainedHolevo N (marginalA ρ) ≤
        additivitySurplus N M ρ + ((3 - 4 * lam) / lam) * constrainedHolevo M (marginalB ρ) := by
      have hdiff : (3 * (1 - lam) / lam) * constrainedHolevo M (marginalB ρ) -
          constrainedHolevo M (marginalB ρ) =
          ((3 - 4 * lam) / lam) * constrainedHolevo M (marginalB ρ) := by
        rw [← sub_one_mul]; congr 1; field_simp [ne_of_gt hlam_pos]; ring
      linarith [hcons, hI, hdiff]
    have h2 : ((3 - 4 * lam) / lam) * constrainedHolevo M (marginalB ρ) ≤
        ((3 - 4 * lam) / (2 * lam ^ 2)) * additivitySurplus N M ρ := by
      have hfac : (3 - 4 * lam) / lam = (3 - 4 * lam) / (2 * lam ^ 2) * (2 * lam) := by
        field_simp [ne_of_gt hlam_pos]
      rw [hfac, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2lam (div_nonneg (le_of_lt hcoeff_pos) (by positivity))
    have h3 : additivitySurplus N M ρ + ((3 - 4 * lam) / (2 * lam ^ 2)) * additivitySurplus N M ρ =
        (3 - 4 * lam + 2 * lam ^ 2) / (2 * lam ^ 2) * additivitySurplus N M ρ := by
      rw [← one_add_mul]; congr 1; field_simp [ne_of_gt hlam_pos]; ring
    linarith
  unfold kStar
  have hk_nn : 0 ≤ 2 * lam ^ 2 / (3 - 4 * lam + 2 * lam ^ 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hhN_le hk_nn
  have hcancel : (2 * lam ^ 2 / (3 - 4 * lam + 2 * lam ^ 2)) *
      ((3 - 4 * lam + 2 * lam ^ 2) / (2 * lam ^ 2)) = 1 := by
    have h1 : (2 * lam ^ 2 : ℝ) ≠ 0 := by positivity
    have h2 : (3 - 4 * lam + 2 * lam ^ 2 : ℝ) ≠ 0 := ne_of_gt hden_pos
    field_simp [h1, h2]; exact div_self (by linarith)
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

/-! ### Table II: Exact Rational Constants and Outward-Rounded Lower Bounds -/

/-- **Table II:** Exact rational values of `k_one(λ)`, `k_*(λ)`, and `k_*(λ)/k_one(λ)`
together with all outward-rounded decimal lower bounds reported in Table II. -/
theorem table2_constants :
    -- Row 1: λ = 1/20
    (kOne (1/20) = 1/601 ∧ (0.001663 : ℝ) ≤ kOne (1/20) ∧
     kStar (1/20) = 1/561 ∧ (0.001782 : ℝ) ≤ kStar (1/20) ∧
     kStar (1/20) / kOne (1/20) = 601/561 ∧ (1.071 : ℝ) ≤ kStar (1/20) / kOne (1/20)) ∧
    -- Row 2: λ = 1/10
    (kOne (1/10) = 1/151 ∧ (0.006622 : ℝ) ≤ kOne (1/10) ∧
     kStar (1/10) = 1/131 ∧ (0.007633 : ℝ) ≤ kStar (1/10) ∧
     kStar (1/10) / kOne (1/10) = 151/131 ∧ (1.152 : ℝ) ≤ kStar (1/10) / kOne (1/10)) ∧
    -- Row 3: λ = 1/5
    (kOne (1/5) = 2/77 ∧ (0.025974 : ℝ) ≤ kOne (1/5) ∧
     kStar (1/5) = 2/57 ∧ (0.035087 : ℝ) ≤ kStar (1/5) ∧
     kStar (1/5) / kOne (1/5) = 77/57 ∧ (1.350 : ℝ) ≤ kStar (1/5) / kOne (1/5)) ∧
    -- Row 4: λ = 1/4
    (kOne (1/4) = 1/25 ∧ (0.040000 : ℝ) ≤ kOne (1/4) ∧
     kStar (1/4) = 1/17 ∧ (0.058823 : ℝ) ≤ kStar (1/4) ∧
     kStar (1/4) / kOne (1/4) = 25/17 ∧ (1.470 : ℝ) ≤ kStar (1/4) / kOne (1/4)) ∧
    -- Row 5: λ = 1/3
    (kOne (1/3) = 2/29 ∧ (0.068965 : ℝ) ≤ kOne (1/3) ∧
     kStar (1/3) = 2/17 ∧ (0.117647 : ℝ) ≤ kStar (1/3) ∧
     kStar (1/3) / kOne (1/3) = 29/17 ∧ (1.705 : ℝ) ≤ kStar (1/3) / kOne (1/3)) ∧
    -- Row 6: λ = 2/5
    (kOne (2/5) = 8/83 ∧ (0.096385 : ℝ) ≤ kOne (2/5) ∧
     kStar (2/5) = 8/43 ∧ (0.186046 : ℝ) ≤ kStar (2/5) ∧
     kStar (2/5) / kOne (2/5) = 83/43 ∧ (1.930 : ℝ) ≤ kStar (2/5) / kOne (2/5)) ∧
    -- Row 7: λ = 1/2
    (kOne (1/2) = 1/7 ∧ (0.142857 : ℝ) ≤ kOne (1/2) ∧
     kStar (1/2) = 1/3 ∧ (0.333333 : ℝ) ≤ kStar (1/2) ∧
     kStar (1/2) / kOne (1/2) = 7/3 ∧ (2.333 : ℝ) ≤ kStar (1/2) / kOne (1/2)) := by
  unfold kOne kStar
  norm_num

end

end InfoTheory.PaperProofs.QubitHolevoStability
