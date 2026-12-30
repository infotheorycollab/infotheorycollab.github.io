import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.ResolventPauli

/-!
# Lemma 2: Two-Sided Pauli-Dephasing Resolvent Comparison

Proves Lemma 2 (`lem:resolvent`) of the manuscript unconditionally:
for any qubit channel `N` with `λ = choiMinEig N ∈ (0, 1/2]`, any finite-dimensional
channel `M : QuantumChannel dB dB'`, and any bipartite input state `ρ : DensityMatrix (2 * dB)`
with marginals `a = marginalA ρ`, `b = marginalB ρ` and output `ω = (N ⊗ M)(ρ)`:
  `I(A:B')_ω ≤ ((1 - λ) / λ) * ∑_{j=1}^3 χ(M; {q_{j,±}, b̂_{j,±}}) ≤ (3 (1 - λ) / λ) * h_M(b)`.
When `M(b) > 0`, the intermediate term is literally `∑_{j=1}^3 D(P_j ω ‖ P_j σ)`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.QubitHolevoStability

noncomputable section

/-! ### Bipartite Decomposition and Channel Reserve `ω ≥ λ (I_2 ⊗ M(b))` -/

/-- The `(x, y)` `d × d` block of a `2 d × 2 d` matrix. -/
def bipartiteBlock {d : ℕ} (M : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (x y : Fin 2) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun r c => M (qubitIdx x r) (qubitIdx y c)

lemma bipartite_mat_decomp {d : ℕ} (M : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) :
    M = ∑ x : Fin 2, ∑ y : Fin 2,
      kronMat (Matrix.single x y (1 : ℂ)) (bipartiteBlock M x y) := by
  ext i k
  rcases qubitIdx_surj i with ⟨a, r, rfl⟩
  rcases qubitIdx_surj k with ⟨b, c, rfl⟩
  simp only [Matrix.sum_apply, kronMat, bipartiteBlock, Matrix.of_apply, qubitIdx_div, qubitIdx_mod]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma partialTraceB_tensorChannelApply {dB dB' : ℕ}
    (N : QuantumChannel 2 2) (M : QuantumChannel dB dB') (ρ : DensityMatrix (2 * dB)) :
    partialTraceB (tensorChannelApply N M ρ.mat) = N.applyMat (marginalA ρ).mat := by
  have hlin : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ),
      partialTraceB (tensorChannelApply N M (kronMat A B)) = N.applyMat (B.trace • A) := by
    intro A B
    rw [tensorChannelApply_kron, partialTraceB_kronMat, applyMat_trace, applyMat_smul]
  have ha_decomp : (marginalA ρ).mat = ∑ x : Fin 2, ∑ y : Fin 2,
      (bipartiteBlock ρ.mat x y).trace • Matrix.single x y (1 : ℂ) := by
    ext x y
    simp only [marginalA, partialTraceB, bipartiteBlock, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp [qubitIdx]
      · intro y' _ hy'; simp [hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'; refine Finset.sum_eq_zero fun y' _ => by simp [hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [bipartite_mat_decomp ρ.mat]
  conv_rhs => rw [ha_decomp]
  have hpt_sum : ∀ (F : Fin 2 → Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ),
      partialTraceB (∑ i : Fin 2, F i) = ∑ i : Fin 2, partialTraceB (F i) := by
    intro F; ext r c
    simp only [partialTraceB, Matrix.of_apply, Matrix.sum_apply]; exact Finset.sum_comm
  rw [tensorChannelApply_sum, hpt_sum, applyMat_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tensorChannelApply_sum, hpt_sum, applyMat_sum]
  refine Finset.sum_congr rfl fun y _ => hlin _ _

lemma partialTraceA_tensorChannelApply {dB dB' : ℕ}
    (N : QuantumChannel 2 2) (M : QuantumChannel dB dB') (ρ : DensityMatrix (2 * dB)) :
    partialTraceA (tensorChannelApply N M ρ.mat) = M.applyMat (marginalB ρ).mat := by
  have hlin : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ),
      partialTraceA (tensorChannelApply N M (kronMat A B)) = M.applyMat (A.trace • B) := by
    intro A B
    rw [tensorChannelApply_kron, partialTraceA_kronMat, applyMat_trace, applyMat_smul]
  have hb_decomp : (marginalB ρ).mat = ∑ x : Fin 2, ∑ y : Fin 2,
      (Matrix.single x y (1 : ℂ)).trace • bipartiteBlock ρ.mat x y := by
    ext r c
    simp only [marginalB, partialTraceA, bipartiteBlock, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · have htr : (∑ a : Fin 2, Matrix.single x x (1 : ℂ) a a) = 1 := by
        fin_cases x <;> simp [Fin.sum_univ_two, Matrix.single_apply]
      rw [htr, one_mul]; rfl
    · intro y _ hyx
      have htr : (∑ a : Fin 2, Matrix.single x y (1 : ℂ) a a) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          simp only [Matrix.single_apply]
          exact ite_eq_right_iff.mpr fun h => absurd (h.2.trans h.1.symm) hyx
      rw [htr, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [bipartite_mat_decomp ρ.mat]
  conv_rhs => rw [hb_decomp]
  have hpt_sum : ∀ (F : Fin 2 → Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ),
      partialTraceA (∑ i : Fin 2, F i) = ∑ i : Fin 2, partialTraceA (F i) := by
    intro F; ext r c
    simp only [partialTraceA, Matrix.of_apply, Matrix.sum_apply]; exact Finset.sum_comm
  rw [tensorChannelApply_sum, hpt_sum, applyMat_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tensorChannelApply_sum, hpt_sum, applyMat_sum]
  refine Finset.sum_congr rfl fun y _ => hlin _ _

set_option maxHeartbeats 400000 in
lemma tensorChannelApply_ge_lam_kron {dB dB' : ℕ}
    (N : QuantumChannel 2 2) (M : QuantumChannel dB dB') (ρ : DensityMatrix (2 * dB)) :
    let lam := choiMinEig N
    let b := marginalB ρ
    (tensorChannelApply N M ρ.mat - (lam : ℂ) • kronMat 1 (M.applyMat b.mat)).PosSemidef := by
  intro lam b
  rcases qubit_rank1_normal_form N with
    ⟨ψ₀, ψ₁, K, E₀, E₁, hψ, _, _, hE₀_ge, hE₁_ge, _, hN_eq⟩
  let ψ : Fin 2 → (Fin 2 → ℂ) := fun i => if i = 0 then ψ₀ else ψ₁
  let E' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun i => if i = 0 then E₀ - (lam : ℂ) • 1 else E₁ - (lam : ℂ) • 1
  have hE'_psd : ∀ i : Fin 2, (E' i).PosSemidef := fun i => by
    fin_cases i
    · simpa [E'] using hE₀_ge
    · simpa [E'] using hE₁_ge
  have hcomp : ketBra ψ₀ ψ₀ + ketBra ψ₁ ψ₁ = 1 := isOrthonormalPair_completeness hψ
  have hdecomp : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      N.applyMat X - (lam : ℂ) • X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      K * X * Kᴴ + ∑ i : Fin 2, (E' i * X).trace • ketBra (ψ i) (ψ i) := by
    intro X
    conv_lhs => rw [hN_eq X, ← hcomp]
    rw [Fin.sum_univ_two]
    have hψ0 : ψ 0 = ψ₀ := rfl
    have hψ1 : ψ 1 = ψ₁ := by simp [ψ]
    have hE0 : E' 0 = E₀ - (lam : ℂ) • 1 := rfl
    have hE1 : E' 1 = E₁ - (lam : ℂ) • 1 := by simp [E']
    rw [hψ0, hψ1, hE0, hE1]
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul]
    ext a c
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hE'_ket : ∀ (i : Fin 2), E' i = ∑ k : Fin 2,
      let U := eigenUnitary (hE'_psd i).isHermitian
      let v : Fin 2 → ℂ := fun a => ((Real.sqrt ((hE'_psd i).isHermitian.eigenvalues k) : ℝ) : ℂ) * U a k
      ketBra v v := by
    intro i
    let U := eigenUnitary (hE'_psd i).isHermitian
    conv_lhs => rw [eigenUnitary_spectral (hE'_psd i).isHermitian]
    ext a c
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, ketBra, Matrix.of_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      have hsq : ((Real.sqrt ((hE'_psd i).isHermitian.eigenvalues k) : ℝ) : ℂ) *
          ((Real.sqrt ((hE'_psd i).isHermitian.eigenvalues k) : ℝ) : ℂ) =
          ((hE'_psd i).isHermitian.eigenvalues k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt ((hE'_psd i).eigenvalues_nonneg k)]
      calc U a k * ↑((hE'_psd i).isHermitian.eigenvalues k) * (starRingEnd ℂ) (U c k)
          = U a k * (((Real.sqrt ((hE'_psd i).isHermitian.eigenvalues k) : ℝ) : ℂ) *
              ((Real.sqrt ((hE'_psd i).isHermitian.eigenvalues k) : ℝ) : ℂ)) * (starRingEnd ℂ) (U c k) := by rw [hsq]
        _ = _ := by ring
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlin : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ),
      tensorChannelApply N M (kronMat A B) - (lam : ℂ) • kronMat 1 (M.applyMat (A.trace • B)) =
      ∑ r : Fin M.numKraus,
        (kronMat K (M.kraus r) * kronMat A B * (kronMat K (M.kraus r))ᴴ +
        ∑ i : Fin 2, ∑ k : Fin 2,
          let U := eigenUnitary (hE'_psd i).isHermitian
          let v : Fin 2 → ℂ := fun a => ((Real.sqrt ((hE'_psd i).isHermitian.eigenvalues k) : ℝ) : ℂ) * U a k
          kronMat (ketBra (ψ i) v) (M.kraus r) * kronMat A B * (kronMat (ketBra (ψ i) v) (M.kraus r))ᴴ) := by
    intro A B
    rw [tensorChannelApply_kron, applyMat_smul, kronMat_smul_right,
      ← kronMat_smul_left A.trace, ← kronMat_smul_left (lam : ℂ), ← kronMat_sub_left, hdecomp A]
    unfold QuantumChannel.applyMat
    simp only [kronMat_add_left, kronMat_sum_left, kronMat_sum_right, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [kronMat_conjTranspose, kronMat_mul]
    · apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro i _
      conv_lhs => rw [hE'_ket i]
      rw [Finset.sum_mul, Matrix.trace_sum, Finset.sum_smul, kronMat_sum_left]
      apply Finset.sum_congr rfl; intro k _
      simp only [kronMat_conjTranspose, kronMat_mul]
      congr 1
      ext a c
      simp only [ketBra, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.trace, Matrix.diag, smul_eq_mul,
        Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj, Fin.sum_univ_two]
      ring
  have hb_decomp : b.mat = ∑ x : Fin 2, ∑ y : Fin 2,
      (Matrix.single x y (1 : ℂ)).trace • bipartiteBlock ρ.mat x y := by
    ext r s
    simp only [b, marginalB, partialTraceA, bipartiteBlock, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · have htr : (∑ a : Fin 2, Matrix.single x x (1 : ℂ) a a) = 1 := by
        fin_cases x <;> simp [Matrix.single_apply]
      rw [htr, one_mul]; rfl
    · intro y _ hyx
      have htr : (∑ a : Fin 2, Matrix.single x y (1 : ℂ) a a) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          simp only [Matrix.single_apply]
          exact ite_eq_right_iff.mpr fun h => absurd (h.2.trans h.1.symm) hyx
      rw [htr, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub : tensorChannelApply N M ρ.mat - (lam : ℂ) • kronMat 1 (M.applyMat b.mat) =
      ∑ r : Fin M.numKraus,
        (kronMat K (M.kraus r) * ρ.mat * (kronMat K (M.kraus r))ᴴ +
        ∑ i : Fin 2, ∑ k : Fin 2,
          let U := eigenUnitary (hE'_psd i).isHermitian
          let v : Fin 2 → ℂ := fun a => ((Real.sqrt ((hE'_psd i).isHermitian.eigenvalues k) : ℝ) : ℂ) * U a k
          kronMat (ketBra (ψ i) v) (M.kraus r) * ρ.mat * (kronMat (ketBra (ψ i) v) (M.kraus r))ᴴ) := by
    conv_lhs => rw [bipartite_mat_decomp ρ.mat, hb_decomp]
    simp only [tensorChannelApply_sum, applyMat_sum, kronMat_sum_right, Finset.smul_sum,
      ← Finset.sum_sub_distrib, hlin]
    have hswap3 : ∀ {ι : Type} [Fintype ι]
        (F : Fin 2 → Fin 2 → ι → Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ),
        ∑ x : Fin 2, ∑ y : Fin 2, ∑ r : ι, F x y r =
        ∑ r : ι, ∑ x : Fin 2, ∑ y : Fin 2, F x y r := fun F => by
      calc ∑ x : Fin 2, ∑ y : Fin 2, ∑ r, F x y r
          = ∑ x : Fin 2, ∑ r, ∑ y : Fin 2, F x y r := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r, ∑ x : Fin 2, ∑ y : Fin 2, F x y r := Finset.sum_comm
    rw [hswap3]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [bipartite_mat_decomp ρ.mat]
      simp only [Matrix.mul_sum, Matrix.sum_mul]
    · rw [hswap3]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hswap3]
      refine Finset.sum_congr rfl fun k _ => ?_
      conv_rhs => rw [bipartite_mat_decomp ρ.mat]
      simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [hsub]
  refine posSemidef_finset_sum _ fun r _ => ?_
  refine (ρ.posSemidef.mul_mul_conjTranspose_same _).add ?_
  exact posSemidef_finset_sum _ fun i _ => posSemidef_finset_sum _ fun k _ =>
    ρ.posSemidef.mul_mul_conjTranspose_same _

/-! ### Helper: `matLog (c • P) = (log c) • I + matLog P` -/

private lemma matLog_smul_real {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef)
    {c : ℝ} (hc : 0 < c) (hcP : ((c : ℂ) • P).PosDef) :
    matLog hcP = (Real.log c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + matLog hP := by
  let U := eigenUnitary hP.isHermitian
  have hUl := eigenUnitary_conjTranspose_mul hP.isHermitian
  have hUr := eigenUnitary_mul_conjTranspose hP.isHermitian
  have hdiag : (c : ℂ) • P = U * Matrix.diagonal (fun i => ((c * hP.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [eigenUnitary_spectral hP.isHermitian]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    apply congrArg (· * Uᴴ); apply congrArg (U * ·)
    ext i k; by_cases hik : i = k
    · subst hik; simp [Complex.ofReal_mul]
    · simp [hik]
  rw [matLog_eq_of_unitary_diag hcP U hUl hUr (fun i => c * hP.isHermitian.eigenvalues i)
    (fun i => mul_pos hc (hP.eigenvalues_pos i)) hdiag, matLog_def]
  have h1 : (Real.log c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      U * Matrix.diagonal (fun _ => (Real.log c : ℂ)) * Uᴴ := by
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUr]
  rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
  apply congrArg (· * Uᴴ); apply congrArg (U * ·)
  ext i k; by_cases hik : i = k
  · subst hik
    simp only [Matrix.diagonal_apply_eq, Matrix.add_apply,
      Real.log_mul (ne_of_gt hc) (ne_of_gt (hP.eigenvalues_pos i)), Complex.ofReal_add]
  · simp [hik]

/-! ### Helper: `N(a) ≥ λ I₂` for Qubit Channels -/

lemma qubit_channel_apply_ge_lam {N : QuantumChannel 2 2} (a : DensityMatrix 2) :
    ((applyDensity N a).mat - (choiMinEig N : ℂ) • 1).PosSemidef := by
  rcases qubit_rank1_normal_form N with
    ⟨ψ₀, ψ₁, K, E₀, E₁, hψ, _, _, hE₀_ge, hE₁_ge, _, hN_eq⟩
  have hcomp : ketBra ψ₀ ψ₀ + ketBra ψ₁ ψ₁ = 1 := isOrthonormalPair_completeness hψ
  have hEq : (applyDensity N a).mat - (choiMinEig N : ℂ) • 1 =
      K * a.mat * Kᴴ +
      ((E₀ - (choiMinEig N : ℂ) • 1) * a.mat).trace • ketBra ψ₀ ψ₀ +
      ((E₁ - (choiMinEig N : ℂ) • 1) * a.mat).trace • ketBra ψ₁ ψ₁ := by
    change N.applyMat a.mat - (choiMinEig N : ℂ) • 1 = _
    conv_lhs => rw [hN_eq a.mat, ← hcomp]
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, a.trace_one, smul_eq_mul, mul_one]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hEq]
  have hterm : ∀ {E : Matrix (Fin 2) (Fin 2) ℂ} (hE : E.PosSemidef) (v : Fin 2 → ℂ),
      ((E * a.mat).trace • ketBra v v).PosSemidef := by
    intro E hE v
    have htr_nn : 0 ≤ (E * a.mat).trace.re := posSemidef_trace_mul_nonneg hE a.posSemidef
    have htr_im : (E * a.mat).trace.im = 0 := by
      have hconj : star (E * a.mat).trace = (E * a.mat).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hE.isHermitian.eq,
          a.posSemidef.isHermitian.eq, Matrix.trace_mul_comm]
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
    have htr_eq : (E * a.mat).trace = ((E * a.mat).trace.re : ℂ) :=
      Complex.ext rfl (by simp [htr_im])
    rw [htr_eq]
    exact (ketBra_posSemidef v).smul (Complex.zero_le_real.mpr htr_nn)
  exact ((a.posSemidef.mul_mul_conjTranspose_same K).add (hterm hE₀_ge ψ₀)).add (hterm hE₁_ge ψ₁)

/-! ### Helper: `pauliBlock` Action on `ω = (N ⊗ M)(ρ)` via Pullback POVM -/

private lemma partialTraceA_kron_left_posSemidef {dB : ℕ}
    {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef) (ρ : DensityMatrix (2 * dB)) :
    (partialTraceA (kronMat P (1 : Matrix (Fin dB) (Fin dB) ℂ) * ρ.mat)).PosSemidef := by
  let U := eigenUnitary hP.isHermitian
  let S := U * Matrix.diagonal (fun i => (Real.sqrt (hP.isHermitian.eigenvalues i) : ℂ)) * Uᴴ
  have hS_H : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]
    congr 1; congr 1
    ext x y; by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy, Matrix.conjTranspose_apply]
  have hS_sq : S * S = P := by
    have hUl := eigenUnitary_conjTranspose_mul hP.isHermitian
    have hspec := eigenUnitary_spectral hP.isHermitian
    calc S * S = U * (Matrix.diagonal (fun i => (Real.sqrt (hP.isHermitian.eigenvalues i) : ℂ)) *
          (Uᴴ * U) * Matrix.diagonal (fun i => (Real.sqrt (hP.isHermitian.eigenvalues i) : ℂ))) * Uᴴ := by
          simp only [S, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
          rw [hUl, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          apply congrArg (· * Uᴴ); apply congrArg (U * ·)
          ext x y; by_cases hxy : x = y
          · subst hxy; simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hP.eigenvalues_nonneg x)]
          · simp [hxy]
      _ = P := hspec.symm
  have heq : partialTraceA (kronMat P (1 : Matrix (Fin dB) (Fin dB) ℂ) * ρ.mat) =
      partialTraceA (kronMat S (1 : Matrix (Fin dB) (Fin dB) ℂ) * ρ.mat *
        (kronMat S (1 : Matrix (Fin dB) (Fin dB) ℂ))ᴴ) := by
    rw [kronMat_conjTranspose, hS_H.eq, Matrix.conjTranspose_one]
    ext r c
    simp only [partialTraceA, Matrix.of_apply,
      show ∀ a : Fin 2, (⟨a.1 * dB + r.1, _⟩ : Fin (2 * dB)) = qubitIdx a r from fun _ => rfl,
      show ∀ a : Fin 2, (⟨a.1 * dB + c.1, _⟩ : Fin (2 * dB)) = qubitIdx a c from fun _ => rfl]
    simp_rw [mul_kronMat_one_apply, kronMat_one_mul_apply, ← hS_sq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [heq]
  exact partialTraceA_posSemidef (ρ.posSemidef.mul_mul_conjTranspose_same _)

private lemma trace_partialTraceA_kron_left {dB : ℕ}
    (P : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMatrix (2 * dB)) :
    (partialTraceA (kronMat P (1 : Matrix (Fin dB) (Fin dB) ℂ) * ρ.mat)).trace =
      (P * (marginalA ρ).mat).trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceA, marginalA, partialTraceB, Matrix.of_apply,
    Matrix.mul_apply]
  trans ∑ r : Fin dB, ∑ a : Fin 2, ∑ a' : Fin 2, P a a' * ρ.mat (qubitIdx a' r) (qubitIdx a r)
  · exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
      kronMat_one_mul_apply P ρ.mat a r (qubitIdx a r)
  · simp only [Fin.sum_univ_two, Finset.sum_add_distrib, ← Finset.mul_sum, qubitIdx]

private lemma pauliBlock_tensorChannelApply {dB dB' : ℕ}
    (N : QuantumChannel 2 2) (M : QuantumChannel dB dB') (ρ : DensityMatrix (2 * dB))
    (j : Fin 3) (s : Fin 2) :
    let Pproj := ketBra (pauliKet j s) (pauliKet j s)
    let Mpovm := channelAdjoint N Pproj
    pauliBlock j s (tensorChannelApply N M ρ.mat) =
      M.applyMat (partialTraceA (kronMat Mpovm 1 * ρ.mat)) := by
  intro Pproj Mpovm
  have hlin : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ),
      pauliBlock j s (tensorChannelApply N M (kronMat A B)) =
      M.applyMat (partialTraceA (kronMat Mpovm 1 * kronMat A B)) := by
    intro A B
    rw [tensorChannelApply_kron, kronMat_mul, Matrix.one_mul, partialTraceA_kronMat, applyMat_smul]
    have hadj : (Mpovm * A).trace = ((pauliUnitary j)ᴴ * N.applyMat A * pauliUnitary j) s s := by
      rw [← channelAdjoint_trace N Pproj A]
      simp only [Pproj, ketBra, pauliKet, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two]
      ring
    rw [hadj]
    ext r c
    unfold pauliBlock diagBlock2
    rw [Matrix.of_apply, kronMat_mul, kronMat_mul, Matrix.one_mul, Matrix.mul_one]
    simp only [kronMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, qubitIdx_div, qubitIdx_mod]
  conv_lhs => rw [bipartite_mat_decomp ρ.mat]
  conv_rhs => rw [bipartite_mat_decomp ρ.mat]
  have hpb_sum : ∀ (F : Fin 2 → Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ),
      pauliBlock j s (∑ i : Fin 2, F i) = ∑ i : Fin 2, pauliBlock j s (F i) := by
    intro F; ext r c
    simp only [pauliBlock, diagBlock2, Matrix.of_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  have hpt_sum : ∀ (F : Fin 2 → Matrix (Fin (2 * dB)) (Fin (2 * dB)) ℂ),
      partialTraceA (∑ i : Fin 2, F i) = ∑ i : Fin 2, partialTraceA (F i) := by
    intro F; ext r c
    simp only [partialTraceA, Matrix.of_apply, Matrix.sum_apply]; exact Finset.sum_comm
  rw [tensorChannelApply_sum, hpb_sum, Finset.mul_sum, hpt_sum, applyMat_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tensorChannelApply_sum, hpb_sum, Finset.mul_sum, hpt_sum, applyMat_sum]
  refine Finset.sum_congr rfl fun y _ => hlin _ _

/-! ### Fixed-`ε` Depolarized Resolvent Inequality -/

set_option maxHeartbeats 400000 in
private lemma pauli_dephasing_resolvent_eps {dB dB' : ℕ} (hdB' : 0 < dB')
    (N : QuantumChannel 2 2) (M : QuantumChannel dB dB') (ρ : DensityMatrix (2 * dB))
    (hlam : 0 < choiMinEig N) (hlam1 : choiMinEig N < 1)
    (bHat : Fin 3 → Fin 2 → DensityMatrix dB) (q : Fin 3 → Fin 2 → ℝ)
    (hq_pos : ∀ j s, 0 < q j s)
    (hpb_ω : ∀ j s, pauliBlock j s (tensorChannelApplyDensity N M ρ).mat =
      (q j s : ℂ) • (applyDensity M (bHat j s)).mat)
    (hq_diag : ∀ j s, ((pauliUnitary j)ᴴ * (applyDensity N (marginalA ρ)).mat * pauliUnitary j) s s =
      (q j s : ℂ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let lam := choiMinEig N
    let ω := tensorChannelApplyDensity N M ρ
    let a := marginalA ρ
    let τ := applyDensity M (marginalB ρ)
    let NaI := kronDensity (applyDensity N a) (maxMixedState dB' hdB')
    quantumMutualInfo (mixDensity ω NaI ε (le_of_lt hε0) (le_of_lt hε1)) ≤
    ((1 - lam) / lam) * ∑ j : Fin 3,
      (vonNeumannEntropy (mixWithMaxMixed hdB' τ ε (le_of_lt hε0) (le_of_lt hε1)) -
        ∑ s : Fin 2, q j s * vonNeumannEntropy
          (mixWithMaxMixed hdB' (applyDensity M (bHat j s)) ε (le_of_lt hε0) (le_of_lt hε1))) := by
  intro lam ω a τ NaI
  let ωε := mixDensity ω NaI ε (le_of_lt hε0) (le_of_lt hε1)
  let τε := mixWithMaxMixed hdB' τ ε (le_of_lt hε0) (le_of_lt hε1)
  let σε := kronDensity (applyDensity N a) τε
  have hω_ge : (ω.mat - (lam : ℂ) • kronMat 1 τ.mat).PosSemidef :=
    tensorChannelApply_ge_lam_kron N M ρ
  have hNa_ge : ((applyDensity N a).mat - (lam : ℂ) • 1).PosSemidef :=
    qubit_channel_apply_ge_lam a
  have hωε_ge : (ωε.mat - (lam : ℂ) • kronMat 1 τε.mat).PosSemidef := by
    have heq : ωε.mat - (lam : ℂ) • kronMat 1 τε.mat =
        ((1 - ε : ℝ) : ℂ) • (ω.mat - (lam : ℂ) • kronMat 1 τ.mat) +
        ((ε / dB' : ℝ) : ℂ) • kronMat ((applyDensity N a).mat - (lam : ℂ) • 1) 1 := by
      ext i k
      simp only [ωε, mixDensity, NaI, kronDensity, maxMixedState, τε, mixWithMaxMixed,
        kronMat_sub_left, kronMat_smul_left, kronMat_add_right, kronMat_smul_right,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_one]
      ring
    rw [heq]
    exact (hω_ge.smul (Complex.zero_le_real.mpr (by linarith))).add
      ((kronMat_posSemidef hNa_ge Matrix.PosSemidef.one).smul
        (Complex.zero_le_real.mpr (div_nonneg (le_of_lt hε0) (Nat.cast_nonneg dB'))))
  have hσε_ge : (σε.mat - (lam : ℂ) • kronMat 1 τε.mat).PosSemidef := by
    change (kronMat (applyDensity N a).mat τε.mat - (lam : ℂ) • kronMat 1 τε.mat).PosSemidef
    rw [← kronMat_smul_left, ← kronMat_sub_left]
    exact kronMat_posSemidef hNa_ge τε.posSemidef
  have hτε_pd : τε.mat.PosDef := mixWithMaxMixed_posDef hdB' τ hε0 (le_of_lt hε1)
  have hTε_pd : (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) τε.mat).PosDef := kronMat_one_posDef hτε_pd
  have hωε_pd : ωε.mat.PosDef := by
    have h1 : ωε.mat = (lam : ℂ) • kronMat 1 τε.mat + (ωε.mat - (lam : ℂ) • kronMat 1 τε.mat) := by
      ext i k; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    rw [h1]; exact (posDef_smul_real hTε_pd hlam).add_posSemidef hωε_ge
  have hσε_pd : σε.mat.PosDef := by
    have h1 : σε.mat = (lam : ℂ) • kronMat 1 τε.mat + (σε.mat - (lam : ℂ) • kronMat 1 τε.mat) := by
      ext i k; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    rw [h1]; exact (posDef_smul_real hTε_pd hlam).add_posSemidef hσε_ge
  have hNa_pd : (applyDensity N a).mat.PosDef := by
    have h1 : (applyDensity N a).mat = (lam : ℂ) • 1 + ((applyDensity N a).mat - (lam : ℂ) • 1) := by
      ext i k; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    rw [h1]; exact (posDef_smul_real Matrix.PosDef.one hlam).add_posSemidef hNa_ge
  have hω_trA : partialTraceA ω.mat = τ.mat := partialTraceA_tensorChannelApply N M ρ
  have hω_trB : partialTraceB ω.mat = (applyDensity N a).mat := partialTraceB_tensorChannelApply N M ρ
  have hωε_trA : partialTraceA ωε.mat = τε.mat := by
    have hlin : partialTraceA ωε.mat =
        ((1 - ε : ℝ) : ℂ) • partialTraceA ω.mat + (ε : ℂ) • partialTraceA NaI.mat := by
      ext r c; simp only [ωε, mixDensity, partialTraceA, Matrix.of_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hNaI_trA : partialTraceA NaI.mat = (maxMixedState dB' hdB').mat := by
      change partialTraceA (kronMat (applyDensity N a).mat (maxMixedState dB' hdB').mat) = _
      rw [partialTraceA_kronMat, (applyDensity N a).trace_one, one_smul]
    rw [hlin, hω_trA, hNaI_trA]
    ext r c; simp only [τε, mixWithMaxMixed, maxMixedState, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one]; ring
  have hωε_trB : partialTraceB ωε.mat = (applyDensity N a).mat := by
    have hlin : partialTraceB ωε.mat =
        ((1 - ε : ℝ) : ℂ) • partialTraceB ω.mat + (ε : ℂ) • partialTraceB NaI.mat := by
      ext x y; simp only [ωε, mixDensity, partialTraceB, Matrix.of_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hNaI_trB : partialTraceB NaI.mat = (applyDensity N a).mat := by
      change partialTraceB (kronMat (applyDensity N a).mat (maxMixedState dB' hdB').mat) = _
      rw [partialTraceB_kronMat, (maxMixedState dB' hdB').trace_one, one_smul]
    rw [hlin, hω_trB, hNaI_trB]
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_one]; ring
  have hσε_trA : partialTraceA σε.mat = τε.mat := by
    change partialTraceA (kronMat (applyDensity N a).mat τε.mat) = τε.mat
    rw [partialTraceA_kronMat, (applyDensity N a).trace_one, one_smul]
  have hres := relEntropyPosDef_pauli_resolvent_le hlam hlam1 hωε_pd hσε_pd hτε_pd
    ωε.trace_one σε.trace_one hωε_trA hσε_trA hωε_ge hσε_ge
  have hmi_eq : relEntropyPosDef hωε_pd hσε_pd = quantumMutualInfo ωε := by
    have hA_eq : marginalA ωε = applyDensity N a := densityMatrix_ext hωε_trB
    have hB_eq : marginalB ωε = τε := densityMatrix_ext hωε_trA
    have hA_pd : (marginalA ωε).mat.PosDef := by rw [hA_eq]; exact hNa_pd
    have hB_pd : (marginalB ωε).mat.PosDef := by rw [hB_eq]; exact hτε_pd
    have hσ_eq : kronDensity (marginalA ωε) (marginalB ωε) = σε :=
      densityMatrix_ext (by simp [kronDensity, hA_eq, hB_eq, σε])
    have hσ_pd' : (kronDensity (marginalA ωε) (marginalB ωε)).mat.PosDef := by rw [hσ_eq]; exact hσε_pd
    have h := relEntropyPosDef_eq_mutualInfo hωε_pd hA_pd hB_pd hσ_pd'
    have hcongr : ∀ {Z₁ Z₂ : Matrix (Fin (2 * dB')) (Fin (2 * dB')) ℂ}
        (h₁ : Z₁.PosDef) (h₂ : Z₂.PosDef), Z₁ = Z₂ →
        relEntropyPosDef hωε_pd h₁ = relEntropyPosDef hωε_pd h₂ := by
      rintro Z _ h₁ h₂ rfl; rfl
    exact (hcongr hσε_pd hσ_pd' (congrArg DensityMatrix.mat hσ_eq).symm).trans h
  rw [hmi_eq] at hres
  refine hres.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => le_of_eq ?_)
    (div_nonneg (by linarith) (le_of_lt hlam)))
  let τs : Fin 2 → DensityMatrix dB' := fun s =>
    mixWithMaxMixed hdB' (applyDensity M (bHat j s)) ε (le_of_lt hε0) (le_of_lt hε1)
  have hpb_kron : ∀ (B : Matrix (Fin dB') (Fin dB') ℂ) (s : Fin 2),
      pauliBlock j s (kronMat (applyDensity N a).mat B) = (q j s : ℂ) • B := by
    intro B s; ext r c
    unfold pauliBlock diagBlock2
    rw [Matrix.of_apply, kronMat_mul, kronMat_mul, Matrix.one_mul, Matrix.mul_one]
    simp only [kronMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      qubitIdx_div, qubitIdx_mod]
    change ((pauliUnitary j)ᴴ * (applyDensity N a).mat * pauliUnitary j) s s * B r c = (q j s : ℂ) * B r c
    rw [hq_diag j s]
  have hpb_ωε : ∀ s : Fin 2, pauliBlock j s ωε.mat = (q j s : ℂ) • (τs s).mat := by
    intro s
    have hpb_add : pauliBlock j s ωε.mat =
        ((1 - ε : ℝ) : ℂ) • pauliBlock j s ω.mat + (ε : ℂ) • pauliBlock j s NaI.mat := by
      ext r c
      simp only [pauliBlock, diagBlock2, ωε, mixDensity, Matrix.of_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hpb_add, hpb_ω j s]
    have hpb_NaI : pauliBlock j s NaI.mat = (q j s : ℂ) • (maxMixedState dB' hdB').mat :=
      hpb_kron (maxMixedState dB' hdB').mat s
    rw [hpb_NaI]
    ext r c
    simp only [τs, mixWithMaxMixed, maxMixedState, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one]
    ring
  have hpb_σε : ∀ s : Fin 2, pauliBlock j s σε.mat = (q j s : ℂ) • τε.mat :=
    fun s => hpb_kron τε.mat s
  have hτs_pd : ∀ s : Fin 2, (τs s).mat.PosDef := fun s =>
    mixWithMaxMixed_posDef hdB' (applyDensity M (bHat j s)) hε0 (le_of_lt hε1)
  have hA_pd : ∀ s : Fin 2, ((q j s : ℂ) • (τs s).mat).PosDef := fun s =>
    posDef_smul_real (hτs_pd s) (hq_pos j s)
  have hB_pd : ∀ s : Fin 2, ((q j s : ℂ) • τε.mat).PosDef := fun s =>
    posDef_smul_real hτε_pd (hq_pos j s)
  have heq₁ := pauliDephase_eq_unitary_blockDiag2 j ωε.mat
  rw [hpb_ωε 0, hpb_ωε 1] at heq₁
  have heq₂ := pauliDephase_eq_unitary_blockDiag2 j σε.mat
  rw [hpb_σε 0, hpb_σε 1] at heq₂
  rw [relEntropyPosDef_blockDiag2 j (hA_pd 0) (hA_pd 1) (hB_pd 0) (hB_pd 1)
    (pauliDephase_posDef hωε_pd j) (pauliDephase_posDef hσε_pd j) heq₁ heq₂]
  have hterm : ∀ s : Fin 2,
      (((q j s : ℂ) • (τs s).mat) * (matLog (hA_pd s) - matLog (hB_pd s))).trace.re =
      q j s * ((τs s).mat * (matLog (hτs_pd s) - matLog hτε_pd)).trace.re := fun s => by
    rw [matLog_smul_real (hτs_pd s) (hq_pos j s) (hA_pd s),
      matLog_smul_real hτε_pd (hq_pos j s) (hB_pd s),
      add_sub_add_left_eq_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  rw [hterm 0, hterm 1]
  have hsum_τs : (q j 0 : ℂ) • (τs 0).mat + (q j 1 : ℂ) • (τs 1).mat = τε.mat := by
    rw [← hpb_ωε 0, ← hpb_ωε 1, pauliBlock_sum_eq_partialTraceA, hωε_trA]
  have hcomb : q j 0 * ((τs 0).mat * (matLog (hτs_pd 0) - matLog hτε_pd)).trace.re +
      q j 1 * ((τs 1).mat * (matLog (hτs_pd 1) - matLog hτε_pd)).trace.re =
      Real.log 2 * (vonNeumannEntropy τε - ∑ s : Fin 2, q j s * vonNeumannEntropy (τs s)) := by
    have h0 : ((τs 0).mat * (matLog (hτs_pd 0) - matLog hτε_pd)).trace.re =
        -Real.log 2 * vonNeumannEntropy (τs 0) - ((τs 0).mat * matLog hτε_pd).trace.re := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
        trace_mul_matLog_eq_neg_entropy (hτs_pd 0), matEntropy_eq_vonNeumannEntropy]
    have h1 : ((τs 1).mat * (matLog (hτs_pd 1) - matLog hτε_pd)).trace.re =
        -Real.log 2 * vonNeumannEntropy (τs 1) - ((τs 1).mat * matLog hτε_pd).trace.re := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
        trace_mul_matLog_eq_neg_entropy (hτs_pd 1), matEntropy_eq_vonNeumannEntropy]
    have h2 : q j 0 * ((τs 0).mat * matLog hτε_pd).trace.re +
        q j 1 * ((τs 1).mat * matLog hτε_pd).trace.re =
        -Real.log 2 * vonNeumannEntropy τε := by
      have hadd : q j 0 * ((τs 0).mat * matLog hτε_pd).trace.re +
          q j 1 * ((τs 1).mat * matLog hτε_pd).trace.re =
          (((q j 0 : ℂ) • (τs 0).mat + (q j 1 : ℂ) • (τs 1).mat) * matLog hτε_pd).trace.re := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
          Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [hadd, hsum_τs, trace_mul_matLog_eq_neg_entropy hτε_pd, matEntropy_eq_vonNeumannEntropy]
    rw [h0, h1, Fin.sum_univ_two]
    linarith
  rw [hcomb, mul_div_cancel_left₀ _ (ne_of_gt (Real.log_pos (by norm_num)))]

/-! ### Main Theorem: Lemma 2 (`lem:resolvent`) -/

/-- **Lemma 2 (`lem:resolvent`, Unconditional)**: Two-Sided Pauli-Dephasing Resolvent Bound.
For any qubit channel `N` with `λ = choiMinEig N > 0`, any finite-dimensional partner channel `M`,
and any bipartite input state `ρ` with marginals `a = marginalA ρ`, `b = marginalB ρ` and
output `ω = (N ⊗ M)(ρ)`:
  `I(A:B')_ω ≤ (3 (1 - λ) / λ) * h_M(b)`. -/
theorem pauli_dephasing_resolvent_bound {dB dB' : ℕ}
    (N : QuantumChannel 2 2) (M : QuantumChannel dB dB')
    (ρ : DensityMatrix (2 * dB))
    (hlam : 0 < choiMinEig N) :
    let lam := choiMinEig N
    let ω := tensorChannelApplyDensity N M ρ
    let b := marginalB ρ
    quantumMutualInfo ω ≤ (3 * (1 - lam) / lam) * constrainedHolevo M b := by
  intro lam ω b
  by_cases hdB0 : dB = 0
  · subst hdB0; have htr := ρ.trace_one; simp [Matrix.trace] at htr
  by_cases hdB'0 : dB' = 0
  · subst hdB'0; have htr := ω.trace_one; simp [Matrix.trace] at htr
  have hdB' : 0 < dB' := Nat.pos_of_ne_zero hdB'0
  let a := marginalA ρ
  let τ := applyDensity M b
  have hNa_ge : ((applyDensity N a).mat - (lam : ℂ) • 1).PosSemidef := qubit_channel_apply_ge_lam a
  have hlam1 : lam < 1 := lt_of_le_of_lt (choiMinEig_le_half N) (by norm_num)
  -- Pullback POVM for each Pauli basis `j ∈ {0, 1, 2}` and sign `s ∈ {0, 1}`
  let Pproj : Fin 3 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j s => ketBra (pauliKet j s) (pauliKet j s)
  let Mpovm : Fin 3 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j s => channelAdjoint N (Pproj j s)
  let bSub : Fin 3 → Fin 2 → Matrix (Fin dB) (Fin dB) ℂ := fun j s =>
    partialTraceA (kronMat (Mpovm j s) 1 * ρ.mat)
  let q : Fin 3 → Fin 2 → ℝ := fun j s => (bSub j s).trace.re
  have hMpovm_psd : ∀ j s, (Mpovm j s).PosSemidef := fun j s =>
    channelAdjoint_posSemidef N (ketBra_posSemidef (pauliKet j s))
  have hMpovm_sum : ∀ j, Mpovm j 0 + Mpovm j 1 = 1 := fun j => by
    unfold Mpovm
    rw [← channelAdjoint_add, pauliKet_projector_sum, channelAdjoint_one]
  have hbSub_psd : ∀ j s, (bSub j s).PosSemidef := fun j s =>
    partialTraceA_kron_left_posSemidef (hMpovm_psd j s) ρ
  have hbSub_sum : ∀ j, bSub j 0 + bSub j 1 = b.mat := fun j => by
    ext r c
    simp only [bSub, b, marginalB, partialTraceA, Matrix.add_apply, Matrix.of_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.add_apply, ← Matrix.add_mul, ← kronMat_add_left, hMpovm_sum j, kronMat_one, Matrix.one_mul]
  have hblock_eq : ∀ j s, pauliBlock j s ω.mat = M.applyMat (bSub j s) :=
    fun j s => pauliBlock_tensorChannelApply N M ρ j s
  have hq_eq : ∀ j s, (bSub j s).trace = (Pproj j s * (applyDensity N a).mat).trace := fun j s => by
    rw [trace_partialTraceA_kron_left (Mpovm j s) ρ]
    exact (channelAdjoint_trace N (Pproj j s) a.mat).symm
  have hq_ge_lam : ∀ j s, lam ≤ q j s := fun j s => by
    unfold q
    rw [hq_eq j s]
    have hnn := posSemidef_trace_mul_nonneg (ketBra_posSemidef (pauliKet j s)) hNa_ge
    have htr1 : (Pproj j s * ((lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace.re = lam := by
      have hnorm : (Pproj j s).trace = 1 := by
        have hU := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M s s) (pauliUnitary_conjTranspose_mul j)
        simp only [Pproj, ketBra, pauliKet, Matrix.trace, Matrix.diag, Matrix.of_apply,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hU ⊢
        convert hU using 1; refine Finset.sum_congr rfl fun x _ => by ring
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hnorm, smul_eq_mul, mul_one, Complex.ofReal_re]
    have hsub : (Pproj j s * ((applyDensity N a).mat - (lam : ℂ) • 1)).trace.re =
        (Pproj j s * (applyDensity N a).mat).trace.re - lam := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, htr1]
    linarith
  have hq_pos : ∀ j s, 0 < q j s := fun j s => lt_of_lt_of_le hlam (hq_ge_lam j s)
  have hq_sum : ∀ j, q j 0 + q j 1 = 1 := fun j => by
    unfold q
    rw [← Complex.add_re, ← Matrix.trace_add, hbSub_sum j, b.trace_one, Complex.one_re]
  have hq_tr : ∀ j s, (bSub j s).trace = (q j s : ℂ) := fun j s => by
    have him : (bSub j s).trace.im = 0 := by
      have hconj : star (bSub j s).trace = (bSub j s).trace := by
        rw [← Matrix.trace_conjTranspose, (hbSub_psd j s).isHermitian.eq]
      have h := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h; linarith
    exact Complex.ext rfl (by simp [him])
  have hq_diag : ∀ j s, ((pauliUnitary j)ᴴ * (applyDensity N a).mat * pauliUnitary j) s s = (q j s : ℂ) := by
    intro j s
    rw [← hq_tr j s, hq_eq j s]
    simp only [Pproj, ketBra, pauliKet, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two]
    ring
  let bHat : Fin 3 → Fin 2 → DensityMatrix dB := fun j s =>
    { mat := (((q j s)⁻¹ : ℝ) : ℂ) • bSub j s
      posSemidef := (hbSub_psd j s).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt (hq_pos j s))))
      trace_one := by
        rw [Matrix.trace_smul, hq_tr j s, smul_eq_mul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (ne_of_gt (hq_pos j s)), Complex.ofReal_one] }
  have hpb_ω : ∀ j s, pauliBlock j s ω.mat = (q j s : ℂ) • (applyDensity M (bHat j s)).mat := by
    intro j s
    rw [hblock_eq j s]
    change M.applyMat (bSub j s) = (q j s : ℂ) • M.applyMat ((((q j s)⁻¹ : ℝ) : ℂ) • bSub j s)
    rw [applyMat_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (ne_of_gt (hq_pos j s)), Complex.ofReal_one, one_smul]
  have hholevo_le : ∀ j : Fin 3,
      vonNeumannEntropy τ - ∑ s : Fin 2, q j s * vonNeumannEntropy (applyDensity M (bHat j s)) ≤
      constrainedHolevo M b := by
    intro j
    let Pj : ProbDist (Fin 2) :=
      { pmf := fun s => q j s
        nonneg := fun s => le_of_lt (hq_pos j s)
        sum_one := by simpa [Fin.sum_univ_two] using hq_sum j }
    have havg : b.mat = ∑ s : Fin 2, (Pj.pmf s : ℂ) • (bHat j s).mat := by
      simp only [Pj, bHat, Fin.sum_univ_two, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (ne_of_gt (hq_pos j 0)), mul_inv_cancel₀ (ne_of_gt (hq_pos j 1)),
        Complex.ofReal_one, one_smul]
      exact (hbSub_sum j).symm
    have hcr := convexRoof_le_decomp M b Pj (fun s => bHat j s) havg
    unfold constrainedHolevo
    simp only [← matEntropy_eq_vonNeumannEntropy]
    change matEntropy (M.applyMat b.mat) - ∑ s : Fin 2, q j s * matEntropy (M.applyMat (bHat j s).mat) ≤
      matEntropy (M.applyMat b.mat) - convexRoof M b
    linarith
  -- Pass `ε → 0⁺` in `pauli_dephasing_resolvent_eps`
  let NaI : DensityMatrix (2 * dB') := kronDensity (applyDensity N a) (maxMixedState dB' hdB')
  have hω_trA : partialTraceA ω.mat = τ.mat := partialTraceA_tensorChannelApply N M ρ
  have hbin_tendsto : Tendsto binaryEntropy (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ici 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        (eventually_nhdsWithin_of_forall fun _ hx => show (0 : ℝ) ≤ _ from le_of_lt hx)
    have h1 : Tendsto (fun ε : ℝ => 1 - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Ici 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have := (tendsto_const_nhds (x := (1 : ℝ))).sub hid
        simpa using this
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        change (0 : ℝ) ≤ 1 - ε; linarith [hε.2]
    have hlim0 := ((continuousOn_negPLogP 0 (show (0 : ℝ) ≤ 0 by norm_num)).tendsto).comp h0
    have hlim1 := ((continuousOn_negPLogP 1 (show (0 : ℝ) ≤ 1 by norm_num)).tendsto).comp h1
    have hval0 : negPLogP 0 = 0 := by simp [negPLogP]
    have hval1 : negPLogP 1 = 0 := by simp [negPLogP, log2]
    change Tendsto (fun x => negPLogP x + negPLogP (1 - x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
    simpa [hval0, hval1] using hlim0.add hlim1
  have hL_tend : Tendsto (fun ε : ℝ =>
      vonNeumannEntropy (applyDensity N a) +
      matEntropy (((1 - ε : ℝ) : ℂ) • τ.mat + ((ε / dB' : ℝ) : ℂ) • 1) -
      ((1 - ε) * vonNeumannEntropy ω + ε * vonNeumannEntropy NaI + binaryEntropy ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (quantumMutualInfo ω)) := by
    have h0 : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hA_eq : vonNeumannEntropy (marginalA ω) = vonNeumannEntropy (applyDensity N a) := by
      rw [← matEntropy_eq_vonNeumannEntropy, ← matEntropy_eq_vonNeumannEntropy]
      change matEntropy (partialTraceB (tensorChannelApply N M ρ.mat)) = matEntropy (applyDensity N a).mat
      rw [partialTraceB_tensorChannelApply N M ρ]; rfl
    have hB_eq : vonNeumannEntropy (marginalB ω) = vonNeumannEntropy τ := by
      rw [← matEntropy_eq_vonNeumannEntropy, ← matEntropy_eq_vonNeumannEntropy]
      change matEntropy (partialTraceA ω.mat) = matEntropy τ.mat
      rw [hω_trA]
    unfold quantumMutualInfo
    rw [hA_eq, hB_eq]
    have h1 := (tendsto_const_nhds (x := vonNeumannEntropy (applyDensity N a))).add
      (tendsto_matEntropy_mix_id hdB' τ)
    have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const (vonNeumannEntropy ω)).add
      (h0.mul_const (vonNeumannEntropy NaI)) |>.add hbin_tendsto
    have h3 := h1.sub h2
    convert h3 using 1; ring
  have hR_tend : Tendsto (fun ε : ℝ => ((1 - lam) / lam) * ∑ j : Fin 3,
      (matEntropy (((1 - ε : ℝ) : ℂ) • τ.mat + ((ε / dB' : ℝ) : ℂ) • 1) -
        ∑ s : Fin 2, q j s * matEntropy (((1 - ε : ℝ) : ℂ) • (applyDensity M (bHat j s)).mat + ((ε / dB' : ℝ) : ℂ) • 1)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((1 - lam) / lam) * ∑ j : Fin 3,
        (vonNeumannEntropy τ - ∑ s : Fin 2, q j s * vonNeumannEntropy (applyDensity M (bHat j s))))) := by
    have heach : ∀ j : Fin 3, Tendsto (fun ε : ℝ =>
        matEntropy (((1 - ε : ℝ) : ℂ) • τ.mat + ((ε / dB' : ℝ) : ℂ) • 1) -
        ∑ s : Fin 2, q j s * matEntropy (((1 - ε : ℝ) : ℂ) • (applyDensity M (bHat j s)).mat + ((ε / dB' : ℝ) : ℂ) • 1))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (vonNeumannEntropy τ - ∑ s : Fin 2, q j s * vonNeumannEntropy (applyDensity M (bHat j s)))) := fun j => by
      simp only [Fin.sum_univ_two]
      exact (tendsto_matEntropy_mix_id hdB' τ).sub
        (((tendsto_matEntropy_mix_id hdB' (applyDensity M (bHat j 0))).const_mul (q j 0)).add
         ((tendsto_matEntropy_mix_id hdB' (applyDensity M (bHat j 1))).const_mul (q j 1)))
    have hsum : Tendsto (fun ε : ℝ => ∑ j : Fin 3,
        (matEntropy (((1 - ε : ℝ) : ℂ) • τ.mat + ((ε / dB' : ℝ) : ℂ) • 1) -
          ∑ s : Fin 2, q j s * matEntropy (((1 - ε : ℝ) : ℂ) • (applyDensity M (bHat j s)).mat + ((ε / dB' : ℝ) : ℂ) • 1)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ j : Fin 3, (vonNeumannEntropy τ - ∑ s : Fin 2, q j s * vonNeumannEntropy (applyDensity M (bHat j s))))) := by
      simp only [Fin.sum_univ_three]
      exact ((heach 0).add (heach 1)).add (heach 2)
    exact hsum.const_mul ((1 - lam) / lam)
  have hmid : quantumMutualInfo ω ≤
      ((1 - lam) / lam) * ∑ j : Fin 3,
        (vonNeumannEntropy τ - ∑ s : Fin 2, q j s * vonNeumannEntropy (applyDensity M (bHat j s))) := by
    refine le_of_tendsto_of_tendsto hL_tend hR_tend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hs := pauli_dephasing_resolvent_eps hdB' N M ρ hlam hlam1 bHat q hq_pos hpb_ω hq_diag hε.1 hε.2
    have hnc := vonNeumannEntropy_near_convex ω NaI hε.1 hε.2
    set ωε := mixDensity ω NaI ε (le_of_lt hε.1) (le_of_lt hε.2)
    have hAε : vonNeumannEntropy (marginalA ωε) = vonNeumannEntropy (applyDensity N a) := by
      rw [← matEntropy_eq_vonNeumannEntropy, ← matEntropy_eq_vonNeumannEntropy]
      change matEntropy (partialTraceB ωε.mat) = matEntropy (applyDensity N a).mat
      congr 1
      have hlin : partialTraceB ωε.mat =
          ((1 - ε : ℝ) : ℂ) • partialTraceB (tensorChannelApply N M ρ.mat) + (ε : ℂ) • partialTraceB NaI.mat := by
        ext x y; simp only [ωε, mixDensity, partialTraceB, Matrix.of_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      have hNaI_trB : partialTraceB NaI.mat = (applyDensity N a).mat := by
        change partialTraceB (kronMat (applyDensity N a).mat (maxMixedState dB' hdB').mat) = _
        rw [partialTraceB_kronMat, (maxMixedState dB' hdB').trace_one, one_smul]
      rw [hlin, partialTraceB_tensorChannelApply N M ρ, hNaI_trB]
      change ((1 - ε : ℝ) : ℂ) • (applyDensity N a).mat + (ε : ℂ) • (applyDensity N a).mat = (applyDensity N a).mat
      ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_one]; ring
    have hBε : vonNeumannEntropy (marginalB ωε) =
        matEntropy (((1 - ε : ℝ) : ℂ) • τ.mat + ((ε / dB' : ℝ) : ℂ) • 1) := by
      rw [← matEntropy_eq_vonNeumannEntropy]
      change matEntropy (partialTraceA ωε.mat) = _
      congr 1
      have hlin : partialTraceA ωε.mat =
          ((1 - ε : ℝ) : ℂ) • partialTraceA ω.mat + (ε : ℂ) • partialTraceA NaI.mat := by
        ext r c; simp only [ωε, mixDensity, partialTraceA, Matrix.of_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hNaI_trA : partialTraceA NaI.mat = (maxMixedState dB' hdB').mat := by
        change partialTraceA (kronMat (applyDensity N a).mat (maxMixedState dB' hdB').mat) = _
        rw [partialTraceA_kronMat, (applyDensity N a).trace_one, one_smul]
      rw [hlin, hω_trA, hNaI_trA]
      ext r c; simp only [maxMixedState, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_one]; ring
    dsimp only at hs
    change quantumMutualInfo ωε ≤ ((1 - lam) / lam) * ∑ j : Fin 3,
      (vonNeumannEntropy (mixWithMaxMixed hdB' τ ε (le_of_lt hε.1) (le_of_lt hε.2)) -
        ∑ s : Fin 2, q j s * vonNeumannEntropy
          (mixWithMaxMixed hdB' (applyDensity M (bHat j s)) ε (le_of_lt hε.1) (le_of_lt hε.2))) at hs
    simp only [quantumMutualInfo, hAε, hBε, ← matEntropy_eq_vonNeumannEntropy] at hs
    have hmix_eq : ∀ (D : DensityMatrix dB'),
        (mixWithMaxMixed hdB' D ε (le_of_lt hε.1) (le_of_lt hε.2)).mat =
        ((1 - ε : ℝ) : ℂ) • D.mat + ((ε / dB' : ℝ) : ℂ) • 1 := fun _ => rfl
    simp only [hmix_eq] at hs
    rw [matEntropy_eq_vonNeumannEntropy ωε, matEntropy_eq_vonNeumannEntropy (applyDensity N a)] at hs
    linarith
  calc quantumMutualInfo ω
      ≤ ((1 - lam) / lam) * ∑ j : Fin 3,
          (vonNeumannEntropy τ - ∑ s : Fin 2, q j s * vonNeumannEntropy (applyDensity M (bHat j s))) := hmid
    _ ≤ ((1 - lam) / lam) * ∑ _j : Fin 3, constrainedHolevo M b :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hholevo_le j)
          (div_nonneg (by linarith) (le_of_lt hlam))
    _ = (3 * (1 - lam) / lam) * constrainedHolevo M b := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring

end

end InfoTheory.PaperProofs.QubitHolevoStability
