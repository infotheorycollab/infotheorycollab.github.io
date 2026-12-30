import InfoTheory.PaperProofs.PauliHashingGapSupport.Lemma2Matrices
import InfoTheory.PaperProofs.PauliHashingGapSupport.QuantumBridge
import InfoTheory.PaperProofs.PauliHashingGapSupport.UniformBound

/-!
# Bipartite Pauli Channel Spectral Expansions and Support Restriction

Establishes the exact matrix-level bridges needed for **Theorem 1** (Item 1):
- Unitary invariance and diagonal-support restriction of `relEntropyNat`.
- Pauli twirling identity `(1/4) ∑_k (P_k ⊗ I) ρ (P_k ⊗ I) = π ⊗ ρ_R`, proving `ρ ≤ 4 (π ⊗ ρ_R)`
  and its persistence under `B ⊗ id` and `E ⊗ id`.
- Exact spectral expansions of `bkmForm` and `arithForm` for `(B ⊗ id)(ρ) - π ⊗ σ` and
  `(E ⊗ id)(ρ) - diag(p) ⊗ σ` in the eigenbasis of `σ`, yielding eq. (7) of the manuscript.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Unitary invariance and basis independence of `bkmFormMat`, `arithFormMat`, `relEntropyNat` -/

private theorem trace_conj_diag_eq {d : ℕ} (Q A D D' : Matrix (Fin d) (Fin d) ℂ)
    (hQ : Q * Qᴴ = 1) (hinter : D * Q = Q * D') :
    (Qᴴ * A * Q * D').trace = (A * D).trace := by
  calc (Qᴴ * A * Q * D').trace
      = (Qᴴ * A * (Q * D')).trace := by simp only [Matrix.mul_assoc]
    _ = (Qᴴ * A * (D * Q)).trace := by rw [← hinter]
    _ = ((Qᴴ * (A * D)) * Q).trace := by simp only [Matrix.mul_assoc]
    _ = (Q * (Qᴴ * (A * D))).trace := Matrix.trace_mul_comm _ _
    _ = ((Q * Qᴴ) * (A * D)).trace := by simp only [Matrix.mul_assoc]
    _ = (A * D).trace := by rw [hQ, one_mul]

private theorem diag_intertwine_log {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℂ) (ev ev' : Fin d → ℝ)
    (hinter : Matrix.diagonal (fun i => (ev i : ℂ)) * Q =
      Q * Matrix.diagonal (fun i => (ev' i : ℂ))) :
    Matrix.diagonal (fun i => (Real.log (ev i) : ℂ)) * Q =
      Q * Matrix.diagonal (fun i => (Real.log (ev' i) : ℂ)) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : ev i = ev' j
  · rw [h, mul_comm]
  · have hij := congrFun (congrFun hinter i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hsub : ((ev i : ℂ) - (ev' j : ℂ)) * Q i j = 0 := by
      rw [sub_mul, hij, mul_comm (Q i j), sub_self]
    have hneC : (ev i : ℂ) - (ev' j : ℂ) ≠ 0 := fun h0 =>
      h (Complex.ofReal_injective (sub_eq_zero.mp h0))
    have hq : Q i j = 0 := (mul_eq_zero.mp hsub).resolve_left hneC
    rw [hq, mul_zero, zero_mul]

private theorem sum_diag_re_mul_eq_trace_re {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (f : Fin d → ℝ) :
    (∑ i : Fin d, (A i i).re * f i) =
      ((A * Matrix.diagonal (fun i => (f i : ℂ))).trace).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem trace_diag_log_conj {d : ℕ}
    (U V W UW UW' : Matrix (Fin d) (Fin d) ℂ) (ev ev' : Fin d → ℝ)
    (hU : Uᴴ * U = 1) (_hUU : U * Uᴴ = 1)
    (hUW_U : UW * UWᴴ = 1) (hUW_U' : UWᴴ * UW = 1)
    (hUW'_U : UW' * UW'ᴴ = 1) (hUW'_U' : UW'ᴴ * UW' = 1)
    (hspecW : W = UW * Matrix.diagonal (fun i => (ev i : ℂ)) * UWᴴ)
    (hspecUW : U * W * Uᴴ = UW' * Matrix.diagonal (fun i => (ev' i : ℂ)) * UW'ᴴ) :
    ∑ i : Fin d, ((UW'ᴴ * (U * V * Uᴴ) * UW') i i).re * Real.log (ev' i) =
    ∑ i : Fin d, ((UWᴴ * V * UW) i i).re * Real.log (ev i) := by
  have hQ_unit : (UWᴴ * Uᴴ * UW') * (UWᴴ * Uᴴ * UW')ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    calc UWᴴ * Uᴴ * UW' * (UW'ᴴ * (U * UW))
        = UWᴴ * (Uᴴ * ((UW' * UW'ᴴ) * (U * UW))) := by simp only [Matrix.mul_assoc]
      _ = UWᴴ * ((Uᴴ * U) * UW) := by rw [hUW'_U, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = UWᴴ * UW := by rw [hU, Matrix.one_mul]
      _ = 1 := hUW_U'
  have hinter : Matrix.diagonal (fun i => (ev i : ℂ)) * (UWᴴ * Uᴴ * UW') =
      (UWᴴ * Uᴴ * UW') * Matrix.diagonal (fun i => (ev' i : ℂ)) := by
    have h1 : UWᴴ * W = Matrix.diagonal (fun i => (ev i : ℂ)) * UWᴴ := by
      conv_lhs => rw [hspecW]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUW_U', Matrix.one_mul]
    have h2 : (U * W * Uᴴ) * UW' = UW' * Matrix.diagonal (fun i => (ev' i : ℂ)) := by
      conv_lhs => rw [hspecUW]
      rw [Matrix.mul_assoc, hUW'_U', Matrix.mul_one]
    have h3 : W * (Uᴴ * UW') = Uᴴ * (UW' * Matrix.diagonal (fun i => (ev' i : ℂ))) := by
      rw [← h2]
      calc W * (Uᴴ * UW') = (1 * W) * (Uᴴ * UW') := by rw [Matrix.one_mul]
        _ = ((Uᴴ * U) * W) * (Uᴴ * UW') := by rw [hU]
        _ = Uᴴ * (U * W * Uᴴ * UW') := by simp only [Matrix.mul_assoc]
    calc Matrix.diagonal (fun i => (ev i : ℂ)) * (UWᴴ * Uᴴ * UW')
        = (Matrix.diagonal (fun i => (ev i : ℂ)) * UWᴴ) * (Uᴴ * UW') := by
          simp only [Matrix.mul_assoc]
      _ = (UWᴴ * W) * (Uᴴ * UW') := by rw [← h1]
      _ = UWᴴ * (W * (Uᴴ * UW')) := by simp only [Matrix.mul_assoc]
      _ = UWᴴ * (Uᴴ * (UW' * Matrix.diagonal (fun i => (ev' i : ℂ)))) := by rw [h3]
      _ = (UWᴴ * Uᴴ * UW') * Matrix.diagonal (fun i => (ev' i : ℂ)) := by
          simp only [Matrix.mul_assoc]
  have hinter_log := diag_intertwine_log (UWᴴ * Uᴴ * UW') ev ev' hinter
  rw [sum_diag_re_mul_eq_trace_re, sum_diag_re_mul_eq_trace_re]
  apply congrArg Complex.re
  have hconj_V : UW'ᴴ * (U * V * Uᴴ) * UW' =
      (UWᴴ * Uᴴ * UW')ᴴ * (UWᴴ * V * UW) * (UWᴴ * Uᴴ * UW') := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    calc UW'ᴴ * (U * V * Uᴴ) * UW'
        = UW'ᴴ * (U * (1 * (V * (1 * Uᴴ)))) * UW' := by simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = UW'ᴴ * (U * ((UW * UWᴴ) * (V * ((UW * UWᴴ) * Uᴴ)))) * UW' := by rw [hUW_U]
      _ = UW'ᴴ * (U * UW) * (UWᴴ * V * UW) * (UWᴴ * Uᴴ * UW') := by
          simp only [Matrix.mul_assoc]
  rw [hconj_V]
  exact trace_conj_diag_eq (UWᴴ * Uᴴ * UW') (UWᴴ * V * UW) _ _ hQ_unit hinter_log

theorem relEntropyNat_unitary_conj {d : ℕ} (U V W : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (hW : W.IsHermitian) :
    relEntropyNat (U * V * Uᴴ) (U * W * Uᴴ) = relEntropyNat V W := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hUW : (U * W * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hW.eq, Matrix.mul_assoc]
  unfold relEntropyNat
  rw [dite_eq_left hUW, dite_eq_left hW]
  have hS : vnEntropyNat (U * V * Uᴴ) = vnEntropyNat V := by
    unfold vnEntropyNat; rw [matEntropy_unitary_conj U hU V]
  rw [hS]
  have hspecW : W = (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (hW.eigenvalues i : ℂ)) *
      (hW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hW.spectral_theorem
  have hspecUW : U * W * Uᴴ = (hUW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (hUW.eigenvalues i : ℂ)) *
      (hUW.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hUW.spectral_theorem
  have htr := trace_diag_log_conj U V W hW.eigenvectorUnitary hUW.eigenvectorUnitary
    hW.eigenvalues hUW.eigenvalues hU hUU
    (Matrix.mem_unitaryGroup_iff.mp hW.eigenvectorUnitary.2)
    (Matrix.mem_unitaryGroup_iff'.mp hW.eigenvectorUnitary.2)
    (Matrix.mem_unitaryGroup_iff.mp hUW.eigenvectorUnitary.2)
    (Matrix.mem_unitaryGroup_iff'.mp hUW.eigenvectorUnitary.2)
    hspecW hspecUW
  linarith

/-- For diagonal `W = diag(w)` with `w_i > 0`, `bkmFormMat W J = bkmForm w J` and
`arithFormMat W J = arithForm w J`. -/
theorem bkmFormMat_arithFormMat_diag {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i)
    (J : Matrix (Fin d) (Fin d) ℂ) :
    let W := Matrix.diagonal (fun i => (w i : ℂ))
    bkmFormMat W J = bkmForm w J ∧ arithFormMat W J = arithForm w J := by
  intro W
  have hWH : W.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [W]
    · simp [W, Matrix.conjTranspose_apply, h, Ne.symm h]
  obtain ⟨U, hU_eq⟩ : ∃ M : Matrix (Fin d) (Fin d) ℂ, M = hWH.eigenvectorUnitary := ⟨_, rfl⟩
  have hUU : U * Uᴴ = 1 := hU_eq ▸ Matrix.mem_unitaryGroup_iff.mp hWH.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := hU_eq ▸ Matrix.mem_unitaryGroup_iff'.mp hWH.eigenvectorUnitary.2
  have hspec : W = U * Matrix.diagonal (fun i => (hWH.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hWH.spectral_theorem
    simpa [← hU_eq, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using h
  -- U intertwines diag(w) and diag(hWH.eigenvalues), so U i j = 0 whenever w i ≠ hWH.eigenvalues j.
  have hinter : W * U = U * Matrix.diagonal (fun i => (hWH.eigenvalues i : ℂ)) := by
    calc W * U = U * Matrix.diagonal (fun i => (hWH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
          conv_lhs => rw [hspec]
          simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hWH.eigenvalues i : ℂ)) := by rw [hU'U, Matrix.mul_one]
  have hU_zero : ∀ i j : Fin d, w i ≠ hWH.eigenvalues j → U i j = 0 := by
    intro i j hne
    have hij := congrFun (congrFun hinter i) j
    simp only [W, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hsub : ((w i : ℂ) - (hWH.eigenvalues j : ℂ)) * U i j = 0 := by linear_combination hij
    have hneC : (w i : ℂ) - (hWH.eigenvalues j : ℂ) ≠ 0 := fun h =>
      hne (Complex.ofReal_injective (sub_eq_zero.mp h))
    exact (mul_eq_zero.mp hsub).resolve_left hneC
  -- General invariance lemma for ∑_{a,b} |J̃_{ab}|^2 * φ(λ_a, λ_b) = ∑_{i,j} |J_{ij}|^2 * φ(w_i, w_j)
  have hform : ∀ φ : ℝ → ℝ → ℝ,
      ∑ a : Fin d, ∑ b : Fin d, Complex.normSq ((Uᴴ * J * U) a b) * φ (hWH.eigenvalues a) (hWH.eigenvalues b) =
      ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (J i j) * φ (w i) (w j) := by
    intro φ
    -- Notice: for each (a, b), (Uᴴ * J * U) a b * √φ_ab = (Uᴴ * (J ⊙ √φ) * U) a b — even simpler,
    -- work with complex entrywise product: let M_{ij} = J_{ij} * φ(w_i, w_j).
    -- Since U_{ia} ≠ 0 → w_i = λ_a, we have (Uᴴ * M * U)_{ab} = (Uᴴ * J * U)_{ab} * φ(λ_a, λ_b)!
    let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => J i j * (φ (w i) (w j) : ℂ)
    have hUMU : ∀ a b : Fin d,
        (Uᴴ * M * U) a b = (Uᴴ * J * U) a b * (φ (hWH.eigenvalues a) (hWH.eigenvalues b) : ℂ) := by
      intro a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : w i = hWH.eigenvalues a
      · by_cases hj : w j = hWH.eigenvalues b
        · rw [hi, hj]; ring
        · simp [hU_zero j b hj]
      · simp [hU_zero i a hi]
    -- Now compare Tr((Uᴴ * J * U)ᴴ * (Uᴴ * M * U)) = Tr(Jᴴ * M)!
    have htr : ((Uᴴ * J * U)ᴴ * (Uᴴ * M * U)).trace = (Jᴴ * M).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul,
        Matrix.trace_mul_comm Uᴴ, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one]
    have hre := congrArg Complex.re htr
    have hlhs : (((Uᴴ * J * U)ᴴ * (Uᴴ * M * U)).trace).re =
        ∑ a : Fin d, ∑ b : Fin d,
          Complex.normSq ((Uᴴ * J * U) a b) * φ (hWH.eigenvalues a) (hWH.eigenvalues b) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, hUMU]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hrhs : ((Jᴴ * M).trace).re =
        ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (J i j) * φ (w i) (w j) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        M, Matrix.of_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith
  constructor
  · unfold bkmFormMat bkmForm; rw [dif_pos hWH, ← hU_eq]; exact hform logDivDiff
  · unfold arithFormMat arithForm; rw [dif_pos hWH, ← hU_eq]
    have h := hform (fun x y => 2 / (x + y))
    calc ∑ a : Fin d, ∑ b : Fin d, 2 * Complex.normSq ((Uᴴ * J * U) a b) / (hWH.eigenvalues a + hWH.eigenvalues b)
        = ∑ a : Fin d, ∑ b : Fin d, Complex.normSq ((Uᴴ * J * U) a b) * (2 / (hWH.eigenvalues a + hWH.eigenvalues b)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (J i j) * (2 / (w i + w j)) := h
      _ = ∑ i : Fin d, ∑ j : Fin d, 2 * Complex.normSq (J i j) / (w i + w j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Pauli twirling and operator inequality `ρ ≤ 4 (π ⊗ ρ_R)` -/

/-- Pauli expansion of a bipartite matrix `ρ` on `2 * m`:
`ρ = (1/2) ∑_{k : Fin 4} P_k ⊗ J_k`, where `J_0 = partialTraceA ρ` and `J_k = pauliModeBlock ρ k`. -/
theorem bipartite_pauli_expand {m : ℕ} (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    ρ = ((1 / 2 : ℝ) : ℂ) • ∑ k : Fin 4, kronMat (pauliMat k) (pauliModeBlock ρ k) := by
  ext r c
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 r)
  obtain ⟨a, j, rfl⟩ : ∃ (a : Fin 2) (j : Fin m), r = ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ :=
    ⟨⟨r.1 / m, Nat.div_lt_of_lt_mul (by linarith [r.2])⟩, ⟨r.1 % m, Nat.mod_lt _ hm⟩,
     by ext; have := Nat.div_add_mod r.1 m; nlinarith⟩
  obtain ⟨b, l, rfl⟩ : ∃ (b : Fin 2) (l : Fin m), c = ⟨b.1 * m + l.1, by nlinarith [b.2, l.2]⟩ :=
    ⟨⟨c.1 / m, Nat.div_lt_of_lt_mul (by linarith [c.2])⟩, ⟨c.1 % m, Nat.mod_lt _ hm⟩,
     by ext; have := Nat.div_add_mod c.1 m; nlinarith⟩
  have hdm : ∀ (u : Fin 2) (x : Fin m), (u.1 * m + x.1) / m = u.1 ∧ (u.1 * m + x.1) % m = x.1 := fun u x =>
    ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt x.2, zero_add],
     by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2]⟩
  have hmode : ∀ (k : Fin 4) (j l : Fin m),
      pauliModeBlock ρ k j l =
        ∑ u : Fin 2, ∑ v : Fin 2, pauliMat k u v *
          ρ ⟨v.1 * m + j.1, by nlinarith [v.2, j.2]⟩ ⟨u.1 * m + l.1, by nlinarith [u.2, l.2]⟩ := by
    intro k j l
    simp only [pauliModeBlock, partialTraceA, Matrix.of_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    let e : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single j]
    · have he : e (v, j) = ⟨v.1 * m + j.1, by nlinarith [v.2, j.2]⟩ := by
        ext; simp [e, finProdFinEquiv]; ring
      rw [he]
      have h1 : (⟨(u.1 * m + j.1) / m, Nat.div_lt_of_lt_mul (by linarith [(show u.1 * m + j.1 < 2 * m by nlinarith [u.2, j.2])])⟩ : Fin 2) = u := Fin.ext (hdm u j).1
      have h2 : (⟨(v.1 * m + j.1) / m, Nat.div_lt_of_lt_mul (by linarith [(show v.1 * m + j.1 < 2 * m by nlinarith [v.2, j.2])])⟩ : Fin 2) = v := Fin.ext (hdm v j).1
      have h3 : (⟨(u.1 * m + j.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext (hdm u j).2
      have h4 : (⟨(v.1 * m + j.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext (hdm v j).2
      change pauliMat k _ _ * (1 : Matrix (Fin m) (Fin m) ℂ) _ _ * _ = _
      rw [h1, h2, h3, h4, Matrix.one_apply_eq, mul_one]
    · intro x _ hx
      have he : e (v, x) = ⟨v.1 * m + x.1, by nlinarith [v.2, x.2]⟩ := by
        ext; simp [e, finProdFinEquiv]; ring
      rw [he]
      have h3 : (⟨(u.1 * m + j.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext (hdm u j).2
      have h4 : (⟨(v.1 * m + x.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = x := Fin.ext (hdm v x).2
      change pauliMat k _ _ * (1 : Matrix (Fin m) (Fin m) ℂ) _ _ * _ = 0
      rw [h3, h4, Matrix.one_apply_ne (Ne.symm hx), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hd1 : (a.1 * m + j.1) / m = a.1 := (hdm a j).1
  have hm1 : (a.1 * m + j.1) % m = j.1 := (hdm a j).2
  have hd2 : (b.1 * m + l.1) / m = b.1 := (hdm b l).1
  have hm2 : (b.1 * m + l.1) % m = l.1 := (hdm b l).2
  rw [Matrix.smul_apply, Matrix.sum_apply]
  have hterm : ∀ k : Fin 4,
      kronMat (pauliMat k) (pauliModeBlock ρ k)
        ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ ⟨b.1 * m + l.1, by nlinarith [b.2, l.2]⟩ =
      pauliMat k a b * pauliModeBlock ρ k j l := by
    intro k
    simp only [kronMat, Matrix.of_apply, hd1, hm1, hd2, hm2]
  simp_rw [hterm, hmode]
  rw [Fin.sum_univ_four]
  simp only [smul_eq_mul, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;>
    simp [pauliMat, pauliI, pauliX, pauliY, pauliZ] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring)

/-- Pauli twirling identity: `(1/4) ∑_k (P_k ⊗ I) ρ (P_k ⊗ I) = π ⊗ partialTraceA ρ`. -/
theorem pauliTwirl_eq_kron_maxMixed {m : ℕ} (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    ((1 / 4 : ℝ) : ℂ) •
      ∑ k : Fin 4,
        kronMat (pauliMat k) (1 : Matrix (Fin m) (Fin m) ℂ) * ρ *
        kronMat (pauliMat k) (1 : Matrix (Fin m) (Fin m) ℂ) =
      kronMat maxMixed2 (partialTraceA ρ) := by
  -- Use pauliBExt with uniform law p_i = 1/4 and bipartite_pauli_expand.
  have hsum : ∑ i : Fin 4, (1 / 4 : ℝ) = 1 := by norm_num
  have hB : ∀ k : Fin 4,
      ((1 / 4 : ℝ) : ℂ) • ∑ i : Fin 4, pauliMat i * pauliMat k * pauliMat i =
        if k = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := by
    intro k
    have h := pauliB_pauliMat (p := fun _ => (1 / 4 : ℝ)) hsum k
    unfold pauliB at h
    rw [← Finset.smul_sum] at h
    rw [h]
    fin_cases k <;> simp [pauliMultiplier, pauliMat, pauliI] <;> norm_num
  conv_lhs => rw [bipartite_pauli_expand ρ]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
    kronMat_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ k : Fin 4,
      ∑ i : Fin 4, kronMat (pauliMat i * pauliMat k * pauliMat i) (pauliModeBlock ρ k) =
      kronMat (∑ i : Fin 4, pauliMat i * pauliMat k * pauliMat i) (pauliModeBlock ρ k) := by
    intro k
    ext r c; simp [kronMat, Matrix.sum_apply, Finset.sum_mul]
  simp_rw [hinner]
  rw [Finset.smul_sum, Finset.smul_sum]
  have hterm : ∀ k : Fin 4,
      ((1 / 4 : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) •
        kronMat (∑ i : Fin 4, pauliMat i * pauliMat k * pauliMat i) (pauliModeBlock ρ k)) =
      if k = 0 then kronMat maxMixed2 (partialTraceA ρ) else 0 := by
    intro k
    have hsmul : ((1 / 4 : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) •
        kronMat (∑ i : Fin 4, pauliMat i * pauliMat k * pauliMat i) (pauliModeBlock ρ k)) =
      ((1 / 2 : ℝ) : ℂ) •
        kronMat (((1 / 4 : ℝ) : ℂ) • ∑ i : Fin 4, pauliMat i * pauliMat k * pauliMat i)
          (pauliModeBlock ρ k) := by
      ext r c; simp [kronMat]; ring
    rw [hsmul, hB k]
    split_ifs with hk
    · subst hk
      have h0 : pauliModeBlock ρ 0 = partialTraceA ρ := by
        ext j l
        simp [pauliModeBlock, partialTraceA, pauliMat, pauliI, kronMat_one, Fin.sum_univ_two]
      rw [h0]
      ext r c; simp [kronMat, maxMixed2]; ring
    · ext r c; simp [kronMat]
  simp_rw [hterm]
  simp

/-- Operator bound `ρ ≤ 4 (π ⊗ partialTraceA ρ)` for every PSD bipartite matrix `ρ`. -/
theorem posSemidef_le_four_kron_maxMixed {m : ℕ} {ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hρ : ρ.PosSemidef) :
    ((4 : ℂ) • kronMat maxMixed2 (partialTraceA ρ) - ρ).PosSemidef := by
  have htwirl := congrArg (fun M => (4 : ℂ) • M) (pauliTwirl_eq_kron_maxMixed ρ)
  rw [smul_smul] at htwirl
  have h41 : (4 : ℂ) * ((1 / 4 : ℝ) : ℂ) = 1 := by norm_num
  rw [h41, one_smul] at htwirl
  rw [← htwirl, Fin.sum_univ_four]
  have h0 : kronMat (pauliMat 0) (1 : Matrix (Fin m) (Fin m) ℂ) * ρ *
      kronMat (pauliMat 0) (1 : Matrix (Fin m) (Fin m) ℂ) = ρ := by
    have h1 : kronMat (pauliMat 0) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      simpa [pauliMat, pauliI] using kronMat_one 2 m
    rw [h1, Matrix.one_mul, Matrix.mul_one]
  rw [h0]
  have hsub : ρ +
      kronMat (pauliMat 1) 1 * ρ * kronMat (pauliMat 1) 1 +
      kronMat (pauliMat 2) 1 * ρ * kronMat (pauliMat 2) 1 +
      kronMat (pauliMat 3) 1 * ρ * kronMat (pauliMat 3) 1 - ρ =
      kronMat (pauliMat 1) 1 * ρ * kronMat (pauliMat 1) 1 +
      kronMat (pauliMat 2) 1 * ρ * kronMat (pauliMat 2) 1 +
      kronMat (pauliMat 3) 1 * ρ * kronMat (pauliMat 3) 1 := by abel
  rw [hsub]
  have hconj : ∀ k : Fin 4,
      (kronMat (pauliMat k) (1 : Matrix (Fin m) (Fin m) ℂ) * ρ *
       kronMat (pauliMat k) (1 : Matrix (Fin m) (Fin m) ℂ)).PosSemidef := by
    intro k
    have hH : (kronMat (pauliMat k) (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian :=
      kronMat_isHermitian (pauliMat_isHermitian k) Matrix.isHermitian_one
    have h := hρ.mul_mul_conjTranspose_same (kronMat (pauliMat k) (1 : Matrix (Fin m) (Fin m) ℂ))
    rwa [hH.eq] at h
  exact ((hconj 1).add (hconj 2)).add (hconj 3)

/-- `pauliBExt p m` preserves positive semidefiniteness (it is CP). -/
theorem pauliBExt_posSemidef {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hA : A.PosSemidef) :
    (pauliBExt p m A).PosSemidef := by
  unfold pauliBExt
  rw [Fin.sum_univ_four]
  have hterm : ∀ i : Fin 4,
      ((p i : ℂ) • (kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ) * A *
        kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ))).PosSemidef := by
    intro i
    have hH : (kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian :=
      kronMat_isHermitian (pauliMat_isHermitian i) Matrix.isHermitian_one
    have hpsd : (kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ) * A *
        kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ)).PosSemidef := by
      have h := hA.mul_mul_conjTranspose_same (kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ))
      rwa [hH.eq] at h
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd ⊢
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hpsd.1.eq]
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (by rw [Complex.le_def]; exact ⟨hp i, rfl⟩) (hpsd.2 x)
  exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)

/-- `pauliEExt p m` preserves positive semidefiniteness (it is CP). -/
theorem pauliEExt_posSemidef {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hA : A.PosSemidef) :
    (pauliEExt p m A).PosSemidef := by
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : pauliEExt p 0 A = 0 := by ext r c; exact Fin.elim0 (by simpa using r)
    rw [h0]; exact Matrix.PosSemidef.zero
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  -- Explicit Kraus operators K a : Matrix (Fin (4 * m)) (Fin (2 * m)) ℂ:
  -- (K a)_{(i, j), (v, l)} = √(p i) * (P_i)_{a, v} * δ_{j, l}.
  let K : Fin 2 → Matrix (Fin (4 * m)) (Fin (2 * m)) ℂ := fun a =>
    Matrix.of fun r x =>
      let i : Fin 4 := ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
      let v : Fin 2 := ⟨x.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
      if r.1 % m = x.1 % m then ((Real.sqrt (p i) : ℝ) : ℂ) * pauliMat i a v else 0
  have heq : pauliEExt p m A = ∑ a : Fin 2, K a * A * (K a)ᴴ := by
    ext r c
    let i : Fin 4 := ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
    let j : Fin 4 := ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
    let r_ref : Fin m := ⟨r.1 % m, Nat.mod_lt _ hm⟩
    let c_ref : Fin m := ⟨c.1 % m, Nat.mod_lt _ hm⟩
    have hreidx2 : ∀ f : Fin (2 * m) → ℂ,
        ∑ x : Fin (2 * m), f x =
        ∑ u : Fin 2, ∑ b : Fin m, f ⟨u.1 * m + b.1, by nlinarith [u.2, b.2]⟩ := by
      intro f
      let e : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b _ => ?_
      congr 1; ext; simp [e, finProdFinEquiv]; ring
    have hdm : ∀ (u : Fin 2) (b : Fin m), (u.1 * m + b.1) / m = u.1 ∧ (u.1 * m + b.1) % m = b.1 := fun u b =>
      ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt b.2, zero_add],
       by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2]⟩
    have hterm : ∀ a : Fin 2,
        (K a * A * (K a)ᴴ) r c =
          ((Real.sqrt (p i * p j) : ℝ) : ℂ) *
            ∑ u : Fin 2, ∑ v : Fin 2, (pauliMat j u a * pauliMat i a v) *
              A ⟨v.1 * m + r_ref.1, by nlinarith [v.2, r_ref.2]⟩
                ⟨u.1 * m + c_ref.1, by nlinarith [u.2, c_ref.2]⟩ := by
      intro a
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hreidx2]
      have hcoll_y : ∀ u : Fin 2,
          ∑ b : Fin m, (∑ x : Fin (2 * m), K a r x * A x ⟨u.1 * m + b.1, by nlinarith [u.2, b.2]⟩) *
            star (K a c ⟨u.1 * m + b.1, by nlinarith [u.2, b.2]⟩) =
          (∑ v : Fin 2, ((Real.sqrt (p i) : ℝ) : ℂ) * pauliMat i a v *
              A ⟨v.1 * m + r_ref.1, by nlinarith [v.2, r_ref.2]⟩
                ⟨u.1 * m + c_ref.1, by nlinarith [u.2, c_ref.2]⟩) *
            (((Real.sqrt (p j) : ℝ) : ℂ) * pauliMat j u a) := by
        intro u
        rw [Finset.sum_eq_single c_ref]
        · congr 1
          · rw [hreidx2]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_eq_single r_ref]
            · have hv : (⟨(v.1 * m + r_ref.1) / m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; nlinarith [v.2, r_ref.2])⟩ : Fin 2) = v := Fin.ext (hdm v r_ref).1
              have heq_r : r.1 % m = (v.1 * m + r_ref.1) % m := by rw [(hdm v r_ref).2]
              simp only [K, Matrix.of_apply, heq_r, ↓reduceIte, hv]; rfl
            · intro b _ hb
              have hne : r.1 % m ≠ (v.1 * m + b.1) % m := by
                rw [(hdm v b).2]; intro h; apply hb; ext; exact h.symm
              simp only [K, Matrix.of_apply, hne, ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hu : (⟨(u.1 * m + c_ref.1) / m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; nlinarith [u.2, c_ref.2])⟩ : Fin 2) = u := Fin.ext (hdm u c_ref).1
            have heq_c : c.1 % m = (u.1 * m + c_ref.1) % m := by rw [(hdm u c_ref).2]
            simp only [K, Matrix.of_apply, heq_c, ↓reduceIte, hu,
              star_mul', Complex.star_def, Complex.conj_ofReal]
            have hPj : (starRingEnd ℂ) (pauliMat j a u) = pauliMat j u a := by
              have := congrFun (congrFun (pauliMat_isHermitian j).eq u) a
              simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
            rw [hPj]
        · intro b _ hb
          have hne : c.1 % m ≠ (u.1 * m + b.1) % m := by
            rw [(hdm u b).2]; intro h; apply hb; ext; exact h.symm
          simp only [K, Matrix.of_apply, hne, ↓reduceIte, star_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcoll_y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Real.sqrt_mul (hp i), Complex.ofReal_mul]; ring
    simp only [Matrix.sum_apply, hterm, ← Finset.mul_sum, pauliEExt, Matrix.of_apply]
    congr 1
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  rw [heq, Fin.sum_univ_two]
  exact (hA.mul_mul_conjTranspose_same (K 0)).add (hA.mul_mul_conjTranspose_same (K 1))

end

end InfoTheory.PaperProofs.PauliHashingGap
