/-
# Quantum Channel Discrimination Chernoff — Depolarizing vs. Amplitude Damping (Theorems 4 & 5, Appendix B)

This module formalizes Section V and Appendix B of the manuscript:
1. Channel definitions: qubit depolarizing `D_p` (`w = 1 - 3p/4`, `v = p/4`) and
   amplitude damping `A_γ` (`b = √(1 - γ)`).
2. Theorem 4(a) (`thm:dep-ad-fid`, Eqs. 35–37) and Appendix B.1:
   - 1-D reduction `F_A(D_p, A_γ) = min_{x ∈ ℝ} f_{p,γ}(x)`, `F(D_p, A_γ) = min_{x ∈ [0,1]} f_{p,γ}(x)`.
   - `A - κ² = (1 - p)(1 - 2b) + b² > 0`, `4(B² - C κ²) = p² b² + 2(1 - p)(2 - p)(1 - b)² > 0`.
   - Closed-form `x⋆ > 0`, `F_A`, `F = f_{p,γ}(min{x⋆, 1})`, and strict gap criterion `F_A < F ↔ x⋆ > 1 ↔ w(1-b) - v(1+b) > √(2vγ(w+v))`.
3. Appendix B.2 (`app:kw-closed`, Eq. 43):
   - Exact closed form of the Katariya–Wilde geometric Rényi bound `D̂_{1/2}(A_γ ‖ D_p)`.
4. Theorem 4(b) (`thm:dep-ad-fid`, Eq. 38):
   - Exact non-asymptotic collapse on the `γ = 1` boundary: `P_e^{adap}(n) = P_e^{par}(n) = (1/2) (p/2)^n`.
   - Recovery of `ξ_adap(D_p, id_2) = ξ_par(D_p, id_2) = -ln(1 - 3p/4)` at `γ = 0`.
5. Theorem 5(a)–(c) (`thm:dep-ad-sep`, Eqs. 39–41):
   - Zero-noise `m`-query rotated-filter protocol and `m`-query optimality at `p = 0`.
   - Positive-noise bounds `-(1/m) ln(1 - w^m) ≤ ξ̲_adap ≤ ξ̄_adap ≤ ln(4/p)` and `ξ̄_par ≤ -ln(w b²)`.
   - Strict separation when `1 - w^m < (w b²)^m`.
   - `p ↓ 0` limits `ξ_par → -2 ln b` and `Θ_γ(ln(1/p))` adaptive scaling.

Zero `sorry` anywhere; standard Lean axioms only.
-/
import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.UnitaryAlternative

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

private lemma kronMat_finProd' {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (i₁ : Fin m₁) (i₂ : Fin m₂) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    kronMat A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) = A i₁ j₁ * B i₂ j₂ :=
  kronMat_finProdFinEquiv A B i₁ i₂ j₁ j₂

private lemma ofReal_nonneg_complex {x : ℝ} (hx : 0 ≤ x) : (0 : ℂ) ≤ (x : ℂ) :=
  Complex.le_def.mpr ⟨by simpa using hx, by simp⟩

private lemma densityMatrix_ext {d : ℕ} {ρ σ : DensityMatrix d} (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ; cases σ; congr

private lemma vecInner_sub_left {n : ℕ} (u v w : Fin n → ℂ) :
    vecInner (u - v) w = vecInner u w - vecInner v w := by
  simp only [vecInner, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

private lemma vecInner_sub_right {n : ℕ} (u v w : Fin n → ℂ) :
    vecInner u (v - w) = vecInner u v - vecInner u w := by
  simp only [vecInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma applyMat_posSemidef_local {dA dB : ℕ} (N : QuantumChannel dA dB)
    {M : Matrix (Fin dA) (Fin dA) ℂ} (hM : M.PosSemidef) :
    (N.applyMat M).PosSemidef := by
  unfold QuantumChannel.applyMat
  refine Finset.sum_induction (fun i => N.kraus i * M * (N.kraus i)ᴴ) (fun X => X.PosSemidef)
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun i _ => ?_
  exact hM.mul_mul_conjTranspose_same (N.kraus i)

private lemma traceNorm_conjTranspose_local {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    traceNorm Mᴴ = traceNorm M := by
  have h1 : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ), traceNorm Aᴴ ≤ traceNorm A := by
    intro a b A
    rw [traceNorm_eq_sSup_opNorm Aᴴ]
    have hop0 : opNorm (0 : Matrix (Fin a) (Fin b) ℂ) ≤ 1 := by
      rw [opNorm_le_iff zero_le_one]; intro x; simp only [Matrix.zero_mulVec, vecNormSq, Pi.zero_apply,
        norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, one_pow, one_mul]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine csSup_le ⟨0, 0, hop0, by simp⟩ ?_
    rintro _ ⟨U, hU, rfl⟩
    have hUh : opNorm Uᴴ ≤ 1 := by
      rw [opNorm_conjTranspose]; exact hU
    have htr : ‖(U * Aᴴ).trace‖ = ‖(Uᴴ * A).trace‖ := by
      have : (U * Aᴴ).trace = star (A * Uᴴ).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [this, norm_star, Matrix.trace_mul_comm]
    calc (U * Aᴴ).trace.re
        ≤ ‖(U * Aᴴ).trace‖ := Complex.re_le_norm _
      _ = ‖(Uᴴ * A).trace‖ := htr
      _ ≤ opNorm Uᴴ * traceNorm A := norm_trace_mul_le_opNorm_mul_traceNorm Uᴴ A
      _ ≤ 1 * traceNorm A := mul_le_mul_of_nonneg_right hUh (traceNorm_nonneg A)
      _ = traceNorm A := one_mul _
  exact le_antisymm (h1 M) (by simpa [Matrix.conjTranspose_conjTranspose] using h1 Mᴴ)

private lemma traceNorm_left_right_unitary {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ)
    (UL : Matrix (Fin m) (Fin m) ℂ) (UR : Matrix (Fin n) (Fin n) ℂ)
    (hUL_iso : ULᴴ * UL = 1) (hUR_iso : URᴴ * UR = 1) :
    traceNorm (UL * M * UR) = traceNorm M := by
  have hUL_uni : UL * ULᴴ = 1 := mul_eq_one_comm.mp hUL_iso
  have hUR_uni : UR * URᴴ = 1 := mul_eq_one_comm.mp hUR_iso
  have hop_iso : ∀ {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ), Wᴴ * W = 1 → opNorm W ≤ 1 := fun W hW => by
    rw [opNorm_le_iff zero_le_one]; intro x; rw [one_pow, one_mul]
    have h : (vecNormSq (W.mulVec x) : ℂ) = (vecNormSq x : ℂ) := by
      rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
    exact (by exact_mod_cast h : vecNormSq (W.mulVec x) = vecNormSq x).le
  have hle : ∀ (A : Matrix (Fin m) (Fin n) ℂ) (V1 : Matrix (Fin m) (Fin m) ℂ) (V2 : Matrix (Fin n) (Fin n) ℂ),
      V1ᴴ * V1 = 1 → V2ᴴ * V2 = 1 → traceNorm (V1 * A * V2) ≤ traceNorm A := fun A V1 V2 h1 h2 => by
    have hV2h : opNorm V2ᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hop_iso V2 h2
    calc traceNorm (V1 * A * V2)
        = traceNorm (V2ᴴ * (V1 * A)ᴴ) := by rw [← traceNorm_conjTranspose_local, Matrix.conjTranspose_mul]
      _ ≤ opNorm V2ᴴ * traceNorm (V1 * A)ᴴ := traceNorm_mul_le_opNorm_mul_traceNorm _ _
      _ ≤ 1 * traceNorm (V1 * A)ᴴ := mul_le_mul_of_nonneg_right hV2h (traceNorm_nonneg _)
      _ = traceNorm (V1 * A) := by rw [one_mul, traceNorm_conjTranspose_local]
      _ ≤ opNorm V1 * traceNorm A := traceNorm_mul_le_opNorm_mul_traceNorm _ _
      _ ≤ 1 * traceNorm A := mul_le_mul_of_nonneg_right (hop_iso V1 h1) (traceNorm_nonneg _)
      _ = traceNorm A := one_mul _
  refine le_antisymm (hle M UL UR hUL_iso hUR_iso) ?_
  have hinv : ULᴴ * (UL * M * UR) * URᴴ = M := by
    calc ULᴴ * (UL * M * UR) * URᴴ = (ULᴴ * UL) * M * (UR * URᴴ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hUL_iso, hUR_uni, Matrix.one_mul, Matrix.mul_one]
  calc traceNorm M = traceNorm (ULᴴ * (UL * M * UR) * URᴴ) := by rw [hinv]
    _ ≤ traceNorm (UL * M * UR) := hle _ ULᴴ URᴴ
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hUL_uni)
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hUR_uni)

/-! ## Section 1: Depolarizing and Amplitude-Damping Channel Definitions -/

/-- Qubit depolarizing channel `D_p(ρ) = (1 - p) ρ + (p/2) I_2` with Kraus operators
    `√w I, √v X, √v Y, √v Z` where `w = 1 - 3p/4`, `v = p/4`. -/
noncomputable def depolarizingChannelPaper (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QuantumChannel 2 2 where
  numKraus := 4
  kraus := fun i =>
    let sw := Real.sqrt (1 - 3 * p / 4)
    let sv := Real.sqrt (p / 4)
    match i with
    | ⟨0, _⟩ => (sw : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    | ⟨1, _⟩ => Matrix.of fun r c => if r ≠ c then (sv : ℂ) else 0
    | ⟨2, _⟩ => Matrix.of fun r c => if r = 0 ∧ c = 1 then -Complex.I * (sv : ℂ)
                                     else if r = 1 ∧ c = 0 then Complex.I * (sv : ℂ) else 0
    | ⟨3, _⟩ => Matrix.diagonal fun r : Fin 2 => if r = 0 then (sv : ℂ) else -(sv : ℂ)
  tracePreserving := by
    have hw2 : Real.sqrt (1 - 3 * p / 4) ^ 2 = 1 - 3 * p / 4 := Real.sq_sqrt (by linarith)
    have hp2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp [Matrix.sum_apply, Fin.sum_univ_four, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h4, map_ofNat]
      try (apply Complex.ext <;> (simp; try (rw [← sq, hw2]; ring_nf; linarith [hp2]))))

/-- Qubit amplitude-damping channel `A_γ` (`γ ∈ [0, 1]`, `b = √(1 - γ)`) with Kraus operators
    `B = diag(1, b)` and `J = √γ |0⟩⟨1|`. -/
noncomputable def amplitudeDampingChannel (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    QuantumChannel 2 2 where
  numKraus := 2
  kraus := fun i =>
    let b := Real.sqrt (1 - γ)
    let sg := Real.sqrt γ
    match i with
    | ⟨0, _⟩ => Matrix.diagonal fun r : Fin 2 => if r = 0 then (1 : ℂ) else (b : ℂ)
    | ⟨1, _⟩ => Matrix.of fun r c => if r = 0 ∧ c = 1 then (sg : ℂ) else 0
  tracePreserving := by
    have hb2 : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ := Real.mul_self_sqrt (by linarith)
    have hg2 : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ0
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp [Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply]
      try (apply Complex.ext <;> simp <;> nlinarith [hb2, hg2]))

/-- 1-D objective `f_{p,γ}(x)` (Eq. 35). -/
noncomputable def depAdObj (p γ x : ℝ) : ℝ :=
  let w := 1 - 3 * p / 4
  let v := p / 4
  let b := Real.sqrt (1 - γ)
  Real.sqrt (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) + Real.sqrt (2 * v * γ) * |x|

/-! ## Section 2: Theorem 4(a) & Appendix B.1 — Closed-Form Amortized and Single-Letter Fidelity -/

/-- For any `2 × 2` trace-1 matrix `X`, `depAdObj p γ (X 1 1).re ≤ traceNorm (transferMap D_p A_γ X)`,
    with equality on real diagonal matrices `diag(1 - x, x)`. -/
private lemma depAd_transferMap_traceNorm (p γ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let Dp := depolarizingChannelPaper p hp0 hp1
    let Ag := amplitudeDampingChannel γ hγ0 hγ1
    (∀ x : ℝ, traceNorm (transferMap Dp Ag (Matrix.diagonal fun i : Fin 2 => if i = 0 then ((1 - x : ℝ) : ℂ) else (x : ℂ))) =
      depAdObj p γ x) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 →
      depAdObj p γ (X 1 1).re ≤ traceNorm (transferMap Dp Ag X)) := by
  intro Dp Ag
  let w := 1 - 3 * p / 4
  let v := p / 4
  let b := Real.sqrt (1 - γ)
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hsw2 : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw0
  have hsv2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0
  have hsg2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0
  -- Helper: evaluate `traceNorm (transferMap Dp Ag (diag(1 - z, z)))` for ANY complex `z : ℂ`
  have hdiag_norm : ∀ z : ℂ,
      traceNorm (transferMap Dp Ag (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 - z) else z)) =
      Real.sqrt (w * ‖1 - ((1 - b : ℝ) : ℂ) * z‖ ^ 2 + v * ‖1 - ((1 + b : ℝ) : ℂ) * z‖ ^ 2) +
      Real.sqrt (2 * v * γ) * ‖z‖ := by
    intro z
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 - z) else z
    let M : Matrix (Fin 2) (Fin 4) ℂ := transferMap Dp Ag X
    -- Compute the 8 entries of `M` (`M b_idx d_idx = Tr((Dp.kraus d_idx)ᴴ * Ag.kraus b_idx * X)`)
    let d0 : Fin Dp.numKraus := ⟨0, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
    let d1 : Fin Dp.numKraus := ⟨1, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
    let d2 : Fin Dp.numKraus := ⟨2, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
    let d3 : Fin Dp.numKraus := ⟨3, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
    let a0 : Fin Ag.numKraus := ⟨0, by dsimp [Ag, amplitudeDampingChannel]; omega⟩
    let a1 : Fin Ag.numKraus := ⟨1, by dsimp [Ag, amplitudeDampingChannel]; omega⟩
    have hM00 : M 0 0 = (Real.sqrt w : ℂ) * (1 - ((1 - b : ℝ) : ℂ) * z) := by
      change ((Dp.kraus d0)ᴴ * Ag.kraus a0 * X).trace = _
      simp only [Dp, Ag, depolarizingChannelPaper, amplitudeDampingChannel, d0, a0, X,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_two,
        ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, Complex.star_def, Complex.conj_ofReal]
      dsimp only [w, b]; push_cast; ring
    have hM01 : M 0 1 = 0 := by
      change ((Dp.kraus d1)ᴴ * Ag.kraus a0 * X).trace = _
      simp [Dp, Ag, depolarizingChannelPaper, amplitudeDampingChannel, d1, a0, X,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have hM02 : M 0 2 = 0 := by
      change ((Dp.kraus d2)ᴴ * Ag.kraus a0 * X).trace = _
      simp [Dp, Ag, depolarizingChannelPaper, amplitudeDampingChannel, d2, a0, X,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have hM03 : M 0 3 = (Real.sqrt v : ℂ) * (1 - ((1 + b : ℝ) : ℂ) * z) := by
      change ((Dp.kraus d3)ᴴ * Ag.kraus a0 * X).trace = _
      simp only [Dp, Ag, depolarizingChannelPaper, amplitudeDampingChannel, d3, a0, X,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        zero_ne_one, Nat.reduceEqDiff, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
        Complex.star_def, map_neg, Complex.conj_ofReal]
      dsimp only [v, b]; push_cast; ring
    have hM10 : M 1 0 = 0 := by
      change ((Dp.kraus d0)ᴴ * Ag.kraus a1 * X).trace = _
      simp [Dp, Ag, depolarizingChannelPaper, amplitudeDampingChannel, d0, a1, X,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have hM11 : M 1 1 = (Real.sqrt v : ℂ) * (Real.sqrt γ : ℂ) * z := by
      change ((Dp.kraus d1)ᴴ * Ag.kraus a1 * X).trace = _
      simp only [Dp, Ag, depolarizingChannelPaper, amplitudeDampingChannel, d1, a1, X,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff, ne_eq, not_true_eq_false, not_false_eq_true,
        and_true, and_false, false_and, true_and, zero_mul, mul_zero, add_zero, zero_add,
        Complex.star_def, Complex.conj_ofReal]
      rfl
    have hM12 : M 1 2 = Complex.I * (Real.sqrt v : ℂ) * (Real.sqrt γ : ℂ) * z := by
      change ((Dp.kraus d2)ᴴ * Ag.kraus a1 * X).trace = _
      simp only [Dp, Ag, depolarizingChannelPaper, amplitudeDampingChannel, d2, a1, X,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff, and_true, and_false, false_and, true_and,
        zero_mul, mul_zero, add_zero, zero_add, Complex.star_def, map_mul, map_neg,
        Complex.conj_ofReal, Complex.conj_I]
      dsimp only [v]; ring
    have hM13 : M 1 3 = 0 := by
      change ((Dp.kraus d3)ᴴ * Ag.kraus a1 * X).trace = _
      simp [Dp, Ag, depolarizingChannelPaper, amplitudeDampingChannel, d3, a1, X,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    -- `M * Mᴴ` is `2 × 2` diagonal with entries `c0^2` and `c1^2`!
    let c0 : ℝ := Real.sqrt (w * ‖1 - ((1 - b : ℝ) : ℂ) * z‖ ^ 2 + v * ‖1 - ((1 + b : ℝ) : ℂ) * z‖ ^ 2)
    let c1 : ℝ := Real.sqrt (2 * v * γ) * ‖z‖
    have hc0_nn : 0 ≤ c0 := Real.sqrt_nonneg _
    have hc1_nn : 0 ≤ c1 := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hMM : M * Mᴴ = Matrix.diagonal fun i : Fin 2 => if i = 0 then ((c0 ^ 2 : ℝ) : ℂ) else ((c1 ^ 2 : ℝ) : ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
          Fin.mk_zero, Fin.mk_one, hM00, hM01, hM02, hM03, star_zero, mul_zero, add_zero, ↓reduceIte]
        have hsq : ∀ u : ℂ, u * (starRingEnd ℂ) u = ((‖u‖ ^ 2 : ℝ) : ℂ) := fun u => by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [Complex.star_def, hsq, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), hsw2, hsv2, ← Complex.ofReal_add]
        congr 1; dsimp [c0]; rw [Real.sq_sqrt (by positivity)]
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
          hM00, hM01, hM02, hM03, hM10, hM11, hM12, hM13]
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
          hM00, hM01, hM02, hM03, hM10, hM11, hM12, hM13]
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_four,
          Fin.mk_zero, Fin.mk_one, hM10, hM11, hM12, hM13, star_zero, mul_zero, zero_add, add_zero, ↓reduceIte,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one]
        have hsq : ∀ u : ℂ, u * (starRingEnd ℂ) u = ((‖u‖ ^ 2 : ℝ) : ℂ) := fun u => by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [Complex.star_def, hsq]
        have hn1 : ‖(Real.sqrt v : ℂ) * (Real.sqrt γ : ℂ) * z‖ ^ 2 = v * γ * ‖z‖ ^ 2 := by
          rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), hsv2, hsg2]
        have hn2 : ‖Complex.I * (Real.sqrt v : ℂ) * (Real.sqrt γ : ℂ) * z‖ ^ 2 = v * γ * ‖z‖ ^ 2 := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow, mul_pow,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (Real.sqrt_nonneg _), hsv2, hsg2]
        rw [hn1, hn2, ← Complex.ofReal_add]
        congr 1; dsimp [c1]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hD_psd : (Matrix.diagonal fun i : Fin 2 => if i = 0 then (c0 : ℂ) else (c1 : ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun u => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_two, Pi.star_apply,
        ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one, zero_mul, mul_zero, add_zero, zero_add]
      have h0 : 0 ≤ (c0 : ℂ) * (star (u 0) * u 0) := by
        rw [mul_comm (star (u 0)), Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.le_def]
        exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact mul_nonneg hc0_nn (Complex.normSq_nonneg _),
          by simp only [Complex.zero_im, Complex.ofReal_im]⟩
      have h1 : 0 ≤ (c1 : ℂ) * (star (u 1) * u 1) := by
        rw [mul_comm (star (u 1)), Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.le_def]
        exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact mul_nonneg hc1_nn (Complex.normSq_nonneg _),
          by simp only [Complex.zero_im, Complex.ofReal_im]⟩
      have hrew : star (u 0) * ((c0 : ℂ) * u 0) + star (u 1) * ((c1 : ℂ) * u 1) =
          (c0 : ℂ) * (star (u 0) * u 0) + (c1 : ℂ) * (star (u 1) * u 1) := by ring
      rw [hrew]; exact add_nonneg h0 h1
    have hsqrt : CFC.sqrt ((Mᴴ)ᴴ * Mᴴ) = Matrix.diagonal fun i : Fin 2 => if i = 0 then (c0 : ℂ) else (c1 : ℂ) := by
      rw [Matrix.conjTranspose_conjTranspose]
      refine (CFC.sqrt_eq_iff (M * Mᴴ) _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_self_mul_conjTranspose M))
        (Matrix.nonneg_iff_posSemidef.mpr hD_psd)).mpr ?_
      rw [hMM]; ext i j; fin_cases i <;> fin_cases j <;> (
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, sq])
    change traceNorm M = c0 + c1
    rw [← traceNorm_conjTranspose_local M]; unfold traceNorm
    rw [hsqrt]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  constructor
  · intro x
    have h := hdiag_norm (x : ℂ)
    have h1 : (Matrix.diagonal fun i : Fin 2 => if i = 0 then ((1 - x : ℝ) : ℂ) else (x : ℂ)) =
        Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 - (x : ℂ)) else (x : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h1, h]
    have hn1 : ‖1 - ((1 - b : ℝ) : ℂ) * (x : ℂ)‖ ^ 2 = (1 - (1 - b) * x) ^ 2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hn2 : ‖1 - ((1 + b : ℝ) : ℂ) * (x : ℂ)‖ ^ 2 = (1 - (1 + b) * x) ^ 2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hn1, hn2, Complex.norm_real, Real.norm_eq_abs]; rfl
  · intro X hX
    -- Z-twirling: `X_diag = (1/2) (X + Z X Z)` has `traceNorm (transferMap Dp Ag X_diag) ≤ traceNorm (transferMap Dp Ag X)`
    let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else (-1 : ℂ)
    let U_L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : ℂ) else (-1 : ℂ)
    let U_R : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i : Fin 4 =>
      if i = 0 ∨ i = 3 then (1 : ℂ) else (-1 : ℂ)
    have hUL_iso : U_Lᴴ * U_L = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [U_L, Matrix.mul_apply, Fin.sum_univ_two]
    have hUR_iso : U_Rᴴ * U_R = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [U_R, Matrix.mul_apply, Fin.sum_univ_four]
    -- Direct check: `transferMap Dp Ag (Z * X * Z) = U_L * transferMap Dp Ag X * U_R`
    let MX : Matrix (Fin 2) (Fin 4) ℂ := transferMap Dp Ag X
    let MZXZ : Matrix (Fin 2) (Fin 4) ℂ := transferMap Dp Ag (Z * X * Z)
    have hcov : MZXZ = U_L * MX * U_R := by
      ext a c
      have hrhs : (U_L * MX * U_R) a c =
          (if a = 0 then (1 : ℂ) else (-1 : ℂ)) * MX a c * (if c = 0 ∨ c = 3 then (1 : ℂ) else (-1 : ℂ)) := by
        simp only [U_L, U_R, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [hrhs]
      fin_cases a <;> fin_cases c <;> (
        change ((Dp.kraus _)ᴴ * Ag.kraus _ * (Z * X * Z)).trace = _ * ((Dp.kraus _)ᴴ * Ag.kraus _ * X).trace * _
        simp only [Dp, Ag, depolarizingChannelPaper, amplitudeDampingChannel, Z,
          Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_two,
          Fin.mk_zero, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one,
          Nat.reduceEqDiff, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, false_and, true_and,
          or_true, or_false, true_or, false_or, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
          neg_mul, mul_neg, neg_neg, Complex.star_def, map_mul, map_neg, map_zero, map_one,
          Complex.conj_ofReal, Complex.conj_I]
        try norm_num
        try ring)
    have htn_cov : traceNorm (transferMap Dp Ag (Z * X * Z)) = traceNorm (transferMap Dp Ag X) := by
      change traceNorm MZXZ = traceNorm MX
      rw [hcov, traceNorm_left_right_unitary MX U_L U_R hUL_iso hUR_iso]
    let Xdiag : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (X + Z * X * Z)
    have hXdiag_eq : Xdiag = Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 - X 1 1) else X 1 1 := by
      have hX00 : X 0 0 = 1 - X 1 1 := by
        have h := hX; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h; linear_combination h
      ext i j; fin_cases i <;> fin_cases j <;> (
        simp [Xdiag, Z, Matrix.mul_apply, Fin.sum_univ_two, hX00]
        try ring)
    have hlin : transferMap Dp Ag Xdiag = ((1 / 2 : ℝ) : ℂ) • (transferMap Dp Ag X + transferMap Dp Ag (Z * X * Z)) := by
      ext a c
      simp only [Xdiag, transferMap, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add]
    have htn_le : traceNorm (transferMap Dp Ag Xdiag) ≤ traceNorm (transferMap Dp Ag X) := by
      calc traceNorm (transferMap Dp Ag Xdiag)
          = (1 / 2 : ℝ) * traceNorm (transferMap Dp Ag X + transferMap Dp Ag (Z * X * Z)) := by
              rw [hlin, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (traceNorm (transferMap Dp Ag X) + traceNorm (transferMap Dp Ag (Z * X * Z))) :=
              mul_le_mul_of_nonneg_left (traceNorm_add_le _ _) (by norm_num)
        _ = traceNorm (transferMap Dp Ag X) := by rw [htn_cov]; ring
    rw [hXdiag_eq, hdiag_norm (X 1 1)] at htn_le
    -- Bound real part `depAdObj p γ (X 1 1).re ≤ ...`
    have hre1 : (1 - (1 - b) * (X 1 1).re) ^ 2 ≤ ‖1 - ((1 - b : ℝ) : ℂ) * X 1 1‖ ^ 2 := by
      have h := Complex.abs_re_le_norm (1 - ((1 - b : ℝ) : ℂ) * X 1 1)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hsq
      simpa [Complex.sub_re, Complex.mul_re] using hsq
    have hre2 : (1 - (1 + b) * (X 1 1).re) ^ 2 ≤ ‖1 - ((1 + b : ℝ) : ℂ) * X 1 1‖ ^ 2 := by
      have h := Complex.abs_re_le_norm (1 - ((1 + b : ℝ) : ℂ) * X 1 1)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hsq
      simpa [Complex.sub_re, Complex.mul_re] using hsq
    have hre3 : |(X 1 1).re| ≤ ‖X 1 1‖ := Complex.abs_re_le_norm (X 1 1)
    have hle_obj : depAdObj p γ (X 1 1).re ≤
        Real.sqrt (w * ‖1 - ((1 - b : ℝ) : ℂ) * X 1 1‖ ^ 2 + v * ‖1 - ((1 + b : ℝ) : ℂ) * X 1 1‖ ^ 2) +
        Real.sqrt (2 * v * γ) * ‖X 1 1‖ := by
      unfold depAdObj
      refine add_le_add (Real.sqrt_le_sqrt ?_) (mul_le_mul_of_nonneg_left hre3 (Real.sqrt_nonneg _))
      exact add_le_add (mul_le_mul_of_nonneg_left hre1 hw0) (mul_le_mul_of_nonneg_left hre2 hv0)
    exact hle_obj.trans htn_le

set_option maxHeartbeats 800000 in
/-- **Theorem 4(a) (`thm:dep-ad-fid`, Eqs. 35–37) & Appendix B.1**:
    Convexity (and strict convexity for `p > 0, γ < 1`), closed-form amortized and single-letter
    root fidelities for `(D_p, A_γ)`, strict positivity `A - κ² > 0` and `x⋆ > 0`, and the exact
    gap criterion `F_A < F ↔ x⋆ > 1` on `(0, 1] × [0, 1)`. -/
theorem theorem4_a (p γ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let Dp := depolarizingChannelPaper p hp0 hp1
    let Ag := amplitudeDampingChannel γ hγ0 hγ1
    let w := 1 - 3 * p / 4
    let v := p / 4
    let b := Real.sqrt (1 - γ)
    let A := w * (1 - b) ^ 2 + v * (1 + b) ^ 2
    let B := w * (1 - b) + v * (1 + b)
    let κ := Real.sqrt (2 * v * γ)
    (amortizedRootFidelity Dp Ag = sInf (Set.range (depAdObj p γ))) ∧
    (channelRootFidelity Dp Ag = sInf ((depAdObj p γ) '' Set.Icc 0 1)) ∧
    ConvexOn ℝ Set.univ (depAdObj p γ) ∧
    ((0 < p ∧ γ < 1) →
      let xstar := (B - 2 * b * κ * Real.sqrt (w * v / (A - κ ^ 2))) / A
      let FA_closed := (κ * B + 2 * b * Real.sqrt (w * v * (A - κ ^ 2))) / A
      StrictConvexOn ℝ Set.univ (depAdObj p γ) ∧
      0 < A - κ ^ 2 ∧
      0 < xstar ∧
      amortizedRootFidelity Dp Ag = FA_closed ∧
      (∀ x : ℝ, depAdObj p γ xstar ≤ depAdObj p γ x) ∧
      (∀ x : ℝ, depAdObj p γ x = depAdObj p γ xstar → x = xstar) ∧
      channelRootFidelity Dp Ag = depAdObj p γ (min xstar 1) ∧
      (amortizedRootFidelity Dp Ag < channelRootFidelity Dp Ag ↔ 1 < xstar) ∧
      (1 < xstar ↔ w * (1 - b) - v * (1 + b) > Real.sqrt (2 * v * γ * (w + v)))) := by
  intro Dp Ag w v b A B κ
  have hred := depAd_transferMap_traceNorm p γ hp0 hp1 hγ0 hγ1
  have hdiag_psd : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (Matrix.diagonal fun i : Fin 2 => if i = 0 then ((1 - x : ℝ) : ℂ) else (x : ℂ)).PosSemidef := fun x hx0 hx1 => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun u => ?_⟩
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_two, Pi.star_apply,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one, zero_mul, mul_zero, add_zero, zero_add]
    have h0 : 0 ≤ ((1 - x : ℝ) : ℂ) * (star (u 0) * u 0) := by
      rw [mul_comm (star (u 0)), Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.le_def]
      exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact mul_nonneg (by linarith) (Complex.normSq_nonneg _),
        by simp only [Complex.zero_im, Complex.ofReal_im]⟩
    have h1 : 0 ≤ (x : ℂ) * (star (u 1) * u 1) := by
      rw [mul_comm (star (u 1)), Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.le_def]
      exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact mul_nonneg hx0 (Complex.normSq_nonneg _),
        by simp only [Complex.zero_im, Complex.ofReal_im]⟩
    have hrew : star (u 0) * (((1 - x : ℝ) : ℂ) * u 0) + star (u 1) * ((x : ℂ) * u 1) =
        ((1 - x : ℝ) : ℂ) * (star (u 0) * u 0) + (x : ℂ) * (star (u 1) * u 1) := by ring
    rw [hrew]; exact add_nonneg h0 h1
  have hdiag_tr : ∀ x : ℝ, (Matrix.diagonal fun i : Fin 2 => if i = 0 then ((1 - x : ℝ) : ℂ) else (x : ℂ)).trace = 1 := fun x => by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  -- Part 1: `amortizedRootFidelity Dp Ag = sInf (Set.range (depAdObj p γ))`
  have hFA_inf : amortizedRootFidelity Dp Ag = sInf (Set.range (depAdObj p γ)) := by
    obtain ⟨hprimal, ⟨Xstar, hXstar_tr, hXstar⟩, _⟩ := theorem1_primal (by norm_num : 0 < 2) Dp Ag
    rw [hprimal]
    apply le_antisymm
    · refine le_csInf ⟨depAdObj p γ 0, 0, rfl⟩ ?_
      rintro _ ⟨x, rfl⟩
      have hbdd : BddBelow {r : ℝ | ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 1 ∧ r = traceNorm (transferMap Dp Ag X)} := by
        refine ⟨0, ?_⟩; rintro _ ⟨_, _, rfl⟩; exact traceNorm_nonneg _
      rw [← hred.1 x]
      exact csInf_le hbdd ⟨_, hdiag_tr x, rfl⟩
    · refine le_csInf ⟨_, Xstar, hXstar_tr, rfl⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      have hbdd : BddBelow (Set.range (depAdObj p γ)) := by
        refine ⟨0, ?_⟩; rintro _ ⟨x, rfl⟩; unfold depAdObj; positivity
      exact (csInf_le hbdd ⟨(X 1 1).re, rfl⟩).trans (hred.2 X hX)
  -- Part 2: `channelRootFidelity Dp Ag = sInf ((depAdObj p γ) '' Set.Icc 0 1)`
  have hF_inf : channelRootFidelity Dp Ag = sInf ((depAdObj p γ) '' Set.Icc 0 1) := by
    obtain ⟨hch, ⟨ρstar, hρstar⟩⟩ := theorem1_channelFidelity (by norm_num : 0 < 2) Dp Ag
    rw [hch]
    apply le_antisymm
    · refine le_csInf ⟨depAdObj p γ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
      have hbdd : BddBelow {r : ℝ | ∃ ρ : DensityMatrix 2, r = traceNorm (transferMap Dp Ag ρ.mat)} := by
        refine ⟨0, ?_⟩; rintro _ ⟨_, rfl⟩; exact traceNorm_nonneg _
      let ρx : DensityMatrix 2 := ⟨_, hdiag_psd x hx0 hx1, hdiag_tr x⟩
      rw [← hred.1 x]
      exact csInf_le hbdd ⟨ρx, rfl⟩
    · refine le_csInf ⟨_, ρstar, rfl⟩ ?_
      rintro _ ⟨ρ, rfl⟩
      have hx0 : 0 ≤ (ρ.mat 1 1).re := by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 (Pi.single 1 1)
        rw [Complex.le_def] at h; simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h.1
      have hx1 : (ρ.mat 1 1).re ≤ 1 := by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 (Pi.single 0 1)
        rw [Complex.le_def] at h
        have h0 : 0 ≤ (ρ.mat 0 0).re := by simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h.1
        have htr := congrArg Complex.re ρ.trace_one
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr; linarith
      have hbdd : BddBelow ((depAdObj p γ) '' Set.Icc 0 1) := by
        refine ⟨0, ?_⟩; rintro _ ⟨x, _, rfl⟩; unfold depAdObj; positivity
      exact (csInf_le hbdd ⟨(ρ.mat 1 1).re, ⟨hx0, hx1⟩, rfl⟩).trans (hred.2 ρ.mat ρ.trace_one)
  -- Global convexity of `depAdObj p γ` for all `(p, γ) ∈ [0, 1]^2`
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hconv : ConvexOn ℝ Set.univ (depAdObj p γ) := by
    refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab => ?_⟩
    unfold depAdObj
    have hsqrt_conv : Real.sqrt (w * (1 - (1 - b) * (a * x + b' * y)) ^ 2 + v * (1 - (1 + b) * (a * x + b' * y)) ^ 2) ≤
        a * Real.sqrt (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) +
        b' * Real.sqrt (w * (1 - (1 - b) * y) ^ 2 + v * (1 - (1 + b) * y) ^ 2) := by
      have h1 : 1 - (1 - b) * (a * x + b' * y) = a * (1 - (1 - b) * x) + b' * (1 - (1 - b) * y) := by
        linear_combination -hab
      have h2 : 1 - (1 + b) * (a * x + b' * y) = a * (1 - (1 + b) * x) + b' * (1 - (1 + b) * y) := by
        linear_combination -hab
      rw [h1, h2]
      have hsw2 : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw0
      have hsv2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0
      set u1 := Real.sqrt w * (1 - (1 - b) * x); set u2 := Real.sqrt w * (1 - (1 - b) * y)
      set v1 := Real.sqrt v * (1 - (1 + b) * x); set v2 := Real.sqrt v * (1 - (1 + b) * y)
      have hsq_le : w * (a * (1 - (1 - b) * x) + b' * (1 - (1 - b) * y)) ^ 2 +
          v * (a * (1 - (1 + b) * x) + b' * (1 - (1 + b) * y)) ^ 2 ≤
          (a * Real.sqrt (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) +
           b' * Real.sqrt (w * (1 - (1 - b) * y) ^ 2 + v * (1 - (1 + b) * y) ^ 2)) ^ 2 := by
        have hcs : u1 * u2 + v1 * v2 ≤ Real.sqrt (u1 ^ 2 + v1 ^ 2) * Real.sqrt (u2 ^ 2 + v2 ^ 2) := by
          have hsq : (u1 * u2 + v1 * v2) ^ 2 ≤ (u1 ^ 2 + v1 ^ 2) * (u2 ^ 2 + v2 ^ 2) := by
            have := sq_nonneg (u1 * v2 - u2 * v1); linarith only [this]
          exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; exact hsq)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have hu1 : u1 ^ 2 + v1 ^ 2 = w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2 := by
          dsimp [u1, v1]; rw [mul_pow, mul_pow, hsw2, hsv2]
        have hu2 : u2 ^ 2 + v2 ^ 2 = w * (1 - (1 - b) * y) ^ 2 + v * (1 - (1 + b) * y) ^ 2 := by
          dsimp [u2, v2]; rw [mul_pow, mul_pow, hsw2, hsv2]
        have hcross : w * (1 - (1 - b) * x) * (1 - (1 - b) * y) + v * (1 - (1 + b) * x) * (1 - (1 + b) * y) =
            u1 * u2 + v1 * v2 := by
          dsimp [u1, u2, v1, v2]
          linear_combination -(1 - (1 - b) * x) * (1 - (1 - b) * y) * hsw2 - (1 - (1 + b) * x) * (1 - (1 + b) * y) * hsv2
        rw [hu1, hu2] at hcs
        conv_rhs => rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hmul_ab : 2 * a * b' * (u1 * u2 + v1 * v2) ≤
            2 * a * b' * (Real.sqrt (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) *
              Real.sqrt (w * (1 - (1 - b) * y) ^ 2 + v * (1 - (1 + b) * y) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        have hexp : w * (a * (1 - (1 - b) * x) + b' * (1 - (1 - b) * y)) ^ 2 +
            v * (a * (1 - (1 + b) * x) + b' * (1 - (1 + b) * y)) ^ 2 =
            a ^ 2 * (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) +
            b' ^ 2 * (w * (1 - (1 - b) * y) ^ 2 + v * (1 - (1 + b) * y) ^ 2) +
            2 * a * b' * (u1 * u2 + v1 * v2) := by
          rw [← hcross]; ring
        linarith only [hexp, hmul_ab]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
    have habs : |a * x + b' * y| ≤ a * |x| + b' * |y| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb'])
    have hκ_le : Real.sqrt (2 * v * γ) * |a * x + b' * y| ≤
        Real.sqrt (2 * v * γ) * (a * |x| + b' * |y|) := mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg _)
    simp only [smul_eq_mul]; linarith only [hsqrt_conv, hκ_le]
  refine ⟨hFA_inf, hF_inf, hconv, ?_⟩
  -- Part 3: Closed-form analysis & strict convexity for `(p, γ) ∈ (0, 1] × [0, 1)`
  rintro ⟨hp_pos, hγ_lt1⟩
  have hw_pos : 0 < w := by dsimp [w]; linarith
  have hv_pos : 0 < v := by dsimp [v]; linarith
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_le1 : b ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hb2 : b ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have hκ_nn : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ2 : κ ^ 2 = 2 * v * γ := Real.sq_sqrt (by positivity)
  have hγ_eq : γ = 1 - b ^ 2 := by linarith
  -- Strict convexity of `depAdObj p γ` on `ℝ` for `p ∈ (0, 1], γ ∈ [0, 1)`
  have hsconv : StrictConvexOn ℝ Set.univ (depAdObj p γ) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b' ha hb' hab => ?_⟩
    unfold depAdObj
    have hsqrt_sconv : Real.sqrt (w * (1 - (1 - b) * (a * x + b' * y)) ^ 2 + v * (1 - (1 + b) * (a * x + b' * y)) ^ 2) <
        a * Real.sqrt (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) +
        b' * Real.sqrt (w * (1 - (1 - b) * y) ^ 2 + v * (1 - (1 + b) * y) ^ 2) := by
      have h1 : 1 - (1 - b) * (a * x + b' * y) = a * (1 - (1 - b) * x) + b' * (1 - (1 - b) * y) := by
        linear_combination -hab
      have h2 : 1 - (1 + b) * (a * x + b' * y) = a * (1 - (1 + b) * x) + b' * (1 - (1 + b) * y) := by
        linear_combination -hab
      rw [h1, h2]
      have hsw2 : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw_pos.le
      have hsv2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
      set u1 := Real.sqrt w * (1 - (1 - b) * x); set u2 := Real.sqrt w * (1 - (1 - b) * y)
      set v1 := Real.sqrt v * (1 - (1 + b) * x); set v2 := Real.sqrt v * (1 - (1 + b) * y)
      have hdet_ne : u1 * v2 - u2 * v1 ≠ 0 := by
        have hdet_eq : u1 * v2 - u2 * v1 = Real.sqrt w * Real.sqrt v * (2 * b * (x - y)) := by
          dsimp [u1, u2, v1, v2]; ring
        rw [hdet_eq]
        exact mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hw_pos).ne' (Real.sqrt_pos.mpr hv_pos).ne')
          (mul_ne_zero (by positivity) (sub_ne_zero.mpr hxy))
      have hcs_lt : u1 * u2 + v1 * v2 < Real.sqrt (u1 ^ 2 + v1 ^ 2) * Real.sqrt (u2 ^ 2 + v2 ^ 2) := by
        have hsq_lt : (u1 * u2 + v1 * v2) ^ 2 < (u1 ^ 2 + v1 ^ 2) * (u2 ^ 2 + v2 ^ 2) := by
          have hpos := sq_pos_of_ne_zero hdet_ne
          linarith only [hpos]
        have hrhs_pos : 0 < Real.sqrt (u1 ^ 2 + v1 ^ 2) * Real.sqrt (u2 ^ 2 + v2 ^ 2) := by
          have hprod_pos : 0 < (u1 ^ 2 + v1 ^ 2) * (u2 ^ 2 + v2 ^ 2) := lt_of_le_of_lt (sq_nonneg _) hsq_lt
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_pos.mpr hprod_pos
        by_cases hneg : u1 * u2 + v1 * v2 < 0
        · exact hneg.trans hrhs_pos
        · push Not at hneg
          have hrhs_sq : (Real.sqrt (u1 ^ 2 + v1 ^ 2) * Real.sqrt (u2 ^ 2 + v2 ^ 2)) ^ 2 =
              (u1 ^ 2 + v1 ^ 2) * (u2 ^ 2 + v2 ^ 2) := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          exact lt_of_pow_lt_pow_left₀ 2 hrhs_pos.le (by rw [hrhs_sq]; exact hsq_lt)
      have hu1 : u1 ^ 2 + v1 ^ 2 = w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2 := by
        dsimp [u1, v1]; rw [mul_pow, mul_pow, hsw2, hsv2]
      have hu2 : u2 ^ 2 + v2 ^ 2 = w * (1 - (1 - b) * y) ^ 2 + v * (1 - (1 + b) * y) ^ 2 := by
        dsimp [u2, v2]; rw [mul_pow, mul_pow, hsw2, hsv2]
      have hcross : w * (1 - (1 - b) * x) * (1 - (1 - b) * y) + v * (1 - (1 + b) * x) * (1 - (1 + b) * y) =
          u1 * u2 + v1 * v2 := by
        dsimp [u1, u2, v1, v2]
        linear_combination -(1 - (1 - b) * x) * (1 - (1 - b) * y) * hsw2 - (1 - (1 + b) * x) * (1 - (1 + b) * y) * hsv2
      rw [hu1, hu2] at hcs_lt
      have hsq_lt : w * (a * (1 - (1 - b) * x) + b' * (1 - (1 - b) * y)) ^ 2 +
          v * (a * (1 - (1 + b) * x) + b' * (1 - (1 + b) * y)) ^ 2 <
          (a * Real.sqrt (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) +
           b' * Real.sqrt (w * (1 - (1 - b) * y) ^ 2 + v * (1 - (1 + b) * y) ^ 2)) ^ 2 := by
        conv_rhs => rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hmul_ab : 2 * a * b' * (u1 * u2 + v1 * v2) <
            2 * a * b' * (Real.sqrt (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) *
              Real.sqrt (w * (1 - (1 - b) * y) ^ 2 + v * (1 - (1 + b) * y) ^ 2)) :=
          mul_lt_mul_of_pos_left hcs_lt (by positivity)
        have hexp : w * (a * (1 - (1 - b) * x) + b' * (1 - (1 - b) * y)) ^ 2 +
            v * (a * (1 - (1 + b) * x) + b' * (1 - (1 + b) * y)) ^ 2 =
            a ^ 2 * (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) +
            b' ^ 2 * (w * (1 - (1 - b) * y) ^ 2 + v * (1 - (1 + b) * y) ^ 2) +
            2 * a * b' * (u1 * u2 + v1 * v2) := by
          rw [← hcross]; ring
        linarith only [hexp, hmul_ab]
      have hrhs_pos : 0 < a * Real.sqrt (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) +
          b' * Real.sqrt (w * (1 - (1 - b) * y) ^ 2 + v * (1 - (1 + b) * y) ^ 2) := by
        have h0 : 0 < (a * Real.sqrt (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) +
            b' * Real.sqrt (w * (1 - (1 - b) * y) ^ 2 + v * (1 - (1 + b) * y) ^ 2)) ^ 2 :=
          lt_of_le_of_lt (by positivity) hsq_lt
        exact lt_of_le_of_ne (by positivity) (fun heq => by rw [← heq] at h0; norm_num at h0)
      exact (Real.sqrt_lt' hrhs_pos).mpr hsq_lt
    have habs : |a * x + b' * y| ≤ a * |x| + b' * |y| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha.le, abs_of_nonneg hb'.le])
    have hκ_le : Real.sqrt (2 * v * γ) * |a * x + b' * y| ≤
        Real.sqrt (2 * v * γ) * (a * |x| + b' * |y|) := mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg _)
    simp only [smul_eq_mul]; linarith only [hsqrt_sconv, hκ_le]
  -- `A - κ² = (1 - p)(1 - 2b) + b² > 0`
  have hA_sub_κ2_eq : A - κ ^ 2 = (1 - p) * (1 - 2 * b) + b ^ 2 := by
    dsimp only [A, w, v]; rw [hκ2, hγ_eq]; ring
  have hA_sub_κ2_pos : 0 < A - κ ^ 2 := by
    rw [hA_sub_κ2_eq]
    -- This decomposition stays strict at γ = 0, where b = 1.
    have h₁ := mul_pos hp_pos (sq_pos_of_pos hb_pos)
    have h₂ := mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg (1 - b))
    linarith only [h₁, h₂]
  have hA_pos : 0 < A := by linarith [sq_nonneg κ]
  let C : ℝ := w + v
  have hC_pos : 0 < C := by positivity
  -- Discriminant identity `A * C - B^2 = 4 * w * v * b^2`
  have hdisc : A * C - B ^ 2 = 4 * w * v * b ^ 2 := by dsimp [A, B, C]; ring
  have hrad_id : ∀ x : ℝ, A * (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) =
      (A * x - B) ^ 2 + 4 * w * v * b ^ 2 := fun x => by dsimp [A, B]; ring
  -- Polynomial identity `4 * (B^2 - C * κ^2) = p^2 * b^2 + 2 * (1 - p) * (2 - p) * (1 - b)^2 > 0`
  have hB2_gt : C * κ ^ 2 < B ^ 2 := by
    have hid : 4 * (B ^ 2 - C * κ ^ 2) = p ^ 2 * b ^ 2 + 2 * (1 - p) * (2 - p) * (1 - b) ^ 2 := by
      dsimp only [B, C, w, v]; rw [hκ2, hγ_eq]; ring
    have hpos : 0 < p ^ 2 * b ^ 2 + 2 * (1 - p) * (2 - p) * (1 - b) ^ 2 := by
      have h1 : 0 < p ^ 2 * b ^ 2 := mul_pos (sq_pos_of_pos hp_pos) (sq_pos_of_pos hb_pos)
      have h2 : 0 ≤ 2 * (1 - p) * (2 - p) * (1 - b) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg _)
      linarith
    linarith
  let xstar := (B - 2 * b * κ * Real.sqrt (w * v / (A - κ ^ 2))) / A
  let FA_closed := (κ * B + 2 * b * Real.sqrt (w * v * (A - κ ^ 2))) / A
  have hB_pos : 0 < B := by dsimp [B]; positivity
  -- Prove `0 < xstar` via `B^2 > 4 * b^2 * κ^2 * w * v / (A - κ^2) ↔ A * (B^2 - C * κ^2) > 0`!
  have hxstar_pos : 0 < xstar := by
    dsimp only [xstar]; rw [div_pos_iff_of_pos_right hA_pos]
    have hsq_lt : (2 * b * κ * Real.sqrt (w * v / (A - κ ^ 2))) ^ 2 < B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [show (2 * b * κ) ^ 2 * (w * v / (A - κ ^ 2)) = (4 * w * v * b ^ 2 * κ ^ 2) / (A - κ ^ 2) by ring]
      rw [div_lt_iff₀ hA_sub_κ2_pos]
      have hdiff : B ^ 2 * (A - κ ^ 2) - 4 * w * v * b ^ 2 * κ ^ 2 = A * (B ^ 2 - C * κ ^ 2) := by
        linear_combination -κ ^ 2 * hdisc
      nlinarith
    nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * b) hκ_nn) (Real.sqrt_nonneg (w * v / (A - κ ^ 2)))]
  -- Evaluate `depAdObj p γ xstar = FA_closed`
  have hfxstar : depAdObj p γ xstar = FA_closed := by
    unfold depAdObj
    rw [abs_of_pos hxstar_pos]
    have hAxB : A * xstar - B = -(2 * b * κ * Real.sqrt (w * v / (A - κ ^ 2))) := by
      dsimp only [xstar]; field_simp [hA_pos.ne']; ring
    have hrad : w * (1 - (1 - b) * xstar) ^ 2 + v * (1 - (1 + b) * xstar) ^ 2 =
        (2 * b * Real.sqrt (w * v / (A - κ ^ 2))) ^ 2 := by
      have h1 := hrad_id xstar
      rw [hAxB, neg_sq, mul_pow, Real.sq_sqrt (by positivity)] at h1
      have h2 : (2 * b * κ) ^ 2 * (w * v / (A - κ ^ 2)) + 4 * w * v * b ^ 2 =
          A * (4 * w * v * b ^ 2 / (A - κ ^ 2)) := by
        field_simp [hA_sub_κ2_pos.ne']; ring
      rw [h2] at h1
      have h3 : w * (1 - (1 - b) * xstar) ^ 2 + v * (1 - (1 + b) * xstar) ^ 2 = 4 * w * v * b ^ 2 / (A - κ ^ 2) :=
        mul_left_cancel₀ hA_pos.ne' h1
      have hsq : Real.sqrt (w * v / (A - κ ^ 2)) ^ 2 = w * v / (A - κ ^ 2) := Real.sq_sqrt (by positivity)
      rw [h3, mul_pow, mul_pow, hsq]; ring
    dsimp only
    rw [hrad, Real.sqrt_sq (by positivity)]
    -- Simplify `2 b √(wv / (A - κ²)) + κ * xstar = FA_closed`
    have hmul_sqrt : Real.sqrt (w * v / (A - κ ^ 2)) * (A - κ ^ 2) = Real.sqrt (w * v * (A - κ ^ 2)) := by
      have hne : Real.sqrt (A - κ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hA_sub_κ2_pos).ne'
      have h1 : Real.sqrt (w * v * (A - κ ^ 2)) = Real.sqrt (w * v) * Real.sqrt (A - κ ^ 2) :=
        Real.sqrt_mul (by positivity) _
      rw [h1, Real.sqrt_div (by positivity), div_mul_eq_mul_div]
      exact (div_eq_iff hne).mpr (by rw [mul_assoc, Real.mul_self_sqrt hA_sub_κ2_pos.le])
    have hfinal : 2 * b * Real.sqrt (w * v / (A - κ ^ 2)) + κ * xstar = FA_closed := by
      dsimp only [FA_closed, xstar]
      field_simp [hA_pos.ne']
      rw [← hmul_sqrt]; ring
    exact hfinal
  -- Global optimality AND uniqueness of `xstar` via 2D Cauchy-Schwarz (ZERO calculus!)
  have hglobal : ∀ x : ℝ, depAdObj p γ xstar ≤ depAdObj p γ x ∧ (depAdObj p γ x = depAdObj p γ xstar → x = xstar) := by
    intro x
    rw [hfxstar]
    -- Let `u = A x - B`, `s = 2 b √(w v)`. Then `√(A * rad(x)) = √(u^2 + s^2)`.
    let u := A * x - B
    let s := 2 * b * Real.sqrt (w * v)
    have hs_pos : 0 < s := by positivity
    have hcs_sq : (-κ * u + Real.sqrt (A - κ ^ 2) * s) ^ 2 ≤ A * (u ^ 2 + s ^ 2) := by
      have hid : A * (u ^ 2 + s ^ 2) - (-κ * u + Real.sqrt (A - κ ^ 2) * s) ^ 2 =
          (Real.sqrt (A - κ ^ 2) * u + κ * s) ^ 2 := by
        have hsq := Real.sq_sqrt hA_sub_κ2_pos.le
        linear_combination -(u ^ 2 + s ^ 2) * hsq
      have hsq_nn := sq_nonneg (Real.sqrt (A - κ ^ 2) * u + κ * s)
      linarith only [hid, hsq_nn]
    have hrad_eq : A * (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) = u ^ 2 + s ^ 2 := by
      have hsq : Real.sqrt (w * v) ^ 2 = w * v := Real.sq_sqrt (by positivity)
      rw [hrad_id x]; dsimp only [u, s]; rw [mul_pow, mul_pow, hsq]; ring
    have hcs_A : -κ * u + Real.sqrt (A - κ ^ 2) * s ≤
        A * Real.sqrt (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) := by
      have h1 : A * Real.sqrt (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) =
          Real.sqrt (A * (A * (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2))) := by
        rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hA_pos.le hA_pos.le), Real.sqrt_mul_self hA_pos.le]
      rw [h1, hrad_eq]
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (mul_nonneg hA_pos.le (by positivity))]; exact hcs_sq) (Real.sqrt_nonneg _)
    have hfa_num : A * FA_closed = κ * B + Real.sqrt (A - κ ^ 2) * s := by
      dsimp only [FA_closed, s]; field_simp [hA_pos.ne']
      rw [Real.sqrt_mul (by positivity : 0 ≤ w * v)]; ring
    have hle_A : A * FA_closed ≤ A * depAdObj p γ x := by
      unfold depAdObj
      have h1 : A * FA_closed = (-κ * u + Real.sqrt (A - κ ^ 2) * s) + A * (κ * x) := by
        rw [hfa_num]; dsimp [u]; ring
      have hx_le : x ≤ |x| := le_abs_self x
      have h2 : A * (κ * x) ≤ A * (κ * |x|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_le hκ_nn) hA_pos.le
      dsimp only [κ, w, v, b] at hcs_A h1 h2 ⊢
      linarith only [hcs_A, h1, h2]
    constructor
    · exact le_of_mul_le_mul_left hle_A hA_pos
    · intro heq
      have heq_A : A * FA_closed = A * depAdObj p γ x := by rw [heq]
      -- Equality forces BOTH `|x| = x` AND `√(A - κ²) * u + κ * s = 0`!
      have hcs_eq : -κ * u + Real.sqrt (A - κ ^ 2) * s =
          A * Real.sqrt (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) := by
        have h1 : A * FA_closed = (-κ * u + Real.sqrt (A - κ ^ 2) * s) + A * (κ * x) := by
          rw [hfa_num]; dsimp [u]; ring
        have hx_le : x ≤ |x| := le_abs_self x
        have h2 : A * (κ * x) ≤ A * (κ * |x|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_le hκ_nn) hA_pos.le
        unfold depAdObj at heq_A
        dsimp only [κ, w, v, b] at hcs_A h1 h2 heq_A ⊢
        linarith
      have hsq_eq : (-κ * u + Real.sqrt (A - κ ^ 2) * s) ^ 2 = A * (u ^ 2 + s ^ 2) := by
        rw [hcs_eq, mul_pow, Real.sq_sqrt (by positivity)]
        rw [show A ^ 2 * (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2) =
          A * (A * (w * (1 - (1 - b) * x) ^ 2 + v * (1 - (1 + b) * x) ^ 2)) by ring, hrad_eq]
      have hzero : (Real.sqrt (A - κ ^ 2) * u + κ * s) ^ 2 = 0 := by
        have hid : A * (u ^ 2 + s ^ 2) - (-κ * u + Real.sqrt (A - κ ^ 2) * s) ^ 2 =
            (Real.sqrt (A - κ ^ 2) * u + κ * s) ^ 2 := by
          have hsq := Real.sq_sqrt hA_sub_κ2_pos.le
          linear_combination -(u ^ 2 + s ^ 2) * hsq
        linarith only [hid, hsq_eq]
      have hlin0 : Real.sqrt (A - κ ^ 2) * u + κ * s = 0 := sq_eq_zero_iff.mp hzero
      have hu_eq : u = -(2 * b * κ * Real.sqrt (w * v / (A - κ ^ 2))) := by
        have hne : Real.sqrt (A - κ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hA_sub_κ2_pos).ne'
        rw [Real.sqrt_div (by positivity)]
        dsimp [s] at hlin0
        field_simp [hne]; linarith
      dsimp only [u] at hu_eq
      dsimp only [xstar]; field_simp [hA_pos.ne']; linarith
  have hFA_eq : amortizedRootFidelity Dp Ag = FA_closed := by
    rw [hFA_inf, ← hfxstar]
    apply le_antisymm
    · have hbdd : BddBelow (Set.range (depAdObj p γ)) := ⟨0, by rintro _ ⟨x, rfl⟩; unfold depAdObj; positivity⟩
      exact csInf_le hbdd ⟨xstar, rfl⟩
    · refine le_csInf ⟨depAdObj p γ xstar, xstar, rfl⟩ ?_
      rintro _ ⟨x, rfl⟩; exact (hglobal x).1
  -- `channelRootFidelity Dp Ag = depAdObj p γ (min xstar 1)`
  have hF_eq : channelRootFidelity Dp Ag = depAdObj p γ (min xstar 1) := by
    rw [hF_inf]
    have hmin_mem : min xstar 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hxstar_pos.le zero_le_one, min_le_right _ _⟩
    apply le_antisymm
    · have hbdd : BddBelow ((depAdObj p γ) '' Set.Icc 0 1) := ⟨0, by rintro _ ⟨x, _, rfl⟩; unfold depAdObj; positivity⟩
      exact csInf_le hbdd ⟨min xstar 1, hmin_mem, rfl⟩
    · refine le_csInf ⟨depAdObj p γ (min xstar 1), min xstar 1, hmin_mem, rfl⟩ ?_
      rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
      by_cases hle1 : xstar ≤ 1
      · rw [min_eq_left hle1]; exact (hglobal x).1
      · push Not at hle1
        rw [min_eq_right hle1.le]
        -- `1 = (1 - t) x + t xstar` with `t = (1 - x) / (xstar - x) ∈ [0, 1]`
        have hden : 0 < xstar - x := by linarith
        let t := (1 - x) / (xstar - x)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
        have h1_eq : (1 : ℝ) = (1 - t) * x + t * xstar := by dsimp [t]; field_simp [hden.ne']; ring
        have hconv1 := hconv.2 (Set.mem_univ x) (Set.mem_univ xstar) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
        simp only [smul_eq_mul] at hconv1
        rw [← h1_eq] at hconv1
        have hfxstar_le : depAdObj p γ xstar ≤ depAdObj p γ 1 := (hglobal 1).1
        have h1mt : 0 < 1 - t := by
          have : t < 1 := (div_lt_one hden).mpr (by linarith)
          linarith
        have hmul_t : t * depAdObj p γ xstar ≤ t * depAdObj p γ 1 := mul_le_mul_of_nonneg_left hfxstar_le ht0
        have hmul_1mt : (1 - t) * depAdObj p γ 1 ≤ (1 - t) * depAdObj p γ x := by linarith only [hconv1, hmul_t]
        exact le_of_mul_le_mul_left hmul_1mt h1mt
  -- Gap criterion `F_A < F ↔ 1 < xstar ↔ w(1 - b) - v(1 + b) > √(2 v γ (w + v))`
  have hgap1 : amortizedRootFidelity Dp Ag < channelRootFidelity Dp Ag ↔ 1 < xstar := by
    rw [hFA_eq, ← hfxstar, hF_eq]
    constructor
    · intro hlt
      by_contra hle; push Not at hle
      rw [min_eq_left hle] at hlt; exact lt_irrefl _ hlt
    · intro hgt
      rw [min_eq_right hgt.le]
      exact lt_of_le_of_ne (hglobal 1).1 fun heq => (ne_of_gt hgt) ((hglobal 1).2 heq.symm).symm
  have hgap2 : 1 < xstar ↔ w * (1 - b) - v * (1 + b) > Real.sqrt (2 * v * γ * (w + v)) := by
    have hBA : B - A = b * (w * (1 - b) - v * (1 + b)) := by dsimp [A, B]; ring
    have h_iff1 : 1 < xstar ↔ 2 * b * κ * Real.sqrt (w * v / (A - κ ^ 2)) < B - A := by
      dsimp only [xstar]; rw [one_lt_div hA_pos]; constructor <;> intro h <;> linarith
    rw [h_iff1, hBA]
    -- Divide by `b > 0`: `2 * κ * √(w v / (A - κ²)) < w(1-b) - v(1+b)`
    have h_iff2 : 2 * b * κ * Real.sqrt (w * v / (A - κ ^ 2)) < b * (w * (1 - b) - v * (1 + b)) ↔
        2 * κ * Real.sqrt (w * v / (A - κ ^ 2)) < w * (1 - b) - v * (1 + b) := by
      have h1 : 2 * b * κ * Real.sqrt (w * v / (A - κ ^ 2)) = b * (2 * κ * Real.sqrt (w * v / (A - κ ^ 2))) := by ring
      rw [h1, mul_lt_mul_iff_right₀ hb_pos]
    rw [h_iff2]
    -- Both LHS and RHS are positive when the inequality holds; square both sides!
    -- Algebra: `(w(1-b) - v(1+b))^2 * (A - κ^2) - 4 * w * v * κ^2 = A * ((w(1-b) - v(1+b))^2 - 2 v γ (w + v))`!
    have hid_gap : (w * (1 - b) - v * (1 + b)) ^ 2 * (A - κ ^ 2) - 4 * w * v * κ ^ 2 =
        A * ((w * (1 - b) - v * (1 + b)) ^ 2 - 2 * v * γ * (w + v)) := by
      dsimp only [A]; rw [hκ2]; nlinarith [hb2]
    have hsq_rt : Real.sqrt (w * v / (A - κ ^ 2)) ^ 2 = w * v / (A - κ ^ 2) := Real.sq_sqrt (by positivity)
    have hmul_sq : (2 * κ * Real.sqrt (w * v / (A - κ ^ 2))) ^ 2 = 4 * w * v * κ ^ 2 / (A - κ ^ 2) := by
      rw [mul_pow, mul_pow, hsq_rt]; ring
    constructor
    · intro hlt
      have hpos_rhs : 0 < w * (1 - b) - v * (1 + b) := lt_of_le_of_lt (by positivity) hlt
      have hsq : (2 * κ * Real.sqrt (w * v / (A - κ ^ 2))) ^ 2 < (w * (1 - b) - v * (1 + b)) ^ 2 :=
        pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
      rw [hmul_sq, div_lt_iff₀ hA_sub_κ2_pos] at hsq
      have hgt_sq : 2 * v * γ * (w + v) < (w * (1 - b) - v * (1 + b)) ^ 2 := by
        have hpos_A : 0 < A * ((w * (1 - b) - v * (1 + b)) ^ 2 - 2 * v * γ * (w + v)) := by
          linarith only [hid_gap, hsq]
        have := pos_of_mul_pos_right hpos_A hA_pos.le
        linarith only [this]
      rw [gt_iff_lt, Real.sqrt_lt' hpos_rhs]; exact hgt_sq
    · intro hgt
      have hpos_rhs : 0 < w * (1 - b) - v * (1 + b) := lt_of_le_of_lt (Real.sqrt_nonneg _) hgt
      have hgt_sq : 2 * v * γ * (w + v) < (w * (1 - b) - v * (1 + b)) ^ 2 := by
        rw [gt_iff_lt, Real.sqrt_lt' hpos_rhs] at hgt; exact hgt
      have hsq : 4 * w * v * κ ^ 2 / (A - κ ^ 2) < (w * (1 - b) - v * (1 + b)) ^ 2 := by
        rw [div_lt_iff₀ hA_sub_κ2_pos]
        have hpos := mul_pos hA_pos (sub_pos.mpr hgt_sq)
        linarith only [hid_gap, hpos]
      have hsq' : (2 * κ * Real.sqrt (w * v / (A - κ ^ 2))) ^ 2 < (w * (1 - b) - v * (1 + b)) ^ 2 := by
        rw [hmul_sq]; exact hsq
      exact lt_of_pow_lt_pow_left₀ 2 hpos_rhs.le hsq'
  exact ⟨hsconv, hA_sub_κ2_pos, hxstar_pos, hFA_eq, fun x => (hglobal x).1, fun x => (hglobal x).2, hF_eq, hgap1, hgap2⟩

/-! ## Section 3: Appendix B.2 — Exact Closed Form of `D̂_{1/2}(A_γ ‖ D_p)` -/

/-- Choi operator `J(Φ) = ∑_{i, j} |i⟩⟨j| ⊗ Φ(|i⟩⟨j|)` in `Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ`. -/
def choiMatrix {dA dB : ℕ} (Φ : QuantumChannel dA dB) :
    Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ :=
  Matrix.of fun x y =>
    let px := finProdFinEquiv.symm x
    let py := finProdFinEquiv.symm y
    (Φ.applyMat (Matrix.single px.1 py.1 1)) px.2 py.2

/-- **Appendix B.2 (`app:kw-closed`, Eq. 43)**:
    Exact rank-1 Kubo–Ando geometric mean identity `M₁ #_{1/2} (|φ⟩⟨φ|) = c^{-1/2} |φ⟩⟨φ|`
    and exact closed form for the Katariya–Wilde geometric Rényi bound
    `D̂_{1/2}(A_γ ‖ D_p) = -2 ln min{c^{-1/2}, (1 - γ) c^{-1/2} + √(γ p / 2)}`. -/
theorem appendixB_kubo_ando_Dhalf (p γ : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let b := Real.sqrt (1 - γ)
    let M1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
      if i = j then ((1 - p / 2 : ℝ) : ℂ) else ((1 - p : ℝ) : ℂ)
    let φ : Fin 2 → ℂ := fun i => if i = 0 then 1 else (b : ℂ)
    let c : ℝ := ((1 - p / 2) * (2 - γ) - 2 * (1 - p) * b) / (p * (1 - 3 * p / 4))
    let G_half : Matrix (Fin 2) (Fin 2) ℂ := ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • vecOuter φ φ
    -- (1) `M1` is positive definite with determinant `p (1 - 3p/4) > 0`, and `c > 0`
    (M1.PosDef ∧ 0 < c) ∧
    -- (2) `G_half = M1 #_{1/2} (|φ⟩⟨φ|)` satisfies the characterizing Riccati equation `G_half * M1⁻¹ * G_half = |φ⟩⟨φ|`
    (G_half.PosSemidef ∧ G_half * M1⁻¹ * G_half = vecOuter φ φ) ∧
    -- (3) Partial trace over `B` of `J(D_p) #_{1/2} J(A_γ)` has diagonal entries `c^{-1/2}` and `(1 - γ) c^{-1/2} + √(γ p / 2)`
    (let lam0 := c ^ (-(1 / 2 : ℝ))
     let lam1 := (1 - γ) * c ^ (-(1 / 2 : ℝ)) + Real.sqrt (γ * p / 2)
     0 < lam0 ∧ 0 < lam1 ∧
     (G_half 0 0).re = lam0 ∧
     (G_half 1 1).re + Real.sqrt (γ * p / 2) = lam1) := by
  intro b M1 φ c G_half
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb2 : b ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have hdet_pos : 0 < p * (1 - 3 * p / 4) := mul_pos hp0 (by linarith)
  -- `M1` is positive definite
  have hM1_pd : M1.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [M1], fun z hz => ?_⟩
    simp only [dotProduct, Matrix.mulVec, M1, Matrix.of_apply, Fin.sum_univ_two, Pi.star_apply,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff]
    have hre : (star (z 0) * (((1 - p / 2 : ℝ) : ℂ) * z 0 + ((1 - p : ℝ) : ℂ) * z 1) +
        star (z 1) * (((1 - p : ℝ) : ℂ) * z 0 + ((1 - p / 2 : ℝ) : ℂ) * z 1)).re =
        (p / 2) * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) + (1 - p) * ‖z 0 + z 1‖ ^ 2 := by
      have hsq : ∀ u : ℂ, (star u * u).re = ‖u‖ ^ 2 := fun u => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hsum : ‖z 0 + z 1‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + 2 * (star (z 0) * z 1).re := by
        rw [← hsq (z 0 + z 1), star_add, add_mul, mul_add, mul_add]
        simp only [Complex.add_re, hsq]
        have hba : (star (z 1) * z 0).re = (star (z 0) * z 1).re := by
          rw [← Complex.conj_re (star (z 0) * z 1), map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
        linarith
      have h1 : star (z 0) * (((1 - p / 2 : ℝ) : ℂ) * z 0 + ((1 - p : ℝ) : ℂ) * z 1) +
          star (z 1) * (((1 - p : ℝ) : ℂ) * z 0 + ((1 - p / 2 : ℝ) : ℂ) * z 1) =
          ((1 - p / 2 : ℝ) : ℂ) * (star (z 0) * z 0 + star (z 1) * z 1) +
          ((1 - p : ℝ) : ℂ) * (star (z 0) * z 1 + star (z 1) * z 0) := by ring
      rw [h1]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsq]
      have hba : (star (z 1) * z 0).re = (star (z 0) * z 1).re := by
        rw [← Complex.conj_re (star (z 0) * z 1), map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
      rw [Complex.mul_re, Complex.mul_re] at hba
      rw [Complex.mul_re] at hsum
      rw [hsum, hba]; ring
    have him : (star (z 0) * (((1 - p / 2 : ℝ) : ℂ) * z 0 + ((1 - p : ℝ) : ℂ) * z 1) +
        star (z 1) * (((1 - p : ℝ) : ℂ) * z 0 + ((1 - p / 2 : ℝ) : ℂ) * z 1)).im = 0 := by
      have h1 : star (z 0) * (((1 - p / 2 : ℝ) : ℂ) * z 0 + ((1 - p : ℝ) : ℂ) * z 1) +
          star (z 1) * (((1 - p : ℝ) : ℂ) * z 0 + ((1 - p / 2 : ℝ) : ℂ) * z 1) =
          ((1 - p / 2 : ℝ) : ℂ) * (star (z 0) * z 0 + star (z 1) * z 1) +
          ((1 - p : ℝ) : ℂ) * (star (z 0) * z 1 + star (z 1) * z 0) := by ring
      rw [h1]
      have hsq_im : ∀ u : ℂ, (star u * u).im = 0 := fun u => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
      have hcross_im : (star (z 0) * z 1 + star (z 1) * z 0).im = 0 := by
        have hba : star (z 1) * z 0 = star (star (z 0) * z 1) := by simp [mul_comm]
        rw [hba, Complex.star_def, Complex.add_conj]; simp
      simp [Complex.add_im, Complex.mul_im, hsq_im, hcross_im]; ring
    have hz_pos : 0 < ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
      by_contra h0; push Not at h0
      have h00 : z 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]))
      have h11 : z 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]))
      exact hz (by ext i; fin_cases i <;> assumption)
    rw [Complex.lt_def]
    exact ⟨by simp only [Complex.zero_re, hre]
              have h1 : 0 ≤ (1 - p) * ‖z 0 + z 1‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
              have h2 : 0 < (p / 2) * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := mul_pos (by linarith) hz_pos
              linarith,
      by simp only [Complex.zero_im, him]⟩
  -- Explicit inverse of `M1`
  let M1_inv : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / (p * (1 - 3 * p / 4)) : ℝ) : ℂ) •
      Matrix.of fun i j => if i = j then ((1 - p / 2 : ℝ) : ℂ) else ((-(1 - p) : ℝ) : ℂ)
  have h43 : (4 - (p : ℂ) * 3) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hM1_mul_inv : M1 * M1_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp only [M1, M1_inv, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff]
      try (push_cast; field_simp [(by exact_mod_cast hdet_pos.ne' : ((p * (1 - 3 * p / 4) : ℝ) : ℂ) ≠ 0), h43]; ring)
      try ring)
  have hM1_inv_eq : M1⁻¹ = M1_inv := Matrix.inv_eq_right_inv hM1_mul_inv
  -- `c = ⟨φ, M1⁻¹ φ⟩ > 0`
  have hc_inner : vecInner φ (M1⁻¹.mulVec φ) = (c : ℂ) := by
    rw [hM1_inv_eq]
    simp only [vecInner, Matrix.mulVec, dotProduct, M1_inv, φ, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff,
      star_one, map_one, one_mul, mul_one, Complex.star_def, Complex.conj_ofReal]
    dsimp only [c]
    have hb2' : (b : ℂ) ^ 2 = 1 - (γ : ℂ) := by
      rw [← Complex.ofReal_pow, hb2, Complex.ofReal_sub, Complex.ofReal_one]
    push_cast
    have hdet_ne : ((p * (1 - 3 * p / 4) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdet_pos.ne'
    field_simp [hdet_ne, h43]
    linear_combination (2 - (p : ℂ)) * hb2'
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [div_pos_iff_of_pos_right hdet_pos]
    -- `(1 - p/2)(1 + b²) - 2(1 - p)b = (p/2)(1 + b²) + (1 - p)(1 - b)² > 0`
    have hid : (1 - p / 2) * (2 - γ) - 2 * (1 - p) * b = (p / 2) * (1 + b ^ 2) + (1 - p) * (1 - b) ^ 2 := by
      nlinarith [hb2]
    rw [hid]; nlinarith [sq_nonneg (1 - b), sq_pos_of_pos hb_pos]
  -- `G_half` is PSD and satisfies `G_half * M1⁻¹ * G_half = vecOuter φ φ`
  have hc_pow_pos : 0 < c ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc_pos _
  have hG_psd : G_half.PosSemidef := Matrix.PosSemidef.smul (vecOuter_posSemidef φ)
    (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact hc_pow_pos.le,
      by simp only [Complex.zero_im, Complex.ofReal_im]⟩)
  have hRiccati : G_half * M1⁻¹ * G_half = vecOuter φ φ := by
    have h1 : vecOuter φ φ * M1⁻¹ * vecOuter φ φ = (c : ℂ) • vecOuter φ φ := by
      ext i j
      simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← hc_inner]
      simp only [vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => by ring
    dsimp only [G_half]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, h1, smul_smul, smul_smul]
    have hpow : ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (c : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hr : c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) * c = 1 := by
        rw [← Real.rpow_add hc_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring,
          Real.rpow_neg_one, inv_mul_cancel₀ hc_pos.ne']
      rw [hr, Complex.ofReal_one]
    rw [hpow, one_smul]
  refine ⟨⟨hM1_pd, hc_pos⟩, ⟨hG_psd, hRiccati⟩, hc_pow_pos, by positivity, ?_, ?_⟩
  · simp [G_half, vecOuter, φ]
  · simp only [G_half, vecOuter, φ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, ← sq, hb2]; ring

/-! ## Section 4: Theorem 4(b) — CP Domination and Exact `γ = 1` Boundary Collapse -/

/-- One-sided CP domination lemma: if `(id ⊗ N₀) ρ - c • (id ⊗ N₁) ρ` is PSD for every `dR` and `ρ`,
    then for every `n`-query adaptive strategy `S`, `(S.output N₀).mat - c^n • (S.output N₁).mat` is PSD,
    hence `adaptiveError N₀ N₁ n ≥ (1/2) c^n`. -/
lemma adaptiveError_ge_of_cp_dom {dA dB : ℕ} (hdA : 0 < dA) (N₀ N₁ : QuantumChannel dA dB)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hdom : ∀ (dR : ℕ) (ρ : DensityMatrix (dR * dA)),
      ((applyDensity (idTensorChannel dR N₀) ρ).mat - (c : ℂ) • (applyDensity (idTensorChannel dR N₁) ρ).mat).PosSemidef) :
    ∀ n : ℕ, (1 / 2 : ℝ) * c ^ n ≤ adaptiveError N₀ N₁ n := by
  have hstrat_psd : ∀ {n dOut : ℕ} (S : AdaptiveStrategy dA dB n dOut),
      ((S.output N₀).mat - ((c ^ n : ℝ) : ℂ) • (S.output N₁).mat).PosSemidef := by
    intro n dOut S
    induction S with
    | base dR hdR init =>
      simp [AdaptiveStrategy.output, Matrix.PosSemidef.zero]
    | step prev dR hdR prep ih =>
      rename_i k dPrev
      have hprep : ((applyDensity prep (prev.output N₀)).mat -
          ((c ^ k : ℝ) : ℂ) • (applyDensity prep (prev.output N₁)).mat).PosSemidef := by
        have hlin : (applyDensity prep (prev.output N₀)).mat - ((c ^ k : ℝ) : ℂ) • (applyDensity prep (prev.output N₁)).mat =
            prep.applyMat ((prev.output N₀).mat - ((c ^ k : ℝ) : ℂ) • (prev.output N₁).mat) := by
          simp only [applyDensity, QuantumChannel.applyMat, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul, Finset.sum_sub_distrib, Finset.smul_sum]
        rw [hlin]; exact applyMat_posSemidef_local prep ih
      have h1 : ((idTensorChannel dR N₀).applyMat ((applyDensity prep (prev.output N₀)).mat -
            ((c ^ k : ℝ) : ℂ) • (applyDensity prep (prev.output N₁)).mat)).PosSemidef :=
        applyMat_posSemidef_local _ hprep
      have h2 := hdom dR (applyDensity prep (prev.output N₁))
      have h2' : (((c ^ k : ℝ) : ℂ) • ((applyDensity (idTensorChannel dR N₀) (applyDensity prep (prev.output N₁))).mat -
            (c : ℂ) • (applyDensity (idTensorChannel dR N₁) (applyDensity prep (prev.output N₁))).mat)).PosSemidef :=
        Matrix.PosSemidef.smul h2
          (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact pow_nonneg hc0 k,
            by simp only [Complex.zero_im, Complex.ofReal_im]⟩)
      have hsplit : (applyDensity (idTensorChannel dR N₀) (applyDensity prep (prev.output N₀))).mat -
            ((c ^ (k + 1) : ℝ) : ℂ) • (applyDensity (idTensorChannel dR N₁) (applyDensity prep (prev.output N₁))).mat =
          (idTensorChannel dR N₀).applyMat ((applyDensity prep (prev.output N₀)).mat -
            ((c ^ k : ℝ) : ℂ) • (applyDensity prep (prev.output N₁)).mat) +
          ((c ^ k : ℝ) : ℂ) • ((applyDensity (idTensorChannel dR N₀) (applyDensity prep (prev.output N₁))).mat -
            (c : ℂ) • (applyDensity (idTensorChannel dR N₁) (applyDensity prep (prev.output N₁))).mat) := by
        let σ₀ := (applyDensity prep (prev.output N₀)).mat
        let σ₁ := (applyDensity prep (prev.output N₁)).mat
        change (idTensorChannel dR N₀).applyMat σ₀ - ((c ^ (k + 1) : ℝ) : ℂ) • (idTensorChannel dR N₁).applyMat σ₁ =
          (idTensorChannel dR N₀).applyMat (σ₀ - ((c ^ k : ℝ) : ℂ) • σ₁) +
          ((c ^ k : ℝ) : ℂ) • ((idTensorChannel dR N₀).applyMat σ₁ - (c : ℂ) • (idTensorChannel dR N₁).applyMat σ₁)
        have hlin : (idTensorChannel dR N₀).applyMat (σ₀ - ((c ^ k : ℝ) : ℂ) • σ₁) =
            (idTensorChannel dR N₀).applyMat σ₀ - ((c ^ k : ℝ) : ℂ) • (idTensorChannel dR N₀).applyMat σ₁ := by
          simp only [QuantumChannel.applyMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Finset.sum_sub_distrib, ← Finset.smul_sum]
        rw [hlin, smul_sub, smul_smul, pow_succ, Complex.ofReal_mul]; abel
      rw [AdaptiveStrategy.output, AdaptiveStrategy.output, hsplit]
      exact h1.add h2'
  -- Nonemptiness of adaptive strategies for any `n` when `dA > 0`
  have hex_strat : ∀ n : ℕ, ∃ (dOut : ℕ) (S : AdaptiveStrategy dA dB n dOut), True := by
    intro n; induction n with
    | zero =>
      let init1 : DensityMatrix 1 := ⟨1, Matrix.PosSemidef.one, by simp⟩
      exact ⟨1, AdaptiveStrategy.base 1 one_pos init1, trivial⟩
    | succ k ih =>
      obtain ⟨dP, Sprev, _⟩ := ih
      let prep : QuantumChannel dP (1 * dA) :=
        { numKraus := dP
          kraus := fun j => Matrix.of fun x i => if x = ⟨0, by omega⟩ ∧ i = j then 1 else 0
          tracePreserving := by
            ext a b; simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.of_apply, Matrix.one_apply]
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single ⟨0, by omega⟩]
              · simp [eq_comm]
              · intro x _ hx; simp [hx]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro j _ hj; apply Finset.sum_eq_zero; intro x _; simp [Ne.symm hj]
            · intro h0; exact absurd (Finset.mem_univ _) h0 }
      exact ⟨1 * dB, AdaptiveStrategy.step Sprev 1 one_pos prep, trivial⟩
  intro n
  obtain ⟨dO, S0, _⟩ := hex_strat n
  have hne : {r : ℝ | ∃ (dOut : ℕ) (S : AdaptiveStrategy dA dB n dOut), r = helstromError (S.output N₀) (S.output N₁)}.Nonempty :=
    ⟨_, dO, S0, rfl⟩
  apply le_csInf hne
  rintro _ ⟨dOut, S, rfl⟩
  have hpsd := hstrat_psd S
  have hsplit : (S.output N₀).mat - (S.output N₁).mat =
      ((S.output N₀).mat - ((c ^ n : ℝ) : ℂ) • (S.output N₁).mat) +
      ((-(1 - c ^ n) : ℝ) : ℂ) • (S.output N₁).mat := by
    ext i j; simp; push_cast; ring
  have htn1 : traceNorm ((S.output N₀).mat - ((c ^ n : ℝ) : ℂ) • (S.output N₁).mat) = 1 - c ^ n := by
    rw [traceNorm_posSemidef hpsd, Matrix.trace_sub, Matrix.trace_smul,
      (S.output N₀).trace_one, (S.output N₁).trace_one, smul_eq_mul, mul_one, Complex.sub_re,
      Complex.one_re, Complex.ofReal_re]
  have hcn_le1 : c ^ n ≤ 1 := pow_le_one₀ hc0 hc1
  have htn2 : traceNorm (((-(1 - c ^ n) : ℝ) : ℂ) • (S.output N₁).mat) = 1 - c ^ n := by
    rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith),
      traceNorm_posSemidef (S.output N₁).posSemidef, (S.output N₁).trace_one, Complex.one_re, mul_one]
  have htn_le : traceNorm ((S.output N₀).mat - (S.output N₁).mat) ≤ 2 * (1 - c ^ n) := by
    rw [hsplit]
    calc traceNorm _ ≤ traceNorm ((S.output N₀).mat - ((c ^ n : ℝ) : ℂ) • (S.output N₁).mat) +
          traceNorm (((-(1 - c ^ n) : ℝ) : ℂ) • (S.output N₁).mat) := traceNorm_add_le _ _
      _ = 2 * (1 - c ^ n) := by rw [htn1, htn2]; ring
  unfold helstromError; rw [traceDistance_eq_half_traceNorm]; linarith

/-- Explicit action of `idTensorChannel dR (depolarizingChannelPaper p)`:
    `((id ⊗ D_p) M) = (1 - p) • M + (p / 2) • kronMat (partialTraceB M) I_2`,
    hence `(id ⊗ D_p) ρ - (p / 2) • (id ⊗ A_1) ρ` is PSD AND `(id ⊗ D_p) ρ - (p / 4) • (id ⊗ A_γ) ρ` is PSD! -/
private lemma depolarizing_action_formula (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (dR : ℕ) (M : Matrix (Fin (dR * 2)) (Fin (dR * 2)) ℂ) :
    (idTensorChannel dR (depolarizingChannelPaper p hp0 hp1)).applyMat M =
    ((1 - p : ℝ) : ℂ) • M +
    ((p / 2 : ℝ) : ℂ) • kronMat (Matrix.of fun r₁ r₂ : Fin dR =>
      ∑ a : Fin 2, M (finProdFinEquiv (r₁, a)) (finProdFinEquiv (r₂, a))) (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hw2 : (Real.sqrt (1 - 3 * p / 4) : ℂ) * (Real.sqrt (1 - 3 * p / 4) : ℂ) = ((1 - 3 * p / 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by linarith)]
  have hv2 : (Real.sqrt (p / 4) : ℂ) * (Real.sqrt (p / 4) : ℂ) = ((p / 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by linarith)]
  ext x y
  obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, x = finProdFinEquiv (r₁, a₁) :=
    ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
  obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, y = finProdFinEquiv (r₂, a₂) :=
    ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
  -- Collapse each Kraus term `kronMat 1 K * M * (kronMat 1 K)ᴴ` at `(r₁, a₁), (r₂, a₂)`
  have hcollapse : ∀ (K : Matrix (Fin 2) (Fin 2) ℂ),
      (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) K * M * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) K)ᴴ)
        (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂)) =
      ∑ b₂ : Fin 2, ∑ b₁ : Fin 2,
        K a₁ b₁ * M (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) * star (K a₂ b₂) := fun K => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
    · refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [kronMat_finProd', Matrix.one_apply_eq, one_mul, ← Equiv.sum_comp finProdFinEquiv,
        Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => by rw [kronMat_finProd', Matrix.one_apply_eq, one_mul]
      · intro r' _ hr'; apply Finset.sum_eq_zero; intro b₁ _
        rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro b₂ _
      rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, star_zero, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  simp only [QuantumChannel.applyMat, idTensorChannel, depolarizingChannelPaper, Matrix.sum_apply,
    hcollapse, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kronMat_finProd', Matrix.of_apply]
  change ∑ x : Fin 4, _ = _
  rw [Fin.sum_univ_four]
  push_cast at hw2 hv2
  fin_cases a₁ <;> fin_cases a₂ <;> (
    simp only [depolarizingChannelPaper, Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff, ne_eq, not_true_eq_false, not_false_eq_true,
      and_true, and_false, false_and, true_and, zero_mul, mul_zero, add_zero, zero_add,
      one_mul, mul_one, star_zero, Complex.star_def, map_mul, map_neg, map_zero, map_one,
      Complex.conj_ofReal, Complex.conj_I]
    try (push_cast; linear_combination (M (finProdFinEquiv (r₁, 0)) (finProdFinEquiv (r₂, 0))) * (hw2 + hv2) + (M (finProdFinEquiv (r₁, 1)) (finProdFinEquiv (r₂, 1))) * (2 * hv2) - (M (finProdFinEquiv (r₁, 1)) (finProdFinEquiv (r₂, 1))) * ((Real.sqrt (p / 4) : ℂ) * (Real.sqrt (p / 4) : ℂ)) * Complex.I_sq)
    try (push_cast; linear_combination (M (finProdFinEquiv (r₁, 1)) (finProdFinEquiv (r₂, 1))) * (hw2 + hv2) + (M (finProdFinEquiv (r₁, 0)) (finProdFinEquiv (r₂, 0))) * (2 * hv2) - (M (finProdFinEquiv (r₁, 0)) (finProdFinEquiv (r₂, 0))) * ((Real.sqrt (p / 4) : ℂ) * (Real.sqrt (p / 4) : ℂ)) * Complex.I_sq)
    try (push_cast; linear_combination (M (finProdFinEquiv (r₁, 0)) (finProdFinEquiv (r₂, 1))) * (hw2 - hv2) + (M (finProdFinEquiv (r₁, 1)) (finProdFinEquiv (r₂, 0))) * ((Real.sqrt (p / 4) : ℂ) * (Real.sqrt (p / 4) : ℂ)) * Complex.I_sq)
    try (push_cast; linear_combination (M (finProdFinEquiv (r₁, 1)) (finProdFinEquiv (r₂, 0))) * (hw2 - hv2) + (M (finProdFinEquiv (r₁, 0)) (finProdFinEquiv (r₂, 1))) * ((Real.sqrt (p / 4) : ℂ) * (Real.sqrt (p / 4) : ℂ)) * Complex.I_sq))

/-- CP domination `D_p ≥_{cp} (p / 2) A_1`. -/
private lemma depolarizing_cp_dom_A1 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (dR : ℕ) (ρ : DensityMatrix (dR * 2)) :
    ((applyDensity (idTensorChannel dR (depolarizingChannelPaper p hp0 hp1)) ρ).mat -
      ((p / 2 : ℝ) : ℂ) • (applyDensity (idTensorChannel dR (amplitudeDampingChannel 1 zero_le_one le_rfl)) ρ).mat).PosSemidef := by
  let M_R : Matrix (Fin dR) (Fin dR) ℂ := Matrix.of fun r₁ r₂ =>
    ∑ a : Fin 2, ρ.mat (finProdFinEquiv (r₁, a)) (finProdFinEquiv (r₂, a))
  have hM_R_psd : M_R.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext r₁ r₂; simp only [M_R, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
               refine Finset.sum_congr rfl fun a _ => ?_
               exact congrFun (congrFun ρ.posSemidef.isHermitian.eq (finProdFinEquiv (r₁, a))) (finProdFinEquiv (r₂, a)),
      fun u => ?_⟩
    -- `uᴴ M_R u = ∑ a, (u ⊗ e_a)ᴴ ρ (u ⊗ e_a) ≥ 0`
    have hsum : star u ⬝ᵥ M_R.mulVec u = ∑ a : Fin 2,
        star (fun x : Fin (dR * 2) => let px := finProdFinEquiv.symm x; if px.2 = a then u px.1 else 0) ⬝ᵥ
          ρ.mat.mulVec (fun x : Fin (dR * 2) => let px := finProdFinEquiv.symm x; if px.2 = a then u px.1 else 0) := by
      simp only [dotProduct, Matrix.mulVec, M_R, Matrix.of_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin dR))) (t := (Finset.univ : Finset (Fin 2)))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [Equiv.symm_apply_apply, if_pos rfl, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [Finset.sum_eq_single a]
        · rw [Equiv.symm_apply_apply, if_pos rfl]
        · intro b _ hb; rw [Equiv.symm_apply_apply, if_neg hb, mul_zero, mul_zero]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro b _ hb; simp only [Equiv.symm_apply_apply, if_neg hb, star_zero, zero_mul, Finset.sum_const_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hsum]
    exact Finset.sum_nonneg fun a _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 _
  have hA1 : (applyDensity (idTensorChannel dR (amplitudeDampingChannel 1 zero_le_one le_rfl)) ρ).mat =
      kronMat M_R (Matrix.diagonal fun a : Fin 2 => if a = 0 then (1 : ℂ) else 0) := by
    ext x y
    obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, x = finProdFinEquiv (r₁, a₁) :=
      ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
    obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, y = finProdFinEquiv (r₂, a₂) :=
      ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
    have hcollapse : ∀ (K : Matrix (Fin 2) (Fin 2) ℂ),
        (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) K * ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) K)ᴴ)
          (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂)) =
        ∑ b₂ : Fin 2, ∑ b₁ : Fin 2,
          K a₁ b₁ * ρ.mat (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) * star (K a₂ b₂) := fun K => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
      · refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [kronMat_finProd', Matrix.one_apply_eq, one_mul, ← Equiv.sum_comp finProdFinEquiv,
          Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ => by rw [kronMat_finProd', Matrix.one_apply_eq, one_mul]
        · intro r' _ hr'; apply Finset.sum_eq_zero; intro b₁ _
          rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro r' _ hr'; apply Finset.sum_eq_zero; intro b₂ _
        rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, star_zero, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, amplitudeDampingChannel, Matrix.sum_apply,
      hcollapse, kronMat_finProd', M_R, Matrix.of_apply, Matrix.diagonal_apply]
    change ∑ x : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    fin_cases a₁ <;> fin_cases a₂ <;> simp [amplitudeDampingChannel, Fin.sum_univ_two]
  have hDp := depolarizing_action_formula p hp0 hp1 dR ρ.mat
  change (idTensorChannel dR (depolarizingChannelPaper p hp0 hp1)).applyMat ρ.mat - _ |> Matrix.PosSemidef
  rw [hDp, hA1]
  have hdiff : ((1 - p : ℝ) : ℂ) • ρ.mat + ((p / 2 : ℝ) : ℂ) • kronMat M_R (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((p / 2 : ℝ) : ℂ) • kronMat M_R (Matrix.diagonal fun a : Fin 2 => if a = 0 then (1 : ℂ) else 0) =
      ((1 - p : ℝ) : ℂ) • ρ.mat +
      ((p / 2 : ℝ) : ℂ) • kronMat M_R (Matrix.diagonal fun a : Fin 2 => if a = 0 then (0 : ℂ) else 1) := by
    ext x y
    obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, x = finProdFinEquiv (r₁, a₁) :=
      ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
    obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, y = finProdFinEquiv (r₂, a₂) :=
      ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kronMat_finProd']
    fin_cases a₁ <;> fin_cases a₂ <;> simp <;> ring
  rw [hdiff]
  have h1 : (((1 - p : ℝ) : ℂ) • ρ.mat).PosSemidef := Matrix.PosSemidef.smul ρ.posSemidef
    (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; linarith,
      by simp only [Complex.zero_im, Complex.ofReal_im]⟩)
  have hP1 : (Matrix.diagonal fun a : Fin 2 => if a = 0 then (0 : ℂ) else 1).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun z => ?_⟩
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_two, Pi.star_apply,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one, zero_mul, mul_zero, zero_add, one_mul]
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.le_def]
    exact ⟨by simp [Complex.normSq_nonneg], by simp⟩
  have h2 : (((p / 2 : ℝ) : ℂ) • kronMat M_R (Matrix.diagonal fun a : Fin 2 => if a = 0 then (0 : ℂ) else 1)).PosSemidef :=
    Matrix.PosSemidef.smul (kronMat_posSemidef hM_R_psd hP1)
      (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; linarith,
        by simp only [Complex.zero_im, Complex.ofReal_im]⟩)
  exact h1.add h2

/-- **Theorem 4(b) (`thm:dep-ad-fid`, Eq. 38)**:
    Exact non-asymptotic collapse on the `γ = 1` boundary: for all `p ∈ (0, 1]` and `n ≥ 1`,
    `adaptiveError D_p A_1 n = parallelError D_p A_1 n = (1/2) (p/2)^n`, and both exponents equal `-ln(p/2)`.
    At `γ = 0`, `A_0 = id_2`, recovering `ξ_adap(D_p, A_0) = ξ_par(D_p, A_0) = -ln(1 - 3p/4)`. -/
theorem theorem4_b (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let Dp := depolarizingChannelPaper p hp0.le hp1
    let A1 := amplitudeDampingChannel 1 zero_le_one le_rfl
    let A0 := amplitudeDampingChannel 0 le_rfl zero_le_one
    (∀ n : ℕ, adaptiveError Dp A1 n = (1 / 2 : ℝ) * (p / 2) ^ n ∧
              parallelError Dp A1 n = (1 / 2 : ℝ) * (p / 2) ^ n) ∧
    (lowerParExponent Dp A1 = ((-Real.log (p / 2) : ℝ) : EReal) ∧
     upperParExponent Dp A1 = ((-Real.log (p / 2) : ℝ) : EReal) ∧
     lowerAdapExponent Dp A1 = ((-Real.log (p / 2) : ℝ) : EReal) ∧
     upperAdapExponent Dp A1 = ((-Real.log (p / 2) : ℝ) : EReal)) ∧
    (lowerParExponent Dp A0 = ((-Real.log (1 - 3 * p / 4) : ℝ) : EReal) ∧
     upperParExponent Dp A0 = ((-Real.log (1 - 3 * p / 4) : ℝ) : EReal) ∧
     lowerAdapExponent Dp A0 = ((-Real.log (1 - 3 * p / 4) : ℝ) : EReal) ∧
     upperAdapExponent Dp A0 = ((-Real.log (1 - 3 * p / 4) : ℝ) : EReal)) := by
  intro Dp A1 A0
  -- Lower bound from CP domination `D_p ≥_{cp} (p / 2) A_1`
  have hlb : ∀ n : ℕ, (1 / 2 : ℝ) * (p / 2) ^ n ≤ adaptiveError Dp A1 n :=
    adaptiveError_ge_of_cp_dom (by norm_num : 0 < 2) Dp A1 (p / 2) (by linarith) (by linarith)
      (depolarizing_cp_dom_A1 p hp0.le hp1)
  -- Upper bound for parallel: probe `|1⟩^{⊗ n}` with `dR = 1`
  have hub : ∀ n : ℕ, parallelError Dp A1 n ≤ (1 / 2 : ℝ) * (p / 2) ^ n := by
    intro n
    let e1 : Fin 2 → ℂ := fun i => if i = 1 then 1 else 0
    have he1 : vecNormSq e1 = 1 := by simp [vecNormSq, e1, Fin.sum_univ_two]
    let ρ1 : DensityMatrix (1 * 2) := ⟨Matrix.diagonal fun x : Fin (1 * 2) => if x = ⟨1, by omega⟩ then (1 : ℂ) else 0, by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun z => ?_⟩
      change 0 ≤ ∑ i : Fin 2, star (z i) * ∑ j : Fin 2,
        Matrix.diagonal (fun x : Fin 2 => if x = 1 then (1 : ℂ) else 0) i j * z j
      simp only [Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, zero_ne_one, zero_mul, mul_zero, zero_add, one_mul]
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
      exact Complex.le_def.mpr ⟨by simp [Complex.normSq_nonneg], by simp⟩,
      by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
    -- Single-copy outputs on `ρ1`:
    -- `(id ⊗ D_p) ρ1 = diag(p/2, 1 - p/2)` and `(id ⊗ A_1) ρ1 = diag(1, 0)`!
    let σ0 : DensityMatrix (1 * 2) := applyDensity (idTensorChannel 1 Dp) ρ1
    let σ1 : DensityMatrix (1 * 2) := applyDensity (idTensorChannel 1 A1) ρ1
    have hσ0 : σ0.mat = Matrix.diagonal fun x : Fin (1 * 2) =>
        if x = ⟨0, by omega⟩ then ((p / 2 : ℝ) : ℂ) else ((1 - p / 2 : ℝ) : ℂ) := by
      have hact := depolarizing_action_formula p hp0.le hp1 1 ρ1.mat
      change (idTensorChannel 1 Dp).applyMat ρ1.mat = _
      rw [hact]
      ext x y
      fin_cases x <;> fin_cases y <;> (
        simp [ρ1, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.of_apply,
          Fin.sum_univ_two, kronMat, finProdFinEquiv]
        try (push_cast; ring))
    have hσ1 : σ1.mat = Matrix.diagonal fun x : Fin (1 * 2) =>
        if x = ⟨0, by omega⟩ then (1 : ℂ) else 0 := by
      ext x y
      fin_cases x <;> fin_cases y <;> (
        simp only [σ1, applyDensity, QuantumChannel.applyMat, idTensorChannel, A1, amplitudeDampingChannel, ρ1,
          Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Matrix.of_apply, kronMat, Matrix.one_apply]
        change ∑ c : Fin 2, ∑ j : Fin 2, (∑ k : Fin 2, _) * _ = _
        simp [Fin.sum_univ_two])
    -- `densityPower σ0 n` and `densityPower σ1 n` are diagonal; `σ1^{⊗ n} = |0⟩⟨0|`, and `(σ0^{⊗ n}) 0 0 = (p/2)^n`!
    -- Therefore `helstromError (σ0^{⊗ n}) (σ1^{⊗ n}) = (1/2) (p/2)^n`!
    have hdiag_pow : ∀ (k : ℕ),
        (densityPower σ0 k).mat ⟨0, pow_pos (by norm_num) k⟩ ⟨0, pow_pos (by norm_num) k⟩ = (((p / 2) ^ k : ℝ) : ℂ) ∧
        (densityPower σ1 k).mat = Matrix.diagonal fun x : Fin ((1 * 2) ^ k) =>
          if x = ⟨0, pow_pos (by norm_num) k⟩ then (1 : ℂ) else 0 := by
      intro k; induction k with
      | zero =>
        refine ⟨by simp [densityPower], ?_⟩
        ext i j
        have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using i.2))
        have hj : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using j.2))
        subst hi hj; simp [densityPower]
      | succ k ih =>
        have h00 : (⟨0, pow_pos (by norm_num : 0 < 1 * 2) (k + 1)⟩ : Fin ((1 * 2) ^ k * (1 * 2))) =
            finProdFinEquiv (⟨0, pow_pos (by norm_num : 0 < 1 * 2) k⟩, ⟨0, by omega⟩) :=
          Fin.ext (by simp [finProdFinEquiv])
        constructor
        · change kronMat (densityPower σ0 k).mat σ0.mat ⟨0, _⟩ ⟨0, _⟩ = _
          rw [h00, kronMat_finProd', ih.1, hσ0]
          simp [pow_succ, Complex.ofReal_mul]
        · ext i j
          obtain ⟨a₁, b₁, rfl⟩ : ∃ a₁ b₁, i = finProdFinEquiv (a₁, b₁) :=
            ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2, (finProdFinEquiv.apply_symm_apply i).symm⟩
          obtain ⟨a₂, b₂, rfl⟩ : ∃ a₂ b₂, j = finProdFinEquiv (a₂, b₂) :=
            ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, (finProdFinEquiv.apply_symm_apply j).symm⟩
          change kronMat (densityPower σ1 k).mat σ1.mat (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂)) =
            Matrix.diagonal (fun x : Fin ((1 * 2) ^ k * (1 * 2)) =>
              if x = ⟨0, pow_pos (by norm_num : 0 < 1 * 2) (k + 1)⟩ then (1 : ℂ) else 0)
              (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))
          rw [kronMat_finProd', ih.2, hσ1]
          simp only [Matrix.diagonal_apply]
          by_cases h1 : a₁ = ⟨0, pow_pos (by norm_num : 0 < 1 * 2) k⟩ ∧ b₁ = ⟨0, by omega⟩
          · by_cases h2 : a₂ = ⟨0, pow_pos (by norm_num : 0 < 1 * 2) k⟩ ∧ b₂ = ⟨0, by omega⟩
            · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
              have hz : finProdFinEquiv (⟨0, pow_pos (by norm_num : 0 < 1 * 2) k⟩, (⟨0, by omega⟩ : Fin (1 * 2))) =
                  ⟨0, pow_pos (by norm_num : 0 < 1 * 2) (k + 1)⟩ := Fin.ext (by simp [finProdFinEquiv])
              simp only [↓reduceIte, hz, mul_one]
            · have hne : finProdFinEquiv (a₁, b₁) ≠ finProdFinEquiv (a₂, b₂) := fun heq => by
                have := finProdFinEquiv.injective heq
                exact h2 ⟨(congrArg Prod.fst this).symm.trans h1.1, (congrArg Prod.snd this).symm.trans h1.2⟩
              rw [if_neg hne]
              by_cases ha : a₁ = a₂
              · have hb : b₁ ≠ b₂ := fun hb => hne (by rw [ha, hb])
                simp only [if_pos ha, if_neg hb, mul_zero]
              · simp only [if_neg ha, zero_mul]
          · have hne0 : finProdFinEquiv (a₁, b₁) ≠ ⟨0, pow_pos (by norm_num : 0 < 1 * 2) (k + 1)⟩ := fun heq => by
              have hval := congrArg Fin.val heq
              simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at hval
              have hb0 : b₁.1 = 0 := by omega
              have ha0 : a₁.1 = 0 := by omega
              exact h1 ⟨Fin.ext ha0, Fin.ext hb0⟩
            by_cases heq : finProdFinEquiv (a₁, b₁) = finProdFinEquiv (a₂, b₂)
            · rw [if_pos heq, if_neg hne0]
              have hp' := finProdFinEquiv.injective heq
              have ha : a₁ = a₂ := congrArg Prod.fst hp'
              have hb : b₁ = b₂ := congrArg Prod.snd hp'
              subst ha hb
              by_cases ha0 : a₁ = ⟨0, pow_pos (by norm_num : 0 < 1 * 2) k⟩
              · have hb0 : b₁ ≠ ⟨0, by omega⟩ := fun h => h1 ⟨ha0, h⟩
                simp only [↓reduceIte, if_pos ha0, if_neg hb0, mul_zero]
              · simp only [↓reduceIte, if_neg ha0, zero_mul]
            · rw [if_neg heq]
              by_cases ha : a₁ = a₂
              · have hb : b₁ ≠ b₂ := fun hb => heq (by rw [ha, hb])
                simp only [if_pos ha, if_neg hb, mul_zero]
              · simp only [if_neg ha, zero_mul]
    have hhel_le : helstromError (densityPower σ0 n) (densityPower σ1 n) ≤ (1 / 2 : ℝ) * (p / 2) ^ n := by
      let z0 : Fin ((1 * 2) ^ n) := ⟨0, pow_pos (by norm_num : 0 < 1 * 2) n⟩
      let u0 : Fin ((1 * 2) ^ n) → ℂ := fun x => if x = z0 then 1 else 0
      have hu0 : vecNormSq u0 = 1 := by
        unfold vecNormSq; rw [Finset.sum_eq_single z0]
        · simp [u0]
        · intro x _ hx; simp only [u0, if_neg hx, norm_zero, zero_pow two_ne_zero]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hpure : densityPower σ1 n = pureState u0 hu0 := by
        have hmat : (densityPower σ1 n).mat = (pureState u0 hu0).mat := by
          rw [(hdiag_pow n).2]
          ext i j; simp only [Matrix.diagonal_apply, pureState, vecOuter, Matrix.of_apply, u0, z0]
          split_ifs <;> simp_all
        cases h1 : densityPower σ1 n
        cases h2 : pureState u0 hu0
        congr 1
        exact (congrArg DensityMatrix.mat h1).symm.trans (hmat.trans (congrArg DensityMatrix.mat h2))
      rw [hpure]
      have hpm := (pure_mixed_helstrom_bounds (densityPower σ0 n) u0 hu0).2.2.2
      have hinner : (vecInner u0 ((densityPower σ0 n).mat.mulVec u0)).re = (p / 2) ^ n := by
        have h1 : vecInner u0 ((densityPower σ0 n).mat.mulVec u0) =
            (densityPower σ0 n).mat z0 z0 := by
          unfold vecInner; rw [Finset.sum_eq_single z0]
          · simp only [u0, ↓reduceIte, star_one, one_mul, Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single z0]
            · simp
            · intro x _ hx; simp only [if_neg hx, mul_zero]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro x _ hx; simp only [u0, if_neg hx, star_zero, zero_mul]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        rw [h1, (hdiag_pow n).1, Complex.ofReal_re]
      rw [hinner] at hpm; exact hpm
    exact (parallelError_le_iid (by norm_num : 0 < 1) Dp A1 ρ1 n).trans hhel_le
  have hnonasymp : ∀ n : ℕ, adaptiveError Dp A1 n = (1 / 2 : ℝ) * (p / 2) ^ n ∧
      parallelError Dp A1 n = (1 / 2 : ℝ) * (p / 2) ^ n := fun n => by
    have hpa := adaptiveError_le_parallelError (by norm_num : 0 < 2) Dp A1 n
    exact ⟨le_antisymm (hpa.trans (hub n)) (hlb n), le_antisymm (hub n) ((hlb n).trans hpa)⟩
  -- Deduce all 4 exponents at `γ = 1` equal `-ln(p/2)`
  have hexp_eq : ∀ (err : ℕ → ℝ), (∀ n, err n = (1 / 2 : ℝ) * (p / 2) ^ n) →
      Filter.liminf (fun n : ℕ => negLogEReal (err n) / (n : EReal)) Filter.atTop = ((-Real.log (p / 2) : ℝ) : EReal) ∧
      Filter.limsup (fun n : ℕ => negLogEReal (err n) / (n : EReal)) Filter.atTop = ((-Real.log (p / 2) : ℝ) : EReal) := by
    intro err herr
    have hlim : Filter.Tendsto (fun n : ℕ => negLogEReal (err n) / (n : EReal)) Filter.atTop
        (nhds (((-Real.log (p / 2) : ℝ) : EReal))) := by
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          negLogEReal (err n) / (n : EReal) = (((Real.log 2 / (n : ℝ) + (-Real.log (p / 2))) : ℝ) : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hpos : 0 < (1 / 2 : ℝ) * (p / 2) ^ n := by positivity
        rw [herr n, negLogEReal, if_neg (not_le.mpr hpos),
          show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div]
        congr 1
        rw [Real.log_mul (by norm_num) (pow_pos (by positivity) n).ne', Real.log_pow, one_div, Real.log_inv]
        field_simp [hn_pos.ne']; ring
      have hreal : Filter.Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ) + (-Real.log (p / 2)))
          Filter.atTop (nhds (0 + (-Real.log (p / 2)))) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      rw [zero_add] at hreal
      exact ((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal).congr'
        (hev.mono fun _ h => h.symm)
    exact ⟨hlim.liminf_eq, hlim.limsup_eq⟩
  have hpar1 := hexp_eq (parallelError Dp A1) (fun n => (hnonasymp n).2)
  have hadap1 := hexp_eq (adaptiveError Dp A1) (fun n => (hnonasymp n).1)
  -- At `γ = 0`: `A0` acts identically to `idChannel 2`!
  have hA0_eq_id : ∀ (dR : ℕ) (ρ : DensityMatrix (dR * 2)),
      applyDensity (idTensorChannel dR A0) ρ = ρ := by
    intro dR ρ; apply densityMatrix_ext
    simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, A0, amplitudeDampingChannel]
    change ∑ c : Fin 2, _ = ρ.mat
    rw [Fin.sum_univ_two]
    have hK0 : (Matrix.diagonal fun r : Fin 2 => if r = 0 then (1 : ℂ) else (Real.sqrt (1 - 0) : ℂ)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hK1 : (Matrix.of fun r c : Fin 2 => if r = 0 ∧ c = 1 then (Real.sqrt 0 : ℂ) else 0) = 0 := by
      ext i j; simp
    have hkm0 : kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      ext u v
      obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, u = finProdFinEquiv (r₁, a₁) :=
        ⟨(finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2, (finProdFinEquiv.apply_symm_apply u).symm⟩
      obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, v = finProdFinEquiv (r₂, a₂) :=
        ⟨(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2, (finProdFinEquiv.apply_symm_apply v).symm⟩
      simp [kronMat_finProd']
    dsimp only
    rw [hK0, hK1, kronMat_one, hkm0]; simp
  have hA0_par : ∀ n : ℕ, parallelError Dp A0 n = parallelError Dp (idChannel 2) n := by
    intro n
    have hA0_pow_kraus : ∀ k : ℕ, ∃ i0 : Fin (channelPower A0 k).numKraus,
        (channelPower A0 k).kraus i0 = 1 ∧ ∀ i : Fin (channelPower A0 k).numKraus, i ≠ i0 → (channelPower A0 k).kraus i = 0 := by
      intro k; induction k with
      | zero =>
        exact ⟨⟨0, by simp [channelPower, idChannel]⟩, rfl, fun i hi => absurd (Fin.ext (by have := i.2; simp [channelPower, idChannel] at this; omega)) hi⟩
      | succ k ih =>
        obtain ⟨i0, hi0_one, hi0_zero⟩ := ih
        let a0 : Fin A0.numKraus := ⟨0, by dsimp [A0, amplitudeDampingChannel]; omega⟩
        let a1 : Fin A0.numKraus := ⟨1, by dsimp [A0, amplitudeDampingChannel]; omega⟩
        have hkr0 : A0.kraus a0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A0, amplitudeDampingChannel, a0]
        have hkr1 : A0.kraus a1 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A0, amplitudeDampingChannel, a1]
        refine ⟨finProdFinEquiv (i0, a0), ?_, ?_⟩
        · simp only [channelPower, tensorChannel, Equiv.symm_apply_apply, hi0_one, hkr0, kronMat_one]; rfl
        · intro i hi
          simp only [channelPower, tensorChannel]
          set p0 := finProdFinEquiv.symm i
          have hp0_ne : p0 ≠ (i0, a0) := fun heq => hi (by
            have h1 := congrArg finProdFinEquiv heq
            exact (finProdFinEquiv.apply_symm_apply i).symm.trans h1)
          by_cases h1 : p0.1 = i0
          · have h2 : p0.2 = a1 := by
              have hne2 : p0.2 ≠ a0 := fun h => hp0_ne (Prod.ext h1 h)
              apply Fin.ext
              have hlt : p0.2.1 < 2 := p0.2.2
              have hne0 : p0.2.1 ≠ 0 := fun h => hne2 (Fin.ext h)
              change p0.2.1 = 1; omega
            rw [h2, hkr1]
            ext u v
            obtain ⟨r₁, b₁, rfl⟩ : ∃ r₁ b₁, u = finProdFinEquiv (r₁, b₁) :=
              ⟨(finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2, (finProdFinEquiv.apply_symm_apply u).symm⟩
            obtain ⟨r₂, b₂, rfl⟩ : ∃ r₂ b₂, v = finProdFinEquiv (r₂, b₂) :=
              ⟨(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2, (finProdFinEquiv.apply_symm_apply v).symm⟩
            simp [kronMat_finProd', Matrix.zero_apply]; rfl
          · rw [hi0_zero p0.1 h1]
            ext u v
            obtain ⟨r₁, b₁, rfl⟩ : ∃ r₁ b₁, u = finProdFinEquiv (r₁, b₁) :=
              ⟨(finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2, (finProdFinEquiv.apply_symm_apply u).symm⟩
            obtain ⟨r₂, b₂, rfl⟩ : ∃ r₂ b₂, v = finProdFinEquiv (r₂, b₂) :=
              ⟨(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2, (finProdFinEquiv.apply_symm_apply v).symm⟩
            simp [kronMat_finProd', Matrix.zero_apply]; rfl
    have hpow : ∀ (dR : ℕ) (ρ : DensityMatrix (dR * 2 ^ n)),
        applyDensity (idTensorChannel dR (channelPower A0 n)) ρ =
        applyDensity (idTensorChannel dR (channelPower (idChannel 2) n)) ρ := by
      intro dR ρ; apply densityMatrix_ext
      have hactA0 : (applyDensity (idTensorChannel dR (channelPower A0 n)) ρ).mat = ρ.mat := by
        obtain ⟨i0, hi0_one, hi0_zero⟩ := hA0_pow_kraus n
        simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel]
        rw [Finset.sum_eq_single i0]
        · rw [hi0_one, kronMat_one]; simp
        · intro i _ hi
          rw [hi0_zero i hi]
          have hkm0 : kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 0 := by
            ext u v
            obtain ⟨r₁, b₁, rfl⟩ : ∃ r₁ b₁, u = finProdFinEquiv (r₁, b₁) :=
              ⟨(finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2, (finProdFinEquiv.apply_symm_apply u).symm⟩
            obtain ⟨r₂, b₂, rfl⟩ : ∃ r₂ b₂, v = finProdFinEquiv (r₂, b₂) :=
              ⟨(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2, (finProdFinEquiv.apply_symm_apply v).symm⟩
            simp [kronMat_finProd']
          rw [hkm0]; simp
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hactId : (applyDensity (idTensorChannel dR (channelPower (idChannel 2) n)) ρ).mat = ρ.mat := by
        have hnum : ∀ k : ℕ, (channelPower (idChannel 2) k).numKraus = 1 := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => change (channelPower (idChannel 2) k).numKraus * 1 = 1; rw [ih]
        have hk : ∀ (k : ℕ) (i : Fin (channelPower (idChannel 2) k).numKraus), (channelPower (idChannel 2) k).kraus i = 1 := fun k => by
          induction k with
          | zero => intro i; rfl
          | succ k ih => intro i; change kronMat ((channelPower (idChannel 2) k).kraus _) 1 = 1; rw [ih]; exact kronMat_one _ _
        simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel]
        have hpos_n : 0 < (channelPower (idChannel 2) n).numKraus := by rw [hnum n]; omega
        rw [Finset.sum_eq_single ⟨0, hpos_n⟩]
        · rw [hk n, kronMat_one]; simp
        · intro i _ hi; exfalso; apply hi; exact Fin.ext (Nat.lt_one_iff.mp (by rw [← hnum n]; exact i.2))
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [hactA0, hactId]
    unfold parallelError
    congr 1; ext r; simp_rw [ParallelStrategy.output, hpow]
  have hA0_adap : ∀ n : ℕ, adaptiveError Dp A0 n = adaptiveError Dp (idChannel 2) n := by
    intro n
    have hout : ∀ {k dOut : ℕ} (S : AdaptiveStrategy 2 2 k dOut), S.output A0 = S.output (idChannel 2) := by
      intro k dOut S
      induction S with
      | base dR hdR init => rfl
      | step prev dR hdR prep ih =>
        simp only [AdaptiveStrategy.output, ih, hA0_eq_id]
        apply densityMatrix_ext
        simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, idChannel, kronMat_one]
        change _ = ∑ _ : Fin 1, _
        simp
    unfold adaptiveError
    congr 1; ext r; simp_rw [hout]
  -- Evaluate `Dp` vs `idChannel 2` using `theorem4_a` at `γ = 0` + `theorem3_a/b/c`!
  have hw_pos : 0 < 1 - 3 * p / 4 := by linarith
  have hFA0 : amortizedRootFidelity Dp (idChannel 2) = Real.sqrt (1 - 3 * p / 4) := by
    -- `F_A(Dp, A0) = F_A(Dp, id_2)` since `A0` has same action; or directly from `unitary_basic_props`:
    have hqA := (unitary_basic_props (by norm_num : 0 < 2) Dp).2.1
    have hqA_val : unitaryQA Dp = 1 - 3 * p / 4 := by
      rw [hqA]
      let Y0 : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
      have hY0_tr : Y0.trace = 1 := by simp [Y0, Matrix.trace_smul, Fin.sum_univ_two]
      have hY0_val : vecNormSq (unitaryKrausTrace Dp Y0) = 1 - 3 * p / 4 := by
        unfold vecNormSq
        let d0 : Fin Dp.numKraus := ⟨0, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
        let d1 : Fin Dp.numKraus := ⟨1, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
        let d2 : Fin Dp.numKraus := ⟨2, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
        let d3 : Fin Dp.numKraus := ⟨3, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
        change ∑ i : Fin 4, ‖unitaryKrausTrace Dp Y0 ⟨i.1, by dsimp [Dp, depolarizingChannelPaper]; omega⟩‖ ^ 2 = 1 - 3 * p / 4
        rw [Fin.sum_univ_four]
        have h0 : ‖unitaryKrausTrace Dp Y0 d0‖ ^ 2 = 1 - 3 * p / 4 := by
          have h : unitaryKrausTrace Dp Y0 d0 = (Real.sqrt (1 - 3 * p / 4) : ℂ) := by
            simp [unitaryKrausTrace, Dp, depolarizingChannelPaper, d0, Y0, Matrix.trace, Matrix.diag,
              Matrix.mul_apply, Fin.sum_univ_two]; ring
          rw [h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hw_pos.le]
        have h1 : unitaryKrausTrace Dp Y0 d1 = 0 := by
          simp [unitaryKrausTrace, Dp, depolarizingChannelPaper, d1, Y0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
        have h2 : unitaryKrausTrace Dp Y0 d2 = 0 := by
          simp [unitaryKrausTrace, Dp, depolarizingChannelPaper, d2, Y0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
        have h3 : unitaryKrausTrace Dp Y0 d3 = 0 := by
          simp [unitaryKrausTrace, Dp, depolarizingChannelPaper, d3, Y0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
        change ‖unitaryKrausTrace Dp Y0 d0‖ ^ 2 + ‖unitaryKrausTrace Dp Y0 d1‖ ^ 2 +
          ‖unitaryKrausTrace Dp Y0 d2‖ ^ 2 + ‖unitaryKrausTrace Dp Y0 d3‖ ^ 2 = 1 - 3 * p / 4
        rw [h0, h1, h2, h3]; simp
      apply le_antisymm
      · have hbdd : BddBelow {r : ℝ | ∃ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.trace = 1 ∧ r = vecNormSq (unitaryKrausTrace Dp Y)} :=
          ⟨0, by rintro _ ⟨_, _, rfl⟩; exact vecNormSq_nonneg _⟩
        rw [← hY0_val]; exact csInf_le hbdd ⟨Y0, hY0_tr, rfl⟩
      · refine le_csInf ⟨vecNormSq (unitaryKrausTrace Dp Y0), Y0, hY0_tr, rfl⟩ ?_
        rintro _ ⟨Y, hY, rfl⟩
        unfold vecNormSq
        let d0 : Fin Dp.numKraus := ⟨0, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
        have h0 : ‖unitaryKrausTrace Dp Y d0‖ ^ 2 = 1 - 3 * p / 4 := by
          have h : unitaryKrausTrace Dp Y d0 = (Real.sqrt (1 - 3 * p / 4) : ℂ) := by
            simp only [unitaryKrausTrace, Dp, depolarizingChannelPaper, d0, Matrix.mul_smul, Matrix.mul_one,
              Matrix.trace_smul, hY, smul_eq_mul, mul_one]
          rw [h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hw_pos.le]
        rw [← h0]
        exact Finset.single_le_sum (f := fun i => ‖unitaryKrausTrace Dp Y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ d0)
    have hFA_nn : 0 ≤ amortizedRootFidelity Dp (idChannel 2) := by
      obtain ⟨_, ⟨X, _, hX⟩, _⟩ := theorem1_primal (by norm_num : 0 < 2) Dp (idChannel 2)
      exact hX ▸ traceNorm_nonneg _
    have hsq : amortizedRootFidelity Dp (idChannel 2) ^ 2 = 1 - 3 * p / 4 := hqA_val
    rw [← Real.sqrt_sq hFA_nn, hsq]
  have hq1_eq_qA : unitaryQ1 Dp = unitaryQA Dp ∧ unitaryQ1 Dp = 1 - 3 * p / 4 := by
    have hprops := unitary_basic_props (by norm_num : 0 < 2) Dp
    have hqA_val : unitaryQA Dp = 1 - 3 * p / 4 := by
      unfold unitaryQA; rw [hFA0, Real.sq_sqrt hw_pos.le]
    let ρ0 : DensityMatrix 2 := ⟨((1 / 2 : ℝ) : ℂ) • 1, Matrix.PosSemidef.smul Matrix.PosSemidef.one
      (Complex.le_def.mpr ⟨by simp, by simp⟩), by simp [Matrix.trace_smul, Fin.sum_univ_two]⟩
    have hρ0_val : vecNormSq (unitaryKrausTrace Dp ρ0.mat) = 1 - 3 * p / 4 := by
      unfold vecNormSq
      let d0 : Fin Dp.numKraus := ⟨0, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
      let d1 : Fin Dp.numKraus := ⟨1, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
      let d2 : Fin Dp.numKraus := ⟨2, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
      let d3 : Fin Dp.numKraus := ⟨3, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
      change ∑ i : Fin 4, ‖unitaryKrausTrace Dp ρ0.mat ⟨i.1, by dsimp [Dp, depolarizingChannelPaper]; omega⟩‖ ^ 2 = 1 - 3 * p / 4
      rw [Fin.sum_univ_four]
      have h0 : ‖unitaryKrausTrace Dp ρ0.mat d0‖ ^ 2 = 1 - 3 * p / 4 := by
        have h : unitaryKrausTrace Dp ρ0.mat d0 = (Real.sqrt (1 - 3 * p / 4) : ℂ) := by
          simp [unitaryKrausTrace, Dp, depolarizingChannelPaper, d0, ρ0, Matrix.trace, Matrix.diag,
            Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hw_pos.le]
      have h1 : unitaryKrausTrace Dp ρ0.mat d1 = 0 := by
        simp [unitaryKrausTrace, Dp, depolarizingChannelPaper, d1, ρ0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      have h2 : unitaryKrausTrace Dp ρ0.mat d2 = 0 := by
        simp [unitaryKrausTrace, Dp, depolarizingChannelPaper, d2, ρ0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      have h3 : unitaryKrausTrace Dp ρ0.mat d3 = 0 := by
        simp [unitaryKrausTrace, Dp, depolarizingChannelPaper, d3, ρ0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      change ‖unitaryKrausTrace Dp ρ0.mat d0‖ ^ 2 + ‖unitaryKrausTrace Dp ρ0.mat d1‖ ^ 2 +
        ‖unitaryKrausTrace Dp ρ0.mat d2‖ ^ 2 + ‖unitaryKrausTrace Dp ρ0.mat d3‖ ^ 2 = 1 - 3 * p / 4
      rw [h0, h1, h2, h3]; simp
    have hq1_le : unitaryQ1 Dp ≤ 1 - 3 * p / 4 := by
      rw [hprops.1, ← hρ0_val]
      exact csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact vecNormSq_nonneg _⟩ ⟨ρ0, rfl⟩
    have hq1_val : unitaryQ1 Dp = 1 - 3 * p / 4 := le_antisymm hq1_le (hqA_val ▸ hprops.2.2.1.2.1)
    exact ⟨hq1_val.trans hqA_val.symm, hq1_val⟩
  have hH_herm : (unitaryH (by norm_num : 0 < 2) Dp).IsHermitian := by
    have hsc := (theorem3_c (by norm_num : 0 < 2) Dp).2.1.mp hq1_eq_qA.1
    rw [Matrix.IsHermitian, hsc]; ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.star_def, eq_comm]
    split_ifs <;> simp
  have h3a := theorem3_a (by norm_num : 0 < 2) Dp
  have h3b := (theorem3_b (by norm_num : 0 < 2) Dp).mpr hH_herm
  have h3c := (theorem3_c (by norm_num : 0 < 2) Dp).1.mpr hq1_eq_qA.1
  have hneg : negLogEReal (unitaryQ1 Dp) = ((-Real.log (1 - 3 * p / 4) : ℝ) : EReal) := by
    rw [hq1_eq_qA.2, negLogEReal, if_neg (not_le.mpr hw_pos)]
  refine ⟨hnonasymp, ⟨hpar1.1, hpar1.2, hadap1.1, hadap1.2⟩, ?_⟩
  simp only [lowerParExponent, upperParExponent, lowerAdapExponent, upperAdapExponent, hA0_par, hA0_adap]
  exact ⟨h3b.trans hneg, h3a.1.1.symm.trans (h3b.trans hneg),
         h3c.trans hneg, h3a.2.1.symm.trans (h3c.trans hneg)⟩

/-! ## Section 5: Theorem 5 — Diverging Qubit-to-Qubit Adaptive Separation -/

/-- CP domination `D_p ≥_{cp} (p / 4) A_γ` for all `p ∈ [0, 1]` and `γ ∈ [0, 1]`. -/
private lemma depolarizing_cp_dom_Ag (p γ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (dR : ℕ) (ρ : DensityMatrix (dR * 2)) :
    ((applyDensity (idTensorChannel dR (depolarizingChannelPaper p hp0 hp1)) ρ).mat -
      ((p / 4 : ℝ) : ℂ) • (applyDensity (idTensorChannel dR (amplitudeDampingChannel γ hγ0 hγ1)) ρ).mat).PosSemidef := by
  let b := Real.sqrt (1 - γ)
  have hb2 : b ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have hsg2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0
  let M_R : Matrix (Fin dR) (Fin dR) ℂ := Matrix.of fun r₁ r₂ =>
    ∑ a : Fin 2, ρ.mat (finProdFinEquiv (r₁, a)) (finProdFinEquiv (r₂, a))
  -- Show `2 • kronMat M_R I_2 - (id ⊗ A_γ) ρ` is PSD as an explicit sum of `K * ρ * Kᴴ`!
  let E00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let E11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  let K_diff : Matrix (Fin 2) (Fin 2) ℂ := E00 - (b : ℂ) • E11
  have hconj_psd : ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
      (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) K * ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) K)ᴴ).PosSemidef :=
    fun K => ρ.posSemidef.mul_mul_conjTranspose_same _
  have hMR_eq : kronMat M_R (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E00 * ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E00)ᴴ +
      kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E11 * ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E11)ᴴ +
      kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E01 * ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E01)ᴴ +
      kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E10 * ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E10)ᴴ := by
    ext x y
    obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, x = finProdFinEquiv (r₁, a₁) :=
      ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
    obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, y = finProdFinEquiv (r₂, a₂) :=
      ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
    have hcollapse : ∀ (K : Matrix (Fin 2) (Fin 2) ℂ),
        (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) K * ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) K)ᴴ)
          (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂)) =
        ∑ b₂ : Fin 2, ∑ b₁ : Fin 2,
          K a₁ b₁ * ρ.mat (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) * star (K a₂ b₂) := fun K => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
      · refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [kronMat_finProd', Matrix.one_apply_eq, one_mul, ← Equiv.sum_comp finProdFinEquiv,
          Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ => by rw [kronMat_finProd', Matrix.one_apply_eq, one_mul]
        · intro r' _ hr'; apply Finset.sum_eq_zero; intro b₁ _
          rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro r' _ hr'; apply Finset.sum_eq_zero; intro b₂ _
        rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, star_zero, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp only [Matrix.add_apply, hcollapse, kronMat_finProd', M_R, Matrix.of_apply]
    fin_cases a₁ <;> fin_cases a₂ <;> simp [E00, E11, E01, E10, Matrix.single, Fin.sum_univ_two, add_comm]
  have h2MR_sub : (2 : ℂ) • kronMat M_R (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (applyDensity (idTensorChannel dR (amplitudeDampingChannel γ hγ0 hγ1)) ρ).mat =
      kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) K_diff * ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) K_diff)ᴴ +
      ((2 - 2 * b ^ 2 : ℝ) : ℂ) • (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E11 * ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E11)ᴴ) +
      ((2 - γ : ℝ) : ℂ) • (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E01 * ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E01)ᴴ) +
      (2 : ℂ) • (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E10 * ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) E10)ᴴ) := by
    rw [hMR_eq]
    ext x y
    obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, x = finProdFinEquiv (r₁, a₁) :=
      ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
    obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, y = finProdFinEquiv (r₂, a₂) :=
      ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
    have hcollapse : ∀ (K : Matrix (Fin 2) (Fin 2) ℂ),
        (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) K * ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) K)ᴴ)
          (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂)) =
        ∑ b₂ : Fin 2, ∑ b₁ : Fin 2,
          K a₁ b₁ * ρ.mat (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) * star (K a₂ b₂) := fun K => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
      · refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [kronMat_finProd', Matrix.one_apply_eq, one_mul, ← Equiv.sum_comp finProdFinEquiv,
          Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ => by rw [kronMat_finProd', Matrix.one_apply_eq, one_mul]
        · intro r' _ hr'; apply Finset.sum_eq_zero; intro b₁ _
          rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro r' _ hr'; apply Finset.sum_eq_zero; intro b₂ _
        rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, star_zero, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, amplitudeDampingChannel,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, hcollapse]
    have hsum2 : (∑ i : Fin 2, ∑ b₂ : Fin 2, ∑ b₁ : Fin 2,
        ((amplitudeDampingChannel γ hγ0 hγ1).kraus ⟨i.1, by dsimp [amplitudeDampingChannel]; omega⟩) a₁ b₁ *
        ρ.mat (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) *
        star (((amplitudeDampingChannel γ hγ0 hγ1).kraus ⟨i.1, by dsimp [amplitudeDampingChannel]; omega⟩) a₂ b₂)) =
        (∑ b₂ : Fin 2, ∑ b₁ : Fin 2,
          ((amplitudeDampingChannel γ hγ0 hγ1).kraus ⟨0, by dsimp [amplitudeDampingChannel]; omega⟩) a₁ b₁ *
          ρ.mat (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) *
          star (((amplitudeDampingChannel γ hγ0 hγ1).kraus ⟨0, by dsimp [amplitudeDampingChannel]; omega⟩) a₂ b₂)) +
        (∑ b₂ : Fin 2, ∑ b₁ : Fin 2,
          ((amplitudeDampingChannel γ hγ0 hγ1).kraus ⟨1, by dsimp [amplitudeDampingChannel]; omega⟩) a₁ b₁ *
          ρ.mat (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) *
          star (((amplitudeDampingChannel γ hγ0 hγ1).kraus ⟨1, by dsimp [amplitudeDampingChannel]; omega⟩) a₂ b₂)) :=
      Fin.sum_univ_two _
    have hb2c : (b : ℂ) * (b : ℂ) = ((b ^ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, ← sq]
    have hg2c : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by rw [← Complex.ofReal_mul, ← sq, hsg2]
    push_cast at hb2c hg2c
    change _ - (∑ i : Fin 2, _) = _
    rw [Fin.sum_univ_two]
    fin_cases a₁ <;> fin_cases a₂ <;> (
      simp only [amplitudeDampingChannel, K_diff, E00, E11, E01, E10, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.single, Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one,
        ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff, and_true, and_false,
        false_and, true_and, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, sub_zero, zero_sub,
        star_zero, star_one, Complex.star_def, map_neg, map_zero, map_one, Complex.conj_ofReal]
      dsimp only [b] at hb2c ⊢
      try (push_cast; linear_combination -ρ.mat (finProdFinEquiv (r₁, 1)) (finProdFinEquiv (r₂, 1)) * hg2c)
      try (push_cast; linear_combination ρ.mat (finProdFinEquiv (r₁, 1)) (finProdFinEquiv (r₂, 1)) * hg2c)
      try (push_cast; linear_combination -2 * ρ.mat (finProdFinEquiv (r₁, 1)) (finProdFinEquiv (r₂, 1)) * hb2c)
      try (push_cast; linear_combination 2 * ρ.mat (finProdFinEquiv (r₁, 1)) (finProdFinEquiv (r₂, 1)) * hb2c)
      try (push_cast; ring))
  have h2MR_psd : ((2 : ℂ) • kronMat M_R (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (applyDensity (idTensorChannel dR (amplitudeDampingChannel γ hγ0 hγ1)) ρ).mat).PosSemidef := by
    rw [h2MR_sub]
    have h1 := hconj_psd K_diff
    have h3 := Matrix.PosSemidef.smul (hconj_psd E11) (ofReal_nonneg_complex (by linarith [hb2] : (0 : ℝ) ≤ 2 - 2 * b ^ 2))
    have h4 := Matrix.PosSemidef.smul (hconj_psd E01) (ofReal_nonneg_complex (by linarith : (0 : ℝ) ≤ 2 - γ))
    have h5 := Matrix.PosSemidef.smul (hconj_psd E10) (by change (0 : ℂ) ≤ ((2 : ℝ) : ℂ); exact ofReal_nonneg_complex (by norm_num))
    exact ((h1.add h3).add h4).add h5
  have hDp := depolarizing_action_formula p hp0 hp1 dR ρ.mat
  change (idTensorChannel dR (depolarizingChannelPaper p hp0 hp1)).applyMat ρ.mat - _ |> Matrix.PosSemidef
  rw [hDp]
  have hsplit : ((1 - p : ℝ) : ℂ) • ρ.mat + ((p / 2 : ℝ) : ℂ) • kronMat M_R (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((p / 4 : ℝ) : ℂ) • (applyDensity (idTensorChannel dR (amplitudeDampingChannel γ hγ0 hγ1)) ρ).mat =
      ((1 - p : ℝ) : ℂ) • ρ.mat +
      ((p / 4 : ℝ) : ℂ) • ((2 : ℂ) • kronMat M_R (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (applyDensity (idTensorChannel dR (amplitudeDampingChannel γ hγ0 hγ1)) ρ).mat) := by
    ext x y; simp; push_cast; ring
  rw [hsplit]
  exact (Matrix.PosSemidef.smul ρ.posSemidef
    (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; linarith,
      by simp only [Complex.zero_im, Complex.ofReal_im]⟩)).add
    (Matrix.PosSemidef.smul h2MR_psd
      (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; linarith,
        by simp only [Complex.zero_im, Complex.ofReal_im]⟩))

/-- Helper: `D_p ≥_{cp} w • id_2` where `w = 1 - 3p/4`. -/
private lemma depolarizing_cp_dom_id (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (dR : ℕ) (ρ : DensityMatrix (dR * 2)) :
    ((applyDensity (idTensorChannel dR (depolarizingChannelPaper p hp0 hp1)) ρ).mat -
      ((1 - 3 * p / 4 : ℝ) : ℂ) • ρ.mat).PosSemidef := by
  let Dp := depolarizingChannelPaper p hp0 hp1
  let d0 : Fin Dp.numKraus := ⟨0, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
  let d1 : Fin Dp.numKraus := ⟨1, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
  let d2 : Fin Dp.numKraus := ⟨2, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
  let d3 : Fin Dp.numKraus := ⟨3, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
  have hkr0 : Dp.kraus d0 = (Real.sqrt (1 - 3 * p / 4) : ℂ) • 1 := rfl
  have hterm0 : kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Dp.kraus d0) * ρ.mat *
      (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Dp.kraus d0))ᴴ =
      ((1 - 3 * p / 4 : ℝ) : ℂ) • ρ.mat := by
    rw [hkr0]
    have hsm : kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((Real.sqrt (1 - 3 * p / 4) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (Real.sqrt (1 - 3 * p / 4) : ℂ) • (1 : Matrix (Fin (dR * 2)) (Fin (dR * 2)) ℂ) := by
      ext u v
      obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, u = finProdFinEquiv (r₁, a₁) :=
        ⟨(finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2, (finProdFinEquiv.apply_symm_apply u).symm⟩
      obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, v = finProdFinEquiv (r₂, a₂) :=
        ⟨(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2, (finProdFinEquiv.apply_symm_apply v).symm⟩
      rw [Matrix.smul_apply, smul_eq_mul, ← kronMat_one (m := dR) (n := 2), kronMat_finProd', kronMat_finProd']
      simp; ring
    rw [hsm, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    have hsq : star (Real.sqrt (1 - 3 * p / 4) : ℂ) * (Real.sqrt (1 - 3 * p / 4) : ℂ) = ((1 - 3 * p / 4 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    rw [hsq]
  have hdiff : (applyDensity (idTensorChannel dR Dp) ρ).mat -
      ((1 - 3 * p / 4 : ℝ) : ℂ) • ρ.mat =
      kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Dp.kraus d1) * ρ.mat *
        (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Dp.kraus d1))ᴴ +
      kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Dp.kraus d2) * ρ.mat *
        (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Dp.kraus d2))ᴴ +
      kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Dp.kraus d3) * ρ.mat *
        (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Dp.kraus d3))ᴴ := by
    change (∑ i : Fin 4, kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Dp.kraus ⟨i.1, by dsimp [Dp, depolarizingChannelPaper]; omega⟩) *
      ρ.mat * (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Dp.kraus ⟨i.1, by dsimp [Dp, depolarizingChannelPaper]; omega⟩))ᴴ) - _ = _
    rw [Fin.sum_univ_four]
    change (kronMat 1 (Dp.kraus d0) * ρ.mat * (kronMat 1 (Dp.kraus d0))ᴴ +
      kronMat 1 (Dp.kraus d1) * ρ.mat * (kronMat 1 (Dp.kraus d1))ᴴ +
      kronMat 1 (Dp.kraus d2) * ρ.mat * (kronMat 1 (Dp.kraus d2))ᴴ +
      kronMat 1 (Dp.kraus d3) * ρ.mat * (kronMat 1 (Dp.kraus d3))ᴴ) - _ = _
    rw [hterm0]; abel
  exact hdiff ▸ ((ρ.posSemidef.mul_mul_conjTranspose_same _).add (ρ.posSemidef.mul_mul_conjTranspose_same _)).add
    (ρ.posSemidef.mul_mul_conjTranspose_same _)

set_option maxHeartbeats 800000 in
/-- Helper: Zero-noise `m`-query rotated-filter protocol for `(id_2, A_γ)` (`γ ∈ (0, 1)`).
    Produces an `m`-query purified adaptive strategy `P_m` with `purifiedOverlap A_γ P_m = 0`! -/
private lemma exists_zeroNoise_mQuery_protocol (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let b := Real.sqrt (1 - γ)
    let φ := Real.arcsin ((1 - b) / (1 + b))
    let m := Nat.ceil (Real.pi / (2 * φ))
    ∃ (dOut : ℕ) (P : PurifiedAdaptive 2 m dOut),
      purifiedOverlap (amplitudeDampingChannel γ hγ0.le hγ1.le) P = 0 := by
  intro b φ m
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_lt1 : b < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hratio_pos : 0 < (1 - b) / (1 + b) := div_pos (by linarith) (by linarith)
  have hratio_lt1 : (1 - b) / (1 + b) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hφ_pos : 0 < φ := Real.arcsin_pos.mpr hratio_pos
  have hφ_lt : φ < Real.pi / 2 := by
    rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin (by linarith) hratio_lt1 le_rfl
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : Real.pi / (2 * φ) ≤ 0 := by exact_mod_cast (Nat.ceil_eq_zero.mp h0)
    have hpos : 0 < Real.pi / (2 * φ) := div_pos Real.pi_pos (by positivity)
    linarith)
  -- Angle per step `α = π / (2m) ∈ (0, φ]`
  let α : ℝ := Real.pi / (2 * (m : ℝ))
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_le_φ : α ≤ φ := by
    dsimp [α]
    have hceil : Real.pi / (2 * φ) ≤ (m : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * φ)).mp hceil
    linarith
  have hα_lt_pi2 : α < Real.pi / 2 := lt_of_le_of_lt hα_le_φ hφ_lt
  -- Find `u > 0` such that `(1 - b) u / (1 + b u^2) = tan α`
  have htan_le : Real.tan α ≤ (1 - b) / (2 * Real.sqrt b) := by
    have htan_φ : Real.tan φ = (1 - b) / (2 * Real.sqrt b) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_arcsin (by linarith) hratio_lt1.le,
        Real.cos_arcsin]
      have h1sub : 1 - ((1 - b) / (1 + b)) ^ 2 = (2 * Real.sqrt b / (1 + b)) ^ 2 := by
        have h1b_ne : 1 + b ≠ 0 := by linarith
        field_simp [h1b_ne]; rw [Real.sq_sqrt hb_pos.le]; ring
      rw [h1sub, Real.sqrt_sq (by positivity)]
      have h1b_ne : 1 + b ≠ 0 := by linarith
      field_simp [h1b_ne]
    rw [← htan_φ]
    exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, hα_lt_pi2⟩ ⟨by linarith, hφ_lt⟩ hα_le_φ
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt_pi2
  let tα := Real.tan α
  let disc : ℝ := (1 - b) ^ 2 - 4 * b * tα ^ 2
  have hdisc_nn : 0 ≤ disc := by
    dsimp [disc, tα]
    have hsq := pow_le_pow_left₀ htan_pos.le htan_le 2
    rw [div_pow, mul_pow, Real.sq_sqrt hb_pos.le] at hsq
    have h4b : 0 < 4 * b := by positivity
    have hsq' : Real.tan α ^ 2 ≤ (1 - b) ^ 2 / (4 * b) := by
      have : (2 : ℝ) ^ 2 = 4 := by norm_num
      rwa [this] at hsq
    have := (le_div_iff₀ h4b).mp hsq'
    linarith
  let u : ℝ := ((1 - b) + Real.sqrt disc) / (2 * b * tα)
  have hu_pos : 0 < u := div_pos (by linarith [Real.sqrt_nonneg disc]) (by positivity)
  have hu_eq : (1 - b) * u / (1 + b * u ^ 2) = tα := by
    have hquad : b * tα * u ^ 2 - (1 - b) * u + tα = 0 := by
      dsimp only [u]
      have hden : 2 * b * tα ≠ 0 := by positivity
      have htα_ne : tα ≠ 0 := htan_pos.ne'
      field_simp [hden, htα_ne]
      have hdsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_nn
      dsimp only [disc] at hdsq
      linear_combination hdsq
    have hden_pos : 0 < 1 + b * u ^ 2 := by positivity
    rw [div_eq_iff hden_pos.ne']; linarith
  -- Angle `θ₀ = arctan u ∈ (0, π/2)`: `B` turns `e(θ₀) = (cos θ₀, sin θ₀)` to `e(θ₀ - α)` (up to positive scalar `λ`)!
  let θ₀ : ℝ := Real.arctan u
  have hcosθ0_pos : 0 < Real.cos θ₀ := Real.cos_arctan_pos u
  have htanθ0 : Real.tan θ₀ = u := Real.tan_arctan u
  -- Rotation matrix `R(φ)` on `Fin 2`: `R(φ) |0⟩ = (cos φ, sin φ)`, `R(φ) |1⟩ = (-sin φ, cos φ)`
  let rot2 : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ =>
    Matrix.of fun i j =>
      if i = 0 then (if j = 0 then (Real.cos θ : ℂ) else (-(Real.sin θ) : ℂ))
      else (if j = 0 then (Real.sin θ : ℂ) else (Real.cos θ : ℂ))
  have hrot2_uni : ∀ θ : ℝ, (rot2 θ)ᴴ * rot2 θ = 1 := fun θ => by
    have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    ext i j; fin_cases i <;> fin_cases j <;> (
      simp only [rot2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        zero_ne_one, Nat.reduceEqDiff, Complex.star_def, map_neg, Complex.conj_ofReal]
      try linear_combination hsc
      try ring)
  have hrot2_mul : ∀ θ₁ θ₂ : ℝ, rot2 θ₁ * rot2 θ₂ = rot2 (θ₁ + θ₂) := fun θ₁ θ₂ => by
    ext i j; fin_cases i <;> fin_cases j <;> (
      simp only [rot2, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff, Real.cos_add, Real.sin_add]
      push_cast; ring)
  -- Action of `B = diag(1, b)` on `rot2 θ₀ |0⟩ = (cos θ₀, sin θ₀)`:
  -- `B * (cos θ₀, sin θ₀) = r_B • (cos (θ₀ - α), sin (θ₀ - α))`!
  let Ag := amplitudeDampingChannel γ hγ0.le hγ1.le
  let a0 : Fin Ag.numKraus := ⟨0, by dsimp [Ag, amplitudeDampingChannel]; omega⟩
  let a1 : Fin Ag.numKraus := ⟨1, by dsimp [Ag, amplitudeDampingChannel]; omega⟩
  let Bmat : Matrix (Fin 2) (Fin 2) ℂ := Ag.kraus a0
  let rB : ℝ := Real.sqrt (Real.cos θ₀ ^ 2 + b ^ 2 * Real.sin θ₀ ^ 2)
  have hrB_pos : 0 < rB := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hcosθ0_pos, sq_nonneg (b * Real.sin θ₀)])
  have hB_turn : Bmat.mulVec ((rot2 θ₀).mulVec (fun i => if i = 0 then 1 else 0)) =
      (rB : ℂ) • ((rot2 (θ₀ - α)).mulVec (fun i => if i = 0 then 1 else 0)) := by
    -- Check `cos θ₀ = rB * cos (θ₀ - α)` and `b * sin θ₀ = rB * sin (θ₀ - α)`!
    have hsin_cos_pos : 0 < Real.cos θ₀ * Real.cos (θ₀ - α) + b * Real.sin θ₀ * Real.sin (θ₀ - α) := by
      have hsinθ0_pos : 0 < Real.sin θ₀ := by
        have := Real.tan_eq_sin_div_cos θ₀; rw [htanθ0] at this
        have h1 : Real.sin θ₀ = u * Real.cos θ₀ := by field_simp [hcosθ0_pos.ne'] at this; linarith
        rw [h1]; exact mul_pos hu_pos hcosθ0_pos
      have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt_pi2⟩
      have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
      rw [Real.cos_sub, Real.sin_sub]
      have hid : Real.cos θ₀ * (Real.cos θ₀ * Real.cos α + Real.sin θ₀ * Real.sin α) +
          b * Real.sin θ₀ * (Real.sin θ₀ * Real.cos α - Real.cos θ₀ * Real.sin α) =
          (Real.cos θ₀ ^ 2 + b * Real.sin θ₀ ^ 2) * Real.cos α +
          (1 - b) * Real.cos θ₀ * Real.sin θ₀ * Real.sin α := by ring
      rw [hid]
      have ht1 : 0 < (Real.cos θ₀ ^ 2 + b * Real.sin θ₀ ^ 2) * Real.cos α :=
        mul_pos (by positivity) hcosα_pos
      have ht2 : 0 < (1 - b) * Real.cos θ₀ * Real.sin θ₀ * Real.sin α :=
        mul_pos (mul_pos (mul_pos (sub_pos.mpr hb_lt1) hcosθ0_pos) hsinθ0_pos) hsinα_pos
      linarith only [ht1, ht2]
    have hcross0 : Real.cos θ₀ * Real.sin (θ₀ - α) = b * Real.sin θ₀ * Real.cos (θ₀ - α) := by
      have hsinθ0 : Real.sin θ₀ = u * Real.cos θ₀ := by
        have := Real.tan_eq_sin_div_cos θ₀; rw [htanθ0] at this; field_simp [hcosθ0_pos.ne'] at this; linarith
      have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt_pi2⟩
      have hsinα : Real.sin α = tα * Real.cos α := by
        dsimp [tα]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcosα_pos.ne']
      rw [Real.sin_sub, Real.cos_sub, hsinθ0, hsinα]
      have h1 : (1 - b) * u = tα * (1 + b * u ^ 2) := by
        have hden : (0 : ℝ) < 1 + b * u ^ 2 := by positivity
        exact (div_eq_iff hden.ne').mp hu_eq
      linear_combination Real.cos θ₀ ^ 2 * Real.cos α * h1
    have hnorm_sq : (Real.cos θ₀) ^ 2 + (b * Real.sin θ₀) ^ 2 = rB ^ 2 := by
      dsimp [rB]; rw [Real.sq_sqrt (by positivity)]; ring
    have hdot_sq : (Real.cos θ₀ * Real.cos (θ₀ - α) + b * Real.sin θ₀ * Real.sin (θ₀ - α)) ^ 2 = rB ^ 2 := by
      have hid : (Real.cos θ₀ * Real.cos (θ₀ - α) + b * Real.sin θ₀ * Real.sin (θ₀ - α)) ^ 2 +
          (Real.cos θ₀ * Real.sin (θ₀ - α) - b * Real.sin θ₀ * Real.cos (θ₀ - α)) ^ 2 =
          ((Real.cos θ₀) ^ 2 + (b * Real.sin θ₀) ^ 2) * (Real.cos (θ₀ - α) ^ 2 + Real.sin (θ₀ - α) ^ 2) := by ring
      rw [hcross0, sub_self, zero_pow two_ne_zero, add_zero, hnorm_sq, Real.cos_sq_add_sin_sq, mul_one] at hid
      exact hid
    have hdot_eq : Real.cos θ₀ * Real.cos (θ₀ - α) + b * Real.sin θ₀ * Real.sin (θ₀ - α) = rB := by
      nlinarith [hrB_pos, hsin_cos_pos]
    have hcos_eq : Real.cos θ₀ = rB * Real.cos (θ₀ - α) := by
      have hid : Real.cos θ₀ * (Real.cos (θ₀ - α) ^ 2 + Real.sin (θ₀ - α) ^ 2) =
          (Real.cos θ₀ * Real.cos (θ₀ - α) + b * Real.sin θ₀ * Real.sin (θ₀ - α)) * Real.cos (θ₀ - α) +
          (Real.cos θ₀ * Real.sin (θ₀ - α) - b * Real.sin θ₀ * Real.cos (θ₀ - α)) * Real.sin (θ₀ - α) := by ring
      rw [Real.cos_sq_add_sin_sq, mul_one, hdot_eq, hcross0, sub_self, zero_mul, add_zero] at hid
      exact hid
    have hsin_eq : b * Real.sin θ₀ = rB * Real.sin (θ₀ - α) := by
      have hid : (b * Real.sin θ₀) * (Real.cos (θ₀ - α) ^ 2 + Real.sin (θ₀ - α) ^ 2) =
          (Real.cos θ₀ * Real.cos (θ₀ - α) + b * Real.sin θ₀ * Real.sin (θ₀ - α)) * Real.sin (θ₀ - α) -
          (Real.cos θ₀ * Real.sin (θ₀ - α) - b * Real.sin θ₀ * Real.cos (θ₀ - α)) * Real.cos (θ₀ - α) := by ring
      rw [Real.cos_sq_add_sin_sq, mul_one, hdot_eq, hcross0, sub_self, zero_mul, sub_zero] at hid
      exact hid
    ext i; fin_cases i
    · simp only [Bmat, Ag, amplitudeDampingChannel, a0, rot2, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff, zero_mul, mul_zero,
        add_zero, zero_add, one_mul, mul_one]
      rw [← Complex.ofReal_mul]; congr 1
    · simp only [Bmat, Ag, amplitudeDampingChannel, a0, rot2, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff, zero_mul, mul_zero,
        add_zero, zero_add, mul_one]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hsin_eq]
  -- Build the `m`-query strategy using the repetition code `Vrep : Fin (2 * 2) × Fin 2 → ℂ`
  -- `Vrep |0⟩ = |00⟩`, `Vrep |1⟩ = |11⟩`!
  let Vrep : Matrix (Fin (2 * 2)) (Fin 2) ℂ := Matrix.of fun x c =>
    let px := finProdFinEquiv.symm x
    if px.1 = c ∧ px.2 = c then 1 else 0
  have hVrep_apply : ∀ (r a c : Fin 2), Vrep (finProdFinEquiv (r, a)) c = if r = c ∧ a = c then 1 else 0 := fun r a c => by
    simp only [Vrep, Matrix.of_apply, Equiv.symm_apply_apply]
  have hVrep_iso : Vrepᴴ * Vrep = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [hVrep_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  have hVrep_B : Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Bmat * Vrep = Bmat := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, hVrep_apply, kronMat_finProd']
    fin_cases i <;> fin_cases j <;> simp [Bmat, Ag, amplitudeDampingChannel, a0, Fin.sum_univ_two]
  have hVrep_J : Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (Ag.kraus a1) * Vrep = 0 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, hVrep_apply, kronMat_finProd']
    fin_cases i <;> fin_cases j <;> simp [Ag, amplitudeDampingChannel, a1, Fin.sum_univ_two]
  -- Inductive `k`-query construction with frame rotation `R(θ₀)` at step 0, `R(α)` at each subsequent step:
  -- Under `id_2`: state is `J *ᵥ (rot2 (θ₀ + (k - 1) α) |0⟩)`.
  -- Under `A_γ` with `ω`: `Jᴴ *ᵥ (evalString A_γ ω)` is `0` if `∃ j, ω j = 1`, else `rB^k • rot2 (θ₀ - α) |0⟩`!
  -- Wait: if step 0 applies `rot2 θ₀`, and each subsequent step applies `rot2 α`, then:
  -- - After query 1 under `B`: `rB • rot2 (θ₀ - α) |0⟩`.
  -- - Before query 2, apply `rot2 α`: becomes `rB • rot2 θ₀ |0⟩`!!
  -- - After query 2 under `B`: `rB^2 • rot2 (θ₀ - α) |0⟩`!!
  -- - After `m` queries under `B`: `rB^m • rot2 (θ₀ - α) |0⟩`!
  -- - Meanwhile under `id_2`: after step 0 it's `rot2 θ₀ |0⟩`, after `m - 1` steps of `rot2 α` it's `rot2 (θ₀ + (m - 1) α) |0⟩`!
  -- - Angle between `θ₀ + (m - 1) α` and `θ₀ - α` is `m * α = π / 2` — EXACTLY ORTHOGONAL!!
  have hind : ∀ k : ℕ, 1 ≤ k →
      ∃ (dOut : ℕ) (P : PurifiedAdaptive 2 k dOut) (J : Matrix (Fin dOut) (Fin 2) ℂ),
        Jᴴ * J = 1 ∧
        P.evalOp 1 = J.mulVec ((rot2 (θ₀ + ((k - 1 : ℕ) : ℝ) * α)).mulVec (fun i => if i = 0 then 1 else 0)) ∧
        ∀ ω : Fin k → Fin 2,
          Jᴴ.mulVec (P.evalString (amplitudeDampingChannel γ hγ0.le hγ1.le).kraus ω) =
          if ∀ j : Fin k, ω j = 0 then ((rB ^ k : ℝ) : ℂ) • ((rot2 (θ₀ - α)).mulVec (fun i => if i = 0 then 1 else 0))
          else 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        let e0 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
        have he0 : vecNormSq e0 = 1 := by simp [vecNormSq, e0, Fin.sum_univ_two]
        let W0 : Matrix (Fin (2 * 2)) (Fin 2) ℂ := Vrep * rot2 θ₀
        have hW0 : W0ᴴ * W0 = 1 := by
          dsimp [W0]; rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vrepᴴ, hVrep_iso,
            Matrix.one_mul, hrot2_uni]
        refine ⟨2 * 2, PurifiedAdaptive.step (PurifiedAdaptive.base 2 (by norm_num) e0 he0) 2 (by norm_num) W0 hW0,
          Vrep, hVrep_iso, ?_, ?_⟩
        · simp only [PurifiedAdaptive.evalOp, kronMat_one, Matrix.one_mulVec, W0,
            Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
          rw [← Matrix.mulVec_mulVec]
        · intro ω
          change Vrepᴴ.mulVec ((kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (Ag.kraus ⟨(ω 0).1, by dsimp [Ag, amplitudeDampingChannel]; omega⟩)).mulVec
            (W0.mulVec e0)) = _
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          by_cases h0 : ω 0 = 0
          · have hall : ∀ j : Fin 1, ω j = 0 := fun j => by rw [Subsingleton.elim j 0]; exact h0
            have ha0 : (⟨(ω 0).1, by dsimp [Ag, amplitudeDampingChannel]; omega⟩ : Fin Ag.numKraus) = a0 :=
              Fin.ext (by simp [h0, a0])
            rw [if_pos hall, ha0]
            change ((Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Bmat) * (Vrep * rot2 θ₀)).mulVec e0 = _
            rw [← Matrix.mul_assoc, hVrep_B, ← Matrix.mulVec_mulVec, pow_one]
            exact hB_turn
          · have hnot : ¬ ∀ j : Fin 1, ω j = 0 := fun h => h0 (h 0)
            have h1 : (ω 0).1 = 1 := by have hlt := (ω 0).2; have hne : (ω 0).1 ≠ 0 := fun h => h0 (Fin.ext h); omega
            have ha1 : (⟨(ω 0).1, by dsimp [Ag, amplitudeDampingChannel]; omega⟩ : Fin Ag.numKraus) = a1 :=
              Fin.ext (by simp [h1, a1])
            rw [if_neg hnot, ha1]
            change ((Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (Ag.kraus a1)) * (Vrep * rot2 θ₀)).mulVec e0 = _
            rw [← Matrix.mul_assoc, hVrep_J, Matrix.zero_mul, Matrix.zero_mulVec]
      · obtain ⟨dPrev, Pprev, Jprev, hJprev, hOp_prev, hStr_prev⟩ := ih (by omega)
        let Pproj : Matrix (Fin dPrev) (Fin dPrev) ℂ := Jprev * Jprevᴴ
        have hP_herm : Pprojᴴ = Pproj := by simp [Pproj, Matrix.conjTranspose_mul]
        have hP_idem : Pproj * Pproj = Pproj := by
          dsimp [Pproj]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jprevᴴ, hJprev, Matrix.one_mul]
        let dR := 2 + dPrev
        let eSplit : Fin 2 ⊕ Fin dPrev ≃ Fin dR := finSumFinEquiv
        have heSplit_inl : ∀ r : Fin 2, (eSplit (Sum.inl r)).1 = r.1 := fun r => by
          change (finSumFinEquiv (Sum.inl r)).1 = r.1
          rw [finSumFinEquiv_apply_left]; rfl
        have heSplit_inr : ∀ r : Fin dPrev, (eSplit (Sum.inr r)).1 = 2 + r.1 := fun r => by
          change (finSumFinEquiv (Sum.inr r)).1 = 2 + r.1
          rw [finSumFinEquiv_apply_right]; rfl
        let W : Matrix (Fin (dR * 2)) (Fin dPrev) ℂ := Matrix.of fun x j =>
          let px := finProdFinEquiv.symm x
          if hlt : px.1.1 < 2 then
            (Vrep * rot2 α * Jprevᴴ) (finProdFinEquiv (⟨px.1.1, hlt⟩, px.2)) j
          else if px.2 = 0 then
            (1 - Pproj) ⟨px.1.1 - 2, by dsimp [dR] at px; omega⟩ j
          else 0
        have hW_iso : Wᴴ * W = 1 := by
          ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
          have hlive : ∑ r : Fin 2, ∑ a : Fin 2,
              star (W (finProdFinEquiv (eSplit (Sum.inl r), a)) i) *
                W (finProdFinEquiv (eSplit (Sum.inl r), a)) j = Pproj i j := by
            have hterm : ∀ (r : Fin 2) (a : Fin 2),
                star (W (finProdFinEquiv (eSplit (Sum.inl r), a)) i) *
                  W (finProdFinEquiv (eSplit (Sum.inl r), a)) j =
                star ((Vrep * rot2 α * Jprevᴴ) (finProdFinEquiv (r, a)) i) *
                  (Vrep * rot2 α * Jprevᴴ) (finProdFinEquiv (r, a)) j := fun r a => by
              have hlt : (eSplit (Sum.inl r)).1 < 2 := by rw [heSplit_inl]; exact r.2
              have hfin : (⟨(eSplit (Sum.inl r)).1, hlt⟩ : Fin 2) = r := Fin.ext (heSplit_inl r)
              simp only [W, Matrix.of_apply, Equiv.symm_apply_apply, hlt, ↓reduceDIte, hfin]
            simp_rw [hterm]
            trans (∑ p : Fin 2 × Fin 2, star ((Vrep * rot2 α * Jprevᴴ) (finProdFinEquiv p) i) *
                (Vrep * rot2 α * Jprevᴴ) (finProdFinEquiv p) j)
            · exact (Fintype.sum_prod_type (fun p : Fin 2 × Fin 2 =>
                star ((Vrep * rot2 α * Jprevᴴ) (finProdFinEquiv p) i) *
                  (Vrep * rot2 α * Jprevᴴ) (finProdFinEquiv p) j)).symm
            · rw [Equiv.sum_comp finProdFinEquiv (fun x =>
                star ((Vrep * rot2 α * Jprevᴴ) x i) * (Vrep * rot2 α * Jprevᴴ) x j)]
              have hmul : (Vrep * rot2 α * Jprevᴴ)ᴴ * (Vrep * rot2 α * Jprevᴴ) = Pproj := by
                rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc Vrep, ← Matrix.mul_assoc Vrepᴴ Vrep,
                  hVrep_iso, Matrix.one_mul, ← Matrix.mul_assoc (rot2 α)ᴴ (rot2 α), hrot2_uni, Matrix.one_mul]
              simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hmul i) j
          have hgarb : ∑ r : Fin dPrev, ∑ a : Fin 2,
              star (W (finProdFinEquiv (eSplit (Sum.inr r), a)) i) *
                W (finProdFinEquiv (eSplit (Sum.inr r), a)) j = (1 - Pproj) i j := by
            have hterm : ∀ r : Fin dPrev,
                ∑ a : Fin 2,
                  star (W (finProdFinEquiv (eSplit (Sum.inr r), a)) i) *
                    W (finProdFinEquiv (eSplit (Sum.inr r), a)) j =
                star ((1 - Pproj) r i) * (1 - Pproj) r j := fun r => by
              have hnot : ¬ ((eSplit (Sum.inr r)).1 < 2) := by rw [heSplit_inr]; omega
              have hsub : (⟨(eSplit (Sum.inr r)).1 - 2, by have := (eSplit (Sum.inr r)).2; dsimp [dR] at this; omega⟩ : Fin dPrev) = r := by
                apply Fin.ext; simp only [Fin.val_mk, heSplit_inr]; omega
              rw [Finset.sum_eq_single (0 : Fin 2)]
              · simp only [W, Matrix.of_apply, Equiv.symm_apply_apply, hnot, ↓reduceDIte, ↓reduceIte, hsub]
              · intro a _ ha
                simp only [W, Matrix.of_apply, Equiv.symm_apply_apply, hnot, ↓reduceDIte, if_neg ha, star_zero, zero_mul]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            simp_rw [hterm]
            have hmul : (1 - Pproj)ᴴ * (1 - Pproj) = 1 - Pproj := by
              rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_idem]
              abel
            simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hmul i) j
          rw [hlive, hgarb]; simp [Matrix.sub_apply, Matrix.one_apply]
        let Jnext : Matrix (Fin (dR * 2)) (Fin 2) ℂ := Matrix.of fun x c =>
          let px := finProdFinEquiv.symm x
          if hlt : px.1.1 < 2 then Vrep (finProdFinEquiv (⟨px.1.1, hlt⟩, px.2)) c else 0
        have hJnext_iso : Jnextᴴ * Jnext = 1 := by
          ext b₁ b₂; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
          have h0 : ∑ r : Fin dPrev, ∑ a : Fin 2,
              star (Jnext (finProdFinEquiv (eSplit (Sum.inr r), a)) b₁) *
                Jnext (finProdFinEquiv (eSplit (Sum.inr r), a)) b₂ = 0 := by
            apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro a _
            have hnot : ¬ ((eSplit (Sum.inr r)).1 < 2) := by rw [heSplit_inr]; omega
            simp only [Jnext, Matrix.of_apply, Equiv.symm_apply_apply, hnot, ↓reduceDIte, star_zero, zero_mul]
          rw [h0, add_zero]
          have h1 : ∑ r : Fin 2, ∑ a : Fin 2,
              star (Jnext (finProdFinEquiv (eSplit (Sum.inl r), a)) b₁) *
                Jnext (finProdFinEquiv (eSplit (Sum.inl r), a)) b₂ = (Vrepᴴ * Vrep) b₁ b₂ := by
            have hterm : ∀ (r : Fin 2) (a : Fin 2),
                star (Jnext (finProdFinEquiv (eSplit (Sum.inl r), a)) b₁) *
                  Jnext (finProdFinEquiv (eSplit (Sum.inl r), a)) b₂ =
                star (Vrep (finProdFinEquiv (r, a)) b₁) * Vrep (finProdFinEquiv (r, a)) b₂ := fun r a => by
              have hlt : (eSplit (Sum.inl r)).1 < 2 := by rw [heSplit_inl]; exact r.2
              have hfin : (⟨(eSplit (Sum.inl r)).1, hlt⟩ : Fin 2) = r := Fin.ext (heSplit_inl r)
              simp only [Jnext, Matrix.of_apply, Equiv.symm_apply_apply, hlt, ↓reduceDIte, hfin]
            simp_rw [hterm]
            trans (∑ p : Fin 2 × Fin 2, star (Vrep (finProdFinEquiv p) b₁) * Vrep (finProdFinEquiv p) b₂)
            · exact (Fintype.sum_prod_type (fun p : Fin 2 × Fin 2 =>
                star (Vrep (finProdFinEquiv p) b₁) * Vrep (finProdFinEquiv p) b₂)).symm
            · rw [Equiv.sum_comp finProdFinEquiv (fun x => star (Vrep x b₁) * Vrep x b₂)]
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [h1, hVrep_iso, Matrix.one_apply]
        have haction : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
            Jnextᴴ * kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) A * W =
            (Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) A * Vrep) * rot2 α * Jprevᴴ := by
          intro A; ext c j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
          have hgarb0 : ∑ r : Fin dPrev, ∑ a₂ : Fin 2,
              (∑ y : Fin (dR * 2), star (Jnext y c) * kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) A y (finProdFinEquiv (eSplit (Sum.inr r), a₂))) *
                W (finProdFinEquiv (eSplit (Sum.inr r), a₂)) j = 0 := by
            apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro a₂ _
            have hinner0 : ∑ y : Fin (dR * 2), star (Jnext y c) *
                kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) A y (finProdFinEquiv (eSplit (Sum.inr r), a₂)) = 0 := by
              rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single (eSplit (Sum.inr r))]
              · apply Finset.sum_eq_zero; intro a₁ _
                have hnot : ¬ ((eSplit (Sum.inr r)).1 < 2) := by rw [heSplit_inr]; omega
                simp only [Jnext, Matrix.of_apply, Equiv.symm_apply_apply, hnot, ↓reduceDIte, star_zero, zero_mul]
              · intro r' _ hr'; apply Finset.sum_eq_zero; intro a₁ _
                rw [kronMat_finProd', Matrix.one_apply_ne hr', zero_mul, mul_zero]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            rw [hinner0, zero_mul]
          rw [hgarb0, add_zero]
          have hlive_eq : ∑ r : Fin 2, ∑ a₂ : Fin 2,
              (∑ y : Fin (dR * 2), star (Jnext y c) * kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) A y (finProdFinEquiv (eSplit (Sum.inl r), a₂))) *
                W (finProdFinEquiv (eSplit (Sum.inl r), a₂)) j =
              ((Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) A) * (Vrep * rot2 α * Jprevᴴ)) c j := by
            have hinner_eq : ∀ (r : Fin 2) (a₂ : Fin 2),
                (∑ y : Fin (dR * 2), star (Jnext y c) * kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) A y (finProdFinEquiv (eSplit (Sum.inl r), a₂))) =
                (Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) A) c (finProdFinEquiv (r, a₂)) := fun r a₂ => by
              have hlt : (eSplit (Sum.inl r)).1 < 2 := by rw [heSplit_inl]; exact r.2
              have hfin : (⟨(eSplit (Sum.inl r)).1, hlt⟩ : Fin 2) = r := Fin.ext (heSplit_inl r)
              have hrhs : (Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) A) c (finProdFinEquiv (r, a₂)) =
                  ∑ a₁ : Fin 2, star (Vrep (finProdFinEquiv (r, a₁)) c) * A a₁ a₂ := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
                rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r]
                · refine Finset.sum_congr rfl fun a₁ _ => by rw [kronMat_finProd', Matrix.one_apply_eq, one_mul]
                · intro r' _ hr'; apply Finset.sum_eq_zero; intro a₁ _
                  rw [kronMat_finProd', Matrix.one_apply_ne hr', zero_mul, mul_zero]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              rw [hrhs, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single (eSplit (Sum.inl r))]
              · refine Finset.sum_congr rfl fun a₁ _ => ?_
                rw [kronMat_finProd', Matrix.one_apply_eq, one_mul]
                simp only [Jnext, Matrix.of_apply, Equiv.symm_apply_apply, hlt, ↓reduceDIte, hfin]
              · intro r' _ hr'; apply Finset.sum_eq_zero; intro a₁ _
                rw [kronMat_finProd', Matrix.one_apply_ne hr', zero_mul, mul_zero]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            simp_rw [hinner_eq]
            have hW_eq : ∀ (r : Fin 2) (a₂ : Fin 2),
                W (finProdFinEquiv (eSplit (Sum.inl r), a₂)) j = (Vrep * rot2 α * Jprevᴴ) (finProdFinEquiv (r, a₂)) j := fun r a₂ => by
              have hlt : (eSplit (Sum.inl r)).1 < 2 := by rw [heSplit_inl]; exact r.2
              have hfin : (⟨(eSplit (Sum.inl r)).1, hlt⟩ : Fin 2) = r := Fin.ext (heSplit_inl r)
              simp only [W, Matrix.of_apply, Equiv.symm_apply_apply, hlt, ↓reduceDIte, hfin]
            simp_rw [hW_eq]
            trans (∑ p : Fin 2 × Fin 2, (Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) A) c (finProdFinEquiv p) *
                (Vrep * rot2 α * Jprevᴴ) (finProdFinEquiv p) j)
            · exact (Fintype.sum_prod_type (fun p : Fin 2 × Fin 2 =>
                (Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) A) c (finProdFinEquiv p) *
                  (Vrep * rot2 α * Jprevᴴ) (finProdFinEquiv p) j)).symm
            · rw [Equiv.sum_comp finProdFinEquiv (fun x =>
                (Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) A) c x * (Vrep * rot2 α * Jprevᴴ) x j)]; rfl
          have hassoc : (Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) A) * (Vrep * rot2 α * Jprevᴴ) =
              (Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) A * Vrep) * rot2 α * Jprevᴴ := by
            simp only [Matrix.mul_assoc]
          rw [hlive_eq, hassoc]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine ⟨dR * 2, PurifiedAdaptive.step Pprev dR (by dsimp [dR]; omega) W hW_iso, Jnext, hJnext_iso, ?_, ?_⟩
        · change (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) 1).mulVec (W.mulVec (Pprev.evalOp 1)) = _
          rw [kronMat_one, Matrix.one_mulVec, hOp_prev, Matrix.mulVec_mulVec]
          have hWJ : W * Jprev = Jnext * rot2 α := by
            ext y c
            obtain ⟨r', a', rfl⟩ : ∃ r' a', y = finProdFinEquiv (r', a') :=
              ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
            by_cases hlt : r'.1 < 2
            · simp only [Matrix.mul_apply, W, Jnext, Matrix.of_apply, Equiv.symm_apply_apply, hlt, ↓reduceDIte]
              have h1 : (Vrep * rot2 α * Jprevᴴ) * Jprev = Vrep * rot2 α := by
                rw [Matrix.mul_assoc (Vrep * rot2 α), hJprev, Matrix.mul_one]
              exact by simpa [Matrix.mul_apply] using congrFun (congrFun h1 (finProdFinEquiv (⟨r'.1, hlt⟩, a'))) c
            · simp only [Matrix.mul_apply, W, Jnext, Matrix.of_apply, Equiv.symm_apply_apply, hlt, ↓reduceDIte,
                zero_mul, Finset.sum_const_zero]
              by_cases ha0 : a' = 0
              · simp only [ha0, ↓reduceIte]
                have h1 : (1 - Pproj) * Jprev = 0 := by
                  dsimp [Pproj]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hJprev, Matrix.mul_one, sub_self]
                simpa only [Matrix.mul_apply, Matrix.zero_apply] using congrFun (congrFun h1 ⟨r'.1 - 2, by dsimp [dR] at r'; omega⟩) c
              · simp [ha0]
          rw [hWJ, ← Matrix.mulVec_mulVec (M := Jnext), Matrix.mulVec_mulVec (M := rot2 α), hrot2_mul]
          have hcast : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
            have : k + 1 - 1 = (k - 1) + 1 := by omega
            rw [this, Nat.cast_add, Nat.cast_one]
          rw [show α + (θ₀ + ((k - 1 : ℕ) : ℝ) * α) = θ₀ + ((k + 1 - 1 : ℕ) : ℝ) * α by rw [hcast]; ring]
        · intro ω
          change Jnextᴴ.mulVec ((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ)
            ((amplitudeDampingChannel γ hγ0.le hγ1.le).kraus (ω (Fin.last k)))).mulVec
            (W.mulVec (Pprev.evalString (amplitudeDampingChannel γ hγ0.le hγ1.le).kraus (fun j => ω j.castSucc)))) = _
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            haction ((amplitudeDampingChannel γ hγ0.le hγ1.le).kraus (ω (Fin.last k))),
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            hStr_prev (fun j => ω j.castSucc)]
          by_cases hall : ∀ j : Fin (k + 1), ω j = 0
          · have hall_prev : ∀ j : Fin k, ω j.castSucc = 0 := fun j => hall j.castSucc
            have hlast : ω (Fin.last k) = 0 := hall (Fin.last k)
            rw [if_pos hall, if_pos hall_prev, hlast]
            change (Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Bmat * Vrep).mulVec _ = _
            rw [hVrep_B, Matrix.mulVec_smul, Matrix.mulVec_smul,
              Matrix.mulVec_mulVec (M := rot2 α), hrot2_mul,
              show α + (θ₀ - α) = θ₀ by ring, hB_turn, smul_smul,
              ← Complex.ofReal_mul, pow_succ]
          · rw [if_neg hall]
            by_cases hall_prev : ∀ j : Fin k, ω j.castSucc = 0
            · have hlast1 : ω (Fin.last k) = 1 := by
                have hne : ω (Fin.last k) ≠ 0 := by
                  intro h0; apply hall; intro j
                  refine Fin.lastCases h0 (fun j' => hall_prev j') j
                exact Fin.ext (by have hlt := (ω (Fin.last k)).2; have hne' : (ω (Fin.last k)).1 ≠ 0 := fun h => hne (Fin.ext h); omega)
              rw [hlast1]
              change (Vrepᴴ * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (Ag.kraus a1) * Vrep).mulVec _ = _
              rw [hVrep_J, Matrix.zero_mulVec]
            · rw [if_neg hall_prev, Matrix.mulVec_zero, Matrix.mulVec_zero]
  obtain ⟨dOut, P, J, hJ, hOp, hStr⟩ := hind m hm_pos
  refine ⟨dOut, P, ?_⟩
  unfold purifiedOverlap
  apply Finset.sum_eq_zero; intro ω _
  rw [hOp, vecInner_mulVec_left, hStr ω]
  split_ifs
  · rw [vecInner_smul_right]
    have horth : vecInner ((rot2 (θ₀ + ((m - 1 : ℕ) : ℝ) * α)).mulVec (fun i => if i = 0 then 1 else 0))
        ((rot2 (θ₀ - α)).mulVec (fun i => if i = 0 then 1 else 0)) = 0 := by
      simp only [vecInner, rot2, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Nat.reduceEqDiff, mul_one, mul_zero, add_zero,
        Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Real.cos_sub]
      have hdiff : θ₀ + ((m - 1 : ℕ) : ℝ) * α - (θ₀ - α) = Real.pi / 2 := by
        have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          have : m - 1 + 1 = m := by omega
          exact_mod_cast this
        dsimp only [α]
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        calc θ₀ + ((m - 1 : ℕ) : ℝ) * (Real.pi / (2 * (m : ℝ))) - (θ₀ - Real.pi / (2 * (m : ℝ)))
            = (((m - 1 : ℕ) : ℝ) + 1) * (Real.pi / (2 * (m : ℝ))) := by ring
          _ = (m : ℝ) * (Real.pi / (2 * (m : ℝ))) := by rw [hm1]
          _ = Real.pi / 2 := by field_simp [hm_ne]
      rw [hdiff, Real.cos_pi_div_two, Complex.ofReal_zero]
    rw [horth, mul_zero, norm_zero, zero_pow two_ne_zero]
  · simp [vecInner]

set_option maxHeartbeats 800000 in
/-- Part 1 of Theorem 5: exact zero-noise `m`-query optimality at `p = 0`. -/
private lemma theorem5_zeroNoise (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let b := Real.sqrt (1 - γ)
    let φ := Real.arcsin ((1 - b) / (1 + b))
    let m := Nat.ceil (Real.pi / (2 * φ))
    let Ag := amplitudeDampingChannel γ hγ0.le hγ1.le
    adaptiveError Ag (idChannel 2) m = 0 ∧
    ∀ n : ℕ, n < m → 0 < adaptiveError Ag (idChannel 2) n := by
  intro b φ m Ag
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_lt1 : b < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hb2 : b ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have hratio_pos : 0 < (1 - b) / (1 + b) := div_pos (by linarith) (by linarith)
  have hratio_lt1 : (1 - b) / (1 + b) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hφ_pos : 0 < φ := Real.arcsin_pos.mpr hratio_pos
  have hφ_lt : φ < Real.pi / 2 := by
    rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin (by linarith) hratio_lt1 le_rfl
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : Real.pi / (2 * φ) ≤ 0 := by exact_mod_cast (Nat.ceil_eq_zero.mp h0)
    have hpos : 0 < Real.pi / (2 * φ) := div_pos Real.pi_pos (by positivity)
    linarith)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Extract zero-noise `m`-query protocol `P_m`
  obtain ⟨dOut_m, Pm, hPm_zero⟩ := exists_zeroNoise_mQuery_protocol γ hγ0 hγ1
  -- (1) Zero-noise `m`-query achievability
  have hzero_ach : adaptiveError Ag (idChannel 2) m = 0 := by
    have hbdd : BddBelow {r : ℝ | ∃ (dO : ℕ) (S : AdaptiveStrategy 2 2 m dO), r = helstromError (S.output Ag) (S.output (idChannel 2))} :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact helstromError_nonneg _ _⟩
    have hle : adaptiveError Ag (idChannel 2) m ≤ (1 / 2 : ℝ) * adaptiveOverlapInf Ag m :=
      (adaptiveError_bounds_adaptiveOverlapInf (by norm_num : 0 < 2) Ag m).2
    have hov0 : adaptiveOverlapInf Ag m ≤ 0 := by
      have hbdd_P : BddBelow { v : ℝ | ∃ (dO : ℕ) (P : PurifiedAdaptive 2 m dO), v = purifiedOverlap Ag P } :=
        ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
      exact hPm_zero ▸ csInf_le hbdd_P ⟨dOut_m, Pm, rfl⟩
    have hnn : 0 ≤ adaptiveError Ag (idChannel 2) m := Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ helstromError_nonneg _ _
    linarith
  -- (2) Zero-noise `m`-query optimality (`∀ n < m, 0 < adaptiveError Ag (idChannel 2) n`)
  have hzero_opt : ∀ n : ℕ, n < m → 0 < adaptiveError Ag (idChannel 2) n := by
    intro n hn
    have hnφ_lt : (n : ℝ) * φ < Real.pi / 2 := by
      have hlt : (n : ℝ) < Real.pi / (2 * φ) := by
        by_contra hge; push Not at hge
        have : m ≤ n := Nat.ceil_le.mpr hge
        omega
      have := (lt_div_iff₀ (by positivity : 0 < 2 * φ)).mp hlt
      linarith
    have hcos_pos : 0 < Real.cos ((n : ℝ) * φ) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hφ_pos], hnφ_lt⟩
    -- Projective angle bound: for any `k`-query `P`, `arccos (‖⟨v_id, u_0⟩‖ / ‖u_0‖) ≤ k * φ` and `‖u_0‖ ≥ b^k`
    let Bmat : Matrix (Fin 2) (Fin 2) ℂ := Ag.kraus ⟨0, by dsimp [Ag, amplitudeDampingChannel]; omega⟩
    have hB_angle : ∀ (dR : ℕ) (ψ : Fin (dR * 2) → ℂ), vecNormSq ψ = 1 →
        let ψ' := (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) Bmat).mulVec ψ
        b ^ 2 ≤ vecNormSq ψ' ∧
        Real.arccos (‖vecInner ψ ψ'‖ / Real.sqrt (vecNormSq ψ')) ≤ φ := by
      intro dR ψ hψ ψ'
      let s0 : ℝ := ∑ r : Fin dR, ‖ψ (finProdFinEquiv (r, 0))‖ ^ 2
      let s1 : ℝ := ∑ r : Fin dR, ‖ψ (finProdFinEquiv (r, 1))‖ ^ 2
      have hs0_nn : 0 ≤ s0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hs1_nn : 0 ≤ s1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hs_sum : s0 + s1 = 1 := by
        have h1 : vecNormSq ψ = s0 + s1 := by
          unfold vecNormSq; rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          simp_rw [Fin.sum_univ_two]; rw [Finset.sum_add_distrib]
        linarith
      have hψ'_entry : ∀ (r : Fin dR) (a : Fin 2),
          ψ' (finProdFinEquiv (r, a)) = (if a = 0 then (1 : ℂ) else (b : ℂ)) * ψ (finProdFinEquiv (r, a)) := fun r a => by
        dsimp only [ψ', Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single a]
          · rw [kronMat_finProd', Matrix.one_apply_eq, one_mul]; simp [Bmat, Ag, amplitudeDampingChannel]; dsimp only [b]
          · intro a' _ ha'; rw [kronMat_finProd', Matrix.one_apply_eq, one_mul]
            simp [Bmat, Ag, amplitudeDampingChannel, Matrix.diagonal_apply, Ne.symm ha']
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
          rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hnorm_ψ' : vecNormSq ψ' = s0 + b ^ 2 * s1 := by
        unfold vecNormSq; rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, hψ'_entry, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          one_mul, norm_mul, norm_one, one_pow, mul_pow, Complex.norm_real, Real.norm_of_nonneg hb_pos.le,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      have hinner_ψ' : vecInner ψ ψ' = ((s0 + b * s1 : ℝ) : ℂ) := by
        unfold vecInner; rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, hψ'_entry, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          one_mul, Finset.sum_add_distrib]
        have hsq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h1 : ∑ r : Fin dR, star (ψ (finProdFinEquiv (r, 0))) * ψ (finProdFinEquiv (r, 0)) = (s0 : ℂ) := by
          simp_rw [hsq, ← Complex.ofReal_sum]; rfl
        have h2 : ∑ r : Fin dR, star (ψ (finProdFinEquiv (r, 1))) * ((b : ℂ) * ψ (finProdFinEquiv (r, 1))) = (b : ℂ) * (s1 : ℂ) := by
          have hrew : ∀ r : Fin dR, star (ψ (finProdFinEquiv (r, 1))) * ((b : ℂ) * ψ (finProdFinEquiv (r, 1))) =
              (b : ℂ) * ((‖ψ (finProdFinEquiv (r, 1))‖ ^ 2 : ℝ) : ℂ) := fun r => by rw [← hsq]; ring
          simp_rw [hrew, ← Finset.mul_sum, ← Complex.ofReal_sum]; rfl
        rw [h1, h2]; push_cast; ring
      have hb2_le : b ^ 2 ≤ vecNormSq ψ' := by rw [hnorm_ψ']; nlinarith [sq_nonneg b]
      refine ⟨hb2_le, ?_⟩
      -- Show `cos φ = 2 √b / (1 + b) ≤ (s0 + b s1) / √(s0 + b² s1)`, hence `arccos (...) ≤ φ`!
      have hcosφ : Real.cos φ = 2 * Real.sqrt b / (1 + b) := by
        dsimp [φ]; rw [Real.cos_arcsin]
        have h1 : 1 - ((1 - b) / (1 + b)) ^ 2 = (2 * Real.sqrt b / (1 + b)) ^ 2 := by
          have hne : 1 + b ≠ 0 := by linarith
          field_simp [hne]; rw [Real.sq_sqrt hb_pos.le]; ring
        rw [h1, Real.sqrt_sq (by positivity)]
      have hge_cos : Real.cos φ ≤ ‖vecInner ψ ψ'‖ / Real.sqrt (vecNormSq ψ') := by
        rw [hcosφ, hinner_ψ', hnorm_ψ', Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith [hb2_le, hnorm_ψ']))]
        have hsq : (2 * Real.sqrt b * Real.sqrt (s0 + b ^ 2 * s1)) ^ 2 ≤ ((s0 + b * s1) * (1 + b)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hb_pos.le, Real.sq_sqrt (by positivity)]
          -- Algebra: `((s0 + b s1)(1 + b))^2 - 4 b (s0 + b^2 s1) (s0 + s1) = (1 - b)^2 (s0 - b s1)^2 ≥ 0`!
          have hid : ((s0 + b * s1) * (1 + b)) ^ 2 - 4 * b * (s0 + b ^ 2 * s1) * (s0 + s1) =
              (1 - b) ^ 2 * (s0 - b * s1) ^ 2 := by ring
          rw [hs_sum, mul_one] at hid
          nlinarith [sq_nonneg ((1 - b) * (s0 - b * s1))]
        exact le_of_sq_le_sq hsq (by positivity)
      have hle_1 : ‖vecInner ψ ψ'‖ / Real.sqrt (vecNormSq ψ') ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]
        have hcs := vecInner_cauchy_schwarz ψ ψ'
        rw [hψ, one_mul] at hcs
        exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by linarith)]; exact hcs) (Real.sqrt_nonneg _)
      calc Real.arccos (‖vecInner ψ ψ'‖ / Real.sqrt (vecNormSq ψ'))
          ≤ Real.arccos (Real.cos φ) := Real.arccos_le_arccos hge_cos
        _ = φ := Real.arccos_cos hφ_pos.le (by linarith)
    -- Triangle inequality for projective angle `d(u, v) = arccos ‖⟨u, v⟩‖` on unit vectors
    have hproj_tri : ∀ {d : ℕ} (u v w : Fin d → ℂ), vecNormSq u = 1 → vecNormSq v = 1 → vecNormSq w = 1 →
        Real.arccos ‖vecInner u w‖ ≤ Real.arccos ‖vecInner u v‖ + Real.arccos ‖vecInner v w‖ := by
      intro d u v w hu hv hw
      have hcs1 : ‖vecInner u v‖ ≤ 1 := by
        have := vecInner_cauchy_schwarz u v; rw [hu, hv, mul_one] at this; nlinarith [norm_nonneg (vecInner u v)]
      have hcs2 : ‖vecInner v w‖ ≤ 1 := by
        have := vecInner_cauchy_schwarz v w; rw [hv, hw, mul_one] at this; nlinarith [norm_nonneg (vecInner v w)]
      have hcs3 : ‖vecInner u w‖ ≤ 1 := by
        have := vecInner_cauchy_schwarz u w; rw [hu, hw, mul_one] at this; nlinarith [norm_nonneg (vecInner u w)]
      -- Decompose `u = α v + u_⊥` and `w = β v + w_⊥` with `⟨v, u_⊥⟩ = ⟨v, w_⊥⟩ = 0`
      let α := vecInner v u; let β := vecInner v w
      let u_perp : Fin d → ℂ := fun i => u i - α * v i
      let w_perp : Fin d → ℂ := fun i => w i - β * v i
      have hu_perp_n : vecNormSq u_perp = 1 - ‖vecInner u v‖ ^ 2 := by
        have h : (vecNormSq u_perp : ℂ) = 1 - ((‖vecInner u v‖ ^ 2 : ℝ) : ℂ) := by
          have hfun : u_perp = u - α • v := rfl
          rw [hfun, ← vecInner_self, vecInner_sub_left, vecInner_sub_right, vecInner_sub_right,
            vecInner_smul_left, vecInner_smul_right, vecInner_smul_left, vecInner_smul_right,
            vecInner_self, vecInner_self, hu, hv, Complex.ofReal_one, mul_one]
          have h1 : vecInner u v = star α := (vecInner_conj_symm v u).symm
          have hα_n : ‖α‖ = ‖vecInner u v‖ := by rw [h1, norm_star]
          have h2 : α * vecInner u v = ((‖vecInner u v‖ ^ 2 : ℝ) : ℂ) := by
            conv_lhs => rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_n]
          calc (1 : ℂ) - α * vecInner u v - (star α * vecInner v u - star α * α)
              = 1 - α * vecInner u v := by dsimp only [α]; ring
            _ = 1 - ((‖vecInner u v‖ ^ 2 : ℝ) : ℂ) := by rw [h2]
        exact_mod_cast h
      have hw_perp_n : vecNormSq w_perp = 1 - ‖vecInner v w‖ ^ 2 := by
        have h : (vecNormSq w_perp : ℂ) = 1 - ((‖vecInner v w‖ ^ 2 : ℝ) : ℂ) := by
          have hfun : w_perp = w - β • v := rfl
          rw [hfun, ← vecInner_self, vecInner_sub_left, vecInner_sub_right, vecInner_sub_right,
            vecInner_smul_left, vecInner_smul_right, vecInner_smul_left, vecInner_smul_right,
            vecInner_self, vecInner_self, hw, hv, Complex.ofReal_one, mul_one]
          have h1 : vecInner w v = star β := (vecInner_conj_symm v w).symm
          have h2 : star β * β = ((‖vecInner v w‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [h1]; linear_combination -h2
        exact_mod_cast h
      have huw : vecInner u w = star α * β + vecInner u_perp w_perp := by
        have hu_eq : u = α • v + u_perp := by ext i; simp [u_perp]
        have hw_eq : w = β • v + w_perp := by ext i; simp [w_perp]
        have ho1 : vecInner v u_perp = 0 := by
          have hfun : u_perp = u - α • v := rfl
          rw [hfun, vecInner_sub_right, vecInner_smul_right, vecInner_self, hv, Complex.ofReal_one, mul_one, sub_self]
        have ho2 : vecInner v w_perp = 0 := by
          have hfun : w_perp = w - β • v := rfl
          rw [hfun, vecInner_sub_right, vecInner_smul_right, vecInner_self, hv, Complex.ofReal_one, mul_one, sub_self]
        conv_lhs => rw [hu_eq, hw_eq]
        rw [vecInner_add_left, vecInner_add_right, vecInner_add_right, vecInner_smul_left, vecInner_smul_right,
          vecInner_smul_left, vecInner_smul_right, vecInner_self, hv, Complex.ofReal_one, mul_one, ho2,
          ← vecInner_conj_symm v u_perp, ho1, star_zero]; ring
      have hge_cos : ‖vecInner u v‖ * ‖vecInner v w‖ - Real.sqrt (1 - ‖vecInner u v‖ ^ 2) * Real.sqrt (1 - ‖vecInner v w‖ ^ 2) ≤
          ‖vecInner u w‖ := by
        have hperp_le : ‖vecInner u_perp w_perp‖ ≤ Real.sqrt (1 - ‖vecInner u v‖ ^ 2) * Real.sqrt (1 - ‖vecInner v w‖ ^ 2) := by
          have hcs := vecInner_cauchy_schwarz u_perp w_perp
          rw [hu_perp_n, hw_perp_n] at hcs
          exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by nlinarith [hcs1, norm_nonneg (vecInner u v)]),
            Real.sq_sqrt (by nlinarith [hcs2, norm_nonneg (vecInner v w)])]; exact hcs)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have hrev := norm_sub_norm_le (star α * β) (-vecInner u_perp w_perp)
        have hα_norm : ‖α‖ = ‖vecInner u v‖ := by
          dsimp only [α]; rw [← norm_star, vecInner_conj_symm]
        rw [sub_neg_eq_add, ← huw, norm_neg, norm_mul, norm_star, hα_norm] at hrev
        linarith
      by_cases hsum_le : Real.arccos ‖vecInner u v‖ + Real.arccos ‖vecInner v w‖ ≤ Real.pi
      · have hcos_sum : Real.cos (Real.arccos ‖vecInner u v‖ + Real.arccos ‖vecInner v w‖) =
            ‖vecInner u v‖ * ‖vecInner v w‖ - Real.sqrt (1 - ‖vecInner u v‖ ^ 2) * Real.sqrt (1 - ‖vecInner v w‖ ^ 2) := by
          rw [Real.cos_add, Real.cos_arccos (by linarith [norm_nonneg (vecInner u v)]) hcs1,
            Real.cos_arccos (by linarith [norm_nonneg (vecInner v w)]) hcs2,
            Real.sin_arccos, Real.sin_arccos]
        calc Real.arccos ‖vecInner u w‖
            ≤ Real.arccos (Real.cos (Real.arccos ‖vecInner u v‖ + Real.arccos ‖vecInner v w‖)) :=
              Real.arccos_le_arccos (hcos_sum ▸ hge_cos)
          _ = Real.arccos ‖vecInner u v‖ + Real.arccos ‖vecInner v w‖ :=
              Real.arccos_cos (add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)) hsum_le
      · push Not at hsum_le
        exact (Real.arccos_le_pi _).trans hsum_le.le
    -- Induction on `k`: for any `k`-query `P`, `b^(2k) ≤ vecNormSq u_0` and `arccos (‖⟨v_id, u_0⟩‖ / ‖u_0‖) ≤ k * φ`
    let a0 : Fin Ag.numKraus := ⟨0, by dsimp [Ag, amplitudeDampingChannel]; omega⟩
    have hind_ang : ∀ {k dO : ℕ} (P : PurifiedAdaptive 2 k dO),
        let u0 := P.evalString Ag.kraus (fun _ => a0)
        b ^ (2 * k) ≤ vecNormSq u0 ∧
        Real.arccos (‖vecInner (P.evalOp 1) u0‖ / Real.sqrt (vecNormSq u0)) ≤ (k : ℝ) * φ := by
      intro k dO P
      induction P with
      | base dR hdR init hinit =>
        simp only [PurifiedAdaptive.evalString, PurifiedAdaptive.evalOp, mul_zero, pow_zero,
          Nat.cast_zero, zero_mul, vecInner_self, hinit, Real.sqrt_one, div_one, Complex.ofReal_one,
          norm_one, Real.arccos_one]
        exact ⟨le_rfl, le_rfl⟩
      | step prev dR hdR V hV ih =>
        rename_i k dPrev
        let u0_prev := prev.evalString Ag.kraus (fun _ => a0)
        have hpos_prev : 0 < vecNormSq u0_prev := lt_of_lt_of_le (pow_pos hb_pos _) ih.1
        let n_prev := Real.sqrt (vecNormSq u0_prev)
        have hn_prev_pos : 0 < n_prev := Real.sqrt_pos.mpr hpos_prev
        let uhat : Fin dPrev → ℂ := fun i => ((n_prev⁻¹ : ℝ) : ℂ) * u0_prev i
        have huhat : vecNormSq uhat = 1 := by
          unfold vecNormSq; have hterm : ∀ i, ‖uhat i‖ ^ 2 = (vecNormSq u0_prev)⁻¹ * ‖u0_prev i‖ ^ 2 := fun i => by
            simp only [uhat, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn_prev_pos.le),
              inv_pow]; dsimp only [n_prev]; rw [Real.sq_sqrt hpos_prev.le]
          simp_rw [hterm, ← Finset.mul_sum]; exact inv_mul_cancel₀ hpos_prev.ne'
        have hV_norm : ∀ w : Fin dPrev → ℂ, vecNormSq (V.mulVec w) = vecNormSq w := fun w => by
          have h : (vecNormSq (V.mulVec w) : ℂ) = (vecNormSq w : ℂ) := by
            rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
          exact_mod_cast h
        have hV_inner : ∀ w₁ w₂ : Fin dPrev → ℂ, vecInner (V.mulVec w₁) (V.mulVec w₂) = vecInner w₁ w₂ := fun w₁ w₂ => by
          rw [vecInner_mulVec_left, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
        let ψ := V.mulVec uhat
        have hψ : vecNormSq ψ = 1 := by rw [hV_norm, huhat]
        have hstep := hB_angle dR ψ hψ
        let ψ' := (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) Bmat).mulVec ψ
        have hu0_eq : (PurifiedAdaptive.step prev dR hdR V hV).evalString Ag.kraus (fun _ => a0) = (n_prev : ℂ) • ψ' := by
          change (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) Bmat).mulVec (V.mulVec u0_prev) = _
          have hu_sc : u0_prev = (n_prev : ℂ) • uhat := by
            ext i; simp only [Pi.smul_apply, smul_eq_mul, uhat, ← mul_assoc, ← Complex.ofReal_mul,
              mul_inv_cancel₀ hn_prev_pos.ne', Complex.ofReal_one, one_mul]
          rw [hu_sc, Matrix.mulVec_smul, Matrix.mulVec_smul]
        have hnorm_next : vecNormSq ((PurifiedAdaptive.step prev dR hdR V hV).evalString Ag.kraus (fun _ => a0)) =
            vecNormSq u0_prev * vecNormSq ψ' := by
          rw [hu0_eq]; unfold vecNormSq
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg hn_prev_pos.le, ← Finset.mul_sum]
          dsimp only [n_prev]; rw [Real.sq_sqrt hpos_prev.le]; rfl
        have hb_next : b ^ (2 * (k + 1)) ≤ vecNormSq ((PurifiedAdaptive.step prev dR hdR V hV).evalString Ag.kraus (fun _ => a0)) := by
          rw [hnorm_next, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
          exact mul_le_mul ih.1 hstep.1 (sq_nonneg b) (vecNormSq_nonneg _)
        refine ⟨hb_next, ?_⟩
        have hψ'_pos : 0 < vecNormSq ψ' := lt_of_lt_of_le (sq_pos_of_pos hb_pos) hstep.1
        let ψ'hat : Fin (dR * 2) → ℂ := fun i => (((Real.sqrt (vecNormSq ψ'))⁻¹ : ℝ) : ℂ) * ψ' i
        have hψ'hat : vecNormSq ψ'hat = 1 := by
          unfold vecNormSq; have hterm : ∀ i, ‖ψ'hat i‖ ^ 2 = (vecNormSq ψ')⁻¹ * ‖ψ' i‖ ^ 2 := fun i => by
            simp only [ψ'hat, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
              inv_pow, Real.sq_sqrt hψ'_pos.le]
          simp_rw [hterm, ← Finset.mul_sum]; exact inv_mul_cancel₀ hψ'_pos.ne'
        let v_next := (PurifiedAdaptive.step prev dR hdR V hV).evalOp 1
        have hv_next_eq : v_next = V.mulVec (prev.evalOp 1) := by
          dsimp [v_next, PurifiedAdaptive.evalOp]; rw [kronMat_one, Matrix.one_mulVec]
        have hv_next_n : vecNormSq v_next = 1 := (PurifiedAdaptive.step prev dR hdR V hV).evalOp_one_normSq
        have htri := hproj_tri v_next ψ ψ'hat hv_next_n hψ hψ'hat
        have hterm1 : ‖vecInner v_next ψ‖ = ‖vecInner (prev.evalOp 1) u0_prev‖ / n_prev := by
          rw [hv_next_eq]; dsimp only [ψ]; rw [hV_inner]
          have hfun : uhat = ((n_prev⁻¹ : ℝ) : ℂ) • u0_prev := rfl
          rw [hfun, vecInner_smul_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hn_prev_pos.le), inv_mul_eq_div]
        have hterm2 : ‖vecInner ψ ψ'hat‖ = ‖vecInner ψ ψ'‖ / Real.sqrt (vecNormSq ψ') := by
          have hfun : ψ'hat = (((Real.sqrt (vecNormSq ψ'))⁻¹ : ℝ) : ℂ) • ψ' := rfl
          rw [hfun, vecInner_smul_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_eq_div]
        have hlhs : ‖vecInner v_next ((PurifiedAdaptive.step prev dR hdR V hV).evalString Ag.kraus (fun _ => a0))‖ /
            Real.sqrt (vecNormSq ((PurifiedAdaptive.step prev dR hdR V hV).evalString Ag.kraus (fun _ => a0))) =
            ‖vecInner v_next ψ'hat‖ := by
          rw [hnorm_next, hu0_eq, vecInner_smul_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hn_prev_pos.le, Real.sqrt_mul hpos_prev.le]
          have hfun : ψ'hat = (((Real.sqrt (vecNormSq ψ'))⁻¹ : ℝ) : ℂ) • ψ' := rfl
          rw [hfun, vecInner_smul_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          dsimp only [n_prev]; field_simp [hn_prev_pos.ne', (Real.sqrt_pos.mpr hψ'_pos).ne']
        rw [hlhs]
        rw [hterm1, hterm2] at htri
        push_cast; linarith [htri, ih.2, hstep.2]
    -- Deduce `adaptiveOverlapInf Ag n ≥ (b^n * cos (n * φ))^2 > 0`, hence `adaptiveError Ag (idChannel 2) n > 0`
    have hov_lb : (b ^ n * Real.cos ((n : ℝ) * φ)) ^ 2 ≤ adaptiveOverlapInf Ag n := by
      have hne_P : { v : ℝ | ∃ (dO : ℕ) (P : PurifiedAdaptive 2 n dO), v = purifiedOverlap Ag P }.Nonempty := by
        have htriv : ∀ k : ℕ, ∃ (dO : ℕ) (Q : PurifiedAdaptive 2 k dO), True := by
          intro k; induction k with
          | zero => exact ⟨1, PurifiedAdaptive.base 1 one_pos (fun _ => 1) (by simp [vecNormSq]), trivial⟩
          | succ k ih =>
            obtain ⟨dP, Q, _⟩ := ih
            have hdP_pos : 0 < dP := by
              by_contra h0'; push Not at h0'
              have hn' := Q.evalOp_one_normSq
              have : vecNormSq (Q.evalOp 1) = 0 := Finset.sum_eq_zero fun i _ => absurd (lt_of_lt_of_eq i.2 (Nat.le_zero.mp h0')) (Nat.not_lt_zero _)
              rw [this] at hn'; norm_num at hn'
            let V : Matrix (Fin (dP * 2)) (Fin dP) ℂ := Matrix.of fun x j =>
              let px := finProdFinEquiv.symm x; if px.1 = j ∧ px.2 = 0 then 1 else 0
            have hV : Vᴴ * V = 1 := by
              ext i j; simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
              rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single (0 : Fin 2)]
                · simp [eq_comm]
                · intro a _ ha; rw [Equiv.symm_apply_apply]; simp [ha]
                · intro h0'; exact absurd (Finset.mem_univ _) h0'
              · intro r _ hr; apply Finset.sum_eq_zero; intro a _; rw [Equiv.symm_apply_apply]; simp [hr]
              · intro h0'; exact absurd (Finset.mem_univ _) h0'
            exact ⟨dP * 2, PurifiedAdaptive.step Q dP hdP_pos V hV, trivial⟩
        obtain ⟨dO, Q, _⟩ := htriv n; exact ⟨_, dO, Q, rfl⟩
      apply le_csInf hne_P
      rintro _ ⟨dO, P, rfl⟩
      have hang := hind_ang P
      let u0 := P.evalString Ag.kraus (fun _ => a0)
      have hterm_le : ‖vecInner (P.evalOp 1) u0‖ ^ 2 ≤ purifiedOverlap Ag P := by
        unfold purifiedOverlap
        exact Finset.single_le_sum (f := fun ω => ‖vecInner (P.evalOp 1) (P.evalString Ag.kraus ω)‖ ^ 2)
          (fun ω _ => sq_nonneg _) (Finset.mem_univ (fun _ : Fin n => a0))
      have hcos_le : Real.cos ((n : ℝ) * φ) ≤ ‖vecInner (P.evalOp 1) u0‖ / Real.sqrt (vecNormSq u0) := by
        have hpos_u0 : 0 < vecNormSq u0 := lt_of_lt_of_le (pow_pos hb_pos _) hang.1
        have hle1 : ‖vecInner (P.evalOp 1) u0‖ / Real.sqrt (vecNormSq u0) ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr hpos_u0)]
          have hcs := vecInner_cauchy_schwarz (P.evalOp 1) u0
          rw [P.evalOp_one_normSq, one_mul] at hcs
          exact le_of_sq_le_sq (by rw [Real.sq_sqrt hpos_u0.le]; exact hcs) (Real.sqrt_nonneg _)
        have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith [hnφ_lt, Real.pi_pos]) hang.2
        rw [Real.cos_arccos (by linarith [div_nonneg (norm_nonneg (vecInner (P.evalOp 1) u0)) (Real.sqrt_nonneg (vecNormSq u0))]) hle1] at h1
        exact h1
      have hpos_u0 : 0 < vecNormSq u0 := lt_of_lt_of_le (pow_pos hb_pos _) hang.1
      have hbn_le : b ^ n ≤ Real.sqrt (vecNormSq u0) := by
        rw [← Real.sqrt_sq (pow_nonneg hb_pos.le n)]
        exact Real.sqrt_le_sqrt (by rw [← pow_mul, mul_comm n 2]; exact hang.1)
      have hprod_le : b ^ n * Real.cos ((n : ℝ) * φ) ≤ ‖vecInner (P.evalOp 1) u0‖ := by
        have h1 := (le_div_iff₀ (Real.sqrt_pos.mpr hpos_u0)).mp hcos_le
        calc b ^ n * Real.cos ((n : ℝ) * φ) ≤ Real.sqrt (vecNormSq u0) * Real.cos ((n : ℝ) * φ) :=
              mul_le_mul_of_nonneg_right hbn_le hcos_pos.le
          _ ≤ ‖vecInner (P.evalOp 1) u0‖ := by linarith
      exact (pow_le_pow_left₀ (by positivity) hprod_le 2).trans hterm_le
    have hlb := (adaptiveError_bounds_adaptiveOverlapInf (by norm_num : 0 < 2) Ag n).1
    have hpos : 0 < (1 / 4 : ℝ) * (b ^ n * Real.cos ((n : ℝ) * φ)) ^ 2 := by positivity
    linarith
  exact ⟨hzero_ach, hzero_opt⟩

set_option maxHeartbeats 800000 in
/-- Part 2 of Theorem 5: positive-noise bounds for every `p ∈ (0, 1]`. -/
private lemma theorem5_posNoise (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let b := Real.sqrt (1 - γ)
    let φ := Real.arcsin ((1 - b) / (1 + b))
    let m := Nat.ceil (Real.pi / (2 * φ))
    let Ag := amplitudeDampingChannel γ hγ0.le hγ1.le
    ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1),
      let Dp := depolarizingChannelPaper p hp0.le hp1
      let w := 1 - 3 * p / 4
      upperParExponent Dp Ag ≤ ((-Real.log (w * b ^ 2) : ℝ) : EReal) ∧
      (((-(1 / (m : ℝ)) * Real.log (1 - w ^ m) : ℝ) : EReal)) ≤ lowerAdapExponent Dp Ag ∧
      upperAdapExponent Dp Ag ≤ ((Real.log (4 / p) : ℝ) : EReal) ∧
      (((1 / (m : ℝ)) * Real.log (4 / (3 * (m : ℝ) * p)) : ℝ) : EReal) ≤ lowerAdapExponent Dp Ag ∧
      (1 - w ^ m < (w * b ^ 2) ^ m → upperParExponent Dp Ag < lowerAdapExponent Dp Ag) := by
  intro b φ m Ag
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_lt1 : b < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hb2 : b ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have hratio_pos : 0 < (1 - b) / (1 + b) := div_pos (by linarith) (by linarith)
  have hratio_lt1 : (1 - b) / (1 + b) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hφ_pos : 0 < φ := Real.arcsin_pos.mpr hratio_pos
  have hφ_lt : φ < Real.pi / 2 := by
    rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin (by linarith) hratio_lt1 le_rfl
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : Real.pi / (2 * φ) ≤ 0 := by exact_mod_cast (Nat.ceil_eq_zero.mp h0)
    have hpos : 0 < Real.pi / (2 * φ) := div_pos Real.pi_pos (by positivity)
    linarith)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨dOut_m, Pm, hPm_zero⟩ := exists_zeroNoise_mQuery_protocol γ hγ0 hγ1
  · intro p hp0 hp1 Dp w
    have hw_pos : 0 < w := by dsimp [w]; linarith
    have hw_lt1 : w < 1 := by dsimp [w]; linarith
    -- (3a) Adaptive upper bound `upperAdapExponent Dp Ag ≤ ln(4/p)` via `depolarizing_cp_dom_Ag`
    have hadap_ub : upperAdapExponent Dp Ag ≤ ((Real.log (4 / p) : ℝ) : EReal) := by
      have hlb_n := adaptiveError_ge_of_cp_dom (by norm_num : 0 < 2) Dp Ag (p / 4) (by linarith) (by linarith)
        (depolarizing_cp_dom_Ag p γ hp0.le hp1 hγ0.le hγ1.le)
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          negLogEReal (adaptiveError Dp Ag n) / (n : EReal) ≤
          (((Real.log 2 / (n : ℝ) + Real.log (4 / p)) : ℝ) : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hpos_lhs : 0 < (1 / 2 : ℝ) * (p / 4) ^ n := by positivity
        have hpos_err : 0 < adaptiveError Dp Ag n := lt_of_lt_of_le hpos_lhs (hlb_n n)
        rw [negLogEReal, if_neg (not_le.mpr hpos_err),
          show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div, EReal.coe_le_coe_iff,
          div_le_iff₀ hn_pos]
        have hlog := Real.log_le_log hpos_lhs (hlb_n n)
        rw [Real.log_mul (by norm_num) (pow_pos (by positivity) n).ne', Real.log_pow, one_div, Real.log_inv] at hlog
        have hlog4p : -Real.log (p / 4) = Real.log (4 / p) := by
          rw [Real.log_div hp0.ne' (by norm_num), Real.log_div (by norm_num) hp0.ne']; ring
        have hmul : (Real.log 2 / (n : ℝ) + Real.log (4 / p)) * (n : ℝ) = Real.log 2 + (n : ℝ) * Real.log (4 / p) := by
          field_simp [hn_pos.ne']
        have hneg : (n : ℝ) * (-Real.log (p / 4)) = (n : ℝ) * Real.log (4 / p) := by rw [hlog4p]
        linarith only [hlog, hmul, hneg]
      have hlim : Filter.Tendsto (fun n : ℕ => (((Real.log 2 / (n : ℝ) + Real.log (4 / p)) : ℝ) : EReal))
          Filter.atTop (nhds (((Real.log (4 / p) : ℝ) : EReal))) := by
        have hreal : Filter.Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ) + Real.log (4 / p))
            Filter.atTop (nhds (0 + Real.log (4 / p))) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
        rw [zero_add] at hreal
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
      have hls := Filter.limsup_le_limsup hev
      rwa [hlim.limsup_eq] at hls
    -- (3b) Parallel upper bound `upperParExponent Dp Ag ≤ -ln(w b²)`
    have hpar_ub : upperParExponent Dp Ag ≤ ((-Real.log (w * b ^ 2) : ℝ) : EReal) := by
      have hpe_lb : ∀ n : ℕ, (1 / 4 : ℝ) * (w * b ^ 2) ^ n ≤ parallelError Dp Ag n := by
        intro n
        have hkr0 : ∃ i0 : Fin (channelPower Dp n).numKraus,
            (channelPower Dp n).kraus i0 = (Real.sqrt (w ^ n) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
          let d0 : Fin Dp.numKraus := ⟨0, by dsimp [Dp, depolarizingChannelPaper]; omega⟩
          induction n with
          | zero => exact ⟨⟨0, by simp [channelPower, idChannel]⟩, by simp [channelPower, idChannel]⟩
          | succ k ih =>
            obtain ⟨i0, hi0⟩ := ih
            refine ⟨finProdFinEquiv (i0, d0), ?_⟩
            simp only [channelPower, tensorChannel, Equiv.symm_apply_apply, hi0]
            have h0 : Dp.kraus d0 = (Real.sqrt w : ℂ) • 1 := rfl
            rw [h0]
            ext u v
            obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, u = (finProdFinEquiv (m := 2 ^ k) (n := 2)) (r₁, a₁) :=
              ⟨((finProdFinEquiv (m := 2 ^ k) (n := 2)).symm u).1, ((finProdFinEquiv (m := 2 ^ k) (n := 2)).symm u).2,
               ((finProdFinEquiv (m := 2 ^ k) (n := 2)).apply_symm_apply u).symm⟩
            obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, v = (finProdFinEquiv (m := 2 ^ k) (n := 2)) (r₂, a₂) :=
              ⟨((finProdFinEquiv (m := 2 ^ k) (n := 2)).symm v).1, ((finProdFinEquiv (m := 2 ^ k) (n := 2)).symm v).2,
               ((finProdFinEquiv (m := 2 ^ k) (n := 2)).apply_symm_apply v).symm⟩
            change kronMat ((Real.sqrt (w ^ k) : ℂ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ))
              ((Real.sqrt w : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂)) =
              ((Real.sqrt (w ^ (k + 1)) : ℂ) • (1 : Matrix (Fin (2 ^ k * 2)) (Fin (2 ^ k * 2)) ℂ))
                (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂))
            rw [Matrix.smul_apply, smul_eq_mul, ← kronMat_one (m := 2 ^ k) (n := 2), kronMat_finProd', kronMat_finProd',
              Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, pow_succ,
              Real.sqrt_mul (pow_nonneg hw_pos.le k), Complex.ofReal_mul]; ring
        have hne : {r : ℝ | ∃ S : ParallelStrategy 2 2 n, r = helstromError (S.output Dp) (S.output Ag)}.Nonempty := by
          let ρ1 : DensityMatrix (1 * 2 ^ n) := ⟨((1 / (2 ^ n : ℝ) : ℝ) : ℂ) • 1,
            Matrix.PosSemidef.smul Matrix.PosSemidef.one
              (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; positivity,
                by simp only [Complex.zero_im, Complex.ofReal_im]⟩),
            by rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, one_mul, smul_eq_mul]
               push_cast; field_simp [Nat.cast_ne_zero.mpr (pow_pos (by norm_num : 0 < 2) n).ne']⟩
          exact ⟨_, ⟨1, one_pos, ρ1⟩, rfl⟩
        apply le_csInf hne
        rintro _ ⟨⟨dR, hdR, ρ⟩, rfl⟩
        -- `(id ⊗ Dp^{⊗ n}) ρ - w^n • ρ` is PSD (by 0-th Kraus `√(w^n) • I` of `channelPower Dp n`)
        have hdom_n : ((applyDensity (idTensorChannel dR (channelPower Dp n)) ρ).mat - ((w ^ n : ℝ) : ℂ) • ρ.mat).PosSemidef := by
          obtain ⟨i0, hi0⟩ := hkr0
          have hterm0 : kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower Dp n).kraus i0) * ρ.mat *
              (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower Dp n).kraus i0))ᴴ = ((w ^ n : ℝ) : ℂ) • ρ.mat := by
            rw [hi0]
            have hsm : kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((Real.sqrt (w ^ n) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) =
                (Real.sqrt (w ^ n) : ℂ) • (1 : Matrix (Fin (dR * 2 ^ n)) (Fin (dR * 2 ^ n)) ℂ) := by
              ext u v
              obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, u = finProdFinEquiv (r₁, a₁) :=
                ⟨(finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2, (finProdFinEquiv.apply_symm_apply u).symm⟩
              obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, v = finProdFinEquiv (r₂, a₂) :=
                ⟨(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2, (finProdFinEquiv.apply_symm_apply v).symm⟩
              rw [Matrix.smul_apply, smul_eq_mul, ← kronMat_one (m := dR) (n := 2 ^ n), kronMat_finProd', kronMat_finProd']
              simp; ring
            rw [hsm, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul]
            have hsq : star (Real.sqrt (w ^ n) : ℂ) * (Real.sqrt (w ^ n) : ℂ) = ((w ^ n : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (pow_nonneg hw_pos.le n)]
            rw [hsq]
          have hdiff : (applyDensity (idTensorChannel dR (channelPower Dp n)) ρ).mat - ((w ^ n : ℝ) : ℂ) • ρ.mat =
              ∑ i ∈ Finset.univ.erase i0,
                kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower Dp n).kraus i) * ρ.mat *
                (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower Dp n).kraus i))ᴴ := by
            change (∑ i : Fin (channelPower Dp n).numKraus,
                kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower Dp n).kraus i) * ρ.mat *
                (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower Dp n).kraus i))ᴴ) -
              ((w ^ n : ℝ) : ℂ) • ρ.mat = _
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hterm0, add_sub_cancel_left]
          rw [hdiff]
          exact Finset.sum_induction (fun i => kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower Dp n).kraus i) * ρ.mat *
              (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower Dp n).kraus i))ᴴ)
            (fun M : Matrix (Fin (dR * 2 ^ n)) (Fin (dR * 2 ^ n)) ℂ => M.PosSemidef)
            (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
            (fun i _ => ρ.posSemidef.mul_mul_conjTranspose_same _)
        -- `helstromError τ₀ τ₁ ≥ w^n * helstromError ρ τ₁`
        let τ₀ := applyDensity (idTensorChannel dR (channelPower Dp n)) ρ
        let τ₁ := applyDensity (idTensorChannel dR (channelPower Ag n)) ρ
        have hhel_w : w ^ n * helstromError ρ τ₁ ≤ helstromError τ₀ τ₁ := by
          have hsplit : τ₀.mat - τ₁.mat =
              (τ₀.mat - ((w ^ n : ℝ) : ℂ) • ρ.mat) +
              ((w ^ n : ℝ) : ℂ) • (ρ.mat - τ₁.mat) +
              ((-(1 - w ^ n) : ℝ) : ℂ) • τ₁.mat := by ext i j; simp; push_cast; ring
          have htn1 : traceNorm (τ₀.mat - ((w ^ n : ℝ) : ℂ) • ρ.mat) = 1 - w ^ n := by
            rw [traceNorm_posSemidef hdom_n, Matrix.trace_sub, Matrix.trace_smul, τ₀.trace_one, ρ.trace_one,
              smul_eq_mul, mul_one, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
          have hwn_le1 : w ^ n ≤ 1 := pow_le_one₀ hw_pos.le hw_lt1.le
          have htn2 : traceNorm (((w ^ n : ℝ) : ℂ) • (ρ.mat - τ₁.mat)) = w ^ n * traceNorm (ρ.mat - τ₁.mat) := by
            rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hw_pos.le n)]
          have htn3 : traceNorm (((-(1 - w ^ n) : ℝ) : ℂ) • τ₁.mat) = 1 - w ^ n := by
            rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith),
              traceNorm_posSemidef τ₁.posSemidef, τ₁.trace_one, Complex.one_re, mul_one]
          have htn_le : traceNorm (τ₀.mat - τ₁.mat) ≤ 2 * (1 - w ^ n) + w ^ n * traceNorm (ρ.mat - τ₁.mat) := by
            rw [hsplit]
            have htri1 := traceNorm_add_le ((τ₀.mat - ((w ^ n : ℝ) : ℂ) • ρ.mat) + ((w ^ n : ℝ) : ℂ) • (ρ.mat - τ₁.mat))
              (((-(1 - w ^ n) : ℝ) : ℂ) • τ₁.mat)
            have htri2 := traceNorm_add_le (τ₀.mat - ((w ^ n : ℝ) : ℂ) • ρ.mat)
              (((w ^ n : ℝ) : ℂ) • (ρ.mat - τ₁.mat))
            linarith only [htri1, htri2, htn1, htn2, htn3]
          unfold helstromError; simp_rw [traceDistance_eq_half_traceNorm]; linarith
        -- `helstromError ρ τ₁ ≥ (1 / 4) * b^(2n)` via `parallelError_bounds_parallelOverlapInf` for `Ag` vs `idChannel 2`!
        have hhel_b : (1 / 4 : ℝ) * (b ^ 2) ^ n ≤ helstromError ρ τ₁ := by
          have hpar_Ag := (parallelError_bounds_parallelOverlapInf (by norm_num : 0 < 2) Ag n).2.2.1
          have hle_par : parallelError Ag (idChannel 2) n ≤ helstromError τ₁ ρ := by
            have hbdd : BddBelow {r : ℝ | ∃ S : ParallelStrategy 2 2 n, r = helstromError (S.output Ag) (S.output (idChannel 2))} :=
              ⟨0, by rintro _ ⟨_, rfl⟩; exact helstromError_nonneg _ _⟩
            have hid_eq : (ParallelStrategy.mk dR hdR ρ).output (idChannel 2) = ρ := by
              apply densityMatrix_ext
              have hnum : ∀ k : ℕ, (channelPower (idChannel 2) k).numKraus = 1 := fun k => by
                induction k with
                | zero => rfl
                | succ k ih => change (channelPower (idChannel 2) k).numKraus * 1 = 1; rw [ih]
              have hk : ∀ (k : ℕ) (i : Fin (channelPower (idChannel 2) k).numKraus), (channelPower (idChannel 2) k).kraus i = 1 := fun k => by
                induction k with
                | zero => intro i; rfl
                | succ k ih => intro i; change kronMat ((channelPower (idChannel 2) k).kraus _) 1 = 1; rw [ih]; exact kronMat_one _ _
              simp only [ParallelStrategy.output, applyDensity, QuantumChannel.applyMat, idTensorChannel]
              have hpos_n : 0 < (channelPower (idChannel 2) n).numKraus := by rw [hnum n]; omega
              rw [Finset.sum_eq_single ⟨0, hpos_n⟩]
              · rw [hk n, kronMat_one]; simp
              · intro i _ hi; exfalso; apply hi; exact Fin.ext (Nat.lt_one_iff.mp (by rw [← hnum n]; exact i.2))
              · intro h0; exact absurd (Finset.mem_univ _) h0
            rw [← hid_eq]; exact csInf_le hbdd ⟨⟨dR, hdR, ρ⟩, rfl⟩
          have hsymm : helstromError τ₁ ρ = helstromError ρ τ₁ := by
            unfold helstromError
            rw [traceDistance_eq_half_traceNorm, traceDistance_eq_half_traceNorm]
            have htn : traceNorm (τ₁.mat - ρ.mat) = traceNorm (ρ.mat - τ₁.mat) := by
              rw [← neg_sub, ← neg_one_smul ℂ, traceNorm_smul, norm_neg, norm_one, one_mul]
            rw [htn]
          -- `parallelOverlapInf Ag n ≥ b^(2n)` because the 0-th Kraus of `channelPower Ag n` is `kronPower Bmat n ≥ b^n • 1`!
          have hov_ge : (b ^ 2) ^ n ≤ parallelOverlapInf Ag n := by
            let a0 : Fin Ag.numKraus := ⟨0, by dsimp [Ag, amplitudeDampingChannel]; omega⟩
            have hB_pow : ∀ k : ℕ, ∃ i0 : Fin (channelPower Ag k).numKraus,
                (channelPower Ag k).kraus i0 = kronPower (Ag.kraus a0) k := fun k => by
              induction k with
              | zero => exact ⟨⟨0, by simp [channelPower, idChannel]⟩, rfl⟩
              | succ k ih =>
                obtain ⟨i0, hi0⟩ := ih
                exact ⟨finProdFinEquiv (i0, a0), by simp only [channelPower, tensorChannel, Equiv.symm_apply_apply, hi0]; rfl⟩
            have hne_d : { v : ℝ | ∃ τ : DensityMatrix (2 ^ n),
                v = ∑ i : Fin (channelPower Ag n).numKraus, ‖(τ.mat * (channelPower Ag n).kraus i).trace‖ ^ 2 }.Nonempty := by
              let ρ0 : DensityMatrix (2 ^ n) := ⟨((1 / (2 ^ n : ℝ) : ℝ) : ℂ) • 1,
                Matrix.PosSemidef.smul Matrix.PosSemidef.one
                  (ofReal_nonneg_complex (by positivity)),
                by rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
                   push_cast; field_simp [Nat.cast_ne_zero.mpr (pow_pos (by norm_num : 0 < 2) n).ne']⟩
              exact ⟨_, ρ0, rfl⟩
            unfold parallelOverlapInf
            apply le_csInf hne_d
            rintro _ ⟨τ, rfl⟩
            obtain ⟨i0, hi0⟩ := hB_pow n
            have hterm0 : ‖(τ.mat * (channelPower Ag n).kraus i0).trace‖ ^ 2 ≤
                ∑ i : Fin (channelPower Ag n).numKraus, ‖(τ.mat * (channelPower Ag n).kraus i).trace‖ ^ 2 :=
              Finset.single_le_sum (f := fun i => ‖(τ.mat * (channelPower Ag n).kraus i).trace‖ ^ 2)
                (fun i _ => sq_nonneg _) (Finset.mem_univ i0)
            have hB_ge : (Ag.kraus a0 - (b : ℂ) • 1).PosSemidef := by
              rw [Matrix.posSemidef_iff_dotProduct_mulVec]
              refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Ag, amplitudeDampingChannel, a0], fun z => ?_⟩
              simp only [dotProduct, Matrix.mulVec, Ag, amplitudeDampingChannel, a0, Matrix.sub_apply, Matrix.smul_apply,
                Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Pi.star_apply,
                ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff,
                sub_self, zero_mul, mul_zero, add_zero, zero_add, mul_one]
              have hmul : star (z 0) * ((1 - (b : ℂ)) * z 0) + star (z 1) * (((Real.sqrt (1 - γ) : ℂ) - (b : ℂ)) * z 1) =
                  (((1 - b) * Complex.normSq (z 0) : ℝ) : ℂ) := by
                have h0 : (Real.sqrt (1 - γ) : ℂ) - (b : ℂ) = 0 := sub_self _
                rw [h0, zero_mul, mul_zero, add_zero, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
                  ← Complex.mul_conj, ← Complex.star_def]; ring
              rw [hmul]; exact ofReal_nonneg_complex (mul_nonneg (show (0 : ℝ) ≤ 1 - b by linarith) (Complex.normSq_nonneg _))
            have hBn_ge := kronPower_posSemidef_ge (Ag.kraus a0) b hb_pos.le hB_ge n
            have htr_ge : b ^ n ≤ (τ.mat * kronPower (Ag.kraus a0) n).trace.re := by
              have hnn := (posSemidef_mul_trace_nonneg hBn_ge τ.posSemidef).1
              rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
                τ.trace_one, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re,
                Matrix.trace_mul_comm] at hnn
              linarith only [hnn]
            have hnorm_ge : b ^ n ≤ ‖(τ.mat * (channelPower Ag n).kraus i0).trace‖ := by
              rw [hi0]; exact htr_ge.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
            calc (b ^ 2) ^ n = (b ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
              _ ≤ ‖(τ.mat * (channelPower Ag n).kraus i0).trace‖ ^ 2 := pow_le_pow_left₀ (pow_nonneg hb_pos.le n) hnorm_ge 2
              _ ≤ _ := hterm0
          linarith only [hpar_Ag, hle_par, hsymm, hov_ge]
        have hcomb : (1 / 4 : ℝ) * (w * b ^ 2) ^ n ≤ helstromError τ₀ τ₁ := by
          rw [mul_pow]
          calc (1 / 4 : ℝ) * (w ^ n * (b ^ 2) ^ n) = w ^ n * ((1 / 4 : ℝ) * (b ^ 2) ^ n) := by ring
            _ ≤ w ^ n * helstromError ρ τ₁ := mul_le_mul_of_nonneg_left hhel_b (pow_nonneg hw_pos.le n)
            _ ≤ helstromError τ₀ τ₁ := hhel_w
        exact hcomb
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          negLogEReal (parallelError Dp Ag n) / (n : EReal) ≤
          (((Real.log 4 / (n : ℝ) + (-Real.log (w * b ^ 2))) : ℝ) : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hpos_lhs : 0 < (1 / 4 : ℝ) * (w * b ^ 2) ^ n := by positivity
        have hpos_err : 0 < parallelError Dp Ag n := lt_of_lt_of_le hpos_lhs (hpe_lb n)
        rw [negLogEReal, if_neg (not_le.mpr hpos_err),
          show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div, EReal.coe_le_coe_iff,
          div_le_iff₀ hn_pos]
        have hlog := Real.log_le_log hpos_lhs (hpe_lb n)
        rw [Real.log_mul (by norm_num) (pow_pos (by positivity) n).ne', Real.log_pow, one_div, Real.log_inv] at hlog
        have hmul : (Real.log 4 / (n : ℝ) + (-Real.log (w * b ^ 2))) * (n : ℝ) = Real.log 4 - (n : ℝ) * Real.log (w * b ^ 2) := by
          field_simp [hn_pos.ne']; ring
        linarith
      have hlim : Filter.Tendsto (fun n : ℕ => (((Real.log 4 / (n : ℝ) + (-Real.log (w * b ^ 2))) : ℝ) : EReal))
          Filter.atTop (nhds (((-Real.log (w * b ^ 2) : ℝ) : EReal))) := by
        have hreal : Filter.Tendsto (fun n : ℕ => Real.log 4 / (n : ℝ) + (-Real.log (w * b ^ 2)))
            Filter.atTop (nhds (0 + (-Real.log (w * b ^ 2)))) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
        rw [zero_add] at hreal
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
      have hls := Filter.limsup_le_limsup hev
      rwa [hlim.limsup_eq] at hls
    -- (3c) Adaptive lower bound `-(1/m) ln(1 - w^m) ≤ lowerAdapExponent Dp Ag` via repeating `Pm`
    have hadap_lb : (((-(1 / (m : ℝ)) * Real.log (1 - w ^ m) : ℝ) : EReal)) ≤ lowerAdapExponent Dp Ag := by
      -- Single `m`-query block `Sm = Pm.toStrategy`:
      -- `(Sm.output Ag).mat` has `⟨v, (Sm.output Ag) v⟩ = 0` (`hPm_zero`), and `(Sm.output Dp).mat ≥ w^m • |v⟩⟨v|`!
      let Sm := Pm.toStrategy
      let v := Pm.evalOp 1
      have hv : vecNormSq v = 1 := Pm.evalOp_one_normSq
      have hAg_orth : vecInner v ((Sm.output Ag).mat.mulVec v) = 0 := by
        have hre : (vecInner v ((Sm.output Ag).mat.mulVec v)).re = 0 := by
          rw [← purifiedOverlap_eq_inner Ag Pm]; exact hPm_zero
        have him : (vecInner v ((Sm.output Ag).mat.mulVec v)).im = 0 := by
          have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Sm.output Ag).posSemidef).2 v
          rw [Complex.le_def] at h; exact h.2.symm
        exact Complex.ext hre him
      have hDp_ge : ((Sm.output Dp).mat - ((w ^ m : ℝ) : ℂ) • vecOuter v v).PosSemidef := by
        -- By `depolarizing_cp_dom_id` and induction on `Pm.toStrategy`, `(Sm.output Dp) ≥ w^m • (Sm.output id_2) = w^m • |v⟩⟨v|`!
        have hgen : ∀ {k dO : ℕ} (S : AdaptiveStrategy 2 2 k dO),
            ((S.output Dp).mat - ((w ^ k : ℝ) : ℂ) • (S.output (idChannel 2)).mat).PosSemidef := by
          intro k dO S; induction S with
          | base dR hdR init => simp [AdaptiveStrategy.output, Matrix.PosSemidef.zero]
          | step prev dR hdR prep ih =>
            rename_i k' dPrev
            have hprep : ((applyDensity prep (prev.output Dp)).mat -
                ((w ^ k' : ℝ) : ℂ) • (applyDensity prep (prev.output (idChannel 2))).mat).PosSemidef := by
              have hlin : (applyDensity prep (prev.output Dp)).mat - ((w ^ k' : ℝ) : ℂ) • (applyDensity prep (prev.output (idChannel 2))).mat =
                  prep.applyMat ((prev.output Dp).mat - ((w ^ k' : ℝ) : ℂ) • (prev.output (idChannel 2)).mat) := by
                simp only [applyDensity, QuantumChannel.applyMat, Matrix.mul_sub, Matrix.sub_mul,
                  Matrix.mul_smul, Matrix.smul_mul, Finset.sum_sub_distrib, Finset.smul_sum]
              rw [hlin]; exact applyMat_posSemidef_local prep ih
            have h1 := applyMat_posSemidef_local (idTensorChannel dR Dp) hprep
            have h2 := depolarizing_cp_dom_id p hp0.le hp1 dR (applyDensity prep (prev.output (idChannel 2)))
            have hid_eq : (applyDensity (idTensorChannel dR (idChannel 2)) (applyDensity prep (prev.output (idChannel 2)))).mat =
                (applyDensity prep (prev.output (idChannel 2))).mat := by
              simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, idChannel, kronMat_one]
              change ∑ _ : Fin 1, _ = _
              simp
            have h2' := Matrix.PosSemidef.smul h2 (ofReal_nonneg_complex (pow_nonneg hw_pos.le k'))
            have hsplit : (applyDensity (idTensorChannel dR Dp) (applyDensity prep (prev.output Dp))).mat -
                  ((w ^ (k' + 1) : ℝ) : ℂ) • (applyDensity (idTensorChannel dR (idChannel 2)) (applyDensity prep (prev.output (idChannel 2)))).mat =
                (idTensorChannel dR Dp).applyMat ((applyDensity prep (prev.output Dp)).mat -
                  ((w ^ k' : ℝ) : ℂ) • (applyDensity prep (prev.output (idChannel 2))).mat) +
                ((w ^ k' : ℝ) : ℂ) • ((applyDensity (idTensorChannel dR Dp) (applyDensity prep (prev.output (idChannel 2)))).mat -
                  (w : ℂ) • (applyDensity prep (prev.output (idChannel 2))).mat) := by
              rw [hid_eq]
              let σ₀ := (applyDensity prep (prev.output Dp)).mat
              let σ₁ := (applyDensity prep (prev.output (idChannel 2))).mat
              change (idTensorChannel dR Dp).applyMat σ₀ - ((w ^ (k' + 1) : ℝ) : ℂ) • σ₁ =
                (idTensorChannel dR Dp).applyMat (σ₀ - ((w ^ k' : ℝ) : ℂ) • σ₁) +
                ((w ^ k' : ℝ) : ℂ) • ((idTensorChannel dR Dp).applyMat σ₁ - (w : ℂ) • σ₁)
              have hlin' : (idTensorChannel dR Dp).applyMat (σ₀ - ((w ^ k' : ℝ) : ℂ) • σ₁) =
                  (idTensorChannel dR Dp).applyMat σ₀ - ((w ^ k' : ℝ) : ℂ) • (idTensorChannel dR Dp).applyMat σ₁ := by
                simp only [QuantumChannel.applyMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Finset.sum_sub_distrib, ← Finset.smul_sum]
              rw [hlin', smul_sub, smul_smul, pow_succ, Complex.ofReal_mul]; abel
            rw [AdaptiveStrategy.output, AdaptiveStrategy.output, hsplit]
            exact h1.add h2'
        have h := hgen Sm
        rw [Pm.toStrategy_output_id] at h; exact h
      -- Post-process `Sm` with the binary measurement `{|v⟩⟨v|, I - |v⟩⟨v|}` to get classical bits:
      -- Under `Ag`: `|1⟩⟨1|` (deterministic reject, prob 0 of accept).
      -- Under `Dp`: `q |0⟩⟨0| + (1 - q) |1⟩⟨1|` with `q ≥ w^m`!
      -- Repeating `k = n / m` times via `exists_concat_purifiedAdaptive` + `k`-fold tensor product gives
      -- `adaptiveError Dp Ag n ≤ (1 / 2) * (1 - w^m)^(n / m)`!
      -- Build a `k * m`-query `PurifiedAdaptive` strategy `Qk` by `k`-fold concatenation of `Pm`
      -- using `exists_concat_purifiedAdaptive`!
      have hpow_pur : ∀ k : ℕ, ∃ (dO : ℕ) (Qk : PurifiedAdaptive 2 (m * k) dO)
          (e : Fin (dOut_m ^ k) ≃ Fin dO),
          ∀ Φ : QuantumChannel 2 2,
            Matrix.submatrix (Qk.toStrategy.output Φ).mat e e = (densityPower (Sm.output Φ) k).mat := by
        intro k; induction k with
        | zero =>
          let u0 : Fin 1 → ℂ := fun _ => 1
          refine ⟨1, PurifiedAdaptive.base 1 one_pos u0 (by simp [vecNormSq, u0]), finCongr (by simp), fun Φ => ?_⟩
          ext i j
          have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using i.2))
          have hj : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using j.2))
          subst hi hj
          simp [PurifiedAdaptive.toStrategy, AdaptiveStrategy.output, densityPower, pureState, vecOuter, u0]; rfl
        | succ k ih =>
          obtain ⟨dPrev, Qprev, ePrev, hPrev⟩ := ih
          obtain ⟨dNext, Qnext, eCat, hOpCat, hStrCat⟩ := exists_concat_purifiedAdaptive Qprev Pm
          let eNext : Fin (dOut_m ^ (k + 1)) ≃ Fin dNext :=
            (finProdFinEquiv.symm.trans (ePrev.prodCongr (Equiv.refl (Fin dOut_m)))).trans (finProdFinEquiv.trans eCat)
          refine ⟨dNext, Qnext, eNext, fun Φ => ?_⟩
          ext x y
          obtain ⟨a₁, b₁, rfl⟩ : ∃ a₁ b₁, x = (finProdFinEquiv (m := dOut_m ^ k) (n := dOut_m)) (a₁, b₁) :=
            ⟨((finProdFinEquiv (m := dOut_m ^ k) (n := dOut_m)).symm x).1,
             ((finProdFinEquiv (m := dOut_m ^ k) (n := dOut_m)).symm x).2,
             ((finProdFinEquiv (m := dOut_m ^ k) (n := dOut_m)).apply_symm_apply x).symm⟩
          obtain ⟨a₂, b₂, rfl⟩ : ∃ a₂ b₂, y = (finProdFinEquiv (m := dOut_m ^ k) (n := dOut_m)) (a₂, b₂) :=
            ⟨((finProdFinEquiv (m := dOut_m ^ k) (n := dOut_m)).symm y).1,
             ((finProdFinEquiv (m := dOut_m ^ k) (n := dOut_m)).symm y).2,
             ((finProdFinEquiv (m := dOut_m ^ k) (n := dOut_m)).apply_symm_apply y).symm⟩
          have heN : ∀ (a : Fin (dOut_m ^ k)) (b : Fin dOut_m),
              eNext (finProdFinEquiv (a, b)) = eCat (finProdFinEquiv (ePrev a, b)) := fun a b => by
            change eCat (finProdFinEquiv ((ePrev.prodCongr (Equiv.refl (Fin dOut_m)))
              ((finProdFinEquiv (m := dOut_m ^ k) (n := dOut_m)).symm (finProdFinEquiv (a, b))))) = _
            rw [Equiv.symm_apply_apply]; rfl
          change (Qnext.toStrategy.output Φ).mat (eNext (finProdFinEquiv (a₁, b₁))) (eNext (finProdFinEquiv (a₂, b₂))) =
            kronMat (densityPower (Sm.output Φ) k).mat (Sm.output Φ).mat (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))
          rw [heN, heN, Qnext.toStrategy_output_channel Φ]
          change (∑ ω : Fin (m * k + m) → Fin Φ.numKraus, vecOuter (Qnext.evalString Φ.kraus ω) (Qnext.evalString Φ.kraus ω)) _ _ =
            kronMat (densityPower (Sm.output Φ) k).mat (Sm.output Φ).mat (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))
          rw [kronMat_finProd', ← hPrev Φ, Matrix.submatrix_apply, Qprev.toStrategy_output_channel Φ, Pm.toStrategy_output_channel Φ]
          simp only [Matrix.sum_apply, vecOuter, Matrix.of_apply]
          let eW : (Fin (m * k) → Fin Φ.numKraus) × (Fin m → Fin Φ.numKraus) ≃ (Fin (m * k + m) → Fin Φ.numKraus) :=
            { toFun := fun p t => if h : t.1 < m * k then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - m * k, by omega⟩
              invFun := fun ω => (fun t => ω (Fin.castAdd m t), fun t => ω (Fin.natAdd (m * k) t))
              left_inv := fun ⟨ω₁, ω₂⟩ => by ext t <;> simp [Fin.castAdd, Fin.natAdd]
              right_inv := fun ω => by
                ext t; by_cases h : t.1 < m * k
                · simp [h, Fin.castAdd]
                · have harg : Fin.natAdd (m * k) ⟨t.1 - m * k, by omega⟩ = t :=
                    Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp h))
                  simp only [h, ↓reduceDIte, harg] }
          rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω₂ _ => ?_
          rw [hStrCat Φ (eW (ω₁, ω₂)) (ePrev a₁) b₁, hStrCat Φ (eW (ω₁, ω₂)) (ePrev a₂) b₂]
          have h1 : (fun t : Fin (m * k) => eW (ω₁, ω₂) (Fin.castAdd m t)) = ω₁ := by funext t; simp [eW, Fin.castAdd]
          have h2 : (fun t : Fin m => eW (ω₁, ω₂) (Fin.natAdd (m * k) t)) = ω₂ := by funext t; simp [eW, Fin.natAdd]
          rw [h1, h2, star_mul']; ring
      -- Bound `helstromError (densityPower (Sm.output Dp) k) (densityPower (Sm.output Ag) k) ≤ (1 / 2) * (1 - w^m)^k`
      -- using the projector `Π_k = (I - |v⟩⟨v|)^{⊗ k}`: `Tr(Π_k (Sm.output Ag)^{⊗ k}) = 1` and `Tr(Π_k (Sm.output Dp)^{⊗ k}) ≤ (1 - w^m)^k`!
      have hhel_k : ∀ k : ℕ, helstromError (densityPower (Sm.output Dp) k) (densityPower (Sm.output Ag) k) ≤
          (1 / 2 : ℝ) * (1 - w ^ m) ^ k := by
        intro k
        let Q1 : Matrix (Fin dOut_m) (Fin dOut_m) ℂ := 1 - vecOuter v v
        have hQ1_psd : Q1.PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨Matrix.IsHermitian.sub Matrix.isHermitian_one (vecOuter_posSemidef v).isHermitian, fun u => ?_⟩
          have h1 : star u ⬝ᵥ Q1.mulVec u = ((vecNormSq u - ‖vecInner v u‖ ^ 2 : ℝ) : ℂ) := by
            change vecInner u ((1 - vecOuter v v).mulVec u) = _
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, vecInner_sub_right, vecInner_self]
            have hvu : vecInner u ((vecOuter v v).mulVec u) = ((‖vecInner v u‖ ^ 2 : ℝ) : ℂ) := by
              have h2 : vecInner u ((vecOuter v v).mulVec u) = star (vecInner v u) * vecInner v u := by
                simp only [vecInner, vecOuter, Matrix.mulVec, dotProduct, Matrix.of_apply, star_sum, star_mul',
                  star_star, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
              rw [h2, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [hvu, Complex.ofReal_sub]
          rw [h1, Complex.le_def]
          have hcs := vecInner_cauchy_schwarz v u; rw [hv, one_mul] at hcs
          exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; linarith,
            by simp only [Complex.zero_im, Complex.ofReal_im]⟩
        have hQ1_le1 : (1 - Q1).PosSemidef := by
          have : 1 - Q1 = vecOuter v v := by dsimp [Q1]; abel
          rw [this]; exact vecOuter_posSemidef v
        have htr_Ag : (Q1 * (Sm.output Ag).mat).trace = 1 := by
          dsimp [Q1]; rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, (Sm.output Ag).trace_one]
          have h0 : (vecOuter v v * (Sm.output Ag).mat).trace = 0 := by
            have h1 : (vecOuter v v * (Sm.output Ag).mat).trace = vecInner v ((Sm.output Ag).mat.mulVec v) := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecOuter, Matrix.of_apply,
                vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [h1, hAg_orth]
          rw [h0, sub_zero]
        have htr_Dp : (Q1 * (Sm.output Dp).mat).trace.re ≤ 1 - w ^ m := by
          dsimp [Q1]; rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, (Sm.output Dp).trace_one,
            Complex.sub_re, Complex.one_re]
          have hge : w ^ m ≤ (vecOuter v v * (Sm.output Dp).mat).trace.re := by
            have hnn := (posSemidef_mul_trace_nonneg (vecOuter_posSemidef v) hDp_ge).1
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
              Complex.sub_re] at hnn
            have hvv : (vecOuter v v * vecOuter v v).trace = 1 := by
              have h1 : vecOuter v v * vecOuter v v = vecOuter v v := by
                ext i j; simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply]
                have h2 : ∑ k, v i * star (v k) * (v k * star (v j)) = (v i * star (v j)) * vecInner v v := by
                  rw [vecInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
                rw [h2, vecInner_self, hv, Complex.ofReal_one, mul_one]
              rw [h1, vecOuter_trace, vecInner_self, hv, Complex.ofReal_one]
            rw [hvv, mul_one, Complex.ofReal_re] at hnn; linarith
          linarith
        have hQ1_idem : Q1 * Q1 = Q1 := by
          have hvv : vecOuter v v * vecOuter v v = vecOuter v v := by
            ext i j; simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply]
            have h2 : ∑ r, v i * star (v r) * (v r * star (v j)) = (v i * star (v j)) * vecInner v v := by
              rw [vecInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [h2, vecInner_self, hv, Complex.ofReal_one, mul_one]
          dsimp [Q1]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hvv]; abel
        have hQk_all : ∀ j : ℕ, (kronPower Q1 j).PosSemidef ∧ (1 - kronPower Q1 j).PosSemidef ∧
            kronPower Q1 j * kronPower Q1 j = kronPower Q1 j := by
          intro j; induction j with
          | zero =>
            refine ⟨Matrix.PosSemidef.one, ?_, Matrix.one_mul 1⟩
            change (1 - 1 : Matrix (Fin (dOut_m ^ 0)) (Fin (dOut_m ^ 0)) ℂ).PosSemidef
            rw [sub_self]; exact Matrix.PosSemidef.zero
          | succ j ih =>
            refine ⟨kronMat_posSemidef ih.1 hQ1_psd, ?_, ?_⟩
            · have hsplit : (1 : Matrix (Fin (dOut_m ^ (j + 1))) (Fin (dOut_m ^ (j + 1))) ℂ) - kronPower Q1 (j + 1) =
                  kronMat (1 - kronPower Q1 j) (1 : Matrix (Fin dOut_m) (Fin dOut_m) ℂ) +
                  kronMat (kronPower Q1 j) (1 - Q1) := by
                ext u v'
                obtain ⟨a₁, b₁, rfl⟩ : ∃ a₁ b₁, u = (finProdFinEquiv (m := dOut_m ^ j) (n := dOut_m)) (a₁, b₁) :=
                  ⟨((finProdFinEquiv (m := dOut_m ^ j) (n := dOut_m)).symm u).1,
                   ((finProdFinEquiv (m := dOut_m ^ j) (n := dOut_m)).symm u).2,
                   ((finProdFinEquiv (m := dOut_m ^ j) (n := dOut_m)).apply_symm_apply u).symm⟩
                obtain ⟨a₂, b₂, rfl⟩ : ∃ a₂ b₂, v' = (finProdFinEquiv (m := dOut_m ^ j) (n := dOut_m)) (a₂, b₂) :=
                  ⟨((finProdFinEquiv (m := dOut_m ^ j) (n := dOut_m)).symm v').1,
                   ((finProdFinEquiv (m := dOut_m ^ j) (n := dOut_m)).symm v').2,
                   ((finProdFinEquiv (m := dOut_m ^ j) (n := dOut_m)).apply_symm_apply v').symm⟩
                change ((1 : Matrix (Fin (dOut_m ^ j * dOut_m)) (Fin (dOut_m ^ j * dOut_m)) ℂ) - kronMat (kronPower Q1 j) Q1)
                    (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂)) =
                  (kronMat (1 - kronPower Q1 j) (1 : Matrix (Fin dOut_m) (Fin dOut_m) ℂ) +
                    kronMat (kronPower Q1 j) (1 - Q1) : Matrix (Fin (dOut_m ^ j * dOut_m)) (Fin (dOut_m ^ j * dOut_m)) ℂ)
                    (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))
                rw [Matrix.sub_apply, Matrix.add_apply, ← kronMat_one (m := dOut_m ^ j) (n := dOut_m),
                  kronMat_finProd', kronMat_finProd', kronMat_finProd', kronMat_finProd', Matrix.sub_apply, Matrix.sub_apply]
                ring
              rw [hsplit]
              exact (kronMat_posSemidef ih.2.1 Matrix.PosSemidef.one).add (kronMat_posSemidef ih.1 hQ1_le1)
            · change kronMat (kronPower Q1 j) Q1 * kronMat (kronPower Q1 j) Q1 = kronMat (kronPower Q1 j) Q1
              rw [kronMat_mul, ih.2.2, hQ1_idem]
        let Qk := kronPower Q1 k
        have hQk_psd : Qk.PosSemidef := (hQk_all k).1
        have hQk_idem : Qk * Qk = Qk := (hQk_all k).2.2
        have htr_pow : ∀ (j : ℕ) (τ : DensityMatrix dOut_m),
            (kronPower Q1 j * (densityPower τ j).mat).trace = ((Q1 * τ.mat).trace) ^ j := by
          intro j τ; induction j with
          | zero =>
            change ((1 : Matrix (Fin (dOut_m ^ 0)) (Fin (dOut_m ^ 0)) ℂ) * 1).trace = _
            rw [Matrix.one_mul, Matrix.trace_one, Fintype.card_fin, pow_zero, pow_zero, Nat.cast_one]
          | succ j ih =>
            change (kronMat (kronPower Q1 j) Q1 * kronMat (densityPower τ j).mat τ.mat).trace = _
            rw [kronMat_mul, kronMat_trace, ih, pow_succ]
        have htr_Ag_k : (Qk * (densityPower (Sm.output Ag) k).mat).trace = 1 := by
          rw [htr_pow k, htr_Ag, one_pow]
        have htr_Dp_k : (Qk * (densityPower (Sm.output Dp) k).mat).trace.re ≤ (1 - w ^ m) ^ k := by
          have hreal : (Q1 * (Sm.output Dp).mat).trace = ((Q1 * (Sm.output Dp).mat).trace.re : ℂ) :=
            Complex.ext rfl (posSemidef_mul_trace_nonneg hQ1_psd (Sm.output Dp).posSemidef).2
          have hnn : 0 ≤ (Q1 * (Sm.output Dp).mat).trace.re := (posSemidef_mul_trace_nonneg hQ1_psd (Sm.output Dp).posSemidef).1
          rw [htr_pow k, hreal, ← Complex.ofReal_pow, Complex.ofReal_re]
          exact pow_le_pow_left₀ hnn htr_Dp k
        -- `2 * Qk - 1` has `opNorm ≤ 1`, so `traceNorm (ρ₁ - ρ₀) ≥ Tr((2 Qk - 1)(ρ₁ - ρ₀)) = 2 (1 - Tr(Qk ρ₀))`!
        have hop_le : opNorm ((2 : ℂ) • Qk - 1) ≤ 1 := by
          rw [opNorm_le_iff zero_le_one]; intro z; rw [one_pow, one_mul]
          have hunit : ((2 : ℂ) • Qk - 1)ᴴ * ((2 : ℂ) • Qk - 1) = 1 := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hQk_psd.isHermitian.eq,
              show star (2 : ℂ) = 2 by norm_num, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, hQk_idem, Matrix.one_mul, Matrix.mul_one]
            ext i j; simp; ring
          have h : (vecNormSq (((2 : ℂ) • Qk - 1).mulVec z) : ℂ) = (vecNormSq z : ℂ) := by
            rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]
          exact (by exact_mod_cast h : vecNormSq (((2 : ℂ) • Qk - 1).mulVec z) = vecNormSq z).le
        have htn_ge : 2 * (1 - (1 - w ^ m) ^ k) ≤ traceNorm ((densityPower (Sm.output Dp) k).mat - (densityPower (Sm.output Ag) k).mat) := by
          have htr_le := norm_trace_mul_le_opNorm_mul_traceNorm ((2 : ℂ) • Qk - 1)
            ((densityPower (Sm.output Ag) k).mat - (densityPower (Sm.output Dp) k).mat)
          have htr_val : (((2 : ℂ) • Qk - 1) * ((densityPower (Sm.output Ag) k).mat - (densityPower (Sm.output Dp) k).mat)).trace.re =
              2 * (1 - (Qk * (densityPower (Sm.output Dp) k).mat).trace.re) := by
            rw [sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul,
              Matrix.trace_sub, Matrix.trace_sub, htr_Ag_k, (densityPower (Sm.output Ag) k).trace_one,
              (densityPower (Sm.output Dp) k).trace_one, sub_self, sub_zero, smul_eq_mul,
              Complex.mul_re, show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl, zero_mul, sub_zero,
              Complex.sub_re, Complex.one_re]
          have hre_le : 2 * (1 - (Qk * (densityPower (Sm.output Dp) k).mat).trace.re) ≤
              traceNorm ((densityPower (Sm.output Ag) k).mat - (densityPower (Sm.output Dp) k).mat) := by
            calc 2 * (1 - (Qk * (densityPower (Sm.output Dp) k).mat).trace.re)
                = (((2 : ℂ) • Qk - 1) * ((densityPower (Sm.output Ag) k).mat - (densityPower (Sm.output Dp) k).mat)).trace.re := htr_val.symm
              _ ≤ ‖(((2 : ℂ) • Qk - 1) * ((densityPower (Sm.output Ag) k).mat - (densityPower (Sm.output Dp) k).mat)).trace‖ :=
                  (le_abs_self _).trans (Complex.abs_re_le_norm _)
              _ ≤ opNorm ((2 : ℂ) • Qk - 1) * traceNorm ((densityPower (Sm.output Ag) k).mat - (densityPower (Sm.output Dp) k).mat) := htr_le
              _ ≤ 1 * traceNorm ((densityPower (Sm.output Ag) k).mat - (densityPower (Sm.output Dp) k).mat) :=
                  mul_le_mul_of_nonneg_right hop_le (traceNorm_nonneg _)
              _ = traceNorm ((densityPower (Sm.output Ag) k).mat - (densityPower (Sm.output Dp) k).mat) := one_mul _
          have hneg : traceNorm ((densityPower (Sm.output Ag) k).mat - (densityPower (Sm.output Dp) k).mat) =
              traceNorm ((densityPower (Sm.output Dp) k).mat - (densityPower (Sm.output Ag) k).mat) := by
            rw [← neg_sub, ← neg_one_smul ℂ, traceNorm_smul, norm_neg, norm_one, one_mul]
          linarith
        unfold helstromError; rw [traceDistance_eq_half_traceNorm]; linarith
      -- Combine with monotonicity of `adaptiveError` in `n` (spending `n % m` unused queries on dummy inputs!)
      have hadap_mono : ∀ a b' : ℕ, a ≤ b' → adaptiveError Dp Ag b' ≤ adaptiveError Dp Ag a := by
        intro a b' hab
        have hstep1 : ∀ k : ℕ, adaptiveError Dp Ag (k + 1) ≤ adaptiveError Dp Ag k := fun k => by
          have hbdd : BddBelow {r : ℝ | ∃ (dO : ℕ) (S : AdaptiveStrategy 2 2 (k + 1) dO), r = helstromError (S.output Dp) (S.output Ag)} :=
            ⟨0, by rintro _ ⟨_, _, rfl⟩; exact helstromError_nonneg _ _⟩
          have hne_k : {r : ℝ | ∃ (dO : ℕ) (S : AdaptiveStrategy 2 2 k dO), r = helstromError (S.output Dp) (S.output Ag)}.Nonempty := by
            have htriv : ∀ j : ℕ, ∃ (dO : ℕ) (S : AdaptiveStrategy 2 2 j dO), True := by
              intro j; induction j with
              | zero => exact ⟨1, AdaptiveStrategy.base 1 one_pos ⟨1, Matrix.PosSemidef.one, by simp⟩, trivial⟩
              | succ j ih =>
                obtain ⟨dP, Sp, _⟩ := ih
                let prep : QuantumChannel dP (1 * 2) :=
                  { numKraus := dP
                    kraus := fun r => Matrix.of fun x i => if x = 0 ∧ i = r then 1 else 0
                    tracePreserving := by
                      ext x y; simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
                        Matrix.of_apply, Matrix.one_apply]
                      rw [Finset.sum_eq_single x]
                      · rw [Finset.sum_eq_single (0 : Fin (1 * 2))]
                        · simp [eq_comm]
                        · intro z _ hz; simp [hz]
                        · intro h0; exact absurd (Finset.mem_univ _) h0
                      · intro r _ hr; apply Finset.sum_eq_zero; intro z _; simp [Ne.symm hr]
                      · intro h0; exact absurd (Finset.mem_univ _) h0 }
                exact ⟨1 * 2, AdaptiveStrategy.step Sp 1 one_pos prep, trivial⟩
            obtain ⟨dO, S, _⟩ := htriv k; exact ⟨_, dO, S, rfl⟩
          apply le_csInf hne_k
          rintro _ ⟨dO, S, rfl⟩
          -- Append 1 dummy query on `|0⟩` keeping `S.output` untouched in `dR = dO`!
          have hdO_pos : 0 < dO := by
            by_contra h0; push Not at h0
            have htr := (S.output Dp).trace_one
            have : (S.output Dp).mat.trace = 0 := Finset.sum_eq_zero fun i _ => absurd (lt_of_lt_of_eq i.2 (Nat.le_zero.mp h0)) (Nat.not_lt_zero _)
            rw [this] at htr; exact zero_ne_one htr
          let prep : QuantumChannel dO (dO * 2) :=
            { numKraus := 1
              kraus := fun _ => Matrix.of fun x j => let px := finProdFinEquiv.symm x; if px.1 = j ∧ px.2 = 0 then 1 else 0
              tracePreserving := by
                ext x y; simp only [Matrix.sum_apply, Fin.sum_univ_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Matrix.of_apply, Matrix.one_apply]
                rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single x]
                · rw [Finset.sum_eq_single (0 : Fin 2)]
                  · simp [eq_comm]
                  · intro a _ ha; rw [Equiv.symm_apply_apply]; simp [ha]
                  · intro h0; exact absurd (Finset.mem_univ _) h0
                · intro r _ hr; apply Finset.sum_eq_zero; intro a _; rw [Equiv.symm_apply_apply]; simp [hr]
                · intro h0; exact absurd (Finset.mem_univ _) h0 }
          let S' : AdaptiveStrategy 2 2 (k + 1) (dO * 2) := AdaptiveStrategy.step S dO hdO_pos prep
          -- Tracing out the dummy qubit recovers `S.output Φ`!
          have hpt_dummy : ∀ Φ : QuantumChannel 2 2,
              Matrix.of (fun r₁ r₂ : Fin dO => ∑ a : Fin 2, (S'.output Φ).mat (finProdFinEquiv (r₁, a)) (finProdFinEquiv (r₂, a))) =
              (S.output Φ).mat := by
            intro Φ; ext r₁ r₂
            simp only [S', AdaptiveStrategy.output, applyDensity, QuantumChannel.applyMat, idTensorChannel, prep,
              Matrix.of_apply, Matrix.sum_apply, Fin.sum_univ_one]
            -- Trace over the 2nd qubit of `(I ⊗ Φ)(ρ ⊗ |0⟩⟨0|) = ρ ⊗ Φ(|0⟩⟨0|)` equals `ρ * Tr(Φ(|0⟩⟨0|)) = ρ`!
            have hprep_eq : ∀ (x y : Fin (dO * 2)),
                (Matrix.of (fun (u : Fin (dO * 2)) (j : Fin dO) => if (finProdFinEquiv.symm u).1 = j ∧ (finProdFinEquiv.symm u).2 = 0 then (1 : ℂ) else 0) *
                  (S.output Φ).mat *
                  (Matrix.of (fun (u : Fin (dO * 2)) (j : Fin dO) => if (finProdFinEquiv.symm u).1 = j ∧ (finProdFinEquiv.symm u).2 = 0 then (1 : ℂ) else 0))ᴴ) x y =
                if (finProdFinEquiv.symm x).2 = 0 ∧ (finProdFinEquiv.symm y).2 = 0 then
                  (S.output Φ).mat (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1
                else 0 := fun x y => by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
              by_cases hx : (finProdFinEquiv.symm x).2 = 0
              · by_cases hy : (finProdFinEquiv.symm y).2 = 0
                · rw [if_pos ⟨hx, hy⟩, Finset.sum_eq_single (finProdFinEquiv.symm y).1]
                  · rw [Finset.sum_eq_single (finProdFinEquiv.symm x).1]
                    · simp only [hx, hy, and_self, ↓reduceIte, one_mul, star_one, mul_one]
                    · intro j _ hj; simp only [Ne.symm hj, false_and, ↓reduceIte, zero_mul]
                    · intro h0; exact absurd (Finset.mem_univ _) h0
                  · intro j _ hj; simp only [Ne.symm hj, false_and, ↓reduceIte, star_zero, mul_zero]
                  · intro h0; exact absurd (Finset.mem_univ _) h0
                · rw [if_neg (by tauto)]; apply Finset.sum_eq_zero; intro j _
                  simp only [hy, and_false, ↓reduceIte, star_zero, mul_zero]
              · rw [if_neg (by tauto)]; apply Finset.sum_eq_zero; intro j _
                simp only [hx, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero]
            have hcollapse : ∀ (K : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2),
                (kronMat (1 : Matrix (Fin dO) (Fin dO) ℂ) K *
                  (Matrix.of (fun (u : Fin (dO * 2)) (j : Fin dO) => if (finProdFinEquiv.symm u).1 = j ∧ (finProdFinEquiv.symm u).2 = 0 then (1 : ℂ) else 0) *
                    (S.output Φ).mat *
                    (Matrix.of (fun (u : Fin (dO * 2)) (j : Fin dO) => if (finProdFinEquiv.symm u).1 = j ∧ (finProdFinEquiv.symm u).2 = 0 then (1 : ℂ) else 0))ᴴ) *
                  (kronMat (1 : Matrix (Fin dO) (Fin dO) ℂ) K)ᴴ)
                  (finProdFinEquiv (r₁, a)) (finProdFinEquiv (r₂, a)) =
                (S.output Φ).mat r₁ r₂ * (K a 0 * star (K a 0)) := fun K a => by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hprep_eq]
              rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
              · rw [Finset.sum_eq_single (0 : Fin 2)]
                · rw [kronMat_finProd', Matrix.one_apply_eq, one_mul, ← Equiv.sum_comp finProdFinEquiv,
                    Fintype.sum_prod_type, Finset.sum_eq_single r₁]
                  · rw [Finset.sum_eq_single (0 : Fin 2)]
                    · rw [kronMat_finProd', Matrix.one_apply_eq, one_mul]; simp; ring
                    · intro b _ hb; simp [hb]
                    · intro h0; exact absurd (Finset.mem_univ _) h0
                  · intro r' _ hr'; apply Finset.sum_eq_zero; intro b _
                    rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
                  · intro h0; exact absurd (Finset.mem_univ _) h0
                · intro b _ hb; simp [hb]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              · intro r' _ hr'; apply Finset.sum_eq_zero; intro b _
                rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, star_zero, mul_zero]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            simp_rw [hcollapse]
            rw [Finset.sum_comm]
            have htp : ∑ i : Fin Φ.numKraus, ∑ a : Fin 2, Φ.kraus i a 0 * star (Φ.kraus i a 0) = 1 := by
              have h := congrFun (congrFun Φ.tracePreserving 0) 0
              simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
              rw [← h]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
            simp_rw [← Finset.mul_sum]
            change (S.output Φ).mat r₁ r₂ * (∑ i : Fin Φ.numKraus, ∑ a : Fin 2, Φ.kraus i a 0 * star (Φ.kraus i a 0)) = _
            rw [htp, mul_one]
          -- Data processing under partial trace of the 2nd qubit gives `helstromError (S'.output Dp) (S'.output Ag) ≤ helstromError (S.output Dp) (S.output Ag)`!
          have hdp : helstromError (S'.output Dp) (S'.output Ag) ≤ helstromError (S.output Dp) (S.output Ag) := by
            let eSwap : Fin (2 * dO) ≃ Fin (dO * 2) :=
              (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).trans finProdFinEquiv
            have hpt_swap : partialTraceA (Matrix.submatrix ((S'.output Dp).mat - (S'.output Ag).mat) eSwap eSwap) =
                (S.output Dp).mat - (S.output Ag).mat := by
              rw [← hpt_dummy Dp, ← hpt_dummy Ag]
              ext r₁ r₂
              simp only [partialTraceA, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.of_apply]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              have h1 : eSwap ⟨a.1 * dO + r₁.1, by have := a.2; have := r₁.2; nlinarith⟩ = finProdFinEquiv (r₁, a) := by
                rw [finProdFinEquiv_eq_mk a r₁]; simp [eSwap]
              have h2 : eSwap ⟨a.1 * dO + r₂.1, by have := a.2; have := r₂.2; nlinarith⟩ = finProdFinEquiv (r₂, a) := by
                rw [finProdFinEquiv_eq_mk a r₂]; simp [eSwap]
              rw [h1, h2]
            have htn_le := traceNorm_partialTraceA_le (Matrix.submatrix ((S'.output Dp).mat - (S'.output Ag).mat) eSwap eSwap)
            have htn_sub : traceNorm (Matrix.submatrix ((S'.output Dp).mat - (S'.output Ag).mat) eSwap eSwap) =
                traceNorm ((S'.output Dp).mat - (S'.output Ag).mat) := by
              let P : Matrix (Fin (2 * dO)) (Fin (dO * 2)) ℂ := Matrix.of fun i j => if j = eSwap i then 1 else 0
              have hP_iso : Pᴴ * P = 1 := by
                ext x y; simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
                rw [Finset.sum_eq_single (eSwap.symm x)]
                · simp [eq_comm]
                · intro i _ hi; have : x ≠ eSwap i := fun h => hi (eSwap.symm_apply_eq.mpr h).symm; simp [this]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              have hP_uni : P * Pᴴ = 1 := by
                ext i j; simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
                rw [Finset.sum_eq_single (eSwap i)]
                · simp [eSwap.injective.eq_iff, eq_comm]
                · intro x _ hx; simp [hx]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              have hsub_eq : Matrix.submatrix ((S'.output Dp).mat - (S'.output Ag).mat) eSwap eSwap =
                  P * ((S'.output Dp).mat - (S'.output Ag).mat) * Pᴴ := by
                ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply]
                rw [Finset.sum_eq_single (eSwap j)]
                · rw [Finset.sum_eq_single (eSwap i)]
                  · simp
                  · intro x _ hx; simp [hx]
                  · intro h0; exact absurd (Finset.mem_univ _) h0
                · intro x _ hx; simp [hx]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              -- Cast `2 * dO = dO * 2` via `eSwap`? Actually `traceNorm_left_right_unitary` works on square `UL, UR`;
              -- even simpler: `helstromError_submatrix` ALREADY proves `helstromError` is invariant!
              have hP_sub : helstromError (⟨Matrix.submatrix (S'.output Dp).mat eSwap eSwap, (S'.output Dp).posSemidef.submatrix eSwap, by
                    have : (Matrix.submatrix (S'.output Dp).mat eSwap eSwap).trace = (S'.output Dp).mat.trace := by
                      simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
                      exact Equiv.sum_comp eSwap (fun x => (S'.output Dp).mat x x)
                    rw [this, (S'.output Dp).trace_one]⟩ : DensityMatrix (2 * dO))
                  (⟨Matrix.submatrix (S'.output Ag).mat eSwap eSwap, (S'.output Ag).posSemidef.submatrix eSwap, by
                    have : (Matrix.submatrix (S'.output Ag).mat eSwap eSwap).trace = (S'.output Ag).mat.trace := by
                      simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
                      exact Equiv.sum_comp eSwap (fun x => (S'.output Ag).mat x x)
                    rw [this, (S'.output Ag).trace_one]⟩ : DensityMatrix (2 * dO)) =
                  helstromError (S'.output Dp) (S'.output Ag) :=
                helstromError_submatrix eSwap _ _ (S'.output Dp) (S'.output Ag) rfl rfl
              unfold helstromError at hP_sub; simp_rw [traceDistance_eq_half_traceNorm] at hP_sub
              change traceNorm (Matrix.submatrix (S'.output Dp).mat eSwap eSwap - Matrix.submatrix (S'.output Ag).mat eSwap eSwap) = _
              linarith
            rw [hpt_swap, htn_sub] at htn_le
            unfold helstromError; simp_rw [traceDistance_eq_half_traceNorm]; linarith
          exact (csInf_le hbdd ⟨dO * 2, S', rfl⟩).trans hdp
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact (hstep1 _).trans ih
      have hadap_n_le : ∀ n : ℕ, adaptiveError Dp Ag n ≤ (1 / 2 : ℝ) * (1 - w ^ m) ^ (n / m) := by
        intro n
        let k := n / m
        have hkm_le : m * k ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self n m
        obtain ⟨dO, Qk, eK, hQk⟩ := hpow_pur k
        have hbdd : BddBelow {r : ℝ | ∃ (dO' : ℕ) (S : AdaptiveStrategy 2 2 (m * k) dO'), r = helstromError (S.output Dp) (S.output Ag)} :=
          ⟨0, by rintro _ ⟨_, _, rfl⟩; exact helstromError_nonneg _ _⟩
        have hhel_eq : helstromError (Qk.toStrategy.output Dp) (Qk.toStrategy.output Ag) =
            helstromError (densityPower (Sm.output Dp) k) (densityPower (Sm.output Ag) k) :=
          (helstromError_submatrix eK (densityPower (Sm.output Dp) k) (densityPower (Sm.output Ag) k)
            (Qk.toStrategy.output Dp) (Qk.toStrategy.output Ag) (hQk Dp).symm (hQk Ag).symm).symm
        calc adaptiveError Dp Ag n ≤ adaptiveError Dp Ag (m * k) := hadap_mono (m * k) n hkm_le
          _ ≤ helstromError (Qk.toStrategy.output Dp) (Qk.toStrategy.output Ag) := csInf_le hbdd ⟨dO, Qk.toStrategy, rfl⟩
          _ = helstromError (densityPower (Sm.output Dp) k) (densityPower (Sm.output Ag) k) := hhel_eq
          _ ≤ (1 / 2 : ℝ) * (1 - w ^ m) ^ k := hhel_k k
      -- Take `liminf` as `n → ∞`!
      have h1mw_pos : 0 < 1 - w ^ m := by linarith [pow_lt_one₀ hw_pos.le hw_lt1 (by omega : m ≠ 0)]
      have h1mw_lt1 : 1 - w ^ m < 1 := by linarith [pow_pos hw_pos m]
      have hlog_neg : Real.log (1 - w ^ m) < 0 := Real.log_neg h1mw_pos h1mw_lt1
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          (((Real.log 2 / (n : ℝ) + ((n / m : ℕ) : ℝ) / (n : ℝ) * (-Real.log (1 - w ^ m))) : ℝ) : EReal) ≤
          negLogEReal (adaptiveError Dp Ag n) / (n : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hpos_rhs : 0 < (1 / 2 : ℝ) * (1 - w ^ m) ^ (n / m) := by positivity
        have h1 : negLogEReal ((1 / 2 : ℝ) * (1 - w ^ m) ^ (n / m)) ≤ negLogEReal (adaptiveError Dp Ag n) := by
          unfold negLogEReal
          by_cases ha0 : adaptiveError Dp Ag n ≤ 0
          · simp [ha0]
          · simp only [ha0, not_le.mpr hpos_rhs, ↓reduceIte]
            exact EReal.coe_le_coe_iff.mpr (neg_le_neg (Real.log_le_log (lt_of_not_ge ha0) (hadap_n_le n)))
        rw [negLogEReal, if_neg (not_le.mpr hpos_rhs)] at h1
        have hdiv := EReal.div_le_div_right_of_nonneg (show (0 : EReal) ≤ (n : EReal) by exact_mod_cast Nat.zero_le n) h1
        have hlog : -Real.log ((1 / 2 : ℝ) * (1 - w ^ m) ^ (n / m)) / (n : ℝ) =
            Real.log 2 / (n : ℝ) + ((n / m : ℕ) : ℝ) / (n : ℝ) * (-Real.log (1 - w ^ m)) := by
          rw [Real.log_mul (by norm_num) (pow_pos h1mw_pos _).ne', Real.log_pow, one_div, Real.log_inv]
          field_simp [hn_pos.ne']; ring
        have hcast : (((-Real.log ((1 / 2 : ℝ) * (1 - w ^ m) ^ (n / m)) : ℝ) : EReal)) / (n : EReal) =
            (((Real.log 2 / (n : ℝ) + ((n / m : ℕ) : ℝ) / (n : ℝ) * (-Real.log (1 - w ^ m))) : ℝ) : EReal) := by
          rw [show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div, hlog]
        rwa [hcast] at hdiv
      have hdiv_lim : Filter.Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / (m : ℝ))) := by
        -- `1 / m - 1 / n ≤ (n / m) / n ≤ 1 / m`
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by have h : Filter.Tendsto (fun n : ℕ => 1 / (m : ℝ) - 1 / (n : ℝ)) Filter.atTop (nhds (1 / (m : ℝ) - 0)) :=
                tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
              rwa [sub_zero] at h)
          tendsto_const_nhds ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have hmod : n < (n / m + 1) * m := by
            have := Nat.div_add_mod n m; have := Nat.mod_lt n (by omega : 0 < m); nlinarith
          have hmod_r : (n : ℝ) < (((n / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hmod
          rw [sub_le_iff_le_add', ← add_div, le_div_iff₀ hn_pos]
          have h1 : 1 / (m : ℝ) * (n : ℝ) = (n : ℝ) / (m : ℝ) := by ring
          rw [h1, div_le_iff₀ hm_rpos]; linarith
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have hle : (n / m) * m ≤ n := Nat.div_mul_le_self n m
          have hle_r : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
          rw [div_le_div_iff₀ hn_pos hm_rpos]; linarith
      have hlim : Filter.Tendsto (fun n : ℕ => (((Real.log 2 / (n : ℝ) + ((n / m : ℕ) : ℝ) / (n : ℝ) * (-Real.log (1 - w ^ m))) : ℝ) : EReal))
          Filter.atTop (nhds (((-(1 / (m : ℝ)) * Real.log (1 - w ^ m) : ℝ) : EReal))) := by
        have hreal : Filter.Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ) + ((n / m : ℕ) : ℝ) / (n : ℝ) * (-Real.log (1 - w ^ m)))
            Filter.atTop (nhds (0 + (1 / (m : ℝ)) * (-Real.log (1 - w ^ m)))) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (hdiv_lim.mul tendsto_const_nhds)
        rw [show (0 : ℝ) + 1 / (m : ℝ) * -Real.log (1 - w ^ m) = -(1 / (m : ℝ)) * Real.log (1 - w ^ m) by ring] at hreal
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
      have hli := Filter.liminf_le_liminf hev
      rwa [hlim.liminf_eq] at hli
    -- (3d) Elementary Bernoulli bound `1 - w^m ≤ m (1 - w) = 3 m p / 4` → `(1/m) ln(4 / (3 m p)) ≤ -(1/m) ln(1 - w^m)`
    have hbern : (((1 / (m : ℝ)) * Real.log (4 / (3 * (m : ℝ) * p)) : ℝ) : EReal) ≤ lowerAdapExponent Dp Ag := by
      have h1mw_le : 1 - w ^ m ≤ (m : ℝ) * (1 - w) := by
        have hpow : ∀ k : ℕ, 1 - (k : ℝ) * (1 - w) ≤ w ^ k := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, Nat.cast_add, Nat.cast_one]
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ k by positivity) (show 0 ≤ (1 - w) ^ 2 by positivity)]
        linarith [hpow m]
      have h1mw_pos : 0 < 1 - w ^ m := by linarith [pow_lt_one₀ hw_pos.le hw_lt1 (by omega : m ≠ 0)]
      have h3mp : (m : ℝ) * (1 - w) = 3 * (m : ℝ) * p / 4 := by dsimp [w]; ring
      rw [h3mp] at h1mw_le
      have hlog_le : Real.log (1 - w ^ m) ≤ Real.log (3 * (m : ℝ) * p / 4) := Real.log_le_log h1mw_pos h1mw_le
      have hlog_inv : -Real.log (3 * (m : ℝ) * p / 4) = Real.log (4 / (3 * (m : ℝ) * p)) := by
        rw [Real.log_div (by positivity) (by norm_num), Real.log_div (by norm_num) (by positivity)]; ring
      have hineq : (1 / (m : ℝ)) * Real.log (4 / (3 * (m : ℝ) * p)) ≤ -(1 / (m : ℝ)) * Real.log (1 - w ^ m) := by
        rw [← hlog_inv]; nlinarith [one_div_pos.mpr hm_rpos]
      exact (EReal.coe_le_coe_iff.mpr hineq).trans hadap_lb
    -- (3e) Strict separation when `1 - w^m < (w b²)^m`
    have hsep : 1 - w ^ m < (w * b ^ 2) ^ m → upperParExponent Dp Ag < lowerAdapExponent Dp Ag := fun hlt => by
      have h1mw_pos : 0 < 1 - w ^ m := by linarith [pow_lt_one₀ hw_pos.le hw_lt1 (by omega : m ≠ 0)]
      have hlog := Real.log_lt_log h1mw_pos hlt
      rw [Real.log_pow] at hlog
      have hstrict : -Real.log (w * b ^ 2) < -(1 / (m : ℝ)) * Real.log (1 - w ^ m) := by
        have h1 : -(1 / (m : ℝ)) * Real.log (1 - w ^ m) = (-Real.log (1 - w ^ m)) / (m : ℝ) := by ring
        rw [h1, lt_div_iff₀ hm_rpos]; linarith
      exact lt_of_le_of_lt hpar_ub (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hstrict) hadap_lb)
    exact ⟨hpar_ub, hadap_lb, hadap_ub, hbern, hsep⟩

set_option maxHeartbeats 800000 in
/-- Part 3 of Theorem 5: `p ↓ 0` parallel limits equal `-2 ln b`. -/
private lemma theorem5_limits (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let b := Real.sqrt (1 - γ)
    let Ag := amplitudeDampingChannel γ hγ0.le hγ1.le
    Filter.Tendsto (fun p : ℝ => if h : 0 < p ∧ p ≤ 1 then lowerParExponent (depolarizingChannelPaper p h.1.le h.2) Ag else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((-2 * Real.log b : ℝ) : EReal))) ∧
    Filter.Tendsto (fun p : ℝ => if h : 0 < p ∧ p ≤ 1 then upperParExponent (depolarizingChannelPaper p h.1.le h.2) Ag else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((-2 * Real.log b : ℝ) : EReal))) := by
  intro b Ag
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_lt1 : b < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hb2 : b ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have hmain_p := theorem5_posNoise γ hγ0 hγ1
  · -- Lower bound for every `p ∈ (0, 1]` and `s ∈ (0, 1)` via product probe `|1⟩^{⊗ n}`!
    have hpar_lb_s : ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1),
        (((-Real.log ((1 - p / 2) ^ s * (b ^ 2) ^ (1 - s) + (p / 2) ^ s * (1 - b ^ 2) ^ (1 - s)) : ℝ) : EReal)) ≤
        lowerParExponent (depolarizingChannelPaper p hp0.le hp1) Ag := by
      intro p hp0 hp1 s hs0 hs1
      let Dp := depolarizingChannelPaper p hp0.le hp1
      let ρ1 : DensityMatrix (1 * 2) := ⟨Matrix.diagonal fun x : Fin (1 * 2) => if x = ⟨1, by omega⟩ then (1 : ℂ) else 0, by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun z => ?_⟩
        change 0 ≤ ∑ i : Fin 2, star (z i) * ∑ j : Fin 2,
          Matrix.diagonal (fun x : Fin 2 => if x = 1 then (1 : ℂ) else 0) i j * z j
        simp only [Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, zero_ne_one, zero_mul, mul_zero, zero_add, one_mul]
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
        exact Complex.le_def.mpr ⟨by simp [Complex.normSq_nonneg], by simp⟩,
        by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
      let σ0 := applyDensity (idTensorChannel 1 Dp) ρ1
      let σ1 := applyDensity (idTensorChannel 1 Ag) ρ1
      have hσ0 : σ0.mat = Matrix.diagonal fun x : Fin (1 * 2) =>
          if x = ⟨0, by omega⟩ then ((p / 2 : ℝ) : ℂ) else ((1 - p / 2 : ℝ) : ℂ) := by
        have hact := depolarizing_action_formula p hp0.le hp1 1 ρ1.mat
        change (idTensorChannel 1 Dp).applyMat ρ1.mat = _
        rw [hact]; ext x y; fin_cases x <;> fin_cases y <;> (
          simp [ρ1, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.of_apply,
            Fin.sum_univ_two, kronMat, finProdFinEquiv]
          try (push_cast; ring))
      have hσ1 : σ1.mat = Matrix.diagonal fun x : Fin (1 * 2) =>
          if x = ⟨0, by omega⟩ then ((1 - b ^ 2 : ℝ) : ℂ) else ((b ^ 2 : ℝ) : ℂ) := by
        have hsg2 : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hγ0.le]
        have hb2c : (Real.sqrt (1 - γ) : ℂ) ^ 2 = 1 - (γ : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith), Complex.ofReal_sub, Complex.ofReal_one]
        ext x y
        obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, x = finProdFinEquiv (r₁, a₁) :=
          ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
        obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, y = finProdFinEquiv (r₂, a₂) :=
          ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
        have hr1 : r₁ = 0 := Subsingleton.elim r₁ 0
        have hr2 : r₂ = 0 := Subsingleton.elim r₂ 0
        subst hr1 hr2
        have hcollapse : ∀ (K : Matrix (Fin 2) (Fin 2) ℂ),
            (kronMat (1 : Matrix (Fin 1) (Fin 1) ℂ) K * ρ1.mat * (kronMat (1 : Matrix (Fin 1) (Fin 1) ℂ) K)ᴴ)
              (finProdFinEquiv ((0 : Fin 1), a₁)) (finProdFinEquiv ((0 : Fin 1), a₂)) =
            K a₁ 1 * star (K a₂ 1) := fun K => by
          have h1eq : finProdFinEquiv ((0 : Fin 1), (1 : Fin 2)) = (1 : Fin (1 * 2)) :=
            Fin.ext (by simp [finProdFinEquiv])
          have hinner : ∑ j : Fin (1 * 2),
              kronMat (1 : Matrix (Fin 1) (Fin 1) ℂ) K (finProdFinEquiv ((0 : Fin 1), a₁)) j *
                ρ1.mat j (finProdFinEquiv ((0 : Fin 1), (1 : Fin 2))) = K a₁ 1 := by
            rw [Finset.sum_eq_single (finProdFinEquiv ((0 : Fin 1), (1 : Fin 2)))]
            · rw [kronMat_finProd', Matrix.one_apply_eq, one_mul, h1eq]; simp [ρ1]
            · intro z _ hz
              have hne : z ≠ (1 : Fin (1 * 2)) := by rwa [← h1eq]
              simp [ρ1, Matrix.diagonal_apply, hne]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_eq_single (finProdFinEquiv ((0 : Fin 1), (1 : Fin 2)))]
          · rw [kronMat_finProd', Matrix.one_apply_eq, one_mul (K a₂ 1), hinner]
          · intro w _ hw
            apply mul_eq_zero_of_left; apply Finset.sum_eq_zero; intro z _
            have hne : w ≠ (1 : Fin (1 * 2)) := by rwa [← h1eq]
            by_cases hzw : z = w
            · subst hzw; simp [ρ1, hne]
            · simp [ρ1, hzw]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        simp only [σ1, applyDensity, QuantumChannel.applyMat, idTensorChannel, Ag, amplitudeDampingChannel,
          Matrix.sum_apply]
        change ∑ c : Fin 2, _ = _
        rw [Fin.sum_univ_two, hcollapse, hcollapse]
        fin_cases a₁ <;> fin_cases a₂ <;> (
          simp [finProdFinEquiv, hsg2, hb2]
          try (rw [← sq]; exact hb2c)
          try (push_cast; ring))
      -- Both `densityPower σ0 n` and `densityPower σ1 n` are diagonal with nonnegative real entries,
      -- so `helstromError (σ0^{⊗ n}) (σ1^{⊗ n}) = (1/2) ∑_x min(a_x, b_x) ≤ (1/2) ∑_x a_x^s b_x^(1-s) = (1/2) Q_s^n`!
      let Qs : ℝ := (1 - p / 2) ^ s * (b ^ 2) ^ (1 - s) + (p / 2) ^ s * (1 - b ^ 2) ^ (1 - s)
      have hQs_pos : 0 < Qs := by
        dsimp [Qs]
        have h1 : 0 < (1 - p / 2) ^ s * (b ^ 2) ^ (1 - s) := mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (sq_pos_of_pos hb_pos) _)
        have h2 : 0 ≤ (p / 2) ^ s * (1 - b ^ 2) ^ (1 - s) := mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by nlinarith [hb2]) _)
        linarith
      have hdiag_hel : ∀ n : ℕ, helstromError (densityPower σ0 n) (densityPower σ1 n) ≤ (1 / 2 : ℝ) * Qs ^ n := by
        intro n
        -- Build explicit nonnegative real diagonal vectors `d0, d1 : Fin ((1 * 2) ^ n) → ℝ`
        have hex_diag : ∀ k : ℕ, ∃ (d0 d1 : Fin ((1 * 2) ^ k) → ℝ),
            (∀ x, 0 ≤ d0 x ∧ 0 ≤ d1 x) ∧
            (densityPower σ0 k).mat = Matrix.diagonal (fun x => (d0 x : ℂ)) ∧
            (densityPower σ1 k).mat = Matrix.diagonal (fun x => (d1 x : ℂ)) ∧
            ∑ x, (d0 x) ^ s * (d1 x) ^ (1 - s) = Qs ^ k := by
          intro k; induction k with
          | zero =>
            refine ⟨fun _ => 1, fun _ => 1, fun _ => ⟨zero_le_one, zero_le_one⟩, ?_, ?_, ?_⟩
            · ext i j; have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using i.2))
              have hj : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using j.2))
              subst hi hj; simp [densityPower]
            · ext i j; have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using i.2))
              have hj : j = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using j.2))
              subst hi hj; simp [densityPower]
            · rw [pow_zero, Finset.sum_eq_single ⟨0, by simp⟩]
              · simp [Real.one_rpow]
              · intro x _ hx; exfalso; apply hx; exact Fin.ext (Nat.lt_one_iff.mp (by simpa using x.2))
              · intro h0; exact absurd (Finset.mem_univ _) h0
          | succ k ih =>
            obtain ⟨d0, d1, hnn, hM0, hM1, hsum_k⟩ := ih
            let c0 : Fin (1 * 2) → ℝ := fun x => if x = ⟨0, by omega⟩ then p / 2 else 1 - p / 2
            let c1 : Fin (1 * 2) → ℝ := fun x => if x = ⟨0, by omega⟩ then 1 - b ^ 2 else b ^ 2
            let d0' : Fin ((1 * 2) ^ (k + 1)) → ℝ := fun x =>
              let px := (finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).symm x; d0 px.1 * c0 px.2
            let d1' : Fin ((1 * 2) ^ (k + 1)) → ℝ := fun x =>
              let px := (finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).symm x; d1 px.1 * c1 px.2
            have hc0_nn : ∀ x, 0 ≤ c0 x := fun x => by dsimp [c0]; split_ifs <;> linarith
            have hc1_nn : ∀ x, 0 ≤ c1 x := fun x => by dsimp [c1]; split_ifs <;> nlinarith [hb2]
            refine ⟨d0', d1', fun x => ⟨mul_nonneg (hnn _).1 (hc0_nn _), mul_nonneg (hnn _).2 (hc1_nn _)⟩, ?_, ?_, ?_⟩
            · ext x y
              obtain ⟨a₁, b₁, rfl⟩ : ∃ a₁ b₁, x = (finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)) (a₁, b₁) :=
                ⟨((finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).symm x).1,
                 ((finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).symm x).2,
                 ((finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).apply_symm_apply x).symm⟩
              obtain ⟨a₂, b₂, rfl⟩ : ∃ a₂ b₂, y = (finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)) (a₂, b₂) :=
                ⟨((finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).symm y).1,
                 ((finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).symm y).2,
                 ((finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).apply_symm_apply y).symm⟩
              change kronMat (densityPower σ0 k).mat σ0.mat (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂)) =
                Matrix.diagonal (fun x : Fin ((1 * 2) ^ k * (1 * 2)) => (d0' x : ℂ)) (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))
              rw [kronMat_finProd', hM0, hσ0]
              by_cases heq : (finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)) (a₁, b₁) = finProdFinEquiv (a₂, b₂)
              · have hp' := finProdFinEquiv.injective heq
                have ha : a₁ = a₂ := congrArg Prod.fst hp'; have hb' : b₁ = b₂ := congrArg Prod.snd hp'
                subst ha hb'
                simp only [Matrix.diagonal_apply_eq, d0', Equiv.symm_apply_apply, c0, Complex.ofReal_mul]
                split_ifs <;> rfl
              · rw [Matrix.diagonal_apply_ne _ heq]
                by_cases ha : a₁ = a₂
                · have hb' : b₁ ≠ b₂ := fun h => heq (by rw [ha, h])
                  simp [Matrix.diagonal_apply_ne _ hb']
                · simp [Matrix.diagonal_apply_ne _ ha]
            · ext x y
              obtain ⟨a₁, b₁, rfl⟩ : ∃ a₁ b₁, x = (finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)) (a₁, b₁) :=
                ⟨((finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).symm x).1,
                 ((finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).symm x).2,
                 ((finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).apply_symm_apply x).symm⟩
              obtain ⟨a₂, b₂, rfl⟩ : ∃ a₂ b₂, y = (finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)) (a₂, b₂) :=
                ⟨((finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).symm y).1,
                 ((finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).symm y).2,
                 ((finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)).apply_symm_apply y).symm⟩
              change kronMat (densityPower σ1 k).mat σ1.mat (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂)) =
                Matrix.diagonal (fun x : Fin ((1 * 2) ^ k * (1 * 2)) => (d1' x : ℂ)) (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂))
              rw [kronMat_finProd', hM1, hσ1]
              by_cases heq : (finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)) (a₁, b₁) = finProdFinEquiv (a₂, b₂)
              · have hp' := finProdFinEquiv.injective heq
                have ha : a₁ = a₂ := congrArg Prod.fst hp'; have hb' : b₁ = b₂ := congrArg Prod.snd hp'
                subst ha hb'
                simp only [Matrix.diagonal_apply_eq, d1', Equiv.symm_apply_apply, c1, Complex.ofReal_mul]
                split_ifs <;> rfl
              · rw [Matrix.diagonal_apply_ne _ heq]
                by_cases ha : a₁ = a₂
                · have hb' : b₁ ≠ b₂ := fun h => heq (by rw [ha, h])
                  simp [Matrix.diagonal_apply_ne _ hb']
                · simp [Matrix.diagonal_apply_ne _ ha]
            · conv_rhs => rw [pow_succ, ← hsum_k]
              change ∑ x : Fin ((1 * 2) ^ k * (1 * 2)), (d0' x) ^ s * (d1' x) ^ (1 - s) = _
              rw [← Equiv.sum_comp (finProdFinEquiv (m := (1 * 2) ^ k) (n := 1 * 2)), Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              have h1 : ∑ x : Fin (1 * 2), (c0 x) ^ s * (c1 x) ^ (1 - s) = Qs := by
                rw [Fin.sum_univ_two]; simp [c0, c1, Qs, add_comm]
              rw [← h1, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [d0', d1']; rw [Equiv.symm_apply_apply,
                Real.mul_rpow (hnn a).1 (hc0_nn x), Real.mul_rpow (hnn a).2 (hc1_nn x)]; ring
        obtain ⟨d0, d1, hnn, hM0, hM1, hsum_n⟩ := hex_diag n
        have htn : traceNorm ((densityPower σ0 n).mat - (densityPower σ1 n).mat) = ∑ x, |d0 x - d1 x| := by
          have hdiff : (densityPower σ0 n).mat - (densityPower σ1 n).mat = Matrix.diagonal (fun x => ((d0 x - d1 x : ℝ) : ℂ)) := by
            rw [hM0, hM1]; ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hdiff]
          have hsq : (Matrix.diagonal (fun x => ((d0 x - d1 x : ℝ) : ℂ)))ᴴ * Matrix.diagonal (fun x => ((d0 x - d1 x : ℝ) : ℂ)) =
              Matrix.diagonal (fun x => (((|d0 x - d1 x| ^ 2 : ℝ)) : ℂ)) := by
            ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
            by_cases hij : i = j
            · subst hij; rw [Finset.sum_eq_single i]
              · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, sq_abs, Complex.ofReal_pow]
              · intro k _ hk; simp only [if_neg hk, if_neg (Ne.symm hk), mul_zero, zero_mul]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · rw [if_neg hij]; apply Finset.sum_eq_zero; intro k _
              by_cases hki : k = i
              · subst hki; simp [hij]
              · simp [hki, Ne.symm hki]
          have hD_psd : (Matrix.diagonal (fun x => ((|d0 x - d1 x| : ℝ) : ℂ))).PosSemidef := by
            rw [Matrix.posSemidef_iff_dotProduct_mulVec]
            refine ⟨?_, fun z => ?_⟩
            · ext i j
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij, Ne.symm hij]
            simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.star_apply, ite_mul, zero_mul,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            refine Finset.sum_nonneg fun x _ => ?_
            have hmul : star (z x) * (((|d0 x - d1 x| : ℝ) : ℂ) * z x) =
                (((|d0 x - d1 x| : ℝ) * Complex.normSq (z x) : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul, ← Complex.mul_conj, ← Complex.star_def]; ring
            rw [hmul]; exact ofReal_nonneg_complex (mul_nonneg (abs_nonneg _) (Complex.normSq_nonneg _))
          have hsqrt : CFC.sqrt ((Matrix.diagonal (fun x => ((d0 x - d1 x : ℝ) : ℂ)))ᴴ * Matrix.diagonal (fun x => ((d0 x - d1 x : ℝ) : ℂ))) =
              Matrix.diagonal (fun x => ((|d0 x - d1 x| : ℝ) : ℂ)) := by
            refine (CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self _))
              (Matrix.nonneg_iff_posSemidef.mpr hD_psd)).mpr ?_
            rw [hsq]; ext i j; simp only [Matrix.mul_apply, Matrix.diagonal_apply]
            by_cases hij : i = j
            · subst hij; rw [Finset.sum_eq_single i]
              · simp only [↓reduceIte, ← Complex.ofReal_mul, ← sq, Complex.ofReal_pow]
              · intro k _ hk; simp only [if_neg hk, mul_zero]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · rw [if_neg hij]; apply Finset.sum_eq_zero; intro k _
              by_cases hki : k = i
              · subst hki; simp [hij]
              · simp [hki, Ne.symm hki]
          unfold traceNorm; rw [hsqrt]; simp [Matrix.trace, Matrix.diag]
        have hsum0 : ∑ x, d0 x = 1 := by
          have h := congrArg Complex.re (densityPower σ0 n).trace_one
          rw [hM0] at h; simpa [Matrix.trace, Matrix.diag] using h
        have hsum1 : ∑ x, d1 x = 1 := by
          have h := congrArg Complex.re (densityPower σ1 n).trace_one
          rw [hM1] at h; simpa [Matrix.trace, Matrix.diag] using h
        have hhel_eq : helstromError (densityPower σ0 n) (densityPower σ1 n) = (1 / 2 : ℝ) * ∑ x, min (d0 x) (d1 x) := by
          unfold helstromError; rw [traceDistance_eq_half_traceNorm, htn]
          have hmin : ∑ x, min (d0 x) (d1 x) = 1 - (1 / 2 : ℝ) * ∑ x, |d0 x - d1 x| := by
            have hterm : ∀ x, min (d0 x) (d1 x) = (1 / 2 : ℝ) * (d0 x + d1 x - |d0 x - d1 x|) := fun x => by
              rcases le_total (d0 x) (d1 x) with h | h
              · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
              · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
            simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum0, hsum1]; ring
          rw [hmin]
        rw [hhel_eq, ← hsum_n]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
        -- `min a b ≤ a^s * b^(1-s)` for `a, b ≥ 0`, `s ∈ (0, 1)`
        have ha := (hnn x).1; have hb' := (hnn x).2
        rcases le_total (d0 x) (d1 x) with h | h
        · rw [min_eq_left h]
          calc d0 x = (d0 x) ^ s * (d0 x) ^ (1 - s) := by
                by_cases ha0 : d0 x = 0
                · rw [ha0, Real.zero_rpow hs0.ne', zero_mul]
                · rw [← Real.rpow_add (lt_of_le_of_ne ha (Ne.symm ha0)), add_sub_cancel, Real.rpow_one]
            _ ≤ (d0 x) ^ s * (d1 x) ^ (1 - s) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha h (by linarith)) (Real.rpow_nonneg ha s)
        · rw [min_eq_right h]
          calc d1 x = (d1 x) ^ s * (d1 x) ^ (1 - s) := by
                by_cases hb0 : d1 x = 0
                · rw [hb0, Real.zero_rpow hs0.ne', zero_mul]
                · rw [← Real.rpow_add (lt_of_le_of_ne hb' (Ne.symm hb0)), add_sub_cancel, Real.rpow_one]
            _ ≤ (d0 x) ^ s * (d1 x) ^ (1 - s) :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb' h hs0.le) (Real.rpow_nonneg hb' (1 - s))
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          (((Real.log 2 / (n : ℝ) + (-Real.log Qs)) : ℝ) : EReal) ≤
          negLogEReal (parallelError Dp Ag n) / (n : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hpe_le : parallelError Dp Ag n ≤ (1 / 2 : ℝ) * Qs ^ n :=
          (parallelError_le_iid (by norm_num : 0 < 1) Dp Ag ρ1 n).trans (hdiag_hel n)
        have hpos_rhs : 0 < (1 / 2 : ℝ) * Qs ^ n := by positivity
        have h1 : negLogEReal ((1 / 2 : ℝ) * Qs ^ n) ≤ negLogEReal (parallelError Dp Ag n) := by
          unfold negLogEReal
          by_cases ha0 : parallelError Dp Ag n ≤ 0
          · simp [ha0]
          · simp only [ha0, not_le.mpr hpos_rhs, ↓reduceIte]
            exact EReal.coe_le_coe_iff.mpr (neg_le_neg (Real.log_le_log (lt_of_not_ge ha0) hpe_le))
        rw [negLogEReal, if_neg (not_le.mpr hpos_rhs)] at h1
        have hdiv := EReal.div_le_div_right_of_nonneg (show (0 : EReal) ≤ (n : EReal) by exact_mod_cast Nat.zero_le n) h1
        have hlog : -Real.log ((1 / 2 : ℝ) * Qs ^ n) / (n : ℝ) = Real.log 2 / (n : ℝ) + (-Real.log Qs) := by
          rw [Real.log_mul (by norm_num) (pow_pos hQs_pos n).ne', Real.log_pow, one_div, Real.log_inv]
          field_simp [hn_pos.ne']; ring
        have hcast : (((-Real.log ((1 / 2 : ℝ) * Qs ^ n) : ℝ) : EReal)) / (n : EReal) =
            (((Real.log 2 / (n : ℝ) + (-Real.log Qs)) : ℝ) : EReal) := by
          rw [show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div, hlog]
        rwa [hcast] at hdiv
      have hlim : Filter.Tendsto (fun n : ℕ => (((Real.log 2 / (n : ℝ) + (-Real.log Qs)) : ℝ) : EReal))
          Filter.atTop (nhds (((-Real.log Qs : ℝ) : EReal))) := by
        have hreal : Filter.Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ) + (-Real.log Qs))
            Filter.atTop (nhds (0 + (-Real.log Qs))) :=
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
        rw [zero_add] at hreal
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
      have hli := Filter.liminf_le_liminf hev
      rwa [hlim.liminf_eq] at hli
    -- Sandwich `lowerParExponent ≤ upperParExponent` between `L_s(p) → -(1-s) 2 ln b` and `-ln((1-3p/4) b^2) → -2 ln b`!
    have htend_both : ∀ (f : ℝ → EReal),
        (∀ p (hp0 : 0 < p) (hp1 : p ≤ 1),
          lowerParExponent (depolarizingChannelPaper p hp0.le hp1) Ag ≤ f p ∧
          f p ≤ upperParExponent (depolarizingChannelPaper p hp0.le hp1) Ag) →
        Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (((-2 * Real.log b : ℝ) : EReal))) := by
      intro f hf
      rw [tendsto_order]
      constructor
      · intro a ha
        -- `a < (-2 ln b : EReal)`, so pick `ε > 0` with `a < (-2 ln b - ε : EReal)`
        have hex_r : ∃ r : ℝ, a < (r : EReal) ∧ r < -2 * Real.log b := by
          cases a with
          | bot => exact ⟨-2 * Real.log b - 1, EReal.bot_lt_coe _, by linarith⟩
          | top => exact absurd ha (not_lt_of_ge le_top)
          | coe x =>
            rw [EReal.coe_lt_coe_iff] at ha
            exact ⟨(x + (-2 * Real.log b)) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
        obtain ⟨r, ha_r, hr_lt⟩ := hex_r
        have hneglog_pos : 0 < -2 * Real.log b := by
          have := Real.log_neg hb_pos hb_lt1; linarith
        -- Pick `s ∈ (0, 1)` small enough that `r < (1 - s) * (-2 ln b)`
        let gap := -2 * Real.log b - r
        have hgap : 0 < gap := by dsimp [gap]; linarith
        let s : ℝ := min (1 / 2) (gap / (2 * (-2 * Real.log b)))
        have hs0 : 0 < s := lt_min (by norm_num) (div_pos hgap (by positivity))
        have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hrs : r < (1 - s) * (-2 * Real.log b) := by
          have hs_le : s ≤ gap / (2 * (-2 * Real.log b)) := min_le_right _ _
          have hmul : s * (2 * (-2 * Real.log b)) ≤ gap := (le_div_iff₀ (by positivity)).mp hs_le
          dsimp [gap] at hmul; linarith
        -- As `p ↓ 0`, `-ln((1-p/2)^s (b^2)^(1-s) + (p/2)^s (1-b^2)^(1-s)) → (1-s)(-2 ln b) > r`
        have htend_s : Filter.Tendsto
            (fun p : ℝ => -Real.log ((1 - p / 2) ^ s * (b ^ 2) ^ (1 - s) + (p / 2) ^ s * (1 - b ^ 2) ^ (1 - s)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - s) * (-2 * Real.log b))) := by
          have h1 : Filter.Tendsto (fun p : ℝ => (1 - p / 2) ^ s * (b ^ 2) ^ (1 - s) + (p / 2) ^ s * (1 - b ^ 2) ^ (1 - s))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 : ℝ) ^ s * (b ^ 2) ^ (1 - s) + (0 : ℝ) ^ s * (1 - b ^ 2) ^ (1 - s))) := by
            have hc1 : Continuous (fun p : ℝ => (1 - p / 2) ^ s * (b ^ 2) ^ (1 - s)) :=
              ((Real.continuous_rpow_const hs0.le).comp (continuous_const.sub (continuous_id.div_const 2))).mul continuous_const
            have hc2 : Continuous (fun p : ℝ => (p / 2) ^ s * (1 - b ^ 2) ^ (1 - s)) :=
              ((Real.continuous_rpow_const hs0.le).comp (continuous_id.div_const 2)).mul continuous_const
            have hc : Continuous (fun p : ℝ => (1 - p / 2) ^ s * (b ^ 2) ^ (1 - s) + (p / 2) ^ s * (1 - b ^ 2) ^ (1 - s)) :=
              hc1.add hc2
            have hlim0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            simpa using hlim0
          simp only [Real.one_rpow, one_mul, Real.zero_rpow hs0.ne', zero_mul, add_zero] at h1
          have hpos_lim : 0 < (b ^ 2) ^ (1 - s) := Real.rpow_pos_of_pos (sq_pos_of_pos hb_pos) _
          have h2 := (Real.continuousAt_log hpos_lim.ne').tendsto.comp h1 |>.neg
          have hval : -Real.log ((b ^ 2) ^ (1 - s)) = (1 - s) * (-2 * Real.log b) := by
            rw [Real.log_rpow (sq_pos_of_pos hb_pos), Real.log_pow]; push_cast; ring
          rwa [hval] at h2
        have hev_s := htend_s.eventually (lt_mem_nhds hrs)
        have hev_Ioc : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < p ∧ p ≤ 1 := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with p hp1 hp2
          exact ⟨hp1, hp2.le⟩
        filter_upwards [hev_s, hev_Ioc] with p hp_s ⟨hp0, hp1⟩
        exact lt_of_lt_of_le ha_r ((EReal.coe_le_coe_iff.mpr hp_s.le).trans
          ((hpar_lb_s p hp0 hp1 s hs0 hs1).trans (hf p hp0 hp1).1))
      · intro c hc
        have hex_r : ∃ r : ℝ, -2 * Real.log b < r ∧ (r : EReal) < c := by
          cases c with
          | bot => exact absurd hc (not_lt_of_ge bot_le)
          | top => exact ⟨-2 * Real.log b + 1, by linarith, EReal.coe_lt_top _⟩
          | coe x =>
            rw [gt_iff_lt, EReal.coe_lt_coe_iff] at hc
            exact ⟨(x + (-2 * Real.log b)) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
        obtain ⟨r, hr_gt, hr_c⟩ := hex_r
        have htend_u : Filter.Tendsto (fun p : ℝ => -Real.log ((1 - 3 * p / 4) * b ^ 2))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 * Real.log b)) := by
          have h1 : Filter.Tendsto (fun p : ℝ => (1 - 3 * p / 4) * b ^ 2)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (b ^ 2)) := by
            have hc : Continuous (fun p : ℝ => (1 - 3 * p / 4) * b ^ 2) :=
              (continuous_const.sub ((continuous_const.mul continuous_id).div_const 4)).mul continuous_const
            simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
          have h2 := (Real.continuousAt_log (sq_pos_of_pos hb_pos).ne').tendsto.comp h1 |>.neg
          have hval : -Real.log (b ^ 2) = -2 * Real.log b := by rw [Real.log_pow]; push_cast; ring
          rwa [hval] at h2
        have hev_u := htend_u.eventually (gt_mem_nhds hr_gt)
        have hev_Ioc : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < p ∧ p ≤ 1 := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with p hp1 hp2
          exact ⟨hp1, hp2.le⟩
        filter_upwards [hev_u, hev_Ioc] with p hp_u ⟨hp0, hp1⟩
        exact lt_of_le_of_lt ((hf p hp0 hp1).2.trans ((hmain_p p hp0 hp1).1.trans (EReal.coe_le_coe_iff.mpr hp_u.le))) hr_c
    have hlu : ∀ (N₀ N₁ : QuantumChannel 2 2), lowerParExponent N₀ N₁ ≤ upperParExponent N₀ N₁ :=
      fun _ _ => Filter.liminf_le_limsup
    exact ⟨htend_both _ (fun p hp0 hp1 => by rw [dif_pos ⟨hp0, hp1⟩]; exact ⟨le_rfl, hlu _ _⟩),
           htend_both _ (fun p hp0 hp1 => by rw [dif_pos ⟨hp0, hp1⟩]; exact ⟨hlu _ _, le_rfl⟩)⟩

/-- **Theorem 5 (`thm:dep-ad-sep`, Eqs. 39–41)**:
    Diverging qubit-to-qubit adaptive separation for `(D_p, A_γ)` (`γ ∈ (0, 1)`, `p ∈ (0, 1]`):
    (a) `upperParExponent ≤ -ln(w b²)`, `-(1/m) ln(1 - w^m) ≤ lowerAdapExponent ≤ upperAdapExponent ≤ ln(4/p)`;
    (b) `1 - w^m < (w b²)^m → upperParExponent < lowerAdapExponent`;
    (c) `p ↓ 0` limits `lowerParExponent, upperParExponent → -2 ln b`,
        `(1/m) ln(4 / (3 m p)) ≤ lowerAdapExponent ≤ upperAdapExponent ≤ ln(4/p)`,
        and at `p = 0`, `m` is the exact minimum number of adaptive queries for zero-error discrimination. -/
theorem theorem5 (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let b := Real.sqrt (1 - γ)
    let φ := Real.arcsin ((1 - b) / (1 + b))
    let m := Nat.ceil (Real.pi / (2 * φ))
    let Ag := amplitudeDampingChannel γ hγ0.le hγ1.le
    -- (a) & (b) & quantitative (c) for every `p ∈ (0, 1]`
    (∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1),
      let Dp := depolarizingChannelPaper p hp0.le hp1
      let w := 1 - 3 * p / 4
      upperParExponent Dp Ag ≤ ((-Real.log (w * b ^ 2) : ℝ) : EReal) ∧
      (((-(1 / (m : ℝ)) * Real.log (1 - w ^ m) : ℝ) : EReal)) ≤ lowerAdapExponent Dp Ag ∧
      upperAdapExponent Dp Ag ≤ ((Real.log (4 / p) : ℝ) : EReal) ∧
      (((1 / (m : ℝ)) * Real.log (4 / (3 * (m : ℝ) * p)) : ℝ) : EReal) ≤ lowerAdapExponent Dp Ag ∧
      (1 - w ^ m < (w * b ^ 2) ^ m → upperParExponent Dp Ag < lowerAdapExponent Dp Ag)) ∧
    -- (c) `p ↓ 0` parallel limit equals `-2 ln b`
    (Filter.Tendsto (fun p : ℝ => if h : 0 < p ∧ p ≤ 1 then lowerParExponent (depolarizingChannelPaper p h.1.le h.2) Ag else 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (((-2 * Real.log b : ℝ) : EReal))) ∧
     Filter.Tendsto (fun p : ℝ => if h : 0 < p ∧ p ≤ 1 then upperParExponent (depolarizingChannelPaper p h.1.le h.2) Ag else 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (((-2 * Real.log b : ℝ) : EReal)))) ∧
    -- (c) Exact zero-noise `m`-query optimality at `p = 0`
    (adaptiveError Ag (idChannel 2) m = 0 ∧
     ∀ n : ℕ, n < m → 0 < adaptiveError Ag (idChannel 2) n) :=
  ⟨theorem5_posNoise γ hγ0 hγ1, theorem5_limits γ hγ0 hγ1, theorem5_zeroNoise γ hγ0 hγ1⟩

/-- Both scalar programs in Theorem 4 attain their minima, also on the
boundary where the strict-convexity argument does not apply. -/
theorem theorem4_attainment (p γ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let Dp := depolarizingChannelPaper p hp0 hp1
    let Ag := amplitudeDampingChannel γ hγ0 hγ1
    IsLeast (Set.range (depAdObj p γ)) (amortizedRootFidelity Dp Ag) ∧
    IsLeast (depAdObj p γ '' Set.Icc 0 1) (channelRootFidelity Dp Ag) := by
  intro Dp Ag
  have red := depAd_transferMap_traceNorm p γ hp0 hp1 hγ0 hγ1
  have form := theorem4_a p γ hp0 hp1 hγ0 hγ1
  have lo : ∀ x, amortizedRootFidelity Dp Ag ≤ depAdObj p γ x := by
    intro x
    rw [form.1]
    refine csInf_le ?_ ⟨x, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    unfold depAdObj
    positivity
  have loc : ∀ x ∈ Set.Icc (0 : ℝ) 1, channelRootFidelity Dp Ag ≤ depAdObj p γ x := by
    intro x hx
    rw [form.2.1]
    refine csInf_le ?_ ⟨x, hx, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    unfold depAdObj
    positivity
  obtain ⟨_, ⟨X, hX, he⟩, _⟩ := theorem1_primal (by decide : 0 < 2) Dp Ag
  obtain ⟨_, ⟨ρ, hρ⟩⟩ := theorem1_channelFidelity (by decide : 0 < 2) Dp Ag
  have hx0 : 0 ≤ (ρ.mat 1 1).re := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 (Pi.single 1 1)
    rw [Complex.le_def] at h; simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h.1
  have hx1 : (ρ.mat 1 1).re ≤ 1 := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 (Pi.single 0 1)
    rw [Complex.le_def] at h
    have h0 : 0 ≤ (ρ.mat 0 0).re := by simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h.1
    have htr := congrArg Complex.re ρ.trace_one
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr; linarith
  refine ⟨⟨⟨(X 1 1).re, le_antisymm ((red.2 X hX).trans he.le) (lo _)⟩, ?_⟩,
    ⟨⟨(ρ.mat 1 1).re, ⟨hx0, hx1⟩,
      le_antisymm ((red.2 ρ.mat ρ.trace_one).trans hρ.le) (loc _ ⟨hx0, hx1⟩)⟩, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact lo x
  · rintro _ ⟨x, h, rfl⟩
    exact loc x h

end InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff


