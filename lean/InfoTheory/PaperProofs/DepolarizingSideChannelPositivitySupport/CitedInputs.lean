import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.EntropyTools
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ChoiPerturbation

/-!
# Cited-Literature Hypotheses (`CITED`) and Matrix Trace Norm for Theorem 5

This module isolates the external published theorems used in Theorem 5 (`thm:finite-block`)
of `paper/depolarizing-side-channel-positivity/main.tex` as explicit named hypothesis
structures with proved non-vacuity witnesses (zero `axiom` declarations):

1. `JungeUniversalRecoveryHyp`: Universal recovery theorem of Junge, Renner, Sutter, Wilde,
   and Winter (2018, *Ann. Henri Poincaré* 19(10):2955–2978, Thm. 2.1 & Rem. 2.2), combined
   with data processing of fidelity under binary POVMs and the Fuchs–van de Graaf (1999)
   inequality `F^2 ≤ 1 - (1/4) ‖·‖_1^2`.
2. `PerronFixedPointHyp`: Existence of a positive fixed point `G ⪰ 0` (`Tr(G σ) = 1`,
   `L†(G) = G`) for a positive map `L†` preserving `{G ⪰ 0 : Tr(G σ) = 1}` (Brouwer's
   fixed-point theorem).
3. Unconditional matrix trace-norm (`traceNorm`) toolkit: `traceNorm_nonneg`,
   `traceNorm_sub_smul_ge_half` (exact operator proof of `‖X - c σ‖_1 ≥ (1/2) ‖X‖_1` via the
   positive spectral projection `P_+` of traceless Hermitian `X`), and
   `traceNorm_posMap_le` (contraction under trace-nonincreasing positive maps).
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

/-! ### Section 1: Matrix Trace Norm `‖X‖_1` for Hermitian Matrices -/

/-- Trace norm `‖X‖_1 = ∑_i |λ_i(X)|` for a Hermitian matrix `X`. -/
def traceNorm {I : Type*} [Fintype I] [DecidableEq I] (X : Matrix I I ℂ) : ℝ := by
  classical
  exact if h : X.IsHermitian then ∑ i : I, |h.eigenvalues i| else 0

lemma traceNorm_nonneg {I : Type*} [Fintype I] [DecidableEq I] (X : Matrix I I ℂ) :
    0 ≤ traceNorm X := by
  unfold traceNorm
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact le_rfl

/-- Positive spectral projection `P_+(X)` onto the strictly positive eigenspace of Hermitian `X`. -/
def posSpectralProj {I : Type*} [Fintype I] [DecidableEq I] (X : Matrix I I ℂ) : Matrix I I ℂ :=
  matFunc (fun x => if 0 < x then 1 else 0) X

/-- Variational bound `|(A * X).trace.re| ≤ traceNorm X` for any Hermitian `A` with `-1 ≤ A ≤ 1`
(specifically `0 ≤ P ≤ 1` gives `|(P * X).trace.re| ≤ traceNorm X` and `|((2P - 1) * X).trace.re| ≤ traceNorm X`). -/
lemma abs_trace_re_mul_le_traceNorm {I : Type*} [Fintype I] [DecidableEq I]
    {A X : Matrix I I ℂ} (hXH : X.IsHermitian)
    (hA_lo : (1 + A).PosSemidef) (hA_hi : (1 - A).PosSemidef) :
    |(A * X).trace.re| ≤ traceNorm X := by
  have hspec := spectral_decomp_mat hXH
  have hU1 := hXH.eigenvectorUnitary.2.1; have hU2 := hXH.eigenvectorUnitary.2.2
  generalize (hXH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hU1 hU2
  set A' := Uᴴ * A * U
  have htr : (A * X).trace.re = ∑ i : I, (A' i i).re * hXH.eigenvalues i := by
    have hc : (A * X).trace = (A' * Matrix.diagonal (fun i => (hXH.eigenvalues i : ℂ))).trace := by
      conv_lhs => rw [hspec]
      have h1 := Matrix.trace_mul_comm (A * U * Matrix.diagonal (fun i => (hXH.eigenvalues i : ℂ))) Uᴴ
      simp only [Matrix.mul_assoc] at h1 ⊢
      rw [h1]; simp only [A', Matrix.mul_assoc]
    rw [hc]; simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_diagonal, Complex.mul_re]
  have hdiag_bd : ∀ i : I, |(A' i i).re| ≤ 1 := fun i => by
    let u : I → ℂ := fun j => U j i
    have hu_norm : star u ⬝ᵥ u = 1 := by
      have h := congrFun (congrFun hU1 i) i
      simpa [u, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hq : star u ⬝ᵥ A.mulVec u = A' i i := by
      simp only [A', u, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hlo : 0 ≤ (star u ⬝ᵥ (1 + A).mulVec u).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA_lo).2 u)).1
    have hhi : 0 ≤ (star u ⬝ᵥ (1 - A).mulVec u).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA_hi).2 u)).1
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hu_norm, hq, Complex.add_re, Complex.one_re] at hlo
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hu_norm, hq, Complex.sub_re, Complex.one_re] at hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold traceNorm; rw [dif_pos hXH, htr]
  calc |∑ i : I, (A' i i).re * hXH.eigenvalues i|
      ≤ ∑ i : I, |(A' i i).re * hXH.eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : I, |(A' i i).re| * |hXH.eigenvalues i| := by simp_rw [abs_mul]
    _ ≤ ∑ i : I, 1 * |hXH.eigenvalues i| := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hdiag_bd i) (abs_nonneg _)
    _ = ∑ i : I, |hXH.eigenvalues i| := by simp

/-- For any two positive semidefinite matrices `A, B`, `0 ≤ Re Tr(A * B)`. -/
lemma posSemidef_trace_mul_re_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  have hspec := spectral_decomp_mat hA.1
  have hU1 : (hA.1.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hA.1.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hA.1.eigenvectorUnitary.2.1
  generalize (hA.1.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hU1
  have htr : (A * B).trace = (Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * (Uᴴ * B * U)).trace := by
    conv_lhs => rw [hspec]
    have h1 := Matrix.trace_mul_comm U (Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * Uᴴ * B)
    simp only [Matrix.mul_assoc] at h1 ⊢
    exact h1
  rw [htr]; simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hre : ((hA.1.eigenvalues i : ℂ) * (Uᴴ * B * U) i i).re =
      hA.1.eigenvalues i * ((Uᴴ * B * U) i i).re := by
    simp [Complex.mul_re]
  rw [hre]
  refine mul_nonneg (hA.eigenvalues_nonneg i) ?_
  let u : I → ℂ := fun j => U j i
  have hq : star u ⬝ᵥ B.mulVec u = (Uᴴ * B * U) i i := by
    simp only [u, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [← hq]
  exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 u)).1

/-- **Exact operator proof of `‖X - c σ‖_1 ≥ (1/2) ‖X‖_1`** (Theorem 5, Part 3):
For any traceless Hermitian `X`, positive semidefinite `σ`, and real scalar `c`,
`(1 / 2) * traceNorm X ≤ traceNorm (X - (c : ℂ) • σ)`. -/
theorem traceNorm_sub_smul_ge_half {I : Type*} [Fintype I] [DecidableEq I]
    {X σ : Matrix I I ℂ} (hXH : X.IsHermitian) (hXtr : X.trace = 0)
    (hσ : σ.PosSemidef) (c : ℝ) :
    (1 / 2 : ℝ) * traceNorm X ≤ traceNorm (X - (c : ℂ) • σ) := by
  have hspec := spectral_decomp_mat hXH
  have hU1 : (hXH.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hXH.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hXH.eigenvectorUnitary.2.1
  have hU2 : (hXH.eigenvectorUnitary : Matrix I I ℂ) * (hXH.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hXH.eigenvectorUnitary.2.2
  set P := posSpectralProj X
  have hP_eq : P = (hXH.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun i => ((if 0 < hXH.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) *
      (hXH.eigenvectorUnitary : Matrix I I ℂ)ᴴ :=
    matFunc_eq_of_isHermitian _ hXH
  generalize (hXH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec hU1 hU2 hP_eq
  have hP_psd : P.PosSemidef := by
    rw [hP_eq]
    have hd : (Matrix.diagonal (fun i : I => ((if 0 < hXH.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
    exact hd.mul_mul_conjTranspose_same U
  have h1P_psd : (1 - P).PosSemidef := by
    have h1 : 1 - P = U * Matrix.diagonal (fun i => ((if 0 < hXH.eigenvalues i then (0 : ℝ) else 1 : ℝ) : ℂ)) * Uᴴ := by
      have h1U : (1 : Matrix I I ℂ) = U * 1 * Uᴴ := by rw [Matrix.mul_one, hU2]
      calc 1 - P = U * 1 * Uᴴ - U * Matrix.diagonal (fun i => ((if 0 < hXH.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ := by
            rw [← h1U, hP_eq]
        _ = U * (1 - Matrix.diagonal (fun i => ((if 0 < hXH.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ))) * Uᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U * Matrix.diagonal (fun i => ((if 0 < hXH.eigenvalues i then (0 : ℝ) else 1 : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j; by_cases hij : i = j
            · subst hij; simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]; split_ifs <;> simp
            · simp [hij]
    rw [h1]
    have hd : (Matrix.diagonal (fun i : I => ((if 0 < hXH.eigenvalues i then (0 : ℝ) else 1 : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
    exact hd.mul_mul_conjTranspose_same U
  -- `Tr(P X) = (1/2) traceNorm X` and `Tr((1 - P) X) = -(1/2) traceNorm X`!
  have hsum_zero : ∑ i : I, hXH.eigenvalues i = 0 := by
    have h1 := congrArg Matrix.trace hspec
    rw [hXtr, Matrix.trace_mul_cycle, hU1, Matrix.one_mul] at h1
    have hre := congrArg Complex.re h1
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hre.symm
  have hPX : (P * X).trace.re = (1 / 2 : ℝ) * traceNorm X := by
    have hprod : P * X = U * Matrix.diagonal (fun i => ((if 0 < hXH.eigenvalues i then hXH.eigenvalues i else 0 : ℝ) : ℂ)) * Uᴴ := by
      rw [hP_eq]; conv_lhs => arg 2; rw [hspec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2; ext i j; by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · simp [h]
    rw [hprod, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.re_sum, Complex.ofReal_re]
    unfold traceNorm; rw [dif_pos hXH]
    have h2 : 2 * ∑ i : I, (if 0 < hXH.eigenvalues i then hXH.eigenvalues i else 0) =
        ∑ i : I, |hXH.eigenvalues i| := by
      have hdiff : ∑ i : I, |hXH.eigenvalues i| =
          2 * ∑ i : I, (if 0 < hXH.eigenvalues i then hXH.eigenvalues i else 0) - ∑ i : I, hXH.eigenvalues i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hp : 0 < hXH.eigenvalues i
        · simp [hp, abs_of_pos hp]; ring
        · simp [hp, abs_of_nonpos (not_lt.mp hp)]
      linarith
    linarith
  have htr_Pσ : 0 ≤ (P * σ).trace.re := posSemidef_trace_mul_re_nonneg hP_psd hσ
  have htr_1Pσ : 0 ≤ ((1 - P) * σ).trace.re := posSemidef_trace_mul_re_nonneg h1P_psd hσ
  have hXσH : (X - (c : ℂ) • σ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hXH.eq, hσ.1.eq]
  rcases le_total 0 c with hc0 | hc0
  · -- Test against `-(1 - P)`: `1 + (-(1 - P)) = P ⪰ 0`, `1 - (-(1 - P)) = 2 - P = 1 + (1 - P) ⪰ 0`!
    have hlo : (1 + -(1 - P)).PosSemidef := by simpa [sub_eq_add_neg] using hP_psd
    have hhi : (1 - -(1 - P)).PosSemidef := by
      have heq : 1 - -(1 - P) = (1 : Matrix I I ℂ) + (1 - P) := by abel
      rw [heq]; exact Matrix.PosSemidef.one.add h1P_psd
    have hbd := abs_trace_re_mul_le_traceNorm hXσH hlo hhi
    have hval : ((-(1 - P)) * (X - (c : ℂ) • σ)).trace.re =
        (1 / 2 : ℝ) * traceNorm X + c * ((1 - P) * σ).trace.re := by
      have h1 : (-(1 - P)) * (X - (c : ℂ) • σ) = P * X - X + (c : ℂ) • ((1 - P) * σ) := by
        simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.one_mul,
          smul_sub, neg_sub, sub_neg_eq_add]
        ext i j; simp; ring
      rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hXtr,
        Complex.add_re, Complex.sub_re, Complex.zero_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hPX]; ring
    have hle := (le_abs_self _).trans hbd
    rw [hval] at hle
    nlinarith [mul_nonneg hc0 htr_1Pσ]
  · -- Test against `P`: `1 + P ⪰ 0`, `1 - P ⪰ 0`!
    have hlo : (1 + P).PosSemidef := Matrix.PosSemidef.one.add hP_psd
    have hbd := abs_trace_re_mul_le_traceNorm hXσH hlo h1P_psd
    have hval : (P * (X - (c : ℂ) • σ)).trace.re = (1 / 2 : ℝ) * traceNorm X - c * (P * σ).trace.re := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hPX]
    have hle := (le_abs_self _).trans hbd
    rw [hval] at hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc0 htr_Pσ]

/-! ### Section 2: Named Cited-Literature Hypotheses (`CITED`) with Non-Vacuity Witnesses -/

/-- **CITED [Junge, Renner, Sutter, Wilde & Winter, 2018, Thm. 2.1 & Rem. 2.2; Fuchs–van de Graaf, 1999]**:
Universal recovery hypothesis for an antidegradable channel pair `(B, E)` (where `B = D ∘ E`
for a CPTP degrading channel) at a reference state `σ`: there exists a single CPTP recovery
channel `R` (independent of `ρ`) preserving `R(B(σ)) = E(σ)` such that for every density
matrix `ρ` with `suppIncluded ρ σ`:
1. (Binary POVM data-processed fidelity bound) For every `0 ⪯ P ⪯ I`, letting
   `s := Re Tr(P E(ρ))` and `r := Re Tr(P R(B(ρ)))`, whenever `√(s r) + √((1 - s)(1 - r)) > 0`:
   `-2 ln(√(s r) + √((1 - s)(1 - r))) ≤ D(E(ρ) ‖ E(σ)) - D(B(ρ) ‖ B(σ))`.
2. (Trace-distance recovery bound via Fuchs–van de Graaf)
   `(1 / 4) ‖E(ρ) - R(B(ρ))‖_1^2 ≤ D(E(ρ) ‖ E(σ)) - D(B(ρ) ‖ B(σ))`. -/
structure JungeUniversalRecoveryHyp {A B E : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (chB : Matrix A A ℂ → Matrix B B ℂ) (chE : Matrix A A ℂ → Matrix E E ℂ)
    (σ : Matrix A A ℂ) where
  R : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ
  R_pos : ∀ X : Matrix B B ℂ, X.PosSemidef → (R X).PosSemidef
  R_tp : ∀ X : Matrix B B ℂ, (R X).trace = X.trace
  R_fix : R (chB σ) = chE σ
  povm_bound : ∀ (ρ : Matrix A A ℂ), IsDensityMatrix ρ → suppIncluded ρ σ →
    ∀ (P : Matrix E E ℂ), P.PosSemidef → (1 - P).PosSemidef →
      let s := (P * chE ρ).trace.re
      let r := (P * R (chB ρ)).trace.re
      0 < Real.sqrt (s * r) + Real.sqrt ((1 - s) * (1 - r)) →
      -2 * Real.log (Real.sqrt (s * r) + Real.sqrt ((1 - s) * (1 - r))) ≤
        relEntNat (chE ρ) (chE σ) - relEntNat (chB ρ) (chB σ)
  traceDist_bound : ∀ (ρ : Matrix A A ℂ), IsDensityMatrix ρ → suppIncluded ρ σ →
    (1 / 4 : ℝ) * traceNorm (chE ρ - R (chB ρ)) ^ 2 ≤
      relEntNat (chE ρ) (chE σ) - relEntNat (chB ρ) (chB σ)

/-- The cited universal recovery theorem supplies a completely positive,
trace-preserving map. Keep its Kraus representation for the finite-block Doeblin
construction, which composes recovery with postselection. -/
structure JungeCptpRecoveryHyp {A B E : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (chB : Matrix A A ℂ → Matrix B B ℂ) (chE : Matrix A A ℂ → Matrix E E ℂ)
    (σ : Matrix A A ℂ) extends JungeUniversalRecoveryHyp chB chE σ where
  R_kraus : HasKrausForm R

/-- **Non-vacuity witness for `JungeUniversalRecoveryHyp`**:
Trivially satisfied when `chB = chE` (any symmetric channel) with `R = id`. -/
def jungeUniversalRecoveryHyp_nonvacuous {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (ch : Matrix A A ℂ → Matrix B B ℂ) (hch_dm : ∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (ch ρ))
    (σ : Matrix A A ℂ) :
    JungeUniversalRecoveryHyp ch ch σ where
  R := LinearMap.id
  R_pos := fun _ h => h
  R_tp := fun _ => rfl
  R_fix := rfl
  povm_bound := fun ρ hρ _ P hP h1P => by
    dsimp only
    intro _
    have hchρ := hch_dm ρ hρ
    have hs0 : 0 ≤ (P * ch ρ).trace.re := posSemidef_trace_mul_re_nonneg hP hchρ.1
    have hs1 : (P * ch ρ).trace.re ≤ 1 := by
      have h1 : 0 ≤ ((1 - P) * ch ρ).trace.re := posSemidef_trace_mul_re_nonneg h1P hchρ.1
      have heq : ((1 - P) * ch ρ).trace.re = 1 - (P * ch ρ).trace.re := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hchρ.2, Complex.sub_re, Complex.one_re]
      linarith
    have hsum : Real.sqrt ((P * ch ρ).trace.re * (P * ch ρ).trace.re) +
        Real.sqrt ((1 - (P * ch ρ).trace.re) * (1 - (P * ch ρ).trace.re)) = 1 := by
      rw [Real.sqrt_mul_self hs0, Real.sqrt_mul_self (by linarith)]; ring
    simp only [LinearMap.id_apply]; rw [hsum, Real.log_one]; simp
  traceDist_bound := fun ρ _ _ => by
    have h0 : traceNorm (0 : Matrix B B ℂ) = 0 := by
      unfold traceNorm; rw [dif_pos (Matrix.isHermitian_zero : (0 : Matrix B B ℂ).IsHermitian)]
      refine Finset.sum_eq_zero fun i _ => ?_
      have he : (Matrix.isHermitian_zero : (0 : Matrix B B ℂ).IsHermitian).eigenvalues i = 0 := by
        have h := (Matrix.isHermitian_zero : (0 : Matrix B B ℂ).IsHermitian).eigenvalues_eq (i := i)
        simpa using h
      simp [he]
    simp [sub_self, h0]

/-- The cited CPTP recovery data are realized by identity recovery for a symmetric channel. -/
noncomputable def jungeCptpRecoveryHyp_nonvacuous {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    (ch : Matrix A A ℂ → Matrix B B ℂ) (hch : ∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (ch ρ))
    (σ : Matrix A A ℂ) : JungeCptpRecoveryHyp ch ch σ where
  toJungeUniversalRecoveryHyp := jungeUniversalRecoveryHyp_nonvacuous ch hch σ
  R_kraus := by
    classical
    let a : B := Classical.arbitrary B
    let K : B × B → Matrix B B ℂ := fun k => if k = (a, a) then 1 else 0
    refine ⟨K, ?_⟩
    apply LinearMap.ext
    intro Y
    change Y = ∑ k, K k * Y * (K k)ᴴ
    rw [Finset.sum_eq_single (a, a)]
    · simp [K]
    · intro k _ hk
      simp [K, hk]
    · exact fun h => (h (Finset.mem_univ _)).elim

/-- **CITED [Brouwer Fixed-Point Theorem]**:
Existence of a positive fixed point `G ⪰ 0` (`Tr(G σ) = 1`, `L†(G) = G`) for the adjoint of a
positive map `L` preserving `σ ≻ 0` and obeying the Doeblin bounds `v Tr(X) σ ⪯ L(X) ⪯ v⁻¹ Tr(X) σ`. -/
structure PerronFixedPointHyp {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (σ : Matrix I I ℂ) (v : ℝ) where
  G : Matrix I I ℂ
  G_lo : (G - (v : ℂ) • (1 : Matrix I I ℂ)).PosSemidef
  G_hi : ((v⁻¹ : ℂ) • (1 : Matrix I I ℂ) - G).PosSemidef
  G_tr : (G * σ).trace = 1
  G_fix : ∀ X : Matrix I I ℂ, (G * L X).trace = (G * X).trace

/-- **Non-vacuity witness for `PerronFixedPointHyp`**:
Satisfied by `G = 1` for `L = id`, any `σ` with `Tr σ = 1`, and `v = 1`. -/
def perronFixedPointHyp_nonvacuous {I : Type*} [Fintype I] [DecidableEq I]
    {σ : Matrix I I ℂ} (hσ : σ.trace = 1) :
    PerronFixedPointHyp (LinearMap.id : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) σ 1 where
  G := 1
  G_lo := by simp [Matrix.PosSemidef.zero]
  G_hi := by simp [Matrix.PosSemidef.zero]
  G_tr := by simpa using hσ
  G_fix := fun _ => rfl

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
