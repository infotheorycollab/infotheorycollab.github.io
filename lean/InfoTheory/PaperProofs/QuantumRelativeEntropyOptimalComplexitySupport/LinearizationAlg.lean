import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Sandwich
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.MatrixStability
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.RareBlock

/-! Operational Stage-1 / Stage-2 analysis and polynomial-time sample complexity
of the non-commuting linearization algorithm (Theorem 1(c)). -/
noncomputable section
open Matrix Finset Real MeasureTheory InfoTheory
open InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.LinearizationAlg
open Recovery (Op Hist power)
open Product RareBlock

variable {r : ℕ}
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "J" => Set.Ioi (0 : ℝ)

/-- Binary-POVM variance transfer (Eq. (binary-povm-transfer)):
for any `0 ≤ A ≤ M • 1` (`M > 0`) and any two density matrices `τ, τ0`,
`Tr(A τ) ≤ 2 Tr(A τ0) + 4 (1 - F(τ0, τ)) M`. -/
theorem binary_povm_transfer (τ τ0 : DensityMatrix r) {A : M} (hA : A.PosSemidef)
    {Mval : ℝ} (hM : 0 < Mval) (hAM : A ≤ (Mval : ℂ) • (1 : M)) :
    (A * τ.mat).trace.re ≤ 2 * (A * τ0.mat).trace.re + 4 * (1 - rootFidelity τ0 τ) * Mval := by
  let Emat : M := ((Mval⁻¹ : ℝ) : ℂ) • A
  have hEpos : Emat.PosSemidef := hA.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hM.le))
  have hE1 : (1 - Emat).PosSemidef := by
    have h1 : Emat ≤ (1 : M) := by
      rw [Matrix.le_iff] at hAM ⊢
      have hsc := hAM.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hM.le))
      have heq : ((Mval⁻¹ : ℝ) : ℂ) • ((Mval : ℂ) • (1 : M) - A) = (1 : M) - Emat := by
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hM.ne',
          Complex.ofReal_one, one_smul]
      rwa [heq] at hsc
    exact Matrix.le_iff.mp h1
  let E : Effect r := ⟨Emat, hEpos, hE1⟩
  have hcl := measured_fidelity τ τ0 E
  have hrt := root_shift hcl
  have hp : prob τ E = (A * τ.mat).trace.re / Mval := by
    unfold prob E Emat
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      inv_mul_eq_div]
  have hq : prob τ0 E = (A * τ0.mat).trace.re / Mval := by
    unfold prob E Emat
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      inv_mul_eq_div]
  have hp0 : 0 ≤ prob τ E := hcl.1.1
  have hq0 : 0 ≤ prob τ0 E := hcl.2.1.1
  have hbound : prob τ E ≤ 2 * prob τ0 E + 4 * (1 - rootFidelity τ0 τ) := by
    nlinarith [hrt, sq_sqrt hp0, sq_sqrt hq0, sq_nonneg (√(prob τ E) - 2 * √(prob τ0 E))]
  rw [hp, hq] at hbound
  have hmul := mul_le_mul_of_nonneg_right hbound hM.le
  have h1 : (A * τ.mat).trace.re / Mval * Mval = (A * τ.mat).trace.re :=
    div_mul_cancel₀ _ hM.ne'
  have h2 : (2 * ((A * τ0.mat).trace.re / Mval) + 4 * (1 - rootFidelity τ0 τ)) * Mval =
      2 * (A * τ0.mat).trace.re + 4 * (1 - rootFidelity τ0 τ) * Mval := by
    field_simp
  linarith

/-- Trace-`η` smoothing `smooth τ η = (1 - η) τ + (η / r) I_r`. -/
def smooth (hr : 0 < r) (τ : DensityMatrix r) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    DensityMatrix r where
  mat := ((1 - η : ℝ) : ℂ) • τ.mat + ((η / r : ℝ) : ℂ) • (1 : M)
  posSemidef :=
    (τ.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hη1))).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (div_nonneg hη0 (Nat.cast_nonneg r))))
  trace_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, τ.trace_one, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, smul_eq_mul, mul_one]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    field_simp
    ring

lemma smooth_lower (hr : 0 < r) (τ : DensityMatrix r) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ((η / r : ℝ) : ℂ) • (1 : M) ≤ (smooth hr τ hη0 hη1).mat := by
  rw [Matrix.le_iff]
  have h : (smooth hr τ hη0 hη1).mat - ((η / r : ℝ) : ℂ) • (1 : M) =
      ((1 - η : ℝ) : ℂ) • τ.mat := by
    simp [smooth]
  rw [h]
  exact τ.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hη1))

lemma smooth_posDef (hr : 0 < r) (τ : DensityMatrix r) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (smooth hr τ hη0.le hη1).mat.PosDef := by
  have h1 : (((η / r : ℝ) : ℂ) • (1 : M)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (div_pos hη0 (by exact_mod_cast hr)))
  have h2 : (((1 - η : ℝ) : ℂ) • τ.mat).PosSemidef :=
    τ.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hη1))
  have heq : (smooth hr τ hη0.le hη1).mat =
      ((η / r : ℝ) : ℂ) • (1 : M) + ((1 - η : ℝ) : ℂ) • τ.mat := by
    simp [smooth, add_comm]
  rw [heq]
  exact h1.add_posSemidef h2

lemma smooth_dom (hr : 0 < r) {ρ σ : DensityMatrix r} {κ η : ℝ} (hk : 1 ≤ κ)
    (hdom : ρ.mat ≤ (κ : ℂ) • σ.mat) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (smooth hr ρ hη0 hη1).mat ≤ (κ : ℂ) • (smooth hr σ hη0 hη1).mat := by
  rw [Matrix.le_iff] at hdom ⊢
  have heq : (κ : ℂ) • (smooth hr σ hη0 hη1).mat - (smooth hr ρ hη0 hη1).mat =
      ((1 - η : ℝ) : ℂ) • ((κ : ℂ) • σ.mat - ρ.mat) +
      (((κ - 1) * (η / r) : ℝ) : ℂ) • (1 : M) := by
    simp only [smooth, smul_add, smul_sub, smul_smul]
    push_cast
    module
  rw [heq]
  exact (hdom.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hη1))).add
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr
      (mul_nonneg (sub_nonneg.mpr hk) (div_nonneg hη0 (Nat.cast_nonneg r)))))

/-- Deterministic linearization bias bound of Theorem 1(c):
if `ρ0, σ0` satisfy `ρ0 ≤ κ σ0`, `ρ0, σ0 ≥ (η₀/r) I_r`, `1 - F(ρ, ρ0) ≤ 17 η₀`,
`1 - F(σ, σ0) ≤ 17 η₀`, and `340 κ η₀ log(e² r / η₀) ≤ ε / 3`, then
`0 ≤ D(ρ ‖ σ) - D̂_lin(ρ, σ; ρ0, σ0) ≤ ε / 3`. -/
theorem linearization_bias (hr : 0 < r) (ρ σ ρ0 σ0 : DensityMatrix r) {κ η₀ ε : ℝ}
    (hk : 1 ≤ κ) (hη0 : 0 < η₀) (hη1 : η₀ ≤ 1)
    (hdom : ρ.mat ≤ (κ : ℂ) • σ.mat) (hdom' : ρ0.mat ≤ (κ : ℂ) • σ0.mat)
    (hρ0 : ((η₀ / r : ℝ) : ℂ) • (1 : M) ≤ ρ0.mat)
    (hσ0 : ((η₀ / r : ℝ) : ℂ) • (1 : M) ≤ σ0.mat)
    (hfρ : 1 - rootFidelity ρ ρ0 ≤ 17 * η₀)
    (hfσ : 1 - rootFidelity σ σ0 ≤ 17 * η₀)
    (hbud : 340 * κ * η₀ * Real.log (Real.exp 2 * r / η₀) ≤ ε / 3) :
    0 ≤ entropyD ρ σ - linearized ρ σ ρ0 σ0 ∧
    entropyD ρ σ - linearized ρ σ ρ0 σ0 ≤ ε / 3 := by
  have hα : 0 < η₀ / r := div_pos hη0 (by exact_mod_cast hr)
  have hα1 : η₀ / r ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hr)]
    exact hη1.trans (by exact_mod_cast hr)
  have hpos_one : (((η₀ / r : ℝ) : ℂ) • (1 : M)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hα)
  have hρ0_pd : ρ0.mat.PosDef := by
    have hdiff := Matrix.le_iff.mp hρ0
    have heq : ρ0.mat = ((η₀ / r : ℝ) : ℂ) • (1 : M) + (ρ0.mat - ((η₀ / r : ℝ) : ℂ) • (1 : M)) := by abel
    rw [heq]; exact hpos_one.add_posSemidef hdiff
  have hσ0_pd : σ0.mat.PosDef := by
    have hdiff := Matrix.le_iff.mp hσ0
    have heq : σ0.mat = ((η₀ / r : ℝ) : ℂ) • (1 : M) + (σ0.mat - ((η₀ / r : ℝ) : ℂ) • (1 : M)) := by abel
    rw [heq]; exact hpos_one.add_posSemidef hdiff
  have hs := sandwich ρ σ ρ0 σ0 (by linarith) hρ0_pd hσ0_pd hdom hdom'
  refine ⟨hs.1, ?_⟩
  have hDρ := fidelity_to_relative_entropy ρ ρ0 hα hα1 hρ0
  have hDσ := fidelity_to_relative_entropy σ σ0 hα hα1 hσ0
  have hlog_eq : Real.exp 1 ^ 2 / (η₀ / r) = Real.exp 2 * r / η₀ := by
    rw [← Real.exp_nat_mul]
    norm_num
    field_simp
  rw [hlog_eq] at hDρ hDσ
  have hlog_nn : 0 ≤ Real.log (Real.exp 2 * r / η₀) := by
    apply Real.log_nonneg
    rw [one_le_div hη0]
    have hexp : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  have h1 : entropyD ρ ρ0 ≤ 4 * Real.log (Real.exp 2 * r / η₀) * (17 * η₀) :=
    hDρ.trans (mul_le_mul_of_nonneg_left hfρ (by positivity))
  have h2 : entropyD σ σ0 ≤ 4 * Real.log (Real.exp 2 * r / η₀) * (17 * η₀) :=
    hDσ.trans (mul_le_mul_of_nonneg_left hfσ (by positivity))
  have h3 : 2 * entropyD ρ ρ0 + 3 * κ * entropyD σ σ0 ≤
      (2 + 3 * κ) * (4 * Real.log (Real.exp 2 * r / η₀) * (17 * η₀)) := by
    nlinarith [h1, h2, hk]
  have h4 : (2 + 3 * κ) * (4 * Real.log (Real.exp 2 * r / η₀) * (17 * η₀)) ≤
      340 * κ * η₀ * Real.log (Real.exp 2 * r / η₀) := by
    have hcoeff : (2 + 3 * κ) * 68 ≤ 340 * κ := by linarith
    have hnonneg : 0 ≤ η₀ * Real.log (Real.exp 2 * r / η₀) := mul_nonneg hη0.le hlog_nn
    nlinarith
  exact hs.2.trans (h3.trans (h4.trans hbud))

/-- Single-copy eigenbasis projective POVM for any Hermitian observable `O : Mat r`. -/
def eigenPOVM {O : M} (hO : O.IsHermitian) (i : Fin r) : M :=
  Matrix.of fun a b => (hO.eigenvectorUnitary : M) a i * star ((hO.eigenvectorUnitary : M) b i)

lemma eigenPOVM_pos {O : M} (hO : O.IsHermitian) (i : Fin r) :
    (eigenPOVM hO i).PosSemidef := by
  let v : Matrix (Fin r) Unit ℂ := Matrix.of fun a _ => (hO.eigenvectorUnitary : M) a i
  have heq : eigenPOVM hO i = v * vᴴ := by
    ext a b
    simp only [eigenPOVM, v, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_unique]
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose v

lemma eigenPOVM_sum {O : M} (hO : O.IsHermitian) :
    ∑ i : Fin r, eigenPOVM hO i = 1 := by
  have hU : (hO.eigenvectorUnitary : M) * (hO.eigenvectorUnitary : M)ᴴ = 1 := by
    have := Unitary.coe_mul_star_self hO.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  ext a b
  have := congrFun (congrFun hU a) b
  simpa only [eigenPOVM, Matrix.sum_apply, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply] using this

lemma eigenPOVM_mean {O : M} (hO : O.IsHermitian) (τ : DensityMatrix r) :
    ∑ i : Fin r, (eigenPOVM hO i * τ.mat).trace.re * hO.eigenvalues i = (O * τ.mat).trace.re := by
  have hspec : O = (hO.eigenvectorUnitary : M) *
      Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) * (hO.eigenvectorUnitary : M)ᴴ := by
    simpa [Matrix.star_eq_conjTranspose] using hO.spectral_theorem
  have hOeq : O = ∑ i : Fin r, (hO.eigenvalues i : ℂ) • eigenPOVM hO i := by
    calc
      O = (hO.eigenvectorUnitary : M) * Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) *
            (hO.eigenvectorUnitary : M)ᴴ := hspec
      _ = ∑ i : Fin r, (hO.eigenvalues i : ℂ) • eigenPOVM hO i := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, eigenPOVM, Matrix.of_apply,
          Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ => by ring
  conv_rhs => rw [hOeq]
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]

lemma eigenPOVM_second_moment {O : M} (hO : O.IsHermitian) (τ : DensityMatrix r) :
    ∑ i : Fin r, (eigenPOVM hO i * τ.mat).trace.re * (hO.eigenvalues i) ^ 2 =
      (O * O * τ.mat).trace.re := by
  let U : M := hO.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hO.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hspec : O = U * Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using hO.spectral_theorem
  have hO2 : O * O = ∑ i : Fin r, (((hO.eigenvalues i) ^ 2 : ℝ) : ℂ) • eigenPOVM hO i := by
    have hmul : O * O = U * Matrix.diagonal (fun i => (((hO.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      calc
        O * O = (U * Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) * Uᴴ) *
            (U * Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) * Uᴴ) :=
              congrArg₂ (· * ·) hspec hspec
        _ = U * Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) * (Uᴴ * U) *
            Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) *
            Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues)) * Uᴴ := by
              rw [hU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (((hO.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i; simp [sq]
    rw [hmul]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, eigenPOVM, Matrix.of_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, U]
    refine Finset.sum_congr rfl fun i _ => by ring
  conv_rhs => rw [hO2]
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]

/-- Finite Chebyshev inequality for the sample mean of `S` independent draws from a finite
distribution `(p, y)`. -/
lemma chebyshev_sample_mean {ι : Type} [Fintype ι] (p y : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {S : ℕ} (hS : 0 < S) {δ : ℝ} (hδ : 0 < δ) :
    let μ := ∑ i, p i * y i
    let V := ∑ i, p i * (y i - μ) ^ 2
    (∑ x : Fin S → ι,
      if δ < |(∑ a : Fin S, y (x a)) / S - μ| then ∏ a : Fin S, p (x a) else 0) ≤
      V / (S * δ ^ 2) := by
  intro μ V
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hvar : ∑ x : Fin S → ι, (∏ a : Fin S, p (x a)) * ((∑ a : Fin S, (y (x a) - μ)) ^ 2) =
      S * V := by
    have hexp (x : Fin S → ι) :
        (∑ a : Fin S, (y (x a) - μ)) ^ 2 =
          ∑ a : Fin S, ∑ b : Fin S, (y (x a) - μ) * (y (x b) - μ) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ a : Fin S,
        ∑ x : Fin S → ι, ∑ b : Fin S, (∏ c : Fin S, p (x c)) * ((y (x a) - μ) * (y (x b) - μ)) =
        ∑ b : Fin S, ∑ x : Fin S → ι, (∏ c : Fin S, p (x c)) * ((y (x a) - μ) * (y (x b) - μ)) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    have hpair (a b : Fin S) :
        ∑ x : Fin S → ι, (∏ c : Fin S, p (x c)) * ((y (x a) - μ) * (y (x b) - μ)) =
          if a = b then V else 0 := by
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        let f (c : Fin S) (i : ι) : ℝ := if c = a then p i * (y i - μ) ^ 2 else p i
        have hf (x : Fin S → ι) :
            (∏ c : Fin S, p (x c)) * ((y (x a) - μ) * (y (x a) - μ)) = ∏ c : Fin S, f c (x c) := by
          rw [← Finset.mul_prod_erase univ (fun c => f c (x c)) (mem_univ a),
            ← Finset.mul_prod_erase univ (fun c => p (x c)) (mem_univ a)]
          have hrest : ∏ c ∈ univ.erase a, f c (x c) = ∏ c ∈ univ.erase a, p (x c) :=
            Finset.prod_congr rfl fun c hc => by simp [f, Finset.ne_of_mem_erase hc]
          rw [hrest]
          simp only [f, ↓reduceIte, sq]
          ring
        simp_rw [hf]
        rw [(Fintype.prod_sum f).symm,
          ← Finset.mul_prod_erase univ (fun c => ∑ i, f c i) (mem_univ a)]
        have hrest : ∏ c ∈ univ.erase a, ∑ i, f c i = 1 :=
          Finset.prod_eq_one fun c hc => by simp [f, Finset.ne_of_mem_erase hc, hp1]
        rw [hrest, mul_one]
        simp [f, V]
      · simp only [hab, ↓reduceIte]
        let f (c : Fin S) (i : ι) : ℝ :=
          if c = a then p i * (y i - μ) else if c = b then p i * (y i - μ) else p i
        have hf (x : Fin S → ι) :
            (∏ c : Fin S, p (x c)) * ((y (x a) - μ) * (y (x b) - μ)) = ∏ c : Fin S, f c (x c) := by
          rw [← Finset.mul_prod_erase univ (fun c => f c (x c)) (mem_univ a),
            ← Finset.mul_prod_erase (univ.erase a) (fun c => f c (x c)) (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩),
            ← Finset.mul_prod_erase univ (fun c => p (x c)) (mem_univ a),
            ← Finset.mul_prod_erase (univ.erase a) (fun c => p (x c)) (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩)]
          have hrest : ∏ c ∈ (univ.erase a).erase b, f c (x c) =
              ∏ c ∈ (univ.erase a).erase b, p (x c) :=
            Finset.prod_congr rfl fun c hc => by
              have hcb := Finset.ne_of_mem_erase hc
              have hca := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
              simp [f, hca, hcb]
          rw [hrest]
          simp only [f, ↓reduceIte, Ne.symm hab]
          ring
        simp_rw [hf]
        rw [(Fintype.prod_sum f).symm]
        refine Finset.prod_eq_zero (mem_univ a) ?_
        have hzero : ∑ i : ι, p i * (y i - μ) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
          simp [μ]
        simpa [f] using hzero
    simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmarkov : (S * δ) ^ 2 * (∑ x : Fin S → ι,
      if δ < |(∑ a : Fin S, y (x a)) / S - μ| then ∏ a : Fin S, p (x a) else 0) ≤ S * V := by
    rw [← hvar, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hp_prod : 0 ≤ ∏ a : Fin S, p (x a) := Finset.prod_nonneg fun a _ => hp (x a)
    by_cases h : δ < |(∑ a : Fin S, y (x a)) / S - μ|
    · simp only [h, ↓reduceIte]
      have hdiff : ∑ a : Fin S, (y (x a) - μ) = S * ((∑ a : Fin S, y (x a)) / S - μ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hS'.ne']
      have hsq : (S * δ) ^ 2 ≤ (∑ a : Fin S, (y (x a) - μ)) ^ 2 := by
        rw [hdiff, mul_pow, mul_pow, ← sq_abs ((∑ a : Fin S, y (x a)) / S - μ)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h.le 2) (sq_nonneg _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hsq hp_prod
    · simp only [h, ↓reduceIte, mul_zero]
      exact mul_nonneg hp_prod (sq_nonneg _)
  have hdenom : 0 < (S : ℝ) * δ ^ 2 := by positivity
  rw [le_div_iff₀ hdenom]
  have hmul : (∑ x : Fin S → ι,
      if δ < |(∑ a : Fin S, y (x a)) / S - μ| then ∏ a : Fin S, p (x a) else 0) * ((S : ℝ) * δ ^ 2) * S =
      (S * δ) ^ 2 * (∑ x : Fin S → ι,
      if δ < |(∑ a : Fin S, y (x a)) / S - μ| then ∏ a : Fin S, p (x a) else 0) := by ring
  nlinarith

/-- Operational Stage-2 Chebyshev bound for any Hermitian observable `O`:
measuring `O` in its eigenbasis on `S` independent copies of `τ` estimates
`Tr(O τ)` within `δ` with failure probability at most `Tr(O² τ) / (S δ²)`. -/
theorem eigenbasis_chebyshev {O : M} (hO : O.IsHermitian) {S : ℕ} (hS : 0 < S) {δ : ℝ} (hδ : 0 < δ) :
    ∀ τ : DensityMatrix r,
      let M_S : (Fin S → Fin r) → Op (Hist S (Fin r)) :=
        fun x => Product.measure (H := fun _ : Fin S => Fin r) (Y := fun _ : Fin S => Fin r)
          (fun _ => eigenPOVM hO) x
      (∀ x, (M_S x).PosSemidef) ∧ ∑ x, M_S x = 1 ∧
      (∑ x : Fin S → Fin r,
        if δ < |(∑ a : Fin S, hO.eigenvalues (x a)) / S - (O * τ.mat).trace.re| then
          (M_S x * power S τ.mat).trace.re else 0) ≤
        (O * O * τ.mat).trace.re / (S * δ ^ 2) := by
  intro τ M_S
  refine ⟨fun x => tensor_pos fun _ => eigenPOVM_pos hO _,
    measure_complete (fun _ => eigenPOVM hO) (fun _ => eigenPOVM_sum hO), ?_⟩
  let p (i : Fin r) : ℝ := (eigenPOVM hO i * τ.mat).trace.re
  have hp_nn (i : Fin r) : 0 ≤ p i :=
    Observation.expectation_nonneg (eigenPOVM_pos hO i).nonneg τ.posSemidef
  have hp_sum : ∑ i, p i = 1 := by
    simp only [p, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, eigenPOVM_sum hO,
      Matrix.one_mul, τ.trace_one, Complex.one_re]
  have heval (x : Fin S → Fin r) :
      (M_S x * power S τ.mat).trace.re = ∏ a : Fin S, p (x a) :=
    measure_eval (fun _ => eigenPOVM hO) (fun _ => τ.mat)
      (fun _ => eigenPOVM_pos hO) (fun _ => τ.posSemidef) x
  simp_rw [heval]
  have hmean : ∑ i, p i * hO.eigenvalues i = (O * τ.mat).trace.re := eigenPOVM_mean hO τ
  have hsec : ∑ i, p i * (hO.eigenvalues i) ^ 2 = (O * O * τ.mat).trace.re :=
    eigenPOVM_second_moment hO τ
  have hvar_le : ∑ i, p i * (hO.eigenvalues i - (O * τ.mat).trace.re) ^ 2 ≤
      (O * O * τ.mat).trace.re := by
    have hexp : ∑ i, p i * (hO.eigenvalues i - (O * τ.mat).trace.re) ^ 2 =
        (∑ i, p i * (hO.eigenvalues i) ^ 2) - ((O * τ.mat).trace.re) ^ 2 := by
      have h1 : ∀ i, p i * (hO.eigenvalues i - (O * τ.mat).trace.re) ^ 2 =
          p i * (hO.eigenvalues i) ^ 2 - 2 * (O * τ.mat).trace.re * (p i * hO.eigenvalues i) +
          ((O * τ.mat).trace.re) ^ 2 * p i := fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, hp_sum]
      ring
    rw [hexp, hsec]
    linarith [sq_nonneg (O * τ.mat).trace.re]
  have hcheb := chebyshev_sample_mean p hO.eigenvalues hp_nn hp_sum hS hδ
  rw [hmean] at hcheb
  exact hcheb.trans (div_le_div_of_nonneg_right hvar_le (by positivity))

/-- Any Hermitian matrix `O` with `-c • 1 ≤ O ≤ c • 1` (`c ≥ 0`) satisfies `O * O ≤ c² • 1`. -/
lemma herm_sq_le {O : M} (hO : O.IsHermitian) {c : ℝ}
    (hlo : ((-c : ℝ) : ℂ) • (1 : M) ≤ O) (hhi : O ≤ (c : ℂ) • (1 : M)) :
    O * O ≤ ((c ^ 2 : ℝ) : ℂ) • (1 : M) := by
  let U : M := hO.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hO.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hU' : U * Uᴴ = 1 := by
    have := Unitary.coe_mul_star_self hO.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hspec : O = U * Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using hO.spectral_theorem
  have heig (i : Fin r) : -c ≤ hO.eigenvalues i ∧ hO.eigenvalues i ≤ c := by
    have h1 := (Matrix.le_iff.mp hlo).conjTranspose_mul_mul_same U
    have h2 := (Matrix.le_iff.mp hhi).conjTranspose_mul_mul_same U
    have hconj : Uᴴ * O * U = Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) := by
      conv_lhs => rw [hspec]
      simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
      rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    have h1' : (Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) - ((-c : ℝ) : ℂ) • (1 : M)).PosSemidef := by
      have heq : Uᴴ * (O - ((-c : ℝ) : ℂ) • (1 : M)) * U =
          Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) - ((-c : ℝ) : ℂ) • (1 : M) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, hconj]
      rwa [heq] at h1
    have h2' : ((c : ℂ) • (1 : M) - Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues)).PosSemidef := by
      have heq : Uᴴ * ((c : ℂ) • (1 : M) - O) * U =
          (c : ℂ) • (1 : M) - Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, hconj]
      rwa [heq] at h2
    have d1 := (Complex.nonneg_iff.mp (h1'.diag_nonneg (i := i))).1
    have d2 := (Complex.nonneg_iff.mp (h2'.diag_nonneg (i := i))).1
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at d1 d2
    exact ⟨by linarith, by linarith⟩
  have hO2 : O * O = U * Matrix.diagonal (fun i => (((hO.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    calc
      O * O = (U * Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) * Uᴴ) *
          (U * Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) * Uᴴ) :=
            congrArg₂ (· * ·) hspec hspec
      _ = U * Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) * (Uᴴ * U) *
          Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues) *
          Matrix.diagonal (Complex.ofReal ∘ hO.eigenvalues)) * Uᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (((hO.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; simp [sq]
  rw [Matrix.le_iff, hO2]
  have hdiff : ((c ^ 2 : ℝ) : ℂ) • (1 : M) -
      U * Matrix.diagonal (fun i => (((hO.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ =
      U * Matrix.diagonal (fun i => (((c ^ 2 - (hO.eigenvalues i) ^ 2 : ℝ) : ℂ))) * Uᴴ := by
    have hd1 : Matrix.diagonal (fun _ : Fin r => ((c ^ 2 : ℝ) : ℂ)) = ((c ^ 2 : ℝ) : ℂ) • (1 : M) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    have h1 : U * Matrix.diagonal (fun _ : Fin r => ((c ^ 2 : ℝ) : ℂ)) * Uᴴ =
        ((c ^ 2 : ℝ) : ℂ) • (1 : M) := by
      rw [hd1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU']
    rw [← h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
  rw [hdiff]
  refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
  rw [Complex.zero_le_real]
  have hi := heig i
  nlinarith

/-- Any PSD matrix `O` with `O ≤ c • 1` (`c ≥ 0`) satisfies `O * O ≤ c • O`. -/
lemma psd_sq_le_smul {O : M} (hO : O.PosSemidef) {c : ℝ} (hhi : O ≤ (c : ℂ) • (1 : M)) :
    O * O ≤ (c : ℂ) • O := by
  let U : M := hO.isHermitian.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hO.isHermitian.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hspec : O = U * Matrix.diagonal (Complex.ofReal ∘ hO.isHermitian.eigenvalues) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using hO.isHermitian.spectral_theorem
  have heig (i : Fin r) : 0 ≤ hO.isHermitian.eigenvalues i ∧ hO.isHermitian.eigenvalues i ≤ c := by
    refine ⟨hO.eigenvalues_nonneg i, ?_⟩
    have h2 := (Matrix.le_iff.mp hhi).conjTranspose_mul_mul_same U
    have hconj : Uᴴ * O * U = Matrix.diagonal (Complex.ofReal ∘ hO.isHermitian.eigenvalues) := by
      conv_lhs => rw [hspec]
      simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
      rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    have h2' : ((c : ℂ) • (1 : M) - Matrix.diagonal (Complex.ofReal ∘ hO.isHermitian.eigenvalues)).PosSemidef := by
      have heq : Uᴴ * ((c : ℂ) • (1 : M) - O) * U =
          (c : ℂ) • (1 : M) - Matrix.diagonal (Complex.ofReal ∘ hO.isHermitian.eigenvalues) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, hconj]
      rwa [heq] at h2
    have d2 := (Complex.nonneg_iff.mp (h2'.diag_nonneg (i := i))).1
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Function.comp_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at d2
    linarith
  have hO2 : O * O = U * Matrix.diagonal (fun i => (((hO.isHermitian.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    calc
      O * O = (U * Matrix.diagonal (Complex.ofReal ∘ hO.isHermitian.eigenvalues) * Uᴴ) *
          (U * Matrix.diagonal (Complex.ofReal ∘ hO.isHermitian.eigenvalues) * Uᴴ) :=
            congrArg₂ (· * ·) hspec hspec
      _ = U * Matrix.diagonal (Complex.ofReal ∘ hO.isHermitian.eigenvalues) * (Uᴴ * U) *
          Matrix.diagonal (Complex.ofReal ∘ hO.isHermitian.eigenvalues) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (Complex.ofReal ∘ hO.isHermitian.eigenvalues) *
          Matrix.diagonal (Complex.ofReal ∘ hO.isHermitian.eigenvalues)) * Uᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (((hO.isHermitian.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; simp [sq]
  rw [Matrix.le_iff]
  have hdiff : (c : ℂ) • O - O * O =
      U * Matrix.diagonal (fun i => ((c * hO.isHermitian.eigenvalues i -
        (hO.isHermitian.eigenvalues i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (c : ℂ) • O = U * ((c : ℂ) • Matrix.diagonal (Complex.ofReal ∘ hO.isHermitian.eigenvalues)) * Uᴴ := by
      have := congrArg ((c : ℂ) • ·) hspec
      simpa [Matrix.smul_mul, Matrix.mul_smul] using this
    rw [h1, hO2, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff]
  refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
  rw [Complex.zero_le_real]
  have hi := heig i
  nlinarith

/-- For a density matrix `τ` with `α • 1 ≤ τ.mat` (`0 < α ≤ 1`),
`(-log(1/α)) • 1 ≤ stateLog τ ≤ 0`. -/
lemma stateLog_bounds (τ : DensityMatrix r) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hτ : (α : ℂ) • (1 : M) ≤ τ.mat) :
    ((-Real.log (1 / α) : ℝ) : ℂ) • (1 : M) ≤ stateLog τ ∧ stateLog τ ≤ (0 : M) := by
  have heig (i : Fin r) : α ≤ eig τ i ∧ eig τ i ≤ 1 := by
    refine ⟨?_, ?_⟩
    · have h1 := (Matrix.le_iff.mp hτ).conjTranspose_mul_mul_same (basis τ)
      have hconj : (basis τ)ᴴ * τ.mat * basis τ = diagR (eig τ) := by
        conv_lhs => rw [basis_diag τ]
        simp only [← Matrix.mul_assoc, basis_left τ, Matrix.one_mul]
        rw [Matrix.mul_assoc, basis_left τ, Matrix.mul_one]
      have h1' : (diagR (eig τ) - (α : ℂ) • (1 : M)).PosSemidef := by
        have heq : (basis τ)ᴴ * (τ.mat - (α : ℂ) • (1 : M)) * basis τ =
            diagR (eig τ) - (α : ℂ) • (1 : M) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            basis_left τ, hconj]
        rwa [heq] at h1
      have d1 := (Complex.nonneg_iff.mp (h1'.diag_nonneg (i := i))).1
      simp only [Matrix.sub_apply, diagR, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at d1
      linarith
    · have hsum : ∑ j : Fin r, eig τ j = 1 := eig_sum τ
      have hle : eig τ i ≤ ∑ j : Fin r, eig τ j :=
        Finset.single_le_sum (fun j _ => τ.posSemidef.eigenvalues_nonneg j) (mem_univ i)
      linarith
  have hU' : basis τ * (basis τ)ᴴ = 1 := basis_right τ
  constructor
  · rw [Matrix.le_iff, stateLog]
    have hd1 : Matrix.diagonal (fun _ : Fin r => ((-Real.log (1 / α) : ℝ) : ℂ)) =
        ((-Real.log (1 / α) : ℝ) : ℂ) • (1 : M) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    have h1 : basis τ * Matrix.diagonal (fun _ : Fin r => ((-Real.log (1 / α) : ℝ) : ℂ)) * (basis τ)ᴴ =
        ((-Real.log (1 / α) : ℝ) : ℂ) • (1 : M) := by
      rw [hd1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU']
    rw [← h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hdiag : diagR (fun i => Real.log (eig τ i)) -
        Matrix.diagonal (fun _ : Fin r => ((-Real.log (1 / α) : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((Real.log (eig τ i) + Real.log (1 / α) : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [diagR, hij, sub_eq_add_neg]
    rw [hdiag]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same (basis τ)
    rw [Complex.zero_le_real, Real.log_div one_ne_zero hα.ne', Real.log_one, zero_sub]
    have := Real.log_le_log hα (heig i).1
    linarith
  · rw [Matrix.le_iff, zero_sub, stateLog]
    have hneg : -(basis τ * diagR (fun i => Real.log (eig τ i)) * (basis τ)ᴴ) =
        basis τ * Matrix.diagonal (fun i => ((-Real.log (eig τ i) : ℝ) : ℂ)) * (basis τ)ᴴ := by
      rw [← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 2; ext i j; by_cases hij : i = j <;> simp [diagR, Matrix.diagonal_apply, hij]
    rw [hneg]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same (basis τ)
    rw [Complex.zero_le_real]
    have hpos : 0 < eig τ i := lt_of_lt_of_le hα (heig i).1
    have := Real.log_nonpos hpos.le (heig i).2
    linarith

/-- Second-moment bound for `O₁ = log ρ0 - log σ0` under `ρ` via binary-POVM transfer
and Theorem 1(a) (`varentropy`). -/
theorem O1_var_bound (hr : 0 < r) (ρ ρ0 σ0 : DensityMatrix r) {κ η₀ : ℝ}
    (hk : 0 < κ) (hη0 : 0 < η₀) (hη1 : η₀ ≤ 1)
    (hdom' : ρ0.mat ≤ (κ : ℂ) • σ0.mat)
    (hρ0 : ((η₀ / r : ℝ) : ℂ) • (1 : M) ≤ ρ0.mat)
    (hσ0 : ((η₀ / r : ℝ) : ℂ) • (1 : M) ≤ σ0.mat)
    (hfρ : 1 - rootFidelity ρ0 ρ ≤ 17 * η₀) :
    let O₁ := stateLog ρ0 - stateLog σ0
    (O₁ * O₁ * ρ.mat).trace.re ≤
      2 * (4 / Real.exp 1 ^ 2 + Real.log (Real.exp 1 + κ) ^ 2) +
      68 * η₀ * Real.log (r / η₀) ^ 2 := by
  intro O₁
  have hα : 0 < η₀ / r := div_pos hη0 (by exact_mod_cast hr)
  have hα1 : η₀ / r ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hr)]
    exact hη1.trans (by exact_mod_cast hr)
  have hlog_eq : 1 / (η₀ / r) = r / η₀ := by field_simp
  have hR := stateLog_bounds ρ0 hα hα1 hρ0
  have hS := stateLog_bounds σ0 hα hα1 hσ0
  rw [hlog_eq] at hR hS
  have hO1_herm : O₁.IsHermitian := (stateLog_herm ρ0).sub (stateLog_herm σ0)
  have hlo : ((-Real.log (r / η₀) : ℝ) : ℂ) • (1 : M) ≤ O₁ := by
    have := sub_le_sub hR.1 hS.2
    simpa [O₁] using this
  have hhi : O₁ ≤ (Real.log (r / η₀) : ℂ) • (1 : M) := by
    have := sub_le_sub hR.2 hS.1
    simpa [O₁, neg_smul] using this
  have hO1_sq : O₁ * O₁ ≤ ((Real.log (r / η₀) ^ 2 : ℝ) : ℂ) • (1 : M) :=
    herm_sq_le hO1_herm hlo hhi
  have hO1_sq_pos : (O₁ * O₁).PosSemidef := by
    have : O₁ * O₁ = O₁ᴴ * O₁ := by rw [hO1_herm.eq]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self O₁
  by_cases hlog0 : Real.log (r / η₀) = 0
  · have hzero : O₁ * O₁ = 0 := by
      have h1 : O₁ * O₁ ≤ (0 : M) := by simpa [hlog0] using hO1_sq
      have h2 : (0 : M) ≤ O₁ * O₁ := hO1_sq_pos.nonneg
      exact le_antisymm h1 h2
    rw [hzero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    positivity
  · have hMpos : 0 < Real.log (r / η₀) ^ 2 := sq_pos_of_ne_zero hlog0
    have htr := binary_povm_transfer ρ ρ0 hO1_sq_pos hMpos hO1_sq
    have hvar : (O₁ * O₁ * ρ0.mat).trace.re ≤ 4 / Real.exp 1 ^ 2 + Real.log (Real.exp 1 + κ) ^ 2 := by
      rw [Matrix.trace_mul_comm, ← sq]
      exact (varentropy ρ0 σ0 hk.le hdom').2
    have h4 : 4 * (1 - rootFidelity ρ0 ρ) * Real.log (r / η₀) ^ 2 ≤
        68 * η₀ * Real.log (r / η₀) ^ 2 := by
      nlinarith [hfρ, hMpos]
    linarith

/-- Explicit Stage-2 linear operator `O₂ = D log|_{σ0}^*[ρ0]` defined entrywise. -/
def O2Mat (ρ0 σ0 : DensityMatrix r) : M :=
  Matrix.of fun i j => ∫ s in J, (res σ0 s * ρ0.mat * res σ0 s) i j

lemma O2Mat_entry_integrable (ρ0 σ0 : DensityMatrix r) (hσ0 : σ0.mat.PosDef) (i j : Fin r) :
    IntegrableOn (fun s : ℝ => (res σ0 s * ρ0.mat * res σ0 s) i j) J volume := by
  have : Nonempty (Fin r) := ⟨i⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image univ (eig σ0) Finset.univ_nonempty
  let μmin := eig σ0 i0
  have hμmin : 0 < μmin := hσ0.eigenvalues_pos i0
  have hint_scalar : IntegrableOn (fun s : ℝ => (μmin + s)⁻¹ ^ 2) J volume := by
    have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(μmin + x)⁻¹) ((μmin + s)⁻¹ ^ 2) s := by
      intro s hs
      have hpos : 0 < μmin + s := add_pos_of_pos_of_nonneg hμmin hs
      have h1 : HasDerivAt (fun x : ℝ => μmin + x) 1 s := (hasDerivAt_id s).const_add μmin
      have h2 := h1.inv hpos.ne'
      convert h2.neg using 1
      field_simp
    exact integrableOn_Ioi_deriv_of_nonneg'
      (fun s hs => hderiv s hs)
      (fun s hs => by positivity)
      (by
        have h1 : Filter.Tendsto (fun x : ℝ => μmin + x) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_left _ μmin Filter.tendsto_id
        simpa using (tendsto_inv_atTop_zero.comp h1).neg)
  have hexp : ∀ s ∈ J, (res σ0 s * ρ0.mat * res σ0 s) i j =
      ∑ c : Fin r, ∑ b : Fin r, ∑ a : Fin r, ∑ d : Fin r,
        (basis σ0 i a * (basis σ0)ᴴ a b * ρ0.mat b c * basis σ0 c d * (basis σ0)ᴴ d j) *
        ((((eig σ0 a + s)⁻¹ * (eig σ0 d + s)⁻¹ : ℝ) : ℂ)) := by
    intro s hs
    rw [res_spectral σ0 hs]
    simp only [Matrix.mul_apply, diagR, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    push_cast; ring
  refine IntegrableOn.congr_fun ?_ (fun s hs => (hexp s hs).symm) measurableSet_Ioi
  refine integrable_finsetSum univ fun c _ => integrable_finsetSum univ fun b _ =>
    integrable_finsetSum univ fun a _ => integrable_finsetSum univ fun d _ => ?_
  apply Integrable.const_mul
  have hint_ad : IntegrableOn (fun s : ℝ => (eig σ0 a + s)⁻¹ * (eig σ0 d + s)⁻¹) J volume := by
    have hcont : ContinuousOn (fun s : ℝ => (eig σ0 a + s)⁻¹ * (eig σ0 d + s)⁻¹) J := by
      refine ContinuousOn.mul ?_ ?_
      · exact (continuousOn_const.add continuousOn_id).inv₀ fun s hs =>
          (add_pos (hσ0.eigenvalues_pos a) hs).ne'
      · exact (continuousOn_const.add continuousOn_id).inv₀ fun s hs =>
          (add_pos (hσ0.eigenvalues_pos d) hs).ne'
    refine hint_scalar.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
    have hpos : 0 < μmin + s := add_pos hμmin hs
    have hpos_a : 0 < eig σ0 a + s := add_pos (hσ0.eigenvalues_pos a) hs
    have hpos_d : 0 < eig σ0 d + s := add_pos (hσ0.eigenvalues_pos d) hs
    have ha : (eig σ0 a + s)⁻¹ ≤ (μmin + s)⁻¹ :=
      inv_anti₀ hpos (by linarith [hi0 a (mem_univ a)])
    have hd : (eig σ0 d + s)⁻¹ ≤ (μmin + s)⁻¹ :=
      inv_anti₀ hpos (by linarith [hi0 d (mem_univ d)])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos_a.le) (inv_nonneg.mpr hpos_d.le)), sq]
    exact mul_le_mul ha hd (inv_nonneg.mpr hpos_d.le) (inv_nonneg.mpr hpos.le)
  exact Complex.ofRealCLM.integrable_comp hint_ad

lemma O2Mat_trace_re (ρ0 σ0 : DensityMatrix r) (hσ0 : σ0.mat.PosDef) (B : M) :
    (O2Mat ρ0 σ0 * B).trace.re =
      ∫ s in J, (ρ0.mat * (res σ0 s * B * res σ0 s)).trace.re := by
  have hint := fun i j => O2Mat_entry_integrable ρ0 σ0 hσ0 i j
  have h1 : (O2Mat ρ0 σ0 * B).trace =
      ∫ s in J, (res σ0 s * ρ0.mat * res σ0 s * B).trace := by
    have hL : (O2Mat ρ0 σ0 * B).trace =
        ∑ i : Fin r, ∑ j : Fin r, (∫ s in J, (res σ0 s * ρ0.mat * res σ0 s) i j) * B j i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, O2Mat, Matrix.of_apply]
    have hR : ∀ s : ℝ, (res σ0 s * ρ0.mat * res σ0 s * B).trace =
        ∑ i : Fin r, ∑ j : Fin r, (res σ0 s * ρ0.mat * res σ0 s) i j * B j i := fun s => by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
    rw [hL]
    simp_rw [hR]
    have hsum_j (i : Fin r) :
        ∑ j : Fin r, (∫ s in J, (res σ0 s * ρ0.mat * res σ0 s) i j) * B j i =
          ∫ s in J, ∑ j : Fin r, (res σ0 s * ρ0.mat * res σ0 s) i j * B j i := by
      have hterm (j : Fin r) : (∫ s in J, (res σ0 s * ρ0.mat * res σ0 s) i j) * B j i =
          ∫ s in J, (res σ0 s * ρ0.mat * res σ0 s) i j * B j i :=
        (integral_mul_const _ _).symm
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      exact (integral_finsetSum univ fun j _ => (hint i j).mul_const (B j i)).symm
    rw [Finset.sum_congr rfl fun i _ => hsum_j i]
    exact (integral_finsetSum univ fun i _ =>
      integrable_finsetSum univ fun j _ => (hint i j).mul_const (B j i)).symm
  rw [h1]
  have hint_tr : IntegrableOn (fun s : ℝ => (res σ0 s * ρ0.mat * res σ0 s * B).trace) J volume := by
    have hR : ∀ s : ℝ, (res σ0 s * ρ0.mat * res σ0 s * B).trace =
        ∑ i : Fin r, ∑ j : Fin r, (res σ0 s * ρ0.mat * res σ0 s) i j * B j i := fun s => by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [hR]
    exact integrable_finsetSum univ fun i _ =>
      integrable_finsetSum univ fun j _ => (hint i j).mul_const (B j i)
  have hre : (∫ s in J, (res σ0 s * ρ0.mat * res σ0 s * B).trace).re =
      ∫ s in J, (res σ0 s * ρ0.mat * res σ0 s * B).trace.re :=
    (Complex.reCLM.integral_comp_comm hint_tr).symm
  rw [hre]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (res σ0 s), Matrix.mul_assoc]

lemma O2Mat_herm (ρ0 σ0 : DensityMatrix r) (hσ0 : σ0.mat.PosDef) :
    (O2Mat ρ0 σ0).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, O2Mat, Matrix.of_apply, Complex.star_def]
  have hint := O2Mat_entry_integrable ρ0 σ0 hσ0 j i
  have hconj : starRingEnd ℂ (∫ s in J, (res σ0 s * ρ0.mat * res σ0 s) j i) =
      ∫ s in J, starRingEnd ℂ ((res σ0 s * ρ0.mat * res σ0 s) j i) :=
    (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint).symm
  rw [hconj]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hh : (res σ0 s * ρ0.mat * res σ0 s)ᴴ = res σ0 s * ρ0.mat * res σ0 s := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (res_psd σ0 hs).isHermitian.eq,
      ρ0.posSemidef.isHermitian.eq, Matrix.mul_assoc]
  have := congrFun (congrFun hh i) j
  simpa [Matrix.conjTranspose_apply] using this

lemma O2Mat_quad (ρ0 σ0 : DensityMatrix r) (hσ0 : σ0.mat.PosDef) (v : Fin r → ℂ) :
    (star v ⬝ᵥ (O2Mat ρ0 σ0).mulVec v).re =
      ∫ s in J, (star v ⬝ᵥ (res σ0 s * ρ0.mat * res σ0 s).mulVec v).re := by
  have hint := fun i j => O2Mat_entry_integrable ρ0 σ0 hσ0 i j
  have h1 : star v ⬝ᵥ (O2Mat ρ0 σ0).mulVec v =
      ∫ s in J, star v ⬝ᵥ (res σ0 s * ρ0.mat * res σ0 s).mulVec v := by
    simp only [dotProduct, Matrix.mulVec, O2Mat, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    have hterm (i j : Fin r) : star (v i) * ((∫ s in J, (res σ0 s * ρ0.mat * res σ0 s) i j) * v j) =
        ∫ s in J, star (v i) * ((res σ0 s * ρ0.mat * res σ0 s) i j * v j) := by
      rw [← integral_mul_const, ← integral_const_mul]
    simp_rw [hterm]
    have hint_ij (i j : Fin r) :
        IntegrableOn (fun s : ℝ => star (v i) * ((res σ0 s * ρ0.mat * res σ0 s) i j * v j)) J volume :=
      ((hint i j).mul_const (v j)).const_mul (star (v i))
    have hsum_j (i : Fin r) :
        ∑ j : Fin r, (∫ s in J, star (v i) * ((res σ0 s * ρ0.mat * res σ0 s) i j * v j)) =
          ∫ s in J, ∑ j : Fin r, star (v i) * ((res σ0 s * ρ0.mat * res σ0 s) i j * v j) :=
      (integral_finsetSum univ fun j _ => hint_ij i j).symm
    simp_rw [hsum_j]
    exact (integral_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ => hint_ij i j).symm
  rw [h1]
  have hint_q : IntegrableOn (fun s : ℝ => star v ⬝ᵥ (res σ0 s * ρ0.mat * res σ0 s).mulVec v) J volume := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact integrable_finsetSum univ fun i _ =>
      integrable_finsetSum univ fun j _ => ((hint i j).mul_const (v j)).const_mul (star (v i))
  exact (Complex.reCLM.integral_comp_comm hint_q).symm

lemma O2Mat_id (σ0 : DensityMatrix r) (hσ0 : σ0.mat.PosDef) : O2Mat σ0 σ0 = 1 := by
  have hspec (s : ℝ) (hs : 0 < s) :
      res σ0 s * σ0.mat * res σ0 s =
        basis σ0 * diagR (fun i => eig σ0 i / (eig σ0 i + s) ^ 2) * (basis σ0)ᴴ := by
    rw [res_spectral σ0 hs, basis_diag σ0]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (basis σ0)ᴴ (basis σ0), basis_left σ0, Matrix.one_mul,
      ← Matrix.mul_assoc (basis σ0)ᴴ (basis σ0), basis_left σ0, Matrix.one_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, diagR, diagR, diagR,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i j; by_cases hij : i = j
    · subst hij; simp [sq, div_eq_mul_inv]; ring
    · simp [hij]
  have hentry (k : Fin r) :
      IntegrableOn (fun s : ℝ => eig σ0 k / (eig σ0 k + s) ^ 2) J volume ∧
      ∫ s in J, (eig σ0 k / (eig σ0 k + s) ^ 2) = 1 := by
    have hμ : 0 < eig σ0 k := hσ0.eigenvalues_pos k
    have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(eig σ0 k) / (eig σ0 k + x))
        (eig σ0 k / (eig σ0 k + s) ^ 2) s := by
      intro s hs
      have hpos : 0 < eig σ0 k + s := add_pos_of_pos_of_nonneg hμ hs
      have h1 : HasDerivAt (fun x : ℝ => eig σ0 k + x) 1 s := (hasDerivAt_id s).const_add _
      have h2 := (hasDerivAt_const s (-(eig σ0 k))).div h1 hpos.ne'
      convert h2 using 1; field_simp; ring
    have htend : Filter.Tendsto (fun x : ℝ => -(eig σ0 k) / (eig σ0 k + x)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => eig σ0 k + x) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul (-(eig σ0 k))
    have hint_k : IntegrableOn (fun x : ℝ => eig σ0 k / (eig σ0 k + x) ^ 2) J volume :=
      integrableOn_Ioi_deriv_of_nonneg' (a := 0) (l := 0)
        (fun s hs => hderiv s hs) (fun s hs => by positivity) htend
    refine ⟨hint_k, ?_⟩
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := (0 : ℝ))
      (fun s hs => hderiv s hs) hint_k htend
    rw [hval]; simp [hμ.ne']
  ext i j
  simp only [O2Mat, Matrix.of_apply]
  have hcongr : ∀ s ∈ J, (res σ0 s * σ0.mat * res σ0 s) i j =
      ∑ k : Fin r, (basis σ0 i k * (basis σ0)ᴴ k j) * ((eig σ0 k / (eig σ0 k + s) ^ 2 : ℝ) : ℂ) := by
    intro s hs
    rw [hspec s hs]
    simp only [Matrix.mul_apply, diagR, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint_sum : ∫ x in J, ∑ k : Fin r,
      (basis σ0 i k * (basis σ0)ᴴ k j) * ((eig σ0 k / (eig σ0 k + x) ^ 2 : ℝ) : ℂ) =
      ∑ k : Fin r, ∫ x in J,
        (basis σ0 i k * (basis σ0)ᴴ k j) * ((eig σ0 k / (eig σ0 k + x) ^ 2 : ℝ) : ℂ) :=
    integral_finsetSum univ fun k _ =>
      ((hentry k).1.ofReal.const_mul (basis σ0 i k * (basis σ0)ᴴ k j))
  rw [hint_sum]
  have hterm (k : Fin r) :
      ∫ s in J, (basis σ0 i k * (basis σ0)ᴴ k j) * ((eig σ0 k / (eig σ0 k + s) ^ 2 : ℝ) : ℂ) =
        basis σ0 i k * (basis σ0)ᴴ k j := by
    have hof : ∫ s in J, ((eig σ0 k / (eig σ0 k + s) ^ 2 : ℝ) : ℂ) =
        ((∫ s in J, eig σ0 k / (eig σ0 k + s) ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hentry k).1
    rw [integral_const_mul, hof, (hentry k).2, Complex.ofReal_one, mul_one]
  simp_rw [hterm]
  have := congrFun (congrFun (basis_right σ0) i) j
  simpa [Matrix.mul_apply] using this

lemma O2Mat_pos_and_le (ρ0 σ0 : DensityMatrix r) {κ : ℝ} (hσ0 : σ0.mat.PosDef)
    (hdom' : ρ0.mat ≤ (κ : ℂ) • σ0.mat) :
    (O2Mat ρ0 σ0).PosSemidef ∧ O2Mat ρ0 σ0 ≤ (κ : ℂ) • (1 : M) ∧
    (O2Mat ρ0 σ0 * σ0.mat).trace.re = 1 := by
  have hid_eq := O2Mat_id σ0 hσ0
  have him (H : M) (hH : H.IsHermitian) (v : Fin r → ℂ) : 0 = (star v ⬝ᵥ H.mulVec v).im := by
    symm
    apply Complex.conj_eq_iff_im.mp
    change star (star v ⬝ᵥ H.mulVec v) = star v ⬝ᵥ H.mulVec v
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (H j i) = H i j := by
      have := congrFun (congrFun hH.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hij]; ring
  have hpos : (O2Mat ρ0 σ0).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨O2Mat_herm ρ0 σ0 hσ0, fun v => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨?_, him _ (O2Mat_herm ρ0 σ0 hσ0) v⟩
    rw [O2Mat_quad ρ0 σ0 hσ0 v]
    refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
    have hp : (res σ0 s * ρ0.mat * res σ0 s).PosSemidef := by
      have h1 := ρ0.posSemidef.conjTranspose_mul_mul_same (res σ0 s)
      rwa [(res_psd σ0 hs).isHermitian.eq] at h1
    exact (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg v)).1
  have hle : O2Mat ρ0 σ0 ≤ (κ : ℂ) • (1 : M) := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hherm : ((κ : ℂ) • (1 : M) - O2Mat ρ0 σ0).IsHermitian := by
      have h1 : ((κ : ℂ) • (1 : M)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Complex.star_def, Complex.conj_ofReal]
      exact h1.sub (O2Mat_herm ρ0 σ0 hσ0)
    refine ⟨hherm, fun v => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨?_, him _ hherm v⟩
    have hsub : (star v ⬝ᵥ ((κ : ℂ) • (1 : M) - O2Mat ρ0 σ0).mulVec v).re =
        κ * (star v ⬝ᵥ (O2Mat σ0 σ0).mulVec v).re - (star v ⬝ᵥ (O2Mat ρ0 σ0).mulVec v).re := by
      rw [hid_eq, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hint_q (A : DensityMatrix r) :
        IntegrableOn (fun s : ℝ => (star v ⬝ᵥ (res σ0 s * A.mat * res σ0 s).mulVec v).re) J volume := by
      have h1 : IntegrableOn (fun s : ℝ => star v ⬝ᵥ (res σ0 s * A.mat * res σ0 s).mulVec v) J volume := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact integrable_finsetSum univ fun i _ =>
          integrable_finsetSum univ fun j _ =>
            ((O2Mat_entry_integrable A σ0 hσ0 i j).mul_const (v j)).const_mul (star (v i))
      exact Complex.reCLM.integrable_comp h1
    rw [hsub, O2Mat_quad σ0 σ0 hσ0 v, O2Mat_quad ρ0 σ0 hσ0 v, ← integral_const_mul,
      ← integral_sub ((hint_q σ0).const_mul κ) (hint_q ρ0)]
    refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
    have hdiff := (Matrix.le_iff.mp hdom').conjTranspose_mul_mul_same (res σ0 s)
    rw [(res_psd σ0 hs).isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul] at hdiff
    have hv := (Complex.nonneg_iff.mp (hdiff.dotProduct_mulVec_nonneg v)).1
    simpa [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Complex.re_ofReal_mul] using hv
  refine ⟨hpos, hle, ?_⟩
  rw [O2Mat_trace_re ρ0 σ0 hσ0 σ0.mat]
  have hswap : ∫ s in J, (ρ0.mat * (res σ0 s * σ0.mat * res σ0 s)).trace.re =
      ∫ s in J, (σ0.mat * (res σ0 s * ρ0.mat * res σ0 s)).trace.re := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm ρ0.mat, Matrix.mul_assoc,
      Matrix.trace_mul_comm (res σ0 s), Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hswap, ← O2Mat_trace_re σ0 σ0 hσ0 ρ0.mat, hid_eq, Matrix.one_mul, ρ0.trace_one, Complex.one_re]

/-- Second-moment bound for `O₂ = O2Mat ρ0 σ0` under `σ`:
`Tr(O₂² σ) ≤ 3 κ` whenever `68 κ η₀ ≤ 1` and `1 - F(σ0, σ) ≤ 17 η₀`. -/
theorem O2_var_bound (σ ρ0 σ0 : DensityMatrix r) {κ η₀ : ℝ}
    (hk : 0 < κ) (hσ0 : σ0.mat.PosDef) (hdom' : ρ0.mat ≤ (κ : ℂ) • σ0.mat)
    (hfσ : 1 - rootFidelity σ0 σ ≤ 17 * η₀) (hsmall : 68 * κ * η₀ ≤ 1) :
    (O2Mat ρ0 σ0 * O2Mat ρ0 σ0 * σ.mat).trace.re ≤ 3 * κ := by
  obtain ⟨hpos, hle, htr⟩ := O2Mat_pos_and_le ρ0 σ0 hσ0 hdom'
  have hsq : O2Mat ρ0 σ0 * O2Mat ρ0 σ0 ≤ (κ : ℂ) • O2Mat ρ0 σ0 := psd_sq_le_smul hpos hle
  have hdiff := (posSemidef_mul_trace_nonneg (Matrix.le_iff.mp hsq) σ.posSemidef).1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.re_ofReal_mul] at hdiff
  have htr_le : (O2Mat ρ0 σ0 * σ.mat).trace.re ≤ 3 := by
    have hbp := binary_povm_transfer σ σ0 hpos hk hle
    rw [htr] at hbp
    nlinarith
  nlinarith

/-- Complete operational Stage-2 POVM for Theorem 1(c):
given Stage-1 smoothed anchors `(ρ0, σ0)` satisfying `ρ0 ≤ κ σ0`, `ρ0, σ0 ≥ (η₀/r) I_r`,
`1 - F(ρ0, ρ) ≤ 17 η₀`, `1 - F(σ0, σ) ≤ 17 η₀`, `340 κ η₀ log(e² r / η₀) ≤ ε / 3`, and
`68 κ η₀ ≤ 1`, measuring `O₁` and `O₂` in their eigenbases on
`S₂ = max 1 ⌈144 (V₁ + 3κ) / ε²⌉₊` independent pairs `(ρ, σ)` estimates `D(ρ ‖ σ)` within `ε`
with failure probability at most `1/6`. -/
theorem linearization_stage2 (hr : 0 < r) (ρ0 σ0 : DensityMatrix r) {κ η₀ ε : ℝ}
    (hk : 1 ≤ κ) (hη0 : 0 < η₀) (hη1 : η₀ ≤ 1) (hε : 0 < ε)
    (hdom' : ρ0.mat ≤ (κ : ℂ) • σ0.mat)
    (hρ0 : ((η₀ / r : ℝ) : ℂ) • (1 : M) ≤ ρ0.mat)
    (hσ0 : ((η₀ / r : ℝ) : ℂ) • (1 : M) ≤ σ0.mat)
    (hbud : 340 * κ * η₀ * Real.log (Real.exp 2 * r / η₀) ≤ ε / 3)
    (hsmall : 68 * κ * η₀ ≤ 1)
    {S₂ : ℕ} (hS2_pos : 0 < S₂)
    (hS2_ge : 144 * (2 * (4 / Real.exp 1 ^ 2 + Real.log (Real.exp 1 + κ) ^ 2) +
      68 * η₀ * Real.log (r / η₀) ^ 2 + 3 * κ) / ε ^ 2 ≤ S₂) :
    ∃ (N : ((Fin S₂ → Fin r) × (Fin S₂ → Fin r)) → Op (Hist S₂ (Fin r × Fin r)))
      (out : ((Fin S₂ → Fin r) × (Fin S₂ → Fin r)) → ℝ),
      (∀ p, (N p).PosSemidef) ∧ ∑ p, N p = 1 ∧
      ∀ (ρ σ : DensityMatrix r),
        ρ.mat ≤ (κ : ℂ) • σ.mat →
        1 - rootFidelity ρ0 ρ ≤ 17 * η₀ →
        1 - rootFidelity σ0 σ ≤ 17 * η₀ →
        (∑ p, if ε < |out p - entropyD ρ σ| then
          (N p * power S₂ (ρ.mat ⊗ₖ σ.mat)).trace.re else 0) ≤ 1 / 6 := by
  let V₁ : ℝ := 2 * (4 / Real.exp 1 ^ 2 + Real.log (Real.exp 1 + κ) ^ 2) +
    68 * η₀ * Real.log (r / η₀) ^ 2
  have hα : 0 < η₀ / r := div_pos hη0 (by exact_mod_cast hr)
  have hpos_one : (((η₀ / r : ℝ) : ℂ) • (1 : M)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hα)
  have hσ0_pd : σ0.mat.PosDef := by
    have hdiff := Matrix.le_iff.mp hσ0
    have heq : σ0.mat = ((η₀ / r : ℝ) : ℂ) • (1 : M) + (σ0.mat - ((η₀ / r : ℝ) : ℂ) • (1 : M)) := by abel
    rw [heq]; exact hpos_one.add_posSemidef hdiff
  let O₁ : M := stateLog ρ0 - stateLog σ0
  have hO1 : O₁.IsHermitian := (stateLog_herm ρ0).sub (stateLog_herm σ0)
  let O₂ : M := O2Mat ρ0 σ0
  have hO2 : O₂.IsHermitian := O2Mat_herm ρ0 σ0 hσ0_pd
  let M₁ (x : Fin S₂ → Fin r) : Op (Hist S₂ (Fin r)) :=
    Product.measure (H := fun _ : Fin S₂ => Fin r) (Y := fun _ : Fin S₂ => Fin r)
      (fun _ => eigenPOVM hO1) x
  let M₂ (y : Fin S₂ → Fin r) : Op (Hist S₂ (Fin r)) :=
    Product.measure (H := fun _ : Fin S₂ => Fin r) (Y := fun _ : Fin S₂ => Fin r)
      (fun _ => eigenPOVM hO2) y
  let N (p : (Fin S₂ → Fin r) × (Fin S₂ → Fin r)) : Op (Hist S₂ (Fin r × Fin r)) :=
    (M₁ p.1 ⊗ₖ M₂ p.2).submatrix (pairEquiv S₂ (Fin r)) (pairEquiv S₂ (Fin r))
  let out (p : (Fin S₂ → Fin r) × (Fin S₂ → Fin r)) : ℝ :=
    1 + (∑ a : Fin S₂, hO1.eigenvalues (p.1 a)) / S₂ -
      (∑ a : Fin S₂, hO2.eigenvalues (p.2 a)) / S₂
  have hM1_pos (x) : (M₁ x).PosSemidef := tensor_pos fun _ => eigenPOVM_pos hO1 _
  have hM2_pos (y) : (M₂ y).PosSemidef := tensor_pos fun _ => eigenPOVM_pos hO2 _
  have hM1_sum : ∑ x, M₁ x = 1 :=
    measure_complete (fun _ => eigenPOVM hO1) (fun _ => eigenPOVM_sum hO1)
  have hM2_sum : ∑ y, M₂ y = 1 :=
    measure_complete (fun _ => eigenPOVM hO2) (fun _ => eigenPOVM_sum hO2)
  refine ⟨N, out, ?_, ?_, ?_⟩
  · intro p; exact ((hM1_pos p.1).kronecker (hM2_pos p.2)).submatrix _
  · have hsum : ∑ p : (Fin S₂ → Fin r) × (Fin S₂ → Fin r), (M₁ p.1 ⊗ₖ M₂ p.2) =
        (1 : Op (Hist S₂ (Fin r) × Hist S₂ (Fin r))) := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ a, ∑ b, (M₁ a ⊗ₖ M₂ b) = M₁ a ⊗ₖ ∑ b, M₂ b := by
        intro a; ext u v; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]
      simp_rw [h1, hM2_sum]
      have h2 : ∑ a, (M₁ a ⊗ₖ (1 : Op (Hist S₂ (Fin r)))) = (∑ a, M₁ a) ⊗ₖ 1 := by
        ext u v; simp [Matrix.kroneckerMap_apply, Finset.sum_mul]
      rw [h2, hM1_sum, Matrix.one_kronecker_one]
    have hsub : ∑ p : (Fin S₂ → Fin r) × (Fin S₂ → Fin r), N p =
        (∑ p : (Fin S₂ → Fin r) × (Fin S₂ → Fin r), (M₁ p.1 ⊗ₖ M₂ p.2)).submatrix
        (pairEquiv S₂ (Fin r)) (pairEquiv S₂ (Fin r)) := by
      ext u v; simp [N]
    rw [hsub, hsum]; ext u v; simp [Matrix.one_apply]
  · intro ρ σ hdom hfρ hfσ
    have hV1_nn : 0 ≤ V₁ := by unfold V₁; positivity
    have hsymρ : rootFidelity ρ ρ0 = rootFidelity ρ0 ρ := rootFidelity_symm ρ ρ0
    have hsymσ : rootFidelity σ σ0 = rootFidelity σ0 σ := rootFidelity_symm σ σ0
    have hfρ' : 1 - rootFidelity ρ ρ0 ≤ 17 * η₀ := by rw [hsymρ]; exact hfρ
    have hfσ' : 1 - rootFidelity σ σ0 ≤ 17 * η₀ := by rw [hsymσ]; exact hfσ
    have hbias := linearization_bias hr ρ σ ρ0 σ0 hk hη0 hη1 hdom hdom' hρ0 hσ0 hfρ' hfσ' hbud
    have hlin_eq : linearized ρ σ ρ0 σ0 = 1 + (O₁ * ρ.mat).trace.re - (O₂ * σ.mat).trace.re := by
      unfold linearized
      dsimp only [O₁, O₂]
      rw [Matrix.trace_mul_comm ρ.mat (stateLog ρ0 - stateLog σ0), ← O2Mat_trace_re ρ0 σ0 hσ0_pd σ.mat]
    have hprob (p : (Fin S₂ → Fin r) × (Fin S₂ → Fin r)) :
        (N p * power S₂ (ρ.mat ⊗ₖ σ.mat)).trace.re =
          (M₁ p.1 * power S₂ ρ.mat).trace.re * (M₂ p.2 * power S₂ σ.mat).trace.re := by
      have hp : power S₂ (ρ.mat ⊗ₖ σ.mat) =
          (power S₂ ρ.mat ⊗ₖ power S₂ σ.mat).submatrix (pairEquiv S₂ (Fin r)) (pairEquiv S₂ (Fin r)) := by
        ext u v
        simp only [power, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
          pairEquiv, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
      dsimp only [N]
      rw [hp, trace_submatrix_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
      have h1 := Product.trace_prob (hM1_pos p.1) (power_pos ρ.posSemidef S₂)
      have h2 := Product.trace_prob (hM2_pos p.2) (power_pos σ.posSemidef S₂)
      rw [← h1, ← h2]; simp [Complex.mul_re]
    let p₁ (x : Fin S₂ → Fin r) : ℝ := (M₁ x * power S₂ ρ.mat).trace.re
    let p₂ (y : Fin S₂ → Fin r) : ℝ := (M₂ y * power S₂ σ.mat).trace.re
    have hp1_nn (x) : 0 ≤ p₁ x :=
      Observation.expectation_nonneg (hM1_pos x).nonneg (power_pos ρ.posSemidef S₂)
    have hp2_nn (y) : 0 ≤ p₂ y :=
      Observation.expectation_nonneg (hM2_pos y).nonneg (power_pos σ.posSemidef S₂)
    have hp1_sum : ∑ x, p₁ x = 1 := by
      have h1 : ∑ x : Fin S₂ → Fin r, (M₁ x * power S₂ ρ.mat).trace.re =
          ((∑ x : Fin S₂ → Fin r, M₁ x) * power S₂ ρ.mat).trace.re := by
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      change ∑ x : Fin S₂ → Fin r, (M₁ x * power S₂ ρ.mat).trace.re = 1
      rw [h1, hM1_sum, Matrix.one_mul]
      have htr : (power S₂ ρ.mat).trace = 1 := by
        change (tensor (H := fun _ : Fin S₂ => Fin r) (fun _ => ρ.mat)).trace = 1
        rw [tensor_trace]; simp [ρ.trace_one]
      rw [htr, Complex.one_re]
    have hp2_sum : ∑ y, p₂ y = 1 := by
      have h1 : ∑ y : Fin S₂ → Fin r, (M₂ y * power S₂ σ.mat).trace.re =
          ((∑ y : Fin S₂ → Fin r, M₂ y) * power S₂ σ.mat).trace.re := by
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      change ∑ y : Fin S₂ → Fin r, (M₂ y * power S₂ σ.mat).trace.re = 1
      rw [h1, hM2_sum, Matrix.one_mul]
      have htr : (power S₂ σ.mat).trace = 1 := by
        change (tensor (H := fun _ : Fin S₂ => Fin r) (fun _ => σ.mat)).trace = 1
        rw [tensor_trace]; simp [σ.trace_one]
      rw [htr, Complex.one_re]
    have hfail1 : (∑ x, if ε / 3 < |(∑ a : Fin S₂, hO1.eigenvalues (x a)) / S₂ - (O₁ * ρ.mat).trace.re|
        then p₁ x else 0) ≤ 1 / 12 := by
      have hc := (eigenbasis_chebyshev hO1 hS2_pos (show 0 < ε / 3 by positivity) ρ).2.2
      have hv := O1_var_bound hr ρ ρ0 σ0 (by linarith) hη0 hη1 hdom' hρ0 hσ0 hfρ
      have hle : (O₁ * O₁ * ρ.mat).trace.re / (S₂ * (ε / 3) ^ 2) ≤ 1 / 12 := by
        rw [div_le_iff₀ (by positivity : 0 < (S₂ : ℝ) * (ε / 3) ^ 2)]
        have hS2_mul : 144 * (V₁ + 3 * κ) ≤ (S₂ : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hS2_ge
        nlinarith [hv, hS2_mul, hk]
      exact hc.trans hle
    have hfail2 : (∑ y, if ε / 3 < |(∑ a : Fin S₂, hO2.eigenvalues (y a)) / S₂ - (O₂ * σ.mat).trace.re|
        then p₂ y else 0) ≤ 1 / 12 := by
      have hc := (eigenbasis_chebyshev hO2 hS2_pos (show 0 < ε / 3 by positivity) σ).2.2
      have hv := O2_var_bound σ ρ0 σ0 (by linarith) hσ0_pd hdom' hfσ hsmall
      have hle : (O₂ * O₂ * σ.mat).trace.re / (S₂ * (ε / 3) ^ 2) ≤ 1 / 12 := by
        rw [div_le_iff₀ (by positivity : 0 < (S₂ : ℝ) * (ε / 3) ^ 2)]
        have hS2_mul : 144 * (V₁ + 3 * κ) ≤ (S₂ : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hS2_ge
        nlinarith [hv, hS2_mul, hV1_nn]
      exact hc.trans hle
    simp_rw [hprob]
    rw [Fintype.sum_prod_type]
    have hpt (x y : Fin S₂ → Fin r) :
        (if ε < |out (x, y) - entropyD ρ σ| then p₁ x * p₂ y else 0) ≤
          (if ε / 3 < |(∑ a : Fin S₂, hO1.eigenvalues (x a)) / S₂ - (O₁ * ρ.mat).trace.re|
            then p₁ x * p₂ y else 0) +
          (if ε / 3 < |(∑ a : Fin S₂, hO2.eigenvalues (y a)) / S₂ - (O₂ * σ.mat).trace.re|
            then p₁ x * p₂ y else 0) := by
      by_cases hbad : ε < |out (x, y) - entropyD ρ σ|
      · simp only [hbad, ↓reduceIte]
        by_cases h1 : ε / 3 < |(∑ a : Fin S₂, hO1.eigenvalues (x a)) / S₂ - (O₁ * ρ.mat).trace.re|
        · simp only [h1, ↓reduceIte]
          have h2 : 0 ≤ if ε / 3 < |(∑ a : Fin S₂, hO2.eigenvalues (y a)) / S₂ - (O₂ * σ.mat).trace.re|
              then p₁ x * p₂ y else 0 := by
            split_ifs; exact mul_nonneg (hp1_nn x) (hp2_nn y); exact le_rfl
          linarith
        · by_cases h2 : ε / 3 < |(∑ a : Fin S₂, hO2.eigenvalues (y a)) / S₂ - (O₂ * σ.mat).trace.re|
          · simp only [h1, h2, ↓reduceIte, zero_add, le_refl]
          · exfalso
            have h1' := le_of_not_gt h1
            have h2' := le_of_not_gt h2
            have htri : |out (x, y) - entropyD ρ σ| ≤
                |(∑ a : Fin S₂, hO1.eigenvalues (x a)) / S₂ - (O₁ * ρ.mat).trace.re| +
                |(∑ a : Fin S₂, hO2.eigenvalues (y a)) / S₂ - (O₂ * σ.mat).trace.re| +
                |linearized ρ σ ρ0 σ0 - entropyD ρ σ| := by
              have hsplit : out (x, y) - entropyD ρ σ =
                  ((∑ a : Fin S₂, hO1.eigenvalues (x a)) / S₂ - (O₁ * ρ.mat).trace.re) -
                  ((∑ a : Fin S₂, hO2.eigenvalues (y a)) / S₂ - (O₂ * σ.mat).trace.re) +
                  (linearized ρ σ ρ0 σ0 - entropyD ρ σ) := by
                dsimp only [out]; rw [hlin_eq]; ring
              rw [hsplit]
              exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
            have hbias_abs : |linearized ρ σ ρ0 σ0 - entropyD ρ σ| ≤ ε / 3 := by
              rw [abs_sub_comm, abs_of_nonneg hbias.1]; exact hbias.2
            linarith
      · simp only [hbad, ↓reduceIte]
        exact add_nonneg
          (by split_ifs; exact mul_nonneg (hp1_nn x) (hp2_nn y); exact le_rfl)
          (by split_ifs; exact mul_nonneg (hp1_nn x) (hp2_nn y); exact le_rfl)
    calc
      ∑ x, ∑ y, (if ε < |out (x, y) - entropyD ρ σ| then p₁ x * p₂ y else 0)
        ≤ ∑ x, ∑ y, ((if ε / 3 < |(∑ a : Fin S₂, hO1.eigenvalues (x a)) / S₂ - (O₁ * ρ.mat).trace.re|
            then p₁ x * p₂ y else 0) +
            (if ε / 3 < |(∑ a : Fin S₂, hO2.eigenvalues (y a)) / S₂ - (O₂ * σ.mat).trace.re|
            then p₁ x * p₂ y else 0)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
      _ = (∑ x, if ε / 3 < |(∑ a : Fin S₂, hO1.eigenvalues (x a)) / S₂ - (O₁ * ρ.mat).trace.re|
            then p₁ x else 0) +
          (∑ y, if ε / 3 < |(∑ a : Fin S₂, hO2.eigenvalues (y a)) / S₂ - (O₂ * σ.mat).trace.re|
            then p₂ y else 0) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h1 : ε / 3 < |(∑ a : Fin S₂, hO1.eigenvalues (x a)) / S₂ - (O₁ * ρ.mat).trace.re|
          · simp only [h1, ↓reduceIte, ← Finset.mul_sum, hp2_sum, mul_one]
          · simp [h1]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h2 : ε / 3 < |(∑ a : Fin S₂, hO2.eigenvalues (y a)) / S₂ - (O₂ * σ.mat).trace.re|
          · simp only [h2, ↓reduceIte, ← Finset.sum_mul, hp1_sum, one_mul]
          · simp [h2]
      _ ≤ 1 / 12 + 1 / 12 := add_le_add hfail1 hfail2
      _ = 1 / 6 := by norm_num

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.LinearizationAlg
