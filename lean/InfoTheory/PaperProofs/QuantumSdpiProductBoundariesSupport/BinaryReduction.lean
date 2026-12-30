import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.BinaryReductionCore

/-!
# Quantum-Output Binary Reduction and CQ Channel Reduction (Theorem 1(2))

This module proves **Theorem 1(2)** of the manuscript:
1. `quantum_output_binary_reduction`: `commutingEtaD umegakiRelEntropy N = binaryEtaD N`
   for every finite-dimensional quantum channel `N` with input dimension `d₁ ≥ 2` (eq. (5)).
2. `cqChannel`, `cqBinaryRestriction`, `cq_etaD_eq_commuting`, `cq_etaD_eq_sup_binary`:
   for every classical–quantum channel `N(ρ) = ∑ x, ⟨x|ρ|x⟩ τ_x`,
   `η_D(N) = c(N) = sup_{x ≠ y} η_D(N|_{{x, y}})`.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-- Binary-mixture supremum of eq. (5): supremum of `D(N(ρ_p) ‖ N(ρ_q)) / D(Bern(p) ‖ Bern(q))`
over orthonormal pure pairs `|φ₀⟩ ⊥ |φ₁⟩` and `p, q ∈ (0, 1)` with `p ≠ q`. -/
def binaryEtaD {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) : ℝ :=
  sSup { r : ℝ | ∃ (φ₀ φ₁ : Fin d₁ → ℂ)
    (hφ₀ : ∑ i, ‖φ₀ i‖ ^ 2 = 1) (hφ₁ : ∑ i, ‖φ₁ i‖ ^ 2 = 1),
    (∑ i, star (φ₀ i) * φ₁ i = 0) ∧
    ∃ (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1),
    p ≠ q ∧
    r = (umegakiRelEntropy.D
          (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le))
          (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le))).toReal /
        bernKl p q }

lemma stdBasis_norm_sq {d : ℕ} (k : Fin d) :
    ∑ i : Fin d, ‖(Pi.single k (1 : ℂ) : Fin d → ℂ) i‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single k]
  · simp [Pi.single_eq_same]
  · intro i _ hik; simp [Pi.single_eq_of_ne hik]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma stdBasis_orth {d : ℕ} {k l : Fin d} (hkl : k ≠ l) :
    ∑ i : Fin d, star ((Pi.single k (1 : ℂ) : Fin d → ℂ) i) *
      (Pi.single l (1 : ℂ) : Fin d → ℂ) i = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hik : i = k
  · subst hik; simp [Pi.single_eq_of_ne hkl]
  · simp [Pi.single_eq_of_ne hik]

lemma binaryEtaD_set_nonempty {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (N : QuantumChannel d₁ d₂) :
    { r : ℝ | ∃ (φ₀ φ₁ : Fin d₁ → ℂ)
      (hφ₀ : ∑ i, ‖φ₀ i‖ ^ 2 = 1) (hφ₁ : ∑ i, ‖φ₁ i‖ ^ 2 = 1),
      (∑ i, star (φ₀ i) * φ₁ i = 0) ∧
      ∃ (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1),
      p ≠ q ∧
      r = (umegakiRelEntropy.D
            (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le))
            (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le))).toReal /
          bernKl p q }.Nonempty :=
  ⟨_, Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨1, by omega⟩ 1,
    stdBasis_norm_sq _, stdBasis_norm_sq _,
    stdBasis_orth (by simp [Fin.ext_iff]),
    1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

lemma binaryEtaD_bddAbove {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) :
    BddAbove { r : ℝ | ∃ (φ₀ φ₁ : Fin d₁ → ℂ)
      (hφ₀ : ∑ i, ‖φ₀ i‖ ^ 2 = 1) (hφ₁ : ∑ i, ‖φ₁ i‖ ^ 2 = 1),
      (∑ i, star (φ₀ i) * φ₁ i = 0) ∧
      ∃ (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1),
      p ≠ q ∧
      r = (umegakiRelEntropy.D
            (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le))
            (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le))).toReal /
          bernKl p q } := by
  refine ⟨1, ?_⟩
  rintro r ⟨φ₀, φ₁, hφ₀, hφ₁, horth, p, q, hp0, hp1, hq0, hq1, hne, rfl⟩
  have hD := umegakiD_binaryPureMix φ₀ φ₁ hφ₀ hφ₁ horth hp0.le hp1.le hq0 hq1
  have hbk_pos : 0 < bernKl p q := bernKl_pos hp0.le hp1.le hq0 hq1 hne
  have hpos : 0 < umegakiRelEntropy.D (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le)
      (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le) := by
    change 0 < umegakiD _ _; rw [hD]; exact ENNReal.ofReal_pos.mpr hbk_pos
  have hfin : umegakiRelEntropy.D (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le)
      (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le) < ⊤ := by
    change umegakiD _ _ < ⊤; rw [hD]; exact ENNReal.ofReal_lt_top
  have hden : (umegakiRelEntropy.D (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le)
      (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le)).toReal = bernKl p q := by
    change (umegakiD _ _).toReal = _; rw [hD, ENNReal.toReal_ofReal hbk_pos.le]
  rw [← hden]
  exact etaD_ratio_le_one umegakiRelEntropy N _ _ hpos hfin

lemma commutingEtaD_set_nonempty {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (N : QuantumChannel d₁ d₂) :
    { r : ℝ | ∃ ρ σ : DensityMatrix d₁,
      ρ.mat * σ.mat = σ.mat * ρ.mat ∧
      0 < umegakiRelEntropy.D ρ σ ∧ umegakiRelEntropy.D ρ σ < ⊤ ∧
      r = (umegakiRelEntropy.D (applyDensity N ρ) (applyDensity N σ)).toReal /
          (umegakiRelEntropy.D ρ σ).toReal }.Nonempty := by
  let e₀ : Fin d₁ → ℂ := Pi.single ⟨0, by omega⟩ 1
  let e₁ : Fin d₁ → ℂ := Pi.single ⟨1, by omega⟩ 1
  have he₀ := stdBasis_norm_sq (⟨0, by omega⟩ : Fin d₁)
  have he₁ := stdBasis_norm_sq (⟨1, by omega⟩ : Fin d₁)
  have horth : ∑ i, star (e₀ i) * e₁ i = 0 := stdBasis_orth (by simp [Fin.ext_iff])
  let ρ := binaryPureMix e₀ e₁ he₀ he₁ (1 / 4) (by norm_num) (by norm_num)
  let σ := binaryPureMix e₀ e₁ he₀ he₁ (1 / 2) (by norm_num) (by norm_num)
  have hD := umegakiD_binaryPureMix e₀ e₁ he₀ he₁ horth (p := 1 / 4) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbk := bernKl_pos (p := 1 / 4) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_, ρ, σ, binaryPureMix_comm e₀ e₁ he₀ he₁ horth (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by change 0 < umegakiD ρ σ; rw [hD]; exact ENNReal.ofReal_pos.mpr hbk,
    by change umegakiD ρ σ < ⊤; rw [hD]; exact ENNReal.ofReal_lt_top, rfl⟩

lemma etaD_set_nonempty {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (N : QuantumChannel d₁ d₂) :
    { r : ℝ | ∃ ρ σ : DensityMatrix d₁,
      0 < umegakiRelEntropy.D ρ σ ∧ umegakiRelEntropy.D ρ σ < ⊤ ∧
      r = (umegakiRelEntropy.D (applyDensity N ρ) (applyDensity N σ)).toReal /
          (umegakiRelEntropy.D ρ σ).toReal }.Nonempty := by
  obtain ⟨r, ρ, σ, _, hpos, hfin, hr⟩ := commutingEtaD_set_nonempty hd₁ N
  exact ⟨r, ρ, σ, hpos, hfin, hr⟩

/-- **Theorem 1(2), Part A (Quantum-Output Binary Reduction, eq. (5)):**
For every finite-dimensional quantum channel `N` with input dimension `d₁ ≥ 2`,
`commutingEtaD umegakiRelEntropy N = binaryEtaD N`. -/
theorem quantum_output_binary_reduction {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (N : QuantumChannel d₁ d₂) :
    commutingEtaD umegakiRelEntropy N = binaryEtaD N := by
  have hcomm_bdd : BddAbove { r : ℝ | ∃ ρ σ : DensityMatrix d₁,
      ρ.mat * σ.mat = σ.mat * ρ.mat ∧
      0 < umegakiRelEntropy.D ρ σ ∧ umegakiRelEntropy.D ρ σ < ⊤ ∧
      r = (umegakiRelEntropy.D (applyDensity N ρ) (applyDensity N σ)).toReal /
          (umegakiRelEntropy.D ρ σ).toReal } := by
    refine ⟨1, ?_⟩
    rintro r ⟨ρ, σ, _, hpos, hfin, rfl⟩
    exact etaD_ratio_le_one umegakiRelEntropy N ρ σ hpos hfin
  have hge : binaryEtaD N ≤ commutingEtaD umegakiRelEntropy N := by
    refine csSup_le (binaryEtaD_set_nonempty hd₁ N) ?_
    rintro r ⟨φ₀, φ₁, hφ₀, hφ₁, horth, p, q, hp0, hp1, hq0, hq1, hne, rfl⟩
    let ρ := binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le
    let σ := binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le
    have hD := umegakiD_binaryPureMix φ₀ φ₁ hφ₀ hφ₁ horth hp0.le hp1.le hq0 hq1
    have hbk_pos : 0 < bernKl p q := bernKl_pos hp0.le hp1.le hq0 hq1 hne
    have hpos : 0 < umegakiRelEntropy.D ρ σ := by
      change 0 < umegakiD ρ σ; rw [hD]; exact ENNReal.ofReal_pos.mpr hbk_pos
    have hfin : umegakiRelEntropy.D ρ σ < ⊤ := by
      change umegakiD ρ σ < ⊤; rw [hD]; exact ENNReal.ofReal_lt_top
    have hden : (umegakiRelEntropy.D ρ σ).toReal = bernKl p q := by
      change (umegakiD ρ σ).toReal = _; rw [hD, ENNReal.toReal_ofReal hbk_pos.le]
    exact le_csSup hcomm_bdd
      ⟨ρ, σ, binaryPureMix_comm φ₀ φ₁ hφ₀ hφ₁ horth _ _ _ _, hpos, hfin, by rw [hden]⟩
  have hle : commutingEtaD umegakiRelEntropy N ≤ binaryEtaD N := by
    refine csSup_le (commutingEtaD_set_nonempty hd₁ N) ?_
    rintro r ⟨ρ, σ, hcomm, hpos, hfin, rfl⟩
    obtain ⟨U, P, Q, hU_l, hU_r, hρ_sp, hσ_sp⟩ :=
      simultaneous_diag_hermitian ρ.posSemidef.isHermitian σ.posSemidef.isHermitian hcomm
    have hP_nn : ∀ i, 0 ≤ P i := fun i => by
      have h := (posSemidef_diag_entry (posSemidef_conj ρ.posSemidef U) i).1
      have heq : Uᴴ * ρ.mat * U = Matrix.diagonal (fun k => (P k : ℂ)) := by
        calc Uᴴ * ρ.mat * U = (Uᴴ * U) * Matrix.diagonal (fun k => (P k : ℂ)) * (Uᴴ * U) := by
              rw [hρ_sp]; simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun k => (P k : ℂ)) := by rw [hU_l, Matrix.one_mul, Matrix.mul_one]
      rw [heq, Matrix.diagonal_apply_eq, Complex.ofReal_re] at h
      exact h
    have hQ_nn : ∀ i, 0 ≤ Q i := fun i => by
      have h := (posSemidef_diag_entry (posSemidef_conj σ.posSemidef U) i).1
      have heq : Uᴴ * σ.mat * U = Matrix.diagonal (fun k => (Q k : ℂ)) := by
        calc Uᴴ * σ.mat * U = (Uᴴ * U) * Matrix.diagonal (fun k => (Q k : ℂ)) * (Uᴴ * U) := by
              rw [hσ_sp]; simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun k => (Q k : ℂ)) := by rw [hU_l, Matrix.one_mul, Matrix.mul_one]
      rw [heq, Matrix.diagonal_apply_eq, Complex.ofReal_re] at h
      exact h
    have hP_sum : ∑ i : Fin d₁, P i = 1 := by
      have ht := ρ.trace_one
      rw [hρ_sp, Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal,
        ← Complex.ofReal_sum] at ht
      exact Complex.ofReal_injective ht
    have hQ_sum : ∑ i : Fin d₁, Q i = 1 := by
      have ht := σ.trace_one
      rw [hσ_sp, Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal,
        ← Complex.ofReal_sum] at ht
      exact Complex.ofReal_injective ht
    have hD_kl : umegakiRelEntropy.D ρ σ = klDivENN P Q :=
      umegakiD_same_basis ρ σ hP_nn hQ_nn hU_l hU_r hρ_sp hσ_sp
    have hsupp : ∀ i, 0 < P i → 0 < Q i := by
      intro i hPi
      by_contra hle
      have htop : klDivENN P Q = ⊤ := if_pos ⟨i, hPi, not_lt.mp hle⟩
      rw [hD_kl, htop] at hfin
      exact lt_irrefl ⊤ hfin
    let rv : Fin d₁ → ℝ := fun i => if 0 < Q i then P i / Q i else 0
    have hrv_nn : ∀ i, 0 ≤ rv i := fun i => by
      dsimp only [rv]; split_ifs with h
      · exact div_nonneg (hP_nn i) h.le
      · exact le_rfl
    have hrvQ : ∀ i, rv i * Q i = P i := fun i => by
      dsimp only [rv]; split_ifs with h
      · exact div_mul_cancel₀ _ h.ne'
      · rw [zero_mul]; by_contra hne
        exact h (hsupp i (lt_of_le_of_ne (hP_nn i) hne))
    have hrvQ_sum : ∑ i : Fin d₁, rv i * Q i = 1 := by simp_rw [hrvQ]; exact hP_sum
    let mkState (w : Fin d₁ → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : DensityMatrix d₁ :=
      { mat := U * Matrix.diagonal (fun i => (w i : ℂ)) * Uᴴ
        posSemidef := by
          have h1 := posSemidef_conj
            (Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hw0 i)) Uᴴ
          simpa [Matrix.conjTranspose_conjTranspose] using h1
        trace_one := by
          rw [Matrix.trace_mul_cycle, hU_l, Matrix.one_mul, Matrix.trace_diagonal,
            ← Complex.ofReal_sum, hw1, Complex.ofReal_one] }
    let f : (Fin d₁ → ℝ) → ℝ := fun q =>
      if h : (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∑ i, rv i * q i = 1) then
        (umegakiRelEntropy.D
          (applyDensity N (mkState (fun i => rv i * q i) (fun i => mul_nonneg (hrv_nn i) (h.1 i)) h.2.2))
          (applyDensity N (mkState q h.1 h.2.1))).toReal
      else 0
    have hD_poly : ∀ (q : Fin d₁ → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
        (hqr : ∑ i, rv i * q i = 1),
        umegakiRelEntropy.D
          (mkState (fun i => rv i * q i) (fun i => mul_nonneg (hrv_nn i) (hq0 i)) hqr)
          (mkState q hq0 hq1) =
        ENNReal.ofReal (∑ i : Fin d₁, q i * (rv i * Real.log (rv i))) := by
      intro q hq0 hq1 hqr
      change umegakiD _ _ = _
      rw [umegakiD_same_basis _ _ (fun i => mul_nonneg (hrv_nn i) (hq0 i)) hq0 hU_l hU_r rfl rfl]
      unfold klDivENN
      have hno : ¬ ∃ i : Fin d₁, 0 < rv i * q i ∧ q i ≤ 0 := by
        rintro ⟨i, hpos_i, hqi⟩
        have : rv i * q i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hrv_nn i) hqi
        linarith
      rw [if_neg hno]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hpos_i : 0 < rv i * q i
      · have hqi_pos : 0 < q i := by
          by_contra hle; have := mul_nonpos_of_nonneg_of_nonpos (hrv_nn i) (not_lt.mp hle); linarith
        rw [if_pos hpos_i, mul_div_cancel_right₀ _ hqi_pos.ne']; ring
      · rw [if_neg hpos_i]
        have h0 : rv i * q i = 0 := le_antisymm (not_lt.mp hpos_i) (mul_nonneg (hrv_nn i) (hq0 i))
        rcases mul_eq_zero.mp h0 with hr0 | hq0'
        · simp [hr0]
        · simp [hq0']
    have hf_conv : ∀ (q₁ q₂ : Fin d₁ → ℝ) (α : ℝ),
        (∀ i, 0 ≤ q₁ i) → (∑ i, q₁ i = 1) → (∑ i, rv i * q₁ i = 1) →
        (∀ i, 0 ≤ q₂ i) → (∑ i, q₂ i = 1) → (∑ i, rv i * q₂ i = 1) →
        0 ≤ α → α ≤ 1 →
        f (fun i => α * q₁ i + (1 - α) * q₂ i) ≤ α * f q₁ + (1 - α) * f q₂ := by
      intro q₁ q₂ α hq₁0 hq₁1 hq₁r hq₂0 hq₂1 hq₂r hα0 hα1
      have hq0 : ∀ i, 0 ≤ α * q₁ i + (1 - α) * q₂ i := fun i =>
        add_nonneg (mul_nonneg hα0 (hq₁0 i)) (mul_nonneg (sub_nonneg.mpr hα1) (hq₂0 i))
      have hq1 : ∑ i, (α * q₁ i + (1 - α) * q₂ i) = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq₁1, hq₂1]; ring
      have hqr : ∑ i, rv i * (α * q₁ i + (1 - α) * q₂ i) = 1 := by
        have : ∀ i, rv i * (α * q₁ i + (1 - α) * q₂ i) =
            α * (rv i * q₁ i) + (1 - α) * (rv i * q₂ i) := fun i => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hq₁r, hq₂r]; ring
      dsimp only [f]
      rw [dif_pos ⟨hq0, hq1, hqr⟩, dif_pos ⟨hq₁0, hq₁1, hq₁r⟩, dif_pos ⟨hq₂0, hq₂1, hq₂r⟩]
      let ρ₁ := mkState (fun i => rv i * q₁ i) (fun i => mul_nonneg (hrv_nn i) (hq₁0 i)) hq₁r
      let σ₁ := mkState q₁ hq₁0 hq₁1
      let ρ₂ := mkState (fun i => rv i * q₂ i) (fun i => mul_nonneg (hrv_nn i) (hq₂0 i)) hq₂r
      let σ₂ := mkState q₂ hq₂0 hq₂1
      have hmix_ρ : applyDensity N (mkState (fun i => rv i * (α * q₁ i + (1 - α) * q₂ i))
          (fun i => mul_nonneg (hrv_nn i) (hq0 i)) hqr) =
          mixDensity α hα0 hα1 (applyDensity N ρ₁) (applyDensity N ρ₂) := by
        refine densityMatrix_ext ?_
        have hmat : (mkState (fun i => rv i * (α * q₁ i + (1 - α) * q₂ i))
            (fun i => mul_nonneg (hrv_nn i) (hq0 i)) hqr).mat =
            (mixDensity α hα0 hα1 ρ₁ ρ₂).mat := by
          dsimp only [mkState, mixDensity, ρ₁, ρ₂]
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
            ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
            ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]; ring
          · simp [hij]
        change N.applyMat _ = (α : ℂ) • N.applyMat ρ₁.mat + ((1 - α : ℝ) : ℂ) • N.applyMat ρ₂.mat
        rw [hmat, mixDensity]
        simp only [QuantumChannel.applyMat, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, ← Finset.smul_sum]
      have hmix_σ : applyDensity N (mkState (fun i => α * q₁ i + (1 - α) * q₂ i) hq0 hq1) =
          mixDensity α hα0 hα1 (applyDensity N σ₁) (applyDensity N σ₂) := by
        refine densityMatrix_ext ?_
        have hmat : (mkState (fun i => α * q₁ i + (1 - α) * q₂ i) hq0 hq1).mat =
            (mixDensity α hα0 hα1 σ₁ σ₂).mat := by
          dsimp only [mkState, mixDensity, σ₁, σ₂]
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
            ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
            ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
          · simp [hij]
        change N.applyMat _ = (α : ℂ) • N.applyMat σ₁.mat + ((1 - α : ℝ) : ℂ) • N.applyMat σ₂.mat
        rw [hmat, mixDensity]
        simp only [QuantumChannel.applyMat, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [hmix_ρ, hmix_σ]
      have hjc := umegakiRelEntropy.joint_convex_pair α hα0 hα1
        (applyDensity N ρ₁) (applyDensity N ρ₂) (applyDensity N σ₁) (applyDensity N σ₂)
      have hfin1 : umegakiRelEntropy.D (applyDensity N ρ₁) (applyDensity N σ₁) < ⊤ :=
        lt_of_le_of_lt (umegakiRelEntropy.dpi N ρ₁ σ₁) (by rw [hD_poly q₁ hq₁0 hq₁1 hq₁r]; exact ENNReal.ofReal_lt_top)
      have hfin2 : umegakiRelEntropy.D (applyDensity N ρ₂) (applyDensity N σ₂) < ⊤ :=
        lt_of_le_of_lt (umegakiRelEntropy.dpi N ρ₂ σ₂) (by rw [hD_poly q₂ hq₂0 hq₂1 hq₂r]; exact ENNReal.ofReal_lt_top)
      have hfin_rhs : ENNReal.ofReal α * umegakiRelEntropy.D (applyDensity N ρ₁) (applyDensity N σ₁) +
          ENNReal.ofReal (1 - α) * umegakiRelEntropy.D (applyDensity N ρ₂) (applyDensity N σ₂) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1.ne,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2.ne⟩
      have hle' := ENNReal.toReal_mono hfin_rhs hjc
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1.ne)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2.ne),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1)] at hle'
      exact hle'
    have hf_zero : ∀ q : Fin d₁ → ℝ,
        (∀ i, 0 ≤ q i) → (∑ i, q i = 1) → (∑ i, rv i * q i = 1) →
        (∑ i, q i * (rv i * Real.log (rv i))) = 0 → f q ≤ 0 := by
      intro q hq0 hq1 hqr hg0
      dsimp only [f]
      rw [dif_pos ⟨hq0, hq1, hqr⟩]
      have hD0 : umegakiRelEntropy.D
          (mkState (fun i => rv i * q i) (fun i => mul_nonneg (hrv_nn i) (hq0 i)) hqr)
          (mkState q hq0 hq1) = 0 := by
        rw [hD_poly q hq0 hq1 hqr, hg0, ENNReal.ofReal_zero]
      have heq := (umegakiRelEntropy.eq_zero_iff _ _).mp hD0
      rw [heq, (umegakiRelEntropy.eq_zero_iff _ _).mpr rfl]
      simp
    have hρ_mk : mkState (fun i => rv i * Q i) (fun i => mul_nonneg (hrv_nn i) (hQ_nn i)) hrvQ_sum = ρ := by
      refine densityMatrix_ext ?_
      dsimp only [mkState]
      simp_rw [hrvQ]; exact hρ_sp.symm
    have hσ_mk : mkState Q hQ_nn hQ_sum = σ := densityMatrix_ext hσ_sp.symm
    have hgQ_eq : (umegakiRelEntropy.D ρ σ).toReal = ∑ i : Fin d₁, Q i * (rv i * Real.log (rv i)) := by
      have h1 := hD_poly Q hQ_nn hQ_sum hrvQ_sum
      rw [hρ_mk, hσ_mk] at h1
      have hpos' : 0 < (umegakiRelEntropy.D ρ σ).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
      rw [h1] at hpos' ⊢
      have hg_pos : 0 < ∑ i : Fin d₁, Q i * (rv i * Real.log (rv i)) := by
        by_contra hle
        rw [ENNReal.ofReal_of_nonpos (not_lt.mp hle)] at hpos'
        simp at hpos'
      rw [ENNReal.toReal_ofReal hg_pos.le]
    have hgQ_pos : 0 < ∑ i : Fin d₁, Q i * (rv i * Real.log (rv i)) := by
      rw [← hgQ_eq]; exact ENNReal.toReal_pos hpos.ne' hfin.ne
    obtain ⟨q, hq0, hq1, hqr, hq_card, hgq_pos, hratio_le⟩ :=
      polytope_two_support_reduction rv hrv_nn f hf_conv hf_zero d₁ Q
        ((Finset.card_filter_le _ _).trans (by simp)) hQ_nn hQ_sum hrvQ_sum hgQ_pos
    have hfQ_eq : f Q = (umegakiRelEntropy.D (applyDensity N ρ) (applyDensity N σ)).toReal := by
      dsimp only [f]; rw [dif_pos ⟨hQ_nn, hQ_sum, hrvQ_sum⟩, hρ_mk, hσ_mk]
    rw [hfQ_eq, ← hgQ_eq] at hratio_le
    set Sq := Finset.univ.filter (fun i : Fin d₁ => 0 < q i)
    have hSq_card : Sq.card = 2 := by
      have hne0 : Sq.card ≠ 0 := by
        intro h0
        have hemp : Sq = ∅ := Finset.card_eq_zero.mp h0
        have hzero : ∑ i : Fin d₁, q i = 0 := Finset.sum_eq_zero fun i _ =>
          le_antisymm (not_lt.mp fun h => by
            have : i ∈ Sq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this) (hq0 i)
        linarith
      have hne1 : Sq.card ≠ 1 := by
        intro h1
        obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
        have hother : ∀ i : Fin d₁, i ≠ i₀ → q i = 0 := fun i hne =>
          le_antisymm (not_lt.mp fun h => hne (Finset.mem_singleton.mp
            (hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))) (hq0 i)
        have hqi0 : q i₀ = 1 := by
          rw [← hq1, Finset.sum_eq_single i₀ (fun i _ h => hother i h) (fun h => absurd (Finset.mem_univ i₀) h)]
        have hri0 : rv i₀ = 1 := by
          have h := hqr
          rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hother i hi, mul_zero])
            (fun h => absurd (Finset.mem_univ i₀) h), hqi0, mul_one] at h
          exact h
        have hg0 : ∑ i : Fin d₁, q i * (rv i * Real.log (rv i)) = 0 := by
          rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hother i hi, zero_mul])
            (fun h => absurd (Finset.mem_univ i₀) h), hri0, Real.log_one, mul_zero, mul_zero]
        linarith
      omega
    obtain ⟨i₀, i₁, hi01, hSq_eq⟩ := Finset.card_eq_two.mp hSq_card
    have hq_other : ∀ i : Fin d₁, i ≠ i₀ → i ≠ i₁ → q i = 0 := fun i h0 h1 =>
      le_antisymm (not_lt.mp fun h => by
        have hm : i ∈ Sq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        rw [hSq_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim h0 h1) (hq0 i)
    have hqi0_pos : 0 < q i₀ := (Finset.mem_filter.mp (show i₀ ∈ Sq by rw [hSq_eq]; simp)).2
    have hqi1_pos : 0 < q i₁ := (Finset.mem_filter.mp (show i₁ ∈ Sq by rw [hSq_eq]; simp)).2
    have hq_pair : q i₀ + q i₁ = 1 := by
      rw [← hq1, ← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) (fun i _ hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hq_other i hi.1 hi.2), Finset.sum_pair hi01]
    have hp_pair : rv i₀ * q i₀ + rv i₁ * q i₁ = 1 := by
      rw [← hqr, ← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) (fun i _ hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hq_other i hi.1 hi.2, mul_zero]), Finset.sum_pair hi01]
    let p₀ := rv i₀ * q i₀
    let q₀ := q i₀
    have hq₀0 : 0 < q₀ := hqi0_pos
    have hq₀1 : q₀ < 1 := by linarith
    have hp₀0 : 0 ≤ p₀ := mul_nonneg (hrv_nn i₀) hqi0_pos.le
    have hp₀1 : p₀ ≤ 1 := by
      have : 0 ≤ rv i₁ * q i₁ := mul_nonneg (hrv_nn i₁) hqi1_pos.le
      linarith
    let φ₀ : Fin d₁ → ℂ := fun k => U k i₀
    let φ₁ : Fin d₁ → ℂ := fun k => U k i₁
    have hφ₀ : ∑ k, ‖φ₀ k‖ ^ 2 = 1 := by
      have h := congrFun (congrFun hU_l i₀) i₀
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
      have hrew : ∑ k : Fin d₁, star (U k i₀) * U k i₀ = ∑ k : Fin d₁, ((‖φ₀ k‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun k _ => star_mul_eq_norm_sq (U k i₀)
      rw [hrew, ← Complex.ofReal_sum] at h
      exact Complex.ofReal_injective h
    have hφ₁ : ∑ k, ‖φ₁ k‖ ^ 2 = 1 := by
      have h := congrFun (congrFun hU_l i₁) i₁
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
      have hrew : ∑ k : Fin d₁, star (U k i₁) * U k i₁ = ∑ k : Fin d₁, ((‖φ₁ k‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun k _ => star_mul_eq_norm_sq (U k i₁)
      rw [hrew, ← Complex.ofReal_sum] at h
      exact Complex.ofReal_injective h
    have horth : ∑ k, star (φ₀ k) * φ₁ k = 0 := by
      have h := congrFun (congrFun hU_l i₀) i₁
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hi01, φ₀, φ₁] using h
    have hmk_bin : ∀ (w : Fin d₁ → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
        (hwo : ∀ i, i ≠ i₀ → i ≠ i₁ → w i = 0),
        mkState w hw0 hw1 = binaryPureMix φ₀ φ₁ hφ₀ hφ₁ (w i₀) (hw0 i₀)
          (by have := Finset.single_le_sum (fun i _ => hw0 i) (Finset.mem_univ i₀); linarith) := by
      intro w hw0 hw1 hwo
      have hw1' : w i₁ = 1 - w i₀ := by
        have hsum : w i₀ + w i₁ = 1 := by
          rw [← hw1, ← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) (fun i _ hi => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            exact hwo i hi.1 hi.2), Finset.sum_pair hi01]
        linarith
      refine densityMatrix_ext ?_
      ext a b
      simp only [mkState, binaryPureMix, mixDensity, pureState, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, φ₀, φ₁]
      have hterm : ∀ i : Fin d₁, (∑ j : Fin d₁, U a j * Matrix.diagonal (fun k => (w k : ℂ)) j i) * star (U b i) =
          U a i * (w i : ℂ) * star (U b i) := fun i => by
        rw [← Matrix.mul_apply, Matrix.mul_diagonal]
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) (fun i _ hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hwo i hi.1 hi.2, Complex.ofReal_zero, mul_zero, zero_mul]),
        Finset.sum_pair hi01, hw1']
      ring
    have hρq_eq : mkState (fun i => rv i * q i) (fun i => mul_nonneg (hrv_nn i) (hq0 i)) hqr =
        binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p₀ hp₀0 hp₀1 :=
      hmk_bin (fun i => rv i * q i) (fun i => mul_nonneg (hrv_nn i) (hq0 i)) hqr
        (fun i h0 h1 => by rw [hq_other i h0 h1, mul_zero])
    have hσq_eq : mkState q hq0 hq1 = binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q₀ hq₀0.le hq₀1.le :=
      hmk_bin q hq0 hq1 hq_other
    have hfq_eq : f q = (umegakiRelEntropy.D
        (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p₀ hp₀0 hp₀1))
        (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q₀ hq₀0.le hq₀1.le))).toReal := by
      dsimp only [f]; rw [dif_pos ⟨hq0, hq1, hqr⟩, hρq_eq, hσq_eq]
    have hne_pq : p₀ ≠ q₀ := by
      intro heq
      have hri0 : rv i₀ = 1 := by
        have : rv i₀ * q i₀ = 1 * q i₀ := by simpa [p₀, q₀] using heq
        exact mul_right_cancel₀ hqi0_pos.ne' this
      have hri1 : rv i₁ = 1 := by
        have : rv i₁ * q i₁ = 1 * q i₁ := by
          have : rv i₀ * q i₀ = q i₀ := by simpa [p₀, q₀] using heq
          linarith
        exact mul_right_cancel₀ hqi1_pos.ne' this
      have hg0 : ∑ i : Fin d₁, q i * (rv i * Real.log (rv i)) = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rw [hq_other i hi.1 hi.2, zero_mul]), Finset.sum_pair hi01, hri0, hri1]
        simp
      linarith
    have hgq_eq : ∑ i : Fin d₁, q i * (rv i * Real.log (rv i)) = bernKl p₀ q₀ := by
      have h1 := hD_poly q hq0 hq1 hqr
      rw [hρq_eq, hσq_eq] at h1
      have h2 := umegakiD_binaryPureMix φ₀ φ₁ hφ₀ hφ₁ horth hp₀0 hp₀1 hq₀0 hq₀1
      have h3 : ENNReal.ofReal (∑ i : Fin d₁, q i * (rv i * Real.log (rv i))) =
          ENNReal.ofReal (bernKl p₀ q₀) := by
        rw [← h1]; exact h2
      have hbk_pos := bernKl_pos hp₀0 hp₀1 hq₀0 hq₀1 hne_pq
      exact (ENNReal.ofReal_eq_ofReal_iff hgq_pos.le hbk_pos.le).mp h3
    rw [hfq_eq, hgq_eq] at hratio_le
    refine le_trans hratio_le ?_
    by_cases hp_int : 0 < p₀ ∧ p₀ < 1
    · exact le_csSup (binaryEtaD_bddAbove N)
        ⟨φ₀, φ₁, hφ₀, hφ₁, horth, p₀, q₀, hp_int.1, hp_int.2, hq₀0, hq₀1, hne_pq, rfl⟩
    · have hp_end : p₀ = 0 ∨ p₀ = 1 := by
        by_cases h0 : p₀ = 0
        · exact Or.inl h0
        · right
          have hpos0 : 0 < p₀ := lt_of_le_of_ne hp₀0 (Ne.symm h0)
          exact le_antisymm hp₀1 (not_lt.mp fun hlt => hp_int ⟨hpos0, hlt⟩)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let A := applyDensity N (pureState φ₀ hφ₀)
      let B := applyDensity N (pureState φ₁ hφ₁)
      have hNmix : ∀ (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1),
          applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ x hx0 hx1) = mixDensity x hx0 hx1 A B := by
        intro x hx0 hx1
        refine densityMatrix_ext ?_
        change N.applyMat ((x : ℂ) • (pureState φ₀ hφ₀).mat + ((1 - x : ℝ) : ℂ) • (pureState φ₁ hφ₁).mat) =
          (x : ℂ) • N.applyMat (pureState φ₀ hφ₀).mat + ((1 - x : ℝ) : ℂ) • N.applyMat (pureState φ₁ hφ₁).mat
        simp only [QuantumChannel.applyMat, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, ← Finset.smul_sum]
      obtain ⟨p, hp0, hp1, hp_ne_q, hpert⟩ := binaryMix_ratio_perturb_interior A B hp_end hq₀0 hq₀1 ε hε
      have hmem : (umegakiRelEntropy.D
          (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le))
          (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q₀ hq₀0.le hq₀1.le))).toReal /
          bernKl p q₀ ≤ binaryEtaD N :=
        le_csSup (binaryEtaD_bddAbove N)
          ⟨φ₀, φ₁, hφ₀, hφ₁, horth, p, q₀, hp0, hp1, hq₀0, hq₀1, hp_ne_q, rfl⟩
      rw [hNmix p₀ hp₀0 hp₀1, hNmix q₀ hq₀0.le hq₀1.le]
      rw [hNmix p hp0.le hp1.le, hNmix q₀ hq₀0.le hq₀1.le] at hmem
      change (umegakiD _ _).toReal / bernKl p₀ q₀ ≤ binaryEtaD N + ε
      change (umegakiD _ _).toReal / bernKl p q₀ ≤ binaryEtaD N at hmem
      linarith
  exact le_antisymm hle hge

/-! ### Classical–Quantum (CQ) Channels (Theorem 1(2), Part B) -/

/-- Computational-basis dephasing channel `Δ(ρ) = diag(ρ_{xx})`. -/
def dephasingChannel (d : ℕ) : QuantumChannel d d :=
  pinchingChannel (1 : Matrix (Fin d) (Fin d) ℂ) (by simp) (by simp)

lemma dephasingChannel_applyMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (dephasingChannel d).applyMat A = Matrix.diagonal (fun x => A x x) := by
  simp [dephasingChannel, pinchingChannel_applyMat]

/-- Classical–quantum (cq) channel `N(ρ) = ∑ x, ⟨x|ρ|x⟩ τ_x`. -/
def cqChannel {d₁ d₂ : ℕ} (τ : Fin d₁ → DensityMatrix d₂) : QuantumChannel d₁ d₂ where
  numKraus := d₁ * d₂
  kraus := fun idx =>
    let p := finProdFinEquiv.symm idx
    let x := p.1
    let j := p.2
    let hH := (τ x).posSemidef.isHermitian
    let U := hermEigUnitary hH
    let lam := hH.eigenvalues j
    Matrix.of fun r c => if c = x then (Real.sqrt lam : ℂ) * U r j else 0
  tracePreserving := by
    ext r c
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    by_cases hrc : r = c
    · subst hrc
      rw [if_pos rfl, Finset.sum_eq_single r]
      · simp only [Equiv.symm_apply_apply, ↓reduceIte]
        have htr := (τ r).trace_one
        let hH := (τ r).posSemidef.isHermitian
        let U := hermEigUnitary hH
        rw [hermEig_spectral hH, Matrix.trace_mul_cycle, hermEigUnitary_mul_self hH,
          Matrix.one_mul, Matrix.trace_diagonal] at htr
        rw [← htr]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcol : ∑ k : Fin d₂, star (U k j) * U k j = 1 := by
          have := congrFun (congrFun (hermEigUnitary_mul_self hH) j) j
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
        have hlam_nn : 0 ≤ hH.eigenvalues j := (τ r).posSemidef.eigenvalues_nonneg j
        calc ∑ k : Fin d₂, star ((Real.sqrt (hH.eigenvalues j) : ℂ) * U k j) *
              ((Real.sqrt (hH.eigenvalues j) : ℂ) * U k j)
            = ((Real.sqrt (hH.eigenvalues j) ^ 2 : ℝ) : ℂ) * ∑ k : Fin d₂, star (U k j) * U k j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [star_mul', Complex.star_def, Complex.ofReal_pow]; ring
          _ = (hH.eigenvalues j : ℂ) := by rw [hcol, mul_one, Real.sq_sqrt hlam_nn]
      · intro x _ hxr
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
          simp [Equiv.symm_apply_apply, Ne.symm hxr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · rw [if_neg hrc]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      simp only [Equiv.symm_apply_apply]
      by_cases hrx : r = x
      · subst hrx; simp [Ne.symm hrc]
      · simp [hrx]

lemma cqChannel_applyMat {d₁ d₂ : ℕ} (τ : Fin d₁ → DensityMatrix d₂)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (cqChannel τ).applyMat A = ∑ x : Fin d₁, A x x • (τ x).mat := by
  ext r s
  unfold QuantumChannel.applyMat cqChannel
  dsimp only
  rw [Matrix.sum_apply, Matrix.sum_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  let hH := (τ x).posSemidef.isHermitian
  let U := hermEigUnitary hH
  have hspec := congrFun (congrFun (hermEig_spectral hH) r) s
  rw [hspec]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdiag_j : ∑ k : Fin d₂, U r k * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) k j =
      U r j * (hH.eigenvalues j : ℂ) := by
    rw [← Matrix.mul_apply, Matrix.mul_diagonal]
  rw [hdiag_j]
  rw [Finset.sum_eq_single x _ (fun h => absurd (Finset.mem_univ x) h)]
  · rw [Finset.sum_eq_single x _ (fun h => absurd (Finset.mem_univ x) h)]
    · have hlam_nn : 0 ≤ hH.eigenvalues j := (τ x).posSemidef.eigenvalues_nonneg j
      simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
      calc (Real.sqrt (hH.eigenvalues j) : ℂ) * U r j * A x x *
            ((Real.sqrt (hH.eigenvalues j) : ℂ) * (starRingEnd ℂ) (U s j))
          = A x x * (U r j * ((Real.sqrt (hH.eigenvalues j) ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) (U s j)) := by
            rw [Complex.ofReal_pow]; ring
        _ = A x x * (U r j * (hH.eigenvalues j : ℂ) * (starRingEnd ℂ) (U s j)) := by
            rw [Real.sq_sqrt hlam_nn]
    · intro k _ hkx; simp [hkx]
  · intro k _ hkx; simp [hkx]

/-- Binary restriction `N|_{{x, y}}` of a cq channel `cqChannel τ` to inputs `{x, y}`. -/
def cqBinaryRestriction {d₁ d₂ : ℕ} (τ : Fin d₁ → DensityMatrix d₂) (x y : Fin d₁) :
    QuantumChannel 2 d₂ :=
  cqChannel (fun b => if b = 0 then τ x else τ y)

/-- **Theorem 1(2), Part B:** For every cq channel `N`, `η_D(N) = c(N)`. -/
theorem cq_etaD_eq_commuting {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (τ : Fin d₁ → DensityMatrix d₂) :
    etaD umegakiRelEntropy (cqChannel τ) = commutingEtaD umegakiRelEntropy (cqChannel τ) := by
  have hcomm_ne := commutingEtaD_set_nonempty hd₁ (cqChannel τ)
  have hge := commutingEtaD_le_etaD umegakiRelEntropy (cqChannel τ) hcomm_ne
  have hcomm_bdd : BddAbove { r : ℝ | ∃ ρ σ : DensityMatrix d₁,
      ρ.mat * σ.mat = σ.mat * ρ.mat ∧
      0 < umegakiRelEntropy.D ρ σ ∧ umegakiRelEntropy.D ρ σ < ⊤ ∧
      r = (umegakiRelEntropy.D (applyDensity (cqChannel τ) ρ)
            (applyDensity (cqChannel τ) σ)).toReal /
          (umegakiRelEntropy.D ρ σ).toReal } := by
    refine ⟨1, ?_⟩
    rintro r ⟨ρ, σ, _, hpos, hfin, rfl⟩
    exact etaD_ratio_le_one umegakiRelEntropy (cqChannel τ) ρ σ hpos hfin
  have hle : etaD umegakiRelEntropy (cqChannel τ) ≤ commutingEtaD umegakiRelEntropy (cqChannel τ) := by
    refine csSup_le (etaD_set_nonempty hd₁ (cqChannel τ)) ?_
    rintro r ⟨ρ, σ, hpos, hfin, rfl⟩
    let ρd := applyDensity (dephasingChannel d₁) ρ
    let σd := applyDensity (dephasingChannel d₁) σ
    have hNρ : applyDensity (cqChannel τ) ρd = applyDensity (cqChannel τ) ρ := by
      refine densityMatrix_ext ?_
      change (cqChannel τ).applyMat ((dephasingChannel d₁).applyMat ρ.mat) = (cqChannel τ).applyMat ρ.mat
      rw [cqChannel_applyMat, cqChannel_applyMat, dephasingChannel_applyMat]; simp
    have hNσ : applyDensity (cqChannel τ) σd = applyDensity (cqChannel τ) σ := by
      refine densityMatrix_ext ?_
      change (cqChannel τ).applyMat ((dephasingChannel d₁).applyMat σ.mat) = (cqChannel τ).applyMat σ.mat
      rw [cqChannel_applyMat, cqChannel_applyMat, dephasingChannel_applyMat]; simp
    have hcomm_d : ρd.mat * σd.mat = σd.mat * ρd.mat := by
      change (dephasingChannel d₁).applyMat ρ.mat * (dephasingChannel d₁).applyMat σ.mat =
        (dephasingChannel d₁).applyMat σ.mat * (dephasingChannel d₁).applyMat ρ.mat
      rw [dephasingChannel_applyMat, dephasingChannel_applyMat,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext x; ring
    have hdpi := umegakiRelEntropy.dpi (dephasingChannel d₁) ρ σ
    by_cases h0 : umegakiRelEntropy.D ρd σd = 0
    · have heq := (umegakiRelEntropy.eq_zero_iff ρd σd).mp h0
      have hN0 : umegakiRelEntropy.D (applyDensity (cqChannel τ) ρ) (applyDensity (cqChannel τ) σ) = 0 := by
        rw [← hNρ, ← hNσ, heq, (umegakiRelEntropy.eq_zero_iff _ _).mpr rfl]
      rw [hN0, ENNReal.toReal_zero, zero_div]
      obtain ⟨r₀, ρ₀, σ₀, hcm, hp0, hf0, hr0⟩ := hcomm_ne
      exact le_trans (by rw [hr0]; positivity) (le_csSup hcomm_bdd ⟨ρ₀, σ₀, hcm, hp0, hf0, hr0⟩)
    · have hpos_d : 0 < umegakiRelEntropy.D ρd σd := pos_iff_ne_zero.mpr h0
      have hfin_d : umegakiRelEntropy.D ρd σd < ⊤ := lt_of_le_of_lt hdpi hfin
      have hden_d_pos : 0 < (umegakiRelEntropy.D ρd σd).toReal := ENNReal.toReal_pos hpos_d.ne' hfin_d.ne
      have hstep : (umegakiRelEntropy.D (applyDensity (cqChannel τ) ρ)
            (applyDensity (cqChannel τ) σ)).toReal / (umegakiRelEntropy.D ρ σ).toReal ≤
          (umegakiRelEntropy.D (applyDensity (cqChannel τ) ρd)
            (applyDensity (cqChannel τ) σd)).toReal / (umegakiRelEntropy.D ρd σd).toReal := by
        rw [hNρ, hNσ]
        exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hden_d_pos (ENNReal.toReal_mono hfin.ne hdpi)
      exact le_trans hstep (le_csSup hcomm_bdd ⟨ρd, σd, hcomm_d, hpos_d, hfin_d, rfl⟩)
  exact le_antisymm hle hge

/-- **Theorem 1(2), Part C:** For every cq channel `N(ρ) = ∑ x, ⟨x|ρ|x⟩ τ_x` with `d₁ ≥ 2`,
`η_D(N) = sup_{x ≠ y} η_D(N|_{{x, y}})`. -/
theorem cq_etaD_eq_sup_binary {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (τ : Fin d₁ → DensityMatrix d₂) :
    etaD umegakiRelEntropy (cqChannel τ) =
      sSup { r : ℝ | ∃ x y : Fin d₁, x ≠ y ∧
        r = etaD umegakiRelEntropy (cqBinaryRestriction τ x y) } := by
  have hS_ne : { r : ℝ | ∃ x y : Fin d₁, x ≠ y ∧
      r = etaD umegakiRelEntropy (cqBinaryRestriction τ x y) }.Nonempty :=
    ⟨_, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], rfl⟩
  have hS_bdd : BddAbove { r : ℝ | ∃ x y : Fin d₁, x ≠ y ∧
      r = etaD umegakiRelEntropy (cqBinaryRestriction τ x y) } := by
    refine ⟨1, ?_⟩
    rintro r ⟨x, y, _, rfl⟩
    exact etaD_le_one umegakiRelEntropy _ (etaD_set_nonempty (by omega : 2 ≤ 2) _)
  have hge : sSup { r : ℝ | ∃ x y : Fin d₁, x ≠ y ∧
      r = etaD umegakiRelEntropy (cqBinaryRestriction τ x y) } ≤
      etaD umegakiRelEntropy (cqChannel τ) := by
    refine csSup_le hS_ne ?_
    rintro r ⟨x, y, hxy, rfl⟩
    refine csSup_le (etaD_set_nonempty (by omega : 2 ≤ 2) _) ?_
    rintro s ⟨ρ, σ, hpos, hfin, rfl⟩
    let ex : Fin d₁ → ℂ := Pi.single x 1
    let ey : Fin d₁ → ℂ := Pi.single y 1
    let ρd := applyDensity (dephasingChannel 2) ρ
    let σd := applyDensity (dephasingChannel 2) σ
    have hdpi := umegakiRelEntropy.dpi (dephasingChannel 2) ρ σ
    have hNρ : applyDensity (cqBinaryRestriction τ x y) ρd = applyDensity (cqBinaryRestriction τ x y) ρ := by
      refine densityMatrix_ext ?_
      change (cqBinaryRestriction τ x y).applyMat ((dephasingChannel 2).applyMat ρ.mat) =
        (cqBinaryRestriction τ x y).applyMat ρ.mat
      rw [cqBinaryRestriction, cqChannel_applyMat, cqChannel_applyMat, dephasingChannel_applyMat]; simp
    have hNσ : applyDensity (cqBinaryRestriction τ x y) σd = applyDensity (cqBinaryRestriction τ x y) σ := by
      refine densityMatrix_ext ?_
      change (cqBinaryRestriction τ x y).applyMat ((dephasingChannel 2).applyMat σ.mat) =
        (cqBinaryRestriction τ x y).applyMat σ.mat
      rw [cqBinaryRestriction, cqChannel_applyMat, cqChannel_applyMat, dephasingChannel_applyMat]; simp
    by_cases h0 : umegakiRelEntropy.D ρd σd = 0
    · have heq := (umegakiRelEntropy.eq_zero_iff ρd σd).mp h0
      have hN0 : umegakiRelEntropy.D (applyDensity (cqBinaryRestriction τ x y) ρ)
          (applyDensity (cqBinaryRestriction τ x y) σ) = 0 := by
        rw [← hNρ, ← hNσ, heq, (umegakiRelEntropy.eq_zero_iff _ _).mpr rfl]
      rw [hN0, ENNReal.toReal_zero, zero_div]
      obtain ⟨r₀, ρ₀, σ₀, hp0, hf0, hr0⟩ := etaD_set_nonempty hd₁ (cqChannel τ)
      exact le_trans (by rw [hr0]; positivity)
        (le_csSup (etaD_bddAbove umegakiRelEntropy (cqChannel τ)) ⟨ρ₀, σ₀, hp0, hf0, hr0⟩)
    · have hpos_d : 0 < umegakiRelEntropy.D ρd σd := pos_iff_ne_zero.mpr h0
      have hfin_d : umegakiRelEntropy.D ρd σd < ⊤ := lt_of_le_of_lt hdpi hfin
      have hden_d_pos : 0 < (umegakiRelEntropy.D ρd σd).toReal := ENNReal.toReal_pos hpos_d.ne' hfin_d.ne
      have hstep : (umegakiRelEntropy.D (applyDensity (cqBinaryRestriction τ x y) ρ)
            (applyDensity (cqBinaryRestriction τ x y) σ)).toReal / (umegakiRelEntropy.D ρ σ).toReal ≤
          (umegakiRelEntropy.D (applyDensity (cqBinaryRestriction τ x y) ρd)
            (applyDensity (cqBinaryRestriction τ x y) σd)).toReal / (umegakiRelEntropy.D ρd σd).toReal := by
        rw [hNρ, hNσ]
        exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hden_d_pos (ENNReal.toReal_mono hfin.ne hdpi)
      let p := (ρ.mat 0 0).re
      let q := (σ.mat 0 0).re
      have hρ_diag := fun k => posSemidef_diag_entry ρ.posSemidef k
      have hσ_diag := fun k => posSemidef_diag_entry σ.posSemidef k
      have hp0 : 0 ≤ p := (hρ_diag 0).1
      have hp1 : p ≤ 1 := by
        have ht := congrArg Complex.re ρ.trace_one
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at ht
        linarith [(hρ_diag 1).1]
      have hq0 : 0 ≤ q := (hσ_diag 0).1
      have hq1 : q ≤ 1 := by
        have ht := congrArg Complex.re σ.trace_one
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at ht
        linarith [(hσ_diag 1).1]
      let ρ' := binaryPureMix ex ey (stdBasis_norm_sq x) (stdBasis_norm_sq y) p hp0 hp1
      let σ' := binaryPureMix ex ey (stdBasis_norm_sq x) (stdBasis_norm_sq y) q hq0 hq1
      have hρd_eq : ρd.mat = diagProbMat ![p, 1 - p] := by
        change (dephasingChannel 2).applyMat ρ.mat = _
        rw [dephasingChannel_applyMat]
        ext i j; fin_cases i <;> fin_cases j
        · simp [diagProbMat, p, Complex.ext_iff, (hρ_diag 0).2]
        · simp [diagProbMat]
        · simp [diagProbMat]
        · have ht := ρ.trace_one
          simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht
          have h1 : ρ.mat 1 1 = 1 - ρ.mat 0 0 := eq_sub_of_add_eq' ht
          simp [diagProbMat, p, h1, Complex.ext_iff, (hρ_diag 0).2]
      have hσd_eq : σd.mat = diagProbMat ![q, 1 - q] := by
        change (dephasingChannel 2).applyMat σ.mat = _
        rw [dephasingChannel_applyMat]
        ext i j; fin_cases i <;> fin_cases j
        · simp [diagProbMat, q, Complex.ext_iff, (hσ_diag 0).2]
        · simp [diagProbMat]
        · simp [diagProbMat]
        · have ht := σ.trace_one
          simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at ht
          have h1 : σ.mat 1 1 = 1 - σ.mat 0 0 := eq_sub_of_add_eq' ht
          simp [diagProbMat, q, h1, Complex.ext_iff, (hσ_diag 0).2]
      have hρ'_diag : ρ'.mat = diagProbMat (fun i => if i = x then p else if i = y then 1 - p else 0) := by
        ext i j
        simp only [ρ', binaryPureMix, mixDensity, pureState, diagProbMat, Matrix.add_apply,
          Matrix.smul_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, ex, ey, Pi.single_apply]
        by_cases hij : i = j
        · subst hij
          by_cases hix : i = x
          · subst hix; simp [hxy]
          · by_cases hiy : i = y
            · subst hiy; simp [Ne.symm hxy]
            · simp [hix, hiy]
        · simp only [hij, ↓reduceIte]
          by_cases hix : i = x
          · subst hix; simp [Ne.symm hij, hxy]
          · by_cases hiy : i = y
            · subst hiy; simp [Ne.symm hij, Ne.symm hxy]
            · simp [hix, hiy]
      have hσ'_diag : σ'.mat = diagProbMat (fun i => if i = x then q else if i = y then 1 - q else 0) := by
        ext i j
        simp only [σ', binaryPureMix, mixDensity, pureState, diagProbMat, Matrix.add_apply,
          Matrix.smul_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, ex, ey, Pi.single_apply]
        by_cases hij : i = j
        · subst hij
          by_cases hix : i = x
          · subst hix; simp [hxy]
          · by_cases hiy : i = y
            · subst hiy; simp [Ne.symm hxy]
            · simp [hix, hiy]
        · simp only [hij, ↓reduceIte]
          by_cases hix : i = x
          · subst hix; simp [Ne.symm hij, hxy]
          · by_cases hiy : i = y
            · subst hiy; simp [Ne.symm hij, Ne.symm hxy]
            · simp [hix, hiy]
      have hD_eq : umegakiRelEntropy.D ρ' σ' = umegakiRelEntropy.D ρd σd := by
        rw [umegakiRelEntropy.diag_eq_kl _ _ ρ' σ' hρ'_diag hσ'_diag,
          umegakiRelEntropy.diag_eq_kl _ _ ρd σd hρd_eq hσd_eq]
        unfold klDivENN
        have hiff : (∃ b : Fin d₁, 0 < (if b = x then p else if b = y then 1 - p else 0) ∧
            (if b = x then q else if b = y then 1 - q else 0) ≤ 0) ↔
            (∃ b : Fin 2, 0 < ![p, 1 - p] b ∧ ![q, 1 - q] b ≤ 0) := by
          constructor
          · rintro ⟨b, hb1, hb2⟩
            by_cases hbx : b = x
            · subst hbx; exact ⟨0, by simpa using hb1, by simpa using hb2⟩
            · by_cases hby : b = y
              · subst hby; exact ⟨1, by simpa [Ne.symm hxy] using hb1, by simpa [Ne.symm hxy] using hb2⟩
              · simp [hbx, hby] at hb1
          · rintro ⟨b, hb1, hb2⟩
            fin_cases b
            · exact ⟨x, by simpa using hb1, by simpa using hb2⟩
            · exact ⟨y, by simpa [Ne.symm hxy] using hb1, by simpa [Ne.symm hxy] using hb2⟩
        by_cases hc : ∃ b : Fin 2, 0 < ![p, 1 - p] b ∧ ![q, 1 - q] b ≤ 0
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
          apply congrArg ENNReal.ofReal
          rw [← Finset.sum_subset (Finset.subset_univ {x, y}) (fun i _ hi => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.1, hi.2]), Finset.sum_pair hxy, Fin.sum_univ_two]
          simp only [↓reduceIte, Ne.symm hxy]
          rfl
      have hout_ρ : applyDensity (cqChannel τ) ρ' = applyDensity (cqBinaryRestriction τ x y) ρd := by
        refine densityMatrix_ext ?_
        change (cqChannel τ).applyMat ρ'.mat = (cqBinaryRestriction τ x y).applyMat ρd.mat
        rw [cqChannel_applyMat, cqBinaryRestriction, cqChannel_applyMat, hρd_eq, Fin.sum_univ_two]
        rw [← Finset.sum_subset (Finset.subset_univ {x, y}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hρ'_diag, diagProbMat, hi.1, hi.2]), Finset.sum_pair hxy]
        simp [hρ'_diag, diagProbMat, hxy, Ne.symm hxy]
      have hout_σ : applyDensity (cqChannel τ) σ' = applyDensity (cqBinaryRestriction τ x y) σd := by
        refine densityMatrix_ext ?_
        change (cqChannel τ).applyMat σ'.mat = (cqBinaryRestriction τ x y).applyMat σd.mat
        rw [cqChannel_applyMat, cqBinaryRestriction, cqChannel_applyMat, hσd_eq, Fin.sum_univ_two]
        rw [← Finset.sum_subset (Finset.subset_univ {x, y}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hσ'_diag, diagProbMat, hi.1, hi.2]), Finset.sum_pair hxy]
        simp [hσ'_diag, diagProbMat, hxy, Ne.symm hxy]
      refine le_trans hstep ?_
      rw [← hout_ρ, ← hout_σ, ← hD_eq]
      exact le_csSup (etaD_bddAbove umegakiRelEntropy (cqChannel τ))
        ⟨ρ', σ', hD_eq ▸ hpos_d, hD_eq ▸ hfin_d, rfl⟩
  have hle : etaD umegakiRelEntropy (cqChannel τ) ≤
      sSup { r : ℝ | ∃ x y : Fin d₁, x ≠ y ∧
        r = etaD umegakiRelEntropy (cqBinaryRestriction τ x y) } := by
    refine csSup_le (etaD_set_nonempty hd₁ (cqChannel τ)) ?_
    rintro r ⟨ρ, σ, hpos, hfin, rfl⟩
    let ρd := applyDensity (dephasingChannel d₁) ρ
    let σd := applyDensity (dephasingChannel d₁) σ
    have hNρ : applyDensity (cqChannel τ) ρd = applyDensity (cqChannel τ) ρ := by
      refine densityMatrix_ext ?_
      change (cqChannel τ).applyMat ((dephasingChannel d₁).applyMat ρ.mat) = (cqChannel τ).applyMat ρ.mat
      rw [cqChannel_applyMat, cqChannel_applyMat, dephasingChannel_applyMat]; simp
    have hNσ : applyDensity (cqChannel τ) σd = applyDensity (cqChannel τ) σ := by
      refine densityMatrix_ext ?_
      change (cqChannel τ).applyMat ((dephasingChannel d₁).applyMat σ.mat) = (cqChannel τ).applyMat σ.mat
      rw [cqChannel_applyMat, cqChannel_applyMat, dephasingChannel_applyMat]; simp
    have hdpi := umegakiRelEntropy.dpi (dephasingChannel d₁) ρ σ
    by_cases h0 : umegakiRelEntropy.D ρd σd = 0
    · have heq := (umegakiRelEntropy.eq_zero_iff ρd σd).mp h0
      have hN0 : umegakiRelEntropy.D (applyDensity (cqChannel τ) ρ)
          (applyDensity (cqChannel τ) σ) = 0 := by
        rw [← hNρ, ← hNσ, heq, (umegakiRelEntropy.eq_zero_iff _ _).mpr rfl]
      rw [hN0, ENNReal.toReal_zero, zero_div]
      obtain ⟨r₀, x, y, hxy, hr₀⟩ := hS_ne
      obtain ⟨s₀, ρ₀, σ₀, hp0, hf0, hs0⟩ := etaD_set_nonempty (by omega : 2 ≤ 2) (cqBinaryRestriction τ x y)
      have hr₀_nn : 0 ≤ r₀ := by
        rw [hr₀]
        exact le_trans (by rw [hs0]; positivity)
          (le_csSup (etaD_bddAbove umegakiRelEntropy (cqBinaryRestriction τ x y)) ⟨ρ₀, σ₀, hp0, hf0, hs0⟩)
      exact le_trans hr₀_nn (le_csSup hS_bdd ⟨x, y, hxy, hr₀⟩)
    · have hpos_d : 0 < umegakiRelEntropy.D ρd σd := pos_iff_ne_zero.mpr h0
      have hfin_d : umegakiRelEntropy.D ρd σd < ⊤ := lt_of_le_of_lt hdpi hfin
      have hden_d_pos : 0 < (umegakiRelEntropy.D ρd σd).toReal := ENNReal.toReal_pos hpos_d.ne' hfin_d.ne
      have hstep : (umegakiRelEntropy.D (applyDensity (cqChannel τ) ρ)
            (applyDensity (cqChannel τ) σ)).toReal / (umegakiRelEntropy.D ρ σ).toReal ≤
          (umegakiRelEntropy.D (applyDensity (cqChannel τ) ρd)
            (applyDensity (cqChannel τ) σd)).toReal / (umegakiRelEntropy.D ρd σd).toReal := by
        rw [hNρ, hNσ]
        exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hden_d_pos (ENNReal.toReal_mono hfin.ne hdpi)
      refine le_trans hstep ?_
      let P : Fin d₁ → ℝ := fun i => (ρ.mat i i).re
      let Q : Fin d₁ → ℝ := fun i => (σ.mat i i).re
      have hP_nn : ∀ i, 0 ≤ P i := fun i => (posSemidef_diag_entry ρ.posSemidef i).1
      have hQ_nn : ∀ i, 0 ≤ Q i := fun i => (posSemidef_diag_entry σ.posSemidef i).1
      have hP_sum : ∑ i, P i = 1 := by
        have ht := congrArg Complex.re ρ.trace_one
        simpa [Matrix.trace, Matrix.diag, Complex.re_sum, P] using ht
      have hQ_sum : ∑ i, Q i = 1 := by
        have ht := congrArg Complex.re σ.trace_one
        simpa [Matrix.trace, Matrix.diag, Complex.re_sum, Q] using ht
      have hρd_eq : ρd.mat = diagProbMat P := by
        change (dephasingChannel d₁).applyMat ρ.mat = _
        rw [dephasingChannel_applyMat]
        ext i j; by_cases hij : i = j
        · subst hij; simp [diagProbMat, P, Complex.ext_iff, (posSemidef_diag_entry ρ.posSemidef i).2]
        · simp [diagProbMat, hij]
      have hσd_eq : σd.mat = diagProbMat Q := by
        change (dephasingChannel d₁).applyMat σ.mat = _
        rw [dephasingChannel_applyMat]
        ext i j; by_cases hij : i = j
        · subst hij; simp [diagProbMat, Q, Complex.ext_iff, (posSemidef_diag_entry σ.posSemidef i).2]
        · simp [diagProbMat, hij]
      have hD_kl : umegakiRelEntropy.D ρd σd = klDivENN P Q :=
        umegakiRelEntropy.diag_eq_kl P Q ρd σd hρd_eq hσd_eq
      have hsupp : ∀ i, 0 < P i → 0 < Q i := by
        intro i hPi; by_contra hle
        have : klDivENN P Q = ⊤ := if_pos ⟨i, hPi, not_lt.mp hle⟩
        rw [hD_kl, this] at hfin_d; exact lt_irrefl ⊤ hfin_d
      let rv : Fin d₁ → ℝ := fun i => if 0 < Q i then P i / Q i else 0
      have hrv_nn : ∀ i, 0 ≤ rv i := fun i => by
        dsimp only [rv]; split_ifs with h
        · exact div_nonneg (hP_nn i) h.le
        · exact le_rfl
      have hrvQ : ∀ i, rv i * Q i = P i := fun i => by
        dsimp only [rv]; split_ifs with h
        · exact div_mul_cancel₀ _ h.ne'
        · rw [zero_mul]; by_contra hne
          exact h (hsupp i (lt_of_le_of_ne (hP_nn i) hne))
      have hrvQ_sum : ∑ i, rv i * Q i = 1 := by simp_rw [hrvQ]; exact hP_sum
      let mkDiag (w : Fin d₁ → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : DensityMatrix d₁ :=
        { mat := diagProbMat w
          posSemidef := Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hw0 i)
          trace_one := by rw [diagProbMat, Matrix.trace_diagonal, ← Complex.ofReal_sum, hw1, Complex.ofReal_one] }
      let f : (Fin d₁ → ℝ) → ℝ := fun q =>
        if h : (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∑ i, rv i * q i = 1) then
          (umegakiRelEntropy.D
            (applyDensity (cqChannel τ) (mkDiag (fun i => rv i * q i) (fun i => mul_nonneg (hrv_nn i) (h.1 i)) h.2.2))
            (applyDensity (cqChannel τ) (mkDiag q h.1 h.2.1))).toReal
        else 0
      have hD_poly : ∀ (q : Fin d₁ → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
          (hqr : ∑ i, rv i * q i = 1),
          umegakiRelEntropy.D
            (mkDiag (fun i => rv i * q i) (fun i => mul_nonneg (hrv_nn i) (hq0 i)) hqr)
            (mkDiag q hq0 hq1) =
          ENNReal.ofReal (∑ i : Fin d₁, q i * (rv i * Real.log (rv i))) := by
        intro q hq0 hq1 hqr
        rw [umegakiRelEntropy.diag_eq_kl _ _ _ _ rfl rfl]
        unfold klDivENN
        have hno : ¬ ∃ i : Fin d₁, 0 < rv i * q i ∧ q i ≤ 0 := by
          rintro ⟨i, hpos_i, hqi⟩
          have : rv i * q i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hrv_nn i) hqi
          linarith
        rw [if_neg hno]; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hpos_i : 0 < rv i * q i
        · have hqi_pos : 0 < q i := by
            by_contra hle; have := mul_nonpos_of_nonneg_of_nonpos (hrv_nn i) (not_lt.mp hle); linarith
          rw [if_pos hpos_i, mul_div_cancel_right₀ _ hqi_pos.ne']; ring
        · rw [if_neg hpos_i]
          have h0 := le_antisymm (not_lt.mp hpos_i) (mul_nonneg (hrv_nn i) (hq0 i))
          rcases mul_eq_zero.mp h0 with h1 | h2
          · simp [h1]
          · simp [h2]
      have hf_conv : ∀ (q₁ q₂ : Fin d₁ → ℝ) (α : ℝ),
          (∀ i, 0 ≤ q₁ i) → (∑ i, q₁ i = 1) → (∑ i, rv i * q₁ i = 1) →
          (∀ i, 0 ≤ q₂ i) → (∑ i, q₂ i = 1) → (∑ i, rv i * q₂ i = 1) →
          0 ≤ α → α ≤ 1 →
          f (fun i => α * q₁ i + (1 - α) * q₂ i) ≤ α * f q₁ + (1 - α) * f q₂ := by
        intro q₁ q₂ α hq₁0 hq₁1 hq₁r hq₂0 hq₂1 hq₂r hα0 hα1
        have hq0 : ∀ i, 0 ≤ α * q₁ i + (1 - α) * q₂ i := fun i =>
          add_nonneg (mul_nonneg hα0 (hq₁0 i)) (mul_nonneg (sub_nonneg.mpr hα1) (hq₂0 i))
        have hq1 : ∑ i, (α * q₁ i + (1 - α) * q₂ i) = 1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq₁1, hq₂1]; ring
        have hqr : ∑ i, rv i * (α * q₁ i + (1 - α) * q₂ i) = 1 := by
          have : ∀ i, rv i * (α * q₁ i + (1 - α) * q₂ i) = α * (rv i * q₁ i) + (1 - α) * (rv i * q₂ i) := fun i => by ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hq₁r, hq₂r]; ring
        dsimp only [f]
        rw [dif_pos ⟨hq0, hq1, hqr⟩, dif_pos ⟨hq₁0, hq₁1, hq₁r⟩, dif_pos ⟨hq₂0, hq₂1, hq₂r⟩]
        let ρ₁ := mkDiag (fun i => rv i * q₁ i) (fun i => mul_nonneg (hrv_nn i) (hq₁0 i)) hq₁r
        let σ₁ := mkDiag q₁ hq₁0 hq₁1
        let ρ₂ := mkDiag (fun i => rv i * q₂ i) (fun i => mul_nonneg (hrv_nn i) (hq₂0 i)) hq₂r
        let σ₂ := mkDiag q₂ hq₂0 hq₂1
        have hmix_ρ : applyDensity (cqChannel τ) (mkDiag (fun i => rv i * (α * q₁ i + (1 - α) * q₂ i))
            (fun i => mul_nonneg (hrv_nn i) (hq0 i)) hqr) =
            mixDensity α hα0 hα1 (applyDensity (cqChannel τ) ρ₁) (applyDensity (cqChannel τ) ρ₂) := by
          refine densityMatrix_ext ?_
          change (cqChannel τ).applyMat _ = (α : ℂ) • (cqChannel τ).applyMat ρ₁.mat +
            ((1 - α : ℝ) : ℂ) • (cqChannel τ).applyMat ρ₂.mat
          simp only [cqChannel_applyMat, mkDiag, diagProbMat, Matrix.diagonal_apply_eq, ρ₁, ρ₂,
            Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1; push_cast; ring
        have hmix_σ : applyDensity (cqChannel τ) (mkDiag (fun i => α * q₁ i + (1 - α) * q₂ i) hq0 hq1) =
            mixDensity α hα0 hα1 (applyDensity (cqChannel τ) σ₁) (applyDensity (cqChannel τ) σ₂) := by
          refine densityMatrix_ext ?_
          change (cqChannel τ).applyMat _ = (α : ℂ) • (cqChannel τ).applyMat σ₁.mat +
            ((1 - α : ℝ) : ℂ) • (cqChannel τ).applyMat σ₂.mat
          simp only [cqChannel_applyMat, mkDiag, diagProbMat, Matrix.diagonal_apply_eq, σ₁, σ₂,
            Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1; push_cast; ring
        rw [hmix_ρ, hmix_σ]
        have hjc := umegakiRelEntropy.joint_convex_pair α hα0 hα1
          (applyDensity (cqChannel τ) ρ₁) (applyDensity (cqChannel τ) ρ₂)
          (applyDensity (cqChannel τ) σ₁) (applyDensity (cqChannel τ) σ₂)
        have hfin1 : umegakiRelEntropy.D (applyDensity (cqChannel τ) ρ₁) (applyDensity (cqChannel τ) σ₁) < ⊤ :=
          lt_of_le_of_lt (umegakiRelEntropy.dpi (cqChannel τ) ρ₁ σ₁)
            (by rw [hD_poly q₁ hq₁0 hq₁1 hq₁r]; exact ENNReal.ofReal_lt_top)
        have hfin2 : umegakiRelEntropy.D (applyDensity (cqChannel τ) ρ₂) (applyDensity (cqChannel τ) σ₂) < ⊤ :=
          lt_of_le_of_lt (umegakiRelEntropy.dpi (cqChannel τ) ρ₂ σ₂)
            (by rw [hD_poly q₂ hq₂0 hq₂1 hq₂r]; exact ENNReal.ofReal_lt_top)
        have hfin_rhs : ENNReal.ofReal α * umegakiRelEntropy.D (applyDensity (cqChannel τ) ρ₁) (applyDensity (cqChannel τ) σ₁) +
            ENNReal.ofReal (1 - α) * umegakiRelEntropy.D (applyDensity (cqChannel τ) ρ₂) (applyDensity (cqChannel τ) σ₂) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1.ne,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2.ne⟩
        have hle' := ENNReal.toReal_mono hfin_rhs hjc
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1.ne)
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2.ne),
            ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1)] at hle'
        exact hle'
      have hf_zero : ∀ q : Fin d₁ → ℝ,
          (∀ i, 0 ≤ q i) → (∑ i, q i = 1) → (∑ i, rv i * q i = 1) →
          (∑ i, q i * (rv i * Real.log (rv i))) = 0 → f q ≤ 0 := by
        intro q hq0 hq1 hqr hg0
        dsimp only [f]; rw [dif_pos ⟨hq0, hq1, hqr⟩]
        have hD0 : umegakiRelEntropy.D
            (mkDiag (fun i => rv i * q i) (fun i => mul_nonneg (hrv_nn i) (hq0 i)) hqr)
            (mkDiag q hq0 hq1) = 0 := by rw [hD_poly q hq0 hq1 hqr, hg0, ENNReal.ofReal_zero]
        rw [(umegakiRelEntropy.eq_zero_iff _ _).mp hD0, (umegakiRelEntropy.eq_zero_iff _ _).mpr rfl]
        simp
      have hρd_mk : mkDiag (fun i => rv i * Q i) (fun i => mul_nonneg (hrv_nn i) (hQ_nn i)) hrvQ_sum = ρd := by
        refine densityMatrix_ext ?_; dsimp only [mkDiag]; simp_rw [hrvQ]; exact hρd_eq.symm
      have hσd_mk : mkDiag Q hQ_nn hQ_sum = σd := densityMatrix_ext hσd_eq.symm
      have hgQ_eq : (umegakiRelEntropy.D ρd σd).toReal = ∑ i : Fin d₁, Q i * (rv i * Real.log (rv i)) := by
        have h1 := hD_poly Q hQ_nn hQ_sum hrvQ_sum
        rw [hρd_mk, hσd_mk] at h1
        rw [h1] at hden_d_pos ⊢
        have hg_pos : 0 < ∑ i : Fin d₁, Q i * (rv i * Real.log (rv i)) := by
          by_contra hle; rw [ENNReal.ofReal_of_nonpos (not_lt.mp hle)] at hden_d_pos; simp at hden_d_pos
        rw [ENNReal.toReal_ofReal hg_pos.le]
      have hgQ_pos : 0 < ∑ i : Fin d₁, Q i * (rv i * Real.log (rv i)) := by rw [← hgQ_eq]; exact hden_d_pos
      obtain ⟨q, hq0, hq1, hqr, hq_card, hgq_pos, hratio_le⟩ :=
        polytope_two_support_reduction rv hrv_nn f hf_conv hf_zero d₁ Q
          ((Finset.card_filter_le _ _).trans (by simp)) hQ_nn hQ_sum hrvQ_sum hgQ_pos
      have hfQ_eq : f Q = (umegakiRelEntropy.D (applyDensity (cqChannel τ) ρd)
          (applyDensity (cqChannel τ) σd)).toReal := by
        dsimp only [f]; rw [dif_pos ⟨hQ_nn, hQ_sum, hrvQ_sum⟩, hρd_mk, hσd_mk]
      rw [hfQ_eq, ← hgQ_eq] at hratio_le
      refine le_trans hratio_le ?_
      set Sq := Finset.univ.filter (fun i : Fin d₁ => 0 < q i)
      have hSq_card : Sq.card = 2 := by
        have hne0 : Sq.card ≠ 0 := by
          intro h0; have hemp := Finset.card_eq_zero.mp h0
          have : ∑ i : Fin d₁, q i = 0 := Finset.sum_eq_zero fun i _ =>
            le_antisymm (not_lt.mp fun h => by
              have : i ∈ Sq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
              rw [hemp] at this; exact Finset.notMem_empty _ this) (hq0 i)
          linarith
        have hne1 : Sq.card ≠ 1 := by
          intro h1; obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
          have ho : ∀ i, i ≠ i₀ → q i = 0 := fun i hi =>
            le_antisymm (not_lt.mp fun h => hi (Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))) (hq0 i)
          have hqi0 : q i₀ = 1 := by rw [← hq1, Finset.sum_eq_single i₀ (fun i _ hi => ho i hi) (fun h => absurd (Finset.mem_univ i₀) h)]
          have hri0 : rv i₀ = 1 := by
            have := hqr
            rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [ho i hi, mul_zero]) (fun h => absurd (Finset.mem_univ i₀) h), hqi0, mul_one] at this
            exact this
          have hg0 : ∑ i, q i * (rv i * Real.log (rv i)) = 0 := by
            rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [ho i hi, zero_mul]) (fun h => absurd (Finset.mem_univ i₀) h), hri0, Real.log_one, mul_zero, mul_zero]
          linarith
        omega
      obtain ⟨x, y, hxy, hSq_eq⟩ := Finset.card_eq_two.mp hSq_card
      have hqo : ∀ i : Fin d₁, i ≠ x → i ≠ y → q i = 0 := fun i hx hy =>
        le_antisymm (not_lt.mp fun h => (Finset.mem_insert.mp (hSq_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)).elim hx (fun hm => hy (Finset.mem_singleton.mp hm))) (hq0 i)
      have hq_pair : q x + q y = 1 := by
        rw [← hq1, ← Finset.sum_subset (Finset.subset_univ {x, y}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; exact hqo i hi.1 hi.2), Finset.sum_pair hxy]
      have hp_pair : rv x * q x + rv y * q y = 1 := by
        rw [← hqr, ← Finset.sum_subset (Finset.subset_univ {x, y}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; rw [hqo i hi.1 hi.2, mul_zero]), Finset.sum_pair hxy]
      let ρ2 : DensityMatrix 2 :=
        { mat := diagProbMat ![rv x * q x, rv y * q y]
          posSemidef := Matrix.PosSemidef.diagonal fun b => by
            fin_cases b
            · exact Complex.zero_le_real.mpr (mul_nonneg (hrv_nn x) (hq0 x))
            · exact Complex.zero_le_real.mpr (mul_nonneg (hrv_nn y) (hq0 y))
          trace_one := by
            simp only [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, ← Complex.ofReal_add, hp_pair, Complex.ofReal_one] }
      let σ2 : DensityMatrix 2 :=
        { mat := diagProbMat ![q x, q y]
          posSemidef := Matrix.PosSemidef.diagonal fun b => by
            fin_cases b
            · exact Complex.zero_le_real.mpr (hq0 x)
            · exact Complex.zero_le_real.mpr (hq0 y)
          trace_one := by
            simp only [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, ← Complex.ofReal_add, hq_pair, Complex.ofReal_one] }
      have hD2 : umegakiRelEntropy.D ρ2 σ2 = ENNReal.ofReal (∑ i : Fin d₁, q i * (rv i * Real.log (rv i))) := by
        rw [umegakiRelEntropy.diag_eq_kl _ _ ρ2 σ2 rfl rfl]
        unfold klDivENN
        have hqx : 0 < q x := (Finset.mem_filter.mp (show x ∈ Sq by rw [hSq_eq]; simp)).2
        have hqy : 0 < q y := (Finset.mem_filter.mp (show y ∈ Sq by rw [hSq_eq]; simp)).2
        have hno : ¬ ∃ b : Fin 2, 0 < ![rv x * q x, rv y * q y] b ∧ ![q x, q y] b ≤ 0 := by
          rintro ⟨b, _, hle⟩; fin_cases b <;> simp at hle <;> linarith
        rw [if_neg hno]; congr 1
        rw [Fin.sum_univ_two, ← Finset.sum_subset (Finset.subset_univ {x, y}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; rw [hqo i hi.1 hi.2, zero_mul]),
          Finset.sum_pair hxy]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have hx_t : (if 0 < rv x * q x then rv x * q x * Real.log (rv x * q x / q x) else 0) =
            q x * (rv x * Real.log (rv x)) := by
          by_cases h : 0 < rv x * q x
          · rw [if_pos h, mul_div_cancel_right₀ _ hqx.ne']; ring
          · rw [if_neg h]
            have h0 : rv x = 0 := (mul_eq_zero.mp (le_antisymm (not_lt.mp h) (mul_nonneg (hrv_nn x) hqx.le))).resolve_right hqx.ne'
            simp [h0]
        have hy_t : (if 0 < rv y * q y then rv y * q y * Real.log (rv y * q y / q y) else 0) =
            q y * (rv y * Real.log (rv y)) := by
          by_cases h : 0 < rv y * q y
          · rw [if_pos h, mul_div_cancel_right₀ _ hqy.ne']; ring
          · rw [if_neg h]
            have h0 : rv y = 0 := (mul_eq_zero.mp (le_antisymm (not_lt.mp h) (mul_nonneg (hrv_nn y) hqy.le))).resolve_right hqy.ne'
            simp [h0]
        rw [← hx_t, ← hy_t]
        congr 1 <;> (by_cases h : _ <;> simp [h])
      have hout_ρ : applyDensity (cqChannel τ) (mkDiag (fun i => rv i * q i) (fun i => mul_nonneg (hrv_nn i) (hq0 i)) hqr) =
          applyDensity (cqBinaryRestriction τ x y) ρ2 := by
        refine densityMatrix_ext ?_
        change (cqChannel τ).applyMat _ = (cqBinaryRestriction τ x y).applyMat ρ2.mat
        rw [cqChannel_applyMat, cqBinaryRestriction, cqChannel_applyMat, Fin.sum_univ_two]
        rw [← Finset.sum_subset (Finset.subset_univ {x, y}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [mkDiag, diagProbMat, hqo i hi.1 hi.2]), Finset.sum_pair hxy]
        simp [mkDiag, ρ2, diagProbMat]
      have hout_σ : applyDensity (cqChannel τ) (mkDiag q hq0 hq1) =
          applyDensity (cqBinaryRestriction τ x y) σ2 := by
        refine densityMatrix_ext ?_
        change (cqChannel τ).applyMat _ = (cqBinaryRestriction τ x y).applyMat σ2.mat
        rw [cqChannel_applyMat, cqBinaryRestriction, cqChannel_applyMat, Fin.sum_univ_two]
        rw [← Finset.sum_subset (Finset.subset_univ {x, y}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [mkDiag, diagProbMat, hqo i hi.1 hi.2]), Finset.sum_pair hxy]
        simp [mkDiag, σ2, diagProbMat]
      have hfq_eq : f q = (umegakiRelEntropy.D (applyDensity (cqBinaryRestriction τ x y) ρ2)
          (applyDensity (cqBinaryRestriction τ x y) σ2)).toReal := by
        dsimp only [f]; rw [dif_pos ⟨hq0, hq1, hqr⟩, hout_ρ, hout_σ]
      rw [hfq_eq]
      have hden2 : (umegakiRelEntropy.D ρ2 σ2).toReal = ∑ i : Fin d₁, q i * (rv i * Real.log (rv i)) := by
        rw [hD2, ENNReal.toReal_ofReal hgq_pos.le]
      have hle_xy : (umegakiRelEntropy.D (applyDensity (cqBinaryRestriction τ x y) ρ2)
            (applyDensity (cqBinaryRestriction τ x y) σ2)).toReal /
            (∑ i : Fin d₁, q i * (rv i * Real.log (rv i))) ≤
          etaD umegakiRelEntropy (cqBinaryRestriction τ x y) := by
        rw [← hden2]
        exact le_csSup (etaD_bddAbove umegakiRelEntropy (cqBinaryRestriction τ x y))
          ⟨ρ2, σ2, by rw [hD2]; exact ENNReal.ofReal_pos.mpr hgq_pos,
            by rw [hD2]; exact ENNReal.ofReal_lt_top, rfl⟩
      exact le_trans hle_xy (le_csSup hS_bdd ⟨x, y, hxy, rfl⟩)
  exact le_antisymm hle hge

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
