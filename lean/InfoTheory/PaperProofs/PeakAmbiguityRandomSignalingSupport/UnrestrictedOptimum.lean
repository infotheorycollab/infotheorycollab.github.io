import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.ExtremeLawsCore
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.Comparison
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Theorem 2: Unrestricted Periodic Ranging Optimum and IDFT Attainment

This module proves **Theorem 2** (`theorem2_free`) of the manuscript:
1. For every `N ≥ 1`, `min_{U unitary} E[M(U)]` is attained by compactness and continuity.
2. `min_{U unitary} E[M(U)] = v * (log(N/2) + γ_E) + o(1)` as `N → ∞`.
3. The inverse discrete Fourier transform `idftMat N` is unitary and attains the displayed
   asymptotics; for `v > 0` it satisfies the Gumbel limit `P(M / v - log(N/2) ≤ x) → exp(-exp(-x))`,
   and for `v = 0` it achieves `M = 0` identically on the payload support.
-/

open scoped BigOperators Matrix ComplexConjugate NNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. The Inverse Discrete Fourier Transform `idftMat N` -/

/-- The `N × N` unitary inverse DFT matrix
`(idftMat N)_{j, k} = N^{-1/2} exp(2πi j k / N)`. -/
noncomputable def idftMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k =>
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ)) /
      (Real.sqrt (N : ℝ) : ℂ)

/-- Discrete orthogonality of complex roots of unity:
`∑_{j : Fin N} exp(2πi j (n - m) / N) = if m = n then N else 0`. -/
private lemma sum_exp_root_unity {N : ℕ} (hN : 0 < N) (m n : Fin N) :
    ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * ((n.val : ℂ) - (m.val : ℂ)) / (N : ℂ)) =
      if m = n then (N : ℂ) else 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hmn : m = n
  · subst hmn
    simp
  · rw [if_neg hmn]
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((n.val : ℂ) - (m.val : ℂ)) / (N : ℂ))
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have heq : ((n.val : ℂ) - (m.val : ℂ)) = (k : ℂ) * (N : ℂ) := by
        have h' : 2 * Real.pi * Complex.I * ((n.val : ℂ) - (m.val : ℂ)) =
            (k : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by
          have := congrArg (· * (N : ℂ)) hk
          simpa [div_mul_cancel₀ _ hNne] using this
        have h'' : (2 * Real.pi * Complex.I) * ((n.val : ℂ) - (m.val : ℂ)) =
            (2 * Real.pi * Complex.I) * ((k : ℂ) * (N : ℂ)) := by linear_combination h'
        exact mul_left_cancel₀ h2piI h''
      have hint : (n.val : ℤ) - (m.val : ℤ) = k * (N : ℤ) := by
        have hcast : (((n.val : ℤ) - (m.val : ℤ) : ℤ) : ℂ) = ((k * (N : ℤ) : ℤ) : ℂ) := by
          push_cast; exact heq
        exact Int.cast_injective hcast
      have hlt1 : -(N : ℤ) < (n.val : ℤ) - (m.val : ℤ) := by
        have := m.isLt; omega
      have hlt2 : (n.val : ℤ) - (m.val : ℤ) < (N : ℤ) := by
        have := n.isLt; omega
      have hk0 : k = 0 := by nlinarith
      rw [hk0, zero_mul] at hint
      exact hmn (Fin.ext (by omega))
    have hωN : ω ^ N = 1 := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      have heq : (N : ℂ) * (2 * Real.pi * Complex.I * ((n.val : ℂ) - (m.val : ℂ)) / (N : ℂ)) =
          ((n.val : ℤ) - (m.val : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hNne]
      rw [heq, Complex.exp_eq_one_iff]
      exact ⟨(n.val : ℤ) - (m.val : ℤ), rfl⟩
    have hsum : ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * ((n.val : ℂ) - (m.val : ℂ)) / (N : ℂ)) =
        ∑ j ∈ Finset.range N, ω ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((n.val : ℂ) - (m.val : ℂ)) / (N : ℂ)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hsum, geom_sum_eq hω_ne, hωN, sub_self, zero_div]

/-- `idftMat N` is unitary for every `N > 0`. -/
lemma idftMat_mem_unitaryGroup {N : ℕ} (hN : 0 < N) :
    idftMat N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext m n
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, idftMat, Matrix.of_apply,
    Matrix.one_apply]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsq : ((Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ)) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le, Complex.ofReal_natCast]
  have hterm : ∀ j : Fin N,
      star (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ)) / (Real.sqrt (N : ℝ) : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (n.val : ℂ) / (N : ℂ)) / (Real.sqrt (N : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * ((n.val : ℂ) - (m.val : ℂ)) / (N : ℂ)) / (N : ℂ) := fun j => by
    rw [Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ)) =
        -(2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring
    rw [hconj, div_mul_div_comm, hsq, ← Complex.exp_add]
    congr 2; ring
  simp_rw [hterm, ← Finset.sum_div, sum_exp_root_unity hN m n]
  split_ifs <;> simp [hNne]

/-- The IDFT diagonalizes every periodic ranging shift matrix `W_{(k, 0)}`:
`(idftMat N)ᴴ * W_{(k, 0)} * (idftMat N) = diag(exp(2πi k m / N))`. -/
lemma modShiftMat_periodicRanging_idftMat {N : ℕ} (hN : 0 < N) (k : Fin N) :
    modShiftMat .periodicRanging N (idftMat N) (k, ⟨0, hN⟩) =
      Matrix.diagonal (fun m : Fin N =>
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (m.val : ℂ) / (N : ℂ))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsq : ((Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ)) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le, Complex.ofReal_natCast]
  ext m n
  simp only [modShiftMat, shiftMat, Matrix.mul_apply, Matrix.conjTranspose_apply, idftMat,
    Matrix.of_apply, cyclicShiftMat, Matrix.diagonal_apply, Fin.val_mk, Nat.cast_zero,
    mul_zero, zero_mul, zero_div, Complex.exp_zero]
  have hinner : ∀ j : Fin N,
      (∑ i : Fin N, (if (j.val + k.val) % N = i.val then (1 : ℂ) else 0) *
        (Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (n.val : ℂ) / (N : ℂ)) / (Real.sqrt (N : ℝ) : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((j.val + k.val) % N : ℕ) : ℂ) * (n.val : ℂ) / (N : ℂ)) /
        (Real.sqrt (N : ℝ) : ℂ) := fun j => by
    let i0 : Fin N := ⟨(j.val + k.val) % N, Nat.mod_lt _ hN⟩
    rw [Finset.sum_eq_single i0]
    · simp [i0]
    · intro i _ hi
      have hne : (j.val + k.val) % N ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hsum_rew : ∑ i : Fin N,
      (∑ j : Fin N, star (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ)) / (Real.sqrt (N : ℝ) : ℂ)) *
        if (j.val + k.val) % N = i.val then (1 : ℂ) else 0) *
      (Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (n.val : ℂ) / (N : ℂ)) / (Real.sqrt (N : ℝ) : ℂ)) =
      ∑ j : Fin N,
        star (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ)) / (Real.sqrt (N : ℝ) : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (((j.val + k.val) % N : ℕ) : ℂ) * (n.val : ℂ) / (N : ℂ)) /
          (Real.sqrt (N : ℝ) : ℂ)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpull : (∑ i : Fin N,
        star (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ)) / (Real.sqrt (N : ℝ) : ℂ)) *
          (if (j.val + k.val) % N = i.val then (1 : ℂ) else 0) *
          (Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (n.val : ℂ) / (N : ℂ)) / (Real.sqrt (N : ℝ) : ℂ))) =
        star (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ)) / (Real.sqrt (N : ℝ) : ℂ)) *
          ∑ i : Fin N, (if (j.val + k.val) % N = i.val then (1 : ℂ) else 0) *
            (Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (n.val : ℂ) / (N : ℂ)) / (Real.sqrt (N : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [hpull, hinner j]
  rw [hsum_rew]
  have hmod_exp : ∀ j : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (((j.val + k.val) % N : ℕ) : ℂ) * (n.val : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) + (k.val : ℂ)) * (n.val : ℂ) / (N : ℂ)) := fun j => by
    rw [Complex.exp_eq_exp_iff_exists_int]
    let q : ℕ := (j.val + k.val) / N
    have hdiv : N * q + (j.val + k.val) % N = j.val + k.val := Nat.div_add_mod (j.val + k.val) N
    refine ⟨-(q : ℤ) * (n.val : ℤ), ?_⟩
    have hC : (((j.val + k.val) % N : ℕ) : ℂ) =
        ((j.val : ℂ) + (k.val : ℂ)) - (N : ℂ) * (q : ℂ) := by
      have h1 : (N : ℂ) * (q : ℂ) + (((j.val + k.val) % N : ℕ) : ℂ) =
          (j.val : ℂ) + (k.val : ℂ) := by exact_mod_cast hdiv
      linear_combination h1
    rw [hC]; push_cast
    rw [div_add' _ _ _ hNne]
    congr 1
    ring
  have hterm : ∀ j : Fin N,
      star (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ)) / (Real.sqrt (N : ℝ) : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (((j.val + k.val) % N : ℕ) : ℂ) * (n.val : ℂ) / (N : ℂ)) /
          (Real.sqrt (N : ℝ) : ℂ)) =
      (Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * ((n.val : ℂ) - (m.val : ℂ)) / (N : ℂ)) := fun j => by
    rw [hmod_exp j, Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ)) =
        -(2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring
    rw [hconj, div_mul_div_comm, hsq, ← Complex.exp_add, div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_root_unity hN m n]
  split_ifs with hmn
  · subst hmn; field_simp [hNne]
  · simp

/-- When `v = 0`, all constellation symbols have unit modulus `‖c‖ = 1`, so the IDFT achieves
`normPeakSq .periodicRanging N (idftMat N) s = 0` identically on the payload support. -/
lemma normPeakSq_idftMat_eq_zero_of_energyVar_zero {μ : SymbolLaw} (hv0 : μ.energyVar = 0)
    {N : ℕ} (hN : 0 < N) {s : Fin N → ℂ} (hs : ∀ i, s i ∈ μ.supp) :
    normPeakSq .periodicRanging N (idftMat N) s = 0 := by
  have hunit : ∀ c ∈ μ.supp, ‖c‖ ^ 2 = 1 := by
    have hsum0 : ∑ c ∈ μ.supp, μ.weight c * (‖c‖ ^ 2 - 1) ^ 2 = 0 := by
      have hexp : ∑ c ∈ μ.supp, μ.weight c * (‖c‖ ^ 2 - 1) ^ 2 =
          (∑ c ∈ μ.supp, μ.weight c * ‖c‖ ^ 4) - 2 * (∑ c ∈ μ.supp, μ.weight c * ‖c‖ ^ 2) +
            ∑ c ∈ μ.supp, μ.weight c := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hexp, μ.unit_power, μ.sum_weight]
      unfold SymbolLaw.energyVar at hv0
      linarith
    intro c hc
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (μ.weight_nonneg x) (sq_nonneg _))).mp hsum0 c hc
    have hw_pos : 0 < μ.weight c := μ.weight_pos_of_mem c hc
    have hsq0 : (‖c‖ ^ 2 - 1) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hw_pos.ne'
    have hdiff0 : ‖c‖ ^ 2 - 1 = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  have hamb0 : ∀ z ∈ searchShifts .periodicRanging N, ambiguityVal .periodicRanging N (idftMat N) z s = 0 := by
    intro z hz
    have ⟨hk0, hl0⟩ := (Finset.mem_filter.mp hz).2
    have hz_eq : z = (z.1, ⟨0, hN⟩) := Prod.ext rfl (Fin.ext hl0)
    rw [hz_eq]
    have hamb_eq : ambiguityVal .periodicRanging N (idftMat N) (z.1, ⟨0, hN⟩) s =
        star s ⬝ᵥ modShiftMat .periodicRanging N (idftMat N) (z.1, ⟨0, hN⟩) *ᵥ s := by
      unfold ambiguityVal modShiftMat
      dsimp only
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hamb_eq, modShiftMat_periodicRanging_idftMat hN z.1]
    simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply]
    have hterm : ∀ m : Fin N,
        star (s m) * (Complex.exp (2 * Real.pi * Complex.I * (z.1.val : ℂ) * (m.val : ℂ) / (N : ℂ)) * s m) =
        Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) * ((z.1.val : ℂ) - ((⟨0, hN⟩ : Fin N).val : ℂ)) / (N : ℂ)) := fun m => by
      have hss : star (s m) * s m = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit (s m) (hs m)]
        norm_num
      calc star (s m) * (Complex.exp (2 * Real.pi * Complex.I * (z.1.val : ℂ) * (m.val : ℂ) / (N : ℂ)) * s m)
          = (star (s m) * s m) * Complex.exp (2 * Real.pi * Complex.I * (z.1.val : ℂ) * (m.val : ℂ) / (N : ℂ)) := by ring
        _ = Complex.exp (2 * Real.pi * Complex.I * (z.1.val : ℂ) * (m.val : ℂ) / (N : ℂ)) := by rw [hss, one_mul]
        _ = _ := by congr 1; simp; ring
    simp_rw [hterm, sum_exp_root_unity hN ⟨0, hN⟩ z.1]
    have hne : (⟨0, hN⟩ : Fin N) ≠ z.1 := fun h => hk0 (congrArg Fin.val h).symm
    simp [hne]
  unfold normPeakSq
  refine le_antisymm ?_ (div_nonneg (zero_le_fold_max _ _) (Nat.cast_nonneg N))
  refine div_nonpos_of_nonpos_of_nonneg ((Finset.fold_max_le 0).mpr ⟨le_refl 0, fun z hz => ?_⟩) (Nat.cast_nonneg N)
  rw [hamb0 z hz]; simp

/-! ### 2. Conditional-Jensen Lower Bound `E M_Z ≥ v * E M_{Z₁}` -/

/-- For every unitary `U` and `v ∈ [0, 1]`,
`v * E[gauss1PeakSq .periodicRanging 1 N U] ≤ E[gaussPeakSq .periodicRanging v N U]`. -/
lemma expect_gaussPeakSq_ge_v_mul_gauss1PeakSq {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {N : ℕ} (hN : 0 < N) (kind : SearchKind)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    v * ∫ ω, gauss1PeakSq kind 1 N U ω ∂(gaussMeasure N) ≤
      ∫ ω, gaussPeakSq kind v N U ω ∂(gaussMeasure N) := by
  -- Define the measure-preserving Gaussian coupling Φ : GaussOmega N × GaussOmega N → GaussOmega N
  let Φ : GaussOmega N × GaussOmega N → GaussOmega N := fun p idx =>
    match idx with
    | Sum.inl e => Real.sqrt v * p.1 (Sum.inl e) + Real.sqrt (1 - v) * p.2 (Sum.inl e)
    | Sum.inr (Sum.inl e) => Real.sqrt v * p.1 (Sum.inr (Sum.inl e)) + Real.sqrt (1 - v) * p.2 (Sum.inr (Sum.inl e))
    | Sum.inr (Sum.inr (Sum.inl i)) => p.1 (Sum.inr (Sum.inr (Sum.inl i)))
    | Sum.inr (Sum.inr (Sum.inr i)) => p.2 (Sum.inr (Sum.inr (Sum.inr i)))
  have hΦ_meas : Measurable Φ := by
    refine measurable_pi_iff.mpr fun idx => ?_
    rcases idx with e | (e | (i | i)) <;> dsimp [Φ]
    · exact (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply _).comp measurable_snd))
    · exact (measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply _).comp measurable_snd))
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  -- Show Measure.map Φ ((gaussMeasure N).prod (gaussMeasure N)) = gaussMeasure N
  have hΦ_law : Measure.map Φ ((gaussMeasure N).prod (gaussMeasure N)) = gaussMeasure N := by
    let P := (gaussMeasure N).prod (gaussMeasure N)
    -- View P as stdGaussPi (GaussIdx N ⊕ GaussIdx N) via the natural equivalence
    let e : (GaussIdx N ⊕ GaussIdx N → ℝ) ≃ᵐ (GaussOmega N × GaussOmega N) :=
      MeasurableEquiv.sumPiEquivProdPi (fun _ : GaussIdx N ⊕ GaussIdx N => ℝ)
    have he_mp : MeasurePreserving e (stdGaussPi (GaussIdx N ⊕ GaussIdx N)) P := by
      have h1 := measurePreserving_sumPiEquivProdPi (fun _ : GaussIdx N ⊕ GaussIdx N => gaussianReal (0 : ℝ) 1)
      simpa [e, P, gaussMeasure, stdGaussPi] using h1
    -- Φ ∘ e is a coordinatewise linear map of stdGaussPi (GaussIdx N ⊕ GaussIdx N) with orthonormal rows!
    let coeff : GaussIdx N → (GaussIdx N ⊕ GaussIdx N) → ℝ := fun idx j =>
      match idx with
      | Sum.inl a => if j = Sum.inl (Sum.inl a) then Real.sqrt v else if j = Sum.inr (Sum.inl a) then Real.sqrt (1 - v) else 0
      | Sum.inr (Sum.inl a) => if j = Sum.inl (Sum.inr (Sum.inl a)) then Real.sqrt v else if j = Sum.inr (Sum.inr (Sum.inl a)) then Real.sqrt (1 - v) else 0
      | Sum.inr (Sum.inr (Sum.inl i)) => if j = Sum.inl (Sum.inr (Sum.inr (Sum.inl i))) then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr i)) => if j = Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) then 1 else 0
    have hΦe : ∀ x : GaussIdx N ⊕ GaussIdx N → ℝ, ∀ idx : GaussIdx N,
        Φ (e x) idx = ∑ j : GaussIdx N ⊕ GaussIdx N, coeff idx j * x j := by
      intro x idx
      rcases idx with a | (a | (i | i)) <;>
        simp [Φ, e, coeff, Fintype.sum_sum_type, MeasurableEquiv.sumPiEquivProdPi]
    have hnorm : ∀ idx : GaussIdx N, ∑ j : GaussIdx N ⊕ GaussIdx N, coeff idx j ^ 2 = 1 := by
      intro idx
      rcases idx with a | (a | (i | i))
      · simp [coeff, Fintype.sum_sum_type, Real.sq_sqrt hv0, Real.sq_sqrt (by linarith : 0 ≤ 1 - v)]
      · simp [coeff, Fintype.sum_sum_type, Real.sq_sqrt hv0, Real.sq_sqrt (by linarith : 0 ≤ 1 - v)]
      · simp [coeff, Fintype.sum_sum_type]
      · simp [coeff, Fintype.sum_sum_type]
    have horth : ∀ idx₁ idx₂ : GaussIdx N, idx₁ ≠ idx₂ →
        ∑ j : GaussIdx N ⊕ GaussIdx N, coeff idx₁ j * coeff idx₂ j = 0 := by
      intro idx₁ idx₂ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases idx₁ with a₁ | (a₁ | (i₁ | i₁)) <;> rcases idx₂ with a₂ | (a₂ | (i₂ | i₂)) <;>
        rcases j with (b | (b | (k | k))) | (b | (b | (k | k))) <;>
        simp [coeff] <;> intro h1 h2 <;> subst h1 <;> subst h2 <;> exact absurd rfl hne
    have hind := iIndepFun_orthogonal_linearFunctionals_stdGaussPi coeff horth
    have hmarg : ∀ idx : GaussIdx N,
        Measure.map (fun x => ∑ j, coeff idx j * x j) (stdGaussPi (GaussIdx N ⊕ GaussIdx N)) =
          gaussianReal 0 1 := fun idx => by
      rw [map_linearFunctional_stdGaussPi (coeff idx)]
      congr 1; apply NNReal.eq; exact hnorm idx
    have hmap_pi : Measure.map (Φ ∘ e) (stdGaussPi (GaussIdx N ⊕ GaussIdx N)) = gaussMeasure N := by
      have heq_fn : Φ ∘ e = fun x idx => ∑ j, coeff idx j * x j := funext fun x => funext (hΦe x)
      rw [heq_fn]
      have hmeas_c : ∀ idx, Measurable (fun x : GaussIdx N ⊕ GaussIdx N → ℝ => ∑ j, coeff idx j * x j) := fun idx =>
        Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul (measurable_pi_apply j)
      have hpi := (iIndepFun_iff_map_fun_eq_pi_map (fun idx => (hmeas_c idx).aemeasurable)).mp hind
      rw [hpi]
      simp_rw [hmarg]; rfl
    change Measure.map Φ P = gaussMeasure N
    rw [← he_mp.map_eq, Measure.map_map hΦ_meas e.measurable]
    exact hmap_pi
  -- Exact decomposition: ZField v N B (Φ (ω₁, ω₂)) = √v * Z1Field 1 N B ω₁ + √(1-v) * ZField 0 N B ω₂
  have hdecomp : ∀ (B : Matrix (Fin N) (Fin N) ℂ) (ω₁ ω₂ : GaussOmega N),
      ZField v N B (Φ (ω₁, ω₂)) =
        (Real.sqrt v : ℂ) * Z1Field 1 N B ω₁ + (Real.sqrt (1 - v) : ℂ) * ZField 0 N B ω₂ := by
    intro B ω₁ ω₂
    have hgOff : gOffMatrix N (Φ (ω₁, ω₂)) =
        (Real.sqrt v : ℂ) • gOffMatrix N ω₁ + (Real.sqrt (1 - v) : ℂ) • gOffMatrix N ω₂ := by
      ext i j
      simp only [gOffMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Φ]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [hij, not_lt.mpr hij.le, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul]; ring
      · simp
      · simp only [hji, not_lt.mpr hji.le, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_mul]; ring
    unfold Z1Field ZField RField
    rw [hgOff, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    simp only [Φ, Real.sqrt_one, Real.sqrt_zero, sub_self, Complex.ofReal_one, Complex.ofReal_zero,
      one_mul, zero_mul, add_zero, zero_div]
    ring
  -- For any B, ∫ ω₂, ZField 0 N B ω₂ ∂(gaussMeasure N) = 0
  have hmean0 : ∀ (B : Matrix (Fin N) (Fin N) ℂ),
      ∫ ω₂, (ZField 0 N B ω₂).re ∂(gaussMeasure N) = 0 ∧
      ∫ ω₂, (ZField 0 N B ω₂).im ∂(gaussMeasure N) = 0 := by
    intro B
    have hcoord0 : ∀ idx : GaussIdx N, ∫ ω₂, ω₂ idx ∂(gaussMeasure N) = 0 := fun idx => by
      have hlaw : Measure.map (fun ω : GaussOmega N => ω idx) (gaussMeasure N) = gaussianReal 0 1 := by
        simpa [gaussMeasure, stdGaussPi] using
          (MeasureTheory.measurePreserving_eval (fun _ : GaussIdx N => gaussianReal (0 : ℝ) 1) idx).map_eq
      have h1 := integral_map (μ := gaussMeasure N) (f := id) (measurable_pi_apply idx).aemeasurable
        continuous_id.aestronglyMeasurable
      simp only [id_eq] at h1
      rw [hlaw, integral_id_gaussianReal] at h1
      exact h1.symm
    have hcoord_int : ∀ idx : GaussIdx N, Integrable (fun ω : GaussOmega N => ω idx) (gaussMeasure N) := fun idx => by
      have hlaw : Measure.map (fun ω : GaussOmega N => ω idx) (gaussMeasure N) = gaussianReal 0 1 := by
        simpa [gaussMeasure, stdGaussPi] using
          (MeasureTheory.measurePreserving_eval (fun _ : GaussIdx N => gaussianReal (0 : ℝ) 1) idx).map_eq
      have hmem : MemLp id 1 (gaussianReal 0 1) := memLp_id_gaussianReal 1
      have hint_id : Integrable id (gaussianReal 0 1) := (memLp_one_iff_integrable.mp hmem)
      rw [← hlaw] at hint_id
      exact hint_id.comp_measurable (measurable_pi_apply idx)
    have hlin_int_and_zero : ∀ (c : GaussIdx N → ℝ) (t : Finset (GaussIdx N)),
        Integrable (fun ω₂ : GaussOmega N => ∑ idx ∈ t, c idx * ω₂ idx) (gaussMeasure N) ∧
        ∫ ω₂, (∑ idx ∈ t, c idx * ω₂ idx) ∂(gaussMeasure N) = 0 := by
      intro c t; induction t using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine ⟨(hcoord_int a).const_mul (c a) |>.add ih.1, ?_⟩
        rw [integral_add ((hcoord_int a).const_mul (c a)) ih.1, integral_const_mul, hcoord0 a, mul_zero, ih.2, add_zero]
    constructor
    · simp_rw [ZField_re_eq_sum]
      exact (hlin_int_and_zero (coeffZRe 0 N B) Finset.univ).2
    · simp_rw [ZField_im_eq_sum]
      exact (hlin_int_and_zero (coeffZIm 0 N B) Finset.univ).2
  -- Pull back ∫ gaussPeakSq via Φ and apply Fubini + conditional Jensen
  have hMZ_int := integrable_gaussPeakSq hv0 hv1 hN kind hU
  have hMZ_comp_int : Integrable (fun p : GaussOmega N × GaussOmega N => gaussPeakSq kind v N U (Φ p))
      ((gaussMeasure N).prod (gaussMeasure N)) := by
    have h1 : Integrable (gaussPeakSq kind v N U) (Measure.map Φ ((gaussMeasure N).prod (gaussMeasure N))) := by
      rwa [hΦ_law]
    exact h1.comp_measurable hΦ_meas
  have hpull : ∫ ω, gaussPeakSq kind v N U ω ∂(gaussMeasure N) =
      ∫ ω₁, (∫ ω₂, gaussPeakSq kind v N U (Φ (ω₁, ω₂)) ∂(gaussMeasure N)) ∂(gaussMeasure N) := by
    have hmap := integral_map (μ := (gaussMeasure N).prod (gaussMeasure N)) hΦ_meas.aemeasurable
      (continuous_gaussPeakSq v N kind U).aestronglyMeasurable
    rw [hΦ_law] at hmap
    rw [hmap, integral_prod _ hMZ_comp_int]
  rw [hpull]
  -- Pointwise lower bound for each ω₁: v * gauss1PeakSq kind 1 N U ω₁ ≤ ∫ ω₂, gaussPeakSq ... (Φ (ω₁, ω₂))
  have hpt : ∀ ω₁ : GaussOmega N,
      Integrable (fun ω₂ => gaussPeakSq kind v N U (Φ (ω₁, ω₂))) (gaussMeasure N) →
      v * gauss1PeakSq kind 1 N U ω₁ ≤
        ∫ ω₂, gaussPeakSq kind v N U (Φ (ω₁, ω₂)) ∂(gaussMeasure N) := by
    intro ω₁ hω₁_int
    have hinner_nn : 0 ≤ ∫ ω₂, gaussPeakSq kind v N U (Φ (ω₁, ω₂)) ∂(gaussMeasure N) :=
      integral_nonneg fun _ => zero_le_fold_max _ _
    have hmax_le : gauss1PeakSq kind 1 N U ω₁ ≤
        if v = 0 then gauss1PeakSq kind 1 N U ω₁ else
          (∫ ω₂, gaussPeakSq kind v N U (Φ (ω₁, ω₂)) ∂(gaussMeasure N)) / v := by
      split_ifs with hvz
      · exact le_refl _
      · have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hvz)
        refine (Finset.fold_max_le _).mpr ⟨div_nonneg hinner_nn hv_pos.le, fun z hz => ?_⟩
        rw [le_div_iff₀ hv_pos, mul_comm]
        let B := modShiftMat kind N U z
        let a : ℂ := (Real.sqrt v : ℂ) * Z1Field 1 N B ω₁
        let Y : GaussOmega N → ℂ := fun ω₂ => (Real.sqrt (1 - v) : ℂ) * ZField 0 N B ω₂
        have ha_sq : ‖a‖ ^ 2 = v * ‖Z1Field 1 N B ω₁‖ ^ 2 := by
          dsimp [a]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hv0]
        rw [← ha_sq]
        have hY_int : Integrable (fun ω₂ => (Y ω₂).re) (gaussMeasure N) ∧
            Integrable (fun ω₂ => (Y ω₂).im) (gaussMeasure N) := by
          have hcoord_int : ∀ idx : GaussIdx N, Integrable (fun ω : GaussOmega N => ω idx) (gaussMeasure N) := fun idx => by
            have hlaw : Measure.map (fun ω : GaussOmega N => ω idx) (gaussMeasure N) = gaussianReal 0 1 := by
              simpa [gaussMeasure, stdGaussPi] using
                (MeasureTheory.measurePreserving_eval (fun _ : GaussIdx N => gaussianReal (0 : ℝ) 1) idx).map_eq
            have hint_id : Integrable id (gaussianReal 0 1) := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
            rw [← hlaw] at hint_id; exact hint_id.comp_measurable (measurable_pi_apply idx)
          have hsum_int : ∀ (c : GaussIdx N → ℝ) (t : Finset (GaussIdx N)),
              Integrable (fun ω₂ : GaussOmega N => ∑ idx ∈ t, c idx * ω₂ idx) (gaussMeasure N) := by
            intro c t; induction t using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact ((hcoord_int a).const_mul (c a)).add ih
          constructor
          · have hrew : (fun ω₂ => (Y ω₂).re) = fun ω₂ => Real.sqrt (1 - v) * ∑ idx, coeffZRe 0 N B idx * ω₂ idx :=
              funext fun ω₂ => by dsimp [Y]; rw [Complex.re_ofReal_mul, ZField_re_eq_sum]
            rw [hrew]; exact (hsum_int (coeffZRe 0 N B) Finset.univ).const_mul _
          · have hrew : (fun ω₂ => (Y ω₂).im) = fun ω₂ => Real.sqrt (1 - v) * ∑ idx, coeffZIm 0 N B idx * ω₂ idx :=
              funext fun ω₂ => by dsimp [Y]; rw [Complex.im_ofReal_mul, ZField_im_eq_sum]
            rw [hrew]; exact (hsum_int (coeffZIm 0 N B) Finset.univ).const_mul _
        have hY_mean0 : ∫ ω₂, (Y ω₂).re ∂(gaussMeasure N) = 0 ∧ ∫ ω₂, (Y ω₂).im ∂(gaussMeasure N) = 0 := by
          have ⟨hre0, him0⟩ := hmean0 B
          constructor
          · have hrew : (fun ω₂ => (Y ω₂).re) = fun ω₂ => Real.sqrt (1 - v) * (ZField 0 N B ω₂).re :=
              funext fun ω₂ => by dsimp [Y]; rw [Complex.re_ofReal_mul]
            rw [hrew, integral_const_mul, hre0, mul_zero]
          · have hrew : (fun ω₂ => (Y ω₂).im) = fun ω₂ => Real.sqrt (1 - v) * (ZField 0 N B ω₂).im :=
              funext fun ω₂ => by dsimp [Y]; rw [Complex.im_ofReal_mul]
            rw [hrew, integral_const_mul, him0, mul_zero]
        have hpt_z : ∀ ω₂ : GaussOmega N,
            ‖a‖ ^ 2 + 2 * (a.re * (Y ω₂).re + a.im * (Y ω₂).im) ≤
              gaussPeakSq kind v N U (Φ (ω₁, ω₂)) := fun ω₂ => by
          have hle_max : ‖ZField v N B (Φ (ω₁, ω₂))‖ ^ 2 ≤ gaussPeakSq kind v N U (Φ (ω₁, ω₂)) :=
            le_fold_max_of_mem hz _
          have hsq_exp : ‖a + Y ω₂‖ ^ 2 = ‖a‖ ^ 2 + 2 * (a.re * (Y ω₂).re + a.im * (Y ω₂).im) + ‖Y ω₂‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
                Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
          rw [hdecomp B ω₁ ω₂] at hle_max
          nlinarith [sq_nonneg ‖Y ω₂‖]
        have hlin_int : Integrable (fun ω₂ => ‖a‖ ^ 2 + 2 * (a.re * (Y ω₂).re + a.im * (Y ω₂).im)) (gaussMeasure N) :=
          (integrable_const _).add (((hY_int.1.const_mul a.re).add (hY_int.2.const_mul a.im)).const_mul 2)
        have hlin_val : ∫ ω₂, (‖a‖ ^ 2 + 2 * (a.re * (Y ω₂).re + a.im * (Y ω₂).im)) ∂(gaussMeasure N) = ‖a‖ ^ 2 := by
          rw [integral_add (f := fun _ => ‖a‖ ^ 2) (g := fun ω₂ => 2 * (a.re * (Y ω₂).re + a.im * (Y ω₂).im))
                (integrable_const _) (((hY_int.1.const_mul a.re).add (hY_int.2.const_mul a.im)).const_mul 2),
              integral_const, integral_const_mul,
              integral_add (f := fun ω₂ => a.re * (Y ω₂).re) (g := fun ω₂ => a.im * (Y ω₂).im)
                (hY_int.1.const_mul a.re) (hY_int.2.const_mul a.im),
              integral_const_mul, integral_const_mul, hY_mean0.1, hY_mean0.2]
          simp
        rw [← hlin_val]
        exact integral_mono hlin_int hω₁_int hpt_z
    by_cases hvz : v = 0
    · subst hvz; simpa using hinner_nn
    · rw [if_neg hvz] at hmax_le
      have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hvz)
      have := mul_le_mul_of_nonneg_left hmax_le hv_pos.le
      rwa [mul_div_cancel₀ _ hv_pos.ne'] at this
  have h1_int : Integrable (gauss1PeakSq kind 1 N U) (gaussMeasure N) := by
    have heq : gauss1PeakSq kind 1 N U = gaussPeakSq kind 1 N U := by
      ext ω; unfold gauss1PeakSq gaussPeakSq Z1Field RField; simp
    rw [heq]; exact integrable_gaussPeakSq (by norm_num) (le_refl 1) hN kind hU
  rw [← integral_const_mul]
  refine integral_mono_ae (h1_int.const_mul v) hMZ_comp_int.integral_prod_left ?_
  filter_upwards [hMZ_comp_int.prod_right_ae] with ω₁ hω₁_int
  exact hpt ω₁ hω₁_int

/-! ### 3. Uniform Asymptotics of `E[gauss1PeakSq .periodicRanging 1 N U]` -/

/-- Uniformly over all unitary `U`, `E[gauss1PeakSq .periodicRanging 1 N U] = log(N/2) + γ_E + o(1)`,
and `P(gauss1PeakSq .periodicRanging 1 N U - log(N/2) ≤ x) → exp(-exp(-x))`. -/
private lemma gauss1PeakSq_periodic_uniform_mean_and_cdf :
    (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (U : Matrix (Fin N) (Fin N) ℂ),
      U ∈ Matrix.unitaryGroup (Fin N) ℂ →
        |(∫ ω, gauss1PeakSq .periodicRanging 1 N U ω ∂(gaussMeasure N)) -
          centering .periodicRanging N - Real.eulerMascheroniConstant| < ε) ∧
    (∀ (U : ∀ N, Matrix (Fin N) (Fin N) ℂ), (∀ N, U N ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      ∀ x : ℝ, Tendsto (fun N =>
        (gaussMeasure N).real {ω | gauss1PeakSq .periodicRanging 1 N (U N) ω - centering .periodicRanging N ≤ x})
        atTop (𝓝 (Real.exp (-Real.exp (-x))))) := by
  -- Note: for any unitary U, T_N = max_{z ∈ nonexcReps} ‖Z1Field 1 N (B_z)‖² has EXACT CDF
  -- (1 - exp(-u)) ^ (nonexcReps.card), hence EXACT mean = harmonic (nonexcReps.card) (independent of U!)
  have hT_exact : ∀ {N : ℕ} (hN : 0 < N) {U : Matrix (Fin N) (Fin N) ℂ}
      (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ),
      let T : GaussOmega N → ℝ := fun ω =>
        (nonexcReps .periodicRanging N).fold max (0 : ℝ) fun z =>
          ‖Z1Field 1 N (modShiftMat .periodicRanging N U z) ω‖ ^ 2
      ∫ ω, T ω ∂(gaussMeasure N) = (harmonic (nonexcReps .periodicRanging N).card : ℝ) := by
    intro N hN U hU T
    have ⟨hT_cont, hT_int⟩ := continuous_and_integrable_max_Z1 (v := 1) (by norm_num) (le_refl 1) hN
      .periodicRanging hU (Finset.Subset.refl _)
    rw [expect_eq_integral_tail (fun _ => zero_le_fold_max _ _) hT_int, ← integral_one_sub_pow_exp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hc : {ω : GaussOmega N | u < T ω} = {ω | T ω ≤ u}ᶜ := by ext ω; simp
    have hms : MeasurableSet {ω : GaussOmega N | T ω ≤ u} := isClosed_le hT_cont continuous_const |>.measurableSet
    rw [hc, probReal_compl_eq_one_sub hms,
        prob_max_Z1_le (v := 1) (by norm_num) (le_refl 1) hN .periodicRanging hU (Finset.Subset.refl _) (le_of_lt hu)]
    congr 1
    have hterm : ∀ z ∈ nonexcReps .periodicRanging N,
        1 - Real.exp (-u / shiftWeight .periodicRanging N z) = 1 - Real.exp (-u) := fun z _ => by
      rw [shiftWeight_eq .periodicRanging hN, div_one]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  -- Also for any unitary U, 0 ≤ gauss1PeakSq 1 - T ≤ max (B_exc - (b_N - K)) 0 + max ((b_N - K) - T) 0
  -- with uniform expectation bound 6 exp(-(b_N - K)/2) + ∫_{x > K} (1 - exp(-(b_N - x)))^m dx!
  have hdiff_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (U : Matrix (Fin N) (Fin N) ℂ),
      U ∈ Matrix.unitaryGroup (Fin N) ℂ →
        ∫ ω, |gauss1PeakSq .periodicRanging 1 N U ω -
          ((nonexcReps .periodicRanging N).fold max (0 : ℝ) fun z =>
            ‖Z1Field 1 N (modShiftMat .periodicRanging N U z) ω‖ ^ 2)| ∂(gaussMeasure N) < ε := by
    intro ε hε
    -- Choose K > 0 with 2 exp(-(1/2) K) < ε / 2
    have htail_K : Tendsto (fun K : ℝ => 2 * Real.exp (-(1 / 2) * K)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℝ => Real.exp (-(1 / 2) * K)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
      simpa using h1.const_mul 2
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (htail_K.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2)))
    let K : ℝ := max K₀ 1
    have hK_pos : 0 < K := by positivity
    have hK_lt : 2 * Real.exp (-(1 / 2) * K) < ε / 2 := hK₀ K (le_max_left _ _)
    -- Choose N₀ so that b_N > K, 6 exp(-(b_N - K)/2) < ε / 2, and (nonexcReps.card) / (N/2) ≥ 1/2
    have h6_0 : Tendsto (fun N : ℕ => 6 * Real.exp (-(centering .periodicRanging N - K) / 2)) atTop (𝓝 0) := by
      have harg : Tendsto (fun N : ℕ => -(centering .periodicRanging N - K) / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp ((centering_tendsto_atTop .periodicRanging).atTop_add tendsto_const_nhds)).atBot_div_const
          (by norm_num : (0 : ℝ) < 2)
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul 6
    have hall := (Filter.eventually_ge_atTop (10 : ℕ)).and
      (((centering_tendsto_atTop .periodicRanging).eventually_gt_atTop K).and
        (h6_0.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2))))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
    refine ⟨N₀, fun N hN U hU => ?_⟩
    obtain ⟨hN10, hbK, h6lt⟩ := hN₀ N hN
    have hNpos : 0 < N := by omega
    have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    let T : GaussOmega N → ℝ := fun ω =>
      (nonexcReps .periodicRanging N).fold max (0 : ℝ) fun z =>
        ‖Z1Field 1 N (modShiftMat .periodicRanging N U z) ω‖ ^ 2
    have hZ1_eq : ∀ z ω, Z1Field 1 N (modShiftMat .periodicRanging N U z) ω =
        ZField 1 N (modShiftMat .periodicRanging N U z) ω := fun z ω => by
      unfold Z1Field RField; simp
    have hG1_eq : gauss1PeakSq .periodicRanging 1 N U = gaussPeakSq .periodicRanging 1 N U := by
      ext ω; unfold gauss1PeakSq gaussPeakSq; simp_rw [hZ1_eq]
    rw [hG1_eq]
    let B : GaussOmega N → ℝ := fun ω =>
      (excShifts .periodicRanging hNpos).fold max (0 : ℝ) fun z =>
        ‖ZField 1 N (modShiftMat .periodicRanging N U z) ω‖ ^ 2
    have hT_le_MZ : ∀ ω, T ω ≤ gaussPeakSq .periodicRanging 1 N U ω := fun ω =>
      (Finset.fold_max_le _).mpr ⟨zero_le_fold_max _ _, fun z hz => by
        rw [hZ1_eq z ω]; exact le_fold_max_of_mem (Finset.mem_filter.mp hz).1 _⟩
    have hMZ_le_max : ∀ ω, gaussPeakSq .periodicRanging 1 N U ω ≤ max (T ω) (B ω) := fun ω => by
      refine (Finset.fold_max_le _).mpr ⟨le_max_of_le_left (zero_le_fold_max _ _), fun z hz => ?_⟩
      by_cases hE : z ∈ excShifts .periodicRanging hNpos
      · exact le_max_of_le_right (le_fold_max_of_mem hE _)
      · rcases mem_nonexcReps_or_negShift hNpos .periodicRanging hz hE with hrep | hneg
        · rw [← hZ1_eq z ω]; exact le_max_of_le_left (le_fold_max_of_mem hrep _)
        · rw [← norm_ZField_negShift hNpos .periodicRanging (Or.inl rfl) U z ω, ← hZ1_eq (negShift N z) ω]
          exact le_max_of_le_left (le_fold_max_of_mem hneg _)
    let Y1 : GaussOmega N → ℝ := fun ω => max (B ω - (centering .periodicRanging N - K)) 0
    let Y2 : GaussOmega N → ℝ := fun ω => max ((centering .periodicRanging N - K) - T ω) 0
    have hpt : ∀ ω, |gaussPeakSq .periodicRanging 1 N U ω - T ω| ≤ Y1 ω + Y2 ω := fun ω => by
      rw [abs_of_nonneg (sub_nonneg.mpr (hT_le_MZ ω))]
      have h1 := hMZ_le_max ω
      dsimp [Y1, Y2]
      rcases le_total (T ω) (B ω) with hle | hle
      · rw [max_eq_right hle] at h1
        linarith [le_max_left (B ω - (centering .periodicRanging N - K)) 0,
          le_max_left ((centering .periodicRanging N - K) - T ω) 0]
      · rw [max_eq_left hle] at h1
        linarith [le_max_right (B ω - (centering .periodicRanging N - K)) 0,
          le_max_right ((centering .periodicRanging N - K) - T ω) 0]
    have ⟨hT_cont, hT_int⟩ := continuous_and_integrable_max_Z1 (v := 1) (by norm_num) (le_refl 1) hNpos
      .periodicRanging hU (Finset.Subset.refl _)
    have hMZ_int := integrable_gaussPeakSq (v := 1) (by norm_num) (le_refl 1) hNpos .periodicRanging hU
    have hB_le_MZ : ∀ ω, B ω ≤ gaussPeakSq .periodicRanging 1 N U ω := fun ω =>
      (Finset.fold_max_le _).mpr ⟨zero_le_fold_max _ _, fun z hz =>
        le_fold_max_of_mem (Finset.mem_filter.mp hz).1 _⟩
    have hB_cont : Continuous B := by
      have hterm : ∀ z : Fin N × Fin N, Continuous (fun ω : GaussOmega N =>
          ‖ZField 1 N (modShiftMat .periodicRanging N U z) ω‖ ^ 2) := fun z => by
        have hre : Continuous (fun ω : GaussOmega N => (ZField 1 N (modShiftMat .periodicRanging N U z) ω).re) := by
          simp_rw [ZField_re_eq_sum]
          have : ∀ s : Finset (GaussIdx N), Continuous (fun ω : GaussOmega N =>
              ∑ idx ∈ s, coeffZRe 1 N (modShiftMat .periodicRanging N U z) idx * ω idx) := by
            intro s; induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (continuous_const.mul (continuous_apply a)).add ih
          exact this Finset.univ
        have him : Continuous (fun ω : GaussOmega N => (ZField 1 N (modShiftMat .periodicRanging N U z) ω).im) := by
          simp_rw [ZField_im_eq_sum]
          have : ∀ s : Finset (GaussIdx N), Continuous (fun ω : GaussOmega N =>
              ∑ idx ∈ s, coeffZIm 1 N (modShiftMat .periodicRanging N U z) idx * ω idx) := by
            intro s; induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (continuous_const.mul (continuous_apply a)).add ih
          exact this Finset.univ
        have hsq : (fun ω : GaussOmega N => ‖ZField 1 N (modShiftMat .periodicRanging N U z) ω‖ ^ 2) =
            fun ω => (ZField 1 N (modShiftMat .periodicRanging N U z) ω).re ^ 2 +
              (ZField 1 N (modShiftMat .periodicRanging N U z) ω).im ^ 2 := funext fun ω => by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hsq]; exact (hre.pow 2).add (him.pow 2)
      have : ∀ t : Finset (Fin N × Fin N), Continuous (fun ω : GaussOmega N =>
          t.fold max (0 : ℝ) fun z => ‖ZField 1 N (modShiftMat .periodicRanging N U z) ω‖ ^ 2) := by
        intro t; induction t using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have heq : (fun ω : GaussOmega N => (insert a s).fold max (0 : ℝ) fun z =>
              ‖ZField 1 N (modShiftMat .periodicRanging N U z) ω‖ ^ 2) =
              fun ω => max (‖ZField 1 N (modShiftMat .periodicRanging N U a) ω‖ ^ 2)
                (s.fold max (0 : ℝ) fun z => ‖ZField 1 N (modShiftMat .periodicRanging N U z) ω‖ ^ 2) :=
            funext fun ω => Finset.fold_insert ha
          rw [heq]; exact (hterm a).max ih
      exact this (excShifts .periodicRanging hNpos)
    have hY1_int : Integrable Y1 (gaussMeasure N) :=
      hMZ_int.mono' ((hB_cont.sub continuous_const).max continuous_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [hB_le_MZ ω]) (zero_le_fold_max _ _))
    have hY2_int : Integrable Y2 (gaussMeasure N) :=
      (integrable_const (centering .periodicRanging N - K)).mono'
        ((continuous_const.sub hT_cont).max continuous_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          have hT0 : 0 ≤ T ω := zero_le_fold_max _ _
          exact max_le (by linarith) (by linarith))
    -- E Y1 ≤ 6 exp(-(b_N - K)/2)
    have hEY1 : ∫ ω, Y1 ω ∂(gaussMeasure N) ≤ 6 * Real.exp (-(centering .periodicRanging N - K) / 2) := by
      rw [expect_eq_integral_tail (fun _ => le_max_right _ _) hY1_int]
      have htail : ∀ t : ℝ, 0 < t →
          (gaussMeasure N).real {ω | t < Y1 ω} ≤ 3 * Real.exp (-(centering .periodicRanging N - K + t) / 2) := by
        intro t ht
        have hsub : {ω : GaussOmega N | t < Y1 ω} ⊆
            ⋃ z ∈ excShifts .periodicRanging hNpos,
              {ω | ‖ZField 1 N (modShiftMat .periodicRanging N U z) ω‖ ^ 2 > centering .periodicRanging N - K + t} := by
          intro ω hω
          have hBt : centering .periodicRanging N - K + t < B ω := by
            have h1 : t < max (B ω - (centering .periodicRanging N - K)) 0 := hω
            by_cases h0 : B ω - (centering .periodicRanging N - K) ≤ 0
            · rw [max_eq_right h0] at h1; linarith
            · push Not at h0; rw [max_eq_left h0.le] at h1; linarith
          by_contra hno
          simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hno
          have hle : B ω ≤ centering .periodicRanging N - K + t := (Finset.fold_max_le _).mpr ⟨by linarith, hno⟩
          linarith
        have hbi : (gaussMeasure N).real
            (⋃ z ∈ excShifts .periodicRanging hNpos,
              {ω | ‖ZField 1 N (modShiftMat .periodicRanging N U z) ω‖ ^ 2 > centering .periodicRanging N - K + t}) ≤
            ∑ z ∈ excShifts .periodicRanging hNpos, (gaussMeasure N).real
              {ω | ‖ZField 1 N (modShiftMat .periodicRanging N U z) ω‖ ^ 2 > centering .periodicRanging N - K + t} := by
          simp_rw [Measure.real]; rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
          exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) (measure_biUnion_finset_le _ _)
        calc (gaussMeasure N).real {ω | t < Y1 ω}
            ≤ _ := (measureReal_mono hsub (measure_ne_top _ _)).trans hbi
          _ ≤ ∑ _z ∈ excShifts .periodicRanging hNpos, Real.exp (-(centering .periodicRanging N - K + t) / 2) :=
              Finset.sum_le_sum fun z _ => prob_ZField_sq_gt_le_two (v := 1) (by norm_num) (le_refl 1) hNpos .periodicRanging hU z (by linarith)
          _ = ((excShifts .periodicRanging hNpos).card : ℝ) * Real.exp (-(centering .periodicRanging N - K + t) / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * Real.exp (-(centering .periodicRanging N - K + t) / 2) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_excShifts_le_three .periodicRanging hNpos) (Real.exp_pos _).le
      have hint2 : IntegrableOn (fun t : ℝ => 3 * Real.exp (-(centering .periodicRanging N - K + t) / 2)) (Set.Ioi 0) volume := by
        have hrew : (fun t : ℝ => 3 * Real.exp (-(centering .periodicRanging N - K + t) / 2)) =
            fun t => (3 * Real.exp (-(centering .periodicRanging N - K) / 2)) * Real.exp (-(1 / 2 : ℝ) * t) :=
          funext fun t => by rw [show -(centering .periodicRanging N - K + t) / 2 = -(centering .periodicRanging N - K) / 2 + -(1 / 2 : ℝ) * t by ring, Real.exp_add]; ring
        rw [hrew]; exact (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
      have hY1t : IntegrableOn (fun t : ℝ => (gaussMeasure N).real {ω | t < Y1 ω}) (Set.Ioi 0) volume := by
        have hanti : Antitone (fun t : ℝ => (gaussMeasure N).real {ω | t < Y1 ω}) := fun a b hab =>
          measureReal_mono fun ω hω => lt_of_le_of_lt hab hω
        exact hint2.mono' hanti.measurable.aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact htail t ht)
      calc ∫ t in Set.Ioi (0 : ℝ), (gaussMeasure N).real {ω | t < Y1 ω}
          ≤ ∫ t in Set.Ioi (0 : ℝ), 3 * Real.exp (-(centering .periodicRanging N - K + t) / 2) :=
            setIntegral_mono_on hY1t hint2 measurableSet_Ioi htail
        _ = 6 * Real.exp (-(centering .periodicRanging N - K) / 2) := by
            have hrew : (fun t : ℝ => 3 * Real.exp (-(centering .periodicRanging N - K + t) / 2)) =
                fun t => (3 * Real.exp (-(centering .periodicRanging N - K) / 2)) * Real.exp (-(1 / 2 : ℝ) * t) :=
              funext fun t => by rw [show -(centering .periodicRanging N - K + t) / 2 = -(centering .periodicRanging N - K) / 2 + -(1 / 2 : ℝ) * t by ring, Real.exp_add]; ring
            rw [hrew, integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]; norm_num; ring
    -- E Y2 ≤ 2 exp(-(1/2) K)
    have hEY2 : ∫ ω, Y2 ω ∂(gaussMeasure N) ≤ 2 * Real.exp (-(1 / 2) * K) := by
      rw [expect_eq_integral_tail (fun _ => le_max_right _ _) hY2_int]
      have hshift : ∫ t in Set.Ioi (0 : ℝ), (gaussMeasure N).real {ω | t < Y2 ω} =
          ∫ x in Set.Ioi K, (gaussMeasure N).real {ω | x - K < Y2 ω} := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
            ← integral_add_right_eq_self (Set.indicator (Set.Ioi K) (fun x => (gaussMeasure N).real {ω | x - K < Y2 ω})) K]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        by_cases ht : 0 < t
        · have ht' : K < t + K := by linarith
          simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), Set.indicator_of_mem (Set.mem_Ioi.mpr ht')]
        · have ht' : ¬ K < t + K := by linarith
          simp [Set.indicator_of_notMem, Set.mem_Ioi, ht, ht']
      rw [hshift]
      have hpt_Y2 : ∀ x ∈ Set.Ioi K, (gaussMeasure N).real {ω | x - K < Y2 ω} ≤ Real.exp (-(1 / 2 : ℝ) * x) := by
        intro x hx
        have hxK : K < x := Set.mem_Ioi.mp hx
        by_cases hxb : x ≤ centering .periodicRanging N
        · have hsub : {ω : GaussOmega N | x - K < Y2 ω} ⊆ {ω | T ω ≤ centering .periodicRanging N - x} := by
            intro ω hω; show T ω ≤ centering .periodicRanging N - x
            have h1 : x - K < max ((centering .periodicRanging N - K) - T ω) 0 := hω
            by_cases h0 : (centering .periodicRanging N - K) - T ω ≤ 0
            · rw [max_eq_right h0] at h1; linarith
            · push Not at h0; rw [max_eq_left h0.le] at h1; linarith
          refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
          rw [prob_max_Z1_le (v := 1) (by norm_num) (le_refl 1) hNpos .periodicRanging hU (Finset.Subset.refl _) (by linarith)]
          have hterm : ∀ z ∈ nonexcReps .periodicRanging N,
              1 - Real.exp (-(centering .periodicRanging N - x) / shiftWeight .periodicRanging N z) =
              1 - Real.exp (-(centering .periodicRanging N - x)) := fun z _ => by
            rw [shiftWeight_eq .periodicRanging hNpos, div_one]
          rw [Finset.prod_congr rfl hterm, Finset.prod_const]
          have h1m : 1 - Real.exp (-(centering .periodicRanging N - x)) ≤
              Real.exp (-Real.exp (-(centering .periodicRanging N - x))) := by
            linarith [Real.add_one_le_exp (-Real.exp (-(centering .periodicRanging N - x)))]
          have hnn : 0 ≤ 1 - Real.exp (-(centering .periodicRanging N - x)) := by
            linarith [Real.exp_le_one_iff.mpr (by linarith : -(centering .periodicRanging N - x) ≤ 0)]
          calc (1 - Real.exp (-(centering .periodicRanging N - x))) ^ (nonexcReps .periodicRanging N).card
              ≤ (Real.exp (-Real.exp (-(centering .periodicRanging N - x)))) ^ (nonexcReps .periodicRanging N).card :=
                pow_le_pow_left₀ hnn h1m _
            _ = Real.exp (-((nonexcReps .periodicRanging N).card : ℝ) * Real.exp (-(centering .periodicRanging N - x))) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-(1 / 2 : ℝ) * x) := by
                refine Real.exp_le_exp.mpr ?_
                have hcard : (N : ℝ) / 4 ≤ ((nonexcReps .periodicRanging N).card : ℝ) := by
                  have hc := (card_nonexcReps_periodic (by omega : 2 ≤ N)).1
                  have hN10r : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
                  linarith
                have hexp_eq : Real.exp (-(centering .periodicRanging N - x)) = (2 / (N : ℝ)) * Real.exp x := by
                  dsimp [centering]
                  rw [show -(Real.log ((N : ℝ) / 2) - x) = -Real.log ((N : ℝ) / 2) + x by ring,
                      Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div]
                rw [hexp_eq]
                have hmul : (1 / 2 : ℝ) * Real.exp x ≤ ((nonexcReps .periodicRanging N).card : ℝ) * ((2 / (N : ℝ)) * Real.exp x) := by
                  have h1 : (1 / 2 : ℝ) ≤ ((nonexcReps .periodicRanging N).card : ℝ) * (2 / (N : ℝ)) := by
                    calc (1 / 2 : ℝ) = ((N : ℝ) / 4) * (2 / (N : ℝ)) := by field_simp [hNreal.ne']; ring
                      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
                  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
                  linarith [show ((nonexcReps .periodicRanging N).card : ℝ) * (2 / (N : ℝ)) * Real.exp x =
                    ((nonexcReps .periodicRanging N).card : ℝ) * ((2 / (N : ℝ)) * Real.exp x) by ring]
                linarith [Real.add_one_le_exp x]
        · push Not at hxb
          have hempty : {ω : GaussOmega N | x - K < Y2 ω} = ∅ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, Y2]
            have hT0 : 0 ≤ T ω := zero_le_fold_max _ _
            exact max_le (by linarith) (by linarith)
          rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
      have hY2t : IntegrableOn (fun x : ℝ => (gaussMeasure N).real {ω | x - K < Y2 ω}) (Set.Ioi K) volume := by
        have hanti : Antitone (fun x : ℝ => (gaussMeasure N).real {ω | x - K < Y2 ω}) := fun a b hab =>
          measureReal_mono fun ω hω => lt_of_le_of_lt (sub_le_sub_right hab K) hω
        exact (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) K).mono' hanti.measurable.aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
              rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact hpt_Y2 x hx)
      calc ∫ x in Set.Ioi K, (gaussMeasure N).real {ω | x - K < Y2 ω}
          ≤ ∫ x in Set.Ioi K, Real.exp (-(1 / 2 : ℝ) * x) :=
            setIntegral_mono_on hY2t (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) K)
              measurableSet_Ioi hpt_Y2
        _ = 2 * Real.exp (-(1 / 2) * K) := by
            rw [integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) K]; ring
    have hmono : ∫ ω, |gaussPeakSq .periodicRanging 1 N U ω - T ω| ∂(gaussMeasure N) ≤
        (∫ ω, Y1 ω ∂(gaussMeasure N)) + ∫ ω, Y2 ω ∂(gaussMeasure N) := by
      rw [← integral_add hY1_int hY2_int]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hY1_int.add hY2_int) (Filter.Eventually.of_forall hpt)
    linarith
  -- Part 1: Uniform mean asymptotics using hT_exact + harmonic(⌊(N-1)/2⌋) - log(N/2) → γ_E
  constructor
  · intro ε hε
    have hharm_lim : Tendsto (fun N : ℕ =>
        (harmonic (nonexcReps .periodicRanging N).card : ℝ) - centering .periodicRanging N)
        atTop (𝓝 Real.eulerMascheroniConstant) := by
      have hcard_top : Tendsto (fun N : ℕ => (nonexcReps .periodicRanging N).card) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro M
        refine ⟨2 * M + 4, fun N hN => ?_⟩
        have hc := (card_nonexcReps_periodic (by omega : 2 ≤ N)).1
        have hM : (M : ℝ) ≤ ((nonexcReps .periodicRanging N).card : ℝ) := by
          have : (2 * M + 4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        exact_mod_cast hM
      have h1 := Real.tendsto_harmonic_sub_log.comp hcard_top
      have hlog_diff : Tendsto (fun N : ℕ =>
          Real.log ((nonexcReps .periodicRanging N).card : ℝ) - centering .periodicRanging N) atTop (𝓝 0) := by
        have hratio : Tendsto (fun N : ℕ => ((nonexcReps .periodicRanging N).card : ℝ) / ((N : ℝ) / 2)) atTop (𝓝 1) := by
          have hlo : Tendsto (fun N : ℕ => (1 : ℝ) - 2 / (N : ℝ)) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) atTop (𝓝 0))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
          · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
            have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
            rw [le_div_iff₀ (by positivity)]; field_simp [hNpos.ne']
            linarith [(card_nonexcReps_periodic hN).1]
          · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
            have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
            exact (div_le_one (by positivity)).mpr (card_nonexcReps_periodic hN).2
        have hlog_r := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
        rw [Real.log_one] at hlog_r
        refine hlog_r.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hc_pos : (0 : ℝ) < ((nonexcReps .periodicRanging N).card : ℝ) := by
          have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith [(card_nonexcReps_periodic (by omega : 2 ≤ N)).1]
        dsimp [Function.comp_def, centering]
        rw [Real.log_div hc_pos.ne' (by positivity)]
      have hadd := h1.add hlog_diff
      simp only [add_zero] at hadd
      exact hadd.congr fun N => by dsimp [Function.comp_def]; ring
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hharm_lim (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hdiff_unif (ε / 2) (by positivity)
    refine ⟨max (max N₁ N₂) 1, fun N hN U hU => ?_⟩
    have hNpos : 0 < N := by have : 1 ≤ N := le_trans (le_max_right _ _) hN; omega
    have h1 := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    rw [Real.dist_eq] at h1
    have h2 := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN) U hU
    have ⟨_, hT_int⟩ := continuous_and_integrable_max_Z1 (v := 1) (by norm_num) (le_refl 1) hNpos
      .periodicRanging hU (Finset.Subset.refl _)
    have hG1_int : Integrable (gauss1PeakSq .periodicRanging 1 N U) (gaussMeasure N) := by
      have heq : gauss1PeakSq .periodicRanging 1 N U = gaussPeakSq .periodicRanging 1 N U := by
        ext ω; unfold gauss1PeakSq gaussPeakSq Z1Field RField; simp
      rw [heq]; exact integrable_gaussPeakSq (v := 1) (by norm_num) (le_refl 1) hNpos .periodicRanging hU
    have hdiff_le : |(∫ ω, gauss1PeakSq .periodicRanging 1 N U ω ∂(gaussMeasure N)) -
        (harmonic (nonexcReps .periodicRanging N).card : ℝ)| < ε / 2 := by
      rw [← hT_exact hNpos hU, ← integral_sub hG1_int hT_int]
      exact (abs_integral_le_integral_abs).trans_lt h2
    have htri := abs_add_le
      ((∫ ω, gauss1PeakSq .periodicRanging 1 N U ω ∂(gaussMeasure N)) - (harmonic (nonexcReps .periodicRanging N).card : ℝ))
      ((harmonic (nonexcReps .periodicRanging N).card : ℝ) - centering .periodicRanging N - Real.eulerMascheroniConstant)
    have heq : ((∫ ω, gauss1PeakSq .periodicRanging 1 N U ω ∂(gaussMeasure N)) - (harmonic (nonexcReps .periodicRanging N).card : ℝ)) +
        ((harmonic (nonexcReps .periodicRanging N).card : ℝ) - centering .periodicRanging N - Real.eulerMascheroniConstant) =
        (∫ ω, gauss1PeakSq .periodicRanging 1 N U ω ∂(gaussMeasure N)) - centering .periodicRanging N - Real.eulerMascheroniConstant := by ring
    rw [heq] at htri
    linarith
  -- Part 2: CDF convergence for any sequence of unitary matrices U N
  · intro U hU x
    have hhomit : Tendsto (fun N => ((nonexcReps .periodicRanging N \ nonexcReps .periodicRanging N).card : ℝ) *
        Real.exp (-centering .periodicRanging N)) atTop (𝓝 0) := by simp
    have hT_cdf := (indep_good_gumbel_and_mean .periodicRanging (v := 1) (by norm_num) (le_refl 1)
      U hU (fun N => nonexcReps .periodicRanging N) (fun _ => Finset.Subset.refl _) hhomit).1
    have hL1_0 : Tendsto (fun N => ∫ ω, |gauss1PeakSq .periodicRanging 1 N (U N) ω -
        ((nonexcReps .periodicRanging N).fold max (0 : ℝ) fun z =>
          ‖Z1Field 1 N (modShiftMat .periodicRanging N (U N) z) ω‖ ^ 2)| ∂(gaussMeasure N)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hdiff_unif ε hε
      refine ⟨N₀, fun N hN => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      exact hN₀ N hN (U N) (hU N)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont : ContinuousAt (fun y : ℝ => Real.exp (-Real.exp (-y))) x :=
      (Real.continuous_exp.comp (Real.continuous_exp.comp continuous_neg).neg).continuousAt
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hT_cdf (x + η / 2)) (ε / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hT_cdf (x - η / 2)) (ε / 4) (by positivity)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hL1_0 ((η / 2) * (ε / 4)) (by positivity)
    refine ⟨max (max N₁ N₂) (max N₃ 1), fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hNpos : 0 < N := by have : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN; omega
    let T : GaussOmega N → ℝ := fun ω =>
      (nonexcReps .periodicRanging N).fold max (0 : ℝ) fun z =>
        ‖Z1Field 1 N (modShiftMat .periodicRanging N (U N) z) ω‖ ^ 2
    have hmarkov : (gaussMeasure N).real {ω | η / 2 < |gauss1PeakSq .periodicRanging 1 N (U N) ω - T ω|} ≤ ε / 4 := by
      have ⟨_, hT_int⟩ := continuous_and_integrable_max_Z1 (v := 1) (by norm_num) (le_refl 1) hNpos
        .periodicRanging (hU N) (Finset.Subset.refl _)
      have hG1_int : Integrable (gauss1PeakSq .periodicRanging 1 N (U N)) (gaussMeasure N) := by
        have heq : gauss1PeakSq .periodicRanging 1 N (U N) = gaussPeakSq .periodicRanging 1 N (U N) := by
          ext ω; unfold gauss1PeakSq gaussPeakSq Z1Field RField; simp
        rw [heq]; exact integrable_gaussPeakSq (v := 1) (by norm_num) (le_refl 1) hNpos .periodicRanging (hU N)
      have hmul := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (hG1_int.sub hT_int).abs (η / 2)
      have hsub : {ω : GaussOmega N | η / 2 < |gauss1PeakSq .periodicRanging 1 N (U N) ω - T ω|} ⊆
          {ω | η / 2 ≤ |gauss1PeakSq .periodicRanging 1 N (U N) ω - T ω|} := fun ω h =>
        le_of_lt (show η / 2 < |gauss1PeakSq .periodicRanging 1 N (U N) ω - T ω| from h)
      have hle := (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) (by positivity)).trans hmul
      have hL1_lt := hN₃ N hN3
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hL1_lt
      simp only [Pi.sub_apply] at hle
      nlinarith
    have hup : (gaussMeasure N).real {ω | gauss1PeakSq .periodicRanging 1 N (U N) ω - centering .periodicRanging N ≤ x} ≤
        (gaussMeasure N).real {ω | T ω - centering .periodicRanging N ≤ x + η / 2} + ε / 4 := by
      have hsub : {ω : GaussOmega N | gauss1PeakSq .periodicRanging 1 N (U N) ω - centering .periodicRanging N ≤ x} ⊆
          {ω | T ω - centering .periodicRanging N ≤ x + η / 2} ∪
          {ω | η / 2 < |gauss1PeakSq .periodicRanging 1 N (U N) ω - T ω|} := by
        intro ω hω
        by_cases hbig : η / 2 < |gauss1PeakSq .periodicRanging 1 N (U N) ω - T ω|
        · exact Or.inr hbig
        · push Not at hbig
          exact Or.inl (by simp only [Set.mem_setOf_eq] at hω ⊢; linarith [(abs_le.mp hbig).1])
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add (le_refl _) hmarkov))
    have hlo : (gaussMeasure N).real {ω | T ω - centering .periodicRanging N ≤ x - η / 2} - ε / 4 ≤
        (gaussMeasure N).real {ω | gauss1PeakSq .periodicRanging 1 N (U N) ω - centering .periodicRanging N ≤ x} := by
      have hsub : {ω : GaussOmega N | T ω - centering .periodicRanging N ≤ x - η / 2} ⊆
          {ω | gauss1PeakSq .periodicRanging 1 N (U N) ω - centering .periodicRanging N ≤ x} ∪
          {ω | η / 2 < |gauss1PeakSq .periodicRanging 1 N (U N) ω - T ω|} := by
        intro ω hω
        by_cases hbig : η / 2 < |gauss1PeakSq .periodicRanging 1 N (U N) ω - T ω|
        · exact Or.inr hbig
        · push Not at hbig
          exact Or.inl (by simp only [Set.mem_setOf_eq] at hω ⊢; linarith [(abs_le.mp hbig).2])
      have h1 := (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add (le_refl _) hmarkov))
      linarith
    have hc1 : |Real.exp (-Real.exp (-(x + η / 2))) - Real.exp (-Real.exp (-x))| < ε / 2 := by
      have hd : dist (x + η / 2) x < η := by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
      simpa [Real.dist_eq] using hη hd
    have hc2 : |Real.exp (-Real.exp (-(x - η / 2))) - Real.exp (-Real.exp (-x))| < ε / 2 := by
      have hd : dist (x - η / 2) x < η := by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith
      simpa [Real.dist_eq] using hη hd
    have ht1 := hN₁ N hN1; rw [Real.dist_eq, abs_lt] at ht1
    have ht2 := hN₂ N hN2; rw [Real.dist_eq, abs_lt] at ht2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(abs_lt.mp hc2).1], by linarith [(abs_lt.mp hc1).2]⟩

/-! ### 4. Compactness of the Unitary Group and Existence of the Minimum -/

/-- `Matrix.unitaryGroup (Fin N) ℂ` is compact in `Matrix (Fin N) (Fin N) ℂ`. -/
private lemma isCompact_unitaryGroup (N : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
    have heq : (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) =
        {U : Matrix (Fin N) (Fin N) ℂ | Uᴴ * U = 1} := by
      ext U; exact Matrix.mem_unitaryGroup_iff'
    rw [heq]
    have hcont_ct : Continuous (fun U : Matrix (Fin N) (Fin N) ℂ => Uᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
    exact isClosed_eq (hcont_ct.mul continuous_id) continuous_const
  have hbox_comp : IsCompact (Set.pi Set.univ fun _ : Fin N => Set.pi Set.univ fun _ : Fin N =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hsub : (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) ⊆
      Set.pi Set.univ fun _ : Fin N => Set.pi Set.univ fun _ : Fin N => Metric.closedBall (0 : ℂ) 1 := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcol : ∑ r : Fin N, ‖U r j‖ ^ 2 = 1 := by
      have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) j) j
      rw [Matrix.star_eq_conjTranspose] at h1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.star_def] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hle1 : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← hcol]
      exact Finset.single_le_sum (fun r _ => sq_nonneg ‖U r j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (U i j)]
  exact hbox_comp.of_isClosed_subset hclosed hsub

/-- Continuity of `U ↦ E[normPeakSq kind N U]` on `Matrix (Fin N) (Fin N) ℂ`. -/
private lemma continuous_expect_normPeakSq (μ : SymbolLaw) (kind : SearchKind) (N : ℕ) :
    Continuous (fun U : Matrix (Fin N) (Fin N) ℂ =>
      ∫ s, normPeakSq kind N U s ∂(μ.payloadMeasure N)) := by
  have hrew : (fun U : Matrix (Fin N) (Fin N) ℂ =>
      ∫ s, normPeakSq kind N U s ∂(μ.payloadMeasure N)) =
      fun U => ∑ s ∈ Fintype.piFinset (fun _ : Fin N => μ.supp),
        (∏ i : Fin N, μ.weight (s i)) * normPeakSq kind N U s :=
    funext fun U => integral_payloadMeasure (fun s => normPeakSq kind N U s)
  rw [hrew]
  have hterm : ∀ s : Fin N → ℂ, Continuous (fun U : Matrix (Fin N) (Fin N) ℂ => normPeakSq kind N U s) := fun s => by
    unfold normPeakSq
    have h1 : ∀ z : Fin N × Fin N, Continuous (fun U : Matrix (Fin N) (Fin N) ℂ =>
        ‖ambiguityVal kind N U z s‖ ^ 2) := fun z => by
      have hamb : Continuous (fun U : Matrix (Fin N) (Fin N) ℂ => ambiguityVal kind N U z s) := by
        have hrew_amb : (fun U : Matrix (Fin N) (Fin N) ℂ => ambiguityVal kind N U z s) =
            fun U => star s ⬝ᵥ (Uᴴ * shiftMat kind N z * U) *ᵥ s := funext fun U => by
          unfold ambiguityVal
          dsimp only
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        rw [hrew_amb]
        have hct : Continuous (fun U : Matrix (Fin N) (Fin N) ℂ => Uᴴ) :=
          continuous_pi fun i => continuous_pi fun j =>
            Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
        have hmat : Continuous (fun U : Matrix (Fin N) (Fin N) ℂ => Uᴴ * shiftMat kind N z * U) :=
          (hct.mul continuous_const).mul continuous_id
        have hsum : ∀ t : Finset (Fin N), Continuous (fun U : Matrix (Fin N) (Fin N) ℂ =>
            ∑ i ∈ t, star (s i) * ∑ j : Fin N, (Uᴴ * shiftMat kind N z * U) i j * s j) := by
          intro t; induction t using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a t' ha ih =>
            simp_rw [Finset.sum_insert ha]
            have hinner : ∀ t2 : Finset (Fin N), Continuous (fun U : Matrix (Fin N) (Fin N) ℂ =>
                ∑ j ∈ t2, (Uᴴ * shiftMat kind N z * U) a j * s j) := by
              intro t2; induction t2 using Finset.induction_on with
              | empty => simpa using continuous_const
              | insert b t2' hb ih2 =>
                simp_rw [Finset.sum_insert hb]
                exact ((((continuous_apply b).comp ((continuous_apply a).comp hmat)).mul continuous_const)).add ih2
            exact (continuous_const.mul (hinner Finset.univ)).add ih
        simpa [dotProduct, Matrix.mulVec] using hsum Finset.univ
      exact hamb.norm.pow 2
    have : ∀ t : Finset (Fin N × Fin N), Continuous (fun U : Matrix (Fin N) (Fin N) ℂ =>
        t.fold max (0 : ℝ) fun z => ‖ambiguityVal kind N U z s‖ ^ 2) := by
      intro t; induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t' ha ih =>
        have heq : (fun U : Matrix (Fin N) (Fin N) ℂ => (insert a t').fold max (0 : ℝ) fun z =>
            ‖ambiguityVal kind N U z s‖ ^ 2) =
            fun U => max (‖ambiguityVal kind N U a s‖ ^ 2)
              (t'.fold max (0 : ℝ) fun z => ‖ambiguityVal kind N U z s‖ ^ 2) :=
          funext fun U => Finset.fold_insert ha
        rw [heq]; exact (h1 a).max ih
    exact (this (searchShifts kind N)).div_const (N : ℝ)
  have : ∀ t : Finset (Fin N → ℂ), Continuous (fun U : Matrix (Fin N) (Fin N) ℂ =>
      ∑ s ∈ t, (∏ i : Fin N, μ.weight (s i)) * normPeakSq kind N U s) := by
    intro t; induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t' ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (continuous_const.mul (hterm a)).add ih
  exact this _

/-- Minimum expected normalized squared peak over all `N × N` unitary matrices. -/
noncomputable def minUnitaryExpectPeak (μ : SymbolLaw) (kind : SearchKind) (N : ℕ) : ℝ :=
  sInf ((fun U : Matrix (Fin N) (Fin N) ℂ =>
    ∫ s, normPeakSq kind N U s ∂(μ.payloadMeasure N)) ''
      (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)))

/-- Existence of a unitary minimizer attaining `minUnitaryExpectPeak`. -/
lemma exists_unitary_minimizer (μ : SymbolLaw) (kind : SearchKind) (N : ℕ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      (∫ s, normPeakSq kind N U s ∂(μ.payloadMeasure N)) = minUnitaryExpectPeak μ kind N ∧
      ∀ V ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ∫ s, normPeakSq kind N U s ∂(μ.payloadMeasure N) ≤
          ∫ s, normPeakSq kind N V s ∂(μ.payloadMeasure N) := by
  have hne : (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)).Nonempty :=
    ⟨1, one_mem _⟩
  obtain ⟨U, hU, hmin⟩ := (isCompact_unitaryGroup N).exists_isMinOn hne
    (continuous_expect_normPeakSq μ kind N).continuousOn
  refine ⟨U, hU, ?_, fun V hV => hmin hV⟩
  have hleast : IsLeast ((fun U : Matrix (Fin N) (Fin N) ℂ =>
      ∫ s, normPeakSq kind N U s ∂(μ.payloadMeasure N)) ''
        (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)))
      (∫ s, normPeakSq kind N U s ∂(μ.payloadMeasure N)) :=
    ⟨⟨U, hU, rfl⟩, by rintro _ ⟨V, hV, rfl⟩; exact hmin hV⟩
  exact hleast.csInf_eq.symm

/-! ### 5. Theorem 2 (`thm:free`) -/

/-- **Theorem 2** (`thm:free` in the manuscript):
In unrestricted periodic ranging:
1. `min_{U unitary} E[M(U)] = v * (log(N/2) + γ_E) + o(1)`.
2. The inverse DFT `idftMat N` attains the displayed asymptotics
   `E[M(idftMat N)] = v * (log(N/2) + γ_E) + o(1)`.
3. For `v > 0`, `idftMat N` satisfies the rescaled Gumbel limit
   `P(M(idftMat N) / v - log(N/2) ≤ x) → exp(-exp(-x))` for every `x ∈ ℝ`.
4. For `v = 0`, `idftMat N` achieves `M(idftMat N) = 0` identically on the payload support. -/
theorem theorem2_free (μ : SymbolLaw) :
    -- (a) Minimum over all unitary matrices
    Tendsto (fun N =>
      minUnitaryExpectPeak μ .periodicRanging N -
        μ.energyVar * (centering .periodicRanging N + Real.eulerMascheroniConstant))
      atTop (𝓝 0) ∧
    -- (b) IDFT attains the optimal mean asymptotics
    Tendsto (fun N =>
      (∫ s, normPeakSq .periodicRanging N (idftMat N) s ∂(μ.payloadMeasure N)) -
        μ.energyVar * (centering .periodicRanging N + Real.eulerMascheroniConstant))
      atTop (𝓝 0) ∧
    -- (c) For v > 0, IDFT satisfies the rescaled Gumbel limit
    (0 < μ.energyVar → ∀ x : ℝ, Tendsto (fun N =>
      (μ.payloadMeasure N).real
        {s | normPeakSq .periodicRanging N (idftMat N) s / μ.energyVar - centering .periodicRanging N ≤ x})
      atTop (𝓝 (Real.exp (-Real.exp (-x))))) ∧
    -- (d) For v = 0, IDFT achieves zero sidelobes identically on the payload support
    (μ.energyVar = 0 → ∀ (N : ℕ), 0 < N → ∀ s : Fin N → ℂ, (∀ i, s i ∈ μ.supp) →
      normPeakSq .periodicRanging N (idftMat N) s = 0) := by
  have hv0 : 0 ≤ μ.energyVar := μ.energyVar_nonneg
  have hv1 : μ.energyVar ≤ 1 := μ.energyVar_le_one
  have ⟨hL1_mean, hL1_cdf⟩ := lemma1_compare μ
  have ⟨hG1_unif, hG1_cdf⟩ := gauss1PeakSq_periodic_uniform_mean_and_cdf
  -- Key IDFT identity: gaussPeakSq .periodicRanging v N (idftMat N) = v * gauss1PeakSq .periodicRanging 1 N (idftMat N)
  have hidft_gauss_eq : ∀ {N : ℕ} (hN : 0 < N) (ω : GaussOmega N),
      gaussPeakSq .periodicRanging μ.energyVar N (idftMat N) ω =
        μ.energyVar * gauss1PeakSq .periodicRanging 1 N (idftMat N) ω := by
    intro N hN ω
    have hdiag_z : ∀ z ∈ searchShifts .periodicRanging N,
        ZField μ.energyVar N (modShiftMat .periodicRanging N (idftMat N) z) ω =
          (Real.sqrt μ.energyVar : ℂ) * Z1Field 1 N (modShiftMat .periodicRanging N (idftMat N) z) ω := by
      intro z hz
      have hl0 : z.2.val = 0 := (Finset.mem_filter.mp hz).2.2
      have hz_eq : z = (z.1, ⟨0, hN⟩) := Prod.ext rfl (Fin.ext hl0)
      rw [hz_eq, modShiftMat_periodicRanging_idftMat hN z.1]
      have htr0 : Matrix.trace (gOffMatrix N ω * Matrix.diagonal (fun m : Fin N =>
          Complex.exp (2 * Real.pi * Complex.I * (z.1.val : ℂ) * (m.val : ℂ) / (N : ℂ)))) = 0 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
        exact Finset.sum_eq_zero fun i _ => by simp [gOffMatrix]
      unfold Z1Field ZField RField
      rw [htr0]; simp; ring
    have hsq_z : ∀ z ∈ searchShifts .periodicRanging N,
        ‖ZField μ.energyVar N (modShiftMat .periodicRanging N (idftMat N) z) ω‖ ^ 2 =
          μ.energyVar * ‖Z1Field 1 N (modShiftMat .periodicRanging N (idftMat N) z) ω‖ ^ 2 := fun z hz => by
      rw [hdiag_z z hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hv0]
    unfold gaussPeakSq gauss1PeakSq
    have hfold_mul : ∀ (s : Finset (Fin N × Fin N)) (f : Fin N × Fin N → ℝ),
        s.fold max (0 : ℝ) (fun z => μ.energyVar * f z) = μ.energyVar * s.fold max (0 : ℝ) f := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
        rw [Finset.fold_insert ha, Finset.fold_insert ha, ih, mul_max_of_nonneg _ _ hv0]
    rw [← hfold_mul]
    have hfold_congr : ∀ (s : Finset (Fin N × Fin N)) (f g : Fin N × Fin N → ℝ),
        (∀ z ∈ s, f z = g z) → s.fold max (0 : ℝ) f = s.fold max (0 : ℝ) g := by
      intro s f g hfg; induction s using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
        rw [Finset.fold_insert ha, Finset.fold_insert ha, hfg a (Finset.mem_insert_self a s'),
            ih (fun z hz => hfg z (Finset.mem_insert_of_mem hz))]
    exact hfold_congr _ _ _ hsq_z
  -- Part (b): IDFT mean asymptotics
  have hidft_mean : Tendsto (fun N =>
      (∫ s, normPeakSq .periodicRanging N (idftMat N) s ∂(μ.payloadMeasure N)) -
        μ.energyVar * (centering .periodicRanging N + Real.eulerMascheroniConstant))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hL1_mean (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hG1_unif (ε / 2) (by positivity)
    refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
    have hNpos : 0 < N := by have : 1 ≤ N := le_trans (le_max_right _ _) hN; omega
    have hU := idftMat_mem_unitaryGroup hNpos
    have h1 := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN) .periodicRanging (idftMat N) hU
    have h2 := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN) (idftMat N) hU
    have hG_eq : ∫ ω, gaussPeakSq .periodicRanging μ.energyVar N (idftMat N) ω ∂(gaussMeasure N) =
        μ.energyVar * ∫ ω, gauss1PeakSq .periodicRanging 1 N (idftMat N) ω ∂(gaussMeasure N) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall (hidft_gauss_eq hNpos))
    rw [Real.dist_eq, sub_zero]
    have htri := abs_add_le
      ((∫ s, normPeakSq .periodicRanging N (idftMat N) s ∂(μ.payloadMeasure N)) -
        (∫ ω, gaussPeakSq .periodicRanging μ.energyVar N (idftMat N) ω ∂(gaussMeasure N)))
      ((∫ ω, gaussPeakSq .periodicRanging μ.energyVar N (idftMat N) ω ∂(gaussMeasure N)) -
        μ.energyVar * (centering .periodicRanging N + Real.eulerMascheroniConstant))
    have heq : ((∫ s, normPeakSq .periodicRanging N (idftMat N) s ∂(μ.payloadMeasure N)) -
          (∫ ω, gaussPeakSq .periodicRanging μ.energyVar N (idftMat N) ω ∂(gaussMeasure N))) +
        ((∫ ω, gaussPeakSq .periodicRanging μ.energyVar N (idftMat N) ω ∂(gaussMeasure N)) -
          μ.energyVar * (centering .periodicRanging N + Real.eulerMascheroniConstant)) =
        (∫ s, normPeakSq .periodicRanging N (idftMat N) s ∂(μ.payloadMeasure N)) -
          μ.energyVar * (centering .periodicRanging N + Real.eulerMascheroniConstant) := by ring
    rw [heq] at htri
    have h2' : |(∫ ω, gaussPeakSq .periodicRanging μ.energyVar N (idftMat N) ω ∂(gaussMeasure N)) -
        μ.energyVar * (centering .periodicRanging N + Real.eulerMascheroniConstant)| < ε / 2 := by
      rw [hG_eq, show μ.energyVar * (∫ ω, gauss1PeakSq .periodicRanging 1 N (idftMat N) ω ∂(gaussMeasure N)) -
          μ.energyVar * (centering .periodicRanging N + Real.eulerMascheroniConstant) =
          μ.energyVar * ((∫ ω, gauss1PeakSq .periodicRanging 1 N (idftMat N) ω ∂(gaussMeasure N)) -
            centering .periodicRanging N - Real.eulerMascheroniConstant) by ring,
          abs_mul, abs_of_nonneg hv0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hv1).trans_lt h2
    linarith
  refine ⟨?_, hidft_mean, ?_, fun hvz N hN s hs => normPeakSq_idftMat_eq_zero_of_energyVar_zero hvz hN hs⟩
  -- Part (a): Minimum over unitary group
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hidft_mean ε hε
    obtain ⟨N₂, hN₂⟩ := hL1_mean (ε / 2) (by positivity)
    obtain ⟨N₃, hN₃⟩ := hG1_unif (ε / 2) (by positivity)
    refine ⟨max (max N₁ N₂) (max N₃ 1), fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hNpos : 0 < N := by have : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN; omega
    obtain ⟨Umin, hUmin, hUmin_eq, hUmin_le⟩ := exists_unitary_minimizer μ .periodicRanging N
    -- Upper bound: min ≤ E[M(idftMat N)]
    have hup : minUnitaryExpectPeak μ .periodicRanging N -
        μ.energyVar * (centering .periodicRanging N + Real.eulerMascheroniConstant) < ε := by
      have h1 := hN₁ N hN1; rw [Real.dist_eq, sub_zero, abs_lt] at h1
      have hle : minUnitaryExpectPeak μ .periodicRanging N ≤
          ∫ s, normPeakSq .periodicRanging N (idftMat N) s ∂(μ.payloadMeasure N) := by
        rw [← hUmin_eq]; exact hUmin_le (idftMat N) (idftMat_mem_unitaryGroup hNpos)
      linarith
    -- Lower bound: E[M(Umin)] ≥ E[M_Z(Umin)] - ε/2 ≥ v * E[M_{Z₁}(Umin)] - ε/2 ≥ v * (b_N + γ_E) - ε
    have hlo : -ε < minUnitaryExpectPeak μ .periodicRanging N -
        μ.energyVar * (centering .periodicRanging N + Real.eulerMascheroniConstant) := by
      have h1 := hN₂ N hN2 .periodicRanging Umin hUmin
      have h2 := hN₃ N hN3 Umin hUmin
      have hj := expect_gaussPeakSq_ge_v_mul_gauss1PeakSq hv0 hv1 hNpos .periodicRanging hUmin
      have h1' := (abs_lt.mp h1).1
      have h2' := (abs_lt.mp h2).1
      have h2v : -(ε / 2) < μ.energyVar * ((∫ ω, gauss1PeakSq .periodicRanging 1 N Umin ω ∂(gaussMeasure N)) -
          centering .periodicRanging N - Real.eulerMascheroniConstant) := by
        by_cases hvz : μ.energyVar = 0
        · rw [hvz, zero_mul]; linarith
        · have hv_pos : 0 < μ.energyVar := lt_of_le_of_ne hv0 (Ne.symm hvz)
          have hmul := mul_lt_mul_of_pos_left h2' hv_pos
          have : -(ε / 2) ≤ μ.energyVar * -(ε / 2) := by nlinarith
          linarith
      rw [← hUmin_eq]; linarith
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨hlo, hup⟩
  -- Part (c): For v > 0, IDFT satisfies rescaled Gumbel limit
  · intro hv_pos x
    let Useq : ∀ N, Matrix (Fin N) (Fin N) ℂ := fun N => if hN : 0 < N then idftMat N else 1
    have hUseq : ∀ N, Useq N ∈ Matrix.unitaryGroup (Fin N) ℂ := fun N => by
      dsimp [Useq]; split_ifs with hN
      · exact idftMat_mem_unitaryGroup hN
      · exact one_mem _
    have hZ_lim : ∀ y : ℝ, Tendsto (fun N =>
        (gaussMeasure N).real {ω | gaussPeakSq .periodicRanging μ.energyVar N (Useq N) ω -
          μ.energyVar * centering .periodicRanging N ≤ y})
        atTop (𝓝 (Real.exp (-Real.exp (-(y / μ.energyVar))))) := by
      intro y
      have h1 := hG1_cdf Useq hUseq (y / μ.energyVar)
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
      have hNpos : 0 < N := by omega
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, Useq, hNpos, ↓reduceDIte, hidft_gauss_eq hNpos ω]
      constructor <;> intro h
      · have hmul := mul_le_mul_of_nonneg_left h hv_pos.le
        rw [mul_div_cancel₀ _ hv_pos.ne'] at hmul; linarith
      · rw [le_div_iff₀ hv_pos]; linarith
    have hc_O : ∃ C > 0, ∀ N ≥ 2, |μ.energyVar * centering .periodicRanging N| ≤ C * Real.log (N : ℝ) := by
      obtain ⟨C, hC, hCb⟩ := centering_eq_O_log .periodicRanging
      refine ⟨C, hC, fun N hN => ?_⟩
      rw [abs_mul, abs_of_nonneg hv0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hv1).trans (hCb N hN)
    have hF_cont : Continuous (fun y : ℝ => Real.exp (-Real.exp (-(y / μ.energyVar)))) :=
      Real.continuous_exp.comp ((Real.continuous_exp.comp (continuous_id.div_const _).neg).neg)
    have hM_lim := hL1_cdf .periodicRanging Useq hUseq (fun N => μ.energyVar * centering .periodicRanging N)
      hc_O _ hF_cont hZ_lim (μ.energyVar * x)
    rw [mul_div_cancel_left₀ x hv_pos.ne'] at hM_lim
    refine hM_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : 0 < N := by omega
    congr 1; ext s
    simp only [Set.mem_ofPred_eq, Useq, hNpos, ↓reduceDIte]
    constructor <;> intro h
    · have := (div_le_iff₀ hv_pos).mpr (by linarith : normPeakSq .periodicRanging N (idftMat N) s ≤
          (centering .periodicRanging N + x) * μ.energyVar)
      linarith
    · have := (div_le_iff₀ hv_pos).mp (by linarith : normPeakSq .periodicRanging N (idftMat N) s / μ.energyVar ≤
          centering .periodicRanging N + x)
      linarith

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
