import InfoTheory.PaperProofs.PauliHashingGapSupport.FlagFloor

/-!
# Appendix B: Exact Asymptotic Minimum Entropy Over Admissible One-Use Flags

Closes Handover Item 9 by joining `flag_upper_asymptotic` and `flag_lower_asymptotic`
into a single theorem on the infimum `minFlagEntropy q` of `vnEntropyNat fl.flagState`
over all admissible one-use four-label complex flags `fl : FeasibleFlags q`:

`lim_{q ↓ 0} minFlagEntropy q / (q^2 ln(1/q)) = 4`.
-/

open scoped BigOperators Matrix ComplexOrder Topology
open Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-- Minimum von Neumann entropy (in nats) of the average flag state `F = ∑_i p_i |φ_i⟩⟨φ_i|`
over all admissible one-use four-label complex flags `FeasibleFlags q`. -/
def minFlagEntropy (q : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ fl : FeasibleFlags q, r = vnEntropyNat fl.flagState }

theorem flagState_posSemidef {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (fl : FeasibleFlags q) :
    fl.flagState.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : fl.flagState.IsHermitian := by
    ext a b
    simp only [FeasibleFlags.flagState, Matrix.conjTranspose_apply, Matrix.of_apply,
      map_sum, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hH, fun x => ?_⟩
  have hexp : star x ⬝ᵥ fl.flagState.mulVec x =
      ∑ i : Fin 4, (bb84Law q i : ℂ) *
        ((Complex.normSq (∑ a : Fin 4, star (x a) * fl.phi i a) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, FeasibleFlags.flagState, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Expand (∑ a, star (x a) * phi i a) * star (∑ b, star (x b) * phi i b)
    have hns : ((Complex.normSq (∑ a : Fin 4, star (x a) * fl.phi i a) : ℝ) : ℂ) =
        (∑ a : Fin 4, star (x a) * fl.phi i a) *
        (starRingEnd ℂ) (∑ b : Fin 4, star (x b) * fl.phi i b) := by
      rw [Complex.mul_conj]
    rw [hns, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj]
    ring
  rw [hexp]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.le_def]
  exact ⟨mul_nonneg (bb84Law_nonneg hq0 hq1 i) (Complex.normSq_nonneg _), rfl⟩

theorem flagState_trace {q : ℝ} (fl : FeasibleFlags q) :
    fl.flagState.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, FeasibleFlags.flagState, Matrix.of_apply]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin 4,
      ∑ a : Fin 4, (bb84Law q i : ℂ) * fl.phi i a * star (fl.phi i a) = (bb84Law q i : ℂ) := by
    intro i
    have hmul : ∀ a : Fin 4, (bb84Law q i : ℂ) * fl.phi i a * star (fl.phi i a) =
        (bb84Law q i : ℂ) * (Complex.normSq (fl.phi i a) : ℂ) := by
      intro a; rw [mul_assoc, Complex.star_def, Complex.mul_conj]
    simp_rw [hmul, ← Finset.mul_sum, ← Complex.ofReal_sum, fl.unit_norm i, Complex.ofReal_one,
      mul_one]
  simp_rw [h1, ← Complex.ofReal_sum, bb84Law_sum q, Complex.ofReal_one]

theorem flagState_purity_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (fl : FeasibleFlags q) :
    let hH := (flagState_posSemidef hq0 hq1 fl).isHermitian
    ∑ i : Fin 4, hH.eigenvalues i ^ 2 =
      ∑ a : Fin 4, ∑ b : Fin 4, Complex.normSq (∑ r : Fin 4, star (fl.M r a) * fl.M r b) := by
  intro hH
  have htr_eig : ((fl.flagState * fl.flagState).trace).re = ∑ i : Fin 4, hH.eigenvalues i ^ 2 := by
    set U : Matrix (Fin 4) (Fin 4) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)
    have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hspec : fl.flagState = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
      have h := hH.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    have hsq : fl.flagState * fl.flagState =
        U * Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hspec]
      calc (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
            rw [hU'U]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; simp [sq]
    rw [hsq, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [← htr_eig]
  have hF_eq : ∀ a b : Fin 4, fl.flagState a b = ∑ r : Fin 4, fl.M r a * star (fl.M r b) := by
    intro a b
    simp only [FeasibleFlags.flagState, FeasibleFlags.M, Matrix.of_apply, map_mul,
      Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsq : ((Real.sqrt (bb84Law q r) : ℝ) : ℂ) * ((Real.sqrt (bb84Law q r) : ℝ) : ℂ) =
        (bb84Law q r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (bb84Law_nonneg hq0 hq1 r)]
    calc (bb84Law q r : ℂ) * fl.phi r a * (starRingEnd ℂ) (fl.phi r b)
        = (((Real.sqrt (bb84Law q r) : ℝ) : ℂ) * ((Real.sqrt (bb84Law q r) : ℝ) : ℂ)) *
          fl.phi r a * (starRingEnd ℂ) (fl.phi r b) := by rw [hsq]
      _ = ((Real.sqrt (bb84Law q r) : ℝ) : ℂ) * fl.phi r a *
          (((Real.sqrt (bb84Law q r) : ℝ) : ℂ) * (starRingEnd ℂ) (fl.phi r b)) := by ring
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hba : fl.flagState b a = star (fl.flagState a b) := by
    have := congrFun (congrFun hH.eq b) a
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hba, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hconj : fl.flagState a b = star (∑ r : Fin 4, star (fl.M r a) * fl.M r b) := by
    rw [hF_eq a b, Complex.star_def, map_sum]
    refine Finset.sum_congr rfl fun r _ => by simp [Complex.star_def]
  rw [hconj, Complex.star_def, Complex.normSq_conj]

/-- Rayleigh quotient upper bound: for any unit vector `v` and Hermitian `F`,
`(vᴴ F v).re ≤ max_i λ_i(F)`. -/
theorem rayleigh_le_max_eigenvalue {d : ℕ} [NeZero d] {F : Matrix (Fin d) (Fin d) ℂ}
    (hF : F.IsHermitian) (v : Fin d → ℂ) (hv : ∑ j : Fin d, Complex.normSq (v j) = 1)
    {i0 : Fin d} (hmax : ∀ i : Fin d, hF.eigenvalues i ≤ hF.eigenvalues i0) :
    (star v ⬝ᵥ F.mulVec v).re ≤ hF.eigenvalues i0 := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hF.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hF.eigenvectorUnitary.2
  have hspec : F = U * Matrix.diagonal (fun i => (hF.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hF.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using h
  let c : Fin d → ℂ := Uᴴ.mulVec v
  have hc_sum : ∑ i : Fin d, Complex.normSq (c i) = 1 := by
    have hstar_c : star v ᵥ* U = star c := by
      ext j
      simp only [c, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
        Matrix.conjTranspose_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h1 : star c ⬝ᵥ c = star v ⬝ᵥ v := by
      have : star c ⬝ᵥ c = star v ⬝ᵥ (U * Uᴴ).mulVec v := by
        conv_rhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstar_c]
      rw [this, hUU, Matrix.one_mulVec]
    have hre := congrArg Complex.re h1
    have hnorm : ∀ w : Fin d → ℂ, (star w ⬝ᵥ w).re = ∑ i : Fin d, Complex.normSq (w i) := fun w => by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hnorm c, hnorm v] at hre
    linarith
  have hquad : star v ⬝ᵥ F.mulVec v =
      ∑ i : Fin d, ((Complex.normSq (c i) : ℝ) : ℂ) * (hF.eigenvalues i : ℂ) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change star v ⬝ᵥ U.mulVec ((Matrix.diagonal (fun i => (hF.eigenvalues i : ℂ))).mulVec c) = _
    have hdot : star v ⬝ᵥ U.mulVec ((Matrix.diagonal (fun i => (hF.eigenvalues i : ℂ))).mulVec c) =
        star c ⬝ᵥ (Matrix.diagonal (fun i => (hF.eigenvalues i : ℂ))).mulVec c := by
      rw [Matrix.dotProduct_mulVec]
      congr 1; ext j
      simp only [c, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
        Matrix.conjTranspose_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_comm ((starRingEnd ℂ) (c i)) (hF.eigenvalues i : ℂ), mul_assoc,
      mul_comm ((starRingEnd ℂ) (c i)) (c i), Complex.mul_conj, mul_comm]
  rw [hquad, Complex.re_sum]
  calc ∑ i : Fin d, (((Complex.normSq (c i) : ℝ) : ℂ) * (hF.eigenvalues i : ℂ)).re
      = ∑ i : Fin d, Complex.normSq (c i) * hF.eigenvalues i := by
        refine Finset.sum_congr rfl fun i _ => by simp [← Complex.ofReal_mul]
    _ ≤ ∑ i : Fin d, Complex.normSq (c i) * hF.eigenvalues i0 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmax i) (Complex.normSq_nonneg _)
    _ = (∑ i : Fin d, Complex.normSq (c i)) * hF.eigenvalues i0 := (Finset.sum_mul _ _ _).symm
    _ = hF.eigenvalues i0 := by rw [hc_sum, one_mul]

private theorem sum_eigenvalues_eq_one_of_trace_one {d : ℕ} {F : Matrix (Fin d) (Fin d) ℂ}
    (hF : F.IsHermitian) (htr : F.trace = 1) :
    ∑ i : Fin d, hF.eigenvalues i = 1 := by
  let U : Matrix (Fin d) (Fin d) ℂ := hF.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hF.eigenvectorUnitary.2
  have hspec : F = U * Matrix.diagonal (fun i => (hF.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hF.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using h
  have h1 : (∑ i : Fin d, (hF.eigenvalues i : ℂ)) = F.trace := by
    rw [← Matrix.trace_diagonal]
    conv_rhs => rw [hspec]
    rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul]
  rw [htr, ← Complex.ofReal_sum] at h1
  exact Complex.ofReal_injective (h1.trans Complex.ofReal_one.symm)

/-- **Appendix B & Table I (Unified Exact Flag-Channel Floor)**:
The minimum entropy `minFlagEntropy q = inf_{fl : FeasibleFlags q} S(F(fl))` over all admissible
one-use four-label complex flags satisfies
`lim_{q ↓ 0} minFlagEntropy q / (q^2 ln(1/q)) = 4`. -/
theorem appendixB_minFlagEntropy_tendsto :
    Tendsto (fun q : ℝ => minFlagEntropy q / (q ^ 2 * Real.log (1 / q)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hup := (Metric.tendsto_nhds.mp flag_upper_asymptotic) (min ε 1) (lt_min hε zero_lt_one)
  have hlo := flag_lower_asymptotic (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10), hup, hlo]
    with q hq hq10 hup_q hlo_q
  have hq0 : 0 < q := hq10.1
  have hq1 : q ≤ 1 / 10 := hq10.2.le
  have hlog_pos : 0 < Real.log (1 / q) := Real.log_pos (by rw [one_lt_div hq0]; linarith)
  have hden_pos : 0 < q ^ 2 * Real.log (1 / q) := mul_pos (pow_pos hq0 2) hlog_pos
  -- Upper bound via explicitFlags
  let fl0 := explicitFlags hq0 (by linarith)
  have hF0_psd := flagState_posSemidef hq0.le (by linarith) fl0
  have hF0_H := hF0_psd.isHermitian
  have hF0_nn : ∀ i, 0 ≤ hF0_H.eigenvalues i := hF0_psd.eigenvalues_nonneg
  have hF0_sum : ∑ i : Fin 4, hF0_H.eigenvalues i = 1 :=
    sum_eigenvalues_eq_one_of_trace_one hF0_H (flagState_trace fl0)
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ hF0_H.eigenvalues Finset.univ_nonempty
  have hray : ∑ i : Fin 4, bb84Law q i *
      Complex.normSq (∑ j : Fin 4, star (fl0.phi 0 j) * fl0.phi i j) ≤ hF0_H.eigenvalues i0 := by
    have h1 := rayleigh_le_max_eigenvalue hF0_H (fl0.phi 0) (fl0.unit_norm 0)
      (fun i => hi0_max i (Finset.mem_univ i))
    have h2 : (star (fl0.phi 0) ⬝ᵥ fl0.flagState.mulVec (fl0.phi 0)).re =
        ∑ i : Fin 4, bb84Law q i *
          Complex.normSq (∑ j : Fin 4, star (fl0.phi 0 j) * fl0.phi i j) := by
      have hexp : star (fl0.phi 0) ⬝ᵥ fl0.flagState.mulVec (fl0.phi 0) =
          ∑ i : Fin 4, (bb84Law q i : ℂ) *
            ((Complex.normSq (∑ a : Fin 4, star (fl0.phi 0 a) * fl0.phi i a) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, FeasibleFlags.flagState, Matrix.of_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hns : ((Complex.normSq (∑ a : Fin 4, star (fl0.phi 0 a) * fl0.phi i a) : ℝ) : ℂ) =
            (∑ a : Fin 4, star (fl0.phi 0 a) * fl0.phi i a) *
            (starRingEnd ℂ) (∑ b : Fin 4, star (fl0.phi 0 b) * fl0.phi i b) := by
          rw [Complex.mul_conj]
        rw [hns, map_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [map_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj]; ring
      rw [hexp, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [← Complex.ofReal_mul]
    linarith
  have htail := explicitFlags_tail_upper hq0 hq1
  set t := 1 - hF0_H.eigenvalues i0
  have ht_nn : 0 ≤ t := by
    have : hF0_H.eigenvalues i0 ≤ ∑ i : Fin 4, hF0_H.eigenvalues i :=
      Finset.single_le_sum (fun i _ => hF0_nn i) (Finset.mem_univ i0)
    linarith
  have ht_le : t ≤ 2 * q ^ 2 + 8 * q ^ 3 := by linarith
  have ht2_le_half : 2 * q ^ 2 + 8 * q ^ 3 ≤ 1 / 2 := by nlinarith
  have hsand0 := flag_entropy_sandwich hF0_nn hF0_sum i0
  have hS0_le : vnEntropyNat fl0.flagState ≤
      binEntNat (2 * q ^ 2 + 8 * q ^ 3) + (2 * q ^ 2 + 8 * q ^ 3) * Real.log 3 := by
    rw [vnEntropyNat_eq_sum_eigenvalues hF0_H hF0_nn]
    have h1 : binEntNat t ≤ binEntNat (2 * q ^ 2 + 8 * q ^ 3) :=
      binEntNat_mono_half ⟨ht_nn, ht_le.trans ht2_le_half⟩ ⟨by positivity, ht2_le_half⟩ ht_le
    have h2 : t * Real.log 3 ≤ (2 * q ^ 2 + 8 * q ^ 3) * Real.log 3 :=
      mul_le_mul_of_nonneg_right ht_le (Real.log_nonneg (by norm_num))
    exact hsand0.2.1.trans (by linarith)
  have hbdd : BddBelow { r : ℝ | ∃ fl : FeasibleFlags q, r = vnEntropyNat fl.flagState } := by
    refine ⟨0, ?_⟩
    rintro r ⟨fl, rfl⟩
    unfold vnEntropyNat
    exact mul_nonneg (Real.log_nonneg (by norm_num))
      (matEntropy_nonneg_of_posSemidef_trace_one (flagState_posSemidef hq0.le (by linarith) fl)
        (flagState_trace fl))
  have hmin_le : minFlagEntropy q ≤ vnEntropyNat fl0.flagState :=
    csInf_le hbdd ⟨fl0, rfl⟩
  have hmin_upper : minFlagEntropy q / (q ^ 2 * Real.log (1 / q)) < 4 + ε := by
    rw [Real.dist_eq, abs_lt] at hup_q
    have hdiv : minFlagEntropy q / (q ^ 2 * Real.log (1 / q)) ≤
        (binEntNat (2 * q ^ 2 + 8 * q ^ 3) + (2 * q ^ 2 + 8 * q ^ 3) * Real.log 3) /
          (q ^ 2 * Real.log (1 / q)) :=
      div_le_div_of_nonneg_right (hmin_le.trans hS0_le) hden_pos.le
    linarith [min_le_left ε 1]
  -- Lower bound via flag_lower_asymptotic
  have hne : ({ r : ℝ | ∃ fl : FeasibleFlags q, r = vnEntropyNat fl.flagState }).Nonempty :=
    ⟨vnEntropyNat fl0.flagState, fl0, rfl⟩
  have hmin_lower : (4 - ε / 2) * q ^ 2 * Real.log (1 / q) ≤ minFlagEntropy q := by
    refine le_csInf hne ?_
    rintro r ⟨fl, rfl⟩
    have hF_psd := flagState_posSemidef hq0.le (by linarith) fl
    have hF_H := hF_psd.isHermitian
    have hF_nn : ∀ i, 0 ≤ hF_H.eigenvalues i := hF_psd.eigenvalues_nonneg
    have hF_sum : ∑ i : Fin 4, hF_H.eigenvalues i = 1 :=
      sum_eigenvalues_eq_one_of_trace_one hF_H (flagState_trace fl)
    rw [vnEntropyNat_eq_sum_eigenvalues hF_H hF_nn]
    change (4 - ε / 2) * q ^ 2 * Real.log (1 / q) ≤ shannonEntNat hF_H.eigenvalues
    by_cases hle5 : shannonEntNat hF_H.eigenvalues ≤ 5 * q ^ 2 * Real.log (1 / q)
    · exact hlo_q fl hF_H.eigenvalues hF_nn hF_sum (flagState_purity_eq hq0.le (by linarith) fl) hle5
    · push_neg at hle5
      nlinarith
  have hmin_lower_div : 4 - ε / 2 ≤ minFlagEntropy q / (q ^ 2 * Real.log (1 / q)) := by
    rw [le_div_iff₀ hden_pos]; linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end

end InfoTheory.PaperProofs.PauliHashingGap
