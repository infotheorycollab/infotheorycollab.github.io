import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ChoiPerturbation

/-! The zero-distance endpoint of the Choi perturbation argument. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped BigOperators Matrix ComplexOrder

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Completely positive order between two trace-preserving maps forces equality. -/
theorem eq_of_trace_preserving_cp_le (N M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hNtrace : ∀ X, (N X).trace = X.trace) (hMtrace : ∀ X, (M X).trace = X.trace)
    (hCP : HasKrausForm (M - N)) : M = N := by
  obtain ⟨operators, hoperators⟩ := hCP
  have hTrace : ((M - N) (1 : Matrix A A ℂ)).trace = 0 := by
    simp [Matrix.trace_sub, hNtrace, hMtrace]
  rw [hoperators] at hTrace
  have hSum : (∑ a, (operators a * (operators a)ᴴ).trace.re) = 0 := by
    have hre := congrArg Complex.re hTrace
    simpa [krausLinear, Matrix.mul_one, Matrix.trace_sum, Complex.re_sum] using hre
  have hPos (a : A × B) : 0 ≤ (operators a * (operators a)ᴴ).trace :=
    (Matrix.posSemidef_self_mul_conjTranspose (operators a)).trace_nonneg
  have hZero (a : A × B) : operators a = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1
    have hre := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => (Complex.le_def.mp (hPos k)).1)).1 hSum a (Finset.mem_univ a)
    exact Complex.ext (by simpa using hre) ((Complex.le_def.mp (hPos a)).2.symm)
  apply sub_eq_zero.mp
  rw [hoperators]
  apply LinearMap.ext
  intro X
  simp [krausLinear, hZero]

/-- At zero relative Choi norm the perturbed and reference maps coincide. -/
theorem eq_of_zero_relativeChoiNorm [Nonempty A]
    (N M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hN : (normalizedChoi N).PosDef) (hM : (normalizedChoi M).PosSemidef)
    (hNtrace : ∀ X, (N X).trace = X.trace) (hMtrace : ∀ X, (M X).trace = X.trace)
    (he : relativeChoiNorm N M = 0) : M = N := by
  have h := cp_lower_relativeChoiNorm N M hN hM
  rw [he, sub_zero, Complex.ofReal_one, one_smul] at h
  exact eq_of_trace_preserving_cp_le N M hNtrace hMtrace h

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
