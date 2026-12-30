import InfoTheory.Bridge.Quantum

/-!
# Published theorem used as a named hypothesis

`ConditionalEntropyConcave` is a definition, not an axiom: it asserts nothing by itself, and the
results that use it take it as an explicit hypothesis. It is stated for general finite mixtures
of bipartite density matrices, in the generality of the published theorem. The last theorem
proves the one-state instance, which checks that the formulation (weights, normalization and
partial trace) is the intended one.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

/-- Concavity of the conditional von Neumann entropy `S(A|B) = S(AB) - S(B)` in the bipartite
state. It is equivalent to strong subadditivity: E. H. Lieb and M. B. Ruskai, "Proof of the
strong subadditivity of quantum-mechanical entropy", J. Math. Phys. 14, 1938-1941 (1973); see
also M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (Cambridge
University Press, 2000), Sec. 11.4. Here a finite mixture `Σ_i w_i ω_i` of density matrices on
`Fin (dA * dB)` is used, and `partialTraceA` traces out the first factor `A`. -/
def ConditionalEntropyConcave : Prop :=
  ∀ (ι : Type) [Fintype ι] (dA dB : ℕ) (w : ι → ℝ)
    (ω : ι → Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ),
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, (ω i).PosSemidef) → (∀ i, (ω i).trace = 1) →
      ∑ i, w i * (matEntropy (ω i) - matEntropy (partialTraceA (ω i))) ≤
        matEntropy (∑ i, (w i : ℂ) • ω i) - matEntropy (partialTraceA (∑ i, (w i : ℂ) • ω i))

/-- The one-state instance of `ConditionalEntropyConcave` holds (with equality). -/
theorem conditionalEntropyConcave_single (dA dB : ℕ) (w : Unit → ℝ)
    (ω : Unit → Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) (hw : ∑ i, w i = 1) :
    ∑ i, w i * (matEntropy (ω i) - matEntropy (partialTraceA (ω i))) ≤
      matEntropy (∑ i, (w i : ℂ) • ω i) - matEntropy (partialTraceA (∑ i, (w i : ℂ) • ω i)) := by
  have h1 : w () = 1 := by simpa using hw
  simp [h1]

/-- Strict entropy increase under pinching in the computational basis: a density matrix `M` that
is not diagonal has `S(M) < S(Δ(M))`, where `Δ(M)` keeps the diagonal of `M`. This is the
equality case of the theorem that a projective measurement whose outcome is not recorded does
not decrease von Neumann entropy (equality iff the state is unchanged); equivalently, Klein's
inequality `D(M ‖ Δ(M)) ≥ 0` with equality iff `M = Δ(M)`, since `D(M ‖ Δ(M)) = S(Δ(M)) - S(M)`.
See M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (Cambridge
University Press, 2000), Ch. 11 (Klein's inequality; projective measurements increase entropy). -/
def PinchingStrict : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), M.PosSemidef → M.trace = 1 →
    M ≠ Matrix.diagonal (fun i => M i i) →
      matEntropy M < matEntropy (Matrix.diagonal (fun i => M i i))

/-- The unit vector `(1, 1)/√2`. -/
noncomputable def plusVec : Fin 2 → ℂ := fun _ => ((Real.sqrt 2)⁻¹ : ℝ)

theorem plusVec_norm : ∑ i, ‖plusVec i‖ ^ 2 = 1 := by
  simp only [plusVec, Complex.norm_real, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

/-- A non-vacuous instance of `PinchingStrict`: the pure state `|+⟩⟨+|` (not diagonal) has
entropy `0`, below the entropy `1` of its diagonal `diag(1/2, 1/2)`. -/
theorem pinchingStrict_plus :
    let M := (Bridge.pureState plusVec plusVec_norm).mat
    M ≠ Matrix.diagonal (fun i => M i i) ∧
      matEntropy M < matEntropy (Matrix.diagonal (fun i => M i i)) := by
  intro M
  have hentry : ∀ i j, M i j = ((1 / 2 : ℝ) : ℂ) := by
    intro i j
    simp only [M, Bridge.pureState, Matrix.of_apply, plusVec, Complex.star_def,
      Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun (congrFun h 0) 1
    rw [Matrix.diagonal_apply_ne _ (by decide), hentry] at this
    norm_num at this
  · have h0 : matEntropy M = 0 := by
      rw [show M = (Bridge.pureState plusVec plusVec_norm).mat from rfl,
        Bridge.matEntropy_eq_vonNeumannEntropy, Bridge.vonNeumannEntropy_pure]
    have hd : Matrix.diagonal (fun i => M i i) =
        Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) := by
      congr 1; funext i; exact hentry i i
    rw [h0, hd, Bridge.matEntropy_diag_real, Fin.sum_univ_two]
    have : negPLogP (1 / 2) = 1 / 2 := by
      unfold negPLogP log2
      rw [if_neg (by norm_num), one_div, Real.log_inv]
      field_simp
    rw [this]
    norm_num

end InfoTheory.PaperProofs.QubitUnboundedHorizon
