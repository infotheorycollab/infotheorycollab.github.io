import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalHalfPlaneProfiles

/-! The real balance solution embeds in the complex half-plane balance
fiber. Its depth sum retains the exact redundancy profile. -/

noncomputable section

open Complex Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Free the balance solution from its normalization by multiplying by
`exp x`. -/
def canonicalBalanceArc {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    (x : ℝ) (i : Fin s) : ℂ :=
  let T := (renewal_profiles_from_janson M (canonicalPoissonDSTData M)
    (markovRenewalInput_of_scalar hJ)).2.1
  ((Real.exp x * M.balanceFixedPoint T x i : ℝ) : ℂ)

theorem canonicalBalanceArc_sum {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    (x : ℝ) : ∑ i, canonicalBalanceArc M hJ x i = (Real.exp x : ℂ) := by
  let hT := (renewal_profiles_from_janson M (canonicalPoissonDSTData M)
    (markovRenewalInput_of_scalar hJ)).2.1
  change (∑ i, ((Real.exp x * M.balanceFixedPoint hT x i : ℝ) : ℂ)) = (Real.exp x : ℂ)
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, (M.balanceFixedPoint_isProbVec hT x).2, mul_one]

theorem canonicalBalanceArc_mem {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    (x : ℝ) : canonicalBalanceArc M hJ x ∈ RightHalfPlanePow s := by
  let hT := (renewal_profiles_from_janson M (canonicalPoissonDSTData M)
    (markovRenewalInput_of_scalar hJ)).2.1
  intro i
  change 0 < (((Real.exp x * M.balanceFixedPoint hT x i : ℝ) : ℂ)).re
  rw [Complex.ofReal_re]
  exact mul_pos (Real.exp_pos x) (M.balanceFixedPoint_pos hT x i)

theorem canonicalBalanceArc_injective {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput) :
    Function.Injective (canonicalBalanceArc M hJ) := by
  intro x y h
  apply Real.exp_injective
  apply Complex.ofReal_injective
  rw [← canonicalBalanceArc_sum M hJ x, ← canonicalBalanceArc_sum M hJ y, h]

/-- The complex balance equation and length identity on the positive
curve, with no constancy assumption on `B`. -/
theorem canonicalBalanceArc_identities {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (x : ℝ) :
    let D := canonicalPoissonDSTData M
    let hT := (renewal_profiles_from_janson M D (markovRenewalInput_of_scalar hJ)).2.1
    let z := canonicalBalanceArc M hJ x
    let Z := ∑ i, z i
    (∀ j, ∑ i, canonicalHalfPlaneDefect M d i (z i) j = 0) ∧
      ∑ i, canonicalHalfPlaneDepth M d i (z i) =
        Z * (Complex.log Z + (M.profileB hT (renewalProfileA M D) x : ℂ)) := by
  intro D hT z Z
  let q := M.balanceFixedPoint hT x
  let y := fun i => x + Real.log (q i)
  have hPos (i : Fin s) : 0 < q i := M.balanceFixedPoint_pos hT x i
  have hExp (i : Fin s) : Real.exp (y i) = Real.exp x * q i := by
    simp only [y, Real.exp_add, Real.exp_log (hPos i)]
  have hz (i : Fin s) : z i = ((Real.exp x * q i : ℝ) : ℂ) := rfl
  have hzExp (i : Fin s) : z i = (Real.exp (y i) : ℂ) := by rw [hExp, hz]
  have hZ : Z = (Real.exp x : ℂ) := canonicalBalanceArc_sum M hJ x
  constructor
  · intro j
    have hMark (i : Fin s) : canonicalHalfPlaneMark M d i j (z i) =
        ((Real.exp x * (q i * renewalProfileT M D i (y i) j) : ℝ) : ℂ) := by
      rw [hzExp, canonicalHalfPlaneMark_exp_real M hJ hd i j, hExp, mul_assoc]
    simp only [canonicalHalfPlaneDefect, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, hMark]
    rw [← Complex.ofReal_sum, ← Finset.mul_sum]
    have hFixed := congrFun (M.balanceFixedPoint_eq hT x) j
    change (∑ i, PosMarkov.scaledMark (renewalProfileT M D) i x (q i) j) = q j at hFixed
    simp only [PosMarkov.scaledMark, ite_eq_left (hPos _)] at hFixed
    change (∑ i, q i * renewalProfileT M D i (y i) j) = q j at hFixed
    rw [hFixed, hz, sub_self]
  · have hDepth (i : Fin s) : canonicalHalfPlaneDepth M d i (z i) =
        ((Real.exp x * (q i * (y i + M.entropyRate * renewalProfileA M D i (y i))) : ℝ) : ℂ) := by
      rw [hzExp, canonicalHalfPlaneDepth_exp_real M hJ hd i, hExp, mul_assoc]
    simp only [hDepth, ← Complex.ofReal_sum, ← Finset.mul_sum, hZ,
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, ← Complex.ofReal_add,
      ← Complex.ofReal_mul]
    congr 1
    apply congrArg (Real.exp x * ·)
    unfold PosMarkov.profileB
    have hTerm (i : Fin s) : q i * (y i + M.entropyRate * renewalProfileA M D i (y i)) =
        q i * x + q i * (Real.log (q i) + M.entropyRate * renewalProfileA M D i (y i)) := by
      dsimp only [y]
      ring
    simp only [hTerm, Finset.sum_add_distrib, ← Finset.sum_mul, (M.balanceFixedPoint_isProbVec hT x).2,
      one_mul, q, y]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
