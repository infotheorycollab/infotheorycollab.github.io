import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateEnvelopeInput
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshFormula

/-! # The shared Bernstein mesh and LP instance selected by a dual-grid visit -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateEnvelopeInput

open RationalRegisters

theorem cutoff_ge_one (I : RationalTwoWayInput) : 1 ≤ I.penaltyCutoff := by
  exact le_max_left _ _

theorem slope_nonneg (I : RationalTwoWayInput) (penalty : ℚ × ℚ)
    (h₁ : 0 ≤ penalty.1) (h₂ : 0 ≤ penalty.2) : 0 ≤ I.penaltySlope penalty := by
  exact add_nonneg (add_nonneg (zero_le_one.trans (cutoff_ge_one I))
    (mul_nonneg h₁ I.Dmax_nonneg)) (mul_nonneg h₂ I.Dmax_nonneg)

theorem epsilon_bounds (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    0 < I.envelopeTolerance ∧ I.envelopeTolerance ≤ 1 := by
  have hK : (1 : ℚ) ≤ ((I.k * I.l : ℕ) : ℚ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hk hl)
  have hDen : (1 : ℚ) ≤ 8 * ((I.k * I.l : ℕ) : ℚ) := by linarith
  exact ⟨div_pos hγ (zero_lt_one.trans_le hDen), (div_le_self hγ.le hDen).trans hγ1⟩

/-- The finite straight-line mesh client reads the shared cutoff, common-max slope,
and scaled tolerance directly from their loaded words. -/
def mesh (I : RationalTwoWayInput) (s : RegisterState Field) : RationalBernsteinMeshes :=
  let r := (result s).bank
  straightLineBernsteinMeshes I.k I.l (r .slope) (r .cutoff) (r .epsilon)

theorem mesh_exact {I : RationalTwoWayInput} {penalty : ℚ × ℚ} {s : RegisterState Field}
    (h : Inputs I penalty s) (hk : 0 < I.k) (hl : 0 < I.l) (hd : 1 ≤ (I.k - 1) + (I.l - 1))
    (h₁ : 0 ≤ penalty.1) (h₂ : 0 ≤ penalty.2) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    mesh I s = I.meshesAt penalty := by
  change straightLineBernsteinMeshes I.k I.l ((result s).bank .slope) ((result s).bank .cutoff)
    ((result s).bank .epsilon) = _
  rw [result_slope h, (result_inputs h).cutoff, result_epsilon h]
  exact straightLineBernsteinMeshes_eq hk hl hd (slope_nonneg I penalty h₁ h₂) (cutoff_ge_one I)
    (epsilon_bounds I hk hl hγ hγ1).1 (epsilon_bounds I hk hl hγ hγ1).2

/-- The retained source tables do not change when the grid loop supplies new
penalties and the envelope tolerance to the shared backend. -/
def program (I : RationalTwoWayInput) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (s : RegisterState Field) (hn : 2 ≤ (mesh I s).n) : EncodedRationalLP :=
  let m := mesh I s
  let r := (result s).bank
  effectiveBernsteinProgram I.k I.l m.n m.N m.J hn (r .cutoff) (r .epsilon)
    (fun z => terminalRewardUpperFor (r .epsilon) (rationalAffineLikelihood I.p z)
      I.d₁ I.d₂ (r .penalty₁, r .penalty₂))

theorem program_exact {I : RationalTwoWayInput} [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    {penalty : ℚ × ℚ} {s : RegisterState Field} (h : Inputs I penalty s)
    (hMesh : mesh I s = I.meshesAt penalty) (hn : 2 ≤ (mesh I s).n) :
    program I s hn = I.programAt penalty := by
  have hout := result_inputs h
  unfold program RationalTwoWayInput.programAt
  simp only [hout.cutoff, hout.penalty₁, hout.penalty₂, result_epsilon h]
  generalize hEq : mesh I s = m at hn ⊢
  rw [hEq] at hMesh
  subst m
  cases penalty
  rfl

theorem program_encoding_exact {I : RationalTwoWayInput} [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    {penalty : ℚ × ℚ} {s : RegisterState Field}
    (h : Inputs I penalty s) (hMesh : mesh I s = I.meshesAt penalty)
    (hn : 2 ≤ (mesh I s).n) : (program I s hn).encode = (I.programAt penalty).encode :=
  congrArg EncodedRationalLP.encode (program_exact h hMesh hn)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateEnvelopeInput
