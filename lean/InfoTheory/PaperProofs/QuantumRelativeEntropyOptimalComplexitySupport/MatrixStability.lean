import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.EffectStability
import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.FidelityAndChernoff

/-! Matrix formulation of Theorem 3(a). The variational formula (Eq. hs-def)
is used directly. By working with upper bounds for all effects we need no
attainment assumption. Imports predate the module system. -/

noncomputable section
open scoped Matrix ComplexOrder MatrixOrder
open InfoTheory Real InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
variable {d : ℕ}

abbrev Effect (d : ℕ) := {M : Matrix (Fin d) (Fin d) ℂ //
    M.PosSemidef ∧ (1 - M).PosSemidef}

def prob (ρ : DensityMatrix d) (M : Effect d) := (M.val * ρ.mat).trace.re

def hockey (ρ σ : DensityMatrix d) (t : ℝ) :=
  sSup (Set.range fun M : Effect d => prob ρ M - t * prob σ M)

lemma complement (ρ : DensityMatrix d) (M : Effect d) :
    ((1 - M.val) * ρ.mat).trace.re = 1 - prob ρ M := by
  simp [sub_mul, Matrix.trace_sub, ρ.trace_one, prob]

lemma prob_range (ρ : DensityMatrix d) (M : Effect d) :
    prob ρ M ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(posSemidef_mul_trace_nonneg M.property.1 ρ.posSemidef).1, ?_⟩
  exact sub_nonneg.mp ((complement ρ M) ▸
    (posSemidef_mul_trace_nonneg M.property.2 ρ.posSemidef).1 :
    0 ≤ 1 - prob ρ M)

private lemma weighted_inner {n : ℕ} (A B : Matrix (Fin d) (Fin n) ℂ)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    vecInner (matToVec (CFC.sqrt M * A)) (matToVec (CFC.sqrt M * B)) =
      (M * (B * Aᴴ)).trace := by
  have herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  rw [vecInner_matToVec, Matrix.conjTranspose_mul, herm.eq, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self M hM.nonneg, Matrix.mul_assoc]

private lemma weighted_norm {n : ℕ} (A : Matrix (Fin d) (Fin n) ℂ)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    vecNormSq (matToVec (CFC.sqrt M * A)) = (M * (A * Aᴴ)).trace.re := by
  rw [← weighted_inner A A hM, vecInner_self, Complex.ofReal_re]

lemma weighted_overlap {n : ℕ} (A B : Matrix (Fin d) (Fin n) ℂ)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) :
    ‖(M * (B * Aᴴ)).trace‖ ≤ √((M * (A * Aᴴ)).trace.re) * √((M * (B * Bᴴ)).trace.re) := by
  have h := vecInner_cauchy_schwarz (matToVec (CFC.sqrt M * A)) (matToVec (CFC.sqrt M * B))
  rw [weighted_inner A B hM, weighted_norm A hM, weighted_norm B hM] at h
  have hs := sqrt_le_sqrt h
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul
    (posSemidef_mul_trace_nonneg hM (Matrix.posSemidef_self_mul_conjTranspose A)).1] at hs
  exact hs

theorem measured_fidelity (ρ σ : DensityMatrix d) (M : Effect d) :
    closeEffect (prob ρ M) (prob σ M) (1 - rootFidelity σ ρ) := by
  refine ⟨prob_range ρ M, prob_range σ M, ?_⟩
  rw [sub_sub_cancel, rootFidelity_symm]
  obtain ⟨u,v,hu,hv,_,_,huv⟩ := uhlmann_exists ρ σ
  let A := vecToMat (dR := 2*d) (dA := d) u
  let B := vecToMat (dR := 2*d) (dA := d) v
  have ha : A * Aᴴ = ρ.mat := (partialTraceA_vecOuter u u).symm.trans hu
  have hb : B * Bᴴ = σ.mat := (partialTraceA_vecOuter v v).symm.trans hv
  have hab : (B * Aᴴ).trace = (rootFidelity ρ σ : ℂ) := by
    rw [← vecInner_matToVec, show matToVec A = u from matToVec_vecToMat u,
      show matToVec B = v from matToVec_vecToMat v, huv]
  have h₁ := weighted_overlap A B M.property.1
  have h₂ := weighted_overlap A B M.property.2
  rw [ha,hb] at h₁
  rw [ha,hb,complement,complement] at h₂
  apply le_trans _ (add_le_add h₁ h₂)
  apply le_trans _ (norm_add_le _ _)
  rw [← Matrix.trace_add, ← add_mul, add_sub_cancel, one_mul, hab,
    Complex.norm_real, Real.norm_eq_abs]
  exact le_abs_self _

private lemma one_side (ρ σ a b : DensityMatrix d) {t : ℝ} (ht : 0 < t) :
    hockey ρ σ t - hockey a b t ≤
      √(2 * (1 - rootFidelity a ρ)) + 2 * √(2*t*(1 - rootFidelity b σ)) +
        2*t*(1 - rootFidelity b σ) := by
  let Z : Effect d := ⟨0, Matrix.PosSemidef.zero, by simpa using
    (Matrix.PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℂ).PosSemidef)⟩
  have hUpper : ∀ M : Effect d, prob a M - t * prob b M ≤ hockey a b t := by
    intro M
    refine le_csSup ⟨1, ?_⟩ (Set.mem_range_self M)
    rintro _ ⟨i,rfl⟩
    exact (sub_le_self _ (mul_nonneg ht.le (prob_range b i).1)).trans (prob_range a i).2
  have hK : 0 ≤ hockey a b t := by simpa [Z, prob] using hUpper Z
  apply sub_le_iff_le_add.mpr
  refine csSup_le ⟨_, Z, rfl⟩ ?_
  rintro _ ⟨i,rfl⟩
  by_cases hH : 0 ≤ prob ρ i - t * prob σ i
  · exact sub_le_iff_le_add.mp (effect_bound ht.le (measured_fidelity ρ a)
      (measured_fidelity σ b) hH ⟨i,rfl⟩ hUpper)
  · have hs := sub_nonneg.mpr (rootFidelity_le_one b σ)
    exact (le_of_not_ge hH).trans (by positivity)



theorem matrix_stability (ρ σ a b : DensityMatrix d) {t : ℝ} (ht : 0 < t) :
    |hockey a b t - hockey ρ σ t| ≤
      √(2 * (1 - rootFidelity a ρ)) + 2 * √(2*t*(1 - rootFidelity b σ)) +
        2*t*(1 - rootFidelity b σ) := by
  apply abs_sub_le_iff.mpr
  refine ⟨?_, one_side ρ σ a b ht⟩
  rw [rootFidelity_symm a ρ, rootFidelity_symm b σ]
  exact one_side a b ρ σ ht

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
