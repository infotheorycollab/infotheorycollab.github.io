module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Characters

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : ℕ} {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]
variable {M : Fin 3 → Op (spinIndex n)}
def thirds (_ : Fin 3) : ℝ := 1/3
def seedOf (M : Fin 3 → Op (spinIndex n)) :=
  (3:ℂ)⁻¹ • ∑ a, (spinPhase n a)ᴴ * M a * spinPhase n a

theorem measurement_min (ρ : X → Op J) (p : X → ℝ) :
    ∃ M ∈ fullPOVM X J, ∀ N ∈ fullPOVM X J, exclusionCost ρ p M ≤ exclusionCost ρ p N := by
  classical
  have hc : IsCompact (fullPOVM X J) := by
    have he : fullPOVM X J = feasible X J ∩ {M | ∑ x, M x = 1} := by
      ext M
      constructor
      · intro h; exact ⟨⟨fun i => (h.1 i).nonneg,h.2.le⟩,h.2⟩
      · intro h; exact ⟨fun i => (h.1.1 i).posSemidef,h.2⟩
    rw [he]
    exact feasible_compact.inter_right (isClosed_eq
      (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)
  have ht : Continuous (exclusionCost ρ p) := by
    unfold exclusionCost trace
    simp only [diag_apply,Matrix.mul_apply]
    fun_prop
  obtain ⟨M,hm,hl⟩ := hc.exists_isMinOn ⟨_,full_simple (Classical.arbitrary X)⟩ ht.continuousOn
  exact ⟨M,hm,fun _ hN => hl hN⟩

theorem seedOf_mem (h : M ∈ fullPOVM (Fin 3) (spinIndex n)) : seedOf M ∈ spinSeeds n := by
  constructor
  · exact ((sum_nonneg fun a _ => ((h.1 a).conjTranspose_mul_mul_same
      (spinPhase n a)).nonneg).posSemidef).smul (by positivity)
  intro x
  ext i j
  rw [residue_entry,Matrix.smul_apply,smul_eq_mul]
  by_cases he : charge i = x ∧ charge j = x
  · rw [ite_eq_left he,seedOf,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
    have hk (a : Fin 3) : ((spinPhase n a)ᴴ * M a * spinPhase n a) i j = M a i j := by
      rw [spinPhase,diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply,
        he.1,he.2,mul_comm (star _) _,mul_assoc,mul_comm (star _) _,root_norm,mul_one]
    simp_rw [hk]
    rw [← Matrix.sum_apply,h.2]
    by_cases hh : i=j
    · subst i; rw [← he.2]; simp [residue,charge]
    simp [residue,hh]
  rw [ite_eq_right he]
  by_cases hh : i=j
  · subst i
    have hk : j.val % 3 ≠ x.val := fun h => he ⟨Fin.ext h,Fin.ext h⟩
    simp [residue,hk]
  simp [residue,hh]

theorem seedOf_trace (A : Op (spinIndex n)) (M : Fin 3 → Op (spinIndex n)) :
    (seedOf M * A).trace.re = exclusionCost (spinOrbit A) thirds M := by
  rw [seedOf,Matrix.smul_mul,trace_smul,Finset.sum_mul,trace_sum,smul_eq_mul,Finset.mul_sum,
    Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  have he : ((spinPhase n a)ᴴ * M a * spinPhase n a * A).trace =
      (spinOrbit A a * M a).trace := by
    rw [spinOrbit,rotate,Matrix.mul_assoc,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [he,show (3:ℂ)⁻¹ = ((1/3:ℝ):ℂ) by simp,Complex.re_ofReal_mul]
  rfl

theorem spin_trace (A B : Op (spinIndex n)) :
    exclusionCost (spinOrbit A) thirds (spinOrbit B) = (B*A).trace.re := by
  rw [← seedOf_trace]
  have he (a : Fin 3) : (spinPhase n a)ᴴ * spinOrbit B a * spinPhase n a = B := by
    rw [spinOrbit,rotate,← Matrix.mul_assoc,← Matrix.mul_assoc,spinPhase_left,one_mul,
      Matrix.mul_assoc,spinPhase_left,mul_one]
  simp only [seedOf,he,sum_const,card_univ,Fintype.card_fin]
  rw [show (3:ℕ) • B = (3:ℂ) • B by simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul ℂ 3 B).symm,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]

theorem spin_minimum (A : Op (spinIndex n)) :
    (∃ M ∈ spinSeeds n, (M*A).trace.re = spinValue A) ∧
    (∃ M ∈ fullPOVM (Fin 3) (spinIndex n), exclusionCost (spinOrbit A) thirds M = spinValue A) ∧
    ∀ M ∈ fullPOVM (Fin 3) (spinIndex n), spinValue A ≤ exclusionCost (spinOrbit A) thirds M := by
  obtain ⟨M,hM,h⟩ := measurement_min (spinOrbit A) thirds
  have he : IsLeast ((fun N => (N*A).trace.re) '' spinSeeds n) (exclusionCost (spinOrbit A) thirds M) := by
    refine ⟨⟨_,seedOf_mem hM,seedOf_trace A M⟩,?_⟩
    rintro _ ⟨B,hB,rfl⟩
    exact (h _ (spin_povm hB)).trans_eq (spin_trace A B)
  have hh : spinValue A = exclusionCost (spinOrbit A) thirds M := he.csInf_eq
  rw [hh]
  exact ⟨⟨_,seedOf_mem hM,seedOf_trace A M⟩,⟨M,hM,rfl⟩,h⟩

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
