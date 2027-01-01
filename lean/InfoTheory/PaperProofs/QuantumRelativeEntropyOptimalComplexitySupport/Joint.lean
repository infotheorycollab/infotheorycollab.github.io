import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Jordan
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.PhaseReadout

/-! Simultaneous one-step amplification on the entire Jordan grid. -/
noncomputable section
open Matrix Real Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Recovery (Op)
open Batch
variable {I K H : Type} [Fintype I] [Fintype K] [Fintype H]
  [DecidableEq I] [DecidableEq K] [DecidableEq H]
  {V : Matrix K I ℂ} {U : Op K}

def R (V : Matrix K I ℂ) : Op K := V*Vᴴ + V*Vᴴ - 1

def boosted (V : Matrix K I ℂ) (U : Op K) := U * -R V * star U * R V * U

lemma R_unitary (hv : Vᴴ*V = 1) : R V ∈ unitary _ := by
  have h : V*Vᴴ*(V*Vᴴ)=V*Vᴴ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul]
  constructor <;>
    simp only [R,star_eq_conjTranspose,conjTranspose_sub,conjTranspose_add,conjTranspose_mul,
      conjTranspose_conjTranspose,conjTranspose_one,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,
      Matrix.mul_add,h,Matrix.mul_one,Matrix.one_mul] <;> abel

lemma boosted_cost (hv : Vᴴ*V=1) {m : ℕ} {F : (Unit → Op H) → Op K}
    (hf : Circuit Unit H m F) :
    Circuit Unit H (3*m) (fun w => boosted V (F w)) := by
  have hr := R_unitary hv
  have hn : -R V ∈ unitary _ := by constructor <;> simp [hr.1,hr.2]
  rw [show 3*m=m+0+m+0+m by omega]
  exact ((((hf.seq (.fixed _ hn)).seq hf.adj).seq (.fixed _ hr)).seq hf)

lemma boosted_action (hv : Vᴴ*V=1) (hu : U ∈ unitary _) (D : Op I) (hd : Vᴴ*U*V=D) :
    boosted V U * V = V*(D+D) + U*V*(1-(Dᴴ*D+Dᴴ*D+(Dᴴ*D+Dᴴ*D))) := by
  have hd' : Vᴴ * Uᴴ * V = Dᴴ := by
    rw [← hd,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hu₁ : Uᴴ * U = 1 := hu.1
  have hu₂ : U * Uᴴ = 1 := hu.2
  have h₁ : R V * (U*V) = V*D + V*D - U*V := by
    simp only [R,Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᴴ U V,hd]
  have h₂ : -R V * V = -V := by
    rw [Matrix.neg_mul,R,Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,hv,
      Matrix.mul_one,add_sub_cancel_right]
  have h₃ : -R V * (Uᴴ*(V*D)) = -(V*(Dᴴ*D)+V*(Dᴴ*D)-Uᴴ*(V*D)) := by
    rw [Matrix.neg_mul,R,Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_assoc V Vᴴ,← Matrix.mul_assoc Vᴴ,← Matrix.mul_assoc _ V,hd']
  rw [boosted,star_eq_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [h₁,Matrix.mul_sub,Matrix.mul_add,← Matrix.mul_assoc Uᴴ U,hu₁,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_add,h₃,h₂]
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_neg,Matrix.mul_one,
    ← Matrix.mul_assoc,hu₂,Matrix.one_mul]
  abel

lemma iso_norm [Nonempty I] (hv : Vᴴ*V=1) : ‖V‖=1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self V
  rw [hv,norm_one] at h
  nlinarith [norm_nonneg V]

theorem joint_error [Nonempty I] (hv : Vᴴ*V=1) (hu : U ∈ unitary _)
    {a z : I → ℂ} {ε : ℝ} (hd : Vᴴ*U*V=diagonal a) (hz : ∀ i, ‖z i‖=1)
    (he : ∀ i, ‖a i-z i/2‖ ≤ ε) (he' : ε ≤ 1/8) :
    ‖boosted V U * V - V*diagonal z‖ ≤ 8*ε := by
  have hε := (norm_nonneg _).trans (he (Classical.arbitrary I))
  let D := diagonal a
  have hh : ‖D+D-diagonal z‖ ≤ 2*ε := by
    rw [show D+D-diagonal z = diagonal fun i => a i+a i-z i by
      ext i j; by_cases h : i=j <;> simp [D,diagonal_apply,h],l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*ε)).mpr
    intro i
    change ‖a i+a i-z i‖ ≤ _
    rw [show a i+a i-z i=2*(a i-z i/2) by ring,norm_mul,Complex.norm_two]
    exact mul_le_mul_of_nonneg_left (he i) (by norm_num)
  have hk : ‖1-(Dᴴ*D+Dᴴ*D+(Dᴴ*D+Dᴴ*D))‖ ≤ 6*ε := by
    rw [show 1-(Dᴴ*D+Dᴴ*D+(Dᴴ*D+Dᴴ*D)) = diagonal (fun i => 1-4*a i*conj (a i)) by
      ext i j; by_cases h : i=j <;>
        simp [D,diagonal_apply,Matrix.mul_apply,h,Matrix.one_apply,ite_mul] <;> ring,
      l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 6*ε)).mpr
    intro i
    have hs := (abs_norm_sub_norm_le (a i) (z i/2)).trans (he i)
    rw [norm_div,hz i,Complex.norm_two] at hs
    have ht := mul_le_mul_of_nonneg_right hs (show 0 ≤ ‖a i‖+1/2 by positivity)
    change ‖1-4*a i*conj (a i)‖ ≤ _
    rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      show (1:ℂ)-4*↑(‖a i‖^2) = Complex.ofReal (1-4*‖a i‖^2) by push_cast;ring,
      Complex.norm_real,Real.norm_eq_abs,show 1-4*‖a i‖^2 = -(4*(‖a i‖-1/2)*(‖a i‖+1/2)) by ring,
      abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
      abs_of_nonneg (by positivity : 0 ≤ ‖a i‖+1/2)]
    nlinarith only [ht,hε,he',mul_le_mul_of_nonneg_left (abs_le.mp hs).2 hε]
  have huv : (U*V)ᴴ*(U*V)=1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,show Uᴴ*U=1 from hu.1,
      Matrix.one_mul,hv]
  rw [boosted_action hv hu D hd,add_sub_right_comm,← Matrix.mul_sub]
  apply (norm_add_le _ _).trans
  apply (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)).trans
  rw [iso_norm hv,iso_norm huv,one_mul,one_mul]
  linarith
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
