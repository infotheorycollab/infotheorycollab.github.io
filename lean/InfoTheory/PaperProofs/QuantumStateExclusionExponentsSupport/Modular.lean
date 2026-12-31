module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Filters
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Coordinates

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
variable {A : Op J} {n : ℕ}

namespace Spectral

def functional (D : Spectral A) (f : J → ℝ) := rotate D.U (diagR f)

def energyLevel (D : Spectral A) (j : J) := -log (D.s j)

/-- Spectral calculus for the modular Hamiltonian of a faithful state. -/
def hamiltonian (D : Spectral A) := D.functional D.energyLevel

theorem functional_eval (D : Spectral A) (f : J → ℝ) (v : J → ℂ) :
    Q (D.functional f) v = average (weights (D.Uᴴ *ᵥ v)) f := by
  rw [functional,rotate,Q,quad_pullback,← Q,Q_diagR]
  rfl

theorem original_eval (D : Spectral A) (v : J → ℂ) :
    Q A v = average (weights (D.Uᴴ *ᵥ v)) D.s :=
  (congrArg (fun B => Q B v) D.eq).trans (D.functional_eval D.s v)

theorem functional_const (D : Spectral A) (c : ℝ) :
    D.functional (fun _ => c) = (c:ℂ) • (1 : Op J) := by
  have hd : diagR (fun _ : J => c) = (c:ℂ) • (1 : Op J) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [diagR]
    · simp [diagR,h]
  rw [functional,rotate,hd,Matrix.mul_smul,Matrix.smul_mul,mul_one,D.right]

theorem scale_eval (D : Spectral A) (v : J → ℂ) (c : ℝ) :
    c * sizeSq v = average (weights (D.Uᴴ *ᵥ v)) (fun _ => c) := by
  rw [← functional_eval,D.functional_const,Q_scale]
  rfl

theorem functional_mul (D : Spectral A) (f g : J → ℝ) :
    D.functional f * D.functional g = D.functional (fun j => f j * g j) := by
  simp only [functional,rotate,Matrix.mul_assoc,← Matrix.mul_assoc D.Uᴴ D.U,D.left,one_mul]
  rw [← Matrix.mul_assoc (diagR f) (diagR g)]
  simp only [diagR,diagonal_mul_diagonal,Complex.ofReal_mul]

theorem functional_coordinate (D : Spectral A) (f : J → ℝ) (v : J → ℂ) (j : J) :
    (D.Uᴴ *ᵥ (D.functional f *ᵥ v)) j = (f j : ℂ) * (D.Uᴴ *ᵥ v) j := by
  rw [functional,rotate,mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,
    D.left,one_mul,← mulVec_mulVec,diagR,mulVec_diagonal]

theorem functional_mono (D : Spectral A) {f g : J → ℝ} (h : ∀ j, f j ≤ g j) :
    D.functional f ≤ D.functional g := by
  have he : D.functional g - D.functional f = D.functional (fun j => g j - f j) := by
    rw [functional,functional,functional,rotate,rotate,rotate,← Matrix.sub_mul,← Matrix.mul_sub]
    simp [diagR,diagonal_sub]
  rw [Matrix.le_iff,he]
  exact (diag_positive (fun j => sub_nonneg.mpr (h j))).mul_mul_conjTranspose_same D.U

def flag (f : J → ℝ) (R : ℝ) (j : J) : ℝ := if R ≤ f j then 1 else 0

def good (D : Spectral A) (n : ℕ) (R : ℝ) :=
  (D.lift n).functional (flag (total D.energyLevel) (n*R))

theorem good_props (D : Spectral A) (n : ℕ) (R : ℝ) :
    (D.good n R).PosSemidef ∧ D.good n R ≤ 1 ∧ D.good n R * D.good n R = D.good n R := by
  unfold good
  refine ⟨(diag_positive (fun j => ?_)).mul_mul_conjTranspose_same _,?_,?_⟩
  · unfold flag; split <;> norm_num
  · simpa only [functional_const,Complex.ofReal_one,one_smul] using
      (D.lift n).functional_mono (f := flag (total D.energyLevel) (n*R)) (g := fun _ => 1)
        (fun j => by unfold flag; split <;> norm_num)
  · rw [functional_mul]
    congr 1
    funext j
    unfold flag
    split <;> norm_num

theorem mass_energy (D : Spectral A) (hp : ∀ j, 0 < D.s j) (i : Fin n → J) :
    mass D.s i = exp (- total D.energyLevel i) := by
  simp [mass,total,energyLevel,← sum_neg_distrib,exp_sum,fun j => exp_log (hp j)]

theorem good_cost (D : Spectral A) (hp : ∀ j, 0 < D.s j) (R : ℝ)
    (v : (Fin n → J) → ℂ) (h : D.good n R *ᵥ v = v) :
    Q (tensor n A) v ≤ exp (-n*R) * sizeSq v := by
  rw [(D.lift n).original_eval,(D.lift n).scale_eval]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : n*R ≤ total D.energyLevel j
  · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    change mass D.s j ≤ _
    rw [mass_energy D hp,neg_mul]
    exact exp_le_exp.mpr (neg_le_neg hj)
  have he := (D.lift n).functional_coordinate (flag (total D.energyLevel) (n*R)) v j
  unfold good at h
  rw [h,flag,ite_eq_right hj,Complex.ofReal_zero,zero_mul] at he
  simp [weights,he]

end Spectral

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
