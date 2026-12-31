module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Barrier
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Schur
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Threshold

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Spectral
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {J : Type} [Fintype J] [DecidableEq J] {A : Op J} {n : ℕ}

def xData := polarData (η := 1/2) (by constructor <;> norm_num) (π/2)

def spinX := pairValues (1/2) (-1/2)
def xCut (n : ℕ) (δ : ℝ) := (xData.lift n).functional (flag (total spinX) (n*δ))
def xTilt (t : ℝ) := pairValues ((2*exp (-2*t)+exp t)/3) (exp t)

theorem xData_eval (a b : ℝ) :
    xData.functional (pairValues a b) = meridian ((a+b)/2) ((a-b)/2) 0 := by
  have h := frame_formula (π/2) ((a+b)/2) ((a-b)/2)
  rw [show (a+b)/2+(a-b)/2 = a by ring,show (a+b)/2-(a-b)/2 = b by ring,
    sin_pi_div_two,cos_pi_div_two,mul_one,mul_zero] at h
  exact h

theorem xTilt_upper {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    xTilt t i ≤ exp (6*t^2-2*t*spinX i) := by
  fin_cases i
  · change (2*exp (-2*t)+exp t)/3 ≤ exp (6*t^2-2*t*(1/2))
    rw [show -2*t = t+(-3*t) by ring,show 6*t^2-2*t*(1/2) = t+(6*t^2-2*t) by ring,
      exp_add,exp_add]
    have h := exp_quadratic (x := -3*t) (by linarith)
    have he := Real.add_one_le_exp (6*t^2-2*t)
    nlinarith [mul_le_mul_of_nonneg_left (show 2*exp (-3*t)+1 ≤ 3*exp (6*t^2-2*t) by linarith)
      (exp_pos t).le]
  · change exp t ≤ exp (6*t^2-2*t*(-1/2))
    rw [exp_le_exp]
    nlinarith [sq_nonneg t]

theorem xTilt_cut {δ t : ℝ} (ht : 0 ≤ t) (hd : 6*t = δ) (i : Fin n → Fin 2)
    (hi : n*δ ≤ total spinX i) : mass (xTilt t) i ≤ exp (-(t*δ)*n) := by
  have h : ∀ j, 0 ≤ xTilt t j := by
    intro j; fin_cases j <;> simp [xTilt,pairValues] <;> positivity
  refine (Finset.prod_le_prod₀ (fun k _ => h (i k)) (fun k _ => xTilt_upper ht (i k))).trans ?_
  rw [← Real.exp_sum,exp_le_exp,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  unfold total at hi
  subst δ
  nlinarith [mul_le_mul_of_nonneg_left hi ht]

omit [DecidableEq J] in
theorem herm_pull (hA : A.IsHermitian) (B : Op J) (v : J → ℂ) :
    Q B (A *ᵥ v) = Q (A * B * A) v := by
  simpa only [Q,hA.eq] using (congrArg Complex.re (quad_pullback A B v)).symm

theorem cut_props (D : Spectral A) (f : J → ℝ) (r : ℝ) :
    (D.functional (flag f r)).PosSemidef ∧ D.functional (flag f r) ≤ 1 ∧
    D.functional (flag f r) * D.functional (flag f r) = D.functional (flag f r) := by
  refine ⟨(diag_positive (fun j => ?_)).mul_mul_conjTranspose_same _,?_,?_⟩
  · unfold flag; split <;> norm_num
  · simpa only [Spectral.functional_const,Complex.ofReal_one,one_smul] using
      D.functional_mono (f := flag f r) (g := fun _ => 1) (by intro i; unfold flag; split <;> norm_num)
  · rw [D.functional_mul]
    exact congrArg D.functional (funext fun j => by unfold flag; split <;> norm_num)

theorem cut_residual (hA : A.IsHermitian) (hi : A*A = A) (v : J → ℂ) :
    sizeSq (v-A *ᵥ v) = sizeSq v - Q A v := by
  rw [size_sub,show pairing v (A *ᵥ v) = Q A v from rfl,
    show sizeSq (A *ᵥ v) = Q A v by rw [sizeSq,herm_pull hA,mul_one,hi]]
  ring

theorem tilt_remainder {δ t : ℝ} (ht : 0 ≤ t) (hd : 6*t = δ)
    {v : (Fin n → Fin 2) → ℂ} (hv : sizeSq v = 1) :
    Q (tensor n (xData.functional (xTilt t))) (xCut n δ *ᵥ v) ≤ exp (-(t*δ)*n) := by
  have hh := cut_props (xData.lift n) (total spinX) (n*δ)
  rw [xCut,xData.lift_functional,herm_pull hh.1.isHermitian,
    Spectral.functional_mul,Spectral.functional_mul]
  have h := (xData.lift n).functional_mono (f := fun i =>
    flag (total spinX) (n*δ) i * mass (xTilt t) i * flag (total spinX) (n*δ) i)
    (g := fun _ => exp (-(t*δ)*n)) (by
      intro i
      unfold flag
      split
      · simpa only [one_mul,mul_one] using xTilt_cut ht hd i ‹_›
      · simp [(exp_pos _).le])
  rw [Spectral.functional_const] at h
  refine (Q_mono h v).trans ?_
  rw [Q_scale,← sizeSq,hv,mul_one]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
