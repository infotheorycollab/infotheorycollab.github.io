module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.SpinGate

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Spectral
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {J : Type} [Fintype J] [DecidableEq J] {U : Op J} {n : ℕ}
variable {δ : ℝ} {a : Fin 3}
variable {t : ℝ}
def chargedGate (n : ℕ) (a : Fin 3) := star (root3 a) • tensor n (phaseGate 1)

theorem charged_left (n : ℕ) (a : Fin 3) :
    (chargedGate n a)ᴴ * chargedGate n a = 1 := by
  rw [chargedGate,conjTranspose_smul,star_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    root_norm,one_smul,← tensor_adjoint,← tensor_mul,phase_left,tensor_one]

theorem charged_cube (n : ℕ) (a : Fin 3) :
    chargedGate n a * chargedGate n a = (chargedGate n a)ᴴ := by
  have h : star (root3 a) * star (root3 a) = root3 a := by
    rw [← star_mul',root_mul]
    fin_cases a <;> simp [root3,Fin.add_def]
  have he : phaseGate 1 * phaseGate 1 = (phaseGate 1)ᴴ := by
    rw [← Matrix.mul_one (phaseGate 1 * phaseGate 1),← phase_right 1,← Matrix.mul_assoc]
    rw [gate_mul,gate_mul,show (1+1+1:Fin 3) = 0 by decide,gate_zero,one_mul]
  rw [chargedGate,conjTranspose_smul,star_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    h,← tensor_mul,he,tensor_adjoint]

theorem charge_sum (_hu : Uᴴ*U = 1) (he : U*U = Uᴴ) {v : J → ℂ}
    (hv : U *ᵥ v = v) (u : J → ℂ) :
    star v ⬝ᵥ (u + U *ᵥ u + Uᴴ *ᵥ u) = 3*(star v ⬝ᵥ u) := by
  have h : Uᴴ *ᵥ v = v := by rw [← he,← mulVec_mulVec,hv,hv]
  have hh : star v ⬝ᵥ U *ᵥ u = star v ⬝ᵥ u := by
    rw [dotProduct_mulVec,← conjTranspose_conjTranspose U,← star_mulVec,h]
  have hk : star v ⬝ᵥ Uᴴ *ᵥ u = star v ⬝ᵥ u := by
    rw [dotProduct_mulVec,← star_mulVec,hv]
  rw [dotProduct_add,dotProduct_add,hh,hk]
  ring

theorem charge_control (hu : Uᴴ*U = 1) (he : U*U = Uᴴ) {v : J → ℂ}
    (hv : U *ᵥ v = v) (h : sizeSq v = 1) (u : J → ℂ) :
    (3*pairing v u)^2 ≤ 3*(sizeSq u+2*pairing u (U *ᵥ u)) := by
  let w := u + U *ᵥ u + Uᴴ *ᵥ u
  have hw : U *ᵥ w = w := by
    unfold w
    rw [mulVec_add,mulVec_add,mulVec_mulVec,mulVec_mulVec,he,mul_eq_one_comm.mp hu,one_mulVec]
    abel
  have h₁ : pairing v w = 3*pairing v u := by
    rw [pairing,charge_sum hu he hv,pairing]; norm_num
  have h₂ : sizeSq w = 3*(sizeSq u+2*pairing u (U *ᵥ u)) := by
    have hc : pairing u (Uᴴ *ᵥ u) = pairing u (U *ᵥ u) := by
      rw [pairing_comm,pairing,star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec]; rfl
    rw [sizeSq,Q,quad,one_mulVec,show star w ⬝ᵥ w = _ from charge_sum hu he hw u]
    change (3*(star w ⬝ᵥ u)).re = _
    have ht := pairing_comm w u
    have hk : pairing u w = sizeSq u + pairing u (U *ᵥ u) + pairing u (Uᴴ *ᵥ u) := by
      simp [w,pairing,dotProduct_add,sizeSq,Q,quad]
    rw [hc] at hk
    rw [show (3*(star w ⬝ᵥ u)).re = 3*pairing w u by simp [pairing],ht,hk]
    ring
  simpa only [h₁,h,h₂,one_mul] using pairing_sq v w

theorem tensor_overlap (A : Op J) {s : ℝ} (hs : 0 ≤ s)
    (h : Aᴴ*A ≤ ((s^2:ℝ):ℂ) • (1:Op J)) (w : (Fin n → J) → ℂ) :
    ‖star w ⬝ᵥ tensor n A *ᵥ w‖ ≤ s^n * sizeSq w := by
  have hh := Q_mono (tensor_mono (posSemidef_conjTranspose_mul_self A) h) w
  rw [tensor_mul,tensor_adjoint,← norm_pull,tensor_scaled,tensor_one,Q_scale,← sizeSq] at hh
  have he := ket_cauchy w (tensor n A *ᵥ w)
  rw [Q,ket_quad,Complex.ofReal_re] at he
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg hs n) (size_nonneg _))
  rw [mul_pow,← pow_mul,mul_comm n, pow_mul]
  exact he.trans ((mul_le_mul_of_nonneg_left hh (size_nonneg w)).trans_eq (by ring))

theorem gain_cancel (n : ℕ) (t : ℝ) : tensor n (spinGain t) * tensor n (spinGain (-t)) = 1 := by
  rw [← tensor_mul,spinGain,spinGain,xData.functional_mul]
  simp only [neg_mul,← exp_add,add_neg_cancel,exp_zero,Spectral.functional_const,
    Complex.ofReal_one,one_smul,tensor_one]

theorem gain_adjoint (n : ℕ) (t : ℝ) : (tensor n (spinGain t))ᴴ = tensor n (spinGain t) := by
  rw [← tensor_adjoint]
  exact congrArg (tensor n) ((diag_positive (l := fun j => exp (t*spinX j))
    (fun _ => (exp_pos _).le)).mul_mul_conjTranspose_same xData.U).isHermitian.eq

theorem gain_inverse_bound (ht : 0 < t) (δ : ℝ) (v : (Fin n → Fin 2) → ℂ) :
    sizeSq (tensor n (spinGain (-t)) *ᵥ xCut n δ *ᵥ v) ≤
      exp (-2*t*δ*n) * Q (xCut n δ) v := by
  rw [norm_pull,gain_adjoint,herm_pull (xCut_props n δ).1.isHermitian,spinGain,xData.lift_functional,
    xCut,Spectral.functional_mul,Spectral.functional_mul,Spectral.functional_mul,
    Spectral.functional_eval,Spectral.functional_eval,average,average,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [flag]
  split
  · rename_i hi
    simp only [one_mul,mul_one,mass,← Real.exp_sum,← Finset.mul_sum,← exp_add,exp_le_exp]
    unfold total at hi
    nlinarith [mul_le_mul_of_nonneg_left hi ht.le]
  · simp

theorem charge_exponential (ht : 0 < t) (δ : ℝ) (a : Fin 3)
    (v : (Fin n → Fin 2) → ℂ) :
    pairing (xCut n δ *ᵥ v) (chargedGate n a *ᵥ xCut n δ *ᵥ v) ≤
      exp (-(phaseRate t δ)*n) * Q (xCut n δ) v := by
  let u := xCut n δ *ᵥ v
  let w := tensor n (spinGain (-t)) *ᵥ u
  have hc : tensor n (spinGain t) *ᵥ w = u := by
    rw [show w = _ from rfl,mulVec_mulVec,gain_cancel,one_mulVec]
  have hk := tensor_overlap _ (exp_pos _).le (gain_bound ht) w
  rw [tensor_mul,tensor_mul,← mulVec_mulVec,← mulVec_mulVec,hc,dotProduct_mulVec,
    ← gain_adjoint n t,← star_mulVec,hc] at hk
  have hr : ‖star (root3 a)‖ = 1 := by
    have he := congrArg norm (root_norm a)
    rw [norm_mul,norm_star,norm_one] at he
    rw [norm_star]
    nlinarith [norm_nonneg (root3 a)]
  unfold pairing chargedGate
  refine (Complex.re_le_norm _).trans ?_
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,norm_mul,hr,one_mul]
  refine hk.trans ((mul_le_mul_of_nonneg_left (gain_inverse_bound ht δ v)
    (pow_nonneg (exp_pos _).le n)).trans_eq ?_)
  rw [← mul_assoc,← exp_nat_mul,← exp_add,phaseRate]
  congr 2
  ring

theorem trine_exponential (ht : 0 < t) (δ : ℝ) (a : Fin 3)
    {v : (Fin n → Fin 2) → ℂ} (hv : chargedGate n a *ᵥ v = v) (h : sizeSq v = 1) :
    Q (xCut n δ) v ≤ (1+2*exp (-(phaseRate t δ)*n))/3 := by
  have hh := charge_control (charged_left n a) (charged_cube n a) hv h (xCut n δ *ᵥ v)
  have he := xCut_props n δ
  rw [norm_pull,he.1.isHermitian.eq,he.2.2,show pairing v (xCut n δ *ᵥ v) = Q (xCut n δ) v from rfl] at hh
  rcases (Q_nonneg he.1 v).eq_or_lt with h|h
  · rw [← h]; positivity
  apply le_of_mul_le_mul_right _ h
  nlinarith [charge_exponential ht δ a v]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
