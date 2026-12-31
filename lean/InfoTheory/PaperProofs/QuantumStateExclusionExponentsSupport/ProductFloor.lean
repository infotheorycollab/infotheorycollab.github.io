module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Petz

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable {p : ℝ} {E : Op (Fin 2)}

def starQ (p : ℝ) := if 8*p*(1-p) ≤ 1 then 2*(1-2*p)*√(p*(1-p)) else 1/2

def thetaQ (p : ℝ) := log ((1-p)/starQ p) / log ((1-p)/p)

def binaryEntropy (t : ℝ) := -t*log t - (1-t)*log (1-t)

theorem qubit_cross (hE : E.PosSemidef) :
    (E 0 1).re ^ 2 ≤ (E 0 0).re * (E 1 1).re := by
  have hh := (Complex.nonneg_iff.mp hE.det_nonneg).1
  have he : E 1 0 = star (E 0 1) := (congrArg (fun A : Op (Fin 2) => A 1 0) hE.isHermitian.eq).symm
  rw [Matrix.det_fin_two,he,Complex.sub_re,Complex.mul_re,Complex.mul_re,
    ← (Complex.nonneg_iff.mp (hE.diag_nonneg (i := 0))).2,Complex.star_def,
    Complex.conj_im,Complex.conj_re] at hh
  nlinarith [sq_nonneg (E 0 1).im]

theorem meridian_obs (hE : E.PosSemidef) (x : ℝ) :
    obs (meridian (1/2) x 0) E = ((E 0 0).re+(E 1 1).re)/2 + 2*x*(E 0 1).re := by
  have he : E 1 0 = star (E 0 1) := (congrArg (fun A : Op (Fin 2) => A 1 0) hE.isHermitian.eq).symm
  simp [obs,meridian,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,he]
  ring

theorem equator_floor (hE : E.PosSemidef) (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    starQ p ^ 2 * (Q E north)^2 ≤ obs (signal p) E * obs (perturb p 0) E := by
  let u := (E 0 0).re
  let v := (E 1 1).re
  let x := (E 0 1).re
  let b := 1-2*p
  have hu : 0 ≤ u := (Complex.nonneg_iff.mp (hE.diag_nonneg (i := 0))).1
  have hv : 0 ≤ v := (Complex.nonneg_iff.mp (hE.diag_nonneg (i := 1))).1
  have hx : x^2 ≤ u*v := qubit_cross hE
  have he : Q E north = u := by simp [u,Q,quad,north,mulVec,dotProduct,Fin.sum_univ_two]
  rw [signal,perturb,polar,polar,sub_zero,sin_neg,cos_neg,sin_pi_div_two,cos_pi_div_two,
    mul_zero,meridian_obs hE,meridian_obs hE,he]
  apply le_trans (b := ((u+v)/2)^2-b^2*u*v) _ (by
    unfold u v x b at *
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (1-2*p))])
  unfold starQ
  split
  · rename_i h
    have hh : (√(p*(1-p)))^2 = p*(1-p) := sq_sqrt (by nlinarith [hp.1,hp.2])
    rw [mul_pow,hh]
    unfold b
    linarith only [sq_nonneg (u+v-2*(1-2*p)^2*u)]
  · rename_i h
    have hk : b^2 ≤ 1/2 := by unfold b; nlinarith
    linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg hu hv),sq_nonneg v]

theorem starQ_bounds (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    p < starQ p ∧ starQ p ≤ 1/2 := by
  have hp' := hp.1
  have hq : 0 < 1-p := by linarith [hp.2]
  unfold starQ
  split
  · rename_i h
    have h₁ : 1/2 ≤ 1-2*p := by nlinarith [hp.2]
    have h₂ : p < √(p*(1-p)) := (lt_sqrt hp'.le).mpr
      (by nlinarith [mul_pos hp' (sub_pos.mpr hp.2)])
    constructor
    · nlinarith
    have he : 0 < 1-2*p := by linarith
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow,sq_sqrt (mul_pos hp' hq).le]
    linarith only [sq_nonneg (1-8*p*(1-p))]
  · exact ⟨hp.2,le_rfl⟩

theorem thetaQ_bounds (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    thetaQ p ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨hq,hh⟩ := starQ_bounds hp
  have hu := hp.1.trans hq
  have hl := log_pos ((one_lt_div hp.1).mpr (show p < 1-p by linarith [hp.2]))
  have hk := log_pos ((one_lt_div hu).mpr (show starQ p < 1-p by linarith [hp.2]))
  refine ⟨div_pos hk hl,(div_lt_one hl).mpr ?_⟩
  exact log_lt_log (div_pos (by linarith [hp.2]) hu) (div_lt_div_of_pos_left
    (by linarith [hp.2]) hp.1 hq)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
