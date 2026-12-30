import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalNonzero
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Damping
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open Filter
variable {p : Noise.Tuple}

lemma bell_det (z : Noise.Tuple) : (Tie.rho z).det = ((∏ i, z i : ℝ):ℂ) := by
  let e : (Bit × Bit) ≃ Fin 4 := finProdFinEquiv
  let U : Joint := Matrix.of fun i j => halfAmp * σ (e j) i.2 i.1
  have he (x : Noise.Tuple) : Tie.rho x =
      U * Matrix.diagonal (fun j => (x (e j):ℂ)) * Uᴴ := by
    ext i j
    rw [Tie.rho,Matrix.sum_apply,← Equiv.sum_comp e,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def,U,
      Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,bell_apply,map_mul,conj_halfAmp]
    rw [show (2:ℂ)⁻¹ = halfAmp * halfAmp by rw [halfAmp_sq,one_div]]
    ring
  have hu : U * Uᴴ = 1 := by
    have hh := (he (fun _ => 1)).symm.trans Tie.rho_one
    simpa [Matrix.diagonal_one] using hh
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal, mul_right_comm,
    ← Matrix.det_mul,hu,Matrix.det_one,one_mul,Complex.ofReal_prod]
  exact Equiv.prod_comp e (fun i => (z i:ℂ))

lemma chen_bell (hp : Weights p) : f (Tie.rho p) =
    1/2 - (∑ i, p i * p i) + 4 * Real.sqrt (∏ i, p i) := by
  have hl := (Tie.rho_marginals p).2
  rw [hp.2,Complex.ofReal_one,one_div] at hl
  have ht : (trL (Tie.rho p)*trL (Tie.rho p)).trace = ((1/2:ℝ):ℂ) := by
    rw [hl,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,trace_smul,trace_smul,trace_one]
    norm_num [Qb]
  rw [f,ht,Tie.rho_mul,Tie.rho_trace,bell_det,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_re,Complex.ofReal_re]

lemma mix_bell (p : Noise.Tuple) (t : ℝ) :
    mix (Tie.rho p) t = Tie.rho (fun i => (1-t)*p i + t/4) := by
  have hh : Tie.rho (fun _ => t/4) = (t:ℂ) • white := by
    rw [white,← Tie.rho_one,smul_smul,← show (((t/4:ℝ):ℂ)) = (t:ℂ)*4⁻¹ by push_cast; ring,
      ← Tie.rho_scale]
    simp
  rw [Tie.rho_add,Tie.rho_scale,hh]; rfl

lemma mix_weights (hp : Weights p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Weights (fun i => (1-t)*p i+t/4) := by
  constructor
  · exact fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hp.1 i))
      (div_nonneg ht.1 (by norm_num))
  simp [Finset.sum_add_distrib,← Finset.mul_sum,hp.2]
  ring

lemma root_factor (a b c d : ℝ) (h : a^2 + b^2 + c^2 + d^2 = 1) :
    2*(1/2 - (a^2*a^2 + b^2*b^2 + c^2*c^2 + d^2*d^2) + 4*(a*b*c*d)) =
      (-a+b+c+d)*(a-b+c+d)*(a+b-c+d)*(a+b+c-d) := by
  linear_combination -(a^2+b^2+c^2+d^2+1)*h

lemma root_tie (hp : Weights p) (hpos : ∀ i, 0 < p i) (hmax : ∀ i, p i ≤ p 0)
    (hz : f (Tie.rho p) = 0) :
    Real.sqrt (p 0) = Real.sqrt (p 1) + Real.sqrt (p 2) + Real.sqrt (p 3) := by
  let u := fun i => Real.sqrt (p i)
  have hu (i) : 0 < u i := Real.sqrt_pos.mpr (hpos i)
  have hv (i) : u i ≤ u 0 := Real.sqrt_le_sqrt (hmax i)
  have he (i) : (u i)^2 = p i := Real.sq_sqrt (hp.1 i)
  have hs : u 0^2 + u 1^2 + u 2^2 + u 3^2 = 1 := by
    simpa only [Fin.sum_univ_four,he] using (show ∑ i, u i^2 = 1 by simp_rw [he]; exact hp.2)
  have h := root_factor _ _ _ _ hs
  rw [chen_bell hp,Fin.sum_univ_four,Fin.prod_univ_four,
    Real.sqrt_mul (mul_nonneg (mul_nonneg (hp.1 0) (hp.1 1)) (hp.1 2)),
    Real.sqrt_mul (mul_nonneg (hp.1 0) (hp.1 1)),Real.sqrt_mul (hp.1 0)] at hz
  simp only [he] at h
  change 1/2 - _ + 4 * (u 0 * u 1 * u 2 * u 3) = 0 at hz
  rw [hz,mul_zero,eq_comm] at h
  simp only [mul_eq_zero] at h
  change u 0 = u 1 + u 2 + u 3
  rcases h with ((h|h)|h)|h <;> linarith [hv 1,hv 2,hv 3,hu 1,hu 2,hu 3]


open Lean in
run_cmd do
  for n in #[``bell_det, ``chen_bell, ``mix_bell, ``mix_weights, ``root_factor, ``root_tie] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
