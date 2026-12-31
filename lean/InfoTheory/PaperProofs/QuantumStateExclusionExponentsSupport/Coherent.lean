module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Plateau

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Spectral
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {J : Type} [Fintype J] [DecidableEq J] {U : Op J} {n : ℕ}
variable {δ : ℝ} {a : Fin 3}

/-- Rayleigh definition on the symmetric, charge-zero subspace. -/
def sectorScores (n : ℕ) (P : Op (Fin n → Fin 2)) :=
  {r : ℝ | ∃ v, symmetric v ∧ invariant v ∧ sizeSq v = 1 ∧ Q P v = r}
def sectorMax (n : ℕ) (P : Op (Fin n → Fin 2)) := sSup (sectorScores n P)
def plateau (δ : ℝ) (n : ℕ) := sectorMax n (xCut n δ)

variable {P : Op (Fin n → Fin 2)}
theorem score_nonempty (P : Op (Fin n → Fin 2)) : (sectorScores n P).Nonempty := by
  refine ⟨_,copies n north,symmetric_copies _,?_,size_unit ?_,rfl⟩
  · intro a
    rw [tensor_vec]
    congr 1
    funext i
    fin_cases i <;> simp [phaseGate,mulVec_diagonal,north]
  · rw [copies_inner,north_unit,one_pow]

theorem score_bound (h : P ≤ 1) : BddAbove (sectorScores n P) := by
  refine ⟨1,?_⟩
  rintro r ⟨v,_,_,hv,rfl⟩
  exact (Q_mono h v).trans_eq hv

theorem score_witness (h : P ≤ 1) {v : (Fin n → Fin 2) → ℂ}
    (hs : symmetric v) (hi : invariant v) (hv : 0 < sizeSq v) :
    Q P v / sizeSq v ≤ sectorMax n P := by
  let t := (√(sizeSq v))⁻¹
  have he : t^2 = (sizeSq v)⁻¹ := by rw [show t = _ from rfl,inv_pow,sq_sqrt hv.le]
  refine le_csSup (score_bound h) ⟨(t:ℂ) • v,?_,?_,?_,?_⟩
  · intro σ i; simp [hs σ i]
  · intro a; rw [mulVec_smul,hi a]
  · rw [size_scaled,he,inv_mul_cancel₀ hv.ne']
  · rw [div_eq_mul_inv,mul_comm,← he]
    simp [Q,quad,star_smul,dotProduct_smul,smul_dotProduct,mulVec_smul]
    ring

theorem overlap_formula (n : ℕ) :
    sectorMass n = (1+2*(1/2)^n*cos (n*π/3))/3 := by
  have he : orbOverlap = (1/2:ℂ) * Complex.exp ((π/3:ℝ)*Complex.I) := by
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
      Real.sin_pi_div_three,Real.cos_pi_div_three,orbOverlap,omega3]
    push_cast
    ring
  rw [sectorMass,he,mul_pow,← Complex.exp_nat_mul,
    show (n:ℂ)*((π/3:ℝ)*Complex.I) = ((n*π/3:ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    show (1/2:ℂ)^n = ((1/2:ℝ)^n:ℝ) by push_cast; rfl]
  simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  ring

theorem overlap_limit : Tendsto sectorMass atTop (𝓝 (1/3:ℝ)) := by
  have hh : Tendsto (fun n : ℕ => (1/2:ℝ)^n*cos (n*π/3)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ)^n)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  simpa only [funext overlap_formula,← mul_assoc,mul_zero,add_zero] using
    (tendsto_const_nhds (x := (1:ℝ)) |>.add (hh.const_mul 2)).div_const 3

theorem xCut_props (n : ℕ) (δ : ℝ) : (xCut n δ).PosSemidef ∧ xCut n δ ≤ 1 ∧
    xCut n δ * xCut n δ = xCut n δ := cut_props _ _ _

theorem xCut_eigen (n : ℕ) (δ : ℝ) (j : Fin 2) :
    xCut n δ *ᵥ beam n j 0 = ((if n*δ ≤ n*spinX j then 1 else 0 : ℝ):ℂ) • beam n j 0 := by
  rw [beam_zero]
  have h := column_eval (xData.lift n) (flag (total spinX) (n*δ)) (fun _ => j)
  simp only [flag,total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

theorem beam_unit' (j : Fin 2) (a : Fin 3) :
    star (phaseGate a *ᵥ wave j) ⬝ᵥ (phaseGate a *ᵥ wave j) = 1 := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,phase_left,one_mulVec,wave_unit]

theorem beam_mean (ha : a ≠ 0) : Q (xData.functional spinX) (phaseGate a *ᵥ wave 1) = 1/4 := by
  have h : star (wave 1 0) * wave 1 1 = -1/2 := by
    have hh := wave_values 1 0
    have he : wave 1 1 = -wave 1 0 := by
      simp [wave,Spectral.column,xData,polarData,frame,show π/2/2 = π/4 by ring,
        Real.sin_pi_div_four,Real.cos_pi_div_four]
    rw [he,mul_neg,hh]; ring
  have h' : star (wave 1 1) * wave 1 0 = -1/2 := by
    simpa [mul_comm,Complex.star_def] using congrArg star h
  have hm : quad (xData.functional spinX) (phaseGate a *ᵥ wave 1) = 1/4 := by
    rw [spinX,xData_eval]
    simp [quad,phaseGate,dotProduct,Fin.sum_univ_two,meridian,mulVec]
    have hc : conj omega3 = -1-omega3 := omega_conj
    change conj (wave 1 0) * wave 1 1 = -1/2 at h
    change conj (wave 1 1) * wave 1 0 = -1/2 at h'
    fin_cases a
    · contradiction
    · simp [root3,hc]
      linear_combination omega3/2 * h + (-1-omega3)/2 * h'
    · simp [root3,hc]
      linear_combination (-1-omega3)/2 * h + omega3/2 * h'
  rw [Q,hm]; norm_num

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
