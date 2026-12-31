module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Continuity
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Collective

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {p ε δ μ : ℝ}

theorem noise_pos (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (δ : ℝ) (i : Bool) :
    (noiseLaw p δ i).PosDef := by
  cases i
  · exact polar_pd (bloch_radius hp) (π/2-δ)
  · exact polar_pd (bloch_radius hp) (-(π/2))

theorem noise_trace (p δ : ℝ) (i : Bool) : (noiseLaw p δ i).trace = 1 := by
  cases i <;> exact polar_trace _ _

theorem triple_pos (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (δ : ℝ) (i : Option Bool) : (triple p ε δ i).PosDef := by
  cases i
  · exact noisy_pos hε
  · rename_i i; cases i <;> exact polar_pd (bloch_radius hp) _

theorem triple_trace (p ε δ : ℝ) (i : Option Bool) : (triple p ε δ i).trace = 1 := by
  cases i
  · exact noisy_trace _
  · rename_i i; cases i <;> exact polar_trace _ _

theorem triple_domination (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (δ : ℝ) (i : Option Bool) :
    ((1-ε:ℝ):ℂ) • anchored north (noiseLaw p δ) i ≤ triple p ε δ i := by
  cases i
  · change ((1-ε:ℝ):ℂ) • ket north ≤ noisy ε
    rw [Matrix.le_iff]
    have hh : noisy ε - ((1-ε:ℝ):ℂ) • ket north = diagR (pairValues 0 ε) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply,Matrix.smul_apply,ket,vecMulVec_apply,Pi.star_apply] <;>
        simp [north,noisy,diagR,pairValues]
    rw [hh]
    apply diag_positive
    intro j; fin_cases j <;> simp [pairValues,hε.1.le]
  · rename_i i
    have he : triple p ε δ (some i) = noiseLaw p δ i := by cases i <;> rfl
    rw [he,anchored,Matrix.le_iff]
    simpa [Complex.ofReal_sub,sub_smul] using
      (noise_pos hp δ i).posSemidef.smul (Complex.zero_le_real.mpr hε.1.le)

theorem triple_sep (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (δ : ℝ) {w : Option Bool → ℝ} (hw : ∀ i, w i ∈ Set.Ioc (0:ℝ) 1) :
    limsup (rate (sepError (triple p ε δ) w)) atTop ≤ measurementMax p δ + log (1-ε)⁻¹ := by
  have hh i : measured (noiseLaw p δ i) north ≤ measurementMax p δ := by
    cases i
    · exact le_max_right _ _
    · exact le_max_left _ _
  have h₀ := (equator_measured hp (-(π/2)) (by simp) (by simp)).1
  exact (separable_converse north_unit (noise_pos hp δ) (noise_trace _ _)
    (sub_pos.mpr hε.2) (triple_domination hp hε δ)
    (fun i => (triple_pos hp hε δ i).posSemidef) (triple_trace _ _ _) hw
    (h₀.trans (le_max_left _ _)) hh (fun _ => le_rfl)
    (sep_le_one (fun i => (triple_pos hp hε δ i).posSemidef) (triple_trace _ _ _) hw)).2

theorem triple_noncommute (hp : p ∈ Set.Ioo (0:ℝ) (1/2))
    (hε : ε ∈ Set.Ioo (0:ℝ) (1/2)) (hδ : δ ∈ Set.Ioo (0:ℝ) (π/2)) :
    ¬ Commute (noisy ε) (signal p) ∧ ¬ Commute (noisy ε) (perturb p δ) ∧
    ¬ Commute (signal p) (perturb p δ) := by
  have hl (c x z d y w : ℝ) (h : Commute (meridian c x z) (meridian d y w)) :
      y*z = x*w := by
    have hh := congrArg (fun B : Op (Fin 2) => B 0 1) h.eq
    simp [Matrix.mul_apply,Fin.sum_univ_two,meridian] at hh
    apply Complex.ofReal_injective
    push_cast
    linear_combination hh / 2
  have he : noisy ε = meridian (1/2) 0 (1/2-ε) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [noisy,diagR,pairValues,meridian]; ring
  have hx : 0 < (1-2*p)/2 := by linarith [hp.2]
  have hz := sub_pos.mpr hε.2
  have hs := sin_pos_of_pos_of_lt_pi hδ.1 (by linarith [hδ.2,pi_pos])
  have hc := cos_pos_of_mem_Ioo (show δ ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [hδ.1,pi_pos],hδ.2⟩)
  rw [he,signal,perturb,polar,polar,sin_neg,cos_neg,sin_pi_div_two,cos_pi_div_two,
    sin_pi_div_two_sub,cos_pi_div_two_sub]
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  all_goals
    have hh := hl _ _ _ _ _ _ h
    simp only [zero_mul,mul_zero,mul_neg_one] at hh
  · exact mul_ne_zero (neg_ne_zero.mpr hx.ne') hz.ne' hh
  · exact mul_ne_zero (mul_ne_zero hx.ne' hc.ne') hz.ne' hh
  · exact mul_ne_zero (neg_ne_zero.mpr hx.ne') (mul_ne_zero hx.ne' hs.ne') hh.symm

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
