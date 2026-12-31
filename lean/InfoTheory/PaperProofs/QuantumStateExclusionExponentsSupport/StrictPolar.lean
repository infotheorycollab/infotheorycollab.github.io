module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Unbounded

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ε η θ t u v : ℝ}

theorem tilt_strict (hη : η ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    artanh (η*t) < t * artanh η := by
  let f := fun x => t*artanh x - artanh (x*t)
  have hd (x : ℝ) (hx : x ∈ Set.Icc 0 η) :
      HasDerivAt f (t*(1/(1-x^2)) - 1/(1-(x*t)^2)*(1*t)) x := by
    apply ((artanh_derivative ⟨by linarith [hx.1],hx.2.trans_lt hη.2⟩).const_mul t).sub
    have h : x*t ∈ Set.Ioo (-1:ℝ) 1 :=
      ⟨by linarith [mul_nonneg hx.1 ht.1.le],(mul_le_of_le_one_right hx.1 ht.2.le).trans_lt
        (hx.2.trans_lt hη.2)⟩
    have hh := (artanh_derivative h).comp x ((hasDerivAt_id' x).mul_const t)
    exact hh
  have hm : StrictMonoOn f (Set.Icc 0 η) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    rw [(hd x ⟨hx.1.le,hx.2.le⟩).deriv]
    have hh : 0 < 1-x^2 := by nlinarith [hx.1,hx.2.trans hη.2]
    have ht' : x*t < x := mul_lt_of_lt_one_right hx.1 ht.2
    have hk : x*t < x ∧ 0 < x*t := ⟨ht',mul_pos hx.1 ht.1⟩
    rw [sub_pos,one_mul,mul_comm t]
    exact mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt hh (by
      nlinarith [mul_pos (sub_pos.mpr ht') (add_pos hx.1 hk.2)])) ht.1
  have h := hm (Set.left_mem_Icc.mpr hη.1.le) (Set.right_mem_Icc.mpr hη.1.le) hη.1
  simpa [f,sub_pos] using h

def polarPureC (η c : ℝ) := log 2 - log (1+η*c)
def polarMixedC (η c : ℝ) := -log (c^2+(1-c^2)*√(1-η^2))

theorem southern_gap (hη : η ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    max (polarPureC η (-t)) (polarMixedC η (-t)) < baseline η + artanh (η*t) ∧
      baseline η + artanh (η*t) < baseline η + t*artanh η := by
  have hv := mul_pos hη.1 ht.1
  have hh : η*t < η := mul_lt_of_lt_one_right hη.1 ht.2
  have h₁ : 0 < 1-η^2 := by nlinarith [hη.1,hη.2]
  have h₂ : 0 < 1-η*t := sub_pos.mpr (hh.trans hη.2)
  have h₃ : 0 < 1+η*t := by linarith
  have h₄ : 0 < artanh (η*t) := by
    simpa using Real.artanh_lt_artanh (by norm_num : (-1:ℝ)<0) (hh.trans hη.2) hv
  refine ⟨max_lt ?_ ?_,add_lt_add_right (tilt_strict hη ht) _⟩
  · have he : 1-η^2 < (1+η*t)*(1-η*t) := by
      nlinarith [mul_pos (sub_pos.mpr hh) (add_pos hη.1 hv)]
    have hk := log_lt_log h₁ he
    rw [log_mul h₃.ne' h₂.ne'] at hk
    rw [polarPureC,mul_neg,← sub_eq_add_neg,baseline,artanh_eq_half_log
      ⟨by linarith,(hh.trans hη.2).le⟩,log_div h₃.ne' h₂.ne']
    linarith
  · have he : √(1-η^2) ≤ 1 := by
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith [sq_nonneg η]
    have hk := log_le_log (sqrt_pos_of_pos h₁)
      (show √(1-η^2) ≤ (-t)^2+(1-(-t)^2)*√(1-η^2) by
        nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (-t))])
    rw [log_sqrt h₁.le] at hk
    rw [polarMixedC,baseline]
    linarith [log_pos (by norm_num : (1:ℝ)<2)]

theorem polar_strict (hη : η ∈ Set.Ioo (0:ℝ) 1) (hc : cos θ ∈ Set.Ioo (-1:ℝ) 0) :
    max (polarPureC η (cos θ)) (polarMixedC η (cos θ)) <
      exponentInf (harmonic north (polarFamily η θ)) ∧
    exponentInf (harmonic north (polarFamily η θ)) < baseline η - cos θ * artanh η := by
  rw [polar_harmonic hη]
  simpa only [neg_neg,mul_neg,neg_mul,sub_eq_add_neg] using
    southern_gap hη (t := -cos θ) ⟨by linarith [hc.2],by linarith [hc.1]⟩

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
