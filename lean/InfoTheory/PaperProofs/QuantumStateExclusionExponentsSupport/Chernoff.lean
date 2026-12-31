module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.StrictPolar

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ε η θ t u v : ℝ}

def thermalPlus (η : ℝ) := 1/2+η/2
def polarPower (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ t : ℝ) :=
  (polarData hη θ).functional (fun j => (polarData hη θ).s j ^ t)

theorem polar_power_form (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ t : ℝ) :
    let a := thermalPlus η ^ t
    let b := (1-thermalPlus η)^t
    polarPower hη θ t = meridian ((a+b)/2) ((a-b)/2*sin θ) ((a-b)/2*cos θ) := by
  let a := thermalPlus η ^ t
  let b := (1-thermalPlus η)^t
  have he : (fun j => (polarData hη θ).s j ^ t) = pairValues a b := by
    funext i
    fin_cases i
    · rfl
    · change (1/2-η/2)^t = (1-thermalPlus η)^t
      rw [thermalPlus,show (1:ℝ)-(1/2+η/2) = 1/2-η/2 by ring]
  have hh := frame_formula θ ((a+b)/2) ((a-b)/2)
  rw [show (a+b)/2+(a-b)/2 = a by ring,show (a+b)/2-(a-b)/2 = b by ring] at hh
  rw [polarPower,he]
  exact hh

theorem thermal_mem (hη : η ∈ Set.Ioo (0:ℝ) 1) : thermalPlus η ∈ Set.Ioo (0:ℝ) 1 := by
  unfold thermalPlus
  constructor <;> linarith [hη.1,hη.2]

theorem pure_polar_chernoff (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ) :
    IsGreatest ((fun t => -log (Q (polarPower hη θ t) north)) '' Set.Icc (0:ℝ) 1)
      (polarPureC η (cos θ)) := by
  have he : -log (Q (polarPower hη θ 1) north) = polarPureC η (cos θ) := by
    simp only [polarPower,rpow_one,Spectral.functional,rotate,← (polarData hη θ).eq,polar,Q,
      meridian_quad,Complex.ofReal_re,polarPureC]
    rw [show 1/2+η/2*cos θ = (1+η*cos θ)/2 by ring,
      log_div (by nlinarith [hη.1,hη.2,neg_one_le_cos θ] : 1+η*cos θ ≠ 0) (by norm_num)]
    ring
  refine ⟨⟨1,by simp,he⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rw [← he]
  refine neg_le_neg (log_le_log ?_ (Q_mono ((polarData hη θ).functional_mono ?_) _))
  · simp only [polarPower,rpow_one,Spectral.functional,rotate,← (polarData hη θ).eq]
    exact Q_positive (polar_pd hη θ) north_unit
  · intro j
    apply Real.rpow_le_rpow_of_exponent_ge (polar_eigen hη θ j) _ ht.2
    fin_cases j <;> simp [polarData,pairValues] <;> linarith [hη.1,hη.2]

theorem thermal_product (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ t : ℝ) :
    let a := thermalPlus η
    ((polarPower hη θ t * polarPower hη (-θ) (1-t)).trace).re =
      cos θ ^ 2 + (1-cos θ ^ 2) * (a^t*(1-a)^(1-t)+(1-a)^t*a^(1-t)) := by
  let a := thermalPlus η
  have ha : a^t * a^(1-t) = a := by rw [← Real.rpow_add (thermal_mem hη).1,add_sub_cancel,rpow_one]
  have hb : (1-a)^t * (1-a)^(1-t) = 1-a := by
    rw [← Real.rpow_add (sub_pos.mpr (thermal_mem hη).2),add_sub_cancel,rpow_one]
  simp only [polar_power_form,sin_neg,cos_neg,Matrix.trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp [meridian,-Complex.ofReal_sin,-Complex.ofReal_cos]
  have hh := Real.sin_sq_add_cos_sq θ
  linear_combination
    cos θ ^ 2 * ha + cos θ ^ 2 * hb -
    (a^t-(1-a)^t)*(a^(1-t)-(1-a)^(1-t))/2 * hh

theorem polar_mixed_chernoff (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ) :
    IsGreatest ((fun t => -log ((polarPower hη θ t * polarPower hη (-θ) (1-t)).trace).re) ''
      Set.Icc (0:ℝ) 1) (polarMixedC η (cos θ)) := by
  let a := thermalPlus η
  have ha : 0 < a := (thermal_mem hη).1
  have hb : 0 < 1-a := sub_pos.mpr (thermal_mem hη).2
  have he : √(1-η^2) = 2*√(a*(1-a)) := by
    rw [show 1-η^2 = 2^2 * (a*(1-a)) by unfold a thermalPlus; ring,
      sqrt_mul (by norm_num),sqrt_sq (by norm_num)]
  have hk := mixed_chernoff (thermal_mem hη)
  have hh : binaryD a - log 2 = -log (2*√(a*(1-a))) := by
    rw [binaryD,log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : √(a*(1-a)) ≠ 0),log_sqrt (by positivity)]
    ring
  refine ⟨?_,?_⟩
  · refine ⟨1/2,by constructor <;> norm_num,?_⟩
    dsimp only
    rw [thermal_product,polarMixedC,he]
    change -log (_ + _*(a^((1:ℝ)/2)*(1-a)^(1-1/2)+(1-a)^((1:ℝ)/2)*a^(1-1/2))) = _
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num,mul_comm ((1-a)^((1:ℝ)/2)),← two_mul,
      ← mul_rpow ha.le hb.le,sqrt_eq_rpow]
  rintro _ ⟨t,ht,rfl⟩
  have hu := hk.2 (Set.mem_image_of_mem _ ht)
  rw [mixedProfile,hh,neg_le_neg_iff] at hu
  have hp : 0 < 2*√(a*(1-a)) := by positivity
  have hm := (log_le_log_iff hp (by change 0 < a^t*(1-a)^(1-t)+(1-a)^t*a^(1-t); positivity)).mp hu
  have hc : 0 ≤ 1-cos θ ^ 2 := by nlinarith [sin_sq_add_cos_sq θ,sq_nonneg (sin θ)]
  dsimp only
  rw [thermal_product,polarMixedC,he,neg_le_neg_iff]
  apply log_le_log _ (add_le_add_right (mul_le_mul_of_nonneg_left hm hc) _)
  rcases hc.eq_or_lt with h|h
  · rw [← h,zero_mul,add_zero]; linarith
  positivity

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
