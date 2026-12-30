import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Bounds

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter MeasureTheory Set

theorem flag_endpoint :
    flagJ (49/36) (48/43) =
      12*√2*flagPrimitive (√(379/216)) / ((√(36/43))^3*√(379/216)) := by
  let x : ℝ := √(379/216)
  have hx : 0 < x := by unfold x; positivity
  let f := fun v : ℝ => 1 / (√2*√(8+v^2)*(√(8+v^2)+√6))
  have hf : Continuous f := by
    unfold f
    apply Continuous.div (g := fun v : ℝ => √2*√(8+v^2)*(√(8+v^2)+√6)) continuous_const
    · fun_prop
    · intro v
      positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := flagPrimitive) (f' := f) (a := (0:ℝ)) (b := x)
    (fun v _ => flag_deriv v) (hf.intervalIntegrable 0 x)
  have h₀ : flagPrimitive 0 = 0 := by simp [flagPrimitive]
  have eq (v : ℝ) : flagj (48/43 + (49/36 - 48/43)*v^2) (48/43) =
      (12*√2 / (√(36/43))^3) * f (x*v) := by
    have e : (48:ℝ)/43 + (49/36 - 48/43)*v^2 = 48/43 + (54/43 - 48/43)*(x*v)^2 := by
      rw [mul_pow, show x^2 = 379/216 by exact sq_sqrt (by norm_num)]
      ring
    rw [e]
    exact flag_scale _
  unfold flagJ
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left f hx.ne',
    mul_zero,mul_one,h,h₀,smul_eq_mul]
  unfold x
  ring

theorem endpoint_roots :
    (1.3246243352 < √(379/216) ∧ √(379/216) < 1.3246243353) ∧
    (3.1232402452 < √(8+(√(379/216))^2) ∧ √(8+(√(379/216))^2) < 3.1232402453) := by
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 379/216)]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals first
    | rw [lt_sqrt (by norm_num)]; norm_num
    | rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num

theorem endpoint_primitive :
    0.059565182 < flagPrimitive (√(379/216)) ∧
    flagPrimitive (√(379/216)) < 0.059565183 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,_⟩ := roots
  obtain ⟨⟨e,f⟩,⟨g,h⟩⟩ := endpoint_roots
  have pos : 0 < 2-√3 := by linarith
  let x : ℝ := √(379/216)
  have lo : 0.0596357287 ≤ (2-√3)*x / (√(8+x^2)+2*√2) := by
    unfold x
    calc
      _ ≤ (2-1.7320508075688772936:ℝ)*1.3246243352 /
          (3.1232402453 + 2*1.4142135623730950489) := by norm_num
      _ ≤ _ := by gcongr
  have hi : (2-√3)*x / (√(8+x^2)+2*√2) ≤ 0.0596357288 := by
    unfold x
    calc
      _ ≤ (2-1.7320508075688772935:ℝ)*1.3246243353 /
          (3.1232402452 + 2*1.4142135623730950488) := by gcongr
      _ ≤ _ := by norm_num
  constructor
  · apply lt_of_lt_of_le _ (arctan_le_arctan_iff.mpr lo)
    apply lt_of_lt_of_le _ (arctan_squeeze _ (by norm_num)).1
    norm_num [upperPoly]
  · apply lt_of_le_of_lt (arctan_le_arctan_iff.mpr hi)
    apply lt_of_le_of_lt (arctan_squeeze _ (by norm_num)).2
    norm_num [upperPoly]

theorem endpoint_J :
    0.9961962 < flagJ (49/36) (48/43) ∧ flagJ (49/36) (48/43) < 0.9961964 := by
  obtain ⟨⟨a,b⟩,_,⟨c,d⟩⟩ := roots
  obtain ⟨⟨e,f⟩,_⟩ := endpoint_roots
  obtain ⟨g,h⟩ := endpoint_primitive
  have pos : 0 < flagPrimitive (√(379/216)) := by linarith
  rw [flag_endpoint]
  constructor
  · calc
      _ < 12*(1.4142135623730950488:ℝ)*0.059565182 /
        (0.9149914219956279981^3*1.3246243353) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 12*(1.4142135623730950489:ℝ)*0.059565183 /
        (0.9149914219956279980^3*1.3246243352) := by gcongr
      _ < _ := by norm_num

theorem endpoint_small_j :
    0.90002958 < flagj (49/36) (48/43) ∧ flagj (49/36) (48/43) < 0.90002959 := by
  obtain ⟨a,b⟩ := roots.2.2
  unfold flagj
  rw [show (49:ℝ)/36 = (7/6)^2 by norm_num, sqrt_sq (by norm_num),
      show (3:ℝ)*(48/43)/4 = 36/43 by norm_num]
  constructor
  · calc
      _ < (2:ℝ)/(7/6*0.9149914219956279981*(7/6+0.9149914219956279981)) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (2:ℝ)/(7/6*0.9149914219956279980*(7/6+0.9149914219956279980)) := by gcongr
      _ < _ := by norm_num

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
