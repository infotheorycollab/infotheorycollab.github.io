import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.SublinearLists

/-! Converting a square-root log-radius scale into the estimates for corrections. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Asymptotics
open scoped Topology Asymptotics

theorem log_radius_sublinear_of_sqrt_scale {d w : ℕ → ℕ} {c : ℝ}
    (hd : Tendsto d atTop atTop)
    (hc : Tendsto (fun i => binaryLog ((2:ℝ)^(d i)/w i)/Real.sqrt (d i)) atTop (𝓝 c)) :
    (fun i => binaryLog ((((2:ℕ)^(d i):ℕ):ℝ)/w i)) =o[atTop]
      (fun i => binaryLog (((2:ℕ)^(d i):ℕ):ℝ)) := by
  have hsqrt : Tendsto (fun i => Real.sqrt (d i:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hd)
  have hInv : Tendsto (fun i => 1/Real.sqrt (d i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have h := hc.mul hInv
  simp only [mul_zero] at h
  have hLog (i : ℕ) : binaryLog (((2:ℕ)^(d i):ℕ):ℝ) = (d i:ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,binaryLog_rpow_two]
  refine isLittleO_of_tendsto' ?_ (h.congr' (Eventually.of_forall fun i => ?_))
  · filter_upwards [hd.eventually_ge_atTop 1] with i hi hz
    rw [hLog] at hz
    have hp : 0 < (d i:ℝ) := by exact_mod_cast (show 0 < d i by omega)
    exact (hp.ne' hz).elim
  · dsimp only
    rw [hLog,Nat.cast_pow,Nat.cast_ofNat,div_mul_div_comm,mul_one,← pow_two,
      Real.sq_sqrt (Nat.cast_nonneg (d i))]

/-- A positive square-root logarithmic scale forces the relative
weight to vanish. -/
theorem radius_tendsto_zero_of_positive_sqrt_scale {d w : ℕ → ℕ} {c : ℝ}
    (hd : Tendsto d atTop atTop) (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hscale : Tendsto (fun i => binaryLog ((2:ℝ)^(d i)/w i)/Real.sqrt (d i)) atTop (𝓝 c)) :
    Tendsto (fun i => (w i:ℝ)/(2:ℝ)^(d i)) atTop (𝓝 0) := by
  let L (i : ℕ) := binaryLog ((2:ℝ)^(d i)/w i)
  have hsqrt : Tendsto (fun i => Real.sqrt (d i:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hd)
  have hl : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [hd.eventually_ge_atTop 1,hsqrt.eventually_ge_atTop (B/(c/2)),
      hscale.eventually (eventually_ge_nhds (half_lt_self hc))] with i hi hs hq
    have hpos : 0 < Real.sqrt (d i:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hi)
    have h₁ := (div_le_iff₀ (half_pos hc)).1 hs
    have h₂ := (le_div_iff₀ hpos).1 hq
    exact (by simpa only [mul_comm] using h₁ : B ≤ (c/2)*Real.sqrt (d i:ℝ)).trans h₂
  have ht : Tendsto (fun i => (2:ℝ)^(L i)) atTop atTop := by
    exact (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hl
  refine ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht).congr' ?_
  refine Eventually.of_forall fun i => ?_
  have hw₀ : 0 < (w i:ℝ) := by exact_mod_cast hw i
  dsimp [L]
  rw [two_rpow_binaryLog (div_pos (by positivity) hw₀),one_div_div]

/-- The additive loss from rounding and the valuation-one gadget,
measured relative to the target weight, tends to zero. -/
theorem shrinking_correction_fraction_tendsto {d w : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hw : ∀ i, 0 < w i)
    (hs : (fun i => binaryLog ((((2:ℕ)^(d i):ℕ):ℝ)/w i)) =o[atTop]
      (fun i => binaryLog (((2:ℕ)^(d i):ℕ):ℝ))) :
    Tendsto (fun i =>
      (4/(2:ℝ)^(d i)+3/(2:ℝ)^((d i:ℝ)/7))/((w i:ℝ)/(2:ℝ)^(d i))) atTop (𝓝 0) := by
  have hPow : Tendsto (fun i => (2:ℕ)^(d i)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).comp hd
  have hδ := relative_radius_power_tendsto hPow hw hs (by norm_num : (0:ℝ)<1/7)
  have h := hδ.const_mul 7
  simp only [mul_zero] at h
  have hBound : ∀ᶠ i in atTop,
      (4/(2:ℝ)^(d i)+3/(2:ℝ)^((d i:ℝ)/7))/((w i:ℝ)/(2:ℝ)^(d i)) ≤
        7*((((2:ℕ)^(d i):ℕ):ℝ)/w i*((((2:ℕ)^(d i):ℕ):ℝ)^(-(1/7):ℝ))) := by
    refine Eventually.of_forall fun i => ?_
    have hw₀ : 0 < (w i:ℝ) := by exact_mod_cast hw i
    have hn₀ : 0 < (2:ℝ)^(d i) := by positivity
    let A := (2:ℝ)^((d i:ℝ)/7)
    have hA₀ : 0 < A := by dsimp [A]; positivity
    have hA : A ≤ (2:ℝ)^(d i) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(Nat.cast_nonneg (d i) : 0 ≤ (d i:ℝ))])
    have he : (((2:ℕ)^(d i):ℕ):ℝ)^(-(1/7):ℝ) = 1/A := by
      rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
        show (d i:ℝ)*(-(1/7):ℝ) = -((d i:ℝ)/7) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      exact (one_div _).symm
    rw [he,Nat.cast_pow,Nat.cast_ofNat]
    calc
      (4/(2:ℝ)^(d i)+3/A)/((w i:ℝ)/(2:ℝ)^(d i)) ≤ (7/A)/((w i:ℝ)/(2:ℝ)^(d i)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) hA₀ hA
        rw [show (7 : ℝ) / A = 4 / A + 3 / A by ring]
        linarith
      _ = _ := by field_simp <;> ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun i => by positivity) hBound

open Lean in
run_cmd do
  for name in #[``log_radius_sublinear_of_sqrt_scale,
      ``radius_tendsto_zero_of_positive_sqrt_scale, ``shrinking_correction_fraction_tendsto] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
