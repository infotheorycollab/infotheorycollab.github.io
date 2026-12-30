import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Weight

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



namespace Duo
variable {a : ℝ}

theorem power_zero {u : ℝ → ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) (ha : 0 < a) :
    Tendsto (fun t => (u t)^a) (𝓝[>] 0) (𝓝 0) := by
  simpa [Function.comp_def,Real.zero_rpow ha.ne'] using
    (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp hu

theorem power_neg {u : ℝ → ℝ} (hu : Tendsto u (𝓝[>] 0) atTop) (ha : a < 0) :
    Tendsto (fun t => (u t)^a) (𝓝[>] 0) (𝓝 0) := by
  simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp hu

theorem low_pos {t : ℝ} (ht : small t) : 0 < low t :=
  div_pos (mul_pos ht.1 (mul_pos (b_pos ht) (b_pos ht))) (c_pos ht)

theorem high_pos {t : ℝ} (ht : small t) : 0 < high t :=
  div_pos one_pos (mul_pos (pow_pos ht.1 _) (c_pos ht))

theorem power_cancel {u : ℝ → ℝ} (a : ℝ) (hu : ∀ t, small t → 0 < u t) :
    Tendsto (fun t => (u t)^(-a) * (u t)^a) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_small] with t ht
  rw [← Real.rpow_add (hu t ht),neg_add_cancel,Real.rpow_zero]

theorem negative_failure (ha : a < 0) : ¬Subadd (rawPower a) := by
  have he : a-1 < 0 := by linarith
  have hw := power_zero (limit_low.mono_right nhdsWithin_le_nhds) (neg_pos.mpr ha)
  have hd := hw.mul (power_neg limit_big he)
  have hr := hw.mul (power_neg limit_high he)
  rw [zero_mul] at hd
  exact weighted_obstruction (mul_pos_of_neg_of_neg ha he) hw
    (fun _ ht => Real.rpow_nonneg (low_pos ht).le _) hd
    (power_cancel a (fun _ ht => low_pos ht)) hr (by norm_num)

theorem big_high (ha : 1 < a) :
    Tendsto (fun t => (high t)^(-(a-1)) * (big t)^(a-1)) (𝓝[>] 0) (𝓝 0) := by
  have he := limit_t.mul limit_c
  rw [zero_mul] at he
  apply (power_zero he (sub_pos.mpr ha)).congr'
  filter_upwards [eventually_small] with t ht
  have ht' := ht.1
  have hc := c_pos ht
  have hb : 0 < big t := div_pos one_pos (pow_pos ht' _)
  rw [Real.rpow_neg (high_pos ht).le,mul_comm _ ((big t)^(a-1)),
    ← div_eq_mul_inv,← Real.div_rpow hb.le (high_pos ht).le]
  congr 1
  unfold big high
  field_simp

theorem large_failure (ha : 1 < a) : ¬Subadd (rawPower a) := by
  have ha' := zero_lt_one.trans ha
  have he := sub_pos.mpr ha
  have hw := power_neg limit_high (neg_neg_of_pos he)
  have hl := hw.mul (power_zero (limit_low.mono_right nhdsWithin_le_nhds) ha')
  exact weighted_obstruction (mul_pos ha' he) hw
    (fun _ ht => Real.rpow_nonneg (high_pos ht).le _) (big_high ha)
    hl (power_cancel _ (fun _ ht => high_pos ht)) (by norm_num)
end Duo

open Lean in
run_cmd do
  for n in #[``Duo.power_zero, ``Duo.power_neg, ``Duo.low_pos, ``Duo.high_pos, ``Duo.power_cancel, ``Duo.negative_failure, ``Duo.big_high, ``Duo.large_failure] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
