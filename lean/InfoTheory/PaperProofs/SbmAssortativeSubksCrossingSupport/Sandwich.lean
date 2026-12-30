import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Cells

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} {c k x : ℝ}

lemma cell_limit (hq : 3 ≤ q) (hc : 0 ≤ c) (hx : x ∈ Icc (0:ℝ) 1)
    {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      ∫ v in grid h j..grid h (j+1), expPay q c (h/ε) x v) atTop (𝓝 (meanR q c (h/ε) x)) := by
  have ht : Tendsto (grid h) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hh
  apply (intervalIntegral_tendsto_integral_Ioi 0 (expPay_int hq hc (div_pos hh hε) hx) ht).congr'
  filter_upwards with n
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := grid h)
    (fun j _ => (expPay_cont (k := h/ε) hq hc hx).intervalIntegrable (μ := volume) _ _)]
  simp [grid]

lemma cell_sandwich (hq : 3 ≤ q) (hc : 0 ≤ c) (hx : x ∈ Icc (0:ℝ) 1)
    {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    (1-exp (-h))*pathR q c (exp (-h)) (exp (-ε)) x ≤ meanR q c (h/ε) x ∧
    meanR q c (h/ε) x ≤ (1-exp (-h))*(1+exp (-h)*pathR q c (exp (-h)) (exp (-ε)) x) := by
  let p := exp (-h)
  let t := exp (-ε)
  have hp := (exp_pos (-h)).le
  have ht := unit_domain hq (show t ∈ Icc (0:ℝ) 1 from
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩)
  have H : HasSum (fun j : ℕ => p^j * R q c (t^(j+1)) x) (pathR q c p t x) :=
    (pathR_summable hq hc hp (exp_lt_one_iff.mpr (by linarith)) ht hx).hasSum
  have H' : HasSum (fun j : ℕ => p^j * R q c (t^j) x) (1+p*pathR q c p t x) := by
    rw [← hasSum_nat_add_iff' 1]
    have he : R q c 1 x = 1 := by
      simp [R,div_self (H_offset_pos hq hc (unit_domain hq hx)).ne']
    simpa only [Finset.sum_range_one,pow_zero,one_mul,he,add_sub_cancel_left,pow_succ' p,
      mul_assoc] using H.mul_left p
  have hi := cell_limit hq hc hx hh hε
  exact ⟨le_of_tendsto_of_tendsto ((H.mul_left (1-p)).tendsto_sum_nat) hi
    (Eventually.of_forall fun n => Finset.sum_le_sum fun j _ => (cell_bounds hq hc hx hh hε j).1),
    le_of_tendsto_of_tendsto hi ((H'.mul_left (1-p)).tendsto_sum_nat)
    (Eventually.of_forall fun n => Finset.sum_le_sum fun j _ => (cell_bounds hq hc hx hh hε j).2)⟩

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
