import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderBec

/-! Eliminate the finite-window tolerances and optimize the resulting
lower bound. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

lemma short_area_limit {a C J : ℝ} (ha : 0 ≤ a)
    (h : ∀ c B δ : ℝ, 0 < c → 2*a < c → 0 < B → 0 < δ →
      J ≤ 1/(B*c)+c*(C-a^2/2+(B+1)*δ)) :
    J ≤ 2*a*(C-a^2/2) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h1 (c B : ℝ) (hc : 0 < c) (hc' : 2*a < c) (hb : 0 < B) :
      J ≤ 1/(B*c)+c*(C-a^2/2) := by
    have ht := (((hx.const_mul (B+1)).const_add (C-a^2/2)).const_mul c).const_add (1/(B*c))
    rw [mul_zero,add_zero] at ht
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with δ hd
    exact h c B δ hc hc' hb hd
  have h2 (c : ℝ) (hc : 0 < c) (hc' : 2*a < c) :
      J ≤ c*(C-a^2/2) := by
    have ht := ((tendsto_const_nhds (x := 1/c)).div_atTop
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).add_const (c*(C-a^2/2))
    rw [zero_add] at ht
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    change J ≤ (1/c)/B+c*(C-a^2/2)
    rw [show (1/c)/B = 1/(B*c) by field_simp]
    exact h1 c B hc hc' hB
  have ht := (hx.const_add (2*a)).mul_const (C-a^2/2)
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  exact h2 _ (by linarith) (by linarith)

lemma short_minimum {J a C : ℝ} (hj : 0 < J) (ha : 0 ≤ a)
    (h : J ≤ 2*a*(C-a^2/2)) :
    0 < a ∧ a^2/2+J/(2*a) ≤ C ∧ profileC J ≤ C := by
  have hp : 0 < a := ha.lt_of_ne (by intro he; rw [← he] at h; linarith)
  have he : a^2/2+J/(2*a) ≤ C := by
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hp,he,?_⟩
  obtain ⟨hb,hu⟩ := short_optimum hj
  have h3 : (biasOpt J)^3 = J/2 := by
    unfold biasOpt
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ J/2)]
    norm_num
  rw [hu]
  apply le_trans _ he
  apply le_of_mul_le_mul_left _ (show 0 < 2*a*biasOpt J by positivity)
  have h4 := mul_nonneg (sq_nonneg (a-biasOpt J)) (show 0 ≤ biasOpt J*(a+2*biasOpt J)
    by positivity)
  field_simp
  linarith only [h4,congrArg (fun x => x*a) h3,congrArg (fun x => x*biasOpt J) h3]

end
run_cmd do
  for result in #[``short_area_limit, ``short_minimum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
