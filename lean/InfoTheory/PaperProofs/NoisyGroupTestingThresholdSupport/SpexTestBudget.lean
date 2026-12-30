import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexDimensions

/-! The single extra band costs only a factor 1+1/J. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Filter Topology

theorem choose_bands {β β' x : ℝ} (hb : 0 < β) (hb' : β < β') (hx : 0 < x) :
    ∃ J : ℕ, 0 < J ∧ β*x*(J+1:ℝ)*(1/(x*J)) < β' := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (β/(β'-β))
  have hj := (div_pos hb (sub_pos.mpr hb')).trans hJ
  have ht := (div_lt_iff₀ (sub_pos.mpr hb')).mp hJ
  refine ⟨J,by exact_mod_cast hj,?_⟩
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left ht hx]

theorem test_bound {b x : ℝ} (hb : 0 < b) (hx : 0 < x) {s J n k : ℕ}
    (hJ : 0 < J) (hs : 0 < s) (hk : (0:ℝ) < k) (hl : 0 < Real.log n) :
    (((repetitions b s n*s)*((J+1)*buckets x J k):ℕ):ℝ) ≤
      (b+s/Real.log n)*(J+1:ℝ)*(1/(x*J)+2/k)*k*Real.log n := by
  have hD : ((repetitions b s n:ℝ)*s) ≤ b*Real.log n+s := by
    have hh := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (show 0 ≤ b*Real.log n/s by positivity)).le (Nat.cast_nonneg s)
    rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul] at hh
    exact hh
  have hB : (buckets x J k:ℝ) ≤ k/(x*J)+2 := by
    unfold buckets
    push_cast
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ (k:ℝ)/(x*J) by positivity)]
  push_cast
  calc
    _ ≤ (b*Real.log n+s)*((J+1:ℝ)*(k/(x*J)+2)) := by gcongr
    _ = _ := by field_simp

theorem test_budget {θ b x β' : ℝ} (hθ : 0 < θ) (hb : 0 < b) (hx : 0 < x)
    {s J : ℕ} (hJ : 0 < J) (hs : 0 < s) (h : b*(J+1:ℝ)*(1/(x*J)) < β') :
    ∀ᶠ n : ℕ in atTop, let k := ⌊(n:ℝ)^θ⌋₊;
      (((repetitions b s n*s)*((J+1)*buckets x J k):ℕ):ℝ) ≤ β'*k*Real.log n := by
  let k (n : ℕ) := ⌊(n:ℝ)^θ⌋₊
  have hk : Tendsto (fun n : ℕ => (k n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => b+s/Real.log n) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).add
      ((tendsto_const_nhds (x := (s:ℝ))).div_atTop hl)
  have h₂ : Tendsto (fun n : ℕ => 1/(x*J)+2/(k n:ℝ)) atTop (𝓝 (1/(x*J))) := by
    simpa using (tendsto_const_nhds (x := 1/(x*J))).add
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hk)
  filter_upwards [hl.eventually_gt_atTop 0,hk.eventually_gt_atTop 0,
    ((h₁.mul_const (J+1:ℝ)).mul h₂).eventually_lt_const h] with n hlog hkn ht
  exact (test_bound hb hx hJ hs hkn hlog).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht.le hkn.le) hlog.le)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``choose_bands,``test_budget] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
