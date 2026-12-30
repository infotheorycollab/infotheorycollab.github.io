import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FixedKeyMetric

/-! Theorem 3(2). Scalar inversion at positive first-order throughput. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalZero_rate (D V ε : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => binaryRate D V ε (a * √n) / √n) atTop (𝓝 (a*D)) := by
  let b := √V * gaussQinv (1-ε)
  let j := if 0 < V then (1:ℝ)/2 else 0
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (√n) / √n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp ht
  have hc : Tendsto (fun n : ℕ => log a / √n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hh : Tendsto (fun n : ℕ => b * √a / √(√n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ht)
  have h := (hh.add ((hc.add hl).const_mul j)).const_add (a*D)
  rw [add_zero,mul_zero,add_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  change a*D + (b*√a/√(√n) + j*(log a/√n + log (√n)/√n)) =
    (D*(a*√n)+b*√(a*√n)+j*log (a*√n))/√n
  rw [sqrt_mul ha.le,log_mul ha.ne' (sqrt_pos.mpr hn').ne']
  have he : b*√a/√(√n) = b*√a*√(√n)/√n := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc (b * √a),
      mul_self_sqrt (sqrt_nonneg _)]
  rw [he]
  field_simp
  <;> ring

theorem equalZero_scale {D V ε A : ℝ} (hD : 0 < D) (ha : 0 < A) (C : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < -(√V * gaussQinv (1-ε)) * √A) :
    ∃ r < A*D, ∀ᶠ n : ℕ in atTop, ∀ m k : ℝ, r * √n ≤ m →
      (∀ x : ℝ, 1 ≤ x → m = binaryRate D V ε x → D*x ≤ k+m+C) →
      c * (n:ℝ)^(1/4:ℝ) ≤ k := by
  let b := -(√V * gaussQinv (1-ε))
  let j := if 0 < V then (1:ℝ)/2 else 0
  have hb : 0 < b := pos_of_mul_pos_left (hc.trans_lt hc') (sqrt_nonneg _)
  obtain ⟨t,ht,ht'⟩ := exists_between ((div_lt_iff₀ (sqrt_pos.mpr ha)).mpr hc')
  have ht0 : 0 < t := (div_nonneg hc (sqrt_nonneg _)).trans_lt ht
  obtain ⟨u,hu,hu'⟩ := exists_between ((div_lt_iff₀ ht0).mpr
    (show c < √A*t by rw [mul_comm]; exact (div_lt_iff₀ (sqrt_pos.mpr ha)).mp ht))
  have hu0 : 0 < u := (div_nonneg hc ht0.le).trans_lt hu
  have ha' : 0 < u^2 := by positivity
  have hua : u^2 < A := by nlinarith [sq_sqrt ha.le]
  obtain ⟨r,hr,hr'⟩ := exists_between (mul_lt_mul_of_pos_right hua hD)
  refine ⟨r,hr',?_⟩
  have hl : Tendsto (fun x : ℝ => log x / √x) atTop (𝓝 0) := by
    simp_rw [sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hC : Tendsto (fun x : ℝ => C / √x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h := (hl.const_mul j).add hC
  rw [mul_zero,add_zero] at h
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (sub_pos.mpr ht')))
  have htend : Tendsto (fun n : ℕ => u^2 * √n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha'
  filter_upwards [htend.eventually (eventually_ge_atTop (max 1 X)),eventually_gt_atTop 0,
    (equalZero_rate D V ε ha').eventually (gt_mem_nhds hr)] with n hn hp hrate m k hm hk
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  obtain ⟨x,hx,hxm⟩ := binaryRate_exists_ge hD h1
    (((div_lt_iff₀ (sqrt_pos.mpr hp')).mp hrate).le.trans hm)
  have hx' := h1.trans hx
  have hh := hX x (h2.trans hx)
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ (sqrt_pos.mpr (zero_lt_one.trans_le hx'))] at hh
  have he : t*√x ≤ k := by
    have h₁ := hk x hx' hxm
    unfold binaryRate at hxm
    unfold j at hh
    linarith only [hh,hxm,h₁]
  have hs : u*(n:ℝ)^(1/4:ℝ) ≤ √x := by
    have hq : √(√n) = (n:ℝ)^(1/4:ℝ) := by
      rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul hp'.le]; norm_num
    simpa only [sqrt_mul ha'.le,sqrt_sq hu0.le,hq] using sqrt_le_sqrt hx
  have hcu := (div_lt_iff₀ ht0).mp hu
  linarith only [mul_le_mul_of_nonneg_left hs ht0.le,he,
    mul_le_mul_of_nonneg_right hcu.le (show 0 ≤ (n:ℝ)^(1/4:ℝ) by positivity)]

end
open Lean in
run_cmd do
  for decl in [``equalZero_rate,
      ``equalZero_scale] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
