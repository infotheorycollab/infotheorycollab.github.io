import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.GlobalKLWord

/-! Theorem 3(3). Scalar threshold estimates for the binary likelihood-union test. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem globalKL_inverse {D : ℝ} (hD : 0 < D) (V ε : ℝ) :
    ∃ H > 0, ∀ᶠ m : ℝ in atTop, ∃ x ≥ 1, m = binaryRate D V ε x ∧
      m ≤ D*x + H*√m := by
  let b := √V * gaussQinv (1-ε)
  let H := (|b| + 1)/√D
  have hH : 0 < H := by unfold H; positivity
  refine ⟨H,hH,?_⟩
  filter_upwards [eventually_ge_atTop (binaryRate D V ε 1)] with m hm
  obtain ⟨x,hx,hxm⟩ := binaryRate_exists_ge hD le_rfl hm
  refine ⟨x,hx,hxm,?_⟩
  by_cases h : m ≤ D*x
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg hH.le (sqrt_nonneg _)))
  have h1 : 0 < x := by linarith
  have hs := log_le_sub_one_of_pos (sqrt_pos.mpr h1)
  rw [log_sqrt h1.le] at hs
  have hl : (if 0 < V then (1:ℝ)/2 else 0) * log x ≤ √x := by
    split <;> linarith [sqrt_nonneg x]
  have hh : m ≤ D*x + (|b|+1)*√x := by
    change m = D*x+b*√x+(if 0 < V then (1:ℝ)/2 else 0) * log x at hxm
    linarith only [hxm,hl,mul_le_mul_of_nonneg_right (le_abs_self b) (sqrt_nonneg x)]
  refine hh.trans (add_le_add le_rfl ?_)
  have hroot := sqrt_le_sqrt (not_le.mp h).le
  rw [sqrt_mul hD.le] at hroot
  refine le_trans (b := H * (√D * √x)) ?_ (mul_le_mul_of_nonneg_left hroot hH.le)
  rw [← mul_assoc,show H * √D = |b|+1 from div_mul_cancel₀ _ (sqrt_pos.mpr hD).ne']

theorem globalKL_cutoff {D V H c : ℝ} (hD : 0 < D) (hv : 0 < V)
    (hH : 0 < H) (hc : 0 < c) (hc' : c < 1) :
    ∃ t ∈ Set.Ioo c 1, ∃ r > 0, ∀ᶠ m : ℝ in atTop, ∀ w : ℝ,
      m ≤ D*w+H*√m →
      0 < w ∧ r*√m ≤ √(w*V) ∧
      c*√(V/D*m*log m)+m+√m ≤ D*w + √(w*V)*(t*√(log m)) := by
  obtain ⟨t,hct,ht⟩ := exists_between hc'
  have ht0 := hc.trans hct
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between ((div_lt_one ht0).mpr hct)
  have hρ0 := (div_pos hc ht0).trans hρ
  let r := ρ * √(V/D)
  have hr : 0 < r := by unfold r; positivity
  have hg : 0 < r*t - c*√(V/D) := by
    have h := (div_lt_iff₀ ht0).mp hρ
    unfold r
    linarith only [mul_lt_mul_of_pos_right h (show 0 < √(V/D) by positivity)]
  have hp : 0 < 1-ρ^2 := by nlinarith
  refine ⟨t,⟨hct,ht⟩,r,hr,?_⟩
  have htend : Tendsto (fun m : ℝ => √(log m)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop 1,Real.tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop (H/(1-ρ^2))),htend.eventually (eventually_ge_atTop ((H+1)/(r*t-c*√(V/D))))]
    with m hm h1 h2 w hw
  have hm0 := zero_lt_one.trans_le hm
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp h1) (sqrt_nonneg m)
  have hl : ρ^2*m ≤ D*w := by
    rw [mul_right_comm,← pow_two,sq_sqrt hm0.le] at hh
    linarith only [hh,hw]
  have hw0 : 0 < w := pos_of_mul_pos_right ((show 0 < ρ^2*m by positivity).trans_le hl) hD.le
  have hroot : r*√m ≤ √(w*V) := by
    apply (le_sqrt (by positivity) (by positivity)).mpr
    unfold r
    rw [mul_pow,mul_pow,sq_sqrt hm0.le,sq_sqrt (by positivity)]
    field_simp
    <;> linarith only [hl]
  refine ⟨hw0,hroot,?_⟩
  rw [sqrt_mul (by positivity),sqrt_mul (by positivity)]
  have hmin := mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp h2) (sqrt_nonneg m)
  linarith only [hmin,hw,mul_le_mul_of_nonneg_right hroot
    (show 0 ≤ t*√(log m) by positivity)]

end
open Lean in
run_cmd do
  for decl in [``globalKL_inverse,
      ``globalKL_cutoff] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
