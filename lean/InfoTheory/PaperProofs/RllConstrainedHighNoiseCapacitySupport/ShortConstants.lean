import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortChannels

/-! Outward decimal enclosures in Theorem 3, in nats. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

lemma short_cube_bound {J a b l u : ℝ} (ha : 0 < a) (hl : a ≤ J) (hu : J ≤ b)
    (h1 : l^3 < 27/32*a^2) (h2 : 27/32*b^2 < u^3) :
    l < profileC J ∧ profileC J < u := by
  have hj : 0 < J := ha.trans_le hl
  have he : (profileC J)^3 = 27/32*J^2 := by
    unfold profileC
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ J/2)]
    norm_num
    ring
  have hm : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (show Odd 3 from ⟨1,rfl⟩)
  constructor
  · apply hm.lt_iff_lt.mp
    change l^3 < (profileC J)^3
    rw [he]
    linarith only [h1,pow_le_pow_left₀ ha.le hl 2]
  apply hm.lt_iff_lt.mp
  change (profileC J)^3 < u^3
  rw [he]
  linarith only [h2,pow_le_pow_left₀ hj.le hu 2]

theorem short_constants :
    0.406270 < profileC erasureArea ∧ profileC erasureArea < 0.406271 ∧
    profileC (1/4) = 3/8 ∧
    0.090530 < profileC erasureArea-profileC (Real.log 2-1/2) ∧
      profileC erasureArea-profileC (Real.log 2-1/2) < 0.090531 ∧
    0.088821 < profileC (1/4)-profileC (1/6) ∧
      profileC (1/4)-profileC (1/6) < 0.088822 := by
  have he : profileC (1/4) = 3/8 := by
    obtain ⟨_,_,hc,hd⟩ := biasOpt_bounds (1/4) (by norm_num) le_rfl
    have hb : biasOpt (1/4) = 1/2 := by
      apply (Odd.strictMono_pow (show Odd 3 from ⟨1,rfl⟩)).injective
      change biasOpt (1/4)^3 = (1/2:ℝ)^3
      rw [hc]
      norm_num
    rw [hd,hb]
    norm_num
  have h1 : 0.281913663 ≤ erasureArea := by
    unfold erasureArea
    linarith only [Real.log_two_gt_d9,pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2]
  have h2 : erasureArea ≤ 0.281913665 := by
    unfold erasureArea
    linarith only [Real.log_two_lt_d9,pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 3.14159265358979323846) Real.pi_gt_d20.le 2]
  obtain ⟨h3,h4⟩ := short_cube_bound (l := 0.40627055) (u := 0.40627056)
    (by norm_num) h1 h2 (by norm_num) (by norm_num)
  obtain ⟨h5,h6⟩ := short_cube_bound (l := 0.31574041) (u := 0.31574042)
    (J := Real.log 2-1/2) (a := 0.1931471803) (b := 0.1931471808)
    (by norm_num) (by linarith [Real.log_two_gt_d9]) (by linarith [Real.log_two_lt_d9])
    (by norm_num) (by norm_num)
  obtain ⟨h7,h8⟩ := profileC_decimals.2.2
  refine ⟨?_,?_,he,?_,?_,?_,?_⟩ <;> linarith

end
run_cmd do
  for result in #[``short_cube_bound, ``short_constants] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
