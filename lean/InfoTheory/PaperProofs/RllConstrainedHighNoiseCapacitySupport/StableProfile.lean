import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.NoiseScale

/-! Quadratic separation of the two profiles, and coercivity of the
scalar objective even where its profile integral is truncated. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Set
noncomputable section

structure StableProfile (F : ℝ → ℝ) (J : ℝ) : Prop extends ProfileData F J where
  gap : profileC J + 1/32 ≤ 2*J
  even : ∀ u, F (-u) = F u
  strong : MonotoneOn (fun u => F u-u^2/2) (Icc 0 1)

theorem stable_bec : StableProfile deficit (Real.log 2-1/2) := by
  refine ⟨profile_bec,by linarith [profileC_decimals.2.1,Real.log_two_gt_d9],?_,?_⟩
  · intro u
    simpa using deficit_phase u 1
  let g := fun u : ℝ => 1/2*Real.log ((1+u)/(1-u))-u
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc 0 1)
    (by unfold deficit; fun_prop) ?_ ?_
  · intro u hu
    rw [interior_Icc] at hu
    apply HasDerivAt.hasDerivWithinAt
    convert (deficit_deriv hu.1.le hu.2).sub ((hasDerivAt_pow 2 u).div_const 2) using 1
    unfold g
    norm_num
  intro u hu
  rw [interior_Icc] at hu
  have h := Real.sum_range_le_log_div hu.1.le hu.2 1
  unfold g
  exact sub_nonneg.mpr (by simpa using h)

theorem stable_bsc : StableProfile (fun u => u^2/2) (1/6) := by
  refine ⟨profile_bsc,by linarith [profileC_decimals.2.2.2],fun u => by ring,?_⟩
  intro x _ y _ _
  simp

variable {F : ℝ → ℝ} {J : ℝ}

lemma StableProfile.separation (hF : StableProfile F J) {b r : ℝ}
    (hb : 0 ≤ b) (hr : |r| ≤ 1) (he : b ≤ r ∨ b = 0) :
    F b + (r-b)^2/2 ≤ F r := by
  have main {x : ℝ} (h : b ≤ x) (hu : x ≤ 1) : F b + (x-b)^2/2 ≤ F x := by
    have hm := hF.strong ⟨hb,h.trans hu⟩ ⟨hb.trans h,hu⟩ h
    dsimp only at hm
    linarith [mul_nonneg hb (sub_nonneg.mpr h)]
  rcases he with h|h
  · exact main h ((le_abs_self _).trans hr)
  have hm := main (h.trans_le (abs_nonneg _)) hr
  rw [h,sub_zero,sq_abs] at hm
  rw [h,sub_zero]
  rcases le_total 0 r with hp|hn
  · rwa [abs_of_nonneg hp] at hm
  rwa [abs_of_nonpos hn,hF.even] at hm

lemma profile_stability (hF : StableProfile F J) {x s d : ℝ}
    (hx : 0 < x) (hs : s*x = 1) (hd : 0 ≤ d) :
    profileC J + (s*d-biasOpt J)^2/8 ≤ (s*d)^2/2 + x*profileArea F s d := by
  obtain ⟨hl,hu,hc,he⟩ := biasOpt_bounds J hF.lower hF.upper
  have hp : 0 < s := pos_of_mul_pos_left (by linarith only [hs] : 0 < s*x) hx.le
  let a := s*d
  have ha : 0 ≤ a := by unfold a; positivity
  have small (h : a ≤ 1/4) : profileC J + (a-biasOpt J)^2/8 ≤ 2*J := by
    have he' : (biasOpt J-a)^2 ≤ (1/2:ℝ)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith only [he',hF.gap]
  change profileC J + (a-biasOpt J)^2/8 ≤ a^2/2 + _
  unfold profileArea
  by_cases hz : d = 0
  · rw [ite_eq_left hz]
    have h1 : J ≤ F 1 := by
      have hi : IntervalIntegrable F MeasureTheory.volume 0 1 := by
        apply MonotoneOn.intervalIntegrable
        rw [uIcc_of_le zero_le_one]
        exact hF.mono
      have hh : (∫ u in (0:ℝ)..1, F u) ≤ ∫ _ in (0:ℝ)..1, F 1 := by
        refine intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
          fun u hmem => hF.mono hmem ⟨zero_le_one,le_rfl⟩ hmem.2
      simpa [hF.area, intervalIntegral.integral_const] using hh
    exact (small (by simp [a,hz])).trans (by
      linarith only [h1,sq_nonneg a,congrArg (fun z => z*F 1) hs])
  rw [ite_eq_right hz]
  have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm hz)
  have hpa : 0 < a := mul_pos hp hd'
  have heq : 2*a*x*(2*d)⁻¹ = 1 := by
    unfold a
    field_simp
    <;> linarith
  by_cases hb : 1-4*a ≤ 0
  · rw [max_eq_right hb,hF.area,he]
    apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
    linarith only [hc,congrArg (fun z => z*J) heq,
      mul_nonneg (sq_nonneg (a-biasOpt J))
        (show 0 ≤ 3*a/4+2*biasOpt J by linarith)]
  have hv := (lt_of_not_ge hb).le
  rw [max_eq_left hv]
  have ht := profile_tail F hF.mono hv (by linarith)
  rw [hF.area] at ht
  let T := ∫ u in 1-4*a..1, F u
  have hT : 4*a*J ≤ T := by unfold T; linarith only [ht]
  refine (small (by linarith)).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  change 2*a*(2*J) ≤ 2*a*(a^2/2 + x*((2*d)⁻¹ * T))
  linarith only [hT,congrArg (fun z => z*T) heq,show 0 ≤ a^3 by positivity]

end
run_cmd do
  for result in #[``stable_bec, ``stable_bsc, ``StableProfile.separation, ``profile_stability] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
