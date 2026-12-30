import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ExponentialArea

/-! A finite lower staircase inequality for the short-memory converse.
The area of the missing tail is bounded by Bernoulli's inequality. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Set Finset
noncomputable section

structure ShortProfile (F : ℝ → ℝ) (J : ℝ) : Prop where
  cont : Continuous F
  nonneg : ∀ x, 0 ≤ F x
  mono : MonotoneOn F (Icc 0 1)
  one : F 1 ≤ 1
  slope : MonotoneOn (fun x => F x/x) (Icc 0 1)
  area : (∫ x in (0:ℝ)..1, F x/x) = J

theorem short_bec : ShortProfile deficit (Real.log 2-Real.pi^2/24) :=
  ⟨by unfold deficit; fun_prop,profile_bec.nonneg,profile_bec.mono,
    profile_bec.one,deficit_slope_mono,exponential_area⟩

theorem short_bsc : ShortProfile (fun x => x^2/2) (1/4) := by
  have he : (fun x : ℝ => x^2/2/x) = fun x => x/2 := by
    funext x
    by_cases h : x = 0
    · simp [h]
    field_simp
  refine ⟨by fun_prop,profile_bsc.nonneg,profile_bsc.mono,profile_bsc.one,?_,?_⟩
  · rw [he]
    exact fun _ _ _ _ h => div_le_div_of_nonneg_right h (by norm_num)
  rw [he,intervalIntegral.integral_div,integral_id]
  norm_num

variable {F : ℝ → ℝ} {J : ℝ} (hF : ShortProfile F J)

include hF

lemma ShortProfile.slope_integrable {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    IntervalIntegrable (fun u => F u/u) volume x y := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le hxy]
  exact hF.slope.mono (Icc_subset_Icc hx hy)

lemma ShortProfile.geometric {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) (K : ℕ) :
    J ≤ a^K+(1-a)*∑ j ∈ range K, F (a^j) := by
  let A := fun x : ℝ => ∫ u in (0:ℝ)..x, F u/u
  have h1 (j : ℕ) : A (a^j)-A (a^(j+1)) ≤ (1-a)*F (a^j) := by
    let x := a^j
    let y := a^(j+1)
    have hx : 0 < x := by unfold x; positivity
    have hy : 0 < y := by unfold y; positivity
    have hu' : x ≤ 1 := pow_le_one₀ ha.le hu
    have he : y = x*a := pow_succ _ _
    have hxy : y ≤ x := he.trans_le (mul_le_of_le_one_right hx.le hu)
    have ht := intervalIntegral.integral_add_adjacent_intervals
      (hF.slope_integrable le_rfl hy.le (hxy.trans hu')) (hF.slope_integrable hy.le hxy hu')
    change A y + _ = A x at ht
    change A x-A y ≤ (1-a)*F x
    rw [← ht,add_sub_cancel_left]
    calc
      _ ≤ ∫ _u in y..x, F x/x := by
        apply intervalIntegral.integral_mono_on hxy (hF.slope_integrable hy.le hxy hu')
          intervalIntegrable_const
        exact fun z hz => hF.slope ⟨hy.le.trans hz.1,hz.2.trans hu'⟩ ⟨hx.le,hu'⟩ hz.2
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,he]; field_simp
  have h2 := sum_le_sum (s := range K) (fun i _ => h1 i)
  rw [sum_range_sub' (fun i => A (a^i)),pow_zero,← mul_sum] at h2
  have h3 : A (a^K) ≤ a^K := by
    have hh := pow_le_one₀ ha.le hu (n := K)
    calc
      _ ≤ ∫ _u in (0:ℝ)..a^K, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on (by positivity)
          (hF.slope_integrable le_rfl (by positivity) hh) intervalIntegrable_const
        intro x hx
        exact (hF.slope ⟨hx.1,hx.2.trans hh⟩ ⟨zero_le_one,le_rfl⟩
          (hx.2.trans hh)).trans (by simpa using hF.one)
      _ = _ := by simp
  have h4 : A 1 = J := hF.area
  linarith only [h2,h3,h4]

omit hF in
lemma geometric_tail {c B x : ℝ} (hc : 0 < c) (hb : 0 < B) (hx : 0 < x)
    (hs : c*x < 1) {K : ℕ} (hk : B ≤ K*x) : (1-c*x)^K ≤ 1/(B*c) := by
  have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ c*x by nlinarith) K
  have h2 : B*c ≤ (1+c*x)^K := by linarith [mul_le_mul_of_nonneg_right hk hc.le]
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr hs.le) _)).trans
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith [sq_nonneg (c*x)])

end
run_cmd do
  for result in #[``short_bec, ``short_bsc, ``ShortProfile.slope_integrable, ``ShortProfile.geometric,
      ``geometric_tail] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
