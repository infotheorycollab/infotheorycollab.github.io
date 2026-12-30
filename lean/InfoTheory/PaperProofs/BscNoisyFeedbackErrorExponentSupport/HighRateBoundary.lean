import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ClosedRate
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.StraightTilt
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SphereDerivative
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.HighRateCode
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CriticalIdentity

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology
variable {p q R t ε : ℝ}

/-- At zero suffix length, the list converse gives a uniform factor 1/4.
Pass to a boundary crossover at fixed blocklength before taking the limit. -/
theorem high_finite (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2)
    (ht : 0 < t ∧ t < 1) (he : 0 < ε) (hl : 0 < t-ε) (hu : t+ε < 1)
    {m M : ℕ} (hM : 0 < M) (hc : exp (m*likelihoodBudget t (1/2) ε) * 2 ≤ M/4)
    (hs : exp (-(m:ℝ)*(2*ε^2)) ≤ 1/8) :
    1/4 * exp (-(m:ℝ)*likelihoodBudget t p ε) ≤ noisyMinError p q m M := by
  obtain ⟨E,D,hD⟩ := noisy_attained (n:=m) hM p q
  rw [hD]
  have hh (r : ℝ) (hq' : 0 < r ∧ r < 1/2) :
      1/4 * exp (-(m:ℝ)*likelihoodBudget t p ε) ≤ noisyAvgError p r E D := by
    have h₀ := noisy_error_lower (n:=0) (m:=2) hp hq' (by decide)
    simp only [pow_zero,mul_one] at h₀
    have h₂ := finite_straight (m:=m) (l:=0) hp ht hq' he hl hu hM (by simpa using hc) hs
    exact (mul_le_mul_of_nonneg_right (show (1:ℝ)/4 ≤ noisyMinError p r 0 2 / 2 by linarith)
      (exp_pos _).le).trans (h₂.trans (noisyMin_le_code E D))

  rcases hq.2.eq_or_lt with h|h
  · apply ge_of_tendsto ((code_continuous p E D).continuousWithinAt
      (s:=Set.Iio q) (x:=q)).tendsto
    have h₀ : 0 < q := by linarith
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds h₀)] with r hr hr'
    exact hh r ⟨hr',lt_of_lt_of_eq hr h⟩
  · apply ge_of_tendsto ((code_continuous p E D).continuousWithinAt
      (s:=Set.Ioi q) (x:=q)).tendsto
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds h)] with r hr hr'
    exact hh r ⟨hq.1.trans_lt hr,hr'⟩

theorem high_inside (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2)
    (hR : 0 < R) (ht : 0 < t ∧ t < 1)
    (he : 0 < ε) (hl : 0 < t-ε) (hu : t+ε < 1)
    (hc : likelihoodBudget t (1/2) ε < R) :
    upperExponent p q (rateMessages R) ≤ likelihoodBudget t p ε := by
  let D := likelihoodBudget t p ε
  have hc₀ : 0 ≤ likelihoodBudget t (1/2) ε :=
    add_nonneg (le_trans (by positivity)
      (bern_pinsker ⟨ht.1.le,ht.2.le⟩ (by norm_num : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1)))
      (mul_nonneg he.le (abs_nonneg _))
  have hv : Tendsto (fun n : ℕ => D+log 4/n) atTop (𝓝 D) := by
    simpa using (tendsto_const_nhds (x:=D)).add
      ((tendsto_const_nhds (x:=log 4)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hb := (closed_bounded hp hq (eventually_rate_two hR)).1
  refine (limsup_le_limsup ?_ hb.isCoboundedUnder_le hv.isBoundedUnder_le).trans_eq hv.limsup_eq
  filter_upwards [eventually_gt_atTop 0,straight_prefix_count
    (show 0 < (1:ℝ) ∧ 1 ≤ (1:ℝ) from ⟨zero_lt_one,le_rfl⟩) hc₀ (by simpa using hc),
    straight_prefix_tail zero_lt_one he] with n hn h₁ h₂
  have hM := (rate_count hR hn).1
  have h₃ := high_finite (m:=n) (M:=rateMessages R n) hp hq ht he hl hu
    (by omega) (by simpa using h₁) (by simpa using h₂)
  have h₄ := log_le_log (by positivity) h₃
  rw [log_mul (by norm_num) (exp_pos _).ne',one_div,log_inv,log_exp] at h₄
  change blockExponent p q n (rateMessages R n) ≤ D+log 4/n
  have hn' : 0 < (n:ℝ) := by positivity
  rw [blockExponent,div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
  unfold D
  linarith only [h₄]

end
open Lean Elab Command in
run_cmd do
  for result in #[``high_finite,``high_inside] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology
variable {p q R t : ℝ}

theorem closed_tilt (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2)
    (hR : 0 < R) (ht : 0 < t ∧ t < 1) (hc : gvRate t < R) :
    upperExponent p q (rateMessages R) ≤ bernCost t p := by
  have hh (v : ℝ) : Tendsto (fun ε => likelihoodBudget t v ε)
      (𝓝[>] 0) (𝓝 (bernCost t v)) := by
    have h : Continuous (fun ε => likelihoodBudget t v ε) := by
      unfold likelihoodBudget
      fun_prop
    simpa [likelihoodBudget] using (h.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).tendsto
  apply ge_of_tendsto (hh p)
  have hi : Set.Iio (min t (1-t)) ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds
    (Iio_mem_nhds (lt_min ht.1 (sub_pos.mpr ht.2)))
  rw [← cost_fair] at hc
  filter_upwards [self_mem_nhdsWithin,hi,(hh (1/2)).eventually (gt_mem_nhds hc)] with ε he h h'
  obtain ⟨hl,hu⟩ := lt_min_iff.mp (show ε < min t (1-t) from h)
  exact high_inside hp hq hR ht he (sub_pos.mpr hl) (by linarith) h'

theorem closed_sphere (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2)
    (hR : 0 < R ∧ R < gvRate p) :
    upperExponent p q (rateMessages R) ≤ sphereRate p R := by
  obtain ⟨hd,he⟩ := sphere_root hp hR
  let d := sphereRoot p R
  apply ge_of_tendsto ((cost_continuous p).continuousWithinAt (s:=Set.Ioi d) (x:=d)).tendsto
  have hi : Set.Iio ((1:ℝ)/2) ∈ 𝓝[>] d := nhdsWithin_le_nhds (Iio_mem_nhds hd.2)
  filter_upwards [self_mem_nhdsWithin,hi] with t ht ht'
  have ht₀ : d < t := ht
  have ht₁ : t < 1/2 := ht'
  have hh := gv_strict (hp.1.trans hd.1) ht₀ ht₁.le
  exact closed_tilt hp hq hR.1 ⟨(hp.1.trans hd.1).trans ht₀,by linarith⟩ (hh.trans_eq he)

end
open Lean Elab Command in
run_cmd do
  for result in #[``closed_tilt,``closed_sphere] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology
variable {p q R : ℝ}

theorem critical_bias_slope (hp : 0 < p ∧ p < 1/2) :
    (0 < criticalBias p ∧ criticalBias p < 1/2) ∧
      gvSlope p = 2*gvSlope (criticalBias p) := by
  have h₀ := hp.1
  have h₁ : 0 < 1-p := by linarith [hp.2]
  have hh : sqrt p < sqrt (1-p) := sqrt_lt_sqrt h₀.le (by linarith [hp.2])
  have hd : 0 < sqrt p+sqrt (1-p) := by positivity
  refine ⟨⟨div_pos (sqrt_pos.mpr h₀) hd,(div_lt_iff₀ hd).mpr (by linarith)⟩,?_⟩
  have he : (1-criticalBias p)/criticalBias p = sqrt ((1-p)/p) := by
    rw [sqrt_div h₁.le]
    unfold criticalBias
    field_simp
    ring
  unfold gvSlope
  rw [he,log_sqrt (div_pos h₁ h₀).le]
  ring

theorem high_rate_lower (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2)
    (hR : criticalRate p ≤ R ∧ R < gvRate p) :
    sphereRate p R ≤ asymptoticExponent false p q (rateMessages R) := by
  obtain ⟨hc,hs⟩ := critical_bias_slope hp
  have hR₀ : 0 < R := (gv_positive hc).trans_le hR.1
  obtain ⟨hd,he⟩ := sphere_root hp (show R ∈ Set.Ioo 0 (gvRate p) from ⟨hR₀,hR.2⟩)
  let d := sphereRoot p R
  have hd' : d ≤ criticalBias p := by
    by_contra! hh
    have h := gv_strict hc.1 hh hd.2.le
    exact (h.trans_le (show gvRate (criticalBias p) ≤ R from hR.1)).ne he
  have hg : gvSlope p ≤ 2*gvSlope d := by
    rw [hs]
    rcases hd'.eq_or_lt with h|h
    · rw [h]
    · linarith only [slope_strict (hp.1.trans hd.1) h hc.2]
  have ht : Tendsto (fun n : ℕ => bernCost d p - log 2/n) atTop (𝓝 (bernCost d p)) := by
    simpa using (tendsto_const_nhds (x:=bernCost d p)).sub
      ((tendsto_const_nhds (x:=log 2)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hb := (closed_bounded hp hq (eventually_rate_two hR₀)).2
  refine ht.liminf_eq.ge.trans (liminf_le_liminf ?_ ht.isBoundedUnder_ge hb.isCoboundedUnder_ge)
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨hm,hM⟩ := rate_count hR₀ hn
  have hu : noisyMinError p q n (rateMessages R n) ≤ 2*exp (-(n:ℝ)*bernCost d p) := by
    cases h : rateMessages R n with
    | zero => omega
    | succ k =>
      exact high_rate_code hp hd hg (by
        rw [he]
        rw [h] at hM
        push_cast at hM
        linarith) q
  have h₀ := hp.1
  have hl := log_le_log (lt_of_lt_of_le (by positivity) (closed_path hp hq hm)) hu
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hl
  have hn' : 0 < (n:ℝ) := by positivity
  change bernCost d p - log 2/n ≤ blockExponent p q n (rateMessages R n)
  rw [blockExponent,le_div_iff₀ hn',sub_mul,div_mul_cancel₀ _ hn'.ne']
  linarith only [hl]

/-- High-rate boundary for all passive echoes, including noiseless and fair feedback. -/
theorem high_rate_boundary (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2)
    (hR : criticalRate p ≤ R ∧ R < gvRate p) :
    (∀ upper, asymptoticExponent upper p q (rateMessages R) = sphereRate p R) ∧
    (∀ upper, asymptoticExponent upper p (1/2) (rateMessages R) = sphereRate p R) ∧
    {r : ℝ | r ∈ Set.Ico 0 (1/2) ∧ upperExponent p (1/2) (rateMessages R) <
      asymptoticExponent false p r (rateMessages R)} = ∅ := by
  have hR₀ : 0 < R := (gv_positive (critical_bias_slope hp).1).trans_le hR.1
  have hh (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1/2) (upper : Bool) :
      asymptoticExponent upper p r (rateMessages R) = sphereRate p R := by
    have h₀ := high_rate_lower hp hr hR
    have h₁ := (closed_order hp hr (eventually_rate_two hR₀)).1
    have h₂ : asymptoticExponent true p r (rateMessages R) ≤ sphereRate p R :=
      closed_sphere hp hr ⟨hR₀,hR.2⟩
    cases upper
    · exact le_antisymm (h₁.trans h₂) h₀
    · exact le_antisymm h₂ (h₀.trans h₁)
  have hf := hh (1/2) (by norm_num)
  refine ⟨hh q hq,hf,Set.eq_empty_of_forall_notMem fun r h => ?_⟩
  exact (show asymptoticExponent false p r (rateMessages R) ≤
    asymptoticExponent true p (1/2) (rateMessages R) by
      rw [hh r ⟨h.1.1,h.1.2.le⟩ false,hf true]).not_gt h.2

end
open Lean Elab Command in
run_cmd do
  for result in #[``critical_bias_slope,``high_rate_lower,``high_rate_boundary] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
