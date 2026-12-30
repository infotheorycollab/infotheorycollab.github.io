import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ZeroRemainder

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology
variable {p R : ℝ}

theorem fair_rate_upper (hp : 0 < p ∧ p < 1/2) (hR : 0 < R) :
    upperExponent p (1/2) (rateMessages R) ≤ bscB p/2 := by
  have he : Tendsto (fun r : ℝ => zeroQuadratic p r + 4*r^4+2*r) (𝓝[>] 0)
      (𝓝 (bscB p/2)) := by
    have h : Continuous (fun r : ℝ => zeroQuadratic p r + 4*r^4+2*r) := by
      unfold zeroQuadratic
      fun_prop
    simpa [zeroQuadratic] using (h.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).tendsto
  apply ge_of_tendsto he
  have hi : Set.Iio ((1:ℝ)/4) ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  filter_upwards [self_mem_nhdsWithin,hi] with r hr hr'
  have h₀ : 0 < r := hr
  have h₁ : r < 1/4 := hr'
  let q := (1-r)/2
  have hq : 1/4 ≤ q ∧ q < 1/2 := by unfold q; constructor <;> linarith
  have hq' : 0 < q ∧ q < 1/2 := ⟨by linarith [hq.1],hq.2⟩
  have h₂ := uniform_exponent_bound true hp hq (rateMessages R) (eventually_rate_two hR)
  have h₃ : asymptoticExponent true p q (rateMessages R) ≤ couplingUpper p q (1/2) :=
    rate_converse hp hq' hR
  have hq₀ : 1-2*q = r := by unfold q; ring
  have h₄ := zero_upper_remainder (q:=q) hp (by rw [hq₀]; exact ⟨h₀,h₁.le⟩)
  rw [hq₀] at h₂ h₄
  change asymptoticExponent true p (1/2) (rateMessages R) ≤ _
  linarith only [(abs_le.mp h₂).1,h₃,(abs_le.mp h₄).2]

theorem fair_zero_upper (hp : 0 < p ∧ p < 1/2) :
    zeroExponent true p (1/2) ≤ bscB p/2 := by
  apply le_of_tendsto (closed_rate_limit true hp (by norm_num : (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 ≤ 1/2)).1
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact fair_rate_upper hp hR

def zeroStrictSet (p : ℝ) := {q ∈ Set.Ico (0:ℝ) (1/2) |
  zeroExponent true p (1/2) < zeroExponent false p q}

def zeroStrictThreshold (p : ℝ) := sSup (zeroStrictSet p)

theorem zero_threshold (hp : 0 < p ∧ p < 1/2) :
    zeroStrictSet p = Set.Ico 0 (1/2) ∧ zeroStrictThreshold p = 1/2 := by
  have he : zeroStrictSet p = Set.Ico 0 (1/2) := by
    ext q
    refine ⟨fun h => h.1,fun hq => ⟨hq,?_⟩⟩
    have ha := (rival_gain_unit (rival_signal hp hq)).1
    have hb := (random_parameters hp).2.2.1.trans (random_parameters hp).2.2.2
    have hd := zero_lt_one.trans_le (rival_ratio_ge_one hb ha.le)
    exact (fair_zero_upper hp).trans_lt ((lt_add_of_pos_right _ (div_pos ha hd)).trans_le
      (zero_achieve hp hq))
  exact ⟨he,by rw [zeroStrictThreshold,he,csSup_Ico (by norm_num : (0:ℝ) < 1/2)]⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``fair_rate_upper,``fair_zero_upper,``zero_threshold] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology Asymptotics
variable {p q R : ℝ}

def quarterCoefficient (p : ℝ) := (1-2*p)^2/(16*rivalRatio (bscB p) (1/4))

theorem quarter_grid : RivalGrid 2 (1/4) := by
  constructor <;> norm_num

theorem quarter_positive (hp : 0 < p ∧ p < 1/2) : 0 < quarterCoefficient p := by
  have hb := (random_parameters hp).2.2.1.trans (random_parameters hp).2.2.2
  have hd := zero_lt_one.trans_le (rival_ratio_ge_one hb (by norm_num : (0:ℝ) ≤ 1/4))
  have ha : 0 < 1-2*p := by linarith [hp.2]
  unfold quarterCoefficient
  positivity

theorem quarter_gain (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2) :
    bscB p/2 + quarterCoefficient p*(1-2*q)^2 ≤
      rivalRate (bscB p) (ksGain ((1-2*p)*(1-2*q))) (1/4) := by
  let u := (1-2*p)*(1-2*q)
  have hb := (random_parameters hp).2.2.1.trans (random_parameters hp).2.2.2
  have hu := rival_signal hp hq
  have hA := rival_gain_unit hu
  have h₁ := zero_lt_one.trans_le (rival_ratio_ge_one hb hA.1.le)
  have h₂ : rivalRatio (bscB p) (ksGain u) ≤ rivalRatio (bscB p) (1/4) := by
    unfold rivalRatio
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA.2 angular_pos.le) hb.le)
  unfold rivalRate quarterCoefficient
  refine add_le_add le_rfl ?_
  rw [show (1-2*p)^2/(16*rivalRatio (bscB p) (1/4))*(1-2*q)^2 =
      (u^2/16)/rivalRatio (bscB p) (1/4) by unfold u; ring]
  exact (div_le_div_of_nonneg_left (by positivity) h₁ h₂).trans
    (div_le_div_of_nonneg_right (by unfold u; linarith [(ks_gain_bounds hu).1]) h₁.le)

theorem quarter_member (hp : 0 < p ∧ p < 1/2) (hR : 0 < R) (hq : 0 ≤ q ∧ q < 1/2)
    (h : rivalLoss (bscB p) (1/4)*sqrt R < quarterCoefficient p*(1-2*q)^2) :
    q ∈ strictGainSet p R := by
  refine ⟨hq,(fair_rate_upper hp hR).trans_lt (lt_of_lt_of_le ?_
    (rival_achieve hp hq quarter_grid hR))⟩
  linarith only [h,quarter_gain hp hq]

theorem threshold_quarter_power (hp : 0 < p ∧ p < 1/2) :
    (fun R : ℝ => 1/2-strictThreshold p R) =O[𝓝[>] 0] (fun R : ℝ => R^((1:ℝ)/4)) := by
  let c := quarterCoefficient p
  let D := rivalLoss (bscB p) (1/4)
  let C := sqrt ((D+1)/c)
  have hb := (random_parameters hp).2.2.1.trans (random_parameters hp).2.2.2
  have hc : 0 < c := quarter_positive hp
  obtain ⟨hd,he⟩ := rival_loss_pos hb quarter_grid
  have hD : 0 < D := add_pos hd he
  have hC : 0 < C := by unfold C; positivity
  have hC' : c*C^2 = D+1 := by
    rw [show C^2 = (D+1)/c from sq_sqrt (by positivity)]
    field_simp
  have ht : Tendsto (fun R : ℝ => C*sqrt (sqrt R)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun R : ℝ => C*sqrt (sqrt R)) := by fun_prop
    simpa using (h.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).tendsto
  refine IsBigO.of_bound (C/2) ?_
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with R hR hr
  have h₀ : 0 < R := hR
  let r := C*sqrt (sqrt R)
  let q := (1-r)/2
  have hr' : 0 < r := by unfold r; positivity
  have h₁ : r < 1 := hr
  have hq : 0 ≤ q ∧ q < 1/2 := by unfold q; constructor <;> linarith
  have hq' : 1-2*q = r := by unfold q; ring
  have hm : q ∈ strictGainSet p R := by
    apply quarter_member hp h₀ hq
    change D*sqrt R < c*(1-2*q)^2
    rw [hq',show r^2 = C^2*sqrt R by unfold r; rw [mul_pow,sq_sqrt (sqrt_nonneg _)],← mul_assoc,hC']
    linarith [sqrt_pos.mpr h₀]
  have hu : (1:ℝ)/2 ∈ upperBounds (strictGainSet p R) := fun _ h => h.1.2.le
  have hl : q ≤ strictThreshold p R := le_csSup ⟨_,hu⟩ hm
  have hs : strictThreshold p R ≤ 1/2 := csSup_le ⟨_,hm⟩ hu
  have hpow : R^((1:ℝ)/4) = sqrt (sqrt R) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul h₀.le]
    norm_num
  rw [Real.norm_eq_abs,Real.norm_eq_abs,hpow,abs_of_nonneg (sub_nonneg.mpr hs),
    abs_of_nonneg (sqrt_nonneg _)]
  unfold q r at hl
  linarith only [hl]

end
open Lean Elab Command in
run_cmd do
  for result in #[``quarter_gain,``quarter_member,``threshold_quarter_power,``quarter_grid,
    ``quarter_positive] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
