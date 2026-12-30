import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RivalOperational
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ClosedRate
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ThreeAchieve

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology Asymptotics
variable {p q τ : ℝ} {K : ℕ}

def rivalLimit (B A : ℝ) := B/2+A/rivalRatio B A

theorem reciprocal_grid (n : ℕ) : RivalGrid (n+2) (1/(2*((n:ℝ)+2))) := by
  refine ⟨by positivity,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · push_cast
    field_simp

theorem zero_grid_lower (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2)
    (ht : RivalGrid K τ) :
    rivalRate (bscB p) (ksGain ((1-2*p)*(1-2*q))) τ ≤ zeroExponent false p q := by
  let B := bscB p
  let A := ksGain ((1-2*p)*(1-2*q))
  have he : Tendsto (fun R => rivalRate B A τ - rivalLoss B τ * sqrt R)
      (𝓝[>] 0) (𝓝 (rivalRate B A τ)) := by
    have h : Continuous (fun R => rivalRate B A τ - rivalLoss B τ * sqrt R) := by fun_prop
    simpa using h.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0) |>.tendsto
  apply le_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with R hr
  exact (rival_achieve hp hq ht hr).trans ((closed_rate_limit false hp ⟨hq.1,hq.2.le⟩).2 R hr)

theorem zero_achieve (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2) :
    rivalLimit (bscB p) (ksGain ((1-2*p)*(1-2*q))) ≤ zeroExponent false p q := by
  let B := bscB p
  let A := ksGain ((1-2*p)*(1-2*q))
  have hh : Tendsto (fun n : ℕ => 2*((n:ℝ)+2)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    exact Eventually.of_forall fun n => by dsimp; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hg := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hh
  have hc : Continuous (rivalRate B A) := by unfold rivalRate; fun_prop
  have he := (hc.tendsto 0).comp hg
  have hz : rivalRate B A 0 = rivalLimit B A := by simp [rivalRate,rivalLimit]
  rw [hz] at he
  exact le_of_tendsto' he (fun n => zero_grid_lower hp hq (reciprocal_grid n))

theorem subexponential_lower (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2)
    (M : ℕ → ℕ) (hm : Tendsto M atTop atTop)
    (hM : Tendsto (fun n => log (M n)/(n:ℝ)) atTop (𝓝 0)) :
    zeroExponent false p q ≤ asymptoticExponent false p q M := by
  apply le_of_tendsto (closed_rate_limit false hp hq).1
  filter_upwards [self_mem_nhdsWithin] with R hR
  have hr : 0 < R := hR
  have h₂ := hm.eventually (eventually_ge_atTop 2)
  apply closed_antitone false hp hq h₂
  filter_upwards [h₂,eventually_gt_atTop 0,hM.eventually (gt_mem_nhds hr)] with n hn hn' hh
  have hp' : 0 < (M n:ℝ) := by exact_mod_cast (show 0 < M n by omega)
  have hl : log (M n) < n*R := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hh
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact ((log_lt_iff_lt_exp hp').mp hl).le.trans (Nat.le_ceil _)

theorem zero_lower_expansion (hp : 0 < p ∧ p < 1/2) :
    (fun r : ℝ => rivalLimit (bscB p) (ksGain ((1-2*p)*r)) -
      (bscB p/2+(1-2*p)^2*r^2/8)) =O[𝓝[>] 0] (fun r : ℝ => r^4) := by
  have hb := (random_parameters hp).2.2.1.trans (random_parameters hp).2.2.2
  have h := ks_fraction_expansion hp (div_nonneg angular_pos.le hb.le)
  refine h.congr_left (fun r => ?_)
  unfold rivalLimit rivalRatio
  rw [show angularFactor/bscB p * ksGain ((1-2*p)*r) =
    angularFactor*ksGain ((1-2*p)*r)/bscB p by ring]
  ring

end
open Lean Elab Command in
run_cmd do
  for result in #[``zero_grid_lower,``zero_achieve,``subexponential_lower,
    ``zero_lower_expansion,``reciprocal_grid] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology Asymptotics
variable {p q : ℝ}

def zeroQuadratic (p r : ℝ) := bscB p/2 + (1-2*p)^2*r^2/8

theorem zero_upper_remainder (hp : 0 < p ∧ p < 1/2)
    (hr : 0 < 1-2*q ∧ 1-2*q ≤ 1/4) :
    |couplingUpper p q (1/2) - zeroQuadratic p (1-2*q)| ≤ 4*(1-2*q)^4 := by
  have h := weighted_remainder hp hr (show (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 ≤ 1 by norm_num)
  have he : leadingTerm p (1-2*q) (1/2) = zeroQuadratic p (1-2*q) := by
    rw [leadingTerm,bern_half ⟨hp.1,by linarith [hp.2]⟩,zeroQuadratic,bscB]
    ring
  rwa [he] at h

theorem zero_order (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q ≤ 1/2) :
    zeroExponent false p q ≤ zeroExponent true p q := by
  refine le_of_tendsto_of_tendsto (closed_rate_limit false hp hq).1
    (closed_rate_limit true hp hq).1 ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact (closed_order hp hq (eventually_rate_two hR)).1

theorem zero_pair (upper : Bool) (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2) :
    rivalLimit (bscB p) (ksGain ((1-2*p)*(1-2*q))) ≤ zeroExponent upper p q ∧
      zeroExponent upper p q ≤ couplingUpper p q (1/2) := by
  have hl := zero_achieve hp ⟨hq.1.le,hq.2⟩
  have ho := zero_order hp ⟨hq.1.le,hq.2.le⟩
  have hu : zeroExponent true p q ≤ couplingUpper p q (1/2) :=
    ((zero_rate_converse hp hq).2 1 zero_lt_one).2
  cases upper
  · exact ⟨hl,ho.trans hu⟩
  · exact ⟨hl.trans ho,hu⟩

theorem zero_squeeze_expansion (hp : 0 < p ∧ p < 1/2) (E : ℝ → ℝ)
    (h : ∀ q : ℝ, 0 < q ∧ q < 1/2 →
      rivalLimit (bscB p) (ksGain ((1-2*p)*(1-2*q))) ≤ E q ∧
      E q ≤ couplingUpper p q (1/2)) :
    (fun r : ℝ => E ((1-r)/2)-zeroQuadratic p r) =O[𝓝[>] 0] (fun r : ℝ => r^4) := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp (zero_lower_expansion hp)
  refine IsBigO.of_bound (max C 4) ?_
  have hi : Set.Iio ((1:ℝ)/4) ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  filter_upwards [self_mem_nhdsWithin,hi,hC] with r hr hr' hc
  have h₀ : 0 < r := hr
  have h₁ : r < 1/4 := hr'
  have he : 1-2*((1-r)/2) = r := by ring
  have hq := h ((1-r)/2) (by constructor <;> linarith)
  have hu := zero_upper_remainder (q:=(1-r)/2) hp (by rw [he]; exact ⟨h₀,h₁.le⟩)
  rw [he] at hu hq
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h₀.le 4)] at hc ⊢
  change |rivalLimit (bscB p) (ksGain ((1-2*p)*r)) - zeroQuadratic p r| ≤ C*r^4 at hc
  rw [abs_le]
  exact ⟨by linarith only [(abs_le.mp hc).1,hq.1,
    mul_le_mul_of_nonneg_right (le_max_left C 4) (pow_nonneg h₀.le 4)],
    by linarith only [(abs_le.mp hu).2,hq.2,
      mul_le_mul_of_nonneg_right (le_max_right C 4) (pow_nonneg h₀.le 4)]⟩

theorem zero_expansion (upper : Bool) (hp : 0 < p ∧ p < 1/2) :
    (fun r : ℝ => zeroExponent upper p ((1-r)/2)-zeroQuadratic p r)
      =O[𝓝[>] 0] (fun r : ℝ => r^4) :=
  zero_squeeze_expansion hp _ (fun _ hq => zero_pair upper hp hq)

theorem subexponential_expansion (upper : Bool) (hp : 0 < p ∧ p < 1/2)
    (M : ℕ → ℕ) (hm : Tendsto M atTop atTop)
    (hM : Tendsto (fun n => log (M n)/(n:ℝ)) atTop (𝓝 0)) :
    (fun r : ℝ => asymptoticExponent upper p ((1-r)/2) M-zeroQuadratic p r)
      =O[𝓝[>] 0] (fun r : ℝ => r^4) := by
  apply zero_squeeze_expansion hp (fun q => asymptoticExponent upper p q M)
  intro q hq
  have hq' : 0 ≤ q ∧ q ≤ 1/2 := ⟨hq.1.le,hq.2.le⟩
  have hl := (zero_achieve hp ⟨hq.1.le,hq.2⟩).trans (subexponential_lower hp hq' M hm hM)
  have ho := (closed_order hp hq' (hm.eventually (eventually_ge_atTop 2))).1
  have hu := growing_message_converse hp hq M hm
  cases upper
  · exact ⟨hl,ho.trans hu⟩
  · exact ⟨hl.trans ho,hu⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``zero_pair,``zero_expansion,``subexponential_expansion,
    ``zero_upper_remainder,``zero_order,``zero_squeeze_expansion] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
