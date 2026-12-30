import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PartitionRate
import Mathlib.Algebra.Order.Floor.Semiring

/-! Dyadic prefix localization of a shrinking relative weight. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Topology

noncomputable def shrinkingPrefixLength (a : ℝ) (m w : ℕ) : ℕ :=
  ⌊binaryLog (a*(2:ℝ)^m/w)⌋₊

theorem shrinking_prefix_window {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) {m w : ℕ}
    (hw : 0 < w) (hsmall : (w:ℝ) ≤ a*(2:ℝ)^m) :
    shrinkingPrefixLength a m w ≤ m ∧
      (w:ℝ)/(2:ℝ)^(m-shrinkingPrefixLength a m w) ∈ Ioc (a/2) a := by
  let u := shrinkingPrefixLength a m w
  let τ := a*(2:ℝ)^m/w
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have hw1 : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have hn : 0 < (2:ℝ)^m := by positivity
  have hτ : 1 ≤ τ := (le_div_iff₀ hw').2 (by simpa using hsmall)
  have hτm : τ ≤ (2:ℝ)^m := by
    apply (div_le_iff₀ hw').2
    exact (mul_le_of_le_one_left hn.le ha.2).trans (le_mul_of_one_le_right hn.le hw1)
  have hlog : 0 ≤ binaryLog τ :=
    div_nonneg (Real.log_nonneg hτ) (Real.log_nonneg (by norm_num))
  have hlogm := binaryLog_mono (zero_lt_one.trans_le hτ) hτm
  rw [← Real.rpow_natCast, binaryLog_rpow_two] at hlogm
  have hu : u ≤ m := by
    have h := (Nat.floor_le hlog).trans hlogm
    exact_mod_cast h
  have hfloor : (u:ℝ) ≤ binaryLog τ := Nat.floor_le hlog
  have hceil : binaryLog τ < (u:ℝ)+1 := Nat.lt_floor_add_one _
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hfloor
  have hpow' := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hceil
  rw [two_rpow_binaryLog (zero_lt_one.trans_le hτ), Real.rpow_natCast] at hpow
  rw [two_rpow_binaryLog (zero_lt_one.trans_le hτ), Real.rpow_add (by norm_num),
    Real.rpow_natCast, Real.rpow_one] at hpow'
  have he : (2:ℝ)^(m-u) * (2:ℝ)^u = (2:ℝ)^m := by rw [← pow_add,Nat.sub_add_cancel hu]
  have hpos : 0 < (2:ℝ)^(m-u) := by positivity
  have huPos : 0 < (2:ℝ)^u := by positivity
  have hl : (a/2)*(2:ℝ)^(m-u) < w := by
    have h := (div_lt_iff₀ hw').1 hpow'
    rw [← he] at h
    apply (lt_of_mul_lt_mul_right ?_ huPos.le)
    nlinarith [h]
  have hh : (w:ℝ) ≤ a*(2:ℝ)^(m-u) := by
    have h := (le_div_iff₀ hw').1 hpow
    rw [← he] at h
    apply (le_of_mul_le_mul_right ?_ huPos)
    nlinarith [h]
  exact ⟨hu, (lt_div_iff₀ hpos).2 hl, (div_le_iff₀ hpos).2 hh⟩

theorem shrinking_prefix_scaled_tendsto {a c : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    {d w : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hw : ∀ m, 0 < w m)
    (hwSmall : Tendsto (fun m => (w m:ℝ)/(2:ℝ)^(d m)) atTop (𝓝 0))
    (hscale : Tendsto (fun m => binaryLog ((2:ℝ)^(d m)/w m) / Real.sqrt (d m)) atTop (𝓝 c)) :
    Tendsto (fun m => (shrinkingPrefixLength a (d m) (w m):ℝ)/Real.sqrt (d m)) atTop (𝓝 c) := by
  let u (m : ℕ) := shrinkingPrefixLength a (d m) (w m)
  let ℓ (m : ℕ) := binaryLog ((2:ℝ)^(d m)/w m)
  have hSmall : ∀ᶠ m in atTop, (w m:ℝ) ≤ a*(2:ℝ)^(d m) :=
    (hwSmall.eventually (eventually_le_nhds ha.1)).mono fun m hm =>
      (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(d m))).1 hm
  have hdiff : ∀ᶠ m in atTop, |(u m:ℝ)-ℓ m| ≤ |binaryLog a|+1 := by
    filter_upwards [hSmall] with m hm
    have hw' : 0 < (w m:ℝ) := by exact_mod_cast hw m
    let τ := a*(2:ℝ)^(d m)/w m
    have hτ : 1 ≤ τ := (le_div_iff₀ hw').2 (by simpa using hm)
    have htlog : 0 ≤ binaryLog τ :=
      div_nonneg (Real.log_nonneg hτ) (Real.log_nonneg (by norm_num))
    have h₁ : (u m:ℝ) ≤ binaryLog τ := Nat.floor_le htlog
    have h₂ : binaryLog τ < (u m:ℝ)+1 := Nat.lt_floor_add_one _
    have he : binaryLog τ = binaryLog a + ℓ m := by
      dsimp [τ,ℓ]
      unfold binaryLog
      rw [mul_div_assoc, Real.log_mul ha.1.ne' (div_pos (by positivity) hw').ne', add_div]
    rw [he] at h₁ h₂
    exact abs_le.2 ⟨by linarith [neg_abs_le (binaryLog a)],by linarith [le_abs_self (binaryLog a)]⟩
  have hsqrt : Tendsto (fun m : ℕ => Real.sqrt (d m)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hd)
  have hzero : Tendsto (fun m : ℕ => (|binaryLog a|+1)/Real.sqrt (d m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hvan : Tendsto (fun m => ((u m:ℝ)-ℓ m)/Real.sqrt (d m)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [hdiff,hzero.eventually (eventually_lt_nhds hδ)] with m hm hz
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right hm (Real.sqrt_nonneg _)).trans_lt hz
  have he := hvan.add hscale
  simp only [zero_add] at he
  convert he using 1
  funext m
  dsimp [u,ℓ]
  rw [← add_div]
  ring

open Lean in
run_cmd do
  for name in #[``shrinking_prefix_window, ``shrinking_prefix_scaled_tendsto] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
