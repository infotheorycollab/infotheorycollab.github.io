import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryMomentWiring
import Lean.Util.CollectAxioms

/-! A cubic queue drift bound from a service floor and a finite arrival third
moment. The bound applies even when the service law depends on both queues. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem integrable_shifted_arrival_moments {U : Type*}
    [MeasurableSpace U] [DiscreteMeasurableSpace U] {ν : Measure U} [IsProbabilityMeasure ν]
    (A : U → ℕ) (hA : Integrable (fun u => (A u : ℝ)^3) ν) :
    Integrable (fun u => (A u : ℝ)) ν ∧
    Integrable (fun u => ((A u : ℝ)+1)^2) ν ∧
    Integrable (fun u => ((A u : ℝ)+1)^3) ν := by
  have hshift : Integrable (fun u => ((A u : ℝ)+1)^3) ν := by
    apply ((hA.add (integrable_const 1)).const_mul (8 : ℝ)).mono'
      Measurable.of_discrete.aestronglyMeasurable
    apply ae_of_all
    intro u
    have h0 : 0 ≤ (A u : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change ((A u : ℝ)+1)^3 ≤ 8*((A u : ℝ)^3+1)
    by_cases ha : A u = 0
    · norm_num [ha]
    · have ha' : (1 : ℝ) ≤ A u := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (A u : ℝ)+1)
        (show (A u : ℝ)+1 ≤ 2*A u by linarith only [ha']) 3
      nlinarith only [hpow]
  refine ⟨hshift.mono' Measurable.of_discrete.aestronglyMeasurable ?_,
    hshift.mono' Measurable.of_discrete.aestronglyMeasurable ?_, hshift⟩
  · exact ae_of_all _ fun u => by
      have h : 0 ≤ (A u : ℝ) := Nat.cast_nonneg _
      have hs : (1 : ℝ) ≤ (A u : ℝ)+1 := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg h]
      exact (show (A u : ℝ) ≤ (A u : ℝ)+1 by linarith).trans
        (by simpa using (pow_le_pow_right₀ hs (show 1 ≤ 3 by decide)))
  · exact ae_of_all _ fun u => by
      have h : (1 : ℝ) ≤ (A u : ℝ)+1 := by
        linarith only [show 0 ≤ (A u : ℝ) from Nat.cast_nonneg _]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_right₀ h (by decide)

private theorem cube_step_upper {a d q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) :
    (q-d+a)^3 ≤ q^3 + 3*q^2*(a-d) + 3*q*(a+1)^2 + (a+1)^3 := by
  have hs : (a-d)^2 ≤ (a+1)^2 :=
    sq_le_sq' (by linarith only [ha, hd₁]) (by linarith only [hd₀])
  have hc : (a-d)^3 ≤ (a+1)^3 :=
    (Odd.pow_le_pow (by decide : Odd 3)).2 (by linarith only [hd₀])
  have hf := mul_le_mul_of_nonneg_left hs (show 0 ≤ 3*q by positivity)
  nlinarith only [hf, hc]

/-- A fixed nonempty queue served at rate at least `s` has a negative cubic
drift outside a finite level. At the empty queue, nonnegative departures make
the same bound valid without the service floor. -/
theorem aloha_cubic_conditional_drift {U : Type*}
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    (ν : Measure U) [IsProbabilityMeasure ν] (A : U → ℕ)
    (hA : Integrable (fun u => (A u : ℝ)^3) ν) {lam s : ℝ} (hlam : lam < s)
    (hmean : (∫ u, (A u : ℝ) ∂ν) = lam)
    (q : ℕ) (D : U → ℝ) (hD : ∀ u, 0 ≤ D u ∧ D u ≤ 1)
    (hservice : 0 < q → s ≤ ∫ u, D u ∂ν)
    (hnext : ∀ u, 0 ≤ (q : ℝ) - D u + A u) :
    Integrable (fun u => ((q : ℝ)-D u+A u)^3) ν ∧
    (∫ u, ((q : ℝ)-D u+A u)^3 ∂ν) - (q : ℝ)^3 ≤
      (∫ u, ((A u : ℝ)+1)^3 ∂ν) +
        9*(∫ u, ((A u : ℝ)+1)^2 ∂ν)^2 / (4*(s-lam)) - (s-lam)*(q : ℝ)^2 := by
  obtain ⟨ha, h2, h3⟩ := integrable_shifted_arrival_moments A hA
  have hd : Integrable D ν := by
    refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable ?_
    exact ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hD u).1]
      exact (hD u).2
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hcov : Integrable (fun u => ((q : ℝ)-D u+A u)^3) ν := by
    apply (h3.const_mul (((q : ℝ)+1)^3)).mono' Measurable.of_discrete.aestronglyMeasurable
    apply ae_of_all
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hnext u) _)]
    change ((q : ℝ)-D u+A u)^3 ≤ ((q : ℝ)+1)^3 * ((A u : ℝ)+1)^3
    rw [← mul_pow]
    apply pow_le_pow_left₀ (hnext u)
    nlinarith only [(hD u).1, mul_nonneg hq (Nat.cast_nonneg (A u) : 0 ≤ (A u : ℝ))]
  refine ⟨hcov, ?_⟩
  have haD : Integrable (fun u => (3*(q : ℝ)^2) * ((A u : ℝ)-D u)) ν :=
    (ha.sub hd).const_mul _
  have h3q : Integrable (fun u => (3*(q : ℝ)) * ((A u : ℝ)+1)^2) ν := h2.const_mul _
  have hsum := ((integrable_const ((q : ℝ)^3)).add haD).add h3q |>.add h3
  have hle : (∫ u, ((q : ℝ)-D u+A u)^3 ∂ν) ≤
      ∫ u, (q : ℝ)^3 + 3*(q : ℝ)^2*((A u : ℝ)-D u) +
        3*(q : ℝ)*((A u : ℝ)+1)^2 + ((A u : ℝ)+1)^3 ∂ν :=
    integral_mono hcov hsum (fun u => cube_step_upper (Nat.cast_nonneg _) hq (hD u).1 (hD u).2)
  have iLast := integral_add (((integrable_const ((q : ℝ)^3)).add haD).add h3q) h3
  have iMiddle := integral_add ((integrable_const ((q : ℝ)^3)).add haD) h3q
  simp only [Pi.add_apply] at iLast iMiddle
  rw [iLast, iMiddle, integral_add (integrable_const ((q : ℝ)^3)) haD,
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_sub ha hd, hmean, integral_const_mul] at hle
  let δ := s-lam
  let B := ∫ u, ((A u : ℝ)+1)^2 ∂ν
  have hδ : 0 < δ := sub_pos.mpr hlam
  have hsquare : 3*(q : ℝ)*B ≤ δ*(q : ℝ)^2 + 9*B^2/(4*δ) := by
    have hden : 0 < 4*δ := by positivity
    have hpoly : (3*(q : ℝ)*B - δ*(q : ℝ)^2) * (4*δ) ≤ 9*B^2 := by
      nlinarith only [sq_nonneg (2*δ*(q : ℝ)-3*B)]
    have h := (le_div_iff₀ hden).2 hpoly
    linarith only [h]
  have hlinear : 3*(q : ℝ)^2 * (lam - ∫ u, D u ∂ν) ≤ -(3*δ*(q : ℝ)^2) := by
    by_cases hz : 0 < q
    · have h := mul_le_mul_of_nonneg_left (sub_le_sub_left (hservice hz) lam)
        (show 0 ≤ 3*(q : ℝ)^2 by positivity)
      dsimp only [δ]
      nlinarith only [h]
    · have hq0 : q = 0 := by omega
      simp [hq0]
  have hcoeff : 0 ≤ δ * (q : ℝ)^2 := mul_nonneg hδ.le (sq_nonneg _)
  change (∫ u, ((q : ℝ)-D u+A u)^3 ∂ν) - (q : ℝ)^3 ≤
    (∫ u, ((A u : ℝ)+1)^3 ∂ν) + 9*B^2/(4*δ) - δ*(q : ℝ)^2
  change (∫ u, ((q : ℝ)-D u+A u)^3 ∂ν) ≤
    (q : ℝ)^3 + (3*(q : ℝ)^2)*(lam - ∫ u, D u ∂ν) +
      (3*(q : ℝ))*B + ∫ u, ((A u : ℝ)+1)^3 ∂ν at hle
  linarith only [hle, hlinear, hsquare, hcoeff]

open Lean Elab Command in
run_cmd do
  let n := ``aloha_cubic_conditional_drift
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
