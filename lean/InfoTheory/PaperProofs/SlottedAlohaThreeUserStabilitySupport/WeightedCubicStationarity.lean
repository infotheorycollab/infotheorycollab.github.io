import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BoundedCubicIncrement
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryDriftMoment
import Lean.Util.CollectAxioms

/-! Stationary square moments from the leading drift of two cubics. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- A uniformly negative quadratic leading term yields a local
Foster drift inequality for the corresponding cubic potential. -/
theorem weighted_cubic_slot_drift {U : Type*}
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [DiscreteMeasurableSpace ((ℕ × ℕ) × U)]
    (ν : Measure U) [IsProbabilityMeasure ν]
    (step : (ℕ × ℕ) × U → ℕ × ℕ)
    (u v c : ℕ) (hu : 0 < u) (hv : 0 < v)
    (H : U → ℝ) (hH : ∀ z, 1 ≤ H z) (h3 : Integrable (fun z => H z^3) ν)
    (hbound : ∀ q z,
      |(step (q,z)).1 - (q.1 : ℝ)| ≤ H z ∧
      |(v : ℝ)*((step (q,z)).1 - (q.1 : ℝ)) +
        (u : ℝ)*((step (q,z)).2 - (q.2 : ℝ))| ≤ H z)
    {ε : ℝ} (hε : 0 < ε)
    (hlead : ∀ q : ℕ × ℕ,
      ((v : ℝ)*q.1+(u : ℝ)*q.2)^2 *
        (∫ z, (v : ℝ)*((step (q,z)).1 - (q.1 : ℝ)) +
          (u : ℝ)*((step (q,z)).2 - (q.2 : ℝ)) ∂ν) +
        (c : ℝ)*(q.1 : ℝ)^2*(∫ z, (step (q,z)).1 - (q.1 : ℝ) ∂ν) ≤
        -ε*((q.1 : ℝ)^2+(q.2 : ℝ)^2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      let V := fun q : ℕ × ℕ => (v*q.1+u*q.2)^3+c*q.1^3
      let W := fun q : ℕ × ℕ => q.1^2+q.2^2
      (∀ q, W q ≤ V q) ∧
      ∀ q, Integrable (fun z => (V (step (q,z)) : ℝ)) ν ∧
        (∫ z, (V (step (q,z)) : ℝ) ∂ν) - (V q : ℝ) ≤ C-ε*(W q : ℝ) := by
  let L := fun q : ℕ × ℕ => v*q.1+u*q.2
  let V := fun q : ℕ × ℕ => (L q)^3+c*q.1^3
  let W := fun q : ℕ × ℕ => q.1^2+q.2^2
  have hL (q : ℕ × ℕ) : q.1+q.2 ≤ L q := by
    have h1 := Nat.mul_le_mul_right q.1 (Nat.one_le_iff_ne_zero.mpr hv.ne')
    have h2 := Nat.mul_le_mul_right q.2 (Nat.one_le_iff_ne_zero.mpr hu.ne')
    simpa [L] using Nat.add_le_add h1 h2
  have hWV (q : ℕ × ℕ) : W q ≤ V q := by
    have hsq : W q ≤ (q.1+q.2)^2 := by
      dsimp [W]
      nlinarith only [Nat.zero_le (q.1*q.2)]
    have hsqL : W q ≤ (L q)^2 := hsq.trans (Nat.pow_le_pow_left (hL q) _)
    have hcube : (L q)^2 ≤ (L q)^3 := by
      by_cases h : L q = 0
      · simp [h]
      · exact pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.mpr h) (by decide)
    exact (hsqL.trans hcube).trans (Nat.le_add_right _ _)
  let B := ∫ z, H z^2 ∂ν
  let T := ∫ z, H z^3 ∂ν
  let K := 3*B*((u : ℝ)+v+c)
  let C := (1+(c : ℝ))*T + K^2/(2*ε)
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hT : 0 ≤ T := integral_nonneg fun z => pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (hH z)) _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hYoung (x : ℝ) : K*x ≤ ε*x^2+K^2/(4*ε) := by
    have hden : 0 < 4*ε := by positivity
    have hp : (K*x-ε*x^2)*(4*ε) ≤ K^2 := by
      nlinarith only [sq_nonneg (2*ε*x-K)]
    have h := (le_div_iff₀ hden).2 hp
    linarith only [h]
  have hstep (q : ℕ × ℕ) :
      Integrable (fun z => (V (step (q,z)) : ℝ)) ν ∧
      (∫ z, (V (step (q,z)) : ℝ) ∂ν) - (V q : ℝ) ≤ C-ε*(W q : ℝ) := by
    let X := fun z => (step (q,z)).1 - (q.1 : ℝ)
    let Y := fun z => (v : ℝ)*X z + (u : ℝ)*((step (q,z)).2 - (q.2 : ℝ))
    have hx (z : U) : (q.1 : ℝ)+X z = (step (q,z)).1 := by dsimp [X]; ring
    have hy (z : U) : (L q : ℝ)+Y z = L (step (q,z)) := by dsimp [Y,X,L]; push_cast; ring
    obtain ⟨hiX, hDX⟩ := cubic_increment_bound ν X H hH (fun z => (hbound q z).1) h3
      q.1 (Nat.cast_nonneg _) (fun z => hx z ▸ Nat.cast_nonneg _)
    obtain ⟨hiY, hDY⟩ := cubic_increment_bound ν Y H hH (fun z => (hbound q z).2) h3
      (L q) (Nat.cast_nonneg _) (fun z => hy z ▸ Nat.cast_nonneg _)
    simp only [hx] at hiX hDX
    simp only [hy] at hiY hDY
    have hIc : Integrable (fun z => (c : ℝ)*((step (q,z)).1 : ℝ)^3) ν := hiX.const_mul _
    refine ⟨(hiY.add hIc).congr (ae_of_all _ (fun z => by
      simp only [Pi.add_apply, V, Nat.cast_add, Nat.cast_mul, Nat.cast_pow])), ?_⟩
    have hD := mul_le_mul_of_nonneg_left hDX (Nat.cast_nonneg c : 0 ≤ (c : ℝ))
    have hlead' := hlead q
    change ((v : ℝ)*q.1+(u : ℝ)*q.2)^2*(∫ z, Y z ∂ν) +
      (c : ℝ)*(q.1 : ℝ)^2*(∫ z, X z ∂ν) ≤ -ε*((q.1 : ℝ)^2+(q.2 : ℝ)^2) at hlead'
    have hlinear : 3*B*((L q : ℝ)+(c : ℝ)*q.1) ≤ K*((q.1 : ℝ)+q.2) := by
      dsimp [K,L]
      push_cast
      nlinarith only [mul_nonneg hB (mul_nonneg (Nat.cast_nonneg u : 0 ≤ (u : ℝ)) (Nat.cast_nonneg q.1)),
        mul_nonneg hB (mul_nonneg (Nat.cast_nonneg v : 0 ≤ (v : ℝ)) (Nat.cast_nonneg q.2)),
        mul_nonneg hB (mul_nonneg (Nat.cast_nonneg c : 0 ≤ (c : ℝ)) (Nat.cast_nonneg q.2))]
    have hKy := hYoung q.2
    have hKx := hYoung q.1
    have hdelta : 0 ≤ ε*((q.1 : ℝ)^2+(q.2 : ℝ)^2) := by positivity
    simp only [V, W, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [integral_add hiY hIc, integral_const_mul]
    unfold L at hDY hlinear ⊢
    push_cast at hDY hlinear ⊢
    dsimp only [T, B] at hlinear
    dsimp only [C, T]
    rw [show K^2/(2*ε) = K^2/(4*ε)+K^2/(4*ε) by ring]
    nlinarith only [hD, hDY, hlead', hlinear, hKx, hKy, hdelta]
  exact ⟨C, hC, hWV, hstep⟩

/-- A negative quadratic leading drift for a weighted queue length plus
one coordinate implies both stationary second moments if the increments
have a state-independent integrable cubic envelope. -/
theorem stationary_squares_of_weighted_cubics {U : Type*}
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [DiscreteMeasurableSpace ((ℕ × ℕ) × U)]
    (π : Measure (ℕ × ℕ)) (ν : Measure U) [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (step : (ℕ × ℕ) × U → ℕ × ℕ) (hstat : (π.prod ν).map step = π)
    (u v c : ℕ) (hu : 0 < u) (hv : 0 < v)
    (H : U → ℝ) (hH : ∀ z, 1 ≤ H z) (h3 : Integrable (fun z => H z^3) ν)
    (hbound : ∀ q z,
      |(step (q,z)).1 - (q.1 : ℝ)| ≤ H z ∧
      |(v : ℝ)*((step (q,z)).1 - (q.1 : ℝ)) +
        (u : ℝ)*((step (q,z)).2 - (q.2 : ℝ))| ≤ H z)
    {ε : ℝ} (hε : 0 < ε)
    (hlead : ∀ q : ℕ × ℕ,
      ((v : ℝ)*q.1+(u : ℝ)*q.2)^2 *
        (∫ z, (v : ℝ)*((step (q,z)).1 - (q.1 : ℝ)) +
          (u : ℝ)*((step (q,z)).2 - (q.2 : ℝ)) ∂ν) +
        (c : ℝ)*(q.1 : ℝ)^2*(∫ z, (step (q,z)).1 - (q.1 : ℝ) ∂ν) ≤
        -ε*((q.1 : ℝ)^2+(q.2 : ℝ)^2)) :
    Integrable (fun q : ℕ × ℕ => (q.1 : ℝ)^2) π ∧
    Integrable (fun q : ℕ × ℕ => (q.2 : ℝ)^2) π := by
  obtain ⟨C,hC,hWV,hstep⟩ := weighted_cubic_slot_drift ν step u v c hu hv H hH h3 hbound hε hlead
  let V := fun q : ℕ × ℕ => (v*q.1+u*q.2)^3+c*q.1^3
  let W := fun q : ℕ × ℕ => q.1^2+q.2^2
  have h := stationary_integrable_of_drift π ν step V W hWV hC hε hstat
    (fun q => (hstep q).1) (fun q => (hstep q).2)
  constructor <;> apply h.mono' Measurable.of_discrete.aestronglyMeasurable
  · exact ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [W, Nat.cast_add, Nat.cast_pow]
      linarith only [sq_nonneg (q.2 : ℝ)]
  · exact ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [W, Nat.cast_add, Nat.cast_pow]
      linarith only [sq_nonneg (q.1 : ℝ)]

open Lean Elab Command in
run_cmd do
  for n in [``weighted_cubic_slot_drift, ``stationary_squares_of_weighted_cubics] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
