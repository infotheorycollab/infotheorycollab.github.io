import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacityPriceDerivative
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCompactMin
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowPriceBounds
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowPriceUnique

/-! Exact compact minimization and its unique minimizing pair. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set

variable {n : ℕ}

private theorem twoDualObjective_eq_at_optimal (a₁ a₂ : Fin n → ℝ) {P B ell price : ℝ}
    (hP : 0 < P) (hell : 0 < ell) (hprice : ell ≤ price)
    (hp : GaussianPowerSupergradient ![a₁, a₂] P price)
    {μ : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P)
    (hb : logOdds (twoOutputCorrelation a₁ a₂ μ) ∈ Icc 0 B) :
    twoDualObjective a₁ a₂ P B ell (logOdds (twoOutputCorrelation a₁ a₂ μ), price) =
      gaussianMimoCapacity ![a₁, a₂] P := by
  have hne : μ.toMeasure ≠ 0 := by
    intro he
    have hu : μ.toMeasure univ = 1 := measure_univ
    simp [he] at hu
  obtain ⟨x, hx⟩ := μ.toMeasure.nonempty_support hne
  let b := logOdds (twoOutputCorrelation a₁ a₂ μ)
  let z : ℝ × ℝ := (b, price)
  have hg := twoDualPayoff_optimal a₁ a₂ hP.le (hell.le.trans hprice) hp hμ hCμ
  have hmax y := (hg.1 y).trans (hg.2 x hx).ge
  have hxB := (twoDualPayoff_compact_max a₁ a₂ hb.1 hb.2 hell hprice).2 x hmax
  change twoDualObjective a₁ a₂ P B ell z = _
  unfold twoDualObjective
  rw [twoDualInner_eq_of_maximizer a₁ a₂ (z := z) hxB (fun y _ => hmax y)]
  change log (cosh b) + price * P + twoDualPayoff a₁ a₂ b price x = _
  rw [hg.2 x hx]
  ring

private theorem twoDual_minimizer_is_supergradient (a₁ a₂ : Fin n → ℝ)
    {P B ell : ℝ} {z : ℝ × ℝ} (hb : z.1 ∈ Icc 0 B) (hell : 0 < ell) (hp : ell ≤ z.2)
    (hval : twoDualObjective a₁ a₂ P B ell z = gaussianMimoCapacity ![a₁, a₂] P) :
    GaussianPowerSupergradient ![a₁, a₂] P z.2 := by
  intro Q hQ
  have h := twoDualObjective_capacity_le a₁ a₂ hQ hb hell hp
  unfold twoDualObjective at h hval
  linarith only [h, hval]

private theorem twoDual_minimizer_unique (a₁ a₂ : Fin n → ℝ) {P B ell U : ℝ}
    (hP : 0 ≤ P) (hell : 0 < ell) {u v : ℝ × ℝ}
    (hu : u ∈ Icc 0 B ×ˢ Icc ell U) (hv : v ∈ Icc 0 B ×ˢ Icc ell U)
    (huval : twoDualObjective a₁ a₂ P B ell u = gaussianMimoCapacity ![a₁, a₂] P)
    (hvval : twoDualObjective a₁ a₂ P B ell v = gaussianMimoCapacity ![a₁, a₂] P)
    (hp : ∀ q ≥ 0, GaussianPowerSupergradient ![a₁, a₂] P q → q = u.2) :
    v = u := by
  apply Prod.ext
  · by_contra! hne
    have ht : 0 < (1 / 2 : ℝ) := by norm_num
    have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hz := ((convex_Icc 0 B).prod (convex_Icc ell U)) hu hv ht.le ht.le hsum
    have hupper := twoDualObjective_strict_midpoint a₁ a₂ (P := P) hell hu hv hne.symm
    have hlower := twoDualObjective_capacity_le a₁ a₂ hP hz.1 hell hz.2.1
    linarith only [hupper, hlower, huval, hvval]
  · exact hp _ (hell.le.trans hv.2.1) (twoDual_minimizer_is_supergradient a₁ a₂ hv.1 hell hv.2.1 hvval)

private theorem twoOutputCorrelation_unique (a₁ a₂ : Fin n → ℝ) {P : ℝ} (hP : 0 ≤ P)
    {μ ν : ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hν : ν ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P)
    (hCν : gaussianMimoInformation ![a₁, a₂] ν = gaussianMimoCapacity ![a₁, a₂] P) :
    twoOutputCorrelation a₁ a₂ μ = twoOutputCorrelation a₁ a₂ ν := by
  let corr := fun m : (Fin 2 → Bool) → ℝ =>
    m ![false, false] + m ![true, true] - m ![false, true] - m ![true, false]
  exact congrArg corr (gaussianMimoOutput_unique ![a₁, a₂] hP hμ hν hCμ hCν)

/-- Compact convex minimization and the exact optimizer, power and support statements
for a real two-by-two channel with two nonzero oriented rows. -/
theorem twoRow_compact_characterization {a₁ a₂ : Fin 2 → ℝ}
    (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (hdot : 0 ≤ rowReadout a₁ a₂)
    {P : ℝ} (hP : 0 < P) :
    let R := (1 + gaussianSignMean (twoRowMaxNorm a₁ a₂ * sqrt (2 * P))) / 2
    let T := 4 * P / ((1 - R) / 4)
    let δ := (1 - gaussianSignMean (twoRowMaxNorm a₁ a₂ * sqrt T)) / 4
    ∃ k : ℕ, IsLeast {j : ℕ | 0 < j ∧ 2 * log 2 -
      twoAmplitude a₁ a₂ ((j : ℝ) • (a₁ + a₂)) ≤ δ / 2} k ∧
    let B := logOdds R
    let ell := δ / (2 * inputPower ((k : ℝ) • (a₁ + a₂)))
    let box := Icc 0 B ×ˢ Icc ell (2 * log 2 / P)
    let J := twoDualObjective a₁ a₂ P B ell
    let C := gaussianMimoCapacity ![a₁, a₂]
    0 < B ∧ 0 < ell ∧ ConvexOn ℝ box J ∧ IsLeast (J '' box) (C P) ∧
    ∃ z ∈ box, J z = C P ∧ (∀ u ∈ box, J u = C P → u = z) ∧
      HasDerivAt C z.2 P ∧
      (∀ x, (∀ y, twoDualPayoff a₁ a₂ z.1 z.2 y ≤ twoDualPayoff a₁ a₂ z.1 z.2 x) →
        inputPower x ≤ (2 * log 2 + B) / ell) ∧
      ∀ μ ∈ powerFeasible 2 P, gaussianMimoInformation ![a₁, a₂] μ = C P →
        z.1 = logOdds (twoOutputCorrelation a₁ a₂ μ) ∧
        (∫ x, inputPower x ∂μ.toMeasure) = P ∧
        ∀ x ∈ μ.toMeasure.support, ∀ y,
          twoDualPayoff a₁ a₂ z.1 z.2 y ≤ twoDualPayoff a₁ a₂ z.1 z.2 x := by
  let R := (1 + gaussianSignMean (twoRowMaxNorm a₁ a₂ * sqrt (2 * P))) / 2
  let B := logOdds R
  let T := 4 * P / ((1 - R) / 4)
  let δ := (1 - gaussianSignMean (twoRowMaxNorm a₁ a₂ * sqrt T)) / 4
  obtain ⟨μ, hμ, hCμ⟩ := gaussianMimoCapacity_attained ![a₁, a₂] hP.le
  obtain ⟨p, hp₀, hp⟩ := gaussianMimoCapacity_has_supergradient ![a₁, a₂] hP
  obtain ⟨hB, hb, k, hk, hell, hpell⟩ := twoRow_exact_positive_price_bound h₁ h₂ hdot hP hp₀ hp hμ hCμ
  let ell := δ / (2 * inputPower ((k : ℝ) • (a₁ + a₂)))
  let z : ℝ × ℝ := (logOdds (twoOutputCorrelation a₁ a₂ μ), p)
  let box := Icc 0 B ×ˢ Icc ell (2 * log 2 / P)
  let J := twoDualObjective a₁ a₂ P B ell
  let C := gaussianMimoCapacity ![a₁, a₂]
  have hz : z ∈ box := ⟨hb, hpell, twoRowSupergradient_le a₁ a₂ hP hp⟩
  have hp_pos : 0 < p := hell.trans_le hpell
  have hj : J z = C P := twoDualObjective_eq_at_optimal a₁ a₂ hP hell hpell hp hμ hCμ hb
  have hprice := (twoRow_full_power_and_unique_price a₁ a₂ hP hp_pos hp hμ hCμ).2
  have hleast : IsLeast (J '' box) (C P) := by
    refine ⟨⟨z, hz, hj⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact twoDualObjective_capacity_le a₁ a₂ hP.le hu.1 hell hu.2.1
  refine ⟨k, hk, hB, hell, convexOn_twoDualObjective a₁ a₂ hell, hleast, z, hz, hj, ?_, ?_, ?_, ?_⟩
  · exact fun u hu huval => twoDual_minimizer_unique a₁ a₂ hP.le hell hz hu hj huval hprice
  · exact gaussianMimoCapacity_hasDerivAt_of_unique_price ![a₁, a₂] hP hprice
  · exact (twoDualPayoff_compact_max a₁ a₂ hb.1 hb.2 hell hpell).2
  · intro ν hν hCν
    have hr := twoOutputCorrelation_unique a₁ a₂ hP.le hν hμ hCν hCμ
    refine ⟨by simp only [z, hr], (twoRow_full_power_and_unique_price a₁ a₂ hP hp_pos hp hν hCν).1, ?_⟩
    intro x hx y
    have h := twoDualPayoff_optimal a₁ a₂ hP.le hp_pos.le hp hν hCν
    simpa only [z, hr] using (h.1 y).trans (h.2 x hx).ge

/-- For oriented nonzero rows, capacity is continuously differentiable on
positive average-power budgets. -/
theorem twoRowCapacity_contDiffOn {a₁ a₂ : Fin 2 → ℝ}
    (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (hdot : 0 ≤ rowReadout a₁ a₂) :
    ContDiffOn ℝ 1 (gaussianMimoCapacity ![a₁, a₂]) (Ioi 0) := by
  apply gaussianMimoCapacity_contDiffOn_of_unique_price
  intro P hP
  obtain ⟨μ, hμ, hCμ⟩ := gaussianMimoCapacity_attained ![a₁, a₂] hP.le
  obtain ⟨p, hp₀, hp⟩ := gaussianMimoCapacity_has_supergradient ![a₁, a₂] hP
  obtain ⟨_, _, _, _, hell, hpell⟩ := twoRow_exact_positive_price_bound h₁ h₂ hdot hP hp₀ hp hμ hCμ
  exact ⟨p, hp, (twoRow_full_power_and_unique_price a₁ a₂ hP (hell.trans_le hpell) hp hμ hCμ).2⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``twoRow_compact_characterization, ``twoRowCapacity_contDiffOn] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
