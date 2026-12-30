import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowOutput

/-! The two-row exponential-family reference law used in the scalar dual. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Real
open scoped BigOperators

/-- Product of the two output signs. -/
def twoSignProduct (y : Bool × Bool) : ℝ := outputSign y.1 * outputSign y.2

/-- A centrally symmetric binary-pair reference law with natural parameter `b`. -/
noncomputable def twoReferenceMass (b : ℝ) (y : Bool × Bool) : ℝ :=
  exp (b * twoSignProduct y) / (4 * cosh b)

theorem twoReferenceMass_pos (b : ℝ) (y : Bool × Bool) : 0 < twoReferenceMass b y :=
  div_pos (exp_pos _) (mul_pos (by norm_num) (cosh_pos _))

theorem twoReferenceMass_sum (b : ℝ) : ∑ y, twoReferenceMass b y = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, twoReferenceMass, twoSignProduct, outputSign,
    Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, neg_neg]
  rw [cosh_eq]
  field_simp [(exp_pos b).ne', (exp_pos (-b)).ne', (add_pos (exp_pos b) (exp_pos (-b))).ne']
  ring

theorem log_twoReferenceMass (b : ℝ) (y : Bool × Bool) :
    log (4 * twoReferenceMass b y) = b * twoSignProduct y - log (cosh b) := by
  unfold twoReferenceMass
  rw [show 4 * (exp (b * twoSignProduct y) / (4 * cosh b)) = exp (b * twoSignProduct y) / cosh b by
    field_simp [(cosh_pos b).ne'], log_div (exp_ne_zero _) (cosh_pos _).ne', log_exp]

private theorem exp_twice_logOdds {s : ℝ} (h₀ : -1 < s) (h₁ : s < 1) :
    exp (2 * logOdds s) = (1 + s) / (1 - s) := by
  have hp : 0 < 1 + s := by linarith
  have hq : 0 < 1 - s := by linarith
  unfold logOdds
  rw [show 2 * ((log (1 + s) - log (1 - s)) / 2) = log (1 + s) - log (1 - s) by ring,
    ← log_div hp.ne' hq.ne', exp_log (div_pos hp hq)]

private theorem odds_exponential_ratios {s : ℝ} (h₀ : -1 < s) (h₁ : s < 1) :
    exp (logOdds s) / cosh (logOdds s) = 1 + s ∧
      exp (-logOdds s) / cosh (logOdds s) = 1 - s := by
  let e := exp (logOdds s)
  have he : 0 < e := exp_pos _
  have hsq : e ^ 2 = (1 + s) / (1 - s) := by
    dsimp [e]
    rw [pow_two, ← exp_add, ← two_mul, exp_twice_logOdds h₀ h₁]
  have hden : 0 < 1 - s := sub_pos.mpr h₁
  have hsum : 0 < e + e⁻¹ := add_pos he (inv_pos.mpr he)
  rw [cosh_eq, exp_neg]
  change e / ((e + e⁻¹) / 2) = 1 + s ∧ e⁻¹ / ((e + e⁻¹) / 2) = 1 - s
  constructor
  · calc
      _ = 2 * e ^ 2 / (e ^ 2 + 1) := by field_simp [he.ne', hsum.ne']
      _ = _ := by rw [hsq]; field_simp [hden.ne']; ring
  · calc
      _ = 2 / (e ^ 2 + 1) := by field_simp [he.ne', hsum.ne']
      _ = _ := by rw [hsq]; field_simp [hden.ne']; ring

/-- The odds coordinate equals the correlation coordinate on the symmetric family. -/
theorem twoReferenceMass_logOdds {s : ℝ} (h₀ : -1 < s) (h₁ : s < 1) (y : Bool × Bool) :
    twoReferenceMass (logOdds s) y = (1 + s * twoSignProduct y) / 4 := by
  obtain ⟨hp, hn⟩ := odds_exponential_ratios h₀ h₁
  rcases y with ⟨u, v⟩
  cases u <;> cases v <;>
    simp only [twoReferenceMass, twoSignProduct, outputSign, Bool.false_eq_true, ↓reduceIte,
      mul_one, mul_neg, neg_neg] <;>
    rw [mul_comm (4 : ℝ), ← div_div] <;> (first | rw [hp] | rw [hn]) <;> ring

theorem twoReferenceMass_optimal {n : ℕ} (a b : Fin n → ℝ) {P : ℝ} (hP : 0 ≤ P)
    {μ : MeasureTheory.ProbabilityMeasure (Fin n → ℝ)} (hμ : μ ∈ powerFeasible n P)
    (hCμ : gaussianMimoInformation ![a, b] μ = gaussianMimoCapacity ![a, b] P) (y : Bool × Bool) :
    twoReferenceMass (logOdds (twoOutputCorrelation a b μ)) y =
      gaussianMimoOutputMass ![a, b] μ ![y.1, y.2] := by
  have hr := twoOutputCorrelation_mem a b μ
  rw [twoReferenceMass_logOdds hr.1 hr.2, twoOutput_eq_of_optimal a b hP hμ hCμ]
  dsimp [twoSignProduct]
  ring

theorem twoRow_signProduct_mean {n : ℕ} (a b x : Fin n → ℝ) :
    ∑ y : Bool × Bool, twoRowKernel a b x y * twoSignProduct y = reconstructionMoments a b x 1 := by
  simp only [twoRowKernel_eq_moments, twoSignProduct, outputSign, Fintype.sum_prod_type,
    Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, neg_mul, neg_neg]
  ring

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``twoReferenceMass_pos, ``twoReferenceMass_sum, ``log_twoReferenceMass,
      ``twoReferenceMass_logOdds, ``twoReferenceMass_optimal, ``twoRow_signProduct_mean] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
