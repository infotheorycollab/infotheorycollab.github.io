import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Signs and defects for the (1,∞) constraint, Lemma 2.
Only constancy of the one-site means is needed from stationarity. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω]

def spin (b : Bool) : ℝ := if b then -1 else 1

def defects (X : ℤ → Ω → Bool) (ω : Ω) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, if X j ω = false ∧ X (j + 1 : ℤ) ω = false then 1 else 0

def phase (X : ℤ → Ω → Bool) (k : ℕ) (ω : Ω) : ℝ :=
  (-1 : ℝ)^k * spin (X 0 ω) * spin (X k ω)

noncomputable def corr (μ : Measure Ω) (X : ℤ → Ω → Bool) (k : ℕ) : ℝ :=
  (-1 : ℝ)^k * ∫ ω, spin (X 0 ω) * spin (X k ω) ∂μ

theorem phase_eq (X : ℤ → Ω → Bool) (ω : Ω)
    (h : ∀ i : ℤ, X i ω = true → X (i+1) ω = false) (k : ℕ) :
    phase X k ω = (-1 : ℝ) ^ defects X ω k := by
  induction k with
  | zero => cases hx : X 0 ω <;> simp [phase, defects, hx, spin]
  | succ k ih =>
    unfold phase at ih ⊢
    unfold defects at ih ⊢
    rw [Finset.sum_range_succ, pow_succ, pow_add, ← ih, Nat.cast_succ]
    have hl := h k
    cases ha : X k ω <;> cases hb : X (k+1 : ℤ) ω <;>
      cases hc : X 0 ω <;> simp [ha, hb, spin] at hl ⊢

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℤ → Ω → Bool)

/-- All four parts of Lemma 2, with a.s. legality on a two-sided process. -/
theorem signs (hm : ∀ i, Measurable (X i))
    (hl : ∀ᵐ ω ∂μ, ∀ i : ℤ, X i ω = true → X (i+1) ω = false)
    (hs : ∀ i, (∫ ω, spin (X i ω) ∂μ) = ∫ ω, spin (X 0 ω) ∂μ) :
    let d := ∫ ω, spin (X 0 ω) ∂μ
    d = μ.real {ω | X 0 ω = false ∧ X 1 ω = false} ∧ 0 ≤ d ∧
    ∀ k : ℕ, (∀ᵐ ω ∂μ, phase X k ω = (-1 : ℝ) ^ defects X ω k) ∧
      corr μ X k = (∫ ω, (-1 : ℝ) ^ defects X ω k ∂μ) ∧
      1 - 2 * k * d ≤ corr μ X k ∧ |corr μ X (k+1) - corr μ X k| ≤ 2*d := by
  intro d
  have ms : ∀ i, Measurable (fun ω => spin (X i ω)) :=
    fun i => (measurable_of_countable spin).comp (hm i)
  have si (i : ℤ) : Integrable (fun ω => spin (X i ω)) μ := by
    apply Integrable.of_bound (ms i).aestronglyMeasurable 1
    exact Eventually.of_forall fun ω => by cases hx : X i ω <;> simp [spin]
  have pi (k : ℕ) : Integrable (phase X k) μ := by
    have m : Measurable (phase X k) := (measurable_const.mul (ms 0)).mul (ms k)
    apply Integrable.of_bound m.aestronglyMeasurable 1
    exact Eventually.of_forall fun ω => by
      cases ha : X 0 ω <;> cases hb : X k ω <;> simp [phase, ha, hb, spin]
  have cp (k : ℕ) : corr μ X k = ∫ ω, phase X k ω ∂μ := by
    simp only [phase, corr, mul_assoc, integral_const_mul]
  let A := {ω | X 0 ω = false ∧ X 1 ω = false}
  have ma : MeasurableSet A :=
    (measurableSet_eq_fun (hm 0) measurable_const).inter
      (measurableSet_eq_fun (hm 1) measurable_const)
  have hd : d = μ.real A := by
    have he : (∫ ω, spin (X 0 ω) + spin (X 1 ω) ∂μ) =
        ∫ ω, (2 : ℝ) * A.indicator 1 ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hl] with ω hw
      have h := hw 0
      cases ha : X 0 ω <;> cases hb : X 1 ω <;>
        simp [spin, A, Set.indicator, ha, hb] at h ⊢
      norm_num
    rw [integral_add (si 0) (si 1), hs 1, integral_const_mul, integral_indicator_one ma] at he
    unfold d
    linarith
  have step (k : ℕ) : |corr μ X (k+1) - corr μ X k| ≤ 2*d := by
    rw [cp, cp, ← integral_sub (pi (k+1)) (pi k), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have he : (∫ ω, ‖phase X (k+1) ω - phase X k ω‖ ∂μ) =
        ∫ ω, spin (X k ω) + spin (X (k+1 : ℤ) ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hl] with ω hw
      have h := hw k
      rw [phase, phase, pow_succ, Nat.cast_succ]
      rw [show (-1 : ℝ)^k * -1 * spin (X 0 ω) * spin (X (k+1 : ℤ) ω) -
            (-1 : ℝ)^k * spin (X 0 ω) * spin (X k ω) =
            (-1 : ℝ)^k * spin (X 0 ω) * (-spin (X (k+1 : ℤ) ω) - spin (X k ω)) by ring]
      have ha0 : |spin (X 0 ω)| = 1 := by cases hx : X 0 ω <;> simp [spin]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, ha0, abs_pow]
      cases ha : X k ω <;> cases hb : X (k+1 : ℤ) ω <;>
        simp [ha, hb, spin] at h ⊢
      norm_num
    rw [he, integral_add (si _) (si _), hs k, hs (k+1 : ℤ)]
    exact le_of_eq (two_mul d).symm
  refine ⟨hd, by rw [hd]; exact measureReal_nonneg, fun k => ?_⟩
  have hp := hl.mono fun ω h => phase_eq X ω h k
  refine ⟨hp, (cp k).trans (integral_congr_ae hp), ?_, step k⟩
  clear hp
  induction k with
  | zero =>
    have hz : phase X 0 = fun _ => 1 := by
      funext ω
      cases hx : X 0 ω <;> simp [phase, spin, hx]
    simp [cp, hz]
  | succ k ih =>
    rw [Nat.cast_succ]
    linarith [(abs_le.mp (step k)).1]

run_cmd do
  for result in #[``phase_eq, ``signs] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
