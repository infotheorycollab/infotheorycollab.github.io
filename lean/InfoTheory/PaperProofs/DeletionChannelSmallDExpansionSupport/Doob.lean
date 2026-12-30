import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Ratio
import Mathlib.Tactic.FieldSimp

/-! The Perron change of measure telescopes along every labelled path. -/
noncomputable section
open Real Matrix
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Context
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def doob (step : ι → Bool → ι) (p : ι → Bool → ℝ) (t : ℝ) (r : ι → ℝ)
    (i : ι) (a : Bool) := p i a / t * r (step i a) / r i

variable {step : ι → Bool → ι} {p : ι → Bool → ℝ} {r : ι → ℝ} {t D : ℝ}

theorem doob_rows (ht : 0 < t) (hr : ∀ i, 0 < r i)
    (he : transition step p *ᵥ r = t • r) (i : ι) :
    ∑ j, transition step (doob step p t r) i j = 1 := by
  have h := congrFun he i
  rw [transition_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [transition_rows, doob, doob]
  have := hr i
  field_simp
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem path_telescope (step : ι → Bool → ι) (p : ι → Bool → ℝ)
    (t : ℝ) (hr : ∀ i, 0 < r i) (w : List Bool) (i : ι) :
    pathWeight step (doob step p t r) w i * r i =
      pathWeight step (fun x a => p x a / t) w i * r (w.foldl step i) := by
  induction w generalizing i with
  | nil => simp [pathWeight]
  | cons a w ih =>
    simp only [pathWeight, doob, List.foldl_cons] at *
    rw [mul_assoc (p i a / t) _ (r _), ← ih]
    have h := hr i
    field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem path_interval (step : ι → Bool → ι)
    (hb : ∀ i a, exp (-D)/2 ≤ p i a ∧ p i a ≤ exp D/2)
    (w : List Bool) (i : ι) :
    (1/2 : ℝ)^w.length * exp (-(w.length * D)) ≤ pathWeight step p w i ∧
    pathWeight step p w i ≤ (1/2 : ℝ)^w.length * exp (w.length * D) := by
  induction w generalizing i with
  | nil => simp [pathWeight]
  | cons a w ih =>
    obtain ⟨hl,hu⟩ := ih (step i a)
    have hh := hb i a
    have ha := mul_le_mul hh.1 hl (by positivity) ((by positivity : 0 < exp (-D)/2).le.trans hh.1)
    have hc := mul_le_mul hh.2 hu ((by positivity : 0 < (1/2:ℝ)^w.length *
      exp (-(w.length * D))).le.trans hl) (by positivity)
    rw [pathWeight, List.length_cons, Nat.cast_add_one, add_mul, one_mul, neg_add,
      exp_add, exp_add, pow_succ]
    constructor <;> linarith

omit [Fintype ι] [DecidableEq ι] in
theorem ratio_interval (ht : 0 < t) (he : exp (-D) ≤ t ∧ t ≤ exp D)
    (hb : ∀ i a, exp (-D)/2 ≤ p i a ∧ p i a ≤ exp D/2)
    (i : ι) (a : Bool) :
    exp (-(2*D))/2 ≤ p i a/t ∧ p i a/t ≤ exp (2*D)/2 := by
  rw [le_div_iff₀ ht, div_le_iff₀ ht]
  constructor
  · refine (mul_le_mul_of_nonneg_left he.2 (by positivity : 0 ≤ exp (-(2*D))/2)).trans
      (le_trans ?_ (hb i a).1)
    rw [div_mul_eq_mul_div, ← exp_add, show -(2*D)+D = -D by ring]
  · refine (hb i a).2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left he.1
      (by positivity : 0 ≤ exp (2*D)/2)))
    rw [div_mul_eq_mul_div, ← exp_add, show 2*D + -D = D by ring]

open Lean in
run_cmd do
  for nm in #[``doob_rows, ``path_telescope, ``path_interval, ``ratio_interval] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Context
end
