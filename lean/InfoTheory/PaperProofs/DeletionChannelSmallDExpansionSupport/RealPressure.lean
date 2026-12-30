import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Pressure
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Realization

/-! The variational bound for the actual finite-memory potential, with a
strictly positive inverse input and an explicit bad-event penalty. -/
noncomputable section
open Real Matrix Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Context Reset

variable {L : ℕ} {d : ℝ}

theorem output_badMass (X : StationaryLaw) (hd : 0 ≤ d) (hd' : d < 1/2)
    (hs : d * L ≤ 1/2) :
    X.badMass L / 2 ≤ (X.output d hd hd').badMass L := by
  have he : 1/2 ≤ (1-d)^(L-1) := by
    have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ -d by linarith) (L-1)
    rw [← sub_eq_add_neg] at hh
    have hc : ((L-1:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    linarith [mul_le_mul_of_nonneg_left hc hd]
  rw [StationaryLaw.badMass, StationaryLaw.badMass, sum_div]
  apply sum_le_sum
  intro x _
  have hx := zero_skip X.consistent X.nonneg hd (by linarith) (List.ofFn x)
  rw [List.length_ofFn] at hx
  exact (show X.probN x / 2 ≤ _ from by
    rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_right he (X.nonneg _)).trans hx

def pressure (lam d : ℝ) := (1-d) * (log 2 + log lam) - log 2

def objective (L : ℕ) (d : ℝ) (Y : StationaryLaw) :=
  (1-d) * (Y.rate + Y.mean (V L d)) - log 2

theorem real_pressure (hl : 6 ≤ L) (h₀ : 0 ≤ d)
    (hd : d ≤ (1/1000000:ℝ) / (L * log L)) (hu : d < 1/2) :
    ∃ (lam : ℝ) (r : Word (7*L) → ℝ) (X : StationaryLaw),
      0 < lam ∧ (∀ i, 0 < r i) ∧
      transition shift (base (V L d)) *ᵥ r = lam • r ∧
      X.badMass L ≤ exp (-(L:ℝ)/4) ∧
      objective L d (X.output d h₀ hu) = pressure lam d ∧
      ∀ A : StationaryLaw, objective L d (A.output d h₀ hu) ≤
        pressure lam d - (1-d)/16 * A.badMass L + exp (-(L:ℝ)/8) / L := by
  obtain ⟨_,hD,hV,hs,ht⟩ := real_disk hl h₀ hd
  obtain ⟨lam,r,pi,hlam,hr,he,_,_,_,_,hrow,hc,hp,hthin,hshort⟩ := realization_small hl h₀ hd
  let p := doob shift (base (V L d)) lam r
  let μ := cyl pi (inverseLetters (letter shift p) (-d/(1-d)))
  let X : StationaryLaw := ⟨μ,hc,fun w => (hp w).le⟩
  refine ⟨lam,r,X,hlam,hr,he,?_,?_,?_⟩
  · apply bad_reference X.probN (by omega)
    intro x
    have hh := hshort (List.ofFn x) (by simp; omega)
    rw [weight, List.length_ofFn, one_div, inv_pow, ← div_eq_mul_inv] at hh
    exact hh.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · rw [objective, attained_pressure _ hlam hr _ pi hthin]
    rfl
  · intro A
    let D := 72 * d * log L
    have hb (i a) : exp (-D)/2 ≤ base (V L d) i a ∧ base (V L d) i a ≤ exp D/2 := by
      obtain ⟨ha,hb⟩ := abs_le.mp (hV (shift i a))
      exact ⟨div_le_div_of_nonneg_right (exp_le_exp.mpr ha) (by norm_num),
        div_le_div_of_nonneg_right (exp_le_exp.mpr hb) (by norm_num)⟩
    have hw (i) (y : Word L) : pathWeight shift p (List.ofFn y) i ≤ 2 / 2^L := by
      have hh := (abs_le.mp (short_path (shift_memory (by omega)) hlam hr he hb hD hs
        (List.ofFn y) (by simp; omega) i)).2
      rw [List.length_ofFn, one_div, inv_pow] at hh
      rw [div_eq_mul_inv]
      unfold p
      linarith [show 0 < ((2:ℝ)^L)⁻¹ by positivity]
    have hh := pressure_penalty (V L d) hlam hr hrow (by omega : 4 ≤ L) (A.output d h₀ hu) hw
    have hdL : d * L ≤ 1/2 := by
      rw [abs_div, abs_neg, abs_of_nonneg h₀, abs_of_pos (by linarith : 0 < 1-d),
        ← mul_div_assoc, div_le_iff₀ (by linarith)] at ht
      push_cast at ht
      linarith
    have hbad := output_badMass A h₀ hu hdL
    unfold objective pressure
    have hpos : 0 ≤ 1-d := by linarith
    linarith [mul_le_mul_of_nonneg_left hh hpos, mul_le_mul_of_nonneg_left hbad hpos,
      mul_nonneg h₀ (show 0 ≤ exp (-(L:ℝ)/8) / L by positivity)]

open Lean in
run_cmd do
  for nm in #[``output_badMass, ``real_pressure] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
