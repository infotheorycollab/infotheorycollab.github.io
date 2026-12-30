import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealPressure
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Duality

/-! The real exponential estimate, conditional only on the stationary
variational identity and the localization inequality. The hypotheses are
kept explicit so that neither can be mistaken for a formalized result. -/
noncomputable section
open Real Matrix
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Context Reset

theorem tail_exp (L : ℕ) : 72 / 2^L ≤ 72 * exp (-(L:ℝ)/8) := by
  have hx : exp (1/8) ≤ 2 := by
    have hh := Real.add_one_le_exp (-(1/8 : ℝ))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hh
    linarith
  rw [show -(L:ℝ)/8 = -((L:ℝ)*(1/8)) by ring,exp_neg,exp_nat_mul,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (exp_pos _).le hx L)

variable {L : ℕ} {d E ε : ℝ}

def localizedRate (d : ℝ) (h₀ : 0 ≤ d) (hu : d < 1/2) (A : StationaryLaw → ℝ)
    (X : StationaryLaw) :=
  (1-d) * (X.output d h₀ hu).rate + A X - log 2

theorem pressure_of_localization (hl : 6 ≤ L) (h₀ : 0 ≤ d)
    (hd : d ≤ (1/1000000:ℝ) / (L * log L)) (hu : d < 1/2)
    (A : StationaryLaw → ℝ)
    (hstat : IsLUB (Set.range (localizedRate d h₀ hu A)) E)
    (hloc : ∀ X : StationaryLaw,
      |A X - X.reward L d| ≤ (1-d)/16 * X.badMass L + ε) :
    ∃ (lam : ℝ) (r : Word (7*L) → ℝ), 0 < lam ∧ (∀ i, 0 < r i) ∧
      transition shift (base (V L d)) *ᵥ r = lam • r ∧
      |E - pressure lam d| ≤ ε + 73 * exp (-(L:ℝ)/8) := by
  have hl' : (6:ℝ) ≤ L := by exact_mod_cast hl
  have hlog : 1 ≤ log L := by
    rw [← exp_le_exp, exp_log (by positivity : (0:ℝ) < L)]
    linarith [exp_one_lt_three]
  have hh := (le_div_iff₀ (by positivity : 0 < (L:ℝ) * log L)).mp hd
  have hd' : ‖(d:ℂ)‖ ≤ (1/100:ℝ)/L := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ d * L)]
  obtain ⟨lam,r,X,ha,hb,he,hx,hp,hall⟩ := real_pressure hl h₀ hd hu
  refine ⟨lam,r,ha,hb,he,abs_le.mpr ⟨?_,?_⟩⟩
  · have hlow := hstat.1 (Set.mem_range_self X)
    have hbad : (1-d)/16 * X.badMass L ≤ exp (-(L:ℝ)/8) :=
      (mul_le_mul_of_nonneg_left hx (by linarith)).trans
        ((mul_le_of_le_one_left (exp_pos _).le (by linarith)).trans (exp_le_exp.mpr (by linarith)))
    unfold localizedRate at hlow
    unfold objective at hp
    linarith [(abs_le.mp (hloc X)).1, (abs_le.mp (X.reward_duality hl h₀ hu hd')).1,tail_exp L]
  · rw [sub_le_iff_le_add]
    apply hstat.2
    rintro _ ⟨Y,rfl⟩
    have hy := hall Y
    unfold localizedRate
    unfold objective at hy
    have ht := div_le_self (exp_pos (-(L:ℝ)/8)).le (show (1:ℝ) ≤ L by linarith)
    linarith [(abs_le.mp (hloc Y)).2, (abs_le.mp (Y.reward_duality hl h₀ hu hd')).2,tail_exp L]

open Lean in
run_cmd do
  for nm in #[``tail_exp,``pressure_of_localization] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
