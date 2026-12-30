import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Absorb
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Variational

/-! The only hypothesis below is the uniform localization estimate of
Lemma 1(2), with its stated constants and actual log-embedding rate. -/
noncomputable section
open Real Matrix Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Context Reset

def Localization : Prop :=
  ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
    ∀ L : ℕ, 1000 ≤ L → ∀ d : ℝ, 0 ≤ d → d ≤ d₀ → ∀ X : StationaryLaw,
      |X.A d - X.reward L d| ≤ C*L*d * X.badMass L + C * exp (-c*L)

theorem capacity_approx_of_localization (h : Localization) :
    ∃ b c C : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧
      ∀ L : ℕ, 1000 ≤ L → ∀ d : ℝ, 0 ≤ d → d ≤ b / (L * log L) →
        ∃ (lam : ℝ) (r : Word (7*L) → ℝ), 0 < lam ∧ (∀ i, 0 < r i) ∧
          transition shift (base (V L d)) *ᵥ r = lam • r ∧
          |excess d - pressure lam d| ≤ C * exp (-c*L) := by
  obtain ⟨c,C,d₀,hc,hC,h₀,hlo⟩ := h
  let b := min (1/1000000:ℝ) (min d₀ (1/(64*C)))
  refine ⟨b,min c (1/8),C+73,by unfold b; positivity,by positivity,by positivity,?_⟩
  intro L hl d hd hb
  have hl' : (1000:ℝ) ≤ L := by exact_mod_cast hl
  have hlog : 1 ≤ log L := by
    rw [← exp_le_exp,exp_log (by positivity : (0:ℝ) < L)]
    linarith [exp_one_lt_three]
  have hp : 0 < (L:ℝ)*log L := by positivity
  have hd' := hb.trans (div_le_div_of_nonneg_right (min_le_left _ _) hp.le)
  have hu : d < 1/2 := by
    linarith [(real_disk (by omega : 6 ≤ L) hd hd').1]
  have hb' : d * L ≤ b := by
    rw [le_div_iff₀ hp] at hb
    linarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ d * L)]
  have hb'' := hb'.trans (min_le_right _ _)
  have hs : d ≤ d₀ := by nlinarith [hb''.trans (min_le_left _ _)]
  have hw : C*L*d ≤ (1-d)/16 := by
    have := (le_div_iff₀ (by positivity : 0 < 64*C)).mp (hb''.trans (min_le_right _ _))
    linarith
  have ht (X : StationaryLaw) :
      |X.A d - X.reward L d| ≤ (1-d)/16 * X.badMass L + C * exp (-c*L) :=
    (hlo L hl d hd hs X).trans (add_le_add
      (mul_le_mul_of_nonneg_right hw (sum_nonneg fun _ _ => X.nonneg _)) le_rfl)
  obtain ⟨lam,r,ha,hr,he,hbnd⟩ := pressure_of_localization (by omega : 6 ≤ L) hd hd' hu
    (fun X => X.A d) (E := excess d)
    (stationary_variational hd (by linarith : d < 1)).2.isLUB ht
  refine ⟨lam,r,ha,hr,he,hbnd.trans ?_⟩
  rw [add_mul]
  have hq := neg_le_neg (min_le_left c (1/8))
  have ht' := neg_le_neg (min_le_right c (1/8))
  exact add_le_add
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _))) hC.le)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg L)])) (by norm_num))

open Lean in
run_cmd do
  for ax in ← collectAxioms ``capacity_approx_of_localization do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
