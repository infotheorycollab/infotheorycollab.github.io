import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Outer
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {t : ℕ} {α β : Type} {u v : ℝ}
open Filter
open scoped Topology
variable {P Q : ℕ → ℕ} {R T E : ℝ}

def LowerRate (P : ℕ → ℕ) (R : ℝ) :=
  ∀ u : ℝ, u < R → ∀ᶠ t : ℕ in atTop, 2*(2:ℝ)^(u*t) ≤ P t

theorem slack (c : ℝ) (h : u < v) :
    ∀ᶠ t : ℕ in atTop, c+u*t ≤ v*t := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (c/(v-u)))] with t ht
  linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp ht]

theorem lower_of_liminf (hp : ∀ t, 0 < P t)
    (h : R ≤ liminf (fun t => rate t (P t)) atTop) : LowerRate P R := by
  intro u hu
  obtain ⟨w,hw,hw'⟩ := exists_between hu
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun t => rate t (P t)) := by
    refine ⟨0,?_⟩
    change ∀ᶠ t : ℕ in atTop, 0 ≤ rate t (P t)
    apply Eventually.of_forall
    intro t
    unfold rate
    exact div_nonneg (logb_nonneg (by norm_num)
      (by exact_mod_cast (show 1 ≤ P t from hp t))) (by positivity)
  filter_upwards [eventually_lt_of_lt_liminf (hw'.trans_le h) hb,slack 1 hw,
    eventually_gt_atTop 0] with t ht he hn
  have hs := he.trans (mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg t))
  have hh := rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) hs
  rw [rpow_add (by norm_num : (0:ℝ) < 2),rpow_one,rate_power hn (hp t)] at hh
  exact hh

open Lean in
run_cmd do
  for n in #[``LowerRate, ``slack, ``lower_of_liminf] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
