import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Recursion
import InfoTheory.Core
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability

namespace Threshold
variable {W M : Type} [Primcodable W] [Primcodable M]
variable {trivial : W → Prop} {family : W → List M} {accept : M → Prop}

/-- A finite-family reduction suffices. No uniform upper bound on the
size of a family or on any of its semidecision times is needed. -/
theorem family_not_re (hre : REPred trivial) (hu : ¬ ComputablePred trivial)
    (hc : Computable family)
    (hr : ∀ w, ¬ trivial w ↔ ∃ m ∈ family w, accept m) :
    ¬ REPred accept := by
  intro ha
  have h := re_preimage (re_exists_mem_list ha) hc
  exact not_core_of_re_of_not_computable hre hu (h.of_eq fun w => (hr w).symm)

variable {a : M → ℝ}

/-- A positive rational gap can be rounded down to 1/(k+1).
Testing the strict lower cut at k/(k+1) would then decide the positive
instances by enumeration. -/
theorem no_gap (hn : ¬ REPred fun m => 1 ≤ a m)
    (hl : REPred fun x : M × ℕ => (x.2:ℝ) / (x.2+1:ℝ) < a x.1) :
    ¬ ∃ k : M → ℕ, Computable k ∧
      ∀ m, a m < 1 → 1/((k m:ℝ)+1) ≤ 1-a m := by
  rintro ⟨k,hk,hg⟩
  apply hn
  have h := re_preimage hl (Computable.id.pair hk)
  apply h.of_eq
  intro m
  change ((k m:ℝ) / ((k m:ℝ)+1) < a m) ↔ 1 ≤ a m
  have he : (k m:ℝ) / ((k m:ℝ)+1) = 1 - 1/((k m:ℝ)+1) := by
    field_simp
    <;> ring
  rw [he]
  constructor
  · intro hm
    by_contra! hlt
    linarith only [hm,hg m hlt]
  · intro hm
    exact (sub_lt_self _ (by positivity)).trans_le hm

/-- Natural numerators and positive natural denominators encode all
positive rationals. Only the denominator is needed for the weaker gap. -/
theorem no_rational_gap (hn : ¬ REPred fun m => 1 ≤ a m)
    (hl : REPred fun x : M × ℕ => (x.2:ℝ) / (x.2+1:ℝ) < a x.1) :
    ¬ ∃ b : M → ℕ × ℕ, Computable b ∧
      ∀ m, a m < 1 → ((b m).1+1:ℝ)/((b m).2+1:ℝ) ≤ 1-a m := by
  rintro ⟨b,hb,hg⟩
  apply no_gap hn hl
  refine ⟨fun m => (b m).2,Computable.snd.comp hb,fun m hm => ?_⟩
  exact (div_le_div_of_nonneg_right (by simp) (by positivity)).trans (hg m hm)

theorem threshold (hre : REPred trivial) (hu : ¬ ComputablePred trivial)
    (hc : Computable family)
    (hr : ∀ w, ¬ trivial w ↔ ∃ m ∈ family w, accept m)
    (ha : ∀ m, a m ≤ 1) (he : ∀ m, a m = 1 ↔ accept m) :
    (¬ REPred fun m => 1 ≤ a m) ∧ (¬ ComputablePred fun m => 1 ≤ a m) := by
  have h : ¬ REPred fun m => 1 ≤ a m := by
    intro h
    apply family_not_re hre hu hc hr
    exact h.of_eq fun m => Iff.trans ⟨fun x => le_antisymm (ha m) x,fun x => x.ge⟩ (he m)
  exact ⟨h,fun h' => h h'.to_re⟩

end Threshold

open Lean in
run_cmd do
  for n in #[``Threshold.family_not_re, ``Threshold.no_gap, ``Threshold.no_rational_gap, ``Threshold.threshold] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
