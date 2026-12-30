import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.FloorRates
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.GadgetCut
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

open Filter Real
variable {Ω : ℕ → Type} [∀ m, Fintype (Ω m)]

abbrev Scheme (Ω : ℕ → Type) := (m t : ℕ) → Finset (Ω m) → Prop

def Perfect (C : Scheme Ω) (R : ℝ) :=
  0 ≤ R ∧ ∀ᶠ t : ℕ in atTop, C (messages t R) t univ

def Success (C : Scheme Ω) (δ R : ℝ) :=
  0 ≤ R ∧ ∀ᶠ t : ℕ in atTop, ∃ G, C (messages t R) t G ∧
    δ * Fintype.card (Ω (messages t R)) ≤ (G.card : ℝ)

def GadgetReliable (C : Scheme Ω) (R : ℝ) := ∀ ε : ℝ, 0 < ε → Success C (1-ε) R

theorem Perfect.reliable {C : Scheme Ω} {R : ℝ} (h : Perfect C R) : GadgetReliable C R := by
  intro ε he
  refine ⟨h.1,?_⟩
  filter_upwards [h.2] with t ht
  refine ⟨univ,ht,?_⟩
  rw [card_univ]
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ he.le)

theorem single_limit {R δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ t : ℕ in atTop, δ*(messages t R:ℝ) ≤ 2^t) : R ≤ 1 := by
  by_contra! hh
  obtain ⟨u,hu,hu'⟩ := exists_between hh
  obtain ⟨t,ht,hf,hs⟩ := (h.and ((floor_lower R u hu').and
    (slack (logb 2 δ⁻¹) hu))).exists
  have he := rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) hs
  rw [rpow_add (by norm_num : (0:ℝ) < 2),rpow_logb (by norm_num) (by norm_num)
    (by positivity),one_mul,rpow_natCast] at he
  rw [inv_mul_le_iff₀ hd] at he
  linarith only [ht,he,mul_le_mul_of_nonneg_left hf hd.le,show 0 < (2:ℝ)^t by positivity]

open Lean in
run_cmd do
  for n in #[``Scheme, ``Perfect, ``Success, ``GadgetReliable, ``Perfect.reliable, ``single_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
