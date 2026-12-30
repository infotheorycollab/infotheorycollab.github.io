import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.GadgetRates
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Characterization
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

open Filter
variable {Ω : ℕ → Type} [∀ m, Fintype (Ω m)]

def RateOne (C : Scheme Ω) (δ : ℝ) :=
  capacity (Perfect C) = 1 ∧ capacity (GadgetReliable C) = 1 ∧ capacity (Success C δ) = 1

theorem scheme_one {C : Scheme Ω} {δ : ℝ} (hd : 0 < δ) (hu : δ < 1)
    (hp : ∀ m, 0 < m → Nonempty (Ω m))
    (ha : ∀ R, 0 ≤ R → R < 1 → Perfect C R)
    (hb : ∀ {m t G}, C m t G → G.card*m ≤ Fintype.card (Ω m)*2^t) :
    RateOne C δ := by
  have hx : capacity (Perfect C) ≤ capacity (GadgetReliable C) :=
    capacity_mono (fun _ h => h.reliable)
  have hy : capacity (GadgetReliable C) ≤ capacity (Success C δ) := by
    apply capacity_mono
    intro R h
    simpa using h (1-δ) (sub_pos.mpr hu)
  have hl : 1 ≤ capacity (Perfect C) := by simpa using capacity_lower ha
  have hz : capacity (Success C δ) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply capacity_upper
    intro R h
    apply single_limit hd
    filter_upwards [h.2] with t ht
    obtain ⟨G,hG,hc⟩ := ht
    let m := messages t R
    letI := hp m (msg_pos t R)
    have hm : 0 < (Fintype.card (Ω m):ℝ) := by exact_mod_cast Fintype.card_pos
    have hb' : (G.card:ℝ)*m ≤ (Fintype.card (Ω m):ℝ)*2^t := by exact_mod_cast hb hG
    apply (mul_le_mul_iff_right₀ hm).mp
    rw [← mul_assoc,mul_comm _ δ]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans hb'
  exact ⟨le_antisymm (hx.trans (hy.trans hz)) hl,le_antisymm (hy.trans hz) (hl.trans hx),
    le_antisymm hz (hl.trans (hx.trans hy))⟩

open Lean in
run_cmd do
  for n in #[``RateOne, ``scheme_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
