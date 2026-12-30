import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.ScheduledRate
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Characterization
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

open scoped ENNReal

def ceilingRate (b : ℕ) : ℝ≥0∞ :=
  if b = 0 then ⊤ else ENNReal.ofReal (1/(b:ℝ))

def fixedSuccess (N : MultiSourceDAG V K) (δ : ℝ) (r : ℝ) :=
  WithLoss (Free (N := N)) r (fun _ => 1-δ)

theorem Schedule.lower (P : Schedule N b) (hk : 0 < K) {δ : ℝ}
    (hd : 0 < δ) (hu : δ < 1) :
    min (ceilingRate b) (capacity (fixedSuccess N δ)) ≤ capacity (Exact (Free (N := N))) := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  unfold capacity at h₂
  obtain ⟨R,hR⟩ := lt_iSup_iff.mp h₂
  obtain ⟨ha,hR'⟩ := lt_iSup_iff.mp hR
  have he : 0 < 1-δ := sub_pos.mpr hu
  have hl : 1-δ < 1 := sub_lt_self _ hd
  by_cases hb : b = 0
  · apply hR'.not_ge
    apply capacity_lower
    intro r hr hh
    exact P.achieve hk he hl hr hh (by simp [hb]) ha
  rw [ceilingRate,if_neg hb] at h₁
  have hp : 0 < (b:ℝ) := by positivity
  have hh : ENNReal.ofReal (min (1/(b:ℝ)) R) ≤ capacity (Exact (Free (N := N))) := by
    apply capacity_lower
    intro r hr hlt
    obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hlt
    exact P.achieve hk he hl hr h₄ ((lt_div_iff₀ hp).mp h₃).le ha
  rcases le_total (1/(b:ℝ)) R with hle|hle
  · rw [min_eq_left hle] at hh
    exact h₁.not_ge hh
  rw [min_eq_right hle] at hh
  exact hR'.not_ge hh

theorem Schedule.bounds (P : Schedule N b) (hk : 0 < K) {δ : ℝ}
    (hd : 0 < δ) (hu : δ < 1) :
    min (ceilingRate b) (capacity (fixedSuccess N δ)) ≤ capacity (Exact (Free (N := N))) ∧
    capacity (Exact (Free (N := N))) ≤ capacity (Vanishing (Free (N := N))) ∧
    capacity (Vanishing (Free (N := N))) ≤ capacity (fixedSuccess N δ) :=
  ⟨P.lower hk hd hu,capacity_mono (fun _ h => h.vanishes),
    capacity_mono (fun _ h => h _ (sub_pos.mpr hu))⟩

open Lean in
run_cmd do
  for n in #[``ceilingRate, ``fixedSuccess, ``Schedule.lower, ``Schedule.bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
