import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageAchievableParameters
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageKLAchievable
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageConverseLimit

/-! The operational first-order average-error KL constant on finite
full-support output alphabets. -/

open InfoTheory InfoTheory.Bridge Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u v

variable {Y : Type u} {Z : Type v} [Fintype Y] [Fintype Z] [DecidableEq Y]

/-- The positive-divergence part of the average-error theorem, for output
alphabets on which the innocent rows have full support. -/
theorem average_kl_capacity_full_support
    (hBEY : PetrovBerryEsseenFiniteIID.{u}) (hBEZ : PetrovBerryEsseenFiniteIID.{v})
    (B : DMC Bool Y) (W : DMC Bool Z)
    (hB : ∀ y, 0 < B.trans false y) (hW : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {ε δ : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    let C := klNats (dmcRow B true) (dmcRow B false) /
      Real.sqrt (chiSqDivergence (dmcRow W true) (dmcRow W false)) * phiRoot (1-ε) δ
    Tendsto (fun n : ℕ => Real.log (averageCovertMax B W n ε (averageKLCover W n δ)) /
      Real.sqrt (n : ℝ)) atTop (𝓝 C) := by
  let D := klNats (dmcRow B true) (dmcRow B false)
  let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
  let d := D / Real.sqrt χ
  let C := d * phiRoot (1-ε) δ
  have hd : 0 < d := div_pos hD (Real.sqrt_pos.mpr hχ)
  change Tendsto _ atTop (𝓝 C)
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    let L := (b+C)/2
    have hLb : b < L := by dsimp [L]; linarith
    have hLC : L < C := by dsimp [L]; linarith
    have hb' : L/d < phiRoot (1-ε) δ := (div_lt_iff₀ hd).mpr (by
      simpa only [C, mul_comm] using hLC)
    obtain ⟨a,ha,hLa,ε',hε',hμ,he,hφ⟩ := average_achievable_parameters hε.1 hε.2 hδ hb'
    have haL : L < a / Real.sqrt χ * D := by
      have h := (div_lt_iff₀ hd).mp hLa
      convert h using 1
      dsimp [d]
      ring
    have h := average_kl_achievable_target hBEY hBEZ B W hB hW rfl hD rfl hχ ha hμ
      hε'.1 (hε'.2.trans hε.2) he.le hε.2 hφ haL
    filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
    have hnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn₀)
    exact hLb.trans_le ((le_div_iff₀ hnpos).mpr hn)
  · intro b hb
    let L := (C+b)/2
    have hCL : C < L := by dsimp [L]; linarith
    have hLb : L < b := by dsimp [L]; linarith
    have h := average_kl_converse hBEZ B W hB hW hD hχ hε hδ hCL
    filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hN hn₀
    have hnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn₀)
    have hbnd := averageKLMax_log_le_of_code_bound B W n hε.1.le hε.2 hδ.le hW
      (L := L * Real.sqrt (n : ℝ))
      (fun hm hK enc dec herr hcov => (hN hm hK enc dec herr hcov).le)
    exact ((div_le_iff₀ hnpos).mpr hbnd).trans_lt hLb

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``average_kl_capacity_full_support
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "average_kl_capacity_full_support depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
