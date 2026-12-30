import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsSpanningFamilies

/-! Transfer the threshold limit to the standard Borel output domain. -/

open MeasureTheory Filter Set
open scoped Topology
namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation
universe v

def BorelDecodes {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) (s : ℝ) : Prop :=
  ∀ (A : Type v) [MeasurableSpace A] [StandardBorelSpace A] (c : BinaryObservation A), c.IsOutputSymmetric →
    c.entropy ≤ s → Decodes lam ρ c

/-- The manuscript's universal BMS BP entropy threshold. -/
noncomputable def borelEntropyThreshold {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) : ℝ :=
  sSup {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ BorelDecodes lam ρ s}

theorem le_borelEntropyThreshold {I J : Type v} [Fintype I] [Fintype J]
    {lam : DegreeLaw I} {ρ : DegreeLaw J} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : BorelDecodes lam ρ s) : s ≤ borelEntropyThreshold lam ρ := by
  let S : Set ℝ := {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ BorelDecodes lam ρ x}
  have hb : BddAbove S := ⟨1, fun _ hx => hx.1.2⟩
  exact le_csSup hb ⟨hs, h⟩

/-- The general converse bounds the universal threshold by the design
redundancy. Each entropy value in the defining interval is realized by a BSC. -/
theorem borelEntropyThreshold_le_capacity {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) :
    borelEntropyThreshold lam ρ ≤ ρ.polynomialIntegral / lam.polynomialIntegral := by
  unfold borelEntropyThreshold
  apply csSup_le
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    intro A _ _ c _ hc
    exact decodes_of_entropy_zero lam ρ c (le_antisymm hc c.entropy_nonneg)
  · intro s hs
    obtain ⟨hs, hAll⟩ := hs
    let p := InfoTheory.invBinaryEntropy s
    have hp := InfoTheory.Bridge.invBinaryEntropy_mem_Icc hs.1 hs.2
    have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
    let c := binarySymmetric.{v} p hp'
    have hc : c.entropy = s := (entropy_binarySymmetric p hp').trans
      (InfoTheory.Bridge.binaryEntropy_invBinaryEntropy hs.1 hs.2)
    have hSym := binarySymmetric_outputSymmetric p hp'
    rw [← hc]
    exact entropy_le_capacity_of_decodes lam ρ c hSym (hAll _ c hSym hc.le)

theorem universal_le_borelEntropyThreshold {I J : Type v} [Fintype I] [Fintype J]
    (lam : DegreeLaw I) (ρ : DegreeLaw J) :
    universalEntropyThreshold lam ρ ≤ borelEntropyThreshold lam ρ := by
  unfold universalEntropyThreshold
  apply csSup_le
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    intro A _ c _ hc
    exact decodes_of_entropy_zero lam ρ c (le_antisymm hc c.entropy_nonneg)
  · intro s hs
    exact le_borelEntropyThreshold hs.1 (fun A _ _ c => hs.2 A c)

/-- Transfer convergence for eventually exact-rate degree laws with varying
finite branch sets. -/
theorem borelEntropyThreshold_limit {R : ℝ} {L B : ℕ → ℝ}
    (hL : Tendsto L atTop (𝓝 (1 - R)))
    (h : ∀ᶠ n in atTop, ∃ (I J : Type v) (iI : Fintype I) (iJ : Fintype J),
      letI : Fintype I := iI
      letI : Fintype J := iJ
      ∃ (lam : DegreeLaw I) (ρ : DegreeLaw J),
        1 - ρ.polynomialIntegral / lam.polynomialIntegral = R ∧
        L n = universalEntropyThreshold lam ρ ∧ B n = borelEntropyThreshold lam ρ) :
    Tendsto B atTop (𝓝 (1 - R)) := by
  have hb : ∀ᶠ n in atTop, L n ≤ B n ∧ B n ≤ 1 - R := by
    filter_upwards [h] with n hn
    obtain ⟨I, J, iI, iJ, lam, ρ, hr, hl, hb⟩ := hn
    rw [hl, hb]
    exact ⟨universal_le_borelEntropyThreshold lam ρ,
      (borelEntropyThreshold_le_capacity lam ρ).trans_eq (by linarith only [hr])⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
    (hb.mono fun _ hx => hx.1) (hb.mono fun _ hx => hx.2)

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

open Lean InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation in
run_cmd do
  for result in [``borelEntropyThreshold_le_capacity, ``universal_le_borelEntropyThreshold,
      ``borelEntropyThreshold_limit] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
