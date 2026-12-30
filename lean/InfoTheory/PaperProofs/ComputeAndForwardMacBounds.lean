import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.EpiConverse
import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.TransportConverse
import Lean.Util.CollectAxioms

/-!
# Strict Converses and Exact High-SNR Scaling for Modulo-Sum Computation over the Symmetric Gaussian MAC

Top-level verification entry module for `paper/compute-and-forward-mac-bounds/main.tex`.

## Cited External Classical Theorems (`Support/CitedInputs.lean`)
Passed as explicit named `Prop` hypotheses (zero custom axioms, zero `sorry`):
- `ShannonEPI`: $n$-dimensional Shannon entropy power inequality (Shannon 1948, Stam 1959, Blachman 1965),
  with Gaussian witness `shannonEPI_gaussian`.
- `GaussianT2`: $n$-dimensional Gaussian Talagrand $T_2$ transport-entropy inequality
  (Talagrand 1996, Thm. 1.1), re-exported from `TwoWayRelayStrictConverse.GaussianT2`
  with witness `gaussianT2_self`.
- `KantorovichDuality`: Quadratic Wasserstein Kantorovich duality and optimal coupling existence
  on $\mathbb{R}^n$ (Villani 2009, Thms. 4.1 & 5.10), with witness `kantorovichDuality_self`.
- `SeparateDecoding`, `NestedLatticeCF`: Published achievability benchmarks (Nazer & Gastpar 2007, 2011),
  used ONLY for two-sided comparison brackets in Theorems 2(a) and 3(c).

## Exported Paper Results
- `lemma_1`: Lemma 1 (`lem:cutset`) — single-user cut-set entropy-power and divergence bounds.
- `lemma_2`: Lemma 2 (`lem:midpoint`) — smoothed midpoint inequality and perturbed-arm lower bounds.
- `theorem_1`: Theorem 1 (`thm:epi`) — transport-free smoothed-EPI converse.
- `theorem_2`: Theorem 2 (`thm:epi-asymp`) — exact `Θ(1/P)` high-SNR deficit and strictness for all `P ≥ 1`.
- `lemma_3`: Lemma 3 (`lem:deficit`) — one-arrow perturbed entropy-deficit bound.
- `theorem_3`: Theorem 3 (`thm:transport`) — all-SNR strict converse, `(1/8) P³` low-SNR scaling,
  and closed-form `P = 1` bound `< 0.485607` bits.
- `proposition_1`: Proposition 1 (`prop:cert` & Table I) — exact admissibility of all 12 rational
  Table I witnesses (paired with `NUMERIC` 6-digit outward-rounded certification in `code/certify_bounds.py`).
- `proposition_2`: Proposition 2 (`prop:two-input`) — two-input reduction and conditional
  wideband-slope criterion.
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics
open scoped Topology
open InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

/-- **Lemma 1 (`lem:cutset`)**: Single-user cut-set entropy-power and divergence bounds (eq. (4)). -/
alias lemma_1 := MACCode.lemma_1_cutset

/-- **Lemma 2 (`lem:midpoint`)**: Smoothed midpoint inequality and perturbed-arm lower bounds (eqs. (7)–(9)). -/
alias lemma_2 := MACCode.lemma_2_midpoint

/-- **Theorem 1 (`thm:epi`)**: Transport-free smoothed-EPI converse (eq. (10), `B_EPI(P, t)`, and `C_comp(P)`). -/
alias theorem_1 := theorem_1_epi

/-- **Theorem 2 (`thm:epi-asymp`)**: Exact `Θ(1/P)` high-SNR deficit and strictness for all `P ≥ 1`. -/
alias theorem_2 := theorem_2_epi_asymp

/-- **Lemma 3 (`lem:deficit`)**: One-arrow perturbed entropy-deficit bound (eq. (15)). -/
alias lemma_3 := lemma_3_deficit

/-- **Theorem 3 (`thm:transport`)**: All-SNR strict converse, `(1/8) P³` low-SNR scaling,
and closed-form `P = 1` bound `< 0.485607` bits. -/
alias theorem_3 := theorem_3_transport

/-- **Proposition 1 (`prop:cert` & Table I)**: Exact admissibility of all 12 rational witnesses
in Table I (6 Theorem 3 witnesses and 6 Theorem 1 witnesses), together with certified bounds
for every admissible witness. -/
theorem proposition_1 (hEPI : ShannonEPI) (hT2 : GaussianT2) (hK : KantorovichDuality) :
    (∀ w ∈ table1TransportWitnesses,
      TransportAdm w.1 w.2.1 w.2.2 ∧
        (Ccomp w.1 ≤ (CapR w.1 - gammaFunc w.1 w.2.1 w.2.2) / Real.log 2)) ∧
    (∀ w ∈ table1EpiWitnesses,
      (0 < w.1 ∧ 0 ≤ w.2 ∧ w.2 ≤ 1) ∧
        Ccomp w.1 ≤ BEPI w.1 w.2 / Real.log 2) := by
  constructor
  · intro w hw
    have hadm := table1_transport_witnesses_adm w hw
    exact ⟨hadm, (theorem_3a_transport hEPI hT2 hK hadm).2.2⟩
  · intro w hw
    have ⟨hP, ht0, ht1⟩ := table1_epi_witnesses_adm w hw
    exact ⟨⟨hP, ht0, ht1⟩, (theorem_1_epi hEPI hP ht0 ht1
      (s2 := (1 + w.2) ^ 2 + (1 - w.2) ^ 2) le_rfl).2.2.2⟩

/-- **Proposition 2 (`prop:two-input`)**: Two-input reduction (eq. (21)) and conditional
wideband-slope criterion (eq. (22)). -/
alias proposition_2 := proposition_2_two_input

/-- The optimized capacity bound in Theorem 1. -/
theorem theorem_1_inf (hEPI : ShannonEPI) {P : ℝ} (hP : 0 < P) :
    Ccomp P ≤ sInf (BEPI P '' Set.Icc 0 1) / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ h2]
  refine le_csInf ?_ ?_
  · exact ⟨BEPI P 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
  exact (le_div_iff₀ h2).mp ((theorem_1 hEPI hP ht ht' le_rfl).2.2.2)

/-- Sandwich the lattice gap and the computation gap in nats. The outer
lattice bounds both have leading term 1/(4P). -/
theorem theorem_2_lattice (hEPI : ShannonEPI) (hLat : NestedLatticeCF)
    {P : ℝ} (hP : 1 ≤ P) :
    let gap := CapR P - (1 / 2 : ℝ) * Real.log (1 / 2 + P)
    1 / (4 * (1 + P)) ≤ gap ∧ gap ≤ 1 / (4 * P) ∧
    CapR P - BEPI P (1 / P) ≤ CapR P - Ccomp P * Real.log 2 ∧
    CapR P - Ccomp P * Real.log 2 ≤ gap := by
  intro gap
  have hp : 0 < P := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlat := (le_max_right _ _).trans (hLat P hp)
  rw [Real.logb, ← mul_div_assoc, div_le_iff₀ h2] at hlat
  have hepi := (le_div_iff₀ h2).mp (((theorem_2 hEPI).1 P hP).2.2)
  refine ⟨?_, ?_, sub_le_sub_left hepi _, sub_le_sub_left hlat _⟩
  · have h := Real.log_le_sub_one_of_pos
      (show 0 < (1 / 2 + P) / (1 + P) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have e : (1 / 2 + P) / (1 + P) - 1 = -2 * (1 / (4 * (1 + P))) := by
      field_simp
      ring
    rw [e] at h
    unfold gap CapR
    linarith
  · have h := Real.log_le_sub_one_of_pos
      (show 0 < (1 + P) / (1 / 2 + P) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have e : (1 + P) / (1 / 2 + P) - 1 ≤ 2 * (1 / (4 * P)) := by
      field_simp
      nlinarith
    unfold gap CapR
    linarith

/-- The liminf and limsup formulation of the low-power bracket. -/
theorem theorem_3_limits (hEPI : ShannonEPI) (hT2 : GaussianT2) (hK : KantorovichDuality)
    (hSD : SeparateDecoding) :
    let f := fun P : ℝ => ((1 / 2 : ℝ) * P - Ccomp P * Real.log 2) / P ^ 2
    1 / 4 ≤ liminf f (𝓝[>] 0) ∧ liminf f (𝓝[>] 0) ≤ limsup f (𝓝[>] 0) ∧
      limsup f (𝓝[>] 0) ≤ 1 / 2 := by
  intro f
  have hb := ((theorem_3 hEPI hT2 hK).2.2.2.2.1 hSD).2
  have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun x : ℝ => 1 / 4 - x) (𝓝[>] 0) (𝓝 (1 / 4)) := by
    simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub h0
  have hu : Tendsto (fun x : ℝ => 1 / 2 + x) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h0
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := h0.eventually (gt_mem_nhds zero_lt_one)
  have ha : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) f := by
    refine ⟨2, ?_⟩
    change ∀ᶠ x : ℝ in 𝓝[>] 0, f x ≤ 2
    filter_upwards [hb, hsmall] with x hx hx'
    exact hx.2.trans (by linarith)
  have hd : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) f := by
    refine ⟨-1, ?_⟩
    change ∀ᶠ x : ℝ in 𝓝[>] 0, -1 ≤ f x
    filter_upwards [hb, hsmall] with x hx hx'
    exact le_trans (by linarith) hx.1
  refine ⟨?_, liminf_le_limsup ha hd, ?_⟩
  · exact hl.liminf_eq.symm.le.trans (liminf_le_liminf (hb.mono fun _ h => h.1)
      hl.isBoundedUnder_ge ha.isCoboundedUnder_ge)
  · exact (limsup_le_limsup (hb.mono fun _ h => h.2) hd.isCoboundedUnder_le
      hu.isBoundedUnder_le).trans hu.limsup_eq.le

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds

open Lean InfoTheory.PaperProofs.ComputeAndForwardMacBounds in
run_cmd
  for result in [
      ``theorem_1_inf, ``theorem_2_lattice, ``theorem_3_limits,
      ``lemma_1, ``lemma_2, ``theorem_1, ``theorem_2,
      ``deficit_step1_feasibility, ``lemma_3, ``gamma_lt_cap, ``theorem_3, ``proposition_1, ``proposition_2,
      ``MACCode.fano, ``CcompGroup_le_of_RMI_le,
      ``diffEnt_degraded_le, ``phi_midpoint, ``klDiv_smLaw_gam,
      ``shannonEPI_gaussian, ``kantorovichDuality_self, ``ccomp_nonneg,
      ``log_two_bounds, ``BEPI_one_three_eighths_lt_bits, ``transport_P1_closed_lt_bits,
      ``table1_transport_witnesses_adm, ``table1_epi_witnesses_adm
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
