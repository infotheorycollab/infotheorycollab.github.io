import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.QuarticGap
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapExpansion
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RenewalDivergence
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FairAnalytic
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunTheorem
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Uniqueness
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PressureModel
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PressureDisk
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PotentialNorm
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Approximation
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Anchor
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealApprox
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BadBlocks

/-! Small-deletion rates of renewal inputs and capacity.

* Propositions 1 and 2: `stationary_variational`, `Renewal.renewal_rate`.
* Renewal inputs: `Embedding.joint_embedding`, `Embedding.fair_analytic`, `Singular.right_smooth`, `Singular.divergence`.
* Capacity: `fair_bad_block`, `localization`, `inverse_thinning_approximation`, `Spectral.real_match`, `Stretch.embedding_moment`, `Stretch.potential_norm`, `pressure_model`, `capacity_expansion`.
* The gap between them: `Singular.gap_expansion` and `Singular.low_order` without external input. `Singular.quartic_gap` and `Singular.IsGapExpansion.from_four` assume the published agreement through degree two (`Singular.BenchmarkAgreement`). -/
noncomputable section
open scoped Classical
open Finset Real
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {L : ℕ}

/-- Lemma 1(1), with the explicit constant from its proof. -/
theorem fair_bad_block (L : ℕ) :
    ((univ.filter (IsBad (L := L))).card : ℝ) / (Fintype.card (Word L) : ℝ)
      ≤ exp (-2 * (1/4 : ℝ) * L) := by
  have eq : univ.filter (IsBad (L := L)) = badWords L := by
    ext x
    simp [mem_badWords]
  simpa only [eq, Word, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat] using bad_probability L

open Gevrey Filter
open scoped Topology

def capacityCoefficient := bitCoeff Spectral.finitePressure 1000

/-- Theorem 2 of the paper. A single choice of parameters controls all scales and orders.
The last clause compares against any independently established quadratic expansion. -/
theorem capacity_expansion :
    ∃ b c B K : ℝ, ScaleModel Spectral.finitePressure (fun x => excess x) 1000 b c B ∧
      0 < K ∧
      (∀ j : ℕ, 1 ≤ j →
        Tendsto (fun L => coefficient (Spectral.finitePressure L) j / (log 2:ℝ))
          atTop (𝓝 (capacityCoefficient j:ℂ)) ∧
        |capacityCoefficient j| ≤ K^j * j.factorial) ∧
      (∀ m : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 0 < x → x ≤ radius b 1000 →
        |binaryDeletionCapacity x - (1-binaryEntropy x +
          ∑ j ∈ range m, capacityCoefficient (j+1)*x^(j+1))| ≤ D*x^(m+1)) ∧
      (∀ a q : ℝ, SecondOrder a q → capacityCoefficient 1 = a ∧ capacityCoefficient 2 = q) := by
  obtain ⟨b,c,B,h⟩ := pressure_model
  obtain ⟨K,hK,hj⟩ := h.bit_bound
  exact ⟨b,c,B,K,h,hK,fun j hj' => ⟨h.bit_limit j,hj j hj'⟩,h.bit_remainder,
    fun _ _ ha => h.second_order.unique ha⟩

/-- The low-order gap coefficients without any external input. -/
theorem Singular.low_order : ∃ E, Singular.IsGapExpansion E ∧
    Singular.gapCoeff E 1 = 0 ∧ 0 ≤ Singular.gapCoeff E 2 ∧
    (Singular.gapCoeff E 2 = 0 → Singular.gapCoeff E 3 = 0) := by
  obtain ⟨E,h,_⟩ := Singular.gap_expansion
  exact ⟨E,h,h.first⟩

open Lean in
run_cmd do
  for nm in #[``mem_badWords, ``fair_bad_block, ``localization, ``Align.fixed_survivor,
      ``stationary_variational, ``Renewal.renewal_rate,
      ``Embedding.joint_embedding, ``Embedding.fair_analytic,
      ``Singular.right_smooth, ``Singular.divergence,
      ``Reset.thinning_realization, ``signed_inverse, ``inverse_thinning_approximation,
      ``Spectral.real_match, ``Stretch.embedding_moment, ``Stretch.potential_norm,
      ``pressure_model, ``SecondOrder.unique, ``capacity_expansion,
      ``Singular.gap_expansion, ``Singular.low_order,
      ``Singular.IsGapExpansion.first, ``Singular.IsGapExpansion.from_four,
      ``Singular.quartic_gap] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
