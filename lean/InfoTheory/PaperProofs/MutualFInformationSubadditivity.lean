import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.PowerResult
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Symmetric
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Hockey
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Piecewise
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.TVExact

/-!
# Mutual f-information subadditivity

Paper-level results for finite alphabets. The exported channel inequality uses
extended real values at a missing endpoint. The equivalent tangent criterion
is evaluated only on positive likelihoods. Proposition 2 is a separate
finite arithmetic certificate and is outside these analytic statements.
-/

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



/-- Theorem 1, including the equivalence with product-channel subadditivity. -/
theorem exact_characterization {f : ℝ → ℝ} (hg : Generator f) :
    (ProductSubadd f ↔ Subadd f) ∧ (Subadd f ↔ Binary f) ∧
      (Binary f ↔ Criterion f) ∧ (Subadd f ↔ Criterion f) :=
  ⟨product_iff f,characterization hg⟩

/-- Theorem 2. Corner.gap_exact identifies this expression with the channel gap
on the full interval (0,1), and Corner.channel_entries fixes the binary table. -/
theorem corner_limit {f : ℝ → ℝ} (hg : Generator f) :
    ∃ L : ℝ, jump f 1 / 800 ≤ L ∧
      Tendsto (fun t => G f Corner.prior Corner.output Corner.table Corner.pulse t/t)
        (𝓝[>] 0) (𝓝 L) := Corner.witness hg

/-- Proposition 1. No assertion about the intermediate range below one. -/
theorem power_range : Subadd (power 1) ∧
    ∀ a : ℝ, a < (Real.sqrt 5 - 1)/2 ∨ 1 < a → ¬Subadd (power a) :=
  ⟨power_KL,fun _ ha => power_failure ha⟩

open Lean in
run_cmd do
  for n in #[``exact_characterization, ``corner_limit, ``power_range, ``nonsmooth, ``Corner.tv_exact, ``Corner.tv_failure, ``hockey_failure, ``piecewise_failure, ``bounded_slope, ``self_dual_flat, ``symmetric_failure, ``jeffreys_subadd] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
