import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.TypeBounds
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Empirical
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}
open Filter
open scoped Topology

def Converges (P : ℕ → ProbDist α) (Q : ProbDist α) :=
  ∀ a, Tendsto (fun k => (P k).pmf a) atTop (𝓝 (Q.pmf a))

theorem compact_law (P : ℕ → ProbDist α) :
    ∃ Q : ProbDist α, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Converges (P ∘ φ) Q := by
  have hm (k : ℕ) : (P k).pmf ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => 1) :=
    ⟨(P k).nonneg,pmf_le_one (P k)⟩
  obtain ⟨q,hq,φ,hφ,h⟩ := isCompact_Icc.tendsto_subseq hm
  have ht := tendsto_pi_nhds.mp h
  have hs : Tendsto (fun k => ∑ a, (P (φ k)).pmf a) atTop (𝓝 (∑ a, q a)) :=
    tendsto_finsetSum _ fun a _ => ht a
  simp only [ProbDist.sum_one] at hs
  exact ⟨⟨q,hq.1,tendsto_nhds_unique hs tendsto_const_nhds⟩,φ,hφ,ht⟩

theorem nats_formula (P : ProbDist α) : nats P = ∑ a, negMulLog (P.pmf a) := by
  unfold nats shannonEntropy
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  unfold negPLogP InfoTheory.log2 negMulLog
  rcases (P.nonneg a).eq_or_lt with h|h
  · simp [← h]
  rw [if_neg h.not_ge, mul_assoc,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

variable {P : ℕ → ProbDist α} {Q : ProbDist α}

theorem Converges.entropy (h : Converges P Q) :
    Tendsto (fun k => nats (P k)) atTop (𝓝 (nats Q)) := by
  simp_rw [nats_formula]
  exact tendsto_finsetSum _ fun a _ => continuous_negMulLog.continuousAt.tendsto.comp (h a)

theorem Converges.map (h : Converges P Q) (f : α → β) :
    Converges (fun k => (P k).map f) (Q.map f) := by
  intro b
  simp only [ProbDist.map]
  apply tendsto_finsetSum
  intro a _
  by_cases he : f a = b
  · simpa [he] using h a
  simp [he]

open Lean in
run_cmd do
  for n in #[``Converges, ``compact_law, ``nats_formula, ``Converges.entropy, ``Converges.map] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
