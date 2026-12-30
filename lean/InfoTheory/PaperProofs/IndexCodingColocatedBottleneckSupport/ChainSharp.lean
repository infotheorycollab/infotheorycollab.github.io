import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ChainNetwork
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ChainInduction
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Chain
variable {n : ℕ} {h : Finset (Fin n) → ℝ} {A B C D : Finset (Fin n)}
open Known Known.MapEntropy
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {t : ℕ} (I : Finset (TupleOf n t)) [Nonempty I]

variable {G : IndexCodingInstance n} {S P T : Block n} {us : List (Block n)} {b : ℕ}

/-- The conclusion holds on every nonempty independent set, including
a maximum one. The quantity epsilon is the deficit in unscaled bits per use. -/
theorem sharp (hs : Stable G I) (ht : 0 < t) (D : ℕ)
    (hc : Network G S P us T b) (X E : Block n)
    (ho : ∀ U ∈ P::us, Derive G X (U ∪ S))
    (hall : Derive G (X ∪ (T ∪ E)) univ)
    {ι : Type} (blocks : ι → Block n) (src : Finset ι)
    (hw : ∑ i ∈ src, (blocks i).card = X.card + b + E.card)
    (hu : src.biUnion blocks = X ∪ (T ∪ E))
    (ε : ℝ) (hi : log2 I.card = (t:ℝ)*((X.card:ℝ)+b+E.card-ε)) :
    let H := normalized I D
    (∑ i ∈ src, (((blocks i).card:ℝ)/D - H (blocks i))) +
      ((∑ i ∈ src, H (blocks i)) - H (src.biUnion blocks)) = ε/D ∧
    ∀ U ∈ P::us, H (U ∪ S) - H U ≤ ε/D := by
  have he : normalized I D (X ∪ (T ∪ E)) =
      (X.card:ℝ)/D + (b:ℝ)/D + (E.card:ℝ)/D - ε/D := by
    rw [joint I hs D hall,hi,div_mul_eq_div_div,mul_div_cancel_left₀ _
      (by positivity : (t:ℝ) ≠ 0),sub_div,add_div,add_div]
  constructor
  · rw [sum_sub_distrib,← sum_div,← Nat.cast_sum,hw,hu,he,Nat.cast_add,Nat.cast_add,
      add_div,add_div]
    ring
  exact chain_bound (norm_poly I D) (stages I hs ht D hc) X E _ _ _
    (norm_cap I D ht X) (norm_cap I D ht E) he.ge
    (fun U hU => sound I hs D (ho U hU))

end Chain

open Lean in
run_cmd do
  for n in #[``Chain.sharp] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
