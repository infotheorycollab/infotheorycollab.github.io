import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Dependence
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

/-- Chain specified before assigning an entropy vector. The current
auxiliary source has as many fragments as the current bottleneck. -/
inductive Network (G : IndexCodingInstance n) (S : Block n) :
    Block n → List (Block n) → Block n → ℕ → Prop
  | last {P : Block n} (dec : Derive G P S) : Network G S P [] ∅ 0
  | next {P U W R T : Block n} {us : List (Block n)} {b : ℕ}
      (size : W.card = R.card)
      (enc : Derive G (P ∪ R) W) (dec : Derive G (W ∪ U) R)
      (rest : Network G S (W ∪ R) us T b) :
      Network G S P (U::us) (R ∪ T) (R.card+b)

variable {G : IndexCodingInstance n} {S P T : Block n} {us : List (Block n)} {b : ℕ}

theorem stages (hs : Stable G I) (ht : 0 < t) (D : ℕ)
    (hc : Network G S P us T b) :
    Stages (normalized I D) S P us T ((b:ℝ)/D) := by
  induction hc with
  | last dec =>
    rw [Nat.cast_zero,zero_div]
    exact .last (sound I hs D dec)
  | @next P U W R T us b hsize enc dec rest ih =>
    rw [Nat.cast_add,add_div]
    exact .next (by rw [← hsize]; exact norm_cap I D ht W) (norm_cap I D ht R)
      (sound I hs D enc) (sound I hs D dec) ih

theorem joint (hs : Stable G I) (D : ℕ) (hc : Derive G A univ) :
    normalized I D A = log2 I.card / (t*D:ℝ) := by
  have he := sound I hs D hc
  rw [Recovers,union_eq_right.mpr (subset_univ A)] at he
  rw [← he,normalized,total]

end Chain

open Lean in
run_cmd do
  for n in #[``Chain.Network, ``Chain.stages, ``Chain.joint] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
