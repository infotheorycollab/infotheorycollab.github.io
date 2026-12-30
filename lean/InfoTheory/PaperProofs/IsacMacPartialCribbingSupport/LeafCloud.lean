import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Protocol
import Mathlib.Analysis.Convex.Combination
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Protocol
variable {d : A → B → D → ℝ} {e : B → A → E → ℝ}

def leaves (d : A → B → D → ℝ) (e : B → A → E → ℝ) :
    Set ((A → ℝ) × (B → ℝ) × Point) :=
  {v | ∃ (p : ProbDist A) (q : ProbDist B) (w : Point),
    Turns d e [] p q w ∧ v = (p.pmf,q.pmf,w)}

theorem combine {n : ℕ} (w : ProbDist (Fin n)) (p : Fin n → ProbDist A)
    (q : Fin n → ProbDist B) (z : Fin n → Point)
    (h : ∀ i, ((p i).pmf,(q i).pmf,z i) ∈ convexHull ℝ (leaves d e))
    (a : ProbDist A) (b : ProbDist B) (ha : ∀ x, ∑ i, w.pmf i * (p i).pmf x = a.pmf x)
    (hb : ∀ y, ∑ i, w.pmf i * (q i).pmf y = b.pmf y) :
    (a.pmf,b.pmf,mix w z) ∈ convexHull ℝ (leaves d e) := by
  have hp : ∑ i, w.pmf i • (p i).pmf = a.pmf := by
    funext x
    rw [Finset.sum_apply]; exact ha x
  have hq : ∑ i, w.pmf i • (q i).pmf = b.pmf := by
    funext y
    rw [Finset.sum_apply]; exact hb y
  have ht := (convex_convexHull ℝ (leaves d e)).sum_mem
    (z:=fun i => ((p i).pmf,(q i).pmf,z i)) (fun i _ => w.nonneg i) w.sum_one (fun i _ => h i)
  have he : ∑ i, w.pmf i • ((p i).pmf,(q i).pmf,z i) = (a.pmf,b.pmf,mix w z) := by
    apply Prod.ext
    · simpa only [Prod.fst_sum,Prod.smul_fst] using hp
    apply Prod.ext
    · simpa only [Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst] using hq
    simp only [Prod.snd_sum,Prod.smul_snd,mix]
  exact he ▸ ht
end Protocol
open Lean in
run_cmd do
  for n in #[``Protocol.leaves, ``Protocol.combine] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
