import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.DecodeBound
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ProductLog
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Decode
variable {X S M Y : Type} [Fintype X] [Fintype S] [Fintype M] [Fintype Y] [Nonempty M]

open Bridge
variable {n : ℕ} (p : ProbDist X) (W : X → Fin n → ProbDist Y) (f : X → S) (m : X → M)
  (Q : S → Fin n → ProbDist Y) (d : S → (Fin n → Y) → M)

def price (a b : ProbDist Y) := ∑ y, a.pmf y * log2 (a.pmf y / b.pmf y)

def penalty (a : ProbDist (Fin n → Y)) (r : (Fin n → Y) → M) (b : M) :=
  ∑ y, a.pmf y * miss (r y) b

theorem word_bound (hi : Function.Injective fun x => (f x,m x))
    (ha : ∀ x, 0 < p.pmf x → ∀ i, AbsCont (W x i) (Q (f x) i)) :
    shannonEntropy p - shannonEntropy (p.map f) ≤
      (∑ x, p.pmf x * ∑ i, price (W x i) (Q (f x) i)) + 1 +
      (∑ x, p.pmf x * penalty (piProdDist (W x)) (d (f x)) (m x)) * log2 (Fintype.card M) := by
  have h := bound p (fun x => piProdDist (W x)) f m (fun s => piProdDist (Q s)) d hi
    (fun x hx _ hy => supported_word _ _ (ha x hx) hy)
  rw [expand_cost] at h
  refine h.trans_eq ?_
  refine congrArg (· + (∑ x, p.pmf x * penalty (piProdDist (W x)) (d (f x)) (m x)) *
    log2 (Fintype.card M)) (congrArg (· + 1) ?_)
  unfold expectation
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nonneg x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_mul]
  exact congrArg (p.pmf x * ·) (product_log _ _ (ha x hx))

end Decode
open Lean in
run_cmd do
  for n in #[``Decode.price, ``Decode.penalty, ``Decode.word_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
