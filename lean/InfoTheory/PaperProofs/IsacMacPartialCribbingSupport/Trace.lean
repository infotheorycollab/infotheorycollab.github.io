import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Protocol
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.OneTurn
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Finset

def balanced {L : Type} [Fintype L] (w : ProbDist L) (p q : ℕ → L → ℝ) (t : ℕ) :=
  ∀ i < t, ∀ f : ℝ → ℝ → ℝ,
    ∑ l, w.pmf l * (f (p i l) (q i l) * (p (i+1) l - p i l)) = 0

def entropySum (p q : ℝ) := binary p + binary q

structure Trace (t : ℕ) (z : Point) where
  L : Type
  [ft : Fintype L]
  w : ProbDist L
  p : ℕ → L → ℝ
  q : ℕ → L → ℝ
  rp : ∀ i l, p i l ∈ Icc (0:ℝ) 1
  rq : ∀ i l, q i l ∈ Icc (0:ℝ) 1
  one : ∀ i < t, ∀ l, p (i+1) l = p i l ∨ q (i+1) l = q i l
  bp : balanced w p q t
  bq : balanced w q p t
  rate : total z ≤ ∑ l, w.pmf l * entropySum (p t l) (q t l)
  loss : ∑ l, w.pmf l * err (p t l) (q t l) ≤ distortion z

attribute [instance] Trace.ft

namespace Trace
variable {t : ℕ} {z : Point} (R : Trace t z)

def fromPair (a b : ℝ) := ∀ l, R.p 0 l = a ∧ R.q 0 l = b

def process (h : R.fromPair (1/2) (1/2)) : Process (Fin (Fintype.card R.L)) t :=
  let j := (Fintype.equivFin R.L).symm
  { w := fun i => R.w.pmf (j i)
    nn := fun _ => R.w.nonneg _
    mass := (j.sum_comp _).trans R.w.sum_one
    p := fun n i => R.p n (j i)
    q := fun n i => R.q n (j i)
    p0 := fun i => (h _).1
    q0 := fun i => (h _).2
    rangeP := fun n i => R.rp _ _
    rangeQ := fun n i => R.rq _ _
    turn := fun n hn i => R.one n hn _
    balanceP := fun n hn f =>
      (j.sum_comp (fun l => R.w.pmf l * (f (R.p n l) (R.q n l) *
        (R.p (n+1) l-R.p n l)))).trans (R.bp n hn f)
    balanceQ := fun n hn f =>
      (j.sum_comp (fun l => R.w.pmf l * (f (R.p n l) (R.q n l) *
        (R.q (n+1) l-R.q n l)))).trans (R.bq n hn (fun x y => f y x)) }

theorem paths_of (h : R.fromPair (1/2) (1/2)) {x : Point}
    (hr : total x ≤ total z) (hd : distortion z ≤ distortion x) : x ∈ paths t := by
  let j := (Fintype.equivFin R.L).symm
  refine ⟨_,R.process h,?_,?_⟩
  · exact (hr.trans R.rate).trans_eq (j.sum_comp (fun l =>
      R.w.pmf l * entropySum (R.p t l) (R.q t l))).symm
  exact (j.sum_comp (fun l => R.w.pmf l * err (R.p t l) (R.q t l))).trans_le (R.loss.trans hd)

end Trace
open Lean in
run_cmd do
  for n in #[``Trace.paths_of] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
