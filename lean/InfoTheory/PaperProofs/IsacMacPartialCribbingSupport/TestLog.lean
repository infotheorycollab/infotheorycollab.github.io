import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TestMass
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Decode
variable {X S M Y : Type} [Fintype X] [Fintype S] [Fintype M] [Fintype Y] [Nonempty M]

variable (p : ProbDist X) (W : X → ProbDist Y) (f : X → S) (m : X → M)
  (Q : S → ProbDist Y) (d : S → Y → M)

def cost (x : X) (y : Y) :=
  log2 ((W x).pmf y / (Q (f x)).pmf y) + 1 +
    miss (d (f x) y) (m x) * log2 (Fintype.card M)

theorem log_identity (ha : supports p W f Q) (x : X) (y : Y)
    (hp : 0 < p.pmf x * (W x).pmf y) :
    log2 (p.pmf x * (W x).pmf y / test (p.map f) Q d (codeword f m (x,y))) =
      log2 (p.pmf x) - log2 ((p.map f).pmf (f x)) + cost W f m Q d x y := by
  have hx := pos_of_mul_pos_left hp ((W x).nonneg y)
  have hy := pos_of_mul_pos_right hp (p.nonneg x)
  have hs := hx.trans_le (side_lower p f x)
  have hq := ha x hx y hy
  have hw := weight_pos (d (f x) y) (m x)
  unfold cost
  rw [add_assoc (log2 _) 1,← surprise]
  simp only [test,codeword,log2]
  rw [Real.log_div hp.ne' (mul_pos hs (mul_pos hq hw)).ne',Real.log_mul hx.ne' hy.ne',
    Real.log_mul hs.ne' (mul_pos hq hw).ne',Real.log_mul hq.ne' hw.ne',Real.log_div hy.ne' hq.ne']
  ring

theorem test_bound (ha : supports p W f Q) (x : X) (y : Y) :
    p.pmf x * (W x).pmf y - test (p.map f) Q d (codeword f m (x,y)) ≤
    p.pmf x * (W x).pmf y *
      (log2 (p.pmf x) - log2 ((p.map f).pmf (f x)) + cost W f m Q d x y) * Real.log 2 := by
  have h := Known.gibbs_term (test_nonneg (p.map f) Q d (codeword f m (x,y)))
    (test_pos p W f m Q d ha (x:=x) (y:=y))
  rcases (mul_nonneg (p.nonneg x) ((W x).nonneg y)).eq_or_lt with he|he
  · simpa only [← he,le_refl,ite_true,zero_mul] using h
  rw [if_neg he.not_ge] at h
  rw [← log_identity p W f m Q d ha x y he,mul_assoc _ (log2 _) _,log2,
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  exact h
end Decode
open Lean in
run_cmd do
  for n in #[``Decode.cost, ``Decode.log_identity, ``Decode.test_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
