import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Mixture
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Finset

def prepend {L : Type} (a : ℝ) (p : ℕ → L → ℝ) : ℕ → L → ℝ
  | 0 => fun _ => a
  | i+1 => p i

theorem prepend_range {a : ℝ} {L : Type} (ha : a ∈ Icc (0:ℝ) 1)
    {p : ℕ → L → ℝ} (hp : ∀ i l, p i l ∈ Icc (0:ℝ) 1) :
    ∀ i l, prepend a p i l ∈ Icc (0:ℝ) 1 := by
  rintro (_|i) l
  · exact ha
  exact hp _ _

theorem prepend_balance {a : ℝ} {L : Type} [Fintype L] {w : ProbDist L}
    {p q : ℕ → L → ℝ} {t : ℕ} (h : balanced w p q t)
    (hm : ∑ l, w.pmf l*p 0 l = a) (b : ℝ) :
    balanced w (prepend a p) (prepend b q) (t+1) := by
  rintro (_|i) hi f
  · simp only [prepend]
    have h₁ : ∑ l, w.pmf l * (p 0 l-a) = 0 := by
      simp only [mul_sub,sum_sub_distrib]
      rw [hm,← sum_mul,w.sum_one,one_mul,sub_self]
    rw [← mul_zero (f a b),← h₁,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  exact h i (Nat.lt_of_succ_lt_succ hi) f

namespace Trace
variable {t : ℕ} {z : Point} (R : Trace t z) {a b : ℝ}

def extend (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hp : ∑ l, R.w.pmf l * R.p 0 l = a) (hq : ∑ l, R.w.pmf l * R.q 0 l = b)
    (ho : ∀ l, R.p 0 l = a ∨ R.q 0 l = b) : Trace (t+1) z where
  L := R.L
  w := R.w
  p := prepend a R.p
  q := prepend b R.q
  rp := prepend_range ha R.rp
  rq := prepend_range hb R.rq
  one := by
    rintro (_|i) hi l
    · exact ho l
    exact R.one i (Nat.lt_of_succ_lt_succ hi) l
  bp := prepend_balance R.bp hp b
  bq := prepend_balance R.bq hq a
  rate := R.rate
  loss := R.loss

end Trace
open Lean in
run_cmd do
  for n in #[``prepend_range, ``prepend_balance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
