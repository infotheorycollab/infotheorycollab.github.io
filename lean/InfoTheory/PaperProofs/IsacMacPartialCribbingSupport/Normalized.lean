import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PublicIndex
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SpeakerBudget
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Dialogue
open Record
variable {M N L : Type} [Fintype M] [Fintype N] {n : ℕ} {u : List Bool}
variable (c : Dialogue (Record M A n) (Record N B n) L u)

variable [Nonempty M] [Nonempty N] [NeZero n] (a : ProbDist A) (b : ProbDist B)

def inputs (M : Type) [Fintype M] [Nonempty M] (n : ℕ) (a : ProbDist A) :=
  source a n (ProbDist.uniform : ProbDist M)

def rate (M : Type) [Fintype M] (n : ℕ) := InfoTheory.log2 (Fintype.card M) / n

theorem normalize {t r h s v : ℝ} (hn : 0 < v) :
    t/v-r/v+(h-s/v) = (t-r+(v*h-s))/v := by
  field_simp
  <;> ring

def private1 := expect (fun x y _ => privateEntropy x) c (inputs M n a) (inputs N n b) / n

theorem split1 : private1 c a b ∈ Set.Icc 0 (rate M n) ∧
    rate M n - private1 c a b + (shannonEntropy a -
      (∑ j : Fin n, expect (fun x y _ => shannonEntropy (x.map (symbol j))) c
        (inputs M n a) (inputs N n b)) / n) ≤
    charge false c (inputs M n a) (inputs N n b) / n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hr := expect_bounds c (inputs M n a) (inputs N n b)
    (F:=fun x y _ => privateEntropy x) (fun x y _ => private_bounds x)
  refine ⟨⟨div_nonneg hr.1 hn.le,div_le_div_of_nonneg_right hr.2 hn.le⟩,?_⟩
  have h := speaker1 c a b ProbDist.uniform ProbDist.uniform
  simp only [Known.shannonEntropy_uniform] at h
  unfold rate private1
  rw [normalize hn]
  exact div_le_div_of_nonneg_right h hn.le

def private2 := expect (fun x y _ => privateEntropy y) c (inputs M n a) (inputs N n b) / n

theorem split2 : private2 c a b ∈ Set.Icc 0 (rate N n) ∧
    rate N n - private2 c a b + (shannonEntropy b -
      (∑ j : Fin n, expect (fun x y _ => shannonEntropy (y.map (symbol j))) c
        (inputs M n a) (inputs N n b)) / n) ≤
    charge true c (inputs M n a) (inputs N n b) / n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hr := expect_bounds c (inputs M n a) (inputs N n b)
    (F:=fun x y _ => privateEntropy y) (fun x y _ => private_bounds y)
  refine ⟨⟨div_nonneg hr.1 hn.le,div_le_div_of_nonneg_right hr.2 hn.le⟩,?_⟩
  have h := speaker2 c a b ProbDist.uniform ProbDist.uniform
  simp only [Known.shannonEntropy_uniform] at h
  unfold rate private2
  rw [normalize hn]
  exact div_le_div_of_nonneg_right h hn.le
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.inputs, ``Dialogue.rate, ``Dialogue.normalize, ``Dialogue.private1, ``Dialogue.private2, ``Dialogue.split1, ``Dialogue.split2] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
