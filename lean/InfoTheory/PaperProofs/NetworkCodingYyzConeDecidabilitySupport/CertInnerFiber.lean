import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.NetworkCone
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {D : System n} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples
def mass (P : ProbDist X) (f : X → Y) (x : X) := (P.map f).pmf (f x)

lemma mass_sum (P : ProbDist X) (f : X → Y) (x : X) :
    mass P f x = ∑ y, if f y = f x then P.pmf y else 0 := rfl

lemma le_mass (P : ProbDist X) (f : X → Y) (x : X) : P.pmf x ≤ mass P f x := by
  rw [mass_sum]
  simpa using single_le_sum (f := fun y => if f y = f x then P.pmf y else 0)
    (fun y _ => by split <;> simp [P.nonneg]) (mem_univ x)

lemma entropy (P : ProbDist X) (f : X → Y) :
    shannonEntropy (P.map f) = ∑ x, P.pmf x * (-log2 (mass P f x)) := by
  have eq (y : Y) : negPLogP ((P.map f).pmf y) =
      ∑ x, if f x = y then P.pmf x * (-log2 (mass P f x)) else 0 := by
    have he : negPLogP ((P.map f).pmf y) = (P.map f).pmf y * (-log2 ((P.map f).pmf y)) := by
      unfold negPLogP
      split_ifs with h
      · simp [le_antisymm h ((P.map f).nonneg y)]
      ring
    rw [he]
    conv_lhs => arg 1; change ∑ x, if f x = y then P.pmf x else 0
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    split_ifs with h <;> simp [mass,h]
  unfold shannonEntropy
  simp_rw [eq]
  rw [sum_comm]
  simp

lemma factors (P : ProbDist X) (f : X → Y) (g : X → Z)
    (hf : ∀ x y, f x = f y → g x = g y)
    (hh : shannonEntropy (P.map f) = shannonEntropy (P.map g))
    {x y : X} (hx : 0 < P.pmf x) (hy : 0 < P.pmf y) (hg : g x = g y) : f x = f y := by
  have le (x y : X) :
      (if f y = f x then P.pmf y else 0) ≤ (if g y = g x then P.pmf y else 0) := by
    split_ifs with e h h
    · exact le_rfl
    · exact absurd (hf _ _ e) h
    · exact P.nonneg y
    exact le_rfl
  have mono (a : X) : mass P f a ≤ mass P g a := by
    rw [mass_sum,mass_sum]
    exact sum_le_sum fun b _ => le a b
  by_contra hne
  have lt : mass P f x < mass P g x := by
    rw [mass_sum,mass_sum]
    exact sum_lt_sum (fun b _ => le x b) ⟨y,mem_univ _,by simp [Ne.symm hne,hg,hy]⟩
  rw [entropy,entropy] at hh
  apply hh.symm.not_lt
  apply sum_lt_sum
  · intro a _
    rcases (P.nonneg a).eq_or_lt with e|e
    · simp [← e]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (div_le_div_of_nonneg_right
      (Real.log_le_log (e.trans_le (le_mass P f a)) (mono a))
      (Real.log_pos one_lt_two).le)) e.le
  exact ⟨x,mem_univ _,mul_lt_mul_of_pos_left (neg_lt_neg (div_lt_div_of_pos_right
    (Real.log_lt_log (hx.trans_le (le_mass P f x)) lt) (Real.log_pos one_lt_two))) hx⟩

lemma transfer (P Q : ProbDist X) (f : X → Y) (g : X → Z)
    (hf : ∀ x y, f x = f y → g x = g y)
    (hh : shannonEntropy (P.map f) = shannonEntropy (P.map g))
    (hs : ∀ x, 0 < Q.pmf x → 0 < P.pmf x) :
    shannonEntropy (Q.map f) = shannonEntropy (Q.map g) := by
  rw [entropy,entropy]
  apply sum_congr rfl
  intro x _
  rcases (Q.nonneg x).eq_or_lt with e|e
  · simp [← e]
  suffices mass Q f x = mass Q g x by rw [this]
  rw [mass_sum,mass_sum]
  apply sum_congr rfl
  intro y _
  rcases (Q.nonneg y).eq_or_lt with h|h
  · simp [← h]
  rw [show f y = f x ↔ g y = g x from ⟨hf _ _,factors P f g hf hh (hs y h) (hs x e)⟩]
end Samples

open Lean in
run_cmd do
  for n in #[``Samples.mass, ``Samples.mass_sum, ``Samples.le_mass, ``Samples.entropy, ``Samples.factors, ``Samples.transfer] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end
