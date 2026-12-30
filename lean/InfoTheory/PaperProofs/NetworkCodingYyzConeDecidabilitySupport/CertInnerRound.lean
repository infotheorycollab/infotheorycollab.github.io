import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerDecode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {D : System n} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples
def Approaches (p : ℕ → ProbDist X) (P : ProbDist X) :=
  ∀ x, Tendsto (fun j => (p j).pmf x) atTop (𝓝 (P.pmf x))

lemma Approaches.map {p : ℕ → ProbDist X} {P : ProbDist X}
    (h : Approaches p P) (f : X → Y) :
    Approaches (fun j => (p j).map f) (P.map f) := by
  intro y
  apply tendsto_finsetSum
  intro x _
  by_cases e : f x = y
  · simpa [e] using h x
  simp [e]

lemma tensor_limit [DecidableEq X] {p : ℕ → X → ProbDist Y} {P : X → ProbDist Y}
    (h : ∀ i, Approaches (fun j => p j i) (P i)) :
    Approaches (fun j => tensor (p j)) (tensor P) :=
  fun x => tendsto_finsetProd _ fun i _ => h i (x i)

lemma Approaches.ent {p : ℕ → ProbDist X} {P : ProbDist X}
    (h : Approaches p P) :
    Tendsto (fun j => shannonEntropy (p j)) atTop (𝓝 (shannonEntropy P)) := by
  have he (Q : ProbDist X) :
      shannonEntropy Q = ∑ x, -(Q.pmf x * Real.log (Q.pmf x)) / Real.log 2 := by
    apply sum_congr rfl
    intro x _
    rcases (Q.nonneg x).eq_or_lt with e|e
    · simp [← e,negPLogP]
    rw [negPLogP,if_neg e.not_ge,log2]
    ring
  simp_rw [he]
  exact tendsto_finsetSum _ fun x _ =>
    ((Real.continuous_mul_log.tendsto _).comp (h x)).neg.div_const _

lemma Approaches.vec {p : ℕ → ProbDist (Fin n → Fin k)} {P : ProbDist (Fin n → Fin k)}
    (h : Approaches p P) :
    Tendsto (fun j => subsetEntropyVec (p j)) atTop (𝓝 (subsetEntropyVec P)) :=
  tendsto_pi_nhds.mpr fun S => (h.map (take S)).ent

variable (P : ProbDist X)
/-- Rounding up preserves every positive atom and creates no new atom. -/
abbrev Copies (j : ℕ) := Σ x, Fin ⌈P.pmf x * (j+1:ℕ)⌉₊

lemma copies_nonempty (j : ℕ) : Nonempty (Copies P j) := by
  have hp : ∃ x, 0 < P.pmf x := by
    by_contra! h
    exact one_pos.not_ge (P.sum_one ▸ sum_nonpos (fun x _ => h x))
  obtain ⟨x,hx⟩ := hp
  exact ⟨⟨x,⟨0,Nat.ceil_pos.mpr (by positivity)⟩⟩⟩

def rounded (j : ℕ) : ProbDist X :=
  letI := copies_nonempty P j
  (ProbDist.uniform (α := Copies P j)).map Sigma.fst

lemma rounded_smaller (j : ℕ) : Smaller (rounded P j) P := by
  letI := copies_nonempty P j
  intro x hx
  obtain ⟨⟨a,i⟩,_,rfl⟩ := witness (ProbDist.uniform (α := Copies P j)) Sigma.fst x hx
  exact pos_of_mul_pos_left (Nat.ceil_pos.mp (Nat.zero_lt_of_lt i.isLt)) (by positivity)

lemma rounded_eq (j : ℕ) (x : X) : (rounded P j).pmf x =
    (⌈P.pmf x * (j+1:ℕ)⌉₊ : ℝ) / ∑ y, (⌈P.pmf y * (j+1:ℕ)⌉₊ : ℝ) := by
  simp [rounded,ProbDist.map,ProbDist.uniform,Copies,Fintype.sum_sigma,Fintype.card_sigma,
    div_eq_mul_inv]
  rw [sum_eq_single x]
  · simp
  · intro y _ h; simp [h]
  simp

lemma rounded_limit : Approaches (rounded P) P := by
  have h (x : X) : Tendsto (fun j : ℕ => (⌈P.pmf x * (j+1:ℕ)⌉₊ : ℝ) / (j+1:ℕ))
      atTop (𝓝 (P.pmf x)) :=
    (tendsto_nat_ceil_mul_div_atTop (P.nonneg x)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht := tendsto_finsetSum univ fun x _ => h x
  rw [P.sum_one] at ht
  intro x
  have he := (h x).div ht one_ne_zero
  rw [div_one] at he
  apply he.congr'
  filter_upwards with j
  simp only [Pi.div_apply]
  rw [rounded_eq,← Finset.sum_div,div_div_div_cancel_right₀ (by positivity : ((j+1:ℕ):ℝ) ≠ 0)]
end Samples

open Lean in
run_cmd do
  for n in #[``Samples.Approaches, ``Samples.Approaches.map, ``Samples.tensor_limit, ``Samples.Approaches.ent, ``Samples.Approaches.vec, ``Samples.Copies, ``Samples.copies_nonempty, ``Samples.rounded, ``Samples.rounded_smaller, ``Samples.rounded_eq, ``Samples.rounded_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end
