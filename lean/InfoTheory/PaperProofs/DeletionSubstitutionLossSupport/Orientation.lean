import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Conditional

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {n : ℕ}

abbrev Pair (n : ℕ) := Word n × Word n

def singles (p : Pair n) := Finset.univ.filter fun i => p.1 i ≠ p.2 i
def doubles (p : Pair n) := Finset.univ.filter fun i => p.1 i = true ∧ p.2 i = true
def leftOnly (p : Pair n) := Finset.univ.filter fun i => p.1 i = true ∧ p.2 i = false

def orient (p : Pair n) (U : Finset (Fin n)) : Pair n :=
  (fun i => if p.1 i = p.2 i then p.1 i else decide (i ∈ U),
   fun i => if p.1 i = p.2 i then p.2 i else decide (i ∉ U))

theorem left_subset (p : Pair n) : leftOnly p ⊆ singles p := by
  intro i hi
  simp only [leftOnly,Finset.mem_filter,Finset.mem_univ,true_and] at hi
  simp [singles,hi.1,hi.2]

theorem orient_left (p : Pair n) : orient p (leftOnly p) = p := by
  ext i <;> cases h₁ : p.1 i <;> cases h₂ : p.2 i <;> simp [orient,leftOnly,h₁,h₂]

theorem orient_singles (p : Pair n) (U : Finset (Fin n)) :
    singles (orient p U) = singles p := by
  ext i
  by_cases h : i ∈ U <;> cases h₁ : p.1 i <;> cases h₂ : p.2 i <;> simp [singles,orient,h,h₁,h₂]

theorem orient_doubles (p : Pair n) (U : Finset (Fin n)) :
    doubles (orient p U) = doubles p := by
  ext i
  by_cases h : i ∈ U <;> cases h₁ : p.1 i <;> cases h₂ : p.2 i <;> simp [doubles,orient,h,h₁,h₂]

theorem orient_twice (p : Pair n) (U V : Finset (Fin n)) :
    orient (orient p U) V = orient p V := by
  ext i <;> by_cases h : i ∈ U <;> cases h₁ : p.1 i <;> cases h₂ : p.2 i <;>
    simp [orient,h,h₁,h₂]

theorem left_orient (p : Pair n) {U : Finset (Fin n)} (hU : U ⊆ singles p) :
    leftOnly (orient p U) = U := by
  ext i
  by_cases hi : i ∈ U
  · have h : p.1 i ≠ p.2 i := (Finset.mem_filter.mp (hU hi)).2
    simp [leftOnly,orient,h,hi]
  cases h₁ : p.1 i <;> cases h₂ : p.2 i <;> simp [leftOnly,orient,hi,h₁,h₂]

theorem count_left (p : Pair n) :
    count p.1 = (doubles p).card + (leftOnly p).card := by
  unfold doubles leftOnly
  rw [Bridge.count_sum, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h₁ : p.1 i <;> cases h₂ : p.2 i <;> simp [h₁,h₂]

theorem count_both (p : Pair n) :
    count p.1 + count p.2 = 2*(doubles p).card + (singles p).card := by
  unfold singles doubles
  rw [Bridge.count_sum,Bridge.count_sum, Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h₁ : p.1 i <;> cases h₂ : p.2 i <;> simp [h₁,h₂]

run_cmd do
  for result in #[``left_subset, ``orient_left, ``orient_singles, ``orient_doubles, ``orient_twice, ``left_orient, ``count_left, ``count_both] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
