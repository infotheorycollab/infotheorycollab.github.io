import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Averages
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Transfer

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/-! The product-weight identities adapt the finite Bernoulli calculation from
Ldc3QueryBlocklengthBoundsSupport/LinearHash. -/
/-- Product Bernoulli weight over `V → Bool`. -/
def prodBernWeight {V : Type*} [Fintype V] (p : V → ℝ) (B : V → Bool) : ℝ :=
  ∏ v : V, if B v then p v else 1 - p v

lemma prodBernWeight_nonneg {V : Type*} [Fintype V] {p : V → ℝ}
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (B : V → Bool) : 0 ≤ prodBernWeight p B := by
  apply Finset.prod_nonneg; intro v _
  cases B v <;> simp <;> linarith [hp v]

lemma sum_prodBernWeight_mul_prod {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (T : Finset V) (g : V → Bool → ℝ) :
    ∑ B : V → Bool, prodBernWeight p B * (∏ v ∈ T, g v (B v)) =
    ∏ v ∈ T, (p v * g v true + (1 - p v) * g v false) := by
  let h : V → Bool → ℝ := fun v b =>
    (if b then p v else 1 - p v) * (if v ∈ T then g v b else 1)
  have hrew : ∀ B : V → Bool,
      prodBernWeight p B * (∏ v ∈ T, g v (B v)) = ∏ v : V, h v (B v) := by
    intro B
    unfold prodBernWeight
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ T)]
    · apply Finset.prod_congr rfl; intro v hv; simp [hv]
    · intro v _ hv; simp [hv]
  simp_rw [hrew]
  rw [← Fintype.prod_sum]
  rw [← Finset.prod_subset (Finset.subset_univ T)]
  · apply Finset.prod_congr rfl; intro v hv
    rw [Fintype.sum_bool]; simp [h, hv]
  · intro v _ hv
    rw [Fintype.sum_bool]; simp [h, hv]

lemma sum_prodBernWeight {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) :
    ∑ B : V → Bool, prodBernWeight p B = 1 := by
  simpa using sum_prodBernWeight_mul_prod p ∅ (fun _ _ => 1)


def Law.bern {V : Type} [Fintype V] [DecidableEq V] (p : V → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    Law (V → Bool) :=
  .weighted (prodBernWeight p) (prodBernWeight_nonneg hp) (sum_prodBernWeight p)

def Law.signsOf (ν : Fin n → ℝ) (hν : ∀ j, |ν j| ≤ 1) : Law (Word n) :=
  .bern (fun j => (1-ν j)/2) (fun j => by constructor <;> linarith [abs_le.mp (hν j)])

lemma Law.signsOf_prod (ν : Fin n → ℝ) (hν : ∀ j, |ν j| ≤ 1) (U : Finset (Fin n)) :
    (Law.signsOf ν hν).avg (fun y => monoSign U y) = ∏ j ∈ U, ν j := by
  simp only [signsOf,bern,weighted,monoSign]
  refine (sum_prodBernWeight_mul_prod (fun j => (1-ν j)/2) U (fun _ b => bitSign b)).trans ?_
  apply prod_congr rfl
  intro j _
  rw [bitSign_true,bitSign_false]
  ring

lemma Law.signsOf_mean (ν : Fin n → ℝ) (hν : ∀ j, |ν j| ≤ 1) (i : Fin n) :
    (Law.signsOf ν hν).avg (fun y => bitSign (y i)) = ν i := by
  simpa [monoSign] using Law.signsOf_prod ν hν {i}

lemma Law.signsOf_pair (ν : Fin n → ℝ) (hν : ∀ j, |ν j| ≤ 1) {i j : Fin n} (h : i ≠ j) :
    (Law.signsOf ν hν).avg (fun y => bitSign (y i) * bitSign (y j)) = ν i * ν j := by
  simpa [monoSign,h] using Law.signsOf_prod ν hν {i,j}

open Lean in
run_cmd do
  for nm in #[``prodBernWeight_nonneg, ``sum_prodBernWeight_mul_prod, ``sum_prodBernWeight, ``Law.signsOf_prod, ``Law.signsOf_mean, ``Law.signsOf_pair] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
