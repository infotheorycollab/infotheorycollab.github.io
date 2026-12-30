import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RetainedSites
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.OrientedWords
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {n m k R : ℕ} {ρ q : ℝ}
noncomputable section

def fiber (g : Fin n → ι) (i : ι) := Finset.univ.filter (fun a => g a = i)
def size (g : Fin n → ι) (i : ι) := (fiber g i).card
def pick (g : Fin n → ι) (i : ι) : Fin (size g i) ↪o Fin n :=
  (fiber g i).orderEmbOfFin rfl

theorem pick_group (g : Fin n → ι) (i : ι) (r : Fin (size g i)) :
    g (pick g i r) = i :=
  (Finset.mem_filter.mp ((fiber g i).orderEmbOfFin_mem _ r)).2

def regroup (g : Fin n → ι) : (Σ i, Fin (size g i)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun i => ((fiber g i).orderIsoOfFin (show (fiber g i).card = size g i
    from rfl)).toEquiv.trans
      (Equiv.subtypeEquivRight (fun x => show x ∈ fiber g i ↔ g x = i by simp [fiber]))).trans
    (Equiv.sigmaFiberEquiv g)

def partitions (g : Fin n → ι) : Word n ≃ ∀ i, Word (size g i) :=
  ((regroup g).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.piCurry (fun _ _ => Bool))

theorem partitions_apply (g : Fin n → ι) (x : Word n) (i : ι) :
    partitions g x i = x ∘ pick g i := rfl

theorem group_prod (g : Fin n → ι) (f : Fin n → ℝ) :
    ∏ j, f j = ∏ i, ∏ j, f (pick g i j) := by
  rw [← Equiv.prod_comp (regroup g) f,Fintype.prod_sigma]
  rfl

theorem group_sum (g : Fin n → ι) (f : Fin n → ℝ) :
    ∑ j, f j = ∑ i, ∑ j, f (pick g i j) := by
  rw [← Equiv.sum_comp (regroup g) f,Fintype.sum_sigma]
  rfl

theorem group_size (g : Fin n → ι) : ∑ i, (size g i:ℝ) = n := by
  simpa using (group_sum g (fun _ => 1)).symm

theorem marginal {β : ι → Type} [∀ i, Fintype (β i)]
    (P : ∀ i, ProbDist (β i)) (g : ∀ i, β i → ℝ) (i : ι) :
    ∑ x : ∀ i, β i, (∏ j, (P j).pmf (x j)) * g i (x i) =
      ∑ a, (P i).pmf a * g i a := by
  let G (j : ι) (a : β j) := if j = i then g j a else 1
  have he (x : ∀ j, β j) : ∏ j, G j (x j) = g i (x i) := by simp [G]
  have hh (j) : ∑ a, (P j).pmf a * G j a =
      if j = i then ∑ a, (P i).pmf a * g i a else 1 := by
    by_cases hj : j = i
    · subst j; simp [G]
    simp [G,hj,ProbDist.sum_one]
  have h := Fintype.prod_sum (fun j a => (P j).pmf a * G j a)
  simpa only [Finset.prod_mul_distrib,he,hh,Finset.prod_ite_eq',Finset.mem_univ,ite_true] using h.symm

end

run_cmd do
  for result in #[``pick_group, ``partitions_apply, ``group_prod, ``group_sum, ``group_size, ``marginal] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
