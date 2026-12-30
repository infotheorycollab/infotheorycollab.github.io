import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.GallagerComparison
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellWeights

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m : ℕ}

/-- True means a rival mismatch at the input and an echo match at the output. -/
def idBit (a : ℝ) (u z : Bool) := if u then (1:ℝ)/2 else if z then a else 1-a
def idKernel (a : ℝ) (u z : Word m) := ∏ t, idBit a (u t) (z t)
def idAverage (a d ρ : ℝ) (z : Word m) :=
  ∑ u : Word m, rowProduct (1-d) d u * idKernel a u z ^ (1/(1+ρ))

theorem idBit_pos {a : ℝ} (ha : 0 < a ∧ a < 1) (u z : Bool) : 0 < idBit a u z := by
  unfold idBit
  split_ifs <;> linarith [ha.1,ha.2]

theorem idKernel_pos {a : ℝ} (ha : 0 < a ∧ a < 1) (u z : Word m) : 0 < idKernel a u z :=
  Finset.prod_pos fun _ _ => idBit_pos ha _ _

theorem positive_prod_pow (w : Fin m → ℝ) (hw : ∀ t, 0 < w t) (r : ℝ) :
    (∏ t, w t)^r = ∏ t, w t ^ r := by
  rw [rpow_def_of_pos (Finset.prod_pos fun _ _ => hw _), log_prod (fun _ _ => (hw _).ne'),
    Finset.sum_mul,exp_sum]
  exact Finset.prod_congr rfl fun t _ => (rpow_def_of_pos (hw t) r).symm

theorem word_product_sum (F : Fin m → Bool → ℝ) :
    (∑ u : Word m, ∏ t, F t (u t)) = ∏ t, (F t true + F t false) := by
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool)) F
  rw [Fintype.piFinset_univ] at h
  simpa only [Fintype.sum_bool] using h.symm

theorem idAverage_product {a : ℝ} (ha : 0 < a ∧ a < 1) (d ρ : ℝ) (z : Word m) :
    idAverage a d ρ z = ∏ t, ccMix (if z t then a else 1-a) d ρ := by
  let F := fun t b => (if b = true then d else 1-d)*idBit a b (z t) ^ (1/(1+ρ))
  have h : idAverage a d ρ z = ∑ u : Word m, ∏ t, F t (u t) := by
    unfold idAverage rowProduct idKernel
    apply Finset.sum_congr rfl
    intro u _
    rw [positive_prod_pow _ (fun _ => idBit_pos ha _ _),← Finset.prod_mul_distrib]
  rw [h,word_product_sum]
  refine Finset.prod_congr rfl ?_
  intro t _
  simp [F,idBit,ccMix,add_comm]

theorem identification_product {a d : ℝ} (ha : 0 < a ∧ a < 1) (hd : 0 < d ∧ d < 1)
    (ρ : ℝ) (u : Word m) :
    (∑ z, idKernel a u z ^ (1/(1+ρ)) * idAverage a d ρ z ^ ρ) =
      rowProduct (ccRow a d a ρ) (ccRow a d (1/2) ρ) u := by
  let F := fun t b => idBit a (u t) b ^ (1/(1+ρ)) *
    ccMix (if b then a else 1-a) d ρ ^ ρ
  have h : (∑ z, idKernel a u z ^ (1/(1+ρ)) * idAverage a d ρ z ^ ρ) =
      ∑ z : Word m, ∏ t, F t (z t) := by
    apply Finset.sum_congr rfl
    intro z _
    unfold idKernel
    rw [idAverage_product ha,positive_prod_pow _ (fun _ => idBit_pos ha _ _),
      positive_prod_pow _ (fun _ => ccMix_pos (by split; exact ha.1; exact sub_pos.mpr ha.2) hd _),
      ← Finset.prod_mul_distrib]
  rw [h,word_product_sum]
  refine Finset.prod_congr rfl ?_
  intro t _
  cases hbit : u t <;> norm_num [F,idBit,ccRow,ccTerm,hbit]

end
open Lean Elab Command in
run_cmd do
  for result in #[``idKernel_pos,``identification_product] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
