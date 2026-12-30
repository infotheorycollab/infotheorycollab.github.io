import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.WeightedLift
import InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc

/-! The degree bound for substitution into a weighted Boolean template. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc (reedMullerCode_mono)
open Finset

private abbrev Word (m : ℕ) := (Fin m → ZMod 2) → ZMod 2

private theorem word_mul_mem {m a b : ℕ} {f g : Word m}
    (hf : f ∈ reedMullerCode m a) (hg : g ∈ reedMullerCode m b) :
    f*g ∈ reedMullerCode m (a+b) := by
  refine Submodule.span_induction₂
    (p := fun f g _ _ => f*g ∈ reedMullerCode m (a+b)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    have he : rmMonomial m S * rmMonomial m T = rmMonomial m (S ∪ T) := by
      have hbit : ∀ v : ZMod 2, v*v=v := by decide
      funext x
      change (∏ i ∈ S, x i) * (∏ i ∈ T, x i) = ∏ i ∈ S ∪ T, x i
      rw [← Finset.prod_union_inter]
      rw [← Finset.prod_sdiff (show S ∩ T ⊆ S ∪ T from inf_le_left.trans le_sup_left)]
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      simp only [hbit]
    rw [he]
    exact Submodule.subset_span ⟨S∪T,(Finset.card_union_le S T).trans (Nat.add_le_add hS hT),rfl⟩
  · intro g _
    simp
  · intro f _
    simp
  · intro f g h _ _ _ h₁ h₂
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂
  · intro f g h _ _ _ h₁ h₂
    rw [mul_add]
    exact Submodule.add_mem _ h₁ h₂
  · intro a f g _ _ h
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ h
  · intro a f g _ _ h
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ h

private theorem word_prod_mem {m b : ℕ} (S : Finset (Fin b)) (w : Fin b → ℕ)
    (f : Fin b → Word m) (hf : ∀ i, f i ∈ reedMullerCode m (w i)) :
    (∏ i ∈ S, f i) ∈ reedMullerCode m (monomialCost w S) := by
  classical
  unfold monomialCost
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact Submodule.subset_span ⟨∅,by simp,by ext x; simp [rmMonomial]⟩
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact word_mul_mem (hf i) ih

/-- A Boolean variable of cost c can be replaced by any Boolean
polynomial of degree at most c, without exceeding the template's
weighted degree bound. -/
theorem weighted_substitution_mem {m b d : ℕ} {F : Finset (Finset (Fin b))}
    {w : Fin b → ℕ} (hF : weightedDegreeAtMost w F d)
    (f : Fin b → Word m) (hf : ∀ i, f i ∈ reedMullerCode m (w i)) :
    (fun x => xorMonomialSum F (fun i => f i x)) ∈ reedMullerCode m d := by
  have he : (fun x => xorMonomialSum F (fun i => f i x)) = ∑ S ∈ F, ∏ i ∈ S, f i := by
    funext x
    simp [xorMonomialSum, Finset.sum_apply, Finset.prod_apply]
  rw [he]
  exact Submodule.sum_mem _ fun S hS => reedMullerCode_mono m (hF S hS) (word_prod_mem S w f hf)

open Lean in
run_cmd do
  for ax in ← collectAxioms ``weighted_substitution_mem do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
