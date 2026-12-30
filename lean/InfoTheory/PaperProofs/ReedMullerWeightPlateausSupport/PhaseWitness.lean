import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BiasFactors
import InfoTheory.Problems.ReedMullerCapacityGeneralDmc
import Mathlib.Logic.Equiv.Fin.Basic

/-! The explicit finite Reed–Muller phase witness on disjoint monomial blocks. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers
open Finset
open scoped BigOperators Classical

private def monomialBlockEmbedding {k d : ℕ} (a : Fin k) : Fin d ↪ Fin (k*d) :=
  ⟨fun i => finProdFinEquiv (a,i), fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩

noncomputable def phaseMonomialWord (d k : ℕ) (x : BitVector (k*d)) : ZMod 2 :=
  ∑ a : Fin k, ∏ i : Fin d, x (monomialBlockEmbedding a i)

theorem phaseMonomialWord_mem (d k : ℕ) :
    phaseMonomialWord d k ∈ reedMullerCode (k*d) d := by
  have he : phaseMonomialWord d k = ∑ a : Fin k,
      rmMonomial (k*d) ((Finset.univ : Finset (Fin d)).map (monomialBlockEmbedding a)) := by
    funext x
    simp [phaseMonomialWord, rmMonomial, Finset.sum_apply, Finset.prod_map]
  rw [he]
  refine Submodule.sum_mem _ (fun a _ => Submodule.subset_span ?_)
  exact ⟨_, by simp, rfl⟩

theorem phaseMonomialWord_bias (d k : ℕ) :
    booleanBias (phaseMonomialWord d k) = (1 - 2/(2:ℝ)^d)^k := by
  let e : (Fin k → BitVector d) ≃ BitVector (k*d) :=
    ((Equiv.curry (Fin k) (Fin d) (ZMod 2)).symm).trans
      (finProdFinEquiv.arrowCongr (Equiv.refl (ZMod 2)))
  have he : (fun x : Fin k → BitVector d => phaseMonomialWord d k (e x)) =
      fun x => ∑ a, ∏ i, x a i := by
    funext x
    unfold phaseMonomialWord
    congr 1
    funext a
    congr 1
    funext i
    change x (finProdFinEquiv.symm (finProdFinEquiv (a,i))).1
      (finProdFinEquiv.symm (finProdFinEquiv (a,i))).2 = x a i
    rw [Equiv.symm_apply_apply]
  rw [← disjoint_monomial_bias d k, ← he]
  unfold booleanBias
  rw [e.sum_comp (fun x => signChar (phaseMonomialWord d k x)), Fintype.card_congr e]

theorem phaseMonomialWord_relative_weight {d k : ℕ} (hd : 1 ≤ d) :
    (((Finset.univ.filter fun x => phaseMonomialWord d k x = 1).card : ℕ) : ℝ) /
      (2:ℝ)^(k*d) = (1 - (1 - 1/(2:ℝ)^(d-1))^k)/2 := by
  have h := phaseMonomialWord_bias d k
  rw [booleanBias_eq_one_sub_fraction,
    show Fintype.card (BitVector (k*d)) = 2^(k*d) by simp [BitVector,Fintype.card_fun,ZMod.card]]
    at h
  push_cast at h
  have he : 2/(2:ℝ)^d = 1/(2:ℝ)^(d-1) := by
    conv_lhs => rw [show d=(d-1)+1 by omega, pow_succ]
    field_simp
  rw [he, mul_div_assoc] at h
  linarith

open Lean in
run_cmd do
  for name in #[``phaseMonomialWord_mem, ``phaseMonomialWord_bias, ``phaseMonomialWord_relative_weight] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
