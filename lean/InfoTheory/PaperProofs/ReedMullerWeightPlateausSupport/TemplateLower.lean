import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.WeightedSubstitution
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.TemplateShift
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.MonomialBasis
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RestrictionDimension

/-! Injecting polynomial shift families into a fixed weighted-template level. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc ReedMullerGeneralDmc
open InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc (reedMullerCode_mono)
open CssStabilizerGvBarriers Finset

private def splitPoint (y z u : ℕ) : BitVector (y+(z+u)) ≃ BitVector y × (BitVector z × BitVector u) :=
  (Fin.appendEquiv y (z+u)).symm.trans (Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv z u).symm)

private def lowerCoordinates (y z u : ℕ) : BitVector (y+(z+u)) →ₗ[ZMod 2] BitVector u where
  toFun x i := x (Fin.natAdd y (Fin.natAdd z i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def templateCost (y z s : ℕ) : Fin (y+z) → ℕ := Fin.addCases (fun _ => 1) (fun _ => s)

noncomputable def templateEval {y z : ℕ} (F : Finset (Finset (Fin (y+z))))
    (a : BitVector y) (b : BitVector z) : ZMod 2 := xorMonomialSum F (Fin.append a b)

private theorem coordinate_mem {m : ℕ} (i : Fin m) :
    (fun x : BitVector m => x i) ∈ reedMullerCode m 1 :=
  Submodule.subset_span ⟨{i},by simp,by ext x; simp [rmMonomial]⟩

private theorem templateEval_shift_mem {y z u d s e : ℕ}
    (F : Finset (Finset (Fin (y+z)))) (hF : weightedDegreeAtMost (templateCost y z s) F d)
    (hs : 1 ≤ s) (T : BitVector e →ₗ[ZMod 2] BitVector z) (Q : Fin e → reedMullerCode u s) :
    (fun x : BitVector (y+(z+u)) => shiftedTemplate (templateEval F) T
      (fun v j => (Q j).val v) (splitPoint y z u x).1 (splitPoint y z u x).2.1
      (splitPoint y z u x).2.2) ∈ reedMullerCode (y+(z+u)) d := by
  classical
  let g (j : Fin e) (x : BitVector (y+(z+u))) := (Q j).val (lowerCoordinates y z u x)
  have hg (j : Fin e) : g j ∈ reedMullerCode (y+(z+u)) s :=
    reedMullerCode_comp_linear_dimensions (Q j).property (lowerCoordinates y z u)
  have ht (i : Fin z) : (fun x => T (fun j => g j x) i) ∈ reedMullerCode (y+(z+u)) s := by
    let b := Pi.basisFun (ZMod 2) (Fin e)
    have he : (fun x => T (fun j => g j x) i) = ∑ j : Fin e, T (b j) i • g j := by
      funext x
      have h := congrArg (fun v => T v i) (b.sum_repr (fun j => g j x))
      simpa [b, Finset.sum_apply, map_sum, map_smul, smul_eq_mul, mul_comm] using h.symm
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hg j)
  let f (i : Fin (y+z)) (x : BitVector (y+(z+u))) : ZMod 2 :=
    Fin.append (splitPoint y z u x).1
      ((splitPoint y z u x).2.1 + T (fun j => g j x)) i
  refine weighted_substitution_mem hF f ?_
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa [f,templateCost,splitPoint,Fin.appendEquiv] using coordinate_mem (m := y+(z+u)) (Fin.castAdd (z+u) j)
  · intro j
    have hcoord := reedMullerCode_mono _ hs (coordinate_mem (m := y+(z+u)) (Fin.natAdd y (Fin.castAdd u j)))
    have hsum := Submodule.add_mem (reedMullerCode (y+(z+u)) s) hcoord (ht j)
    have heq : (fun x => f (Fin.natAdd y j) x) =
        (fun x => x (Fin.natAdd y (Fin.castAdd u j))) + (fun x => T (fun k => g k x) j) := by
      funext x
      simp [f, splitPoint, Fin.appendEquiv]
    simpa only [templateCost, Fin.addCases_right, heq] using hsum

private theorem booleanBias_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ZMod 2) :
    booleanBias (fun x => f (e x)) = booleanBias f := by
  unfold booleanBias
  dsimp only
  rw [e.sum_comp (fun x => signChar (f x)), Fintype.card_congr e]

/-- A single cost-s template supplies one independent degree-s
polynomial for each effective shift dimension, at its exact bias. -/
theorem template_bias_level_lower {y z u d s : ℕ}
    (F : Finset (Finset (Fin (y+z)))) (hF : weightedDegreeAtMost (templateCost y z s) F d)
    (hs : 1 ≤ s) :
    2^((z-Module.finrank (ZMod 2) (templateStabilizer (templateEval F))) *
        (∑ j ∈ range (s+1), u.choose j)) ≤
      Nat.card {c : reedMullerCode (y+(z+u)) d //
        booleanBias c.val = booleanBias (fun x : BitVector y × BitVector z => templateEval F x.1 x.2)} := by
  classical
  let H := templateEval F
  let e := z-Module.finrank (ZMod 2) (templateStabilizer H)
  obtain ⟨T,_,hT,hdis,_⟩ := template_shift_coordinates H
  let shifted (Q : Fin e → reedMullerCode u s) :=
    shiftedTemplate H T (fun v j => (Q j).val v)
  let lift (Q : Fin e → reedMullerCode u s) :
      {c : reedMullerCode (y+(z+u)) d // booleanBias c.val =
        booleanBias (fun x : BitVector y × BitVector z => H x.1 x.2)} :=
    ⟨⟨fun x => shifted Q (splitPoint y z u x).1 (splitPoint y z u x).2.1 (splitPoint y z u x).2.2,
      templateEval_shift_mem F hF hs T Q⟩, by
      change booleanBias (fun x => shifted Q (splitPoint y z u x).1 (splitPoint y z u x).2.1
        (splitPoint y z u x).2.2) = _
      rw [booleanBias_equiv (splitPoint y z u) (fun p => shifted Q p.1 p.2.1 p.2.2)]
      exact shiftedTemplate_bias H T (fun v j => (Q j).val v)⟩
  have hLift : Function.Injective lift := by
    intro Q Q' h
    have he : shifted Q = shifted Q' := by
      funext a b c
      let x := (splitPoint y z u).symm (a,b,c)
      have hx : splitPoint y z u x = (a,b,c) := (splitPoint y z u).apply_symm_apply _
      have hv := congrArg (fun f => f.val.val x) h
      change shifted Q (splitPoint y z u x).1 (splitPoint y z u x).2.1 (splitPoint y z u x).2.2 =
        shifted Q' (splitPoint y z u x).1 (splitPoint y z u x).2.1 (splitPoint y z u x).2.2 at hv
      simpa [hx] using hv
    have hQ := shiftedTemplate_injective H T hT hdis he
    funext j
    apply Subtype.ext
    funext v
    exact congrFun (congrFun hQ v) j
  have hCard := Nat.card_le_card_of_injective lift hLift
  rw [Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,
    reedMuller_finrank_eq_binomial_sum,← pow_mul,mul_comm] at hCard
  exact hCard

open Lean in
run_cmd do
  for ax in ← collectAxioms ``template_bias_level_lower do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
