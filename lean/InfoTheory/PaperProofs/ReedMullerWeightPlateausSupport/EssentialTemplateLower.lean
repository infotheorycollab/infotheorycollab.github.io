import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerIndexed
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RestrictionDimension

/-! Exact weight lower bounds from linear shifts of an essential Boolean template. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc

private abbrev Word (m : ℕ) := BitVector m → ZMod 2
private abbrev ShiftMatrix (k n : ℕ) := Fin k → BitVector n

private def shiftVector {k n : ℕ} (A : ShiftMatrix k n) (z : BitVector n) : BitVector k :=
  fun i => A i ⬝ᵥ z

private def graphProjection {k n : ℕ} (A : ShiftMatrix k n) :
    BitVector (k+n) →ₗ[ZMod 2] BitVector k where
  toFun x i := x (Fin.castAdd n i) + A i ⬝ᵥ (fun j => x (Fin.natAdd k j))
  map_add' x y := by
    funext i
    change x (Fin.castAdd n i)+y (Fin.castAdd n i) +
      A i ⬝ᵥ ((fun j => x (Fin.natAdd k j))+(fun j => y (Fin.natAdd k j))) = _
    rw [dotProduct_add]
    change _ = (x (Fin.castAdd n i)+A i ⬝ᵥ (fun j => x (Fin.natAdd k j))) +
      (y (Fin.castAdd n i)+A i ⬝ᵥ (fun j => y (Fin.natAdd k j)))
    abel
  map_smul' a x := by
    funext i
    change a*x (Fin.castAdd n i)+A i ⬝ᵥ (a • fun j => x (Fin.natAdd k j)) = _
    rw [dotProduct_smul]
    exact (mul_add a _ _).symm

private theorem graphProjection_append {k n : ℕ} (A : ShiftMatrix k n)
    (y : BitVector k) (z : BitVector n) :
    graphProjection A (Fin.append y z) = y+shiftVector A z := by
  funext i
  change Fin.append y z (Fin.castAdd n i)+A i ⬝ᵥ (fun j => Fin.append y z (Fin.natAdd k j)) =
    y i+A i ⬝ᵥ z
  simp only [Fin.append_left,Fin.append_right]

private def graphShiftEquiv {k n : ℕ} (A : ShiftMatrix k n) :
    (BitVector k × BitVector n) ≃ (BitVector k × BitVector n) where
  toFun p := (p.1+shiftVector A p.2,p.2)
  invFun p := (p.1-shiftVector A p.2,p.2)
  left_inv p := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv p := Prod.ext (sub_add_cancel _ _) rfl

private theorem graphProjection_weight {k n : ℕ} (A : ShiftMatrix k n) (f : Word k) :
    rmWordWeight (fun x => f (graphProjection A x)) = rmWordWeight f*2^n := by
  classical
  let e := (Fin.appendEquiv (α := ZMod 2) k n).symm.trans (graphShiftEquiv A)
  have he (x : BitVector (k+n)) : (e x).1 = graphProjection A x := by
    have h := graphProjection_append A ((Fin.appendEquiv k n).symm x).1 ((Fin.appendEquiv k n).symm x).2
    change graphProjection A ((Fin.appendEquiv k n) ((Fin.appendEquiv k n).symm x)) = _ at h
    simpa only [e, Equiv.trans_apply, graphShiftEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply] using h.symm
  let E₁ := e.subtypeEquiv (p := fun x => f (graphProjection A x) = 1)
    (q := fun p => f p.1 = 1) (fun x => by rw [he])
  let E₂ : {p : BitVector k × BitVector n // f p.1 = 1} ≃
      {y : BitVector k // f y = 1} × BitVector n :=
    { toFun := fun p => (⟨p.val.1,p.property⟩,p.val.2)
      invFun := fun p => ⟨(p.1.val,p.2),p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr (E₁.trans E₂)
  rw [Fintype.card_prod,Fintype.card_subtype,Fintype.card_subtype] at h
  simpa only [rmWordWeight,show Fintype.card (BitVector n) = 2^n by simp [BitVector,ZMod.card]] using h

/-- A degree-`d` template in `k` coordinates with trivial translation
stabilizer gives at least `2^(k*n)` different words of its exact
relative weight after adjoining `n` free coordinates. -/
theorem essential_template_graph_shell_lower {k d : ℕ} {f : Word k}
    (hf : f ∈ reedMullerCode k d)
    (hEssential : ∀ a : BitVector k, (∀ x, f (x+a) = f x) → a = 0) (n : ℕ) :
    2^(k*n) ≤ weightCount (indexedReedMuller (k+n) d) (rmWordWeight f*2^n) := by
  classical
  let C := {g : reedMullerCode (k+n) d // rmWordWeight g.val = rmWordWeight f*2^n}
  let build (A : ShiftMatrix k n) : C :=
    ⟨⟨fun x => f (graphProjection A x),
      reedMullerCode_comp_linear_dimensions hf (graphProjection A)⟩,graphProjection_weight A f⟩
  have hInj : Function.Injective build := by
    intro A B h
    have hw := congrArg (fun c : C => c.val.val) h
    have hAdd (z : BitVector n) : shiftVector A z = shiftVector B z := by
      have hShift : ∀ y, f (y+shiftVector A z) = f (y+shiftVector B z) := by
        intro y
        have he := congrFun hw (Fin.append y z)
        change f (graphProjection A (Fin.append y z)) = f (graphProjection B (Fin.append y z)) at he
        rwa [graphProjection_append,graphProjection_append] at he
      have hDiff : shiftVector A z-shiftVector B z = 0 := by
        apply hEssential
        intro x
        have he := hShift (x-shiftVector B z)
        rwa [sub_add_cancel,show x-shiftVector B z+shiftVector A z =
          x+(shiftVector A z-shiftVector B z) by abel] at he
      exact sub_eq_zero.1 hDiff
    funext i j
    have hz := congrFun (hAdd (Pi.single j 1)) i
    change A i ⬝ᵥ Pi.single j 1 = B i ⬝ᵥ Pi.single j 1 at hz
    simpa only [dotProduct_single_one] using hz
  have hCard := Nat.card_le_card_of_injective build hInj
  rw [indexedReedMuller_weightCount]
  have h : Nat.card (ShiftMatrix k n) = 2^(k*n) := by
    rw [Nat.card_eq_fintype_card]
    simp only [ShiftMatrix, BitVector, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul, Nat.mul_comm]
  rwa [h] at hCard

open Lean in
run_cmd do
  for ax in ← collectAxioms ``essential_template_graph_shell_lower do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in the essential template lower bound"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
