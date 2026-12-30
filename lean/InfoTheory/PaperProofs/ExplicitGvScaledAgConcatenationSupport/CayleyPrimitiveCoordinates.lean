import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleySampler
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! A primitive field element identifies the residue walk with multiplication. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem field_unit_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Nat.card Fˣ = Fintype.card F - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_units]

/-- Use a supplied primitive element to obtain the multiplicative coordinate isomorphism. -/
noncomputable def cayleyPrimitiveEquiv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : Fˣ) (hg : ∀ a : Fˣ, a ∈ Subgroup.zpowers g) :
    Multiplicative (ZMod (Fintype.card F - 1)) ≃* Fˣ :=
  zmodMulEquivOfGenerator hg (field_unit_card F)

theorem cayleyPrimitiveEquiv_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : Fˣ) (hg : ∀ a : Fˣ, a ∈ Subgroup.zpowers g) (i : ℤ) :
    cayleyPrimitiveEquiv g hg (Multiplicative.ofAdd (i : ZMod (Fintype.card F - 1))) = g ^ i := by
  exact zmodMulEquivOfGenerator_apply_ofAdd_intCast hg (field_unit_card F) i

/-- In the field, a vertex label denotes the corresponding power of the
fixed primitive element. -/
noncomputable def cayleyPrimitiveSymbolEquiv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : Fˣ) (hg : ∀ a : Fˣ, a ∈ Subgroup.zpowers g) :
    Fin (Fintype.card F - 1) ≃ {x : F // x ≠ 0} := by
  letI : NeZero (Fintype.card F - 1) :=
    ⟨(Nat.sub_pos_of_lt (Fintype.one_lt_card : 1 < Fintype.card F)).ne'⟩
  exact (ZMod.finEquiv _).toEquiv.trans
    (Multiplicative.ofAdd.trans ((cayleyPrimitiveEquiv g hg).toEquiv.trans unitsEquivNeZero))

private theorem cayleyFinEquiv_eq_cast (n : ℕ) [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n + 1) i)).symm

theorem cayleyPrimitiveSymbolEquiv_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : Fˣ) (hg : ∀ a : Fˣ, a ∈ Subgroup.zpowers g) (i : Fin (Fintype.card F - 1)) :
    (cayleyPrimitiveSymbolEquiv g hg i).val = ((g ^ i.val : Fˣ) : F) := by
  letI : NeZero (Fintype.card F - 1) :=
    ⟨(Nat.sub_pos_of_lt (Fintype.one_lt_card : 1 < Fintype.card F)).ne'⟩
  change (cayleyPrimitiveEquiv g hg (Multiplicative.ofAdd (ZMod.finEquiv _ i)) : F) = _
  rw [cayleyFinEquiv_eq_cast]
  have h := cayleyPrimitiveEquiv_apply g hg (i.val : ℤ)
  simpa only [Int.cast_natCast, zpow_natCast] using congrArg (fun a : Fˣ => (a : F)) h

/-- The one-bit choice of sign in the exact edge sampler multiplies the
current field symbol by the corresponding positive or negative power. -/
theorem cayleyPrimitiveEquiv_edge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : Fˣ) (hg : ∀ a : Fˣ, a ∈ Subgroup.zpowers g) {degree : ℕ}
    (gs : Fin degree → Fin (Fintype.card F - 1)) (x : Fin (Fintype.card F - 1))
    (label : Fin degree × Fin 2) :
    cayleyPrimitiveEquiv g hg (Multiplicative.ofAdd (cayleyEdgeResidue gs x label)) =
      g ^ x.val * (if label.2 = 0 then g ^ (gs label.1).val else (g ^ (gs label.1).val)⁻¹) := by
  let e := cayleyPrimitiveEquiv g hg
  have hNat (i : ℕ) : e (Multiplicative.ofAdd (i : ZMod (Fintype.card F - 1))) = g ^ i := by
    simpa only [Int.cast_natCast, zpow_natCast] using cayleyPrimitiveEquiv_apply g hg (i : ℤ)
  unfold cayleyEdgeResidue
  by_cases hLabel : label.2 = 0
  · simp only [hLabel, ite_true]
    change e (Multiplicative.ofAdd (x.val : ZMod (Fintype.card F - 1)) *
      Multiplicative.ofAdd ((gs label.1).val : ZMod (Fintype.card F - 1))) = _
    rw [map_mul, hNat, hNat]
  · simp only [hLabel, ite_false]
    change e (Multiplicative.ofAdd (x.val : ZMod (Fintype.card F - 1)) /
      Multiplicative.ofAdd ((gs label.1).val : ZMod (Fintype.card F - 1))) = _
    rw [map_div, hNat, hNat, div_eq_mul_inv]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``cayleyPrimitiveSymbolEquiv_apply, ``cayleyPrimitiveEquiv_edge] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
