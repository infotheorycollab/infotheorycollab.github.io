import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.Defs
import Mathlib.Algebra.Module.ZMod
import Lean.Util.CollectAxioms

/-! Binary linearity, injectivity, and dimension of scaled concatenated encoders. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Coordinatewise multiplication followed by one binary inner map defines an
additive encoder on the full outer code. -/
def scaledEncoder {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n K g : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α : Fin n → F) : C.code →+ (Fin n → Fin m → ZMod 2) where
  toFun f i := innerEncode G (iso (α i * f.val i))
  map_zero' := by
    funext i
    change innerEncode G (iso (α i * 0)) = 0
    simp only [mul_zero, map_zero, innerEncode, Matrix.zero_vecMul]
  map_add' f g := by
    funext i
    change innerEncode G (iso (α i * (f.val i + g.val i))) =
      innerEncode G (iso (α i * f.val i)) + innerEncode G (iso (α i * g.val i))
    simp only [mul_add, map_add, innerEncode, Matrix.add_vecMul]

/-- The additive image is a binary linear code, using the canonical scalar
action of `ZMod 2` on the inner coordinates. -/
def scaledConcatenatedCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n K g : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α : Fin n → F) : Submodule (ZMod 2) (Fin n → Fin m → ZMod 2) :=
  AddSubgroup.toZModSubmodule 2 (scaledEncoder iso G C α).range

/-- Erasing fewer symbols than the one-point outer distance preserves
injectivity whenever the inner map is injective. -/
theorem scaledEncoder_injective {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n K g : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α : Fin n → F)
    (hInner : Function.Injective (innerEncode G))
    (hZero : n - hammingWt α < n - (K + g - 1)) :
    Function.Injective (scaledEncoder iso G C α) := by
  intro f v hfv
  by_contra hne
  have hSub : f.val - v.val ∈ C.code := C.code.sub_mem f.property v.property
  have hSubNe : f.val - v.val ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
  have hdist := C.primal_dist (f.val - v.val) hSub hSubNe
  have hSupport : Finset.univ.filter (fun i : Fin n => (f.val - v.val) i ≠ 0) ⊆
      Finset.univ.filter (fun i : Fin n => α i = 0) := by
    intro i hi
    have hneAt := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hα
    have hEq := iso.injective (hInner (congrFun hfv i))
    exact hneAt (sub_eq_zero.mpr (mul_left_cancel₀ hα hEq))
  have hZerosEq : (Finset.univ.filter (fun i : Fin n => α i = 0)).card = n - hammingWt α := by
    have hComp : Finset.univ.filter (fun i : Fin n => α i = 0) =
        (Finset.univ.filter (fun i : Fin n => α i ≠ 0))ᶜ := by ext i; simp
    rw [hComp, Finset.card_compl, Fintype.card_fin, hammingWt]
  have hWeight : hammingWt (f.val - v.val) ≤ n - hammingWt α := by
    rw [← hZerosEq, hammingWt]
    exact Finset.card_le_card hSupport
  exact (not_le_of_gt hZero) (hdist.trans hWeight)

/-- An injective scaled encoder has binary image dimension `k K`. -/
theorem scaledConcatenatedCode_finrank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α : Fin n → F)
    (hInj : Function.Injective (scaledEncoder iso G C α)) :
    Module.finrank (ZMod 2) (scaledConcatenatedCode iso G C α) = k * K := by
  classical
  let e : C.code ≃ scaledConcatenatedCode iso G C α :=
    Equiv.ofBijective (fun x => ⟨scaledEncoder iso G C α x, ⟨x, rfl⟩⟩)
      ⟨fun _ _ h => hInj (Subtype.ext_iff.mp h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have hCard : Fintype.card (scaledConcatenatedCode iso G C α) = Fintype.card C.code :=
    (Fintype.card_congr e).symm
  have hQ : Fintype.card F = 2 ^ k := by
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
    Module.card_eq_pow_finrank (K := F), C.finrank_eq, hQ, ← pow_mul] at hCard
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hCard

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``scaledEncoder, ``scaledConcatenatedCode, ``scaledEncoder_injective,
      ``scaledConcatenatedCode_finrank] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
