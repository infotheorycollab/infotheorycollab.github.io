import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GmdThreshold
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateDecodingRadius
import Lean.Util.CollectAxioms

/-! Apply the threshold sweep to the scaled binary concatenation. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem innerEncode_distance {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (a b : Fin k → ZMod 2) :
    hammingDist (innerEncode G a) (innerEncode G b) = hammingWt (innerEncode G (a - b)) := by
  change (univ.filter fun j => innerEncode G a j ≠ innerEncode G b j).card =
    (univ.filter fun j => innerEncode G (a - b) j ≠ 0).card
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j _
  simp only [innerEncode, Matrix.sub_vecMul, Pi.sub_apply, sub_ne_zero]

private theorem hammingDist_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι × κ → ZMod 2) : hammingDist a b = ∑ i : ι,
      hammingDist (fun j => a (i, j)) (fun j => b (i, j)) := by
  simp only [hammingDist, Finset.card_filter, Fintype.sum_prod_type]

/-- Produce the error-and-erasure input to the outer decoder at one reliability
threshold. Zero multipliers are erased at every threshold. -/
def scaledGmdOuterInput {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α hard : Fin n → F) (hardDistance : Fin n → ℕ) (din threshold : ℕ) : Fin n → Option F :=
  fun i => if α i ≠ 0 ∧ threshold < din - 2 * hardDistance i then some ((α i)⁻¹ * hard i) else none

/-- Given nearest hard decisions and an errors-and-erasures decoder for the
outer code, the concrete scaled GMD sweep recovers within the finite radius. -/
theorem scaledGmdSweep_recovers
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n K g din erasures radius : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (α hard : Fin n → F)
    (hInner : ∀ a : Fin k → ZMod 2, a ≠ 0 → din ≤ hammingWt (innerEncode G a))
    (hZeros : n - hammingWt α ≤ erasures)
    (hRadius : 2 * radius < din * (n - (K + g - 1) - erasures))
    (y : Fin n × Fin m → ZMod 2) (f : C.code)
    (hClose : hammingDist (flatScaledEncoder iso G C α f) y ≤ radius)
    (hHard : ∀ (i : Fin n) (a : F),
      hammingDist (innerEncode G (iso (hard i))) (fun j => y (i, j)) ≤
        hammingDist (innerEncode G (iso a)) (fun j => y (i, j)))
    (outerDecode : (Fin n → Option F) → Option C.code)
    (hOuter : ∀ z : Fin n → Option F,
      (∑ i : Fin n, match z i with | none => 1 | some a => if a ≠ f.val i then 2 else 0) <
        n - (K + g - 1) → outerDecode z = some f) :
    let hardDistance := fun i : Fin n => hammingDist (innerEncode G (iso (hard i))) (fun j => y (i, j))
    gmdSweep din (fun j => outerDecode (scaledGmdOuterInput α hard hardDistance din j))
      (fun v => decide (hammingDist (flatScaledEncoder iso G C α v) y ≤ radius)) = some f := by
  classical
  intro hardDistance
  let active := (univ : Finset (Fin n)).filter (fun i => α i ≠ 0)
  let errors := fun i => hammingDist (innerEncode G (iso (α i * f.val i))) (fun j => y (i, j))
  let wrong := fun i => decide (hard i ≠ α i * f.val i)
  have hTotal : (∑ i ∈ active, errors i) ≤ radius := by
    have hFull : (∑ i, errors i) ≤ radius := by
      rw [hammingDist_product] at hClose
      exact hClose
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans hFull
  have hTriangle (i : Fin n) (_ : i ∈ active) (hi : wrong i = true) :
      din ≤ hardDistance i + errors i := by
    have hDifferent : hard i ≠ α i * f.val i := of_decide_eq_true hi
    have hSub : iso (hard i) - iso (α i * f.val i) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hDifferent (iso.injective h))
    have hD := hInner _ hSub
    rw [← innerEncode_distance] at hD
    refine hD.trans ?_
    change _ ≤ hammingDist (innerEncode G (iso (hard i))) (fun j => y (i, j)) +
      hammingDist (innerEncode G (iso (α i * f.val i))) (fun j => y (i, j))
    rw [hammingDist_comm (innerEncode G (iso (α i * f.val i))) (fun j => y (i, j))]
    exact hammingDist_triangle _ _ _
  have hErasures : ((univ : Finset (Fin n)).filter fun i => ¬α i ≠ 0).card ≤ erasures := by
    have hCount := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => α i ≠ 0)
    change hammingWt α + _ = _ at hCount
    rw [card_univ, Fintype.card_fin] at hCount
    omega
  apply gmdSweep_recovers active hardDistance errors wrong (fun i _ => hHard i _) hTriangle
    ((Nat.mul_le_mul_left 2 hTotal).trans_lt hRadius)
    (fun j => outerDecode (scaledGmdOuterInput α hard hardDistance din j)) _ f
  · intro j _ hCost
    apply hOuter
    let cost := fun i : Fin n => match scaledGmdOuterInput α hard hardDistance din j i with
      | none => (1 : ℕ)
      | some a => if a ≠ f.val i then 2 else 0
    change ∑ i, cost i < _
    rw [← sum_filter_add_sum_filter_not univ (fun i => α i ≠ 0) cost]
    have hActive : (∑ i ∈ active, cost i) =
        ∑ i ∈ active, gmdCoordinateCost din (hardDistance i) j (wrong i) := by
      apply sum_congr rfl
      intro i hi
      have hα := (mem_filter.mp hi).2
      have hSymbol : (α i)⁻¹ * hard i = f.val i ↔ hard i = α i * f.val i :=
        inv_mul_eq_iff_eq_mul₀ hα
      by_cases hKeep : j < din - 2 * hardDistance i <;>
        simp [cost, scaledGmdOuterInput, gmdCoordinateCost, hα, hKeep, hSymbol, wrong]
    have hInactive : (∑ i ∈ univ.filter (fun i => ¬α i ≠ 0), cost i) =
        (univ.filter (fun i => ¬α i ≠ 0)).card := by
      calc
        _ = ∑ _i ∈ univ.filter (fun i => ¬α i ≠ 0), (1 : ℕ) := by
          exact sum_congr rfl fun i hi => by simp [cost, scaledGmdOuterInput, (mem_filter.mp hi).2]
        _ = _ := by simp
    change (∑ i ∈ active, cost i) + (∑ i ∈ univ.filter (fun i => ¬α i ≠ 0), cost i) < _
    rw [hActive, hInactive]
    omega
  · exact decide_eq_true hClose
  · intro v hv
    exact (scaledEncoder_unique_within_radius iso G C hInner α hZeros hRadius y f v hClose
      (of_decide_eq_true hv)).symm

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``scaledGmdOuterInput, ``scaledGmdSweep_recovers] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
