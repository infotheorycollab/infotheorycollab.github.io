import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyDyadicHierarchy
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleTranslations
import Mathlib.Algebra.BigOperators.Fin

/-! Exact containment and moment translation on the actual dyadic hierarchy. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Left and right children have consecutive dyadic box labels. -/
def dyadicBoxChild {j : ℕ} (i : Fin (dyadicLevelBoxes j)) (b : Bool) : Fin (dyadicLevelBoxes (j + 1)) :=
  ⟨2 * i.val + b.toNat, by
    rw [dyadicLevelBoxes_succ]
    have hi := i.isLt
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩

private theorem dyadicBoxChild_fiber {B D j : ℕ} (hB : 0 < B) (hj : j < D)
    (i : Fin (dyadicLevelBoxes j)) (b : Bool) (a : Fin (dyadicLevelBoxes D * B)) :
    dyadicLevelBoxOf hB hj a = dyadicBoxChild i b ↔
      dyadicLevelBoxOf hB (Nat.le_of_lt hj) a = i ∧
      (dyadicLevelBoxOf hB hj a).val % 2 = b.toNat := by
  have hParent := congrArg Fin.val (dyadicLevelBoxOf_parent hB hj a)
  change (dyadicLevelBoxOf hB hj a).val / 2 = (dyadicLevelBoxOf hB (Nat.le_of_lt hj) a).val at hParent
  rw [Fin.ext_iff, Fin.ext_iff]
  change _ = 2 * i.val + b.toNat ↔ _
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- The fiber of a parent is the disjoint union of its left and right child fibers. -/
theorem dyadicBox_fiber_sum_children {K : Type*} [AddCommMonoid K] {B D j : ℕ}
    (hB : 0 < B) (hj : j < D) (i : Fin (dyadicLevelBoxes j)) (f : Fin (dyadicLevelBoxes D * B) → K) :
    (∑ a ∈ Finset.univ.filter (fun a => dyadicLevelBoxOf hB (Nat.le_of_lt hj) a = i), f a) =
      ∑ b : Bool, ∑ a ∈ Finset.univ.filter (fun a => dyadicLevelBoxOf hB hj a = dyadicBoxChild i b), f a := by
  classical
  simp only [Fintype.sum_bool, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hBit : (dyadicLevelBoxOf hB hj a).val % 2 = 0 ∨ (dyadicLevelBoxOf hB hj a).val % 2 = 1 := by omega
  rcases hBit with hBit | hBit <;> by_cases hBox : dyadicLevelBoxOf hB (Nat.le_of_lt hj) a = i <;>
    simp only [dyadicBoxChild_fiber hB hj, hBit, hBox, Bool.toNat_false, Bool.toNat_true,
      Nat.one_ne_zero, Nat.zero_ne_one, and_false, and_true, ite_true, ite_false, add_zero, zero_add]

/-- The exact degree-r moment over all source points in a box. -/
noncomputable def dyadicSourceMoment {B D j : ℕ} (hB : 0 < B) (hj : j ≤ D)
    (source charge : Fin (dyadicLevelBoxes D * B) → ℂ) (center : Fin (dyadicLevelBoxes j) → ℂ)
    (i : Fin (dyadicLevelBoxes j)) (r : ℕ) : ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a => dyadicLevelBoxOf hB hj a = i),
    charge a * (source a - center i) ^ r

/-- Translating the two child moments recovers the full moment of the
    parent, with no loss from truncating the moment vectors at any order. -/
theorem dyadicSourceMoment_translate {B D j : ℕ} (hB : 0 < B) (hj : j < D)
    (source charge : Fin (dyadicLevelBoxes D * B) → ℂ)
    (parentCenter : Fin (dyadicLevelBoxes j) → ℂ)
    (childCenter : Fin (dyadicLevelBoxes (j + 1)) → ℂ)
    (i : Fin (dyadicLevelBoxes j)) (r : ℕ) :
    dyadicSourceMoment hB (Nat.le_of_lt hj) source charge parentCenter i r =
      ∑ b : Bool, ∑ s : Fin (r + 1),
        ((r.choose s.val : ℂ) * (childCenter (dyadicBoxChild i b) - parentCenter i) ^ (r - s.val)) *
          dyadicSourceMoment hB hj source charge childCenter (dyadicBoxChild i b) s.val := by
  classical
  unfold dyadicSourceMoment
  rw [dyadicBox_fiber_sum_children hB hj i]
  apply Finset.sum_congr rfl
  intro b _
  let J := {a : Fin (dyadicLevelBoxes D * B) // dyadicLevelBoxOf hB hj a = dyadicBoxChild i b}
  let c := childCenter (dyadicBoxChild i b)
  let δ := c - parentCenter i
  let v (a : J) := source a.val - c
  have h := multipole_moment_translate v (fun a => charge a.val) δ r
  have hShift (a : J) : v a + δ = source a.val - parentCenter i := by dsimp [v, δ]; ring
  simp only [hShift] at h
  let term (s : ℕ) := ((r.choose s : ℂ) * δ ^ (r - s)) *
    ∑ a ∈ Finset.univ.filter (fun a => dyadicLevelBoxOf hB hj a = dyadicBoxChild i b),
      charge a * (source a - c) ^ s
  change _ = ∑ s : Fin (r + 1), term s.val
  rw [Fin.sum_univ_eq_sum_range term (r + 1)]
  have hConvert (F : Fin (dyadicLevelBoxes D * B) → ℂ) :
      (∑ a ∈ Finset.univ.filter (fun a => dyadicLevelBoxOf hB hj a = dyadicBoxChild i b), F a) =
        ∑ a : J, F a.val := Finset.sum_subtype _ (fun _ => by simp) F
  simp only [term]
  simp_rw [hConvert]
  exact h

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
