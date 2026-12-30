import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic

/-! The spectral argument for the filtration by degrees of subset incidence vectors. -/

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

/-- If a linear map acts on each successive quotient by a scalar, every
eigenvalue equals one of those scalars. The first filtration subspace
containing the eigenvector determines the scalar. -/
theorem eigenvalue_eq_filtration_scalar {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (F : ℕ → Submodule ℝ V) (e : ℕ → ℝ) (L : ℕ)
    (hTop : F L = ⊤)
    (hBase : ∀ v ∈ F 0, A v - e 0 • v = 0)
    (hStep : ∀ j, 0 < j → j ≤ L → ∀ v ∈ F j, A v - e j • v ∈ F (j - 1))
    {z : ℝ} {v : V} (hv : v ≠ 0) (hEig : A v = z • v) :
    ∃ j ≤ L, z = e j := by
  classical
  have hL : v ∈ F L := by rw [hTop]; exact Submodule.mem_top
  have hex : ∃ j, v ∈ F j := ⟨L, hL⟩
  let j := Nat.find hex
  have hj : v ∈ F j := Nat.find_spec hex
  have hjL : j ≤ L := Nat.find_min' hex hL
  refine ⟨j, hjL, ?_⟩
  by_contra hne
  have hz : z - e j ≠ 0 := sub_ne_zero.mpr hne
  have he : (z - e j) • v = A v - e j • v := by
    rw [hEig, sub_smul]
  by_cases hj0 : j = 0
  · have h0 : (z - e j) • v = 0 := by
      rw [he, hj0]
      exact hBase v (hj0 ▸ hj)
    apply hv
    have h := congrArg (fun w : V => (z - e j)⁻¹ • w) h0
    simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul, smul_zero] using h
  · have hjPos : 0 < j := Nat.pos_of_ne_zero hj0
    have hm : (z - e j) • v ∈ F (j - 1) := by
      rw [he]
      exact hStep j hjPos hjL v hj
    have hPrev := (F (j - 1)).smul_mem (z - e j)⁻¹ hm
    rw [smul_smul, inv_mul_cancel₀ hz, one_smul] at hPrev
    exact (not_le_of_gt (Nat.sub_lt hjPos Nat.zero_lt_one)) (Nat.find_min' hex hPrev)

private theorem alternating_subsets {α : Type*} [DecidableEq α] (T : Finset α) :
    (∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card) = if T = ∅ then 1 else 0 := by
  calc
    _ = ∑ j ∈ Finset.range (T.card + 1), T.card.choose j • (-1 : ℝ) ^ j :=
      Finset.sum_powerset_apply_card _
    _ = ((-1 : ℝ) + 1) ^ T.card := by
      rw [add_pow]
      simp [nsmul_eq_mul, mul_comm]
    _ = _ := by
      by_cases h : T = ∅
      · simp [h]
      · have hc : T.card ≠ 0 := fun h0 => h (Finset.card_eq_zero.mp h0)
        simp [h, hc]

/-- Inclusion–exclusion expresses the disjointness indicator as a sum of
subset indicators. -/
theorem disjoint_indicator_eq_subset_sum {α : Type*} [DecidableEq α] (T S : Finset α) :
    (if Disjoint T S then (1 : ℝ) else 0) =
      ∑ U ∈ T.powerset, (-1 : ℝ) ^ U.card * (if U ⊆ S then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hFilter : T.powerset.filter (fun U => U ⊆ S) = (T ∩ S).powerset := by
    ext U
    simp [Finset.subset_inter_iff]
  rw [hFilter, alternating_subsets]
  by_cases hd : Disjoint T S
  · simp [hd, Finset.disjoint_iff_inter_eq_empty.mp hd]
  · have hne : T ∩ S ≠ ∅ := fun he => hd (Finset.disjoint_iff_inter_eq_empty.mpr he)
    simp [hd, hne]

run_cmd do
  for name in [``eigenvalue_eq_filtration_scalar, ``disjoint_indicator_eq_subset_sum] do
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
