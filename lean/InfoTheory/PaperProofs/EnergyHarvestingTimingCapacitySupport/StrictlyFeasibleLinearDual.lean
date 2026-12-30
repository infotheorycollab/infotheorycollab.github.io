import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Linear-programming dual multipliers when a strictly positive feasible
point exists. The constraints can have redundant rows. -/

noncomputable section

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- A bounded maximum over a finite nonnegative orthant and linear
constraints has an exact dual multiplier on the range of the constraint
map when the feasible fibre contains a strictly positive vector. -/
theorem linear_dual_of_positive_feasible {ι W : Type*} [Fintype ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : (ι → ℝ) →ₗ[ℝ] W) (c : (ι → ℝ) →ₗ[ℝ] ℝ) (x₀ xₛ : ι → ℝ)
    (hx₀ : ∀ i, 0 < x₀ i) (hA₀ : A x₀ = A xₛ) (hxₛ : ∀ i, 0 ≤ xₛ i)
    (hmax : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → A x = A xₛ → c x ≤ c xₛ) :
    ∃ y : A.range →ₗ[ℝ] ℝ,
      (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → c x ≤ y (A.rangeRestrict x)) ∧
      y (A.rangeRestrict xₛ) = c xₛ := by
  let A' := A.rangeRestrict
  let L : ((ι → ℝ) × ℝ) →ₗ[ℝ] (A.range × ℝ) :=
    (A'.comp (LinearMap.fst ℝ (ι → ℝ) ℝ)).prod
      ((c.comp (LinearMap.fst ℝ (ι → ℝ) ℝ)) - LinearMap.snd ℝ (ι → ℝ) ℝ)
  have hL (x : ι → ℝ) (r : ℝ) : L (x, r) = (A' x, c x - r) := rfl
  let X : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Ioi 0)
  let U : Set ((ι → ℝ) × ℝ) := X ×ˢ Set.Ioi 0
  let z : A.range × ℝ := (A' xₛ, c xₛ)
  let S := L '' U
  have hsU {x : ι → ℝ} {r : ℝ} (hx : ∀ i, 0 < x i) (hr : 0 < r) : (x, r) ∈ U :=
    ⟨fun i _ => hx i, hr⟩
  have hUConv : Convex ℝ U := (convex_pi (fun _ _ => convex_Ioi _)).prod (convex_Ioi _)
  have hUOpen : IsOpen U := (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)).prod isOpen_Ioi
  have hSurj : Function.Surjective L := by
    rintro ⟨w, r⟩
    obtain ⟨x, hAx⟩ := w.property
    refine ⟨(x, c x - r), ?_⟩
    rw [hL, sub_sub_cancel]
    exact Prod.ext (Subtype.ext hAx) rfl
  have hSConv : Convex ℝ S := hUConv.linear_image L
  have hSOpen : IsOpen S := L.isOpenMap_of_finiteDimensional hSurj _ hUOpen
  have hNot : z ∉ S := by
    rintro ⟨⟨x, r⟩, hx, hEq⟩
    rw [hL] at hEq
    have hAx : A x = A xₛ := congrArg Subtype.val (congrArg Prod.fst hEq)
    have hc := hmax x (fun i => (hx.1 i (Set.mem_univ i)).le) hAx
    have hr : 0 < r := hx.2
    have hcost : c x - r = c xₛ := congrArg Prod.snd hEq
    linarith
  obtain ⟨f, hsep⟩ := geometric_hahn_banach_open_point hSConv hSOpen hNot
  let α := f (0, 1)
  have hSplit (w : A.range) (r : ℝ) : f (w, r) = f (w, 0) + r * α := by
    have heq : (w, r) = (w, 0) + r • ((0, 1) : A.range × ℝ) := by simp
    rw [heq, map_add, map_smul]
    rfl
  have hAx₀ : A' x₀ = A' xₛ := Subtype.ext hA₀
  have hα : 0 < α := by
    have h := hsep (L (x₀, 1)) ⟨_, hsU hx₀ zero_lt_one, rfl⟩
    rw [hL, hAx₀, show z = (A' xₛ, c xₛ) from rfl,
      hSplit (A' xₛ) (c x₀ - 1), hSplit (A' xₛ) (c xₛ)] at h
    have hcost : c x₀ ≤ c xₛ := hmax x₀ (fun i => (hx₀ i).le) hA₀
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ c xₛ - c x₀ + 1 by linarith) hn]
  have hWeak (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) : f (L (x, 0)) ≤ f z := by
    let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hd (n : ℕ) : 0 < d n := by unfold d; positivity
    have hweak (n : ℕ) : f (L (x, 0)) + d n * f (L (x₀, 1)) ≤ f z := by
      have hpos (i : ι) : 0 < (x + d n • x₀) i := add_pos_of_nonneg_of_pos (hx i) (mul_pos (hd n) (hx₀ i))
      have h := hsep (L (x + d n • x₀, d n)) ⟨_, hsU hpos (hd n), rfl⟩
      have heq : ((x + d n • x₀, d n) : (ι → ℝ) × ℝ) = (x, 0) + d n • (x₀, 1) := by simp
      rw [heq, map_add, map_smul, map_add, map_smul] at h
      exact h.le
    have hdlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n => f (L (x, 0)) + d n * f (L (x₀, 1))) atTop (𝓝 (f (L (x, 0)))) := by
      simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hdlim.mul_const (f (L (x₀, 1))))
    exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Eventually.of_forall hweak)
  have hZ0 : f z = 0 := by
    have hlo : 0 ≤ f z := by
      have h := hWeak 0 (fun i => le_rfl)
      change f (L 0) ≤ f z at h
      simpa using h
    have hhi := hWeak ((2 : ℝ) • xₛ) (fun i => mul_nonneg (by norm_num) (hxₛ i))
    have hZ : L (xₛ, 0) = z := by simp only [hL, sub_zero, z]
    have hZ2 : L ((2 : ℝ) • xₛ, 0) = (2 : ℝ) • z := by
      rw [← hZ, ← map_smul]
      simp
    rw [hZ2, map_smul] at hhi
    change 2 * f z ≤ f z at hhi
    linarith
  let y : A.range →ₗ[ℝ] ℝ := (-α⁻¹) • f.toLinearMap.comp (LinearMap.inl ℝ A.range ℝ)
  have hy (w : A.range) : y w = -(f (w, 0)) / α := by
    simp [y, div_eq_mul_inv]
    ring
  refine ⟨y, ?_, ?_⟩
  · intro x hx
    have h := hWeak x hx
    rw [hL, sub_zero, hSplit, hZ0] at h
    rw [hy]
    exact (le_div_iff₀ hα).mpr (by linarith)
  · rw [hy, div_eq_iff hα.ne']
    rw [show z = (A' xₛ, c xₛ) from rfl, hSplit] at hZ0
    linarith

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``linear_dual_of_positive_feasible
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "linear_dual_of_positive_feasible depends on disallowed axioms: {extra}"
