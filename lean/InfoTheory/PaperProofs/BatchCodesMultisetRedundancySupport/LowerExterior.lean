import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Lower
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Finset Module Lean
open scoped Classical
noncomputable section
namespace InfoTheory.PaperProofs.BatchLower
variable {F : Type*} [Field F] [CharP F 2] {I H : Type*} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H] {k : ℕ}

abbrev DualSpace (E : Enc F I H) := ↥(LinearMap.ker (generator E))

variable (E : Enc F I H)

/-- Frobenius-twisted coordinatewise product in characteristic two. -/
def extractPair : DualSpace E [⋀^Fin 2]→ₗ[F] (I → F) where
  toFun v i := ∑ h, E (Pi.single i 1) h ^ 2 * (v 0).val h * (v 1).val h
  map_update_add' := by
    intro _ v j x y
    funext i
    fin_cases j <;> simp [mul_add, add_mul, sum_add_distrib]
  map_update_smul' := by
    intro _ v j c x
    funext i
    fin_cases j <;> simp [mul_sum, mul_comm, mul_left_comm, mul_assoc]
  map_eq_zero_of_eq' := by
    intro v s t h hne
    have e : v 0 = v 1 := by
      fin_cases s <;> fin_cases t <;> first | exact h | exact h.symm | contradiction
    funext i
    rw [e]
    have h0 := congrFun (LinearMap.mem_ker.mp (v 1).property) i
    rw [generator_apply] at h0
    have hh := congrArg (frobenius F 2) h0
    rw [map_sum, Pi.zero_apply, map_zero] at hh
    simpa [frobenius_def, mul_pow, sq, mul_assoc, mul_left_comm, mul_comm] using hh

variable {E}

theorem pair_surjective (b : Batch E k) (hk : 3 ≤ k) :
    Function.Surjective (exteriorPower.alternatingMapLinearEquiv (extractPair E)) := by
  let L := exteriorPower.alternatingMapLinearEquiv (extractPair E)
  have ex (i : I) : ∃ z, L z = Pi.single i 1 := by
    obtain ⟨R,hd,hr⟩ := b (fun _ => i)
    choose a ha he using fun t => linearize (hr t)
    let u : Fin k := ⟨0,by omega⟩
    let v : Fin k := ⟨1,by omega⟩
    let w : Fin k := ⟨2,by omega⟩
    let y (t : Fin k) : DualSpace E :=
      ⟨a u - a t, LinearMap.mem_ker.mpr (by simp [he])⟩
    refine ⟨exteriorPower.ιMulti F 2 ![y v, y w], ?_⟩
    dsimp only [L]
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    funext j
    change (∑ h, E (Pi.single j 1) h ^ 2 * (a u h - a v h) * (a u h - a w h)) = _
    have hg := congrFun (he u) j
    rw [generator_apply] at hg
    have hh := congrArg (frobenius F 2) hg
    rw [map_sum] at hh
    have rhs : frobenius F 2 ((Pi.single i 1 : I → F) j) = (Pi.single i 1 : I → F) j := by
      by_cases h : j = i <;> simp [Pi.single_apply,h]
    rw [rhs] at hh
    rw [← hh]
    apply sum_congr rfl
    intro h _
    by_cases hu : h ∈ R u
    · have hv := ha v h (disjoint_left.mp (hd u v (by simp [u,v])) hu)
      have hw := ha w h (disjoint_left.mp (hd u w (by simp [u,w])) hu)
      simp [hv,hw,frobenius_def,mul_pow,sq,mul_assoc,mul_left_comm,mul_comm]
    · by_cases hv : h ∈ R v
      · have hw := ha w h (disjoint_left.mp (hd v w (by simp [v,w])) hv)
        simp [ha u h hu,hw]
      · simp [ha u h hu,ha v h hv]
  choose z hz using ex
  intro x
  refine ⟨∑ i, x i • z i, ?_⟩
  change L _ = _
  simp only [map_sum,map_smul,hz]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem choose_two (b : Batch E k) (hk : 3 ≤ k) :
    Fintype.card I ≤ (Fintype.card H - Fintype.card I).choose 2 := by
  have h := LinearMap.finrank_le_finrank_of_surjective (pair_surjective b hk)
  rw [finrank_pi, exteriorPower.finrank_eq, (dimensions b (by omega)).2] at h
  exact h

theorem rao_vardy [Nonempty I] (b : Batch E k) (hk : 3 ≤ k)
    {r : ℕ} (hr : r = Fintype.card H - Fintype.card I) :
    2 * Fintype.card I ≤ r * (r - 1) ∧ Real.sqrt (2 * Fintype.card I) + 1/2 ≤ (r : ℝ) := by
  have h := choose_two b hk
  rw [← hr, Nat.choose_two_right] at h
  have h1 : 2 * Fintype.card I ≤ r * (r - 1) := by omega
  have h2 := singleton b (by omega)
  have h3 : 1 ≤ r := by omega
  refine ⟨h1, ?_⟩
  have h4 : (2 : ℝ) * Fintype.card I ≤ (r : ℝ) * ((r : ℝ) - 1) := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr h1
    push_cast [Nat.cast_sub h3] at hh
    exact hh
  rw [← le_sub_iff_add_le, Real.sqrt_le_iff]
  have h5 : (1 : ℝ) ≤ r := by exact_mod_cast h3
  constructor <;> nlinarith

run_cmd do
  for result in [``extractPair, ``pair_surjective, ``choose_two, ``rao_vardy] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BatchLower
