import Mathlib.LinearAlgebra.Dual.Lemmas
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.Operational

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Nested
open Finset Module
variable {F G K L : Type} [Field F] [Fintype G] [AddCommGroup G] [Module F G]
  [Fintype K] [AddCommGroup K] [Module F K] [Fintype L] [AddCommGroup L] [Module F L]

abbrev Checks (F G K L : Type) [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup K] [Module F K] [AddCommGroup L] [Module F L] :=
  G →ₗ[F] K × L

variable [Fintype (Checks F G K L)]

/-- Equal-size fibers of evaluation at a nonzero vector. -/
theorem uniform_evaluation (x : G) (hx : x ≠ 0) (f : K × L → ℝ) :
    (∑ A : Checks F G K L, f (A x)) * Fintype.card (K × L) =
      Fintype.card (Checks F G K L) * ∑ y, f y := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one F hx
  have h (y : K × L) : (∑ A : Checks F G K L, f (A x + y)) =
      ∑ A : Checks F G K L, f (A x) := by
    let M : Checks F G K L := φ.smulRight y
    have hM : M x = y := by simp [M,hφ]
    apply Fintype.sum_equiv (Equiv.addRight M)
    intro A
    change _ = f ((A+M) x)
    rw [LinearMap.add_apply,hM]
  have h' (A : Checks F G K L) : (∑ y, f (A x + y)) = ∑ y, f y :=
    Fintype.sum_equiv (Equiv.addLeft (A x)) _ _ (fun _ => rfl)
  have e := sum_congr (rfl : (univ : Finset (K × L)) = univ) (fun y _ => h y)
  rw [sum_comm] at e
  simp_rw [h'] at e
  simpa [mul_comm] using e.symm

def pre (A : Checks F G K L) (x : G) := (A x).1

theorem check_collision {x y : G} (hne : x ≠ y) :
    (∑ A : Checks F G K L, if A x = A y then (1:ℝ) else 0) *
      Fintype.card (K × L) = Fintype.card (Checks F G K L) := by
  simpa [map_sub,sub_eq_zero] using uniform_evaluation (F:=F) (x-y)
    (sub_ne_zero.mpr hne) (fun z : K × L => if z = 0 then (1:ℝ) else 0)

theorem prefix_collision {x y : G} (hne : x ≠ y) :
    (∑ A : Checks F G K L, if pre A x = pre A y then (1:ℝ) else 0) *
      Fintype.card K = Fintype.card (Checks F G K L) := by
  have h := uniform_evaluation (F:=F) (x-y) (sub_ne_zero.mpr hne)
    (fun z : K × L => if z.1 = 0 then (1:ℝ) else 0)
  have hp : (0:ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  apply mul_right_cancel₀ hp.ne'
  have he : (∑ z : K × L, if z.1=0 then (1:ℝ) else 0) = Fintype.card L := by
    rw [Fintype.sum_prod_type_right]
    simp
  rw [he,Fintype.card_prod,Nat.cast_mul] at h
  simp only [pre,map_sub,Prod.fst_sub,sub_eq_zero,mul_assoc] at h ⊢
  refine Eq.trans ?_ h
  congr 1

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.uniform_evaluation, ``Nested.check_collision, ``Nested.prefix_collision] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
