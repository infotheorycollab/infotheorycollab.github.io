module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Dual

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t u s m b : ℕ}

namespace Data
variable (D : Data F q t)

theorem dual_exists (ht : t+u+1 = D.S.card) (ha : D.a = 1)
    (v : F → F) (hv : ∀ x, D.w x = v x ^ (q+1)) :
    ∃ E : Data F q u, E.Realized ∧ E.S = D.S ∧ E.a = 1 ∧
      finrank F D.hull ≤ finrank F E.hull ∧
      (D.S = univ → ∀ x, E.w x = (v x)⁻¹ ^ (q+1)) := by
  classical
  let Z := Lagrange.nodal (univ \ D.S) id
  have hZ : Z.Monic := Lagrange.nodal_monic
  have hd : Z.natDegree = q*q-D.S.card := by
    rw [show Z = Lagrange.nodal (univ \ D.S) id from rfl, Lagrange.natDegree_nodal,
      card_sdiff_of_subset (subset_univ _),card_univ,D.card]
  have hz : ∀ x, Z.eval x ≠ 0 ↔ x ∈ D.S := by
    intro x
    constructor
    · intro h
      by_contra hx
      exact h (Lagrange.eval_nodal_at_node (v := id) (mem_sdiff.mpr ⟨mem_univ _,hx⟩))
    · intro hx
      exact Lagrange.eval_nodal_not_at_node fun y hy e =>
        (mem_sdiff.mp hy).2 (by change x = y at e; rwa [← e])
  let w := fun x => Z.eval x / v x
  have hne : ∀ x, w x ≠ 0 ↔ x ∈ D.S := by
    intro x
    constructor
    · intro h
      apply (hz x).mp
      intro he
      exact h (by simp [w,he])
    · intro hx
      apply div_ne_zero ((hz x).mpr hx)
      intro h0
      exact (D.support x).mpr hx (by rw [hv,h0,zero_pow (Nat.succ_ne_zero _)])
  let E : Data F q u := {
    card := D.card
    frob := D.frob
    power := D.power
    S := D.S
    w := fun x => w x^(q+1)
    a := 1
    support := fun x => by simp [hne]
    fixed := fun x => norm_fixed D.card _
    infFixed := one_pow _
    size := by omega }
  refine ⟨E, ⟨w,1,fun _ => rfl,(one_pow _).symm⟩,rfl,rfl,?_,?_⟩
  · have hS := card_le_univ D.S
    rw [D.card] at hS
    apply D.dual_transfer E (by omega : q*q-D.S.card+t+u = q*q-1) Z hZ hd ha rfl
    · intro x
      change w x ^ (q+1) * D.w x = _
      rw [hv, ← mul_pow]
      by_cases hx : v x = 0
      · have h0 : Z.eval x = 0 := by
          by_contra h
          exact (D.support x).mpr ((hz x).mp h)
            (by rw [hv,hx,zero_pow (Nat.succ_ne_zero _)])
        rw [hx,mul_zero,h0]
      · rw [show w x = Z.eval x / v x from rfl,div_mul_cancel₀ _ hx]
    · intro x h
      change w x ^ (q+1) = _
      simp [w,h]
    · exact D.omitted
  · intro h x
    change w x ^ (q+1) = _
    simp [w,Z,h]
end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds
