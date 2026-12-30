module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section
noncomputable section
/-! Finite-field root control for polynomials with coefficients in
a finite-dimensional, possibly noncommutative algebra. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Transfer
open Module Finset
variable {F R : Type} [Field F] [Ring R] [Algebra F R] [FiniteDimensional F R]

def eval (d : ℕ) (a : ℕ → R) (z : F) : R := ∑ t ∈ range (d+1), z^t • a t

variable (F) in
def companion (d : ℕ) (a : ℕ → R) (b : R) : Module.End F (Fin d → R) where
  toFun x i := if h : i.val + 1 < d then x ⟨_,h⟩ else
    - ∑ j : Fin d, b * a j.val * x j
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply]
    split
    · rfl
    simp [mul_add,sum_add_distrib,add_comm]
  map_smul' := by
    intro c x
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply]
    split
    · rfl
    simp [smul_sum]

theorem singular (d : ℕ) (a : ℕ → R) (b : R) (hb : b * a d = 1)
    (z : F) (hz : ¬IsUnit (eval d a z)) :
    ∃ x ∈ (companion F d a b).eigenspace z, x ≠ 0 := by
  let f := LinearMap.mulLeft F (eval d a z)
  have hn : LinearMap.ker f ≠ ⊥ := by
    intro hf
    have hi := LinearMap.ker_eq_bot.mp hf
    exact hz (IsUnit.isUnit_iff_mulLeft_bijective.mpr
      ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩)
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have he : eval d a z * x = 0 := hx
  have hd : 0 < d := by
    by_contra! h
    have ha : d = 0 := by omega
    have ht := congrArg (b * ·) he
    simp [eval,ha] at ht
    rw [ha] at hb
    exact h0 (by rwa [← mul_assoc,hb,one_mul] at ht)
  let y : Fin d → R := fun j => z ^ j.val • x
  have hs : - ∑ j : Fin d, b * a j.val * y j = z^d • x := by
    unfold eval at he
    rw [sum_range_succ,add_mul,sum_mul] at he
    have ht := congrArg (b * ·) he
    rw [mul_add,mul_zero,smul_mul_assoc,mul_smul_comm,← mul_assoc,hb,one_mul,mul_sum,
      ← Fin.sum_univ_eq_sum_range] at ht
    rw [eq_neg_of_add_eq_zero_right ht]
    simp [y,mul_assoc]
  refine ⟨y,Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
  · funext i
    simp only [companion,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply]
    split
    · simp [y,pow_succ',mul_smul]
    rw [hs,show z^d = z^(i.val+1) from congrArg (z ^ ·) (by omega)]
    simp [y,pow_succ',mul_smul]
  intro hy
  exact h0 (by simpa [y] using congrFun hy ⟨0,hd⟩)

open scoped Classical in
def bad [Fintype F] (d : ℕ) (a : ℕ → R) : Finset F :=
  univ.filter fun z => ¬ IsUnit (eval d a z)

theorem bad_card [Fintype F] (d : ℕ) (a : ℕ → R) (ha : IsUnit (a d)) :
    (bad (F := F) d a).card ≤ d * finrank F R := by
  classical
  obtain ⟨b,hb⟩ := ha
  let S := bad (F := F) d a
  have h (z : S) := singular d a (↑b⁻¹) (by rw [← hb];exact b.inv_val)
    z.val (mem_filter.mp z.property).2
  choose x hx hn using h
  have hl := ((companion F d a (↑b⁻¹)).eigenspaces_iSupIndep.comp
    (show Function.Injective (fun z : S => z.val) from Subtype.val_injective)).linearIndependent _ hx hn
  simpa [S,finrank_pi_fintype] using hl.fintype_card_le_finrank

omit [FiniteDimensional F R] in
theorem mem_bad [Fintype F] (d : ℕ) (a : ℕ → R) (z : F) :
    z ∈ bad d a ↔ ¬IsUnit (eval d a z) := by
  classical
  simp [bad]

