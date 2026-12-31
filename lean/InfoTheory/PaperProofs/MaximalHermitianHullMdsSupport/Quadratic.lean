module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.RelativeRigid
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.CharP.Reduced
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] [Fintype F] [Fintype I] {α β : I → Option F} {u v : I → F}

omit [Fintype I] [Fintype F] in
theorem quad_det {P Q : F[X]} (hp : P.natDegree ≤ 2) (hq : Q.natDegree ≤ 2)
    (h : ∀ x y : Option F, point 2 P x*point 2 Q y = point 2 Q x*point 2 P y → x = y) :
    ringChar F = 2 := by
  let A := P.coeff 0 * Q.coeff 1 - Q.coeff 0 * P.coeff 1
  let B := P.coeff 0 * Q.coeff 2 - Q.coeff 0 * P.coeff 2
  let C := P.coeff 2 * Q.coeff 1 - Q.coeff 2 * P.coeff 1
  have hB : B ≠ 0 := by
    intro he
    have hh := h (some 0) none (by simpa [point,← coeff_zero_eq_eval_zero] using sub_eq_zero.mp he)
    contradiction
  have ev : ∀ (f : F[X]), f.natDegree ≤ 2 → ∀ z, point 2 f (some z) =
      f.coeff 0 + f.coeff 1*z + f.coeff 2*z^2 := by
    intro f hf z
    rw [point,eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
    simp [sum_range_succ]
  have hA : A = 0 := by
    let t := -A/B
    have he : A+B*t = 0 := by rw [show t = -A/B from rfl,mul_div_cancel₀ _ hB,add_neg_cancel]
    have ht : (some 0 : Option F) = some t := by
      apply h
      rw [ev P hp,ev P hp,ev Q hq,ev Q hq]
      unfold A B at he
      linear_combination t * he
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp (Option.some.inj ht).symm).resolve_right hB)
  have hC : C = 0 := by
    by_contra hn
    let t := B/C
    have he : C*t-B = 0 := sub_eq_zero.mpr (mul_div_cancel₀ _ hn)
    refine (show none ≠ some t by simp) (h none (some t) ?_)
    rw [ev P hp,ev Q hq,point,point]
    unfold C B at he
    linear_combination he
  apply neg_one_eq_one_iff.mp
  apply Option.some.inj
  apply h
  rw [ev P hp,ev P hp,ev Q hq,ev Q hq]
  unfold A at hA
  unfold C at hC
  linear_combination 2 * hA + 2 * hC

theorem quadratic (hα : Function.Injective α) (hβ : Function.Injective β)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hn : Fintype.card I = Fintype.card F+1) :
    best (grs α u 1) (grs β v 2) = finrank F (grs α u 1) ↔ Fintype.card F % 2 = 0 := by
  rw [interpolation hu hv,← FiniteField.even_card_iff_char_two]
  constructor
  · rintro ⟨π,r,G,hr,h⟩
    have h0 := h 0 (by decide)
    have h1 := h 1 le_rfl
    apply quad_det h0.1 h1.1
    intro x y
    obtain ⟨i,rfl⟩ := (full_bijective hβ hn).2 x
    obtain ⟨j,rfl⟩ := (full_bijective hβ hn).2 y
    rw [h0.2,h0.2,h1.2,h1.2,pow_zero,pow_one]
    intro he
    apply congrArg β
    apply π.injective
    apply hα
    cases ei : α (π i) <;> cases ej : α (π j) <;> simp [ei,ej,point,coeff_one,hr] at he ⊢
    exact mul_left_cancel₀ (hr j) (by
      apply mul_left_cancel₀ (hr i)
      linear_combination -he)
  · intro he
    let : CharP F 2 := ringChar.of_eq he
    let sq : Option F → Option F := Option.map (fun x => x^2)
    have hs : Function.Injective sq := by
      intro x y h
      cases x <;> cases y <;> simp [sq] at h ⊢
      exact frobenius_inj F 2 h
    let f := Equiv.ofBijective α (full_bijective hα hn)
    let g := Equiv.ofBijective β (full_bijective hβ hn)
    let k := Equiv.ofBijective sq (Finite.injective_iff_bijective.mp hs)
    let π := (g.trans k).trans f.symm
    have hπ : ∀ i, α (π i) = sq (β i) := fun i => f.apply_symm_apply _
    refine ⟨π,fun _ => 1,fun j => X^(j*2),fun _ => one_ne_zero,?_⟩
    intro j hj
    refine ⟨by rw [natDegree_X_pow];omega,?_⟩
    intro i
    rw [hπ]
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;>
      cases β i <;> simp [sq,point,coeff_one]

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
