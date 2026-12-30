import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.LowerExterior
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-! An exterior-algebra proof of the characteristic-two bound.
For each target T, a symmetric bilinear form on the kernel induces a
symmetric determinant pairing on its exterior powers. On the diagonal,
cross terms cancel. The recovery wedges for S have nonzero self-pairing
precisely when S is contained in T. -/
open Finset Module Lean exteriorPower
open scoped Classical
noncomputable section
namespace InfoTheory.PaperProofs.BatchLower
variable {F : Type*} [Field F] [CharP F 2] {I H : Type*} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H] {k t : ℕ} {E : Enc F I H}

section
variable {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ}
  (B : V →ₗ[F] Dual F V)

def detPair (n : ℕ) : (⋀[F]^n V) →ₗ[F] Dual F (⋀[F]^n V) :=
  (pairingDual F V n).comp (exteriorPower.map n B)

lemma detPair_apply (x y : Fin n → V) :
    detPair B n (ιMulti F n x) (ιMulti F n y) =
      (Matrix.of fun i j => B (x j) (y i)).det := by
  simp [detPair, map_apply_ιMulti, pairingDual_ιMulti_ιMulti]

lemma diag_sum {A : Type*} (s : Finset A) (x : A → Fin n → V)
    (c : A → F) (hs : ∀ x y, B x y = B y x) :
    detPair B n (∑ i ∈ s, c i • ιMulti F n (x i)) (∑ i ∈ s, c i • ιMulti F n (x i)) =
      ∑ i ∈ s, (c i)^2 * detPair B n (ιMulti F n (x i)) (ιMulti F n (x i)) := by
  have symm (i j : A) : detPair B n (ιMulti F n (x i)) (ιMulti F n (x j)) =
      detPair B n (ιMulti F n (x j)) (ιMulti F n (x i)) := by
    rw [detPair_apply, detPair_apply, ← Matrix.det_transpose]
    congr 1
    ext a b
    exact hs _ _
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    simp only [map_add, LinearMap.add_apply]
    have cross : detPair B n (c a • ιMulti F n (x a)) (∑ i ∈ s, c i • ιMulti F n (x i)) =
        detPair B n (∑ i ∈ s, c i • ιMulti F n (x i)) (c a • ιMulti F n (x a)) := by
      simp only [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
        smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by rw [symm a i]; ring
    rw [cross, add_assoc, ← add_assoc (detPair B n (∑ i ∈ s, c i • ιMulti F n (x i)) _), CharTwo.add_self_eq_zero]
    simp [sq, mul_assoc]

end

def block (E : Enc F I H) (T : Finset I) : DualSpace E →ₗ[F] Dual F (DualSpace E) :=
  LinearMap.mk₂ F (fun x y => ∑ i ∈ T, ∑ h, E (Pi.single i 1) h ^ 2 * x.val h * y.val h)
    (by intros; simp [mul_add,add_mul,sum_add_distrib])
    (by intros; simp [mul_sum,mul_assoc,mul_left_comm,mul_comm])
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp [mul_sum,mul_assoc,mul_left_comm,mul_comm])

lemma block_symm (T : Finset I) (x y : DualSpace E) : block E T x y = block E T y x := by
  simp [block,mul_assoc,mul_comm,mul_left_comm]

lemma recover_three (b : Batch E k) (S : Finset I) (hs : 3 * S.card ≤ k) (i₀ : I) :
    ∃ a : (↥S × Option (Fin 2)) → H → F,
      (∀ p, generator E (a p) = Pi.single p.1.val 1) ∧
      ∀ p q, p ≠ q → ∀ h, a p h * a q h = 0 := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥S × Option (Fin 2)) ≤ Fintype.card (Fin k) by
      simpa [mul_comm] using hs)
  let q := Function.extend j (fun p => p.1.val) (fun _ => i₀)
  obtain ⟨R,hd,hr⟩ := b q
  choose a ha he using fun p => linearize (hr (j p))
  refine ⟨a, fun p => ?_, ?_⟩
  · rw [he, show q (j p) = p.1.val from j.injective.extend_apply _ _ _]
  · intro p r hpr h
    by_cases hp : h ∈ R (j p)
    · rw [ha r h (disjoint_left.mp (hd _ _ (j.injective.ne hpr)) hp), mul_zero]
    · rw [ha p h hp, zero_mul]

lemma paired_vectors (b : Batch E k) (S : Finset I) (hs : 3 * S.card ≤ k) (i₀ : I) :
    ∃ x : (↥S × Fin 2) → DualSpace E, ∀ T : Finset I, ∀ p q,
      block E T (x p) (x q) = if p.1 = q.1 ∧ p.2 ≠ q.2 ∧ p.1.val ∈ T then 1 else 0 := by
  obtain ⟨a,ha,hd⟩ := recover_three b S hs i₀
  let x (p : ↥S × Fin 2) : DualSpace E :=
    ⟨a (p.1,none) - a (p.1,some p.2), LinearMap.mem_ker.mpr (by simp [ha])⟩
  refine ⟨x, ?_⟩
  rintro T ⟨i,u⟩ ⟨j,v⟩
  change (∑ l ∈ T, ∑ h, E (Pi.single l 1) h ^ 2 *
    (a (i,none) h - a (i,some u) h) * (a (j,none) h - a (j,some v) h)) = _
  by_cases hij : i = j
  · subst j
    by_cases huv : u = v
    · subst v
      simp only [ne_eq, not_true_eq_false, false_and, and_false, ite_false]
      apply sum_eq_zero
      intro l _
      have hh := congrFun (LinearMap.mem_ker.mp (x (i,u)).property) l
      rw [generator_apply] at hh
      have hf := congrArg (frobenius F 2) hh
      rw [map_sum, Pi.zero_apply, map_zero] at hf
      simpa [x,frobenius_def,sq,mul_assoc,mul_comm,mul_left_comm] using hf
    · have key (l : I) : (∑ h, E (Pi.single l 1) h ^ 2 *
          (a (i,none) h - a (i,some u) h) * (a (i,none) h - a (i,some v) h)) =
          if i.val = l then 1 else 0 := by
        have hh := congrFun (ha (i,none)) l
        rw [generator_apply] at hh
        have hf := congrArg (frobenius F 2) hh
        rw [map_sum] at hf
        trans ∑ h, frobenius F 2 (E (Pi.single l 1) h * a (i,none) h)
        · apply sum_congr rfl
          intro h _
          rw [mul_assoc, sub_mul, mul_sub (a (i,none) h), mul_sub (a (i,some u) h),
            hd (i,none) (i,some v) (by simp) h, hd (i,some u) (i,none) (by simp) h,
            hd (i,some u) (i,some v) (by simp [huv]) h]
          simp [frobenius_def,sq,mul_assoc,mul_left_comm,mul_comm]
        · rw [hf]
          by_cases h : i.val = l <;> simp [Pi.single_apply,h,eq_comm]
      simp [key,huv]
  · simp only [hij, false_and, ite_false]
    apply sum_eq_zero
    intro l _
    apply sum_eq_zero
    intro h _
    rw [mul_assoc, sub_mul, mul_sub (a (i,none) h), mul_sub (a (i,some u) h),
      hd (i,none) (j,none) (by simp [hij]) h, hd (i,none) (j,some v) (by simp) h,
      hd (i,some u) (j,none) (by simp) h, hd (i,some u) (j,some v) (by simp [hij]) h]
    simp

lemma isolate (b : Batch E k) (S : Finset I) (hs : S.card = t)
    (hk : 3 * t ≤ k) (i₀ : I) :
    ∃ x : Fin (2*t) → DualSpace E, ∀ T : Finset I, T.card = t →
      (detPair (block E T) (2*t) (ιMulti F _ x) (ιMulti F _ x) ≠ 0 ↔ S = T) := by
  obtain ⟨x,hx⟩ := paired_vectors b S (by rwa [hs]) i₀
  let e : Fin (2*t) ≃ ↥S × Fin 2 := Fintype.equivOfCardEq (by simp [hs,mul_comm])
  refine ⟨x ∘ e, ?_⟩
  intro T hT
  rw [detPair_apply]
  let M : Matrix (↥S × Fin 2) (↥S × Fin 2) F := Matrix.of fun i j => block E T (x j) (x i)
  change (M.submatrix e e).det ≠ 0 ↔ _
  rw [Matrix.det_submatrix_equiv_self]
  constructor
  · intro hn
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    intro i hi
    by_contra h
    exact hn (Matrix.det_eq_zero_of_column_eq_zero (⟨i,hi⟩,0) fun j => by simp [M,hx,h])
  · rintro rfl
    apply Matrix.det_ne_zero_of_left_inverse (B := M)
    ext ⟨i,u⟩ ⟨j,v⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst j
      fin_cases u <;> fin_cases v <;> simp [M,hx,Fin.sum_univ_two,Matrix.one_apply]
    · fin_cases u <;> fin_cases v <;>
        simp [M,hx,Fin.sum_univ_two,Matrix.one_apply,hij,Ne.symm hij]

/-- Theorem 1, characteristic two, all admissible t. -/
theorem binary_bound [Nonempty I] (b : Batch E k) (ht : 1 ≤ t) (hk : 3*t ≤ k) :
    (Fintype.card I).choose t ≤ (Fintype.card H - Fintype.card I).choose (2*t) := by
  let A := powersetCard t (univ : Finset I)
  have hcard (S : ↥A) : S.val.card = t := (mem_powersetCard.mp S.property).2
  choose x hx using fun S : ↥A => isolate b S.val (hcard S) hk (Classical.arbitrary I)
  have ind : LinearIndependent F (fun S : ↥A => ιMulti F (2*t) (x S)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc T
    have h := diag_sum (block E T.val) univ x c (block_symm T.val)
    rw [hc, map_zero, sum_eq_single T] at h
    · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_right
        ((hx T T.val (hcard T)).mpr rfl))
    · intro S _ hst
      have he := (hx S T.val (hcard T)).not.mpr (fun he => hst (Subtype.ext he))
      rw [not_ne_iff.mp he, mul_zero]
    · simp
  have h := ind.fintype_card_le_finrank
  rw [Fintype.card_coe, exteriorPower.finrank_eq, (dimensions b (by omega)).2] at h
  simpa [A,card_powersetCard] using h

run_cmd do
  for result in [``detPair_apply, ``diag_sum, ``block_symm, ``recover_three,
      ``paired_vectors, ``isolate, ``binary_bound] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BatchLower
