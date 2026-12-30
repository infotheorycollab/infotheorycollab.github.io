module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Patch
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Transfer
open Finset Module
variable {F I J R : Type} [Field F] [Ring R] [Algebra F R]


variable {N S : Type} [Ring S] [Algebra F S]


open scoped TensorProduct

def expense (m d : ℕ) := 2^m * m * (m * (d*d))

structure Plan (F I J R : Type) [Field F] [Ring R] [Algebra F R] (A : I → R) where
  r : J → F
  nz : ∀ g, r g ≠ 0
  ann : Finset I → ℕ → R
  kill : ∀ T : Finset I, ∀ i ∈ T, value (A i) (T.card+1) (ann T) = 0
  unit : ∀ T : Finset I, ∀ i, ∀ g g' : J, g ≠ g' →
    IsUnit (eval T.card (fun t => ((A i)^t) ⊗ₜ[F] ann T t) (r g / r g'))

theorem plan [Fintype I] [Fintype J] [Fintype F] [FiniteDimensional F R]
    (A : I → R) (hu : ∀ i, IsUnit (A i))
    (h0 : ∀ T : Finset I, Interp A T T.card 1 (fun _ => 1))
    (hq : Fintype.card J * (expense (Fintype.card I) (finrank F R) * 2) + 1 < Fintype.card F) :
    Nonempty (Plan F I J R A) := by
  classical
  have h (T : Finset I) := monic (h0 T) (one_mul _) (fun _ _ => one_mul _)
    (fun _ _ _ _ => one_mul _)
  choose p hp _ he using h
  let a := fun x : Finset I × I => fun t : ℕ => ((A x.2)^t) ⊗ₜ[F] p x.1 t
  let T := fun x : Finset I × I => bad (F := F) x.1.card (a x)
  have ht (x : Finset I × I) :
      (T x).card ≤ Fintype.card I * (finrank F R * finrank F R) := by
    have hl : IsUnit (a x x.1.card) := by
      unfold a
      rw [hp]
      exact ((hu _).pow _).map (Algebra.TensorProduct.includeLeft : R →ₐ[F] R ⊗[F] R)
    have hr := bad_card (F := F) _ _ hl
    rw [Module.finrank_tensorProduct] at hr
    exact hr.trans (Nat.mul_le_mul_right _ (card_le_univ _))
  have hT : (univ.biUnion T).card ≤ expense (Fintype.card I) (finrank F R) := by
    simpa [expense] using union_bound (S := univ) (fun x _ => ht x)
  obtain ⟨r,hr,hsep⟩ := separated (I := J) (univ.biUnion T)
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 hT)) 1) hq)
  refine ⟨⟨r,hr,p,he,?_⟩⟩
  intro U i g g' hgg'
  by_contra hn
  exact hsep _ _ hgg' (mem_biUnion.mpr ⟨(U,i),mem_univ _,(mem_bad _ _ _).mpr hn⟩)

structure Copies (F J R S : Type) [Field F] [Ring R] [Ring S] [Algebra F R] [Algebra F S] where
  φ : J → R →ₐ[F] S
  separate : ∀ g g', g ≠ g' → ∀ x y, Commute (φ g x) (φ g' y)

structure Assignment (N J I : Type) where
  group : N → J
  index : N → I
  inj : ∀ i j, group i = group j → index i = index j → i = j

namespace Plan
variable {A : I → R} (C : Plan F I J R A) (B : Copies F J R S) (e : Assignment N J I)

def op (i : N) := C.r (e.group i) • B.φ (e.group i) (A (e.index i))

theorem good (U : Finset I) (g : J) (i : N) (hi : e.group i ≠ g) :
    IsUnit (value (C.op B e i) (U.card+1)
      (fun t => (C.r g ^t)⁻¹ • B.φ g (C.ann U t))) := by
  let f : R ⊗[F] R →ₐ[F] S := Algebra.TensorProduct.lift (B.φ (e.group i)) (B.φ g)
    (B.separate _ _ hi)
  have hu := (C.unit U (e.index i) _ _ hi).map f
  unfold eval at hu
  rw [map_sum] at hu
  unfold value
  convert hu using 1
  apply sum_congr rfl
  intro t _
  rw [map_smul,div_pow,div_eq_mul_inv,← smul_smul,op,smul_pow,smul_mul_assoc,mul_smul_comm]
  simp [f,Algebra.TensorProduct.lift_tmul]

variable [DecidableEq I]
theorem select (i : N) (T : Finset N) (hi : i ∈ T) (P : R) (Q : I → R) (s : ℕ)
    (hq : Q (e.index i) = 1)
    (hl : ∀ U : Finset I, e.index i ∈ U → Interp A U (U.card-1+s) P Q) :
    Select (C.op B e) T i (T.card-1+s) (B.φ (e.group i) P) := by
  classical
  have hcard (U : Finset N) (g : J) (h : ∀ j ∈ U, e.group j = g) :
      (U.image e.index).card = U.card := card_image_of_injOn (fun j hj k hk =>
        e.inj j k ((h j hj).trans (h k hk).symm))
  apply assemble e.group i _ s _ _ T hi
  · intro U hu h
    obtain ⟨q,hq,he,hz⟩ := lift_select (C.nz (e.group i)) (B.φ (e.group i))
      (hl (U.image e.index) (mem_image_of_mem _ hu)) (mem_image_of_mem _ hu) hq
    rw [hcard U _ h] at he hz
    refine ⟨q,hq,he,?_⟩
    intro j hj hn
    rw [op,h _ hj]
    exact hz _ (mem_image_of_mem _ hj) (fun he => hn (e.inj j i (h j hj) he))
  intro g hg U h
  let W := U.image e.index
  have hw : W.card = U.card := hcard _ _ h
  let p := fun t => (C.r g ^ t)⁻¹ • B.φ g (C.ann W t)
  refine ⟨p,?_,?_,?_,?_⟩
  · intro t
    exact (B.separate _ _ hg.symm _ _).smul_right _
  · intro j hj t
    exact ((B.separate _ _ hj _ _).smul_right _).smul_left _
  · intro j hj
    rw [op,h j hj,← hw]
    unfold p
    rw [shift (C.nz _),C.kill W _ (mem_image_of_mem _ hj),map_zero]
  rw [← hw]
  exact C.good B e W g i hg.symm

end Plan

theorem copies (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (h : ℕ) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module F W) (_ : FiniteDimensional F W),
      finrank F W = finrank F V ^ h ∧
      Nonempty (Copies F (Fin h) (Module.End F V) (Module.End F W)) := by
  induction h with
  | zero =>
    exact ⟨F,inferInstance,inferInstance,inferInstance,by simp,⟨⟨Fin.elim0,fun g => Fin.elim0 g⟩⟩⟩
  | succ h ih =>
    obtain ⟨W,gW,mW,fW,hw,⟨B⟩⟩ := ih
    let L := Module.End.rTensorAlgHom F V W
    let M := Module.End.lTensorAlgHom F W V
    let φ : Fin (h+1) → Module.End F V →ₐ[F] Module.End F (V ⊗[F] W) :=
      Fin.cases L (fun i => M.comp (B.φ i))
    refine ⟨V ⊗[F] W,inferInstance,inferInstance,inferInstance,
      by rw [Module.finrank_tensorProduct,hw,pow_succ'],⟨⟨φ,?_⟩⟩⟩
    have hc (x : Module.End F V) (y : Module.End F W) : Commute (L x) (M y) := by
      show L x * M y = M y * L x
      apply TensorProduct.ext'
      intro a b
      change (x.rTensor W) (y.lTensor V (a ⊗ₜ[F] b)) = y.lTensor V (x.rTensor W (a ⊗ₜ[F] b))
      rw [LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul]
    intro i j hn x y
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (hn rfl)
    · exact hc _ _
    · exact (hc _ _).symm
    exact (B.separate _ _ (fun he => hn (congrArg Fin.succ he)) x y).map M

