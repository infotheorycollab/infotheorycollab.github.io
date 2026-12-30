module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Scales
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Transfer
open Finset Module
variable {F I J R : Type} [Field F] [Ring R] [Algebra F R]


variable {N S : Type} [Ring S] [Algebra F S]

def Select (A : N → R) (T : Finset N) (i : N) (d : ℕ) (P : R) :=
  ∃ p : ℕ → R, (∀ t, Fits P (p t)) ∧ value (A i) d p = 1 ∧
    ∀ j ∈ T, j ≠ i → value (A j) d p = 0

theorem shift {p : ℕ → R} {z : F} (hz : z ≠ 0) (φ : R →ₐ[F] S)
    (X : R) (d : ℕ) :
    value (z • φ X) d (fun t => (z^t)⁻¹ • φ (p t)) = φ (value X d p) := by
  unfold value
  rw [map_sum]
  apply sum_congr rfl
  intro t _
  rw [smul_pow,smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ (pow_ne_zero _ hz),map_mul,map_pow]

theorem lift_select [DecidableEq I] {A : I → R} {T : Finset I} {P : R} {Q : I → R} {i : I}
    {d : ℕ} {z : F} (hz : z ≠ 0) (φ : R →ₐ[F] S) (h : Interp A T d P Q)
    (hi : i ∈ T) (hq : Q i = 1) :
    Select (fun j => z • φ (A j)) T i d (φ P) := by
  let Y := fun j => if j = i then (1 : R) else 0
  have hy (j : I) (_ : j ∈ T) : Fits (Q j) (Y j) := by
    by_cases hj : j = i
    · subst j;simp [Y,Fits,hq]
    simp [Y,Fits,hj]
  obtain ⟨p,hp,he⟩ := h Y hy
  refine ⟨fun t => (z^t)⁻¹ • φ (p t),?_,?_,?_⟩
  · intro t
    apply Fits.smul
    unfold Fits
    rw [← map_mul,hp]
  · rw [shift hz,he _ hi]
    simp [Y]
  intro j hj hn
  rw [shift hz,he _ hj]
  simp [Y,hn]

theorem commute_blend {X : R} {u w : ℕ} {P D : ℕ → R}
    (h : ∀ t, Commute X (P t)) :
    value X (u+w) (blend u w P D) = value X (u+1) P * value X w D := by
  have hc : Commute X (value X (u+1) P) := by
    show X * value X (u+1) P = value X (u+1) P * X
    unfold value
    rw [mul_sum,sum_mul]
    exact sum_congr rfl (fun t _ => ((Commute.refl X).pow_right t).mul_right (h t))
  rw [blend_value]
  unfold value
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc]
  exact congrArg (· * D a) (hc.pow_left a).eq

theorem patch [DecidableEq N] {A : N → R} {T U : Finset N} {i : N} {P : R} {w : ℕ}
    (h : Select A T i w P) (hi : i ∈ T)
    (p : ℕ → R) (hp : ∀ t, Commute P (p t)) (hc : ∀ j ∈ T, ∀ t, Commute (A j) (p t))
    (he : ∀ j ∈ U, value (A j) (U.card+1) p = 0)
    (hu : IsUnit (value (A i) (U.card+1) p)) :
    Select A (U ∪ T) i (U.card+w) P := by
  obtain ⟨q,hq,hi',ht⟩ := h
  let b := blend U.card w p q
  obtain ⟨W,hW⟩ := IsUnit.isUnit_iff_mulLeft_bijective.mp hu |>.surjective 1
  have hb (k : ℕ) : Fits P (b k) := by
    apply Fits.sum
    intro a _
    split
    · unfold Fits
      rw [← mul_assoc,(hp _).eq,mul_assoc,hq]
    exact Fits.zero _
  refine ⟨fun k => b k * W,fun k => (hb k).right _,?_,?_⟩
  · unfold b
    rw [value_rmul,commute_blend (hc i hi),hi',mul_one]
    exact hW
  intro j hj hn
  unfold b
  rw [value_rmul]
  rcases mem_union.mp hj with hj|hj
  · rw [blend_value]
    simp [he j hj]
  rw [commute_blend (hc j hj),ht j hj hn,mul_zero,zero_mul]

theorem assemble [DecidableEq N] [DecidableEq J] {A : N → R} (g : N → J) (i : N)
    (P : R) (s : ℕ)
    (base : ∀ T : Finset N, i ∈ T → (∀ j ∈ T, g j = g i) →
      Select A T i (T.card-1+s) P)
    (kill : ∀ (l : J), l ≠ g i → ∀ U : Finset N, (∀ j ∈ U, g j = l) →
      ∃ p : ℕ → R, (∀ t, Commute P (p t)) ∧
        (∀ j, g j ≠ l → ∀ t, Commute (A j) (p t)) ∧
        (∀ j ∈ U, value (A j) (U.card+1) p = 0) ∧
        IsUnit (value (A i) (U.card+1) p))
    (T : Finset N) (hi : i ∈ T) : Select A T i (T.card-1+s) P := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : ∀ j ∈ T, g j = g i
    · exact base T hi h
    push Not at h
    obtain ⟨j,hj,hne⟩ := h
    let U := T.filter fun k => g k = g j
    let W := T \ U
    have hu : U ⊆ T := filter_subset _ _
    have hw : i ∈ W := mem_sdiff.mpr ⟨hi,fun h => hne (mem_filter.mp h).2.symm⟩
    have hs : W ⊂ T := ⟨sdiff_subset,fun he =>
      (mem_sdiff.mp (he hj)).2 (mem_filter.mpr ⟨hj,rfl⟩)⟩
    obtain ⟨p,hp,hc,he,hunit⟩ := kill (g j) hne U (fun _ hk => (mem_filter.mp hk).2)
    have hq := patch (ih _ hs hw) hw p hp (fun k hk => hc k (fun h =>
      (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨(mem_sdiff.mp hk).1,h⟩))) he hunit
    have hc' : W.card = T.card - U.card := card_sdiff_of_subset hu
    have hpos := card_pos.mpr (show W.Nonempty from ⟨i,hw⟩)
    rw [show U ∪ W = T from union_sdiff_of_subset hu,
      show U.card+(W.card-1+s) = T.card-1+s by omega] at hq
    exact hq

