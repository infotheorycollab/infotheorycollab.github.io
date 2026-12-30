import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.SignedEncoding
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Lemma 1 (Minority-density rank cleanup): any low-rank Boolean matrix with minority
density at most `1 / (4R)` contains a monochromatic rectangle of relative area at least `1/4`. -/

namespace InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers

open Finset
open scoped BigOperators Matrix

/-- A combinatorial rectangle `A × B` is monochromatic for `M` if `M` is constant on `A × B`. -/
def IsMonochromatic {X Y : Type*} (M : X → Y → Bool) (A : Finset X) (B : Finset Y) : Prop :=
  ∃ c : Bool, ∀ x ∈ A, ∀ y ∈ B, M x y = c

/-- Real matrix associated to a Boolean matrix `M`. -/
def boolMatrix {X Y : Type*} (M : X → Y → Bool) : Matrix X Y ℝ :=
  fun x y => boolEntry (M x y)

lemma rank_allOnes_le_one {X Y : Type*} [Fintype X] [Fintype Y] :
    (Matrix.of (fun (_ : X) (_ : Y) => (1 : ℝ))).rank ≤ 1 := by
  let U : Matrix X Unit ℝ := fun _ _ => 1
  let V : Matrix Unit Y ℝ := fun _ _ => 1
  have h : Matrix.of (fun (_ : X) (_ : Y) => (1 : ℝ)) = U * V := by
    ext x y; rw [Matrix.mul_apply]; simp [U, V]
  rw [h]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using Matrix.rank_le_card_width U)

lemma rank_neg_eq {X Y : Type*} [Fintype X] [Fintype Y] (A : Matrix X Y ℝ) :
    (-A).rank = A.rank := by
  have hrange : LinearMap.range (-A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨-x, by rw [Matrix.mulVec_neg, hx]⟩
    · rintro ⟨x, hx⟩; exact ⟨-x, by rw [Matrix.mulVec_neg, neg_neg, hx]⟩
  exact congrArg (fun S : Submodule ℝ (X → ℝ) => Module.finrank ℝ S) hrange

lemma rank_add_le {X Y : Type*} [Fintype X] [Fintype Y] (A B : Matrix X Y ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro v ⟨x, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  let SA := LinearMap.range A.mulVecLin
  let SB := LinearMap.range B.mulVecLin
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq SA SB
  have hmono : (A + B).rank ≤ Module.finrank ℝ ↥(SA ⊔ SB) := Submodule.finrank_mono hle
  have hA : Module.finrank ℝ ↥SA = A.rank := rfl
  have hB : Module.finrank ℝ ↥SB = B.rank := rfl
  omega

lemma rank_complement_le {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    (boolMatrix (fun x y => !(M x y))).rank ≤ (boolMatrix M).rank + 1 := by
  let J : Matrix X Y ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have hEq : boolMatrix (fun x y => !(M x y)) = J - boolMatrix M := by
    ext x y
    cases h : M x y <;> simp [boolMatrix, boolEntry, J, h]
  rw [hEq, sub_eq_add_neg]
  calc (J + -boolMatrix M).rank
      ≤ J.rank + (-boolMatrix M).rank := rank_add_le J (-boolMatrix M)
    _ = J.rank + (boolMatrix M).rank := by rw [rank_neg_eq]
    _ ≤ 1 + (boolMatrix M).rank := Nat.add_le_add_right rank_allOnes_le_one _
    _ = (boolMatrix M).rank + 1 := add_comm _ _

/-- Core minority-density rank cleanup for a fixed minority value `val : Bool`. -/
private lemma rank_cleanup_of_value {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (r' : ℕ) (hr : (boolMatrix M).rank ≤ r') (val : Bool)
    (hdens : ((Finset.univ.filter fun p : X × Y => M p.1 p.2 = val).card : ℝ) ≤
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (4 * ((r' + 1 : ℕ) : ℝ))) :
    ∃ (A : Finset X) (B : Finset Y), A.Nonempty ∧ B.Nonempty ∧
      (∀ x ∈ A, ∀ y ∈ B, M x y = !val) ∧
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / 4 ≤ (A.card : ℝ) * (B.card : ℝ) := by
  classical
  set R : ℕ := r' + 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos (α := Y)
  -- Indicator matrix E of value `val`
  let E : Matrix X Y ℝ := fun x y => if M x y = val then 1 else 0
  have hE_rank : E.rank ≤ R := by
    cases val
    · have hEq : E = boolMatrix (fun x y => !(M x y)) := by
        ext x y; cases h : M x y <;> simp [E, boolMatrix, boolEntry, h]
      rw [hEq]
      exact (rank_complement_le M).trans (Nat.add_le_add_right hr 1)
    · have hEq : E = boolMatrix M := by
        ext x y; cases h : M x y <;> simp [E, boolMatrix, boolEntry, h]
      rw [hEq]
      exact hr.trans (Nat.le_succ r')
  -- Rows of E with val-count ≤ |Y| / (2R)
  let rowCount (x : X) : ℕ := (Finset.univ.filter fun y : Y => M x y = val).card
  let P0 : Finset X := Finset.univ.filter fun x : X =>
    (rowCount x : ℝ) ≤ (Fintype.card Y : ℝ) / (2 * (R : ℝ))
  -- Prove |P0| > |X| / 2
  have hP0_card : (Fintype.card X : ℝ) / 2 < (P0.card : ℝ) := by
    let bad : Finset X := Finset.univ \ P0
    have hbad_card : P0.card + bad.card = Fintype.card X := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P0)
      simpa [bad, add_comm] using this
    by_cases hk : bad.card = 0
    · have hP0_eq : P0.card = Fintype.card X := by omega
      rw [hP0_eq]; linarith
    · have hk_pos : 0 < bad.card := Nat.pos_of_ne_zero hk
      have hbad_nonempty : bad.Nonempty := Finset.card_pos.mp hk_pos
      have hsum_gt : (bad.card : ℝ) * ((Fintype.card Y : ℝ) / (2 * (R : ℝ))) <
          ∑ x ∈ bad, (rowCount x : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_lt_sum_of_nonempty hbad_nonempty
        intro x hx
        simp only [bad, P0, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
          not_le] at hx
        exact hx
      have hsum_le_tot : ∑ x ∈ bad, (rowCount x : ℝ) ≤
          ((Finset.univ.filter fun p : X × Y => M p.1 p.2 = val).card : ℝ) := by
        have hsub : ∑ x ∈ bad, (rowCount x : ℝ) ≤ ∑ x : X, (rowCount x : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => Nat.cast_nonneg _
        have htot : ∑ x : X, rowCount x =
            (Finset.univ.filter fun p : X × Y => M p.1 p.2 = val).card := by
          simp_rw [rowCount, Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [← Fintype.sum_prod_type']
        have htotR : ∑ x : X, (rowCount x : ℝ) =
            ((Finset.univ.filter fun p : X × Y => M p.1 p.2 = val).card : ℝ) := by
          exact_mod_cast htot
        linarith
      have hstrict : (bad.card : ℝ) * ((Fintype.card Y : ℝ) / (2 * (R : ℝ))) <
          (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (4 * (R : ℝ)) :=
        lt_of_lt_of_le hsum_gt (hsum_le_tot.trans hdens)
      have hbad_lt : (bad.card : ℝ) < (Fintype.card X : ℝ) / 2 := by
        have hfac : 0 < (Fintype.card Y : ℝ) / (2 * (R : ℝ)) := by positivity
        have hrewrite : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (4 * (R : ℝ)) =
            ((Fintype.card X : ℝ) / 2) * ((Fintype.card Y : ℝ) / (2 * (R : ℝ))) := by ring
        rw [hrewrite] at hstrict
        exact lt_of_mul_lt_mul_right hstrict hfac.le
      have hsumR : (P0.card : ℝ) + (bad.card : ℝ) = (Fintype.card X : ℝ) := by
        exact_mod_cast hbad_card
      linarith
  have hP0_nonempty : P0.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.card_empty, Nat.cast_zero] at hP0_card
    linarith
  -- Choose a basis of the row space of E restricted to P0
  let rowSet : Set (Y → ℝ) := (fun x => E x) '' (P0 : Set X)
  let W : Submodule ℝ (Y → ℝ) := Submodule.span ℝ rowSet
  have hW_le : W ≤ LinearMap.range Eᵀ.mulVecLin := by
    rw [Submodule.span_le]
    rintro v ⟨x, _, rfl⟩
    refine ⟨Pi.single x (1 : ℝ), ?_⟩
    ext y
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hW_finrank : Module.finrank ℝ W ≤ R := by
    have h1 : Module.finrank ℝ W ≤ Module.finrank ℝ (LinearMap.range Eᵀ.mulVecLin) :=
      Submodule.finrank_mono hW_le
    have h2 : Module.finrank ℝ (LinearMap.range Eᵀ.mulVecLin) = Eᵀ.rank := rfl
    rw [h2, Matrix.rank_transpose] at h1
    exact h1.trans hE_rank
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent ℝ rowSet
  have hs_fin : s.Finite := (Set.Finite.subset (Finset.finite_toSet P0 |>.image _) hs_sub)
  let sFin : Finset (Y → ℝ) := hs_fin.toFinset
  have hs_card_le : sFin.card ≤ R := by
    have hsubW : ∀ v ∈ s, v ∈ W := fun v hv => Submodule.subset_span (hs_sub hv)
    let f : sFin → W := fun v => ⟨v.1, hsubW v.1 (hs_fin.mem_toFinset.mp v.2)⟩
    have hf_indep : LinearIndependent ℝ f := by
      have hcomp : ((↑) : W → Y → ℝ) ∘ f = (fun v : sFin => (v.1 : Y → ℝ)) := rfl
      have hli : LinearIndependent ℝ (fun v : sFin => (v.1 : Y → ℝ)) := by
        let g : sFin → s := fun v => ⟨v.1, hs_fin.mem_toFinset.mp v.2⟩
        have hg : Function.Injective g := fun a b h => Subtype.ext (congrArg (Subtype.val : s → Y → ℝ) h)
        exact hs_indep.comp g hg
      exact LinearIndependent.of_comp W.subtype hli
    have hle := hf_indep.fintype_card_le_finrank
    simp only [Fintype.card_coe] at hle
    exact hle.trans hW_finrank
  -- Lift each basis vector in sFin to a row index in P0
  have hchoose : ∀ v ∈ sFin, ∃ x ∈ P0, E x = v := by
    intro v hv
    exact hs_sub (hs_fin.mem_toFinset.mp hv)
  let pick (v : Y → ℝ) : X :=
    if hv : v ∈ sFin then (hchoose v hv).choose else hP0_nonempty.choose
  let Brows : Finset X := sFin.image pick
  have hBrows_sub : Brows ⊆ P0 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    simp only [pick, hv, ↓reduceDIte]
    exact (hchoose v hv).choose_spec.1
  have hBrows_card : Brows.card ≤ R := (Finset.card_image_le).trans hs_card_le
  have hs_sub_Brows : s ⊆ (fun x => E x) '' (Brows : Set X) := by
    intro v hv
    have hv' : v ∈ sFin := hs_fin.mem_toFinset.mpr hv
    refine ⟨pick v, Finset.mem_image_of_mem pick hv', ?_⟩
    simp only [pick, hv', ↓reduceDIte]
    exact (hchoose v hv').choose_spec.2
  -- Complement of the union of column supports of Brows
  let hit : Finset Y := Brows.biUnion (fun x => Finset.univ.filter fun y : Y => M x y = val)
  have hhit_card : (hit.card : ℝ) ≤ (Fintype.card Y : ℝ) / 2 := by
    have h1 : hit.card ≤ ∑ x ∈ Brows, rowCount x := Finset.card_biUnion_le
    have h1R : (hit.card : ℝ) ≤ ∑ x ∈ Brows, (rowCount x : ℝ) := by exact_mod_cast h1
    have h2 : ∑ x ∈ Brows, (rowCount x : ℝ) ≤
        (Brows.card : ℝ) * ((Fintype.card Y : ℝ) / (2 * (R : ℝ))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro x hx
      have hxP0 := hBrows_sub hx
      simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and] at hxP0
      exact hxP0
    have h3 : (Brows.card : ℝ) * ((Fintype.card Y : ℝ) / (2 * (R : ℝ))) ≤
        (R : ℝ) * ((Fintype.card Y : ℝ) / (2 * (R : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hBrows_card) (by positivity)
    have h4 : (R : ℝ) * ((Fintype.card Y : ℝ) / (2 * (R : ℝ))) = (Fintype.card Y : ℝ) / 2 := by
      field_simp [hR_pos.ne']
    linarith
  let Q0 : Finset Y := Finset.univ \ hit
  have hQ0_card : (Fintype.card Y : ℝ) / 2 ≤ (Q0.card : ℝ) := by
    have hsum : Q0.card + hit.card = Fintype.card Y := by
      simpa [Q0] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ hit)
    have hsumR : (Q0.card : ℝ) + (hit.card : ℝ) = (Fintype.card Y : ℝ) := by exact_mod_cast hsum
    linarith
  have hQ0_nonempty : Q0.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.card_empty, Nat.cast_zero] at hQ0_card
    linarith
  -- Every row in P0 vanishes on Q0
  have hmono : ∀ x ∈ P0, ∀ y ∈ Q0, M x y = !val := by
    intro x hxP0 y hyQ0
    have hEx_mem : E x ∈ Submodule.span ℝ ((fun r => E r) '' (Brows : Set X)) := by
      have h1 : E x ∈ W := Submodule.subset_span ⟨x, hxP0, rfl⟩
      rw [show W = Submodule.span ℝ s from hs_span.symm] at h1
      exact Submodule.span_mono hs_sub_Brows h1
    -- Evaluation at y is a linear map vanishing on E '' Brows
    let evalY : (Y → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj y
    have hvanish : ∀ v ∈ Submodule.span ℝ ((fun r => E r) '' (Brows : Set X)), evalY v = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ (map_zero evalY)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hv
      rintro _ ⟨r, hrB, rfl⟩
      have hnot : M r y ≠ val := by
        intro heq
        have hy_hit : y ∈ hit :=
          Finset.mem_biUnion.mpr ⟨r, hrB, Finset.mem_filter.mpr ⟨Finset.mem_univ y, heq⟩⟩
        exact (Finset.mem_sdiff.mp hyQ0).2 hy_hit
      simp [evalY, E, hnot]
    have hzero : E x y = 0 := hvanish (E x) hEx_mem
    have hne : M x y ≠ val := by
      intro heq
      simp [E, heq] at hzero
    cases h : M x y <;> cases val <;> simp_all
  refine ⟨P0, Q0, hP0_nonempty, hQ0_nonempty, hmono, ?_⟩
  nlinarith

/-- Lemma 1 (Minority-Density Rank Cleanup): if either the `1`-density or the `0`-density of `M`
is at most `1 / (4 (r' + 1))`, then `M` contains a monochromatic rectangle of relative area `≥ 1/4`. -/
theorem minority_density_rank_cleanup {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (r' : ℕ) (hr : (boolMatrix M).rank ≤ r')
    (hdens :
      ((Finset.univ.filter fun p : X × Y => M p.1 p.2 = true).card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ 1 / (4 * ((r' + 1 : ℕ) : ℝ)) ∨
      ((Finset.univ.filter fun p : X × Y => M p.1 p.2 = false).card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ 1 / (4 * ((r' + 1 : ℕ) : ℝ))) :
    ∃ (A : Finset X) (B : Finset Y), A.Nonempty ∧ B.Nonempty ∧
      IsMonochromatic M A B ∧
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / 4 ≤ (A.card : ℝ) * (B.card : ℝ) := by
  have hXY_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by
    have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
    have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
    positivity
  rcases hdens with h1 | h0
  · have h1' : ((Finset.univ.filter fun p : X × Y => M p.1 p.2 = true).card : ℝ) ≤
        (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (4 * ((r' + 1 : ℕ) : ℝ)) := by
      have := (div_le_iff₀ hXY_pos).mp h1
      linarith [show (1 : ℝ) / (4 * ((r' + 1 : ℕ) : ℝ)) *
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) =
        (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (4 * ((r' + 1 : ℕ) : ℝ)) by ring]
    obtain ⟨A, B, hA, hB, hmono, harea⟩ := rank_cleanup_of_value M r' hr true h1'
    exact ⟨A, B, hA, hB, ⟨false, hmono⟩, harea⟩
  · have h0' : ((Finset.univ.filter fun p : X × Y => M p.1 p.2 = false).card : ℝ) ≤
        (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (4 * ((r' + 1 : ℕ) : ℝ)) := by
      have := (div_le_iff₀ hXY_pos).mp h0
      linarith [show (1 : ℝ) / (4 * ((r' + 1 : ℕ) : ℝ)) *
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) =
        (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) / (4 * ((r' + 1 : ℕ) : ℝ)) by ring]
    obtain ⟨A, B, hA, hB, hmono, harea⟩ := rank_cleanup_of_value M r' hr false h0'
    exact ⟨A, B, hA, hB, ⟨true, hmono⟩, harea⟩

end InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers
