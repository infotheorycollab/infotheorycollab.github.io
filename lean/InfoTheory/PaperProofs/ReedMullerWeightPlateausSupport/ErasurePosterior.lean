import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ErasurePatterns

/-! Finite conditional entropy and uncertain coordinates of an erasure pattern. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Set
open scoped BigOperators Classical
open CssStabilizerGvBarriers

private def uncertainBit {n : ℕ} (D : BitSubspace n) (i : Fin n) : Prop :=
  ∃ d : D, d.val i = 1

private theorem finrank_le_uncertain_bits {n : ℕ} (D : BitSubspace n) :
    Module.finrank (ZMod 2) D ≤ ((Finset.univ : Finset (Fin n)).filter (uncertainBit D)).card := by
  classical
  let U := {i : Fin n // uncertainBit D i}
  let L : D →ₗ[ZMod 2] (U → ZMod 2) :=
    { toFun := fun d i => d.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    intro a b h
    apply Subtype.ext
    funext i
    by_cases hi : uncertainBit D i
    · exact congrFun h ⟨i,hi⟩
    have hz (c : D) : c.val i = 0 := by
      by_contra! hne
      have hbit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact hi ⟨c,hbit _ hne⟩
    rw [hz a,hz b]
  have hfin := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Module.finrank_fintype_fun_eq_card,Fintype.card_subtype,U] using hfin

private def splitErasure {n : ℕ} (i : Fin n) :
    (Fin n → Bool) ≃ Bool × (OtherCoord i → Bool) where
  toFun e := (e i, fun j => e j.val)
  invFun a j := if h : j ≠ i then a.2 ⟨j,h⟩ else a.1
  left_inv e := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  right_inv a := by
    refine Prod.ext (by simp) ?_
    funext j
    simp [j.property]

private theorem eraseMass_split {n : ℕ} (i : Fin n) (p : ℝ) (e : Fin n → Bool) :
    erasureMass p e = (if e i then p else 1-p) * erasureMass p (fun j : OtherCoord i => e j.val) := by
  classical
  let w (j : Fin n) := if e j then p else 1-p
  have huniv : (Finset.univ : Finset (OtherCoord i)) =
      (Finset.univ : Finset (Fin n)).subtype (· ≠ i) := by ext j; simp
  have herase : (Finset.univ : Finset (Fin n)).filter (· ≠ i) = Finset.univ.erase i := by
    ext j
    simp
  change (∏ j : Fin n, w j) = w i * ∏ j : OtherCoord i, w j.val
  rw [huniv, Finset.prod_subtype_eq_prod_filter w, herase]
  exact (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm

private theorem uncertainBit_iff_extrinsic {n : ℕ} (C : BitSubspace n) (i : Fin n)
    (e : Fin n → Bool) :
    uncertainBit (erasedSubcode C e) i ↔ e i = true ∧ extrinsicFailure C i (fun j => e j.val) := by
  constructor
  · rintro ⟨c,hc⟩
    have hp : c.val ∈ C ∧ ∀ j, e j = false → c.val j = 0 := c.property
    refine ⟨?_,⟨⟨c.val,hp.1⟩,hc,fun j hj => hp.2 j hj⟩⟩
    cases he : e i
    · have hh := hp.2 i he
      rw [hc] at hh
      exact (one_ne_zero hh).elim
    · rfl
  · rintro ⟨he,⟨c,hc,hh⟩⟩
    refine ⟨⟨c.val, c.property, ?_⟩,hc⟩
    intro j hj
    have hji : j ≠ i := by intro h; subst j; simp [he] at hj
    exact hh ⟨j,hji⟩ hj

private theorem sum_uncertain_bit_erasure {n : ℕ} (C : BitSubspace n) (i : Fin n) (p : ℝ) :
    (∑ e : Fin n → Bool, by
      classical
      exact if uncertainBit (erasedSubcode C e) i then erasureMass p e else 0)
      = p * extrinsicExit C i p := by
  classical
  rw [← (splitErasure i).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  have hterm (b : Bool) (e : OtherCoord i → Bool) :
      (if uncertainBit (erasedSubcode C ((splitErasure i).symm (b,e))) i then
          erasureMass p ((splitErasure i).symm (b,e)) else 0) =
        if b = true ∧ extrinsicFailure C i e then p * erasureMass p e else 0 := by
    have hb : (splitErasure i).symm (b,e) i = b := by simp [splitErasure]
    have he : (fun j : OtherCoord i => (splitErasure i).symm (b,e) j.val) = e := by
      funext j
      simp [splitErasure,j.property]
    rw [uncertainBit_iff_extrinsic, eraseMass_split, hb, he]
    cases b <;> simp
  simp_rw [hterm]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, false_and, ite_false, Finset.sum_const_zero, add_zero,
    eq_self, true_and]
  unfold extrinsicExit
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

theorem conditionalErasureEntropy_le_marginal_sum {n : ℕ}
    (C : BitSubspace n) {p : ℝ} (hp : p ∈ Icc 0 1) :
    conditionalErasureEntropy C p ≤ p * (∑ i : Fin n, extrinsicExit C i p) := by
  classical
  have hinner (e : Fin n → Bool) : erasureMass p e *
      (((Finset.univ : Finset (Fin n)).filter (uncertainBit (erasedSubcode C e))).card : ℝ) =
      ∑ i : Fin n, if uncertainBit (erasedSubcode C e) i then erasureMass p e else 0 := by
    have hcard : (((Finset.univ : Finset (Fin n)).filter (uncertainBit (erasedSubcode C e))).card : ℝ) =
        ∑ _i ∈ (Finset.univ : Finset (Fin n)).filter (uncertainBit (erasedSubcode C e)), (1 : ℝ) := by
      simp
    rw [hcard, Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  unfold conditionalErasureEntropy
  calc
    _ ≤ ∑ e : Fin n → Bool, erasureMass p e *
        (((Finset.univ : Finset (Fin n)).filter (uncertainBit (erasedSubcode C e))).card : ℝ) := by
      exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        (by exact_mod_cast finrank_le_uncertain_bits (erasedSubcode C e)) (erasureMass_nonneg hp e)
    _ = ∑ i : Fin n, p * extrinsicExit C i p := by
      simp_rw [hinner]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => sum_uncertain_bit_erasure C i p
    _ = _ := (Finset.mul_sum _ _ _).symm

open Lean in
run_cmd do
  for ax in ← collectAxioms ``conditionalErasureEntropy_le_marginal_sum do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
