import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PrefixBlocks
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerIndexed
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReserveFilling

/-! Lifting an annular main-block family to a prescribed exact shell. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc Finset
open scoped BigOperators

private abbrev Word (m : ℕ) := BitVector m → ZMod 2

private abbrev AnnularCode (m r lo hi : ℕ) :=
  {c : reedMullerCode m r // lo < rmWordWeight c.val ∧ rmWordWeight c.val ≤ hi}

private theorem annularCode_card (m r : ℕ) {lo hi : ℕ} (hlo : lo ≤ hi) :
    Nat.card (AnnularCode m r lo hi) =
      rmLowWeightCount m r hi - rmLowWeightCount m r lo := by
  classical
  let Ball := {c : reedMullerCode m r // rmWordWeight c.val ≤ hi}
  let low (c : Ball) := rmWordWeight c.val.val ≤ lo
  let e₁ : {c : Ball // low c} ≃ {c : reedMullerCode m r // rmWordWeight c.val ≤ lo} :=
    { toFun := fun c => ⟨c.val.val,c.property⟩
      invFun := fun c => ⟨⟨c.val,c.property.trans hlo⟩,c.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : {c : Ball // ¬ low c} ≃ AnnularCode m r lo hi :=
    { toFun := fun c => ⟨c.val.val,lt_of_not_ge c.property,c.val.property⟩
      invFun := fun c => ⟨⟨c.val,c.property.2⟩,not_le_of_gt c.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr (Equiv.sumCompl low).symm
  rw [Nat.card_sum, Nat.card_congr e₁, Nat.card_congr e₂] at h
  change rmLowWeightCount m r hi =
    rmLowWeightCount m r lo + Nat.card (AnnularCode m r lo hi) at h
  omega

private theorem prefixConcatenate_apply_append {t m : ℕ}
    (Q : BitVector t → Word m) (a : BitVector t) (y : BitVector m) :
    prefixConcatenate Q (Fin.append a y) = Q a y := by
  change Q (fun i => Fin.append a y (Fin.castAdd m i))
    (fun i => Fin.append a y (Fin.natAdd t i)) = Q a y
  simp only [Fin.append_left, Fin.append_right]

/-- The union of all suffix cubes with a prefix in the finite set `M`. -/
def prefixBlockRegion {t m : ℕ} (M : Finset (BitVector t)) : Set (BitVector (t+m)) :=
  {x | ∃ a ∈ M, ∃ y : BitVector m, x = Fin.append a y}

/-- Independent annular words on the main blocks give a power of the
annular cardinality on an exact shell, once the complementary reserves
can correct every deficit within the stated weight window. -/
theorem annular_prefix_exact_shell_lower {t m r lo hi w : ℕ} (M : Finset (BitVector t))
    (hlo : lo ≤ hi) (hbudget : M.card*hi ≤ w)
    (hreserve : ∀ f ∈ reedMullerCode (t+m) (r+t),
      (∀ x ∉ prefixBlockRegion M, f x = 0) →
      M.card*(lo+1) ≤ rmWordWeight f → rmWordWeight f ≤ M.card*hi →
      ∃ z ∈ reedMullerCode (t+m) (r+t), rmWordWeight z = w-rmWordWeight f ∧
        ∀ x ∈ prefixBlockRegion M, z x = 0) :
    (rmLowWeightCount m r hi - rmLowWeightCount m r lo)^M.card ≤
      weightCount (indexedReedMuller (t+m) (r+t)) w := by
  classical
  let C := reedMullerCode (t+m) (r+t)
  let Fam := M → AnnularCode m r lo hi
  letI : Fintype Fam := Fintype.ofFinite _
  let Q (f : Fam) (a : BitVector t) : Word m :=
    if ha : a ∈ M then (f ⟨a,ha⟩).val.val else 0
  let source (f : Fam) : C :=
    ⟨prefixConcatenate (Q f), prefixConcatenate_mem (Q f) (fun a => by
      unfold Q
      split_ifs with ha
      · exact (f ⟨a,ha⟩).val.property
      · exact Submodule.zero_mem _)⟩
  have hzero : ∀ f x, x ∉ prefixBlockRegion M → (source f).val x = 0 := by
    intro f x hx
    let a : BitVector t := fun i => x (Fin.castAdd m i)
    let y : BitVector m := fun i => x (Fin.natAdd t i)
    have he : Fin.append a y = x := Fin.append_castAdd_natAdd
    have ha : a ∉ M := fun h => hx ⟨a,h,y,he.symm⟩
    change prefixConcatenate (Q f) x = 0
    rw [← he, prefixConcatenate_apply_append]
    simp [Q,ha]
  have hinj : Function.Injective
      (fun f : Fam => fun x : prefixBlockRegion (m := m) M => (source f).val x.val) := by
    intro f g he
    funext a
    apply Subtype.ext
    apply Subtype.ext
    funext y
    have hmem : Fin.append a.val y ∈ prefixBlockRegion M := ⟨a.val,a.property,y,rfl⟩
    have h := congrFun he ⟨Fin.append a.val y,hmem⟩
    change prefixConcatenate (Q f) (Fin.append a.val y) =
      prefixConcatenate (Q g) (Fin.append a.val y) at h
    simpa only [prefixConcatenate_apply_append,Q,a.property,dite_eq_left] using h
  have hcard (u : ℕ) : (∑ a : BitVector t, if a ∈ M then u else 0) = M.card * u := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const]
    simp only [Nat.nsmul_eq_mul]
  have hweight (f : Fam) : M.card*(lo+1) ≤ rmWordWeight (source f).val ∧
      rmWordWeight (source f).val ≤ M.card*hi := by
    change _ ≤ rmWordWeight (prefixConcatenate (Q f)) ∧
      rmWordWeight (prefixConcatenate (Q f)) ≤ _
    rw [prefixConcatenate_weight, ← hcard (lo+1), ← hcard hi]
    constructor <;> apply Finset.sum_le_sum <;> intro a _
    · by_cases ha : a ∈ M
      · simpa only [Q,ha,dite_eq_left,ite_eq_left] using Nat.succ_le_of_lt (f ⟨a,ha⟩).property.1
      · simp [ha]
    · by_cases ha : a ∈ M
      · simpa only [Q,ha,dite_eq_left,ite_eq_left] using (f ⟨a,ha⟩).property.2
      · simp [Q,ha,rmWordWeight]
  have h := card_le_exact_shell_of_reserved_corrections C (prefixBlockRegion M) source hinj hzero
    (fun f => (hweight f).2.trans hbudget)
    (fun f => hreserve (source f).val (source f).property (hzero f) (hweight f).1 (hweight f).2)
  have hn : Nat.card Fam ≤ Nat.card {c : C // rmWordWeight c.val = w} := by
    simpa only [Nat.card_eq_fintype_card] using h
  change Nat.card (M → AnnularCode m r lo hi) ≤ _ at hn
  rw [Nat.card_fun, annularCode_card m r hlo, Nat.card_eq_fintype_card (α := ↥M),
    Fintype.card_coe] at hn
  simpa only [indexedReedMuller_weightCount] using hn

open Lean in
run_cmd do
  for ax in ← collectAxioms ``annular_prefix_exact_shell_lower do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
