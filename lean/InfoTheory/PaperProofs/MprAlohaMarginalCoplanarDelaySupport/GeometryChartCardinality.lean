import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartCoordinates
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryAndDimension

/-! The actual chart coordinates have the claimed stratum and ambient cardinalities. -/

open Finset Fintype
open scoped BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

variable {N r : ℕ} {blk : Fin N → Fin r}

private def activeSetsEquiv (m : Fin r) : ChartActiveSet m ≃ Finset {a : Fin r // a ≠ m} where
  toFun B := B.val.subtype (· ≠ m)
  invFun B := ⟨insert m (B.map ⟨Subtype.val,Subtype.val_injective⟩), mem_insert_self _ _⟩
  left_inv B := by
    apply Subtype.ext
    ext x
    by_cases h : x = m
    · subst x; simp [B.property]
    · simp [h, Finset.mem_map, Finset.mem_subtype]
  right_inv B := by
    ext x
    simp [x.property, Finset.mem_subtype]

theorem chartActiveSet_card (m : Fin r) : Fintype.card (ChartActiveSet m) = 2^(r-1) := by
  rw [Fintype.card_congr (activeSetsEquiv m), Fintype.card_finset,
    Fintype.card_subtype_compl (· = m), Fintype.card_subtype_eq, Fintype.card_fin]

abbrev ChartFiber (blk : Fin N → Fin r) (m : Fin r) := {i : Fin N // blk i = m}

abbrev chartFiberSize (blk : Fin N → Fin r) (m : Fin r) : ℕ := Fintype.card (ChartFiber blk m)

private def localSubsetEquiv (m : Fin r) :
    ChartBlockSubset blk m ≃ {T : Finset (ChartFiber blk m) // T.Nonempty} where
  toFun T := ⟨T.val.subtype (fun i => blk i = m), by
    obtain ⟨i,hi⟩ := T.property.1
    exact ⟨⟨i,T.property.2 i hi⟩, Finset.mem_subtype.mpr hi⟩⟩
  invFun T := ⟨T.val.map ⟨Subtype.val,Subtype.val_injective⟩, T.property.map, by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property⟩
  left_inv T := by
    apply Subtype.ext
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_subtype.mp hj
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i,T.property.2 i hi⟩,Finset.mem_subtype.mpr hi,rfl⟩
  right_inv T := by
    apply Subtype.ext
    ext i
    simp [Finset.mem_subtype]

private def nonemptyFinsetsEquiv {α : Type*} [Fintype α] :
    {T : Finset α // T.Nonempty} ≃
      (univ : Finset (Fin (Fintype.card α))).powerset.erase ∅ :=
  let e := Fintype.equivFin α
  { toFun := fun T => ⟨T.val.map e.toEmbedding, mem_erase.mpr
      ⟨(T.property.map (f := e.toEmbedding)).ne_empty, mem_powerset.mpr (subset_univ _)⟩⟩
    invFun := fun T => ⟨T.val.map e.symm.toEmbedding,
      (nonempty_iff_ne_empty.mpr (ne_of_mem_erase T.property)).map⟩
    left_inv := fun T => Subtype.ext (by ext x; simp)
    right_inv := fun T => Subtype.ext (by ext x; simp) }

private theorem localSubsetEquiv_card (m : Fin r) (T : ChartBlockSubset blk m) :
    ((localSubsetEquiv (blk := blk) m T).val).card = T.val.card := by
  change (T.val.subtype (fun i => blk i = m)).card = _
  rw [Finset.card_subtype, Finset.filter_true_of_mem (fun i hi => T.property.2 i hi)]

private theorem chartFreeUser_card {m : Fin r} (T : ChartBlockSubset blk m) :
    Fintype.card (ChartFreeUser T) = T.val.card-1 := by
  rw [Fintype.card_coe, card_erase_of_mem (min'_mem T.val T.property.1)]

private theorem chartLocalWeights_count (m : Fin r) (hm : 0 < chartFiberSize blk m) :
    (∑ T : ChartBlockSubset blk m, (Fintype.card (ChartFreeUser T) : ℤ)) =
      ((chartFiberSize blk m : ℤ)-2)*2^(chartFiberSize blk m-1)+1 := by
  let U := (univ : Finset (Fin (chartFiberSize blk m))).powerset.erase ∅
  let e : ChartBlockSubset blk m ≃ U :=
    (localSubsetEquiv (blk := blk) m).trans (@nonemptyFinsetsEquiv (ChartFiber blk m) _)
  let g : U → ℤ := fun T => (T.val.card : ℤ) - 1
  have he (T : ChartBlockSubset blk m) : (e T).val.card = T.val.card := by
    change (Finset.map _ _).card = _
    rw [card_map, localSubsetEquiv_card]
  have hnat (T : ChartBlockSubset blk m) : 1 ≤ T.val.card := one_le_card.mpr T.property.1
  simp_rw [chartFreeUser_card, Nat.cast_sub (hnat _), Nat.cast_one, ← he]
  change (∑ T : ChartBlockSubset blk m, g (e T)) = _
  exact (e.sum_comp g).trans
    ((Finset.sum_coe_sort U (fun T : Finset (Fin (chartFiberSize blk m)) => (T.card : ℤ) - 1)).trans
      (sum_card_sub_one_powersetZ (chartFiberSize blk m) hm))

theorem chartParameterIndex_card (hblk : Function.Surjective blk) :
    (Fintype.card (ChartParameterIndex blk) : ℤ) = dMonZ (chartFiberSize blk) := by
  have hsize (m : Fin r) : 0 < chartFiberSize blk m := by
    obtain ⟨i,hi⟩ := hblk m
    exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
  have htot : ∑ m, chartFiberSize blk m = N := by
    change (∑ m, Fintype.card (ChartFiber blk m)) = N
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv blk), Fintype.card_fin]
  let e : {p : Fin r × Fin r // p.1 ≠ p.2} ≃ Σ m : Fin r, {n : Fin r // n ≠ m} :=
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property.symm⟩
      invFun := fun p => ⟨(p.1,p.2.val),p.2.property.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hoff : Fintype.card {p : Fin r × Fin r // p.1 ≠ p.2} = r*(r-1) := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp [Fintype.card_subtype_compl (· = _)]
  have hsplit : (Fintype.card (ChartSplitCoordinate blk) : ℤ) =
      (2 : ℤ)^(r-1) * ∑ m, (((chartFiberSize blk m : ℤ)-2)*2^(chartFiberSize blk m-1)+1) := by
    simp only [ChartSplitCoordinate, Fintype.card_sigma, Fintype.card_prod, chartActiveSet_card,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    simp_rw [chartLocalWeights_count _ (hsize _)]
  change (Fintype.card (Fin N ⊕ ({p : Fin r × Fin r // p.1 ≠ p.2} ⊕ ChartSplitCoordinate blk)) : ℤ) = _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Nat.cast_add,
    Nat.cast_add, hoff, hsplit]
  unfold dMonZ
  rw [← Nat.cast_sum, htot]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
    ring

theorem marginalCoord_card (N : ℕ) :
    Fintype.card (MarginalCoord N) = N*2^(N-1) := by
  let e : MarginalCoord N ≃ Σ m : Fin N, ChartActiveSet m :=
    { toFun := fun p => ⟨p.val.2,p.val.1,p.property⟩
      invFun := fun p => ⟨(p.2.val,p.1),p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [chartActiveSet_card]

open Lean Elab Command in
run_cmd do
  for n in [``chartActiveSet_card, ``chartParameterIndex_card, ``marginalCoord_card] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
