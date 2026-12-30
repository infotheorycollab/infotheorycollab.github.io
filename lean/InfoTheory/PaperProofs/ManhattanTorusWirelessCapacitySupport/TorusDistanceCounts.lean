import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopGeometry

/-! Exact tail counts for the wrapped distances used in two-hop routing. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

def wrappedAxisLength {m : ℕ} (x : ZMod m) : ℕ := min x.val (m - x.val)

theorem wrappedAxisLength_le {m : ℕ} (x : ZMod m) : wrappedAxisLength x ≤ m / 2 := by
  unfold wrappedAxisLength
  omega

private def wrappedAxisTailEquiv (m n : ℕ) [NeZero m] (hn : 1 ≤ n) :
    Fin (m + 1 - 2 * n) ≃ {x : ZMod m // n ≤ wrappedAxisLength x} where
  toFun i := by
    have hlt : n + i.val < m := by omega
    exact ⟨(n + i.val : ℕ), by
      unfold wrappedAxisLength
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      omega⟩
  invFun u := ⟨u.1.val - n, by have h := u.2; unfold wrappedAxisLength at h; omega⟩
  left_inv i := by
    apply Fin.ext
    show ((n + i.val : ℕ) : ZMod m).val - n = i.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  right_inv u := by
    apply Subtype.ext
    show ((n + (u.1.val - n) : ℕ) : ZMod m) = u.1
    have h := min_le_left u.1.val (m - u.1.val)
    have hval : n ≤ u.1.val := u.2.trans h
    rw [show n + (u.1.val - n) = u.1.val by omega, ZMod.natCast_zmod_val]

theorem wrappedAxisTail_card (m n : ℕ) [NeZero m] (hn : 1 ≤ n) :
    Fintype.card {x : ZMod m // n ≤ wrappedAxisLength x} = m + 1 - 2 * n := by
  rw [← Fintype.card_congr (wrappedAxisTailEquiv m n hn), Fintype.card_fin]

theorem wrappedMinTail_card (m n : ℕ) [NeZero m] (hn : 1 ≤ n) :
    Fintype.card {u : ZMod m × ZMod m // n ≤ min (wrappedAxisLength u.1) (wrappedAxisLength u.2)} =
      (m + 1 - 2 * n) ^ 2 := by
  let e : {u : ZMod m × ZMod m // n ≤ min (wrappedAxisLength u.1) (wrappedAxisLength u.2)} ≃
      {x : ZMod m // n ≤ wrappedAxisLength x} × {y : ZMod m // n ≤ wrappedAxisLength y} :=
    { toFun := fun u => (⟨u.1.1, (le_min_iff.mp u.2).1⟩, ⟨u.1.2, (le_min_iff.mp u.2).2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), le_min p.1.2 p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, wrappedAxisTail_card m n hn, pow_two]

private theorem sum_eq_tail_count {A : Type*} [Fintype A] (f : A → ℕ) (k : ℕ)
    (hk : ∀ a, f a ≤ k) :
    (∑ a, f a) = ∑ n ∈ Finset.Icc 1 k, Fintype.card {a // n ≤ f a} := by
  classical
  calc
    (∑ a, f a) = ∑ a, ∑ n ∈ Finset.Icc 1 k, if n ≤ f a then 1 else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter]
      rw [show (Finset.Icc 1 k).filter (fun n => n ≤ f a) = Finset.Icc 1 (f a) by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, h.2.trans (hk a)⟩, h.2⟩]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [Fintype.card_subtype]

theorem wrappedAxisLength_sum_eq_tail (m : ℕ) [NeZero m] :
    (∑ x : ZMod m, wrappedAxisLength x) = ∑ n ∈ Finset.Icc 1 (m / 2), (m + 1 - 2 * n) := by
  rw [sum_eq_tail_count wrappedAxisLength (m / 2) wrappedAxisLength_le]
  exact Finset.sum_congr rfl fun n hn => wrappedAxisTail_card m n (Finset.mem_Icc.mp hn).1

theorem wrappedMinLength_sum_eq_tail (m : ℕ) [NeZero m] :
    (∑ u : ZMod m × ZMod m, min (wrappedAxisLength u.1) (wrappedAxisLength u.2)) =
      ∑ n ∈ Finset.Icc 1 (m / 2), (m + 1 - 2 * n) ^ 2 := by
  let f : ZMod m × ZMod m → ℕ := fun u => min (wrappedAxisLength u.1) (wrappedAxisLength u.2)
  change (∑ u, f u) = _
  have hf (u : ZMod m × ZMod m) : f u ≤ m / 2 :=
    (min_le_left (wrappedAxisLength u.1) (wrappedAxisLength u.2)).trans (wrappedAxisLength_le u.1)
  rw [sum_eq_tail_count f (m / 2) hf]
  exact Finset.sum_congr rfl fun n hn => wrappedMinTail_card m n (Finset.mem_Icc.mp hn).1

open Lean Elab Command in
run_cmd do
  for name in [``wrappedAxisTail_card, ``wrappedMinTail_card, ``wrappedAxisLength_sum_eq_tail,
      ``wrappedMinLength_sum_eq_tail] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
