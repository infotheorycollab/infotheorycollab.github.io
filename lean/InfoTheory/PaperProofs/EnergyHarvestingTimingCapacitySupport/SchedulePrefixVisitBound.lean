import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleArrival

/-! Convert a lower bound on short-step potential losses into a bound on
how many slots a schedule visits in a finite prefix. -/

noncomputable section

open Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace Continuation

private theorem sum_steps (f : ℕ → ℝ) (n : ℕ) :
    (∑ l ∈ Finset.range n, (f (l + 1) - f l)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- The positive visited slots up to a cutoff are bounded by the position of
the last schedule vertex before the cutoff. -/
theorem prefix_visit_card_le (S : Continuation 0) {K N : ℕ} (hNext : N < S.s (K + 1)) :
    ((Finset.Icc 1 N).filter (fun t => ∃ l, S.s l = t)).card ≤ K := by
  classical
  have hSubset : ((Finset.Icc 1 N).filter (fun t => ∃ l, S.s l = t)) ⊆
      (Finset.Icc 1 K).image S.s := by
    intro t ht
    obtain ⟨hBounds, l, rfl⟩ := Finset.mem_filter.mp ht
    have hl : 1 ≤ l := by
      by_contra! h
      have h0 : l = 0 := by omega
      have hPos := (Finset.mem_Icc.mp hBounds).1
      rw [h0, S.start_eq] at hPos
      omega
    have hlt : l < K + 1 := S.strictMono.lt_iff_lt.mp ((Finset.mem_Icc.mp hBounds).2.trans_lt hNext)
    exact Finset.mem_image.mpr ⟨l, Finset.mem_Icc.mpr ⟨hl, by omega⟩, rfl⟩
  exact ((Finset.card_le_card hSubset).trans Finset.card_image_le).trans (by rw [Nat.card_Icc]; omega)

/-- If every short step drops the potential by at least `δ - η` and other
steps drop it by at least `-η`, telescope the potential and waiting distances
to bound the number of visited slots before `N`. -/
theorem prefix_visit_bound_of_deletion (S : Continuation 0) (z : ℕ → ℝ) {K N d : ℕ}
    (hK : 1 ≤ K) (hN : S.s K ≤ N) (hd : 0 < d) {δ η span : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hSpan : z (S.s 1) - z (S.s K) ≤ span)
    (hStep : ∀ k : ℕ, k < K - 1 →
      -η ≤ z (S.s (k + 1)) - z (S.s (k + 2)) ∧
      (S.s (k + 1) - S.s k ≤ d → δ - η ≤ z (S.s (k + 1)) - z (S.s (k + 2)))) :
    (K : ℝ) ≤ (span + (N : ℝ) * η) / δ + (N : ℝ) / (d : ℝ) + 1 := by
  let L := K - 1
  let dz (k : ℕ) := z (S.s (k + 1)) - z (S.s (k + 2))
  let dw (k : ℕ) := (S.s (k + 1) : ℝ) - (S.s k : ℝ)
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hOrder (k : ℕ) : S.s k ≤ S.s (k + 1) := S.strictMono.monotone (Nat.le_succ _)
  have hStepCount (k : ℕ) (hk : k ∈ Finset.range L) :
      1 ≤ (dz k + η) / δ + dw k / (d : ℝ) := by
    have h := hStep k (Finset.mem_range.mp hk)
    have hZ0 : 0 ≤ (dz k + η) / δ := div_nonneg (by dsimp [dz]; linarith only [h.1]) hδ.le
    have hW0 : 0 ≤ dw k / (d : ℝ) := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hOrder k))) hd'.le
    by_cases hShort : S.s (k + 1) - S.s k ≤ d
    · have hZ : 1 ≤ (dz k + η) / δ := (le_div_iff₀ hδ).mpr (by
        have hDrop := h.2 hShort
        dsimp only [dz]
        linarith only [hDrop])
      linarith only [hZ, hW0]
    · have hW : 1 ≤ dw k / (d : ℝ) := (le_div_iff₀ hd').mpr (by
        change (1 : ℝ) * (d : ℝ) ≤ (S.s (k + 1) : ℝ) - (S.s k : ℝ)
        rw [one_mul, ← Nat.cast_sub (hOrder k)]
        exact Nat.cast_le.mpr (not_le.mp hShort).le)
      linarith only [hZ0, hW]
  have hCount : (L : ℝ) ≤
      ((∑ k ∈ Finset.range L, dz k) + (L : ℝ) * η) / δ + (∑ k ∈ Finset.range L, dw k) / (d : ℝ) := by
    calc
      (L : ℝ) = ∑ k ∈ Finset.range L, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range L, ((dz k + η) / δ + dw k / (d : ℝ)) := Finset.sum_le_sum hStepCount
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hL : L + 1 = K := by dsimp only [L]; omega
  have hZ : (∑ k ∈ Finset.range L, dz k) ≤ span := by
    have h := sum_steps (fun k => -(z (S.s (k + 1)))) L
    have hEq : (∑ k ∈ Finset.range L, dz k) = z (S.s 1) - z (S.s K) := by
      simpa only [neg_sub_neg, hL, dz, Nat.zero_add] using h
    exact hEq.le.trans hSpan
  have hW : (∑ k ∈ Finset.range L, dw k) ≤ (N : ℝ) := by
    rw [show (∑ k ∈ Finset.range L, dw k) = (↑(S.s L) : ℝ) - (S.s 0 : ℝ) from
      sum_steps (fun k => (S.s k : ℝ)) L, S.start_eq, Nat.cast_zero, sub_zero]
    exact Nat.cast_le.mpr ((S.strictMono.monotone (by omega : L ≤ K)).trans hN)
  have hKle : K ≤ S.s K := S.strictMono.id_le K
  have hLle : (L : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
  have hFinal : (L : ℝ) ≤ (span + (N : ℝ) * η) / δ + (N : ℝ) / (d : ℝ) :=
    hCount.trans (add_le_add (div_le_div_of_nonneg_right
      (add_le_add hZ (mul_le_mul_of_nonneg_right hLle hη)) hδ.le)
      (div_le_div_of_nonneg_right hW hd'.le))
  rw [← hL, Nat.cast_add, Nat.cast_one]
  linarith only [hFinal]

end Continuation

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``Continuation.prefix_visit_card_le, ``Continuation.prefix_visit_bound_of_deletion] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
