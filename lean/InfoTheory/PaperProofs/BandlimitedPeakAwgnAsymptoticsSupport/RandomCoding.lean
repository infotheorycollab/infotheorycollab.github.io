import Mathlib

/-! # Greedy codes from a pointwise false-alarm bound -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace Y]

/-- Greedy selection. If every output `y` is accepted by at most a fraction `δ` of the inputs, and
inputs reject their own output with average probability at most `p`, then inputs can be chosen one
after another with small own-rejection and small probability of capturing earlier outputs. -/
theorem greedy [Fintype X] [Nonempty X] (Q : X → Measure Y) [∀ x, IsProbabilityMeasure (Q x)]
    (E : X → Set Y) (hE : ∀ x, MeasurableSet (E x)) {δ p : ℝ}
    (hδ : ∀ y, ∑ x, (E x).indicator (fun _ => (1 : ℝ)) y ≤ δ * Fintype.card X)
    (hp : ∑ x, (Q x).real (E x)ᶜ ≤ p * Fintype.card X) (M : ℕ) :
    ∃ c : ℕ → X, ∀ m < M, (Q (c m)).real (E (c m))ᶜ
      + ∑ w ∈ Finset.range m, (Q (c w)).real (E (c m)) ≤ p + m * δ := by
  classical
  induction M with
  | zero => exact ⟨fun _ => Classical.arbitrary X, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ M ih =>
    obtain ⟨c, hc⟩ := ih
    have hfa : ∀ z, ∑ x, (Q z).real (E x) ≤ δ * Fintype.card X := fun z => by
      have h1 : ∀ x, (Q z).real (E x) = ∫ y, (E x).indicator (fun _ => (1 : ℝ)) y ∂(Q z) :=
        fun x => by rw [integral_indicator_const _ (hE x)]; simp
      simp_rw [h1]
      rw [← integral_finsetSum _ fun x _ => (integrable_const _).indicator (hE x)]
      calc _ ≤ ∫ _y, δ * Fintype.card X ∂(Q z) :=
            integral_mono (integrable_finsetSum _ fun x _ => (integrable_const _).indicator (hE x))
              (integrable_const _) hδ
        _ = _ := by simp
    have hsum : ∑ x, ((Q x).real (E x)ᶜ + ∑ w ∈ Finset.range M, (Q (c w)).real (E x))
        ≤ ∑ _x : X, (p + M * δ) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      have h2 : ∑ w ∈ Finset.range M, ∑ x, (Q (c w)).real (E x)
          ≤ ∑ _w ∈ Finset.range M, δ * Fintype.card X := Finset.sum_le_sum fun w _ => hfa _
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.card_univ] at h2 ⊢
      linarith
    obtain ⟨x, -, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
    refine ⟨Function.update c M x, fun m hm => ?_⟩
    have hlt : ∀ w < M, Function.update c M x w = c w := fun w hw =>
      Function.update_of_ne hw.ne _ _
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · rw [hlt m h, Finset.sum_congr rfl fun w hw => by
        rw [hlt w ((Finset.mem_range.1 hw).trans h)]]
      exact hc m h
    · rw [Function.update_self, Finset.sum_congr rfl fun w hw => by
        rw [hlt w (Finset.mem_range.1 hw)]]
      exact hx

/-- Disjoint decision regions define a measurable decoder. -/
lemma exists_decoder {M : ℕ} (hM : 0 < M) (D : Fin M → Set Y) (hD : ∀ w, MeasurableSet (D w))
    (hdis : ∀ w w' y, y ∈ D w → y ∈ D w' → w = w') :
    ∃ dec : Y → Fin M, Measurable dec ∧ ∀ w, ∀ y ∈ D w, dec y = w := by
  classical
  set dec : Y → Fin M := fun y => if h : ∃ w, y ∈ D w then h.choose else ⟨0, hM⟩ with hdec
  have h1 : ∀ w, ∀ y ∈ D w, dec y = w := fun w y hy => by
    have h : ∃ w, y ∈ D w := ⟨w, hy⟩
    simp only [hdec, dif_pos h]
    exact hdis _ _ y h.choose_spec hy
  refine ⟨dec, measurable_to_countable' fun w => ?_, h1⟩
  have h2 : dec ⁻¹' {w} = D w ∪ ((⋃ v, D v)ᶜ ∩ {_y | (⟨0, hM⟩ : Fin M) = w}) := by
    ext y
    constructor
    · intro hy
      by_cases h : ∃ v, y ∈ D v
      · obtain ⟨v, hv⟩ := h
        have : v = w := (h1 v y hv).symm.trans hy
        exact Or.inl (this ▸ hv)
      · refine Or.inr ⟨by simpa using h, ?_⟩
        have h3 : dec y = ⟨0, hM⟩ := by simp only [hdec, dif_neg h]
        exact h3.symm.trans hy
    · rintro (hy | ⟨hy, hw⟩)
      · exact h1 w y hy
      · have h : ¬ ∃ v, y ∈ D v := by simpa using hy
        have h3 : dec y = ⟨0, hM⟩ := by simp only [hdec, dif_neg h]
        exact h3.trans hw
  rw [h2]
  exact (hD w).union ((MeasurableSet.iUnion hD).compl.inter (MeasurableSet.const _))

/-- The greedy code with the "latest accepting codeword" decoder: total error. -/
theorem exists_code [Fintype X] [Nonempty X] (Q : X → Measure Y) [∀ x, IsProbabilityMeasure (Q x)]
    (E : X → Set Y) (hE : ∀ x, MeasurableSet (E x)) {δ p : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ y, ∑ x, (E x).indicator (fun _ => (1 : ℝ)) y ≤ δ * Fintype.card X)
    (hp : ∑ x, (Q x).real (E x)ᶜ ≤ p * Fintype.card X) {M : ℕ} (hM : 0 < M) :
    ∃ (c : Fin M → X) (dec : Y → Fin M), Measurable dec ∧
      ∑ w, (Q (c w)).real {y | dec y ≠ w} ≤ M * (p + M * δ) := by
  classical
  obtain ⟨c, hc⟩ := greedy Q E hE hδ hp M
  set D : Fin M → Set Y := fun w =>
    E (c w) \ ⋃ v ∈ Finset.univ.filter (fun v : Fin M => w < v), E (c v) with hD
  have hDm : ∀ w, MeasurableSet (D w) := fun w =>
    (hE _).diff (Finset.measurableSet_biUnion _ fun v _ => hE _)
  have hnot : ∀ (w v : Fin M) y, y ∈ D w → w < v → y ∉ E (c v) := fun w v y hy hwv hyv =>
    hy.2 (mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ v, hwv⟩)) hyv)
  obtain ⟨dec, hdm, hdec⟩ := exists_decoder hM D hDm fun w w' y hy hy' => by
    rcases lt_trichotomy w w' with h | h | h
    · exact absurd hy'.1 (hnot w w' y hy h)
    · exact h
    · exact absurd hy.1 (hnot w' w y hy' h)
  refine ⟨fun w => c w, dec, hdm, ?_⟩
  have herr : ∀ w : Fin M, (Q (c w)).real {y | dec y ≠ w} ≤ (Q (c w)).real (E (c w))ᶜ
      + ∑ v ∈ Finset.univ.filter (fun v : Fin M => w < v), (Q (c w)).real (E (c v)) := fun w => by
    have h1 : {y | dec y ≠ w} ⊆ (E (c w))ᶜ ∪
        ⋃ v ∈ Finset.univ.filter (fun v : Fin M => w < v), E (c v) := fun y hy => by
      by_contra hcon
      rw [mem_union, not_or, mem_compl_iff, not_not] at hcon
      exact hy (hdec w y ⟨hcon.1, hcon.2⟩)
    exact (measureReal_mono h1).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
  calc ∑ w : Fin M, (Q (c w)).real {y | dec y ≠ w}
      ≤ ∑ w : Fin M, ((Q (c w)).real (E (c w))ᶜ
        + ∑ v ∈ Finset.univ.filter (fun v : Fin M => w < v), (Q (c w)).real (E (c v))) :=
        Finset.sum_le_sum fun w _ => herr w
    _ = ∑ v : Fin M, ((Q (c v)).real (E (c v))ᶜ
        + ∑ w ∈ Finset.range v, (Q (c w)).real (E (c v))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have h2 : Finset.range v = (Finset.range M).filter (fun w => w < (v : ℕ)) := by
          ext w; simp only [Finset.mem_range, Finset.mem_filter]
          exact ⟨fun h => ⟨h.trans v.2, h⟩, fun h => h.2⟩
        rw [h2, Finset.sum_filter,
          ← Fin.sum_univ_eq_sum_range (fun w => if w < (v : ℕ) then (Q (c w)).real (E (c v)) else 0)]
        rfl
    _ ≤ ∑ _v : Fin M, (p + M * δ) := Finset.sum_le_sum fun v _ => (hc v v.2).trans (by
        have : ((v : ℕ) : ℝ) ≤ M := by exact_mod_cast v.2.le
        gcongr)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Expurgation: keep the better half of the messages. -/
lemma expurgate {M : ℕ} (e : Fin M → ℝ) (he : ∀ w, 0 ≤ e w) {q : ℝ} (hq : 0 < q)
    (hsum : ∑ w, e w ≤ M * q) :
    ∃ (M' : ℕ) (f : Fin M' → Fin M), Function.Injective f ∧ (M : ℝ) / 2 ≤ M' ∧
      ∀ w, e (f w) ≤ 2 * q := by
  classical
  set G := Finset.univ.filter fun w => e w ≤ 2 * q with hG
  refine ⟨G.card, fun i => (G.equivFin.symm i : Fin M), fun i j h => ?_, ?_, fun i => ?_⟩
  · exact G.equivFin.symm.injective (Subtype.ext h)
  · set B := Finset.univ.filter fun w => ¬ e w ≤ 2 * q with hB
    have h1 : G.card + B.card = M := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        (fun w => e w ≤ 2 * q)
      simpa [hG, hB] using this
    have h2 : (B.card : ℝ) * (2 * q) ≤ M * q := by
      calc (B.card : ℝ) * (2 * q) = ∑ _w ∈ B, 2 * q := by simp
        _ ≤ ∑ w ∈ B, e w := Finset.sum_le_sum fun w hw => (not_le.1 (Finset.mem_filter.1 hw).2).le
        _ ≤ ∑ w, e w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun w _ _ => he w
        _ ≤ _ := hsum
    have h3 : (G.card : ℝ) + B.card = M := by exact_mod_cast h1
    have h4 : (B.card : ℝ) * 2 ≤ M := by
      have : (B.card : ℝ) * 2 * q ≤ M * q := by linarith
      exact le_of_mul_le_mul_right this hq
    linarith
  · exact (Finset.mem_filter.1 (G.equivFin.symm i).2).2

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
