import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.Defs

/-! Expurgation of finite AWGN codes, with the decoder restricted measurably. -/

noncomputable section

open Finset MeasureTheory

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory.Known.GaussianChannel

/-- At least half of a finite nonnegative list is bounded by twice its average.
The bound on the number retained uses the ceiling of half the list size. -/
theorem exists_half_indices_le_twice_average {M : ℕ} (f : Fin M → ℝ)
    (hf : ∀ i, 0 ≤ f i) {a : ℝ} (ha : 0 ≤ a)
    (hsum : (∑ i, f i) ≤ (M : ℝ) * a) :
    ∃ (L : ℕ) (e : Fin L ↪ Fin M), (M + 1) / 2 ≤ L ∧ ∀ i, f (e i) ≤ 2 * a := by
  let good := Finset.univ.filter fun i => f i ≤ 2 * a
  let bad := Finset.univ.filter fun i => ¬ f i ≤ 2 * a
  have hcard : good.card + bad.card = M := by
    simpa only [good, bad, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin M => f i ≤ 2 * a))
  have hgood : (M + 1) / 2 ≤ good.card := by
    by_contra! hsmall
    have hb : M ≤ 2 * bad.card := by omega
    have hbNe : bad.Nonempty := Finset.card_pos.mp (by omega)
    have hb' : (M : ℝ) ≤ 2 * (bad.card : ℝ) := by exact_mod_cast hb
    have hstrict : ∑ i ∈ bad, 2 * a < ∑ i ∈ bad, f i :=
      Finset.sum_lt_sum_of_nonempty hbNe fun i hi => lt_of_not_ge (Finset.mem_filter.mp hi).2
    have hsub : ∑ i ∈ bad, f i ≤ ∑ i, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad) (fun i _ _ => hf i)
    rw [Finset.sum_const, nsmul_eq_mul] at hstrict
    nlinarith [mul_le_mul_of_nonneg_right hb' ha]
  let e := good.equivFin.symm
  refine ⟨good.card, ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩, hgood, ?_⟩
  intro i
  exact (Finset.mem_filter.mp (e i).2).2

/-- Deleting messages preserves per-message power and can only reduce each
retained message's error probability. -/
theorem awgn_restrict_code {n M L : ℕ} (hL : 1 ≤ L) (C : AwgnCode n M)
    (e : Fin L ↪ Fin M) :
    ∃ D : AwgnCode n L, D.encoder = C.encoder ∘ e ∧
      ∀ i, awgnErrorProb D 1 i ≤ awgnErrorProb C 1 (e i) := by
  letI : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  let g := Function.invFun e
  let D : AwgnCode n L := ⟨C.encoder ∘ e, g ∘ C.decoder,
    (measurable_of_finite g).comp C.measurable_decoder⟩
  refine ⟨D, rfl, fun i => measure_mono ?_⟩
  intro z hz
  change D.decoder (D.encoder i + z) ≠ i at hz
  change C.decoder (C.encoder (e i) + z) ≠ e i
  intro hc
  apply hz
  change g (C.decoder (C.encoder (e i) + z)) = i
  rw [hc]
  exact Function.leftInverse_invFun e.injective i

/-- An AWGN code retains at least half its messages with each individual
error at most twice the original average. -/
theorem awgn_exists_half_subcode {n M : ℕ} (hM : 1 ≤ M) (C : AwgnCode n M) :
    ∃ (L : ℕ) (e : Fin L ↪ Fin M) (D : AwgnCode n L), (M + 1) / 2 ≤ L ∧
      D.encoder = C.encoder ∘ e ∧
      ∀ i, (awgnErrorProb D 1 i).toReal ≤ 2 * (awgnAvgErrorProb C 1).toReal := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  let f (i : Fin M) := (awgnErrorProb C 1 i).toReal
  have hsum : (∑ i, f i) = (M : ℝ) * (awgnAvgErrorProb C 1).toReal := by
    rw [awgnAvgErrorProb_toReal]
    dsimp [f]
    rw [← mul_assoc, mul_one_div_cancel hM0, one_mul]
  obtain ⟨L, e, hL, hEach⟩ := exists_half_indices_le_twice_average f
    (fun _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg hsum.le
  obtain ⟨D, hD, herr⟩ := awgn_restrict_code (by omega) C e
  refine ⟨L, e, D, hL, hD, fun i => ?_⟩
  exact (ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (awgnErrorProb_le_one C 1 (e i))) (herr i)).trans (hEach i)

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
