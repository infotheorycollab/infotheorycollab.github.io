import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedRate
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarTwoStage

/-! Partition each depth into its Rate-0, Rate-1, and mixed prefixes. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The fraction of pure Rate-1 prefixes at a given split. Applying this to
    the complementary selected set gives the fraction of pure Rate-0 prefixes. -/
noncomputable def purePrefixFraction {s t : ℕ} (p : Word (s + t) → Prop) : ℝ :=
  (Nat.card {w : Word s // goodPrefix p w} : ℝ) / 2 ^ s

/-- The good-prefix mass is the corresponding finite word event. -/
theorem purePrefixFraction_eq_event {s t : ℕ} (p : Word (s + t) → Prop) :
    purePrefixFraction p = wordEventFraction (goodPrefix p) := by
  classical
  unfold purePrefixFraction wordEventFraction
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The normalized size of the full selected code coordinates. -/
noncomputable def selectedWordFraction {m : ℕ} (p : Word m → Prop) : ℝ :=
  (Nat.card {w : Word m // p w} : ℝ) / 2 ^ m

theorem purePrefixFraction_le_rate {s t : ℕ} (p : Word (s + t) → Prop) :
    purePrefixFraction p ≤ selectedWordFraction p := by
  classical
  unfold purePrefixFraction selectedWordFraction
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← truncatedInformation_rate p]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Fintype.card_le_of_injective
    (fun w : {v // truncatedInformation p v} => (⟨w.val, truncatedInformation_subset w.property⟩ : {v // p v}))
    (fun a b eq => Subtype.ext (congrArg (fun v : {w // p w} => v.val) eq))

/-- Every prefix has at least one extension, so the three purity classes
    partition the full set of prefixes. -/
theorem pureMixed_fraction_sum {s t : ℕ} (p : Word (s + t) → Prop) :
    purePrefixFraction p + purePrefixFraction (fun w => ¬p w) +
      (mixedCount p s : ℝ) / 2 ^ s = 1 := by
  classical
  let v₀ : Word t := fun _ => false
  let G (w : Word s) : Prop := goodPrefix p w
  let B (w : Word s) : Prop := goodPrefix (fun w => ¬p w) w
  let M (w : Word s) : Prop := MixedPrefix p (Nat.le_add_right s t) w
  have hPart (w : Word s) : (if G w then (1 : ℝ) else 0) + (if B w then 1 else 0) +
      (if M w then 1 else 0) = 1 := by
    by_cases hg : G w
    · have hb : ¬B w := fun hb => hb v₀ (hg v₀)
      have hm : ¬M w := by
        intro h
        obtain ⟨v,hv⟩ := ((mixedPrefix_suffix w p).mp h).2
        exact hv (hg v)
      simp [hg, hb, hm]
    · by_cases hb : B w
      · have hm : ¬M w := by
          intro h
          obtain ⟨v,hv⟩ := ((mixedPrefix_suffix w p).mp h).1
          exact hb v hv
        simp [hg, hb, hm]
      · have hm : M w := by
          obtain ⟨v₀,hv₀⟩ := Classical.not_forall.mp hg
          obtain ⟨v₁,hv₁⟩ := Classical.not_forall.mp hb
          exact (mixedPrefix_suffix w p).mpr ⟨⟨v₁, Classical.not_not.mp hv₁⟩, ⟨v₀, hv₀⟩⟩
        simp [hg, hb, hm]
  have hSum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Word s))) rfl (fun w _ => hPart w)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_one] at hSum
  have hG (q : Word (s + t) → Prop) :
      (∑ w : Word s, if goodPrefix q w then (1 : ℝ) else 0) = (Nat.card {w : Word s // goodPrefix q w} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones,
      Nat.cast_sum, Finset.sum_filter]
    simp
  simp only [G, B, M, hG] at hSum
  have hM : (∑ w : Word s, if MixedPrefix p (Nat.le_add_right s t) w then (1 : ℝ) else 0) =
      (mixedCount p s : ℝ) := by simp [mixedCount, Nat.le_add_right s t]
  rw [hM] at hSum
  rw [purePrefixFraction, purePrefixFraction, ← add_div, ← add_div, hSum]
  exact div_self (by positivity)

/-- Selected and unselected coordinates exhaust the full word space. -/
theorem selectedWordFraction_complement {m : ℕ} (p : Word m → Prop) :
    selectedWordFraction p + selectedWordFraction (fun w => ¬p w) = 1 := by
  classical
  have hc := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Word m), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] at hc
  rw [selectedWordFraction, selectedWordFraction, ← add_div, ← Nat.cast_add, hc,
    Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

/-- The two pure masses bracket the full selected rate. -/
theorem purePrefixFraction_sandwich_rate {s t : ℕ} (p : Word (s + t) → Prop) :
    purePrefixFraction p ≤ selectedWordFraction p ∧
      selectedWordFraction p ≤ 1 - purePrefixFraction (fun w => ¬p w) := by
  refine ⟨purePrefixFraction_le_rate p,?_⟩
  linarith only [purePrefixFraction_le_rate (fun w => ¬p w), selectedWordFraction_complement p]

/-- The real density used in the asymptotic statement is the remaining
    mass after both classes of pure prefixes. -/
theorem pureMixed_density_sum {s t : ℕ} (p : Word (s + t) → Prop) :
    purePrefixFraction p + purePrefixFraction (fun w => ¬p w) + (mixedDensity p s : ℝ) = 1 := by
  simpa only [mixedDensity, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    using pureMixed_fraction_sum p

/-- The mixed fraction already contains the selected rate except for the
    portion covered by pure Rate-1 prefixes. -/
theorem mixedFraction_ge_rate_sub_pure {s t : ℕ} (p : Word (s + t) → Prop) :
    selectedWordFraction p - purePrefixFraction p ≤ (mixedCount p s : ℝ) / 2 ^ s := by
  linarith only [pureMixed_fraction_sum p, (purePrefixFraction_sandwich_rate p).2]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
