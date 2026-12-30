import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingAsymptotics

/-! Exact scalar switching intervals and the comparison used with a dominating set. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

private theorem fadingAdjacentCompare {p a b : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (k : ℕ) :
    (a * p * (1 - p) ^ k ≤ b * p * (1 - p) ^ (k + 1) ↔ a ≤ b * (1 - p)) ∧
    (b * p * (1 - p) ^ (k + 1) ≤ a * p * (1 - p) ^ k ↔ b * (1 - p) ≤ a) := by
  have hn : 0 < p * (1 - p) ^ k := mul_pos hp₀ (pow_pos (by linarith) _)
  have ha : a * p * (1 - p) ^ k = a * (p * (1 - p) ^ k) := by ring
  have hb : b * p * (1 - p) ^ (k + 1) = (b * (1 - p)) * (p * (1 - p) ^ k) := by
    rw [pow_succ]
    ring
  rw [ha, hb]
  exact ⟨mul_le_mul_iff_of_pos_right hn, mul_le_mul_iff_of_pos_right hn⟩

/-- Each MPR order maximizes the envelope exactly on its indicated interval.
Adjacent orders both maximize at their switching point. -/
theorem fadingNoLsiEnvelope_maximizer_intervals {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (fadingNoLsiEnvelope p = (4 / 5) * p * (1 - p) ^ 3 ↔ p ≤ 1 / 16) ∧
    (fadingNoLsiEnvelope p = (3 / 4) * p * (1 - p) ^ 2 ↔ 1 / 16 ≤ p ∧ p ≤ 1 / 9) ∧
    (fadingNoLsiEnvelope p = (2 / 3) * p * (1 - p) ↔ 1 / 9 ≤ p ∧ p ≤ 1 / 4) ∧
    (fadingNoLsiEnvelope p = (1 / 2) * p ↔ 1 / 4 ≤ p) := by
  let a := (1 / 2 : ℝ) * p
  let b := (2 / 3 : ℝ) * p * (1 - p)
  let c := (3 / 4 : ℝ) * p * (1 - p) ^ 2
  let d := (4 / 5 : ℝ) * p * (1 - p) ^ 3
  let E := max (max a b) (max c d)
  have hab : a ≤ b ↔ p ≤ 1 / 4 := by
    simpa only [a, b, zero_add, pow_zero, mul_one, pow_one] using
      ((fadingAdjacentCompare (a := 1 / 2) (b := 2 / 3) hp₀ hp₁ 0).1.trans
        (show (1 / 2 : ℝ) ≤ (2 / 3) * (1 - p) ↔ p ≤ 1 / 4 by
          constructor <;> intro h <;> linarith))
  have hba : b ≤ a ↔ 1 / 4 ≤ p := by
    simpa only [a, b, zero_add, pow_zero, mul_one, pow_one] using
      ((fadingAdjacentCompare (a := 1 / 2) (b := 2 / 3) hp₀ hp₁ 0).2.trans
        (show (2 / 3 : ℝ) * (1 - p) ≤ 1 / 2 ↔ 1 / 4 ≤ p by
          constructor <;> intro h <;> linarith))
  have hbc : b ≤ c ↔ p ≤ 1 / 9 := by
    simpa only [b, c, pow_one] using
      ((fadingAdjacentCompare (a := 2 / 3) (b := 3 / 4) hp₀ hp₁ 1).1.trans
        (by constructor <;> intro h <;> linarith))
  have hcb : c ≤ b ↔ 1 / 9 ≤ p := by
    simpa only [b, c, pow_one] using
      ((fadingAdjacentCompare (a := 2 / 3) (b := 3 / 4) hp₀ hp₁ 1).2.trans
        (by constructor <;> intro h <;> linarith))
  have hcd : c ≤ d ↔ p ≤ 1 / 16 :=
    (fadingAdjacentCompare (a := 3 / 4) (b := 4 / 5) hp₀ hp₁ 2).1.trans
      (by constructor <;> intro h <;> linarith)
  have hdc : d ≤ c ↔ 1 / 16 ≤ p :=
    (fadingAdjacentCompare (a := 3 / 4) (b := 4 / 5) hp₀ hp₁ 2).2.trans
      (by constructor <;> intro h <;> linarith)
  have ha : a ≤ E := (le_max_left _ _).trans (le_max_left _ _)
  have hb : b ≤ E := (le_max_right _ _).trans (le_max_left _ _)
  have hc : c ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have hd : d ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  change (E = d ↔ _) ∧ (E = c ↔ _) ∧ (E = b ↔ _) ∧ (E = a ↔ _)
  refine ⟨⟨fun h => hcd.mp (h ▸ hc), ?_⟩, ⟨fun h => ⟨hdc.mp (h ▸ hd), hbc.mp (h ▸ hb)⟩, ?_⟩,
    ⟨fun h => ⟨hcb.mp (h ▸ hc), hab.mp (h ▸ ha)⟩, ?_⟩, ⟨fun h => hba.mp (h ▸ hb), ?_⟩⟩
  · intro hp
    have h₁ := hab.mpr (by linarith)
    have h₂ := hbc.mpr (by linarith)
    have h₃ := hcd.mpr hp
    exact le_antisymm (max_le (max_le (h₁.trans (h₂.trans h₃)) (h₂.trans h₃)) (max_le h₃ le_rfl)) hd
  · rintro ⟨hpₗ, hpᵤ⟩
    have h₁ := hab.mpr (by linarith)
    have h₂ := hbc.mpr hpᵤ
    exact le_antisymm (max_le (max_le (h₁.trans h₂) h₂) (max_le le_rfl (hdc.mpr hpₗ))) hc
  · rintro ⟨hpₗ, hpᵤ⟩
    have h₂ := hcb.mpr hpₗ
    have h₃ := hdc.mpr (by linarith)
    exact le_antisymm (max_le (max_le (hab.mpr hpᵤ) le_rfl) (max_le h₂ (h₃.trans h₂))) hb
  · intro hp
    have h₁ := hba.mpr hp
    have h₂ := hcb.mpr (by linarith)
    have h₃ := hdc.mpr (by linarith)
    exact le_antisymm (max_le (max_le le_rfl h₁) (max_le (h₂.trans h₁) (h₃.trans (h₂.trans h₁)))) ha

/-- The exact positive lower comparison at `p = 1/16`. -/
theorem fadingRatio_at_sixteenth :
    fadingLeafSquareBound (1 / 16) / fadingNoLsiEnvelope (1 / 16) > 2567357 / 1000000 := by
  rw [fadingNoLsiEnvelope_small (by norm_num) le_rfl]
  norm_num [fadingLeafSquareBound, fadingLeafProbability]

/-- The cited open-grid domination cardinal bound makes the small-fading
limiting gain strictly smaller than the value attained at `p = 1/16`. -/
theorem fadingDomination_ratio_lt {m k : ℕ} (hm : 34 ≤ m)
    (hk : k ≤ (m + 2) ^ 2 / 5 - 4) :
    0 < 1 - (k : ℝ) / (m : ℝ) ^ 2 ∧
      2 / (1 - (k : ℝ) / (m : ℝ) ^ 2) < (2567357 : ℝ) / 1000000 := by
  let C : ℝ := 2567357 / 1000000
  have hC : 0 < C := by norm_num [C]
  have hmul : 4 * 5 ≤ (m + 2) ^ 2 := by nlinarith
  have hd : 4 ≤ (m + 2) ^ 2 / 5 := (Nat.le_div_iff_mul_le (by decide)).2 hmul
  have hcast : (k : ℝ) ≤ ((m : ℝ) + 2) ^ 2 / 5 - 4 := by
    have hh : (k : ℝ) ≤ (((m + 2) ^ 2 / 5 - 4 : ℕ) : ℝ) := by exact_mod_cast hk
    rw [Nat.cast_sub hd] at hh
    have hdiv := Nat.cast_div_le (α := ℝ) (m := (m + 2) ^ 2) (n := 5)
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] at hdiv
    exact hh.trans (sub_le_sub_right hdiv _)
  have hm34 : (34 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hpoly : ((m : ℝ) + 2) ^ 2 / 5 - 4 < (1 - 2 / C) * (m : ℝ) ^ 2 := by
    norm_num [C]
    nlinarith only [hm34, sq_nonneg ((m : ℝ) - 34)]
  have hk' := (div_lt_iff₀ (sq_pos_of_pos hmpos)).2 (hcast.trans_lt hpoly)
  have hpos : 2 / C < 1 - (k : ℝ) / (m : ℝ) ^ 2 := by linarith only [hk']
  have hh : 0 < 1 - (k : ℝ) / (m : ℝ) ^ 2 := (div_pos (by norm_num) hC).trans hpos
  refine ⟨hh, (div_lt_iff₀ hh).2 ?_⟩
  simpa only [C, mul_comm] using (div_lt_iff₀ hC).1 hpos

open Lean Elab Command in
run_cmd do
  for n in [``fadingNoLsiEnvelope_maximizer_intervals, ``fadingRatio_at_sixteenth, ``fadingDomination_ratio_lt] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
