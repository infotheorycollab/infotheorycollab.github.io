import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopGeometry

/-! Quantitative allocation for the two-hop long traffic and parity repair. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

/-- The desired diagonal rate lies strictly within the two route envelopes
once the side is large, using their exact first-order constants. -/
theorem twoHop_diagonal_share_between (m H Dlo Dhi ρ : ℝ)
    (hm : 60 ≤ m) (hHlo : m / 4 - 1 ≤ H) (hHhi : H ≤ m / 4 + 1)
    (hlo : Dlo ≤ 1) (hhi : m / 6 - 1 ≤ Dhi)
    (hρlo : 9 / 20 ≤ ρ) (hρhi : 11 / 20 ≥ ρ) :
    Dlo < ρ * H ∧ ρ * H < Dhi := by
  have hH : 0 ≤ H := by linarith
  constructor
  · have hh : (9 / 20 : ℝ) * (m / 4 - 1) ≤ ρ * H :=
      (mul_le_mul_of_nonneg_left hHlo (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hρlo hH)
    linarith
  · have hh : ρ * H ≤ (11 / 20 : ℝ) * (m / 4 + 1) :=
      (mul_le_mul_of_nonneg_right hρhi hH).trans
        (mul_le_mul_of_nonneg_left hHhi (by norm_num))
    linarith

/-- Match a target inside an interval by splitting a route load between the
two extreme choices. -/
theorem twoHop_diagonal_mixture {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * a + θ * c = b := by
  rcases lt_or_eq_of_le (hab.trans hbc) with hlt | he
  · have hp : 0 < c - a := sub_pos.mpr hlt
    refine ⟨(b - a) / (c - a), div_nonneg (sub_nonneg.mpr hab) hp.le, ?_, ?_⟩
    · exact (div_le_one hp).mpr (sub_le_sub_right hbc a)
    · field_simp
      ring
  · have hb : b = a := le_antisymm (hbc.trans_eq he.symm) hab
    exact ⟨0, le_rfl, zero_le_one, by simp [hb]⟩

/-- Reserving a fraction 40/m for a short-hop schedule of total rate at least
1/10 fixes parity with a loss bounded by an absolute multiple of 1/m². -/
theorem twoHop_rate_after_repair (m L q : ℝ) (hm : 50 ≤ m) (hL : m / 2 ≤ L)
    (hq : 0 ≤ q ∧ q ≤ 1) :
    let ε := 40 / m
    let transport := (8 / 5 : ℝ) - 32 / (5 * m)
    let η := (1 - ε) * transport / L
    0 ≤ ε ∧ ε ≤ 1 ∧ 0 ≤ η ∧
    η * q ≤ ε / 10 ∧
    η * (L - q) ≤ (1 - ε) * transport ∧
    8 / (5 * L) - 144 / m ^ 2 ≤ η := by
  dsimp only
  have hm' : 0 < m := by linarith
  have hLp : 0 < L := by linarith
  have hε : 0 ≤ 40 / m := div_nonneg (by norm_num) hm'.le
  have hε₁ : 40 / m ≤ 1 := (div_le_one hm').mpr (by linarith)
  have htrans : (0 : ℝ) ≤ 8 / 5 - 32 / (5 * m) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < 5 * m)]
    linarith
  have hcoef : 0 ≤ (1 - 40 / m) * (8 / 5 - 32 / (5 * m)) :=
    mul_nonneg (sub_nonneg.mpr hε₁) htrans
  have hu : (1 - 40 / m) * (8 / 5 - 32 / (5 * m)) ≤ 8 / 5 := by
    refine (mul_le_of_le_one_left htrans ?_).trans ?_
    · linarith
    · exact sub_le_self _ (by positivity)
  have hrate : (1 - 40 / m) * (8 / 5 - 32 / (5 * m)) / L ≤ (8 / 5) / L :=
    div_le_div_of_nonneg_right hu hLp.le
  refine ⟨hε, hε₁, div_nonneg hcoef hLp.le, ?_, ?_, ?_⟩
  · apply (mul_le_of_le_one_right (div_nonneg hcoef hLp.le) hq.2).trans
    apply hrate.trans
    have hc : (8 / 5 : ℝ) * m ≤ 4 * L := by linarith
    calc
      (8 / 5 : ℝ) / L ≤ 4 / m := (div_le_div_iff₀ hLp hm').mpr (by simpa [mul_comm] using hc)
      _ = (40 / m) / 10 := by ring
  · calc
      _ ≤ ((1 - 40 / m) * (8 / 5 - 32 / (5 * m)) / L) * L :=
        mul_le_mul_of_nonneg_left (sub_le_self L hq.1) (div_nonneg hcoef hLp.le)
      _ = _ := div_mul_cancel₀ _ hLp.ne'
  · have hgap : (8 / 5 : ℝ) - (1 - 40 / m) * (8 / 5 - 32 / (5 * m)) ≤ 72 / m := by
      rw [show (8 / 5 : ℝ) - (1 - 40 / m) * (8 / 5 - 32 / (5 * m)) =
        (352 / 5) / m - 256 / m ^ 2 by field_simp [hm'.ne'] <;> ring]
      exact (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right (by norm_num) hm'.le)
    have hgap' := div_le_div_of_nonneg_right hgap hLp.le
    rw [sub_div] at hgap'
    have hscale : (72 / m : ℝ) / L ≤ 144 / m ^ 2 := by
      apply (div_le_div_iff₀ hLp (by positivity : 0 < m ^ 2)).mpr
      rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hm'.ne']
      linarith
    have hdiff : (8 / 5 : ℝ) / L -
        (1 - 40 / m) * (8 / 5 - 32 / (5 * m)) / L ≤ 144 / m ^ 2 := hgap'.trans hscale
    rw [show (8 : ℝ) / (5 * L) = (8 / 5) / L by ring]
    linarith

open Lean Elab Command in
run_cmd do
  for name in [``twoHop_diagonal_share_between, ``twoHop_diagonal_mixture, ``twoHop_rate_after_repair] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
