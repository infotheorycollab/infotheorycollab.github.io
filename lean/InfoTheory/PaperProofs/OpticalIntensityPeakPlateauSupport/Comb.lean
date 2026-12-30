import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Mixture

/-! # The comb bound on capacity under a mean limit

The reference output law has an atom at `0`, a first positive atom at `a`, and then equally spaced
atoms at distance `t = a - 2c` whose weights decay by `exp (-t²/2)`. -/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory Set
open scoped ENNReal

local notation "c" => peakDensity

/-- Total weight of the positive atoms relative to the atom at zero. -/
def combWeight (a : ℝ) : ℝ :=
  Real.exp (1 / Real.pi - a ^ 2 / 2) / (1 - Real.exp (-(a - 2 * c) ^ 2 / 2))

def combAtom (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => a + n * (a - 2 * c)

def combProb (a : ℝ) : ℕ → ℝ
  | 0 => (1 + combWeight a)⁻¹
  | n + 1 => (1 + combWeight a)⁻¹ *
      (Real.exp (1 / Real.pi - a ^ 2 / 2) * Real.exp (-(a - 2 * c) ^ 2 / 2) ^ n)

lemma two_c_sq : 2 * c ^ 2 = 1 / Real.pi := by
  rw [peakDensity_sq]; field_simp

variable {a : ℝ}

lemma comb_ratio_lt (ha : 5 ≤ a) : Real.exp (-(a - 2 * c) ^ 2 / 2) < 1 := by
  have := peakDensity_lt
  rw [Real.exp_lt_one_iff]
  have : 0 < (a - 2 * c) ^ 2 := by apply sq_pos_of_pos; linarith
  linarith

lemma combWeight_pos (ha : 5 ≤ a) : 0 < combWeight a :=
  div_pos (Real.exp_pos _) (sub_pos.mpr (comb_ratio_lt ha))

lemma combProb_pos (ha : 5 ≤ a) (n : ℕ) : 0 < combProb a n := by
  have := combWeight_pos ha
  cases n <;> simp only [combProb] <;> positivity

lemma combProb_hasSum (ha : 5 ≤ a) : HasSum (combProb a) 1 := by
  have hw := combWeight_pos ha
  have h := ((hasSum_geometric_of_lt_one (Real.exp_pos _).le (comb_ratio_lt ha)).mul_left
    (Real.exp (1 / Real.pi - a ^ 2 / 2))).mul_left (1 + combWeight a)⁻¹
  have h2 : HasSum (fun n => combProb a (n + 1)) ((1 + combWeight a)⁻¹ * combWeight a) := by
    simpa only [combProb, combWeight, div_eq_mul_inv] using h
  have h3 := (hasSum_nat_add_iff 1).mp h2
  convert h3 using 1
  simp only [Finset.range_one, Finset.sum_singleton, combProb]
  field_simp
  ring

/-- The divergence to the comb lies below one affine function on the whole half line. -/
theorem divergence_comb_le (ha : 5 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    divergence (mix (combProb a) (combAtom a)) x ≤
      Real.log (1 + combWeight a) + (a / 2 - c) * x := by
  have hq := combProb_pos ha
  have h1 := combProb_hasSum ha
  have hw := combWeight_pos ha
  have hc1 := peakDensity_gt
  have hc2 := peakDensity_lt
  have ha0 : 0 < a := by linarith
  set t := a - 2 * c with ht
  have ht4 : 4.2 ≤ t := by linarith
  have hl0 : Real.log (combProb a 0) = -Real.log (1 + combWeight a) := by
    simp only [combProb, Real.log_inv]
  have hln : ∀ n, Real.log (combProb a (n + 1)) =
      -Real.log (1 + combWeight a) + (2 * c ^ 2 - a ^ 2 / 2) - n * (t ^ 2 / 2) := by
    intro n
    simp only [combProb]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_inv, Real.log_exp, Real.log_pow, Real.log_exp, two_c_sq]
    ring
  rcases le_total x (a + t / 2) with h | h
  · have hb := divergence_mix_le (X := combAtom a) hq h1 0 1 (s := a - 2 * c ^ 2 / a)
      (by rw [hl0, hln 0]; simp only [combAtom]; push_cast; field_simp; ring) x
    rw [hl0] at hb
    simp only [combAtom] at hb
    have hf := comb_first ha hx h
    have e : x - (a - 2 * c ^ 2 / a) = x - a + 2 * c ^ 2 / a := by ring
    rw [e] at hb
    push_cast at hb
    have e2 : a + 0 * (a - 2 * c) - 0 = a := by ring
    rw [e2] at hb
    linarith
  · let k := ⌊(x - a) / t + 1 / 2⌋₊
    have hk0 : 0 ≤ (x - a) / t + 1 / 2 := by
      have : 0 ≤ (x - a) / t := div_nonneg (by linarith) (by linarith)
      linarith
    have hk1 : (k : ℝ) ≤ (x - a) / t + 1 / 2 := Nat.floor_le hk0
    have hk2 : (x - a) / t + 1 / 2 < k + 1 := Nat.lt_floor_add_one _
    have hkpos : 1 ≤ k := by
      refine Nat.le_floor ?_
      have : 1 / 2 ≤ (x - a) / t := by rw [le_div_iff₀ (by linarith)]; linarith
      push_cast; linarith
    obtain ⟨n, hn⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [hn] at hk1 hk2
    push_cast at hk1 hk2
    have htp : 0 < t := by linarith
    have hxa : (x - a) / t * t = x - a := div_mul_cancel₀ _ htp.ne'
    have hv : |x - (a + (n + 1) * t)| ≤ t / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have hin := comb_inner ht4 hv
    have hb := divergence_mix_le (X := combAtom a) hq h1 (n + 1) (n + 2) (s := a + (n + 1) * t)
      (by rw [hln n, hln (n + 1)]; simp only [combAtom]; push_cast; rw [← ht]; ring) x
    rw [hln n] at hb
    simp only [combAtom] at hb
    push_cast at hb
    rw [← ht] at hb
    refine hb.trans (le_of_sub_nonneg ?_)
    have hr : ramp (x - (a + (n + 1) * t)) =
        rampGap (x - (a + (n + 1) * t)) + (x - (a + (n + 1) * t)) / 2 + c := by
      unfold rampGap; ring
    rw [hr]
    have hc : c = (a - t) / 2 := by rw [ht]; ring
    rw [hc]
    nlinarith

/-- **Comb bound.** For every `a ≥ 5` and every mean `m`,
`C(m) ≤ (a/2 - 1/√(2π)) m + ln (1 + exp(1/π - a²/2) / (1 - exp(-(a - 2/√(2π))²/2)))`. -/
theorem capMean_le_comb (ha : 5 ≤ a) (m : ℝ) :
    capMean m ≤ ENNReal.ofReal (Real.log (1 + combWeight a) + (a / 2 - c) * m) := by
  have hc := peakDensity_lt
  exact capacityOn_le_mix (combProb_pos ha) (combProb_hasSum ha) (fun _ h => h)
    (Real.log_nonneg (by linarith [combWeight_pos ha])) (by linarith)
    fun x hx => divergence_comb_le ha hx

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
