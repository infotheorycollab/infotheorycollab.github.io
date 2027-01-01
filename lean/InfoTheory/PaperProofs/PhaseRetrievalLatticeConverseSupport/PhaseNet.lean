module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Round

@[expose] public section

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Chord length on the unit circle is bounded by the corresponding arc length. -/
theorem complex_chord_le_angle (s t : ℝ) :
    ‖Complex.exp (Complex.I * s) - Complex.exp (Complex.I * t)‖ ≤ |s - t| := by
  have h :
      (Complex.exp (Complex.I * (↑(s - t) : ℂ)) - 1) * Complex.exp (Complex.I * t) =
        Complex.exp (Complex.I * s) - Complex.exp (Complex.I * t) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [← h, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t))

/-- A uniform grid of at most `L` unit complex numbers covers the unit circle to
    chord radius `π / L`. -/
theorem exists_uniform_phase_net {L : ℕ} (hL : 0 < L) :
    ∃ s : Finset ℂ, s.card ≤ L ∧ (∀ z ∈ s, ‖z‖ = 1) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∃ w ∈ s, ‖z - w‖ ≤ Real.pi / L := by
  classical
  let Δ : ℝ := 2 * Real.pi / L
  let p (t : ℝ) := Complex.exp (Complex.I * (t : ℂ))
  let grid (i : ℕ) := p ((i : ℝ) * Δ)
  let s := (Finset.range L).image grid
  have hδ : 0 < Δ := by dsimp [Δ]; positivity
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨s, (Finset.card_image_le).trans (by rw [Finset.card_range]), ?_, ?_⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Complex.norm_exp_I_mul_ofReal _
  · intro z hz
    let j : ℤ := round (z.arg / Δ)
    let k : ℤ := j % (L : ℤ)
    have hk₀ : 0 ≤ k := Int.emod_nonneg _ (by exact_mod_cast hL.ne')
    have hk₁ : k < (L : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hL)
    have hkn : k.toNat < L := by omega
    refine ⟨grid k.toNat, Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr hkn, rfl⟩, ?_⟩
    have hk : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk₀
    have hp : p ((j : ℝ) * Δ) = grid k.toNat := by
      have hdiff : (j : ℝ) = (k.toNat : ℝ) + (L : ℝ) * ((j / (L : ℤ) : ℤ) : ℝ) := by
        rw [hk]
        exact_mod_cast (Int.emod_add_mul_ediv j L).symm
      have ha : (L : ℝ) * Δ = 2 * Real.pi := by dsimp [Δ]; field_simp
      have he : Complex.I * (((j : ℝ) * Δ : ℝ) : ℂ) =
          Complex.I * (((k.toNat : ℝ) * Δ : ℝ) : ℂ) + ((j / (L : ℤ) : ℤ) : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [hdiff]
        have ha' : (L : ℂ) * (Δ : ℂ) = 2 * (Real.pi : ℂ) := by exact_mod_cast ha
        push_cast
        linear_combination (Complex.I * ((j / (L : ℤ) : ℤ) : ℂ)) * ha'
      simp only [p, grid, he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hzarg : p z.arg = z := by
      simpa [p, hz, mul_comm] using Complex.norm_mul_exp_arg_mul_I z
    rw [← hp, ← hzarg]
    refine (complex_chord_le_angle _ _).trans ?_
    have hround : |z.arg / Δ - (j : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hbound : |z.arg - (j : ℝ) * Δ| ≤ Δ / 2 := by
      have H : z.arg - (j : ℝ) * Δ = (z.arg / Δ - (j : ℝ)) * Δ := by
        field_simp
      rw [H, abs_mul, abs_of_pos hδ]
      calc
        _ ≤ (1 / 2) * Δ := mul_le_mul_of_nonneg_right hround hδ.le
        _ = _ := by ring
    refine hbound.trans_eq ?_
    dsimp [Δ]
    ring

/-- The explicit phase grid used at distortion level `c` in the complex converse. -/
theorem exists_distortion_phase_net {c : ℝ} (hc : 0 < c) :
    ∃ s : Finset ℂ, s.card ≤ ⌈64 * Real.pi / Real.sqrt c⌉₊ ∧
      (∀ z ∈ s, ‖z‖ = 1) ∧ ∀ z : ℂ, ‖z‖ = 1 → ∃ w ∈ s, ‖z - w‖ ≤ Real.sqrt c / 64 := by
  let L := ⌈64 * Real.pi / Real.sqrt c⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨s, hs, hunit, hnet⟩ := exists_uniform_phase_net hL
  refine ⟨s, hs, hunit, fun z hz => ?_⟩
  obtain ⟨w, hw, hd⟩ := hnet z hz
  refine ⟨w, hw, hd.trans ?_⟩
  have h := Nat.le_ceil (64 * Real.pi / Real.sqrt c)
  change 64 * Real.pi / Real.sqrt c ≤ (L : ℝ) at h
  rw [div_le_iff₀ hLr]
  have h' := (div_le_iff₀ (Real.sqrt_pos.2 hc)).mp h
  nlinarith

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
