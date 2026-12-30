import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Cube

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Real MeasureTheory Metric

noncomputable def V (d : ℕ) := volume.real (ball (0 : Source d) 1)
noncomputable def sphereBound (d : ℕ) := V d ^ ((-2:ℝ)/d) / ((d:ℝ)+2)

theorem V_pos (d : ℕ) : 0 < V d :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

/-- Distinct cosets per period, using their half-open representatives. -/
noncomputable def cosets {d N : ℕ} (C : Fin N → Source d) : ℕ :=
  (Set.range (fun i => fun k : Fin d => Int.fract (C i k))).ncard

theorem cosets_le {d N : ℕ} (C : Fin N → Source d) : cosets C ≤ N := by
  unfold cosets
  rw [← Set.image_univ]
  apply le_trans (Set.ncard_image_le Set.finite_univ)
  simp

/-- The linear-excess premise restricted to cubic periods of side t.
The density is the number of distinct residues divided by t^d. -/
def CubicExcess (d : ℕ) (τ : ℝ) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (C : Fin N → Source d) (t : ℝ), 0 < t →
    0 ≤ periodicMean C t - 1 + (cosets C : ℝ)/t^d * (2*V d*τ/(d+2 : ℝ))

theorem optimal_scale {d : ℕ} (hd : 0 < d) {ρ τ : ℝ} (hr : 0 < ρ) (ht : 0 < τ) (D : ℝ)
    (linear : ∀ t : ℝ, 0 < t → 0 ≤ t^2 * D - 1 + ρ/t^d * (2*V d*τ/(d+2 : ℝ))) :
    D / d ≥ ρ ^ ((-2:ℝ)/d) * sphereBound d * τ ^ ((-2:ℝ)/d) := by
  have hv := V_pos d
  have hd' : 0 < (d:ℝ) := by positivity
  let a := ρ * V d * τ
  have ha : 0 < a := by unfold a; positivity
  let t := a ^ ((1:ℝ)/d)
  have hpos : 0 < t := by unfold t; positivity
  have he : t^d = a := by
    unfold t
    rw [← rpow_mul_natCast ha.le, div_mul_cancel₀ _ hd'.ne', rpow_one]
  have h := linear t hpos
  rw [he, show ρ/a*(2*V d*τ/(d+2 : ℝ)) = 2/((d:ℝ)+2) by unfold a; field_simp] at h
  have he' : a ^ ((-2:ℝ)/d) = 1/t^2 := by
    unfold t
    rw [← rpow_mul_natCast ha.le, one_div, ← rpow_neg ha.le]
    congr 1
    push_cast
    ring
  have hbound : ρ ^ ((-2:ℝ)/d) * sphereBound d * τ ^ ((-2:ℝ)/d) =
      (1/t^2) / ((d:ℝ)+2) := by
    rw [← he']
    unfold sphereBound a
    rw [Real.mul_rpow (by positivity) ht.le, Real.mul_rpow hr.le hv.le]
    ring
  rw [hbound]
  field_simp at h ⊢
  linarith

theorem finite_reduction {d N : ℕ} (hd : 0 < d) (hN : 0 < N) {τ : ℝ} (ht : 0 < τ)
    (linear : CubicExcess d τ) :
    sphereBound d * τ ^ ((-2:ℝ)/d) ≤ (N:ℝ) ^ ((2:ℝ)/d) * minimumMSE d N / d := by
  have hv := V_pos d
  have hn : 0 < (N:ℝ) := by positivity
  rw [le_div_iff₀ (by positivity), ← div_le_iff₀' (by positivity)]
  apply le_ciInf
  intro C
  have lower := optimal_scale hd hn ht (distortion (periodicLift C)) (by
    intro t hp
    have h := linear N hN C t hp
    rw [periodicMean_scale C hN t hp] at h
    apply h.trans
    have hcos : (cosets C : ℝ) ≤ N := by exact_mod_cast cosets_le C
    gcongr)
  apply le_trans _ (periodize C hN)
  rw [ge_iff_le, le_div_iff₀ (by positivity), neg_div, rpow_neg hn.le] at lower
  apply le_trans _ lower
  apply le_of_eq
  ring

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
