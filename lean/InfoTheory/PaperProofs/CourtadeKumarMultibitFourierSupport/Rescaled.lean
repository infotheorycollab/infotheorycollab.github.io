import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Elementary
import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.CitedInputs

/-!
# The rescaled two-cosine bound (Lemma 7, inequality (rescaled))

For `v > 0`, `α = 4/(v+1)` and `w = α m`,
`E[(|S| - (v+1)/2)₊] ≤ 1/4 - M(v,w)` with
`M(v,w) = (v-3)²/(32(v+1)) + (v+1)/(96π) Δ(w)`, `Δ = 1 + Q - 12 P`.
-/

open scoped BigOperators
open Real InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

/-- `P(w) = ∏ cos(π w_i / 2)`. -/
noncomputable def Pw {n : ℕ} (w : Fin n → ℝ) : ℝ := ∏ i, Real.cos (π * w i / 2)

/-- `Q(w) = ∏ cos(π w_i)`. -/
noncomputable def Qw {n : ℕ} (w : Fin n → ℝ) : ℝ := ∏ i, Real.cos (π * w i)

/-- `Δ(w) = 1 + Q(w) - 12 P(w)`. -/
noncomputable def Δw {n : ℕ} (w : Fin n → ℝ) : ℝ := 1 + Qw w - 12 * Pw w

/-- The scale `α = 4/(v+1)`. -/
noncomputable def αv (v : ℝ) : ℝ := 4 / (v + 1)

/-- `M(v,w) = (v-3)²/(32(v+1)) + (v+1)/(96π) Δ(w)`. -/
noncomputable def Mvw {n : ℕ} (v : ℝ) (w : Fin n → ℝ) : ℝ :=
  (v - 3) ^ 2 / (32 * (v + 1)) + (v + 1) / (96 * π) * Δw w

/-- **Lemma 7, inequality (rescaled).** -/
theorem rescaled_bound (hFH : FangHuangMajorant) {n : ℕ} (m : Fin n → ℝ) {v : ℝ}
    (hv : ∑ i, m i ^ 2 = v) (hv0 : 0 < v) :
    avg (fun x => max (|rsum m x| - (v + 1) / 2) 0) ≤
      1 / 4 - Mvw v (fun i => αv v * m i) := by
  have hα : 0 < αv v := by unfold αv; positivity
  set α := αv v with hα_def
  have hpi := Real.pi_pos
  -- the pointwise majorant at u = α S
  have hpt : ∀ x, max (|rsum m x| - (v + 1) / 2) 0 ≤
      (1 / (8 * α)) * ((α * rsum m x) ^ 2 - 1 + 4 / π * Real.cos ((π * α / 2) * rsum m x) -
        2 / (3 * π) * ((1 + Real.cos (π * α * rsum m x)) / 2)) := by
    intro x
    have h := hFH (α * rsum m x)
    have hc : Real.cos (π * (α * rsum m x) / 2) ^ 2 = (1 + Real.cos (π * α * rsum m x)) / 2 := by
      rw [Real.cos_sq]; ring_nf
    rw [hc, show π * (α * rsum m x) / 2 = (π * α / 2) * rsum m x by ring] at h
    have e : α * |rsum m x| - 2 = α * (|rsum m x| - (v + 1) / 2) := by
      rw [hα_def, αv]; field_simp; ring
    have hmax : max (|α * rsum m x| - 2) 0 = α * max (|rsum m x| - (v + 1) / 2) 0 := by
      rw [abs_mul, abs_of_pos hα, e, mul_max_of_nonneg _ _ hα.le, mul_zero]
    rw [hmax] at h
    have h8 : (0:ℝ) < 8 * α := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀ h8]
    linarith
  refine (avg_mono hpt).trans (le_of_eq ?_)
  -- expectations
  rw [avg_mul_left]
  have e1 : avg (fun x => (α * rsum m x) ^ 2) = α ^ 2 * v := by
    simp_rw [mul_pow, avg_mul_left, avg_rsum_sq, hv]
  have e2 : avg (fun x => Real.cos ((π * α / 2) * rsum m x)) = Pw (fun i => α * m i) := by
    rw [avg_cos_rsum]; unfold Pw
    exact Finset.prod_congr rfl fun i _ => by rw [show π * α / 2 * m i = π * (α * m i) / 2 by ring]
  have e3 : avg (fun x => Real.cos (π * α * rsum m x)) = Qw (fun i => α * m i) := by
    rw [avg_cos_rsum]; unfold Qw
    exact Finset.prod_congr rfl fun i _ => by rw [show π * α * m i = π * (α * m i) by ring]
  have hsplit : avg (fun x => (α * rsum m x) ^ 2 - 1 + 4 / π * Real.cos ((π * α / 2) * rsum m x) -
        2 / (3 * π) * ((1 + Real.cos (π * α * rsum m x)) / 2)) =
      α ^ 2 * v - 1 + 4 / π * Pw (fun i => α * m i) -
        2 / (3 * π) * ((1 + Qw (fun i => α * m i)) / 2) := by
    rw [avg_sub, avg_add, avg_sub, avg_mul_left, avg_mul_left, e1, e2, avg_const]
    have : avg (fun x => (1 + Real.cos (π * α * rsum m x)) / 2) =
        (1 + Qw (fun i => α * m i)) / 2 := by
      simp_rw [div_eq_mul_inv, mul_comm _ (2:ℝ)⁻¹, avg_mul_left, avg_add, avg_const, e3]
    rw [this]
  rw [hsplit]
  unfold Mvw Δw
  generalize Pw (fun i => α * m i) = P
  generalize Qw (fun i => α * m i) = Q
  rw [hα_def, αv]
  field_simp
  ring

/-- Stop-loss plus the rescaled bound: `a (v-1) ≤ 1/4 - M(v, α c(A))`. -/
theorem levelone_via_rescaled (hFH : FangHuangMajorant) {n : ℕ} {A : Finset (Cube n)}
    (hA : A.Nonempty) (hv0 : 0 < ∑ i, centroid A i ^ 2) :
    mass A * (∑ i, centroid A i ^ 2 - 1) ≤
      1 / 4 - Mvw (∑ i, centroid A i ^ 2) (fun i => αv (∑ i, centroid A i ^ 2) * centroid A i) := by
  set v := ∑ i, centroid A i ^ 2 with hv
  have h1 := stoploss hA (t := (v + 1) / 2) (by positivity)
  rw [← hv] at h1
  have h2 := rescaled_bound hFH (centroid A) hv.symm hv0
  have : mass A * (v - (v + 1) / 2) = mass A * (v - 1) / 2 := by ring
  rw [this] at h1
  linarith

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
