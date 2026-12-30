import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.TruncCone

/-! The comparison principle behind Lemma 2, Lemma 3(2) and Theorem 1.

A density whose `m`-th root is concave on its support `[0, H]` is compared with a density whose `m`-th
root is convex and nonnegative on `[0, B]` (`H ≤ B`). Their difference has an order-connected
positivity set, so equal mass and equal mean force the second moment of the first density to be at
most that of the second. -/

open Set MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

noncomputable section

theorem affine_concaveOn {s : Set ℝ} (hs : Convex ℝ s) (α β : ℝ) :
    ConcaveOn ℝ s (fun t => α + β * t) :=
  ⟨hs, fun x _ y _ a b _ _ hab => by
    simp only [smul_eq_mul]
    have : a * (α + β * x) + b * (α + β * y) = (a + b) * α + β * (a * x + b * y) := by ring
    rw [this, hab, one_mul]⟩

theorem affine_convexOn {s : Set ℝ} (hs : Convex ℝ s) (α β : ℝ) :
    ConvexOn ℝ s (fun t => α + β * t) :=
  ⟨hs, fun x _ y _ a b _ _ hab => by
    simp only [smul_eq_mul]
    have : a * (α + β * x) + b * (α + β * y) = (a + b) * α + β * (a * x + b * y) := by ring
    rw [this, hab, one_mul]⟩

/-- The positivity set of `a - a₀` is order-connected. -/
theorem signSet_ordConnected {H B : ℝ} (hHB : H ≤ B) {m : ℕ} (hm : m ≠ 0)
    (a a₀ g ℓ : ℝ → ℝ) (hg : ConcaveOn ℝ (Icc 0 H) g) (hg0 : ∀ t ∈ Icc 0 H, 0 ≤ g t)
    (ha : ∀ t ∈ Icc 0 H, a t = g t ^ m) (hout : ∀ t ∈ Icc 0 B, H < t → a t ≤ a₀ t)
    (hℓ : ConvexOn ℝ (Icc 0 B) ℓ) (hℓ0 : ∀ t ∈ Icc 0 B, 0 ≤ ℓ t)
    (ha₀ : ∀ t ∈ Icc 0 B, a₀ t = ℓ t ^ m) :
    OrdConnected {t ∈ Icc 0 B | 0 < a t - a₀ t} := by
  have hsub : Icc 0 H ⊆ Icc 0 B := Icc_subset_Icc le_rfl hHB
  have heq : {t ∈ Icc 0 B | 0 < a t - a₀ t} = {t ∈ Icc 0 H | 0 < (g - ℓ) t} := by
    ext t
    simp only [mem_ofPred_eq, Pi.sub_apply]
    constructor
    · rintro ⟨ht, hpos⟩
      have htH : t ≤ H := by
        by_contra h
        have := hout t ht (lt_of_not_ge h)
        linarith
      have htH' : t ∈ Icc 0 H := ⟨ht.1, htH⟩
      refine ⟨htH', ?_⟩
      rw [ha t htH', ha₀ t ht] at hpos
      have := (pow_lt_pow_iff_left₀ (hℓ0 t ht) (hg0 t htH') hm).mp (by linarith)
      linarith
    · rintro ⟨ht, hpos⟩
      refine ⟨hsub ht, ?_⟩
      rw [ha t ht, ha₀ t (hsub ht)]
      have := pow_lt_pow_left₀ (show ℓ t < g t by linarith) (hℓ0 t (hsub ht)) hm
      linarith
  rw [heq, ← convex_iff_ordConnected]
  exact (hg.sub (hℓ.subset hsub (convex_Icc 0 H))).convex_gt 0

/-- Integral of a function that vanishes after `s` on `[0, B]`. -/
theorem integral_trunc {s B : ℝ} (h0s : 0 ≤ s) (hsB : s ≤ B) (f F : ℝ → ℝ)
    (hF : ContinuousOn F (Icc 0 s)) (hfF : ∀ t ∈ Icc 0 s, f t = F t)
    (hf0 : ∀ t ∈ Ioc s B, f t = 0) :
    IntervalIntegrable f volume 0 B ∧ ∫ t in (0 : ℝ)..B, f t = ∫ t in (0 : ℝ)..s, F t := by
  have hI1 : IntervalIntegrable F volume 0 s :=
    (hF.mono (by rw [uIcc_of_le h0s])).intervalIntegrable
  have hI1' : IntervalIntegrable f volume 0 s := by
    apply hI1.congr_ae
    rw [uIoc_of_le h0s]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hfF t (Ioc_subset_Icc_self ht)).symm
  have hI2 : IntervalIntegrable f volume s B := by
    apply (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
    rw [uIoc_of_le hsB]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hf0 t ht).symm
  refine ⟨hI1'.trans hI2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1' hI2]
  have h1 : ∫ t in (0 : ℝ)..s, f t = ∫ t in (0 : ℝ)..s, F t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h0s] at ht
    exact hfF t ht
  have h2 : ∫ t in s..B, f t = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
    · simp
    · filter_upwards with t ht
      rw [uIoc_of_le hsB] at ht
      exact hf0 t ht
  rw [h1, h2, add_zero]

/-- The comparison principle. -/
theorem comparison_sq_le {H B : ℝ} (hH : 0 ≤ H) (hHB : H ≤ B) {m : ℕ} (hm : m ≠ 0)
    (a a₀ g ℓ : ℝ → ℝ) (hg : ConcaveOn ℝ (Icc 0 H) g) (hg0 : ∀ t ∈ Icc 0 H, 0 ≤ g t)
    (ha : ∀ t ∈ Icc 0 H, a t = g t ^ m) (hout : ∀ t ∈ Icc 0 B, H < t → a t ≤ a₀ t)
    (hℓ : ConvexOn ℝ (Icc 0 B) ℓ) (hℓ0 : ∀ t ∈ Icc 0 B, 0 ≤ ℓ t)
    (ha₀ : ∀ t ∈ Icc 0 B, a₀ t = ℓ t ^ m)
    (hia : IntervalIntegrable a volume 0 B) (hia₀ : IntervalIntegrable a₀ volume 0 B)
    (hmass : ∫ t in (0 : ℝ)..B, a t = ∫ t in (0 : ℝ)..B, a₀ t)
    (hmean : ∫ t in (0 : ℝ)..B, t * a t = ∫ t in (0 : ℝ)..B, t * a₀ t) :
    ∫ t in (0 : ℝ)..B, t ^ 2 * a t ≤ ∫ t in (0 : ℝ)..B, t ^ 2 * a₀ t := by
  have hB : 0 ≤ B := hH.trans hHB
  have hD : IntervalIntegrable (fun t => a t - a₀ t) volume 0 B := hia.sub hia₀
  have hc1 : ContinuousOn (fun t : ℝ => t) (uIcc 0 B) := continuousOn_id
  have hc2 : ContinuousOn (fun t : ℝ => t ^ 2) (uIcc 0 B) := by fun_prop
  have h1 : IntervalIntegrable (fun t => t * (a t - a₀ t)) volume 0 B := hD.continuousOn_mul hc1
  have h2 : IntervalIntegrable (fun t => t ^ 2 * (a t - a₀ t)) volume 0 B := hD.continuousOn_mul hc2
  have hconn := signSet_ordConnected hHB hm a a₀ g ℓ hg hg0 ha hout hℓ hℓ0 ha₀
  have hmass' : ∫ t in (0 : ℝ)..B, (a t - a₀ t) = 0 := by
    rw [intervalIntegral.integral_sub hia hia₀, hmass, sub_self]
  have hmean' : ∫ t in (0 : ℝ)..B, t * (a t - a₀ t) = 0 := by
    have he : (fun t => t * (a t - a₀ t)) = fun t => t * a t - t * a₀ t := by funext t; ring
    rw [he, intervalIntegral.integral_sub (hia.continuousOn_mul hc1) (hia₀.continuousOn_mul hc1),
      hmean, sub_self]
  have := twoCrossing_sq_le hB (fun t => a t - a₀ t) hD h1 h2 hmass' hmean' hconn
  have he : (fun t => t ^ 2 * (a t - a₀ t)) = fun t => t ^ 2 * a t - t ^ 2 * a₀ t := by
    funext t; ring
  rw [he, intervalIntegral.integral_sub (hia.continuousOn_mul hc2) (hia₀.continuousOn_mul hc2)]
    at this
  linarith

/-! ### The rescaled truncated-cone density -/

/-- The truncated-cone density with parameter `r`, rescaled to `[0, h]` and extended by zero. -/
def cmp (d : ℕ) (r h t : ℝ) : ℝ := if t ≤ h then coneW d r (t / h) / (h * Ik d 0 r) else 0

theorem cmp_moment (d k : ℕ) {r h B : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (hhB : h ≤ B) :
    IntervalIntegrable (fun t => t ^ k * cmp d r h t) volume 0 B ∧
    ∫ t in (0 : ℝ)..B, t ^ k * cmp d r h t = h ^ k * (Ik d k r / Ik d 0 r) := by
  have hc : ContinuousOn (fun t : ℝ => t ^ k * (coneW d r (t / h) / (h * Ik d 0 r))) (Icc 0 h) := by
    unfold coneW; fun_prop
  obtain ⟨hi, hint⟩ := integral_trunc hh.le hhB (fun t => t ^ k * cmp d r h t) _ hc
    (fun t ht => by simp [cmp, ht.2]) (fun t ht => by simp [cmp, not_le.mpr ht.1])
  refine ⟨hi, ?_⟩
  rw [hint]
  have hI := Ik_pos d 0 hr
  have he : (fun t : ℝ => t ^ k * (coneW d r (t / h) / (h * Ik d 0 r))) =
      fun t => (fun u => (h ^ k / (h * Ik d 0 r)) * (u ^ k * coneW d r u)) (t / h) := by
    funext t
    simp only
    rw [div_pow]
    field_simp
  have hsub := intervalIntegral.integral_comp_div (a := 0) (b := h)
    (f := fun u => (h ^ k / (h * Ik d 0 r)) * (u ^ k * coneW d r u)) hh.ne'
  rw [he, hsub, zero_div, div_self hh.ne', intervalIntegral.integral_const_mul, smul_eq_mul]
  unfold Ik
  field_simp

end

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
