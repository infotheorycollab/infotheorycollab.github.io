import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Perron

/-! Shape of the Perron eigenfunction, and the clipping map to `[0,1]`. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory Set

/-- `psi` is a positive continuous eigenfunction with eigenvalue `r`. -/
structure PerronPair (p0 p1 r : ℝ) (psi : ℝ → ℝ) : Prop where
  r_pos : 0 < r
  cont : Continuous psi
  pos : ∀ y, 0 < psi y
  eig : ∀ x ∈ Icc (0 : ℝ) 1, Kop p0 p1 psi x = r * psi x

theorem exists_perronPair {p0 p1 : ℝ} (h0 : 0 < p0) (h1 : 0 ≤ p1) :
    ∃ psi, PerronPair p0 p1 (perronRoot p0 p1) psi := by
  obtain ⟨h, psi, h2, h3, h4⟩ := perronRoot_spec h0 h1
  exact ⟨psi, h, h2, h3, h4⟩

/-- Clipping to the unit interval. -/
def clip (s : ℝ) : ℝ := max 0 (min 1 s)

lemma clip_mem (s : ℝ) : clip s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clip_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clip s = s := by
  unfold clip; rw [min_eq_right hs.2, max_eq_right hs.1]

lemma continuous_clip : Continuous clip := by unfold clip; fun_prop

lemma clip_abs_sub_le (s t : ℝ) : |clip s - clip t| ≤ |s - t| := by
  unfold clip
  have h1 := abs_max_sub_max_le_max 0 (min 1 s) 0 (min 1 t)
  have h2 := abs_min_sub_min_le_max 1 s 1 t
  simp only [sub_self, abs_zero] at h1 h2
  exact (h1.trans (max_le (abs_nonneg _) le_rfl)).trans (h2.trans (max_le (abs_nonneg _) le_rfl))

namespace PerronPair
variable {p0 p1 r : ℝ} {psi : ℝ → ℝ}

lemma bdd (h : PerronPair p0 p1 r psi) : ∃ B, ∀ y ∈ Icc (0 : ℝ) 1, |psi y| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.cont.continuousOn (s := Icc (0 : ℝ) 1))
  exact ⟨B, hB⟩

/-- The eigenfunction is nonincreasing on `[0,1]`. -/
theorem anti (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) :
    AntitoneOn psi (Icc 0 1) := by
  intro x hx x' hx' hxx
  obtain ⟨B, hB⟩ := h.bdd
  refine le_of_mul_le_mul_left ?_ h.r_pos
  rw [← h.eig x hx, ← h.eig x' hx']
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (ker_mul_integrable h0 h1 hx'.1 h.cont.measurable hB)
    (ker_mul_integrable h0 h1 hx.1 h.cont.measurable hB) fun y hy => ?_
  refine mul_le_mul_of_nonneg_right ?_ (h.pos y).le
  have hpos : 0 < p0 * y + p1 * x := by nlinarith [mul_pos h0 hy.1, mul_nonneg h1 hx.1]
  exact inv_anti₀ (Real.sqrt_pos.mpr hpos)
    (Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hxx h1]))

lemma le_zero (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : psi x ≤ psi 0 :=
  h.anti h0 h1 ⟨le_rfl, zero_le_one⟩ hx hx.1

lemma one_le (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : psi 1 ≤ psi x :=
  h.anti h0 h1 hx ⟨zero_le_one, le_rfl⟩ hx.2

end PerronPair
end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
