import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Region

/-!
# Lemma 2(a): the Gaussian Berger–Tung sum-rate half-space

Every point of `RBTG r c d` satisfies `R₁ + R₂ ≥ ½ log₂ (4 (c² α - c r d) / d²)`
whenever `c² α > c r d`.
-/

open Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- The sum-rate bound for a single Gaussian test channel. -/
theorem gaussBTPoints_sum_ge {r c d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hd : 0 < d)
    (hpos : c * r * d < c ^ 2 * (1 - r ^ 2)) {R : ℝ × ℝ} (hR : R ∈ gaussBTPoints r c d) :
    (1 / 2) * log2 (4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2) ≤ R.1 + R.2 := by
  obtain ⟨b₁, b₂, hb₁, hb₂, -, -, hsum, hdist⟩ := hR
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  set Z := faceZ r b₁ b₂ with hZ
  have hZ1 : 1 ≤ Z := by
    rw [hZ]; unfold faceZ
    have : 0 ≤ (1 - r ^ 2) * b₁ * b₂ := by positivity
    linarith
  have hZpos : 0 < Z := by linarith
  set u := 1 + (1 - r ^ 2) * b₁
  set w := 1 + (1 - r ^ 2) * b₂
  have hu : 1 ≤ u := by have : 0 ≤ (1 - r ^ 2) * b₁ := by positivity
                        linarith
  have hw : 1 ≤ w := by have : 0 ≤ (1 - r ^ 2) * b₂ := by positivity
                        linarith
  have huw : u * w = (1 - r ^ 2) * Z + r ^ 2 := by
    simp only [u, w, hZ, faceZ]; ring
  have hdist' : w + c ^ 2 * u - 2 * c * r ≤ d * Z := by
    unfold btDist at hdist
    rw [← hZ, div_le_iff₀ hZpos] at hdist
    simpa [u, w] using hdist
  -- `(dZ + 2cr)² ≥ (w + c²u)² ≥ 4 c² u w`
  have h1 : 0 ≤ w + c ^ 2 * u := by positivity
  have h2 : (w + c ^ 2 * u) ^ 2 ≤ (d * Z + 2 * c * r) ^ 2 :=
    pow_le_pow_left₀ h1 (by linarith) 2
  have h3 : 4 * c ^ 2 * (u * w) ≤ (w + c ^ 2 * u) ^ 2 := by nlinarith [sq_nonneg (w - c ^ 2 * u)]
  rw [huw] at h3
  have key : 4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) ≤ d ^ 2 * Z := by
    have : 4 * c ^ 2 * ((1 - r ^ 2) * Z + r ^ 2) ≤ (d * Z + 2 * c * r) ^ 2 := h3.trans h2
    have hZ' : 0 < Z := hZpos
    have : Z * (4 * (c ^ 2 * (1 - r ^ 2) - c * r * d)) ≤ Z * (d ^ 2 * Z) := by nlinarith
    exact le_of_mul_le_mul_left this hZ'
  have hK : 0 < 4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2 := by
    apply div_pos _ (by positivity); linarith
  have hle : 4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2 ≤ Z := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have := log2_le_log2 hK hle
  linarith

/-- **Lemma 2(a).**  The sum-rate half-space persists under convex hull and closure. -/
theorem RBTG_sum_ge {r c d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hd : 0 < d)
    (hpos : c * r * d < c ^ 2 * (1 - r ^ 2)) {R : ℝ × ℝ} (hR : R ∈ RBTG r c d) :
    (1 / 2) * log2 (4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2) ≤ R.1 + R.2 := by
  set K := (1 / 2) * log2 (4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2)
  let S : Set (ℝ × ℝ) := {R | K ≤ R.1 + R.2}
  have hS : IsClosed S := isClosed_le continuous_const (continuous_fst.add continuous_snd)
  have hSc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [S, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * K + b * K = K := by rw [← add_mul, hab, one_mul]
    nlinarith [h1, h2, h3]
  have hsub : gaussBTPoints r c d ⊆ S := fun R hR =>
    gaussBTPoints_sum_ge hr0 hr1 hc hd hpos hR
  have : RBTG r c d ⊆ S := closure_minimal (convexHull_min hsub hSc) hS
  exact this hR

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
