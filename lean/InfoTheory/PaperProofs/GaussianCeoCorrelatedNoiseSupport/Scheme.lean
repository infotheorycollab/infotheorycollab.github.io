import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.SchemeEntropy
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.GaussLaw

/-!
# Theorem 1 (core): the scalar modulo scheme

`sqRegion r c d` is the set of rate pairs attained by a pair of deterministic finite-alphabet
scalar quantizers `U₁ = f₁(A)`, `U₂ = f₂(B)` of the unit-variance Gaussian pair `(A, B)` with
correlation `r`, together with a single-letter estimator `g(U₁, U₂)` of `T = A - cB`:
`R₁ ≥ H(U₁ | U₂)`, `R₂ ≥ H(U₂ | U₁)`, `R₁ + R₂ ≥ H(U₁, U₂)` and `E[(T - g)²] ≤ d`.
For deterministic quantizers, `I(Y₁; U₁ | U₂) = H(U₁ | U₂)` etc., so `sqRegion` is contained in
the single-letter Berger–Tung region.
-/

open MeasureTheory ProbabilityTheory Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- Rate pairs attained by deterministic finite scalar quantizers with a single-letter decoder. -/
def sqRegion (r c d : ℝ) : Set (ℝ × ℝ) :=
  {R | ∃ (m : ℕ) (f₁ f₂ : ℝ → ZMod (m + 1)) (g : ZMod (m + 1) → ZMod (m + 1) → ℝ)
      (hF : ∀ x, MeasurableSet ((fun ω : ℝ × ℝ => (f₁ ω.1, f₂ ω.2)) ⁻¹' {x})),
      shannonEntropy (lawOf (abLaw r) _ hF) - shannonEntropy (lawOf (abLaw r) _ hF).snd ≤ R.1 ∧
      shannonEntropy (lawOf (abLaw r) _ hF) - shannonEntropy (lawOf (abLaw r) _ hF).fst ≤ R.2 ∧
      shannonEntropy (lawOf (abLaw r) _ hF) ≤ R.1 + R.2 ∧
      Integrable (fun ω : ℝ × ℝ => ((ω.1 - c * ω.2) - g (f₁ ω.1) (f₂ ω.2)) ^ 2) (abLaw r) ∧
      ∫ ω, ((ω.1 - c * ω.2) - g (f₁ ω.1) (f₂ ω.2)) ^ 2 ∂(abLaw r) ≤ d}

lemma sqRegion_mono_d {r c d d' : ℝ} (h : d ≤ d') : sqRegion r c d ⊆ sqRegion r c d' := by
  rintro R ⟨m, f₁, f₂, g, hF, h1, h2, h3, h4, h5⟩
  exact ⟨m, f₁, f₂, g, hF, h1, h2, h3, h4, h5.trans h⟩

/-- Upper-tail of the standard normal, `Φ̄(a) = ∫_a^∞ φ`. -/
def stdTail (a : ℝ) : ℝ := ∫ x in Set.Ioi a, stdPdf x

/-- Distortion factor `γ₀(M, k) = 2k²/(3M²) + 18(a φ(a) + Φ̄(a))`, `a = k(1 - 2/M)`. -/
def gamma0 (M k : ℝ) : ℝ :=
  2 * k ^ 2 / (3 * M ^ 2) + 18 * (k * (1 - 2 / M) * stdPdf (k * (1 - 2 / M)) +
    stdTail (k * (1 - 2 / M)))

/-- Rate constant `H̄(M, k) = ½ log₂(2πe((M/(2k) + 1)² + 1/12))`. -/
def hBar (M k : ℝ) : ℝ :=
  (1 / 2) * log2 (2 * π * Real.exp 1 * ((M / (2 * k) + 1) ^ 2 + 1 / 12))

lemma varT_pos {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < 1 + c ^ 2 - 2 * r * c := by
  nlinarith [sq_nonneg (c - r)]

/-- **Theorem 1 (scheme).**  For every `M = m + 1 ≥ 4`, `k > 0` and every difference instance,
every pair with `R₁, R₂ ≥ H̄` and `R₁ + R₂ ≥ log₂ M + H̄` lies in `sqRegion r c (γ₀ V)`. -/
theorem scheme_mem (m : ℕ) (hM4 : (4 : ℝ) ≤ (m + 1 : ℕ)) {k : ℝ} (hk : 0 < k)
    {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {R : ℝ × ℝ}
    (h1 : hBar (m + 1 : ℕ) k ≤ R.1) (h2 : hBar (m + 1 : ℕ) k ≤ R.2)
    (h12 : log2 ((m + 1 : ℕ) : ℝ) + hBar (m + 1 : ℕ) k ≤ R.1 + R.2) :
    R ∈ sqRegion r c (gamma0 (m + 1 : ℕ) k * (1 + c ^ 2 - 2 * r * c)) := by
  set M : ℕ := m + 1 with hMdef
  have hMpos : (0 : ℝ) < M := by positivity
  set V : ℝ := 1 + c ^ 2 - 2 * r * c with hVdef
  have hV : 0 < V := varT_pos hr0 hr1
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hsV : 0 < √V := Real.sqrt_pos.mpr hV
  set δ : ℝ := 2 * k * √V / M with hδdef
  have hδ : 0 < δ := by positivity
  set P := abLaw r
  have hTm : Measurable (fun ω : ℝ × ℝ => ω.1 - c * ω.2) := by fun_prop
  have hTmap := abLaw_map_T hr2 c
  have hVcoe : ((varT r c : NNReal) : ℝ) = V := varT_coe hr2 c
  -- second moment of `T`
  have hT2 : Integrable (fun ω : ℝ × ℝ => (ω.1 - c * ω.2) ^ 2) P := by
    have h := (integral_sq_gaussianReal (varT r c)).1
    rw [← hTmap] at h
    exact h.comp_measurable hTm
  have hT2eq : ∫ ω, (ω.1 - c * ω.2) ^ 2 ∂P = V := by
    have h := (integral_sq_gaussianReal (varT r c)).2
    rw [← hTmap, integral_map hTm.aemeasurable (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable] at h
    rw [h, hVcoe]
  -- offsets with small distortion
  obtain ⟨θ, hint, hdist⟩ := exists_offsets_distortion (M := M) hδ hM4 c P hT2
  -- tail term
  set a : ℝ := k * (1 - 2 / M) with hadef
  have ha : 0 < a := by
    have : (2 : ℝ) / M < 1 := by rw [div_lt_one hMpos]; linarith
    have : 0 < 1 - 2 / (M : ℝ) := by linarith
    positivity
  have hthr : (M : ℝ) * δ / 2 - δ = a * √V := by
    rw [hδdef, hadef]; field_simp; try ring
  have htail : ∫ ω, (ω.1 - c * ω.2) ^ 2 *
      (if (M : ℝ) * δ / 2 - δ ≤ |ω.1 - c * ω.2| then 1 else 0) ∂P ≤
      2 * V * (a * stdPdf a + stdTail a) := by
    rw [hthr]
    have hg : Measurable fun x : ℝ => x ^ 2 * (if a * √V ≤ |x| then (1 : ℝ) else 0) := by
      refine (by fun_prop : Measurable fun x : ℝ => x ^ 2).mul ?_
      exact Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
        measurable_const measurable_const
    have e := integral_map (μ := P) hTm.aemeasurable hg.aestronglyMeasurable
    rw [hTmap] at e
    rw [← e]
    have := gauss_sq_tail_le (varT r c) (by rw [hVcoe]; exact hV) a ha
    rw [hVcoe] at this
    exact this
  have hdist' : ∫ ω, schemeErr M δ c θ ω ∂P ≤ gamma0 M k * V := by
    refine hdist.trans ?_
    have hδsq : δ ^ 2 / 6 = 2 * k ^ 2 / (3 * (M : ℝ) ^ 2) * V := by
      rw [hδdef, div_pow, mul_pow, mul_pow, Real.sq_sqrt hV.le]; field_simp; ring
    unfold gamma0
    rw [hδsq, ← hadef]
    unfold stdTail at htail ⊢
    nlinarith [htail]
  -- entropies
  have hent := idx_entropy_bounds (M := M) P δ c θ
  have hJ := entropy_diff_le (M := M) P hδ hV θ hT2 hT2eq.le
  have hHbar : (1 / 2) * log2 (2 * Real.pi * Real.exp 1 *
      (((Real.sqrt V + δ) ^ 2 + δ ^ 2 / 12) / δ ^ 2)) = hBar M k := by
    unfold hBar
    congr 3
    rw [hδdef]; field_simp; try ring
  rw [hHbar] at hJ
  simp only at hent
  obtain ⟨e1, e2, e3⟩ := hent
  refine ⟨m, fun x => qidx M δ (x + θ.1), fun y => qidx M δ (c * y + θ.2),
    fun i j => decode M δ (θ.1 - θ.2) i j, idxPair_fibres (M := M) δ c θ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (e3.trans hJ).trans h1
  · exact (e2.trans hJ).trans h2
  · exact e1.trans (by linarith)
  · exact hint
  · exact hdist'

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
