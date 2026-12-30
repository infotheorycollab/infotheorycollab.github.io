import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformPointError

/-! Arbitrary precision at all nodes of a bounded spatial grid. -/
open Filter Polynomial Set
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem spatial_grid_point_errors_small {l u R : ℚ} (hl : 0 ≤ l) (hlu : l ≤ u) (hR : 0 ≤ R)
    (a : List ℚ) (Nmin : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, Nmin ≤ N ∧ 0 < N ∧ ∃ n k : ℕ, 1 ≤ k ∧
      ∀ i ∈ Finset.range N,
        (executablePointError l u ((i : ℚ)*(R/N)) a N n k : ℝ) < ε := by
  let p := executableSpectrumPolynomial l u (rationalPolynomialOfList a)
  let M : ℝ := (polynomialCoefficientMajorant p u : ℝ)
  let D : ℝ := (derivativeCoefficientMajorant p u : ℝ)
  let B : ℝ := (D+M*(R : ℝ))*((u : ℝ)-l)^2
  have hl' : (0 : ℝ) ≤ l := by exact_mod_cast hl
  have hlu' : (l : ℝ) ≤ u := by exact_mod_cast hlu
  have hu' : 0 ≤ (u : ℝ) := hl'.trans hlu'
  have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR
  have hm := norm_rationalPolynomial_eval_le_majorant p (x := 0) (B := u) (by simpa using hu')
  have hM : 0 ≤ M := (abs_nonneg _).trans hm
  have hg : Tendsto (fun N : ℕ => B/(N : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
    simpa [div_eq_mul_inv] using h
  have hn : ∃ N : ℕ, Nmin ≤ N ∧ 0 < N ∧ B/(N : ℝ) < ε/2 := by
    have h := hg.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε/2))
    have hp : ∀ᶠ N : ℕ in atTop, Nmin ≤ N ∧ 0 < N :=
      (eventually_ge_atTop Nmin).and (eventually_gt_atTop 0)
    exact (h.and hp).exists.imp fun N h => ⟨h.2.1,h.2.2,h.1⟩
  obtain ⟨N,hNmin,hN,hNerr⟩ := hn
  obtain ⟨n,k,hk,hpoint⟩ := finite_point_error_uniform l u a N
    (fun i => (i : ℚ)*(R/N)) (by linarith : 0 < ε/2)
  refine ⟨N,hNmin,hN,n,k,hk,?_⟩
  intro i hi
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hiN : (i : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hi))
  have hnode : |(((i : ℚ)*(R/N) : ℚ) : ℝ)| ≤ (R : ℝ) := by
    push_cast
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hR' hNr.le))]
    have hh := mul_le_mul_of_nonneg_right hiN (div_nonneg hR' hNr.le)
    have he : (N : ℝ)*((R : ℝ)/N) = R := by field_simp
    linarith
  have he := hpoint i hi
  have hs : ((derivativeCoefficientMajorant p u : ℝ)+M*|(((i : ℚ)*(R/N) : ℚ) : ℝ)|) *
      ((u : ℝ)-l)^2 / N ≤ B/N := by
    unfold B
    gcongr
  push_cast at he hs
  dsimp only [p, M, D] at hs hNerr
  linarith

run_cmd do
  for declaration in #[``spatial_grid_point_errors_small] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
