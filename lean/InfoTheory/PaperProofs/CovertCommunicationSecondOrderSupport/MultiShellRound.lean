import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real Filter
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {I : Type*} [Fintype I] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The same rounding estimate applies to real-valued rows d, v and e and
to the Hilbert-valued warden directions. -/
theorem multiShell_floor_error (u : I → H) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖mix u (fun i => (⌊r * b i⌋₊ : ℝ)) - r • mix u b‖ ≤ ∑ i, ‖u i‖ := by
  rw [← map_smul, ← map_sub]
  change ‖∑ i, ((⌊r * b i⌋₊ : ℝ) - r * b i) • u i‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  change ‖((⌊r * b i⌋₊ : ℝ) - r * b i) • u i‖ ≤ ‖u i‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le
    (mul_nonneg hr (hb i))))]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [Nat.lt_floor_add_one (r * b i)])

/-- Attainment of the second-order coefficient, including zero dispersion
and both signs of the normal quantile z. -/
theorem multiShell_optimizer (u : I → H) (d v : I → ℝ) (c : ℝ) (g : H) (s z : ℝ)
    (hne : (compositionFace u d c g s).Nonempty)
    (hcompact : IsCompact (compositionFace u d c g s)) :
    ∃ b ∈ compositionFace u d c g s, ∀ a ∈ compositionFace u d c g s,
      z * √(objective v a) ≤ z * √(objective v b) := by
  have hc : Continuous (fun a => z * √(objective v a)) :=
    continuous_const.mul (objective v).continuous_of_finiteDimensional.sqrt
  obtain ⟨b,hb,hmax⟩ := hcompact.exists_isMaxOn hne hc.continuousOn
  exact ⟨b,hb,fun _ ha => hmax ha⟩

/-- Theorem 1, Step 1. Every point on the optimal face gives valid integer
counts eventually. The shift and all scalar objectives have explicit
rounding errors, uniform over n. -/
theorem multiShell_round {u : I → H} {d : I → ℝ} {c s : ℝ} {g : H}
    (hs : 0 < s) (hg : ‖g‖ = 1) {b : I → ℝ} (hb : b ∈ compositionFace u d c g s) :
    ∀ᶠ n : ℕ in atTop,
      let r := √(n:ℝ) - (n:ℝ)^(3/16:ℝ)
      let m := fun i => ⌊r * b i⌋₊
      let a := fun i => (m i : ℝ)
      (∑ i, m i) ≤ n ∧ (∑ i, a i) ≤ (∑ i, b i) * √n ∧
      |‖mix u a‖ / √n - (s - s * (n:ℝ)^(-5/16:ℝ))| ≤ (∑ i, ‖u i‖) / √n ∧
      |objective d a - r * (s/c)| ≤ ∑ i, |d i| ∧
      ∀ v : I → ℝ, |objective v a - r * objective v b| ≤ ∑ i, |v i| := by
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (∑ i, b i))]
    with n hn hsum
  intro r m a
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hr : 0 ≤ r := by
    apply sub_nonneg.mpr
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have hw : (∑ i, a i) ≤ (∑ i, b i) * √n := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    refine (Nat.floor_le (mul_nonneg hr (hb.1 i))).trans ?_
    rw [mul_comm (b i)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (hb.1 i)
  have hscalar (v : I → ℝ) : |objective v a - r * objective v b| ≤ ∑ i, |v i| := by
    simpa only [Real.norm_eq_abs, smul_eq_mul, objective, a, m] using
      multiShell_floor_error v b hb.1 hr
  refine ⟨?_,hw,?_,?_,hscalar⟩
  · have h := hw.trans ((mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hn₀.le))
    simpa only [a, ← Nat.cast_sum, Nat.cast_le] using h
  · have he : |‖mix u a‖ - ‖r • mix u b‖| ≤ ∑ i, ‖u i‖ :=
      (abs_norm_sub_norm_le _ _).trans (multiShell_floor_error u b hb.1 hr)
    rw [hb.2.1, norm_smul, norm_smul, hg, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hr, abs_of_pos hs, mul_one] at he
    have hx : s - s * (n:ℝ)^(-5/16:ℝ) = r * s / √n := by
      dsimp only [r]
      rw [show (-5/16:ℝ) = 3/16 - 1/2 by norm_num, Real.rpow_sub hn₀, ← Real.sqrt_eq_rpow]
      have hpos := Real.sqrt_pos.mpr hn₀
      field_simp
      <;> ring
    rw [hx, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right he (Real.sqrt_nonneg _)
  · rw [← hb.2.2]
    exact hscalar d

run_cmd do
  for result in #[``multiShell_floor_error, ``multiShell_optimizer, ``multiShell_round] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
