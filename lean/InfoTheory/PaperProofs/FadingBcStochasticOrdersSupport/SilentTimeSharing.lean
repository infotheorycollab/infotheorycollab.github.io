import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FiniteBorelClosure

/-! Strict power slack by one silent symbol in a uniform time-sharing mixture. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The active fraction of a mixture with one silent branch. -/
noncomputable def fadingActiveFraction (n : ℕ) : ℝ := (n : ℝ) / ((n+1 : ℕ) : ℝ)

theorem fadingActiveFraction_mem (n : ℕ) :
    0 ≤ fadingActiveFraction n ∧ fadingActiveFraction n < 1 := by
  unfold fadingActiveFraction
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by push_cast; linarith)⟩

theorem fadingActiveFraction_tendsto :
    Tendsto fadingActiveFraction atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  rw [← sub_zero (1 : ℝ)]
  refine ((tendsto_const_nhds (x := (1:ℝ))).sub h).congr fun n => ?_
  unfold fadingActiveFraction
  push_cast
  field_simp
  <;> ring

private theorem silent_bound (n : ℕ) (f : Fin (n+1) → ℝ≥0∞) {r : ℝ}
    (h : ∀ i : Fin n, ENNReal.ofReal r ≤ f i.succ) :
    ENNReal.ofReal (fadingActiveFraction n * r) ≤ (∑ i, f i) / ((n+1 : ℕ) : ℝ≥0∞) := by
  rw [fadingActiveFraction, div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    Fin.sum_univ_succ]
  apply ENNReal.div_le_div_right
  refine le_trans ?_ le_add_self
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem silent_power (n : ℕ) (X : Kernel (Fin (n+1)) ℂ) [IsMarkovKernel X]
    (ν : Measure ℂ) (hz : X 0 = Measure.dirac 0) (hs : ∀ i : Fin n, X i.succ = ν)
    {p : ℝ} (hp : 0 ≤ p) (hi : Integrable (fun z => ‖z‖^2) ν)
    (hle : (∫ z, ‖z‖^2 ∂ν) ≤ p) :
    Integrable (fun z => ‖z‖^2) (X ∘ₘ fadingUniform (n+1)) ∧
    (∫ z, ‖z‖^2 ∂(X ∘ₘ fadingUniform (n+1))) ≤ fadingActiveFraction n * p := by
  apply fadingTime_power X (mul_nonneg (fadingActiveFraction_mem n).1 hp)
  rw [Fin.sum_univ_succ, hz, lintegral_dirac]
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero, zero_add, hs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : ((n+1 : ℕ) : ℝ) * (fadingActiveFraction n * p) = n * p := by
    unfold fadingActiveFraction
    field_simp
  rw [he, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hle) (by positivity)

/-- Scaling both rates and the power by n/(n+1) preserves membership.
In particular every positive power budget admits strict slack at all
these points, without any alphabet truncation on X. -/
theorem fadingFiniteUnion_silent {μ₁ μ₂ : Measure ℂ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {p : ℝ} (hp : 0 ≤ p)
    {r : ℝ × ℝ} (hr : r ∈ fadingFiniteUnion μ₁ μ₂ p) (n : ℕ) :
    (fadingActiveFraction n * r.1, fadingActiveFraction n * r.2) ∈
      fadingFiniteUnion μ₁ μ₂ (fadingActiveFraction n * p) := by
  obtain ⟨U,m,s,u,ρ,P,h₁,h₂,hρ,hP,hi,hle,hw,ha,hc⟩ := hr
  let κ := Kernel.const (Fin (n+1)) ρ
  let S : Kernel (Fin (n+1) × U) ℂ :=
    Kernel.ofFunOfCountable fun z => if z.1 = 0 then Measure.dirac 0 else P z.2
  have hS : IsMarkovKernel S := by
    constructor
    intro z
    change IsProbabilityMeasure (if z.1 = 0 then Measure.dirac 0 else P z.2)
    split <;> infer_instance
  have hz : S.sectR 0 = Kernel.const U (Measure.dirac 0) := by
    ext x t ht
    change (if (0 : Fin (n+1)) = 0 then Measure.dirac 0 else P x) t = Measure.dirac 0 t
    rw [if_pos rfl]
  have hs (i : Fin n) : S.sectR i.succ = P := by
    ext x t ht
    change (if i.succ = 0 then Measure.dirac 0 else P x) t = P x t
    rw [if_neg (Fin.succ_ne_zero i)]
  let X := Kernel.ofFunOfCountable (fun i => S.sectR i ∘ₘ ρ)
  have hX : IsMarkovKernel X := by
    constructor
    intro i
    exact (inferInstance : IsProbabilityMeasure (S.sectR i ∘ₘ ρ))
  have hX₀ : X 0 = Measure.dirac 0 := by
    change S.sectR 0 ∘ₘ ρ = _
    rw [hz, Measure.const_comp, measure_univ, one_smul]
  have hX₁ (i : Fin n) : X i.succ = P ∘ₘ ρ := by
    change S.sectR i.succ ∘ₘ ρ = _
    rw [hs]
  have he := fadingTime_input κ S X (fun _ => rfl)
  have hb := fadingTime_auxiliary μ₂ κ S
  have hq := fadingTime_conditional μ₁ κ S
  obtain ⟨hj,hp'⟩ := silent_power n X _ hX₀ hX₁ hp hi hle
  have ht := (fadingActiveFraction_mem n).1
  refine ⟨Fin (n+1) × U, inferInstance, inferInstance, inferInstance,
    fadingUniform (n+1) ⊗ₘ κ, S, mul_nonneg ht h₁, mul_nonneg ht h₂,
    inferInstance, inferInstance, he.symm ▸ hj, he.symm ▸ hp', ?_, ?_, ?_⟩
  · refine (silent_bound n _ ?_).trans hb
    intro i
    rw [hs]
    exact hw
  · dsimp only
    rw [he, ← mul_add]
    refine (silent_bound n _ ?_).trans (fadingTime_total μ₁ X)
    intro i
    rw [hX₁, ← fadingInputInformation_eq_joint]
    exact ha
  · dsimp only
    rw [← mul_add]
    refine le_trans ?_ (add_le_add (le_of_eq hq) hb)
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv, ← Finset.sum_add_distrib]
    apply silent_bound
    intro i
    rw [hs]
    exact hc

/-- A strict-power achievability argument suffices for every positive
budget once the target region is closed. -/
theorem fadingFiniteClosure_subset_of_strict_power {μ₁ μ₂ : Measure ℂ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {p : ℝ} (hp : 0 < p)
    {T : Set (ℝ × ℝ)} (hT : IsClosed T)
    (h : ∀ q : ℝ, 0 ≤ q → q < p → fadingFiniteUnion μ₁ μ₂ q ⊆ T) :
    closure (fadingFiniteUnion μ₁ μ₂ p) ⊆ T := by
  apply closure_minimal _ hT
  intro r hr
  have ht (x : ℝ) : Tendsto (fun n => fadingActiveFraction n * x) atTop (𝓝 x) := by
    simpa only [one_mul] using fadingActiveFraction_tendsto.mul_const x
  apply hT.mem_of_tendsto ((ht r.1).prodMk_nhds (ht r.2))
  refine Eventually.of_forall fun n => ?_
  have hn := fadingActiveFraction_mem n
  exact h _ (mul_nonneg hn.1 hp.le) (mul_lt_of_lt_one_left hp hn.2)
    (fadingFiniteUnion_silent hp.le hr n)

open Lean in
run_cmd do
  for result in #[``fadingActiveFraction, ``fadingActiveFraction_mem,
      ``fadingActiveFraction_tendsto, ``fadingFiniteUnion_silent,
      ``fadingFiniteClosure_subset_of_strict_power] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
