import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapIdealPacking

/-! Missed detection under the transmitted pair law. The slope of the
marginal-product MGF at one controls the left tail after likelihood tilting. -/

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
  {μ : Measure U} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s τ : ℝ}

private theorem packing_left_tilt {f : U → ℝ} (h : 1 ∈ interior (integrableExpSet f μ))
    (hn : (∫ x, exp (f x) ∂μ) = 1) (hs : s < ∫ x, f x * exp (f x) ∂μ) :
    ∃ θ : ℝ, θ < 0 ∧ Integrable (fun x => exp ((1+θ)*f x)) μ ∧
      mgf f μ (1+θ) ≤ exp (θ*s) := by
  have hd : HasDerivAt (mgf f μ) (∫ x, f x * exp (f x) ∂μ) 1 := by
    simpa using hasDerivAt_mgf h
  have he : ∀ᶠ θ : ℝ in 𝓝[<] 0, 1+θ ∈ integrableExpSet f μ :=
    (show Tendsto (fun θ : ℝ => 1+θ) (𝓝[<] 0) (𝓝 1) by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] (0:ℝ)) (𝓝 0)))
      (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨θ, hθ, hint, hsl⟩ := (eventually_mem_nhdsWithin.and
    (he.and (hd.tendsto_slope_zero_left.eventually (lt_mem_nhds hs)))).exists
  change θ < 0 at hθ
  refine ⟨θ,hθ,hint,?_⟩
  have h1 : mgf f μ 1 = 1 := by simpa [mgf] using hn
  change s < θ⁻¹ * (mgf f μ (1+θ) - mgf f μ 1) at hsl
  rw [h1, inv_mul_eq_div, lt_div_iff_of_neg' hθ] at hsl
  linarith [add_one_le_exp (θ*s)]

/-- At every threshold below the tilted mean, the likelihood-weighted
miss probability decays exponentially, including equality at the threshold. -/
theorem packing_miss_exponent {f : V × U → ℝ} (hf : Measurable f)
    (hn : ∀ y, (∫ x, exp (f (y,x)) ∂μ) = 1)
    (hm : 1 ∈ interior (integrableExpSet f (ν.prod μ)))
    (hτ : τ < ∫ p, f p * exp (f p) ∂ν.prod μ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ,
      (∫⁻ p in {p | blockLog f p ≤ n*τ}, ENNReal.ofReal (exp (blockLog f p))
        ∂(books ν n).prod (books μ n)) ≤ ENNReal.ofReal (exp (-(n:ℝ)*γ)) := by
  have hi : Integrable (fun p => exp (f p)) (ν.prod μ) := by
    simpa using integrable_of_mem_integrableExpSet (interior_subset hm)
  have h1 : (∫ p, exp (f p) ∂ν.prod μ) = 1 := by
    rw [integral_prod _ hi]
    simp [hn]
  obtain ⟨s,hτs,hs⟩ := exists_between hτ
  obtain ⟨θ,hθ,ht,hmg⟩ := packing_left_tilt hm h1 hs
  refine ⟨-θ*(s-τ), mul_pos (neg_pos.mpr hθ) (sub_pos.mpr hτs), ?_⟩
  intro n
  obtain ⟨hint,heq⟩ := block_mgf n ht
  let F := blockLog (n := n) f
  have hF : Measurable F := by unfold F blockLog; fun_prop
  have hm' := measurableSet_le hF (measurable_const (a := (n:ℝ)*τ))
  refine (setLIntegral_mono' (g := fun p =>
    ENNReal.ofReal (exp (-θ*(n*τ)) * exp ((1+θ)*F p))) hm' ?_).trans
    ((setLIntegral_le_lintegral _ _).trans ?_)
  · intro p hp
    change F p ≤ n*τ at hp
    apply ENNReal.ofReal_le_ofReal
    rw [← exp_add, exp_le_exp]
    change F p ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hp (neg_pos.mpr hθ).le]
  · unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (exp (-θ*(n*τ))))
      (Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le),
      integral_const_mul, heq]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mgf_pos ht).le hmg n)
      (exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← exp_add]
    exact le_of_eq (congrArg exp (by ring))

/-- The Gaussian threshold uses mutual information in nats expressed as
the integral of L log L under the product of the two marginals. -/
theorem gaussianPacking_miss_exponent {a b ρ c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hr : c^2 = 1-ρ^2)
    (hτ : τ < ∫ p, gaussianIota a b ρ c p * exp (gaussianIota a b ρ c p)
      ∂(normalSD b).prod (normalSD a)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ,
      (∫⁻ p in {p | blockLog (gaussianIota a b ρ c) p ≤ n*τ},
        ENNReal.ofReal (exp (blockLog (gaussianIota a b ρ c) p))
        ∂(books (normalSD b) n).prod (books (normalSD a) n)) ≤
        ENNReal.ofReal (exp (-(n:ℝ)*γ)) := by
  have hf : Measurable (gaussianIota a b ρ c) := by unfold gaussianIota; fun_prop
  refine packing_miss_exponent hf ?_ (gaussian_tilt ha hb hc hr) hτ
  intro y
  have h := gaussianPacking_normalized (b := b) ha hc hr (fun _ : Fin 1 => y)
  unfold blockLog books at h
  simp_rw [Real.exp_sum] at h
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin 1 => ℝ)
    (fun _ u => exp (gaussianIota a b ρ c (y,u)))] at h
  simpa using h

run_cmd do
  for result in #[``packing_miss_exponent, ``gaussianPacking_miss_exponent] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
