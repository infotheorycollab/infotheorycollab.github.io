import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianCovering

/-! Finite threshold packing in the ideal experiment of Lemma 7, Step 1.
Fix the transmitted message and bin. In output-first order the reference law
is the output marginal times an iid codebook. Tilt by the transmitted row's
likelihood ratio to obtain the joint law. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {U V I : Type*} [MeasurableSpace U] [MeasurableSpace V] [Fintype I]
  {μ : Measure U} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

noncomputable def idealPackingLaw (μ : Measure U) (ν : Measure V)
    (f : V × U → ℝ) (i : I) : Measure (V × (I → U)) :=
  (ν.prod (Measure.pi fun _ : I => μ)).withDensity
    (fun p => ENNReal.ofReal (exp (f (p.1, p.2 i))))

omit [MeasurableSpace V] [IsProbabilityMeasure μ] in
private theorem packing_norm {f : V × U → ℝ}
    (hn : ∀ y, (∫ x, exp (f (y,x)) ∂μ) = 1) (y : V) :
    (∫⁻ x, ENNReal.ofReal (exp (f (y,x))) ∂μ) = 1 := by
  have hi : Integrable (fun x => exp (f (y,x))) μ := by
    by_contra h
    simpa [integral_undef h] using hn y
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    fun x => (exp_pos _).le), hn y, ENNReal.ofReal_one]

/-- Projection to the transmitted pair has exactly the tilted pair law. -/
theorem idealPackingLaw_true (μ : Measure U) (ν : Measure V)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : V × U → ℝ}
    (hf : Measurable f) (i : I) {s : Set (V × U)} (hs : MeasurableSet s) :
    idealPackingLaw μ ν f i {p | (p.1, p.2 i) ∈ s} =
      ∫⁻ p in s, ENNReal.ofReal (exp (f p)) ∂ν.prod μ := by
  have hp := (MeasurePreserving.id ν).prod (measurePreserving_eval (fun _ : I => μ) i)
  unfold idealPackingLaw
  have he : MeasurableSet {p : V × (I → U) | (p.1, p.2 i) ∈ s} := hp.measurable hs
  rw [withDensity_apply _ he]
  exact hp.setLIntegral_comp_preimage hs hf.exp.ennreal_ofReal

theorem idealPackingLaw_probability (ν : Measure V) [IsProbabilityMeasure ν]
    {f : V × U → ℝ} (hf : Measurable f)
    (hn : ∀ y, (∫ x, exp (f (y,x)) ∂μ) = 1) (i : I) :
    IsProbabilityMeasure (idealPackingLaw μ ν f i) := by
  constructor
  have h := idealPackingLaw_true μ ν hf i MeasurableSet.univ
  rw [Measure.restrict_univ, lintegral_prod _ hf.exp.ennreal_ofReal.aemeasurable] at h
  simpa [packing_norm hn] using h

/-- A single wrong row. Independence is derived from the codebook product,
even though the law is tilted by the score of the transmitted row. -/
theorem idealPackingLaw_rival (ν : Measure V) [IsProbabilityMeasure ν]
    {f : V × U → ℝ} (hf : Measurable f)
    (hn : ∀ y, (∫ x, exp (f (y,x)) ∂μ) = 1) {i j : I} (hij : i ≠ j) (t : ℝ) :
    idealPackingLaw μ ν f i {p | t < f (p.1, p.2 j)} ≤ ENNReal.ofReal (exp (-t)) := by
  let L := fun (k : I) (p : V × (I → U)) => ENNReal.ofReal (exp (f (p.1, p.2 k)))
  have hl (k : I) : Measurable (L k) := by unfold L; fun_prop
  let β := Measure.pi (fun _ : I => μ)
  have hpair : (∫⁻ p, L i p * L j p ∂ν.prod β) = 1 := by
    rw [lintegral_prod _ ((hl i).fun_mul (hl j)).aemeasurable]
    have hy (y : V) : (∫⁻ w, L i (y,w) * L j (y,w) ∂β) = 1 := by
      let g := fun x => ENNReal.ofReal (exp (f (y,x)))
      have hg : Measurable g := by unfold g; fun_prop
      have h (k : I) : (∫⁻ w, g (w k) ∂β) = 1 :=
        ((measurePreserving_eval (fun _ : I => μ) k).lintegral_comp hg).trans (packing_norm hn y)
      have hi := (iIndepFun_pi (μ := fun _ : I => μ) (X := fun _ => g)
        (fun _ => hg.aemeasurable)).indepFun hij
      have hm (k : I) : Measurable (fun w : I → U => g (w k)) := by fun_prop
      have hi' := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hm i) (hm j) hi
      exact hi'.trans ((congrArg₂ (· * ·) (h i) (h j)).trans (one_mul _))
    simp_rw [hy]
    simp
  have hs : MeasurableSet {p : V × (I → U) | t < f (p.1, p.2 j)} :=
    measurableSet_lt measurable_const (by fun_prop)
  unfold idealPackingLaw
  rw [withDensity_apply _ hs]
  refine (setLIntegral_mono' (g := fun p => ENNReal.ofReal (exp (-t)) * (L i p * L j p))
    hs ?_).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  · intro p hp
    change t < f (p.1, p.2 j) at hp
    change L i p ≤ _
    rw [mul_left_comm]
    apply le_mul_of_one_le_right'
    unfold L
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
  · rw [lintegral_const_mul _ ((hl i).fun_mul (hl j))]
    unfold β at hpair
    rw [hpair, mul_one]

/-- Complement of decoding the unique correct message. Other bins of
the transmitted message are allowed to pass. -/
def packingError {M J : Type*} (f : V × U → ℝ) (i : M × J) (t : ℝ) :
    Set (V × (M × J → U)) :=
  {p | ¬ ((∃ l, t < f (p.1, p.2 (i.1,l))) ∧
    ∀ j : M × J, t < f (p.1, p.2 j) → j.1 = i.1)}

theorem idealPackingLaw_error {M J : Type*} [Fintype M] [Fintype J]
    (ν : Measure V) [IsProbabilityMeasure ν] {f : V × U → ℝ} (hf : Measurable f)
    (hn : ∀ y, (∫ x, exp (f (y,x)) ∂μ) = 1) (i : M × J) (t : ℝ) :
    idealPackingLaw μ ν f i (packingError f i t) ≤
      (∫⁻ p in {p | f p ≤ t}, ENNReal.ofReal (exp (f p)) ∂ν.prod μ) +
        (Fintype.card M : ℝ≥0∞) * Fintype.card J * ENNReal.ofReal (exp (-t)) := by
  classical
  let bad := fun j : M × J => {p : V × (M × J → U) | j.1 ≠ i.1 ∧ t < f (p.1, p.2 j)}
  let miss := {p : V × (M × J → U) | f (p.1, p.2 i) ≤ t}
  have sub : packingError f i t ⊆ miss ∪ ⋃ j, bad j := by
    intro p hp
    by_cases h : f (p.1, p.2 i) ≤ t
    · exact Or.inl h
    right
    by_contra he
    exact hp ⟨⟨i.2, lt_of_not_ge h⟩, fun j hj => by
      by_contra hji
      exact he (mem_iUnion.mpr ⟨j, hji, hj⟩)⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact (idealPackingLaw_true μ ν hf i (measurableSet_le hf measurable_const)).le
  · refine (measure_iUnion_fintype_le _ bad).trans ?_
    have hb (j : M × J) : idealPackingLaw μ ν f i (bad j) ≤ ENNReal.ofReal (exp (-t)) := by
      by_cases h : j.1 = i.1
      · simp [bad, h]
      exact (measure_mono (show bad j ⊆ {p | t < f (p.1,p.2 j)} from fun _ hp => hp.2)).trans
        (idealPackingLaw_rival ν hf hn (i := i) (j := j) (fun e => h (congrArg Prod.fst e.symm)) t)
    simpa [Fintype.card_prod] using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j))

/-- The Gaussian score integrates to one over the iid codeword for
each observation. Swap the two standardized variables and use the
conditional Gaussian density formula in the reverse direction. -/
theorem gaussianPacking_normalized {a b ρ c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hr : c^2 = 1-ρ^2) {n : ℕ} (y : Fin n → ℝ) :
    (∫ x, exp (blockLog (gaussianIota a b ρ c) (y,x)) ∂books (normalSD a) n) = 1 := by
  have hswap (v u : ℝ) : gaussianIota a b ρ c (v,u) = gaussianIota b a ρ c (u,v) := by
    unfold gaussianIota
    generalize v / b = w
    generalize u / a = z
    field_simp
    rw [hr]
    ring
  have h (v : ℝ) : (∫ u, exp (gaussianIota a b ρ c (v,u)) ∂normalSD a) = 1 := by
    unfold normalSD
    rw [integral_gaussianReal_eq_integral_smul (by positivity : (a^2).toNNReal ≠ 0)]
    simp_rw [smul_eq_mul, hswap, gaussianIota_pdf ha hc]
    exact integral_gaussianPDFReal_eq_one _ (by positivity)
  unfold blockLog books
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin n => ℝ)
    (fun k u => exp (gaussianIota a b ρ c (y k,u)))]
  simp [h]

/-- For fixed input the tilt multiplies the marginal observation PDF into
the product of the true conditional observation PDFs. -/
theorem gaussianPacking_density {a b ρ c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {n : ℕ} (x y : Fin n → ℝ) :
    (∏ k, gaussianPDFReal 0 (b^2).toNNReal (y k)) *
      exp (blockLog (gaussianIota a b ρ c) (y,x)) =
    ∏ k, gaussianPDFReal (b*(ρ*(x k/a))) ((b*c)^2).toNNReal (y k) := by
  unfold blockLog
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => gaussianIota_pdf hb hc a ρ (x k) (y k)

/-- Ideal Gaussian packing for each transmitted row, including the
probability normalization of the joint codebook/observation law. -/
theorem gaussianPacking_error {a b ρ c : ℝ} (ha : 0 < a) (_hb : 0 < b) (hc : 0 < c)
    (hr : c^2 = 1-ρ^2) (n m l : ℕ) (i : Fin m × Fin l) (τ : ℝ) :
    let f := blockLog (n := n) (gaussianIota a b ρ c)
    let μ := books (normalSD a) n
    let ν := books (normalSD b) n
    let P := idealPackingLaw μ ν f i
    IsProbabilityMeasure P ∧ P (packingError f i (n*τ)) ≤
      (∫⁻ p in {p | f p ≤ n*τ}, ENNReal.ofReal (exp (f p)) ∂ν.prod μ) +
        (m : ℝ≥0∞) * l * ENNReal.ofReal (exp (-(n*τ))) := by
  intro f μ ν P
  have hf : Measurable f := by unfold f blockLog gaussianIota; fun_prop
  have hn := gaussianPacking_normalized (n := n) (b := b) ha hc hr
  refine ⟨idealPackingLaw_probability ν hf hn i, ?_⟩
  simpa only [Fintype.card_fin] using idealPackingLaw_error ν hf hn i (n*τ)

run_cmd do
  for result in #[``idealPackingLaw_true, ``idealPackingLaw_probability, ``idealPackingLaw_rival,
      ``idealPackingLaw_error, ``gaussianPacking_normalized, ``gaussianPacking_density, ``gaussianPacking_error] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
