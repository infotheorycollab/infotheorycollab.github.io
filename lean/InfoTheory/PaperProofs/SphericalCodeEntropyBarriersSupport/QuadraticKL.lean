import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.QuadraticTransfer

/-!
# Proposition 2. A quadratic KL converse

The proof uses the radial Gaussian transport from Theorem 4(a) and a
likelihood-ratio law of large numbers before gluing. There is no assumption of
finite KL in the converse. The forward bound is uniform over all laws with
sufficiently small KL in the dimension under consideration.
-/
namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory InformationTheory Real Set
open scoped ENNReal InnerProductSpace Topology ProbabilityTheory
noncomputable section
variable {n : ℕ}

private theorem transport_test {a s b : ℝ} (ha : 0 < a) (ha' : a < 1/2)
    (G P : Measure (Euc n)) [IsProbabilityMeasure G] [IsProbabilityMeasure P]
    (hu : ∀ᵐ x ∂P, ‖x‖ = 1) (hw : HasW2SqLe P G (a^2/8))
    (Q : Measure (Euc n × Euc n)) (hQ : IsCoupling G G Q)
    (ht : Q.real {z | a/2 ≤ |⟪z.1,z.2⟫_ℝ - (s+2*a)|} < 1/8)
    (hc : ∀ g : Euc n × Euc n → ℝ≥0∞, Measurable g → (∀ z, g z ≤ 1) →
        (∫⁻ z, g z ∂Q) ≤ ENNReal.ofReal (exp (n*b)) *
          (∫⁻ z, g z ∂(G.prod G)) + ENNReal.ofReal (1/8)) :
    1/12 ≤ exp (n*b) * (P.prod P (conflict s)).toReal := by
  obtain ⟨γ,⟨hγ,hfst,hsnd⟩,hi,he⟩ := hasW2SqLe_symm hw
  have := hQ.1
  let κ := γ.condKernel
  have hdis : G ⊗ₘ κ = γ := by
    rw [← hfst]
    exact Measure.IsCondKernel.disintegrate
  let K := κ ∥ₖ κ
  let ν := Q ⊗ₘ K
  let X := fun z : (Euc n × Euc n) × (Euc n × Euc n) => z.2.1
  let Y := fun z : (Euc n × Euc n) × (Euc n × Euc n) => z.2.2
  let Z := fun z : (Euc n × Euc n) × (Euc n × Euc n) => z.1.1
  let W := fun z : (Euc n × Euc n) × (Euc n × Euc n) => z.1.2
  have hx : ν.map (fun z => (Z z,X z)) = γ := by
    exact (fst_fst_compProd_parallelComp Q κ).trans (by rw [hQ.2.1,hdis])
  have hy : ν.map (fun z => (W z,Y z)) = γ := by
    exact (snd_snd_compProd_parallelComp Q κ).trans (by rw [hQ.2.2,hdis])
  let e := ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ
  have hp (U V : (Euc n × Euc n) × (Euc n × Euc n) → Euc n)
      (hm : Measurable (fun z => (U z,V z))) (hl : ν.map (fun z => (U z,V z)) = γ) :
      (∀ᵐ z ∂ν, ‖V z‖ = 1) ∧ Integrable (fun z => ‖V z - U z‖ ^ 2) ν ∧
      (∫ z, ‖V z - U z‖ ^ 2 ∂ν) = e := by
    have h1 : MeasurePreserving (fun z => (U z,V z)) ν γ := ⟨hm,hl⟩
    have h2 : MeasurePreserving Prod.snd γ P := ⟨measurable_snd,hsnd⟩
    refine ⟨(h2.comp h1).quasiMeasurePreserving.ae hu,?_,?_⟩
    · simp_rw [norm_sub_rev (V _) (U _)]
      exact h1.integrable_comp_of_integrable hi
    · simp_rw [norm_sub_rev (V _) (U _)]
      unfold e
      rw [← hl,integral_map hm.aemeasurable
        (by fun_prop : Continuous (fun z : Euc n × Euc n => ‖z.1 - z.2‖ ^ 2)).aestronglyMeasurable]
  obtain ⟨huX,hiX,heX⟩ := hp Z X (by unfold Z X; fun_prop) hx
  obtain ⟨huY,hiY,heY⟩ := hp W Y (by unfold W Y; fun_prop) hy
  let A := {z | 3*a/2 ≤ |⟪X z,Y z⟫_ℝ - ⟪Z z,W z⟫_ℝ|}
  let B := {z : Euc n × Euc n | a/2 ≤ |⟪z.1,z.2⟫_ℝ - (s+2*a)|}
  have hA : ν.real A ≤ 2/3 := by
    refine (inner_perturbation_probability ν X Y Z W huX huY hiX hiY heX heY
      (by positivity : 0 < 3*a/2) (by linarith)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    change e ≤ a^2/8 at he
    linarith only [he]
  have hB : ν.real (Prod.fst ⁻¹' B) < 1/8 := by
    have hm : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
    rw [measureReal_def,← Measure.map_apply measurable_fst hm]
    have hf : ν.map Prod.fst = Q := Measure.fst_compProd Q K
    rw [hf]
    exact ht
  have hconf : MeasurableSet (conflict (E := Euc n) s) :=
    measurableSet_lt measurable_const (by fun_prop)
  have hsub : (Prod.snd ⁻¹' conflict s)ᶜ ⊆ A ∪ (Prod.fst ⁻¹' B) := by
    intro z hz
    change ¬ s < ⟪X z,Y z⟫_ℝ at hz
    by_contra h
    have h1 := (abs_lt.mp (lt_of_not_ge (show ¬ 3*a/2 ≤ |⟪X z,Y z⟫_ℝ - ⟪Z z,W z⟫_ℝ| from
      fun h' => h (Or.inl h')))).1
    have h2 := (abs_lt.mp (lt_of_not_ge (show ¬ a/2 ≤ |⟪Z z,W z⟫_ℝ - (s+2*a)| from
      fun h' => h (Or.inr h')))).1
    linarith
  have hlow : 5/24 ≤ ν.real (Prod.snd ⁻¹' conflict s) := by
    have h := (measureReal_mono (μ := ν) hsub).trans (measureReal_union_le _ _)
    rw [measureReal_compl (measurable_snd hconf),probReal_univ] at h
    linarith only [h,hA,hB]
  have hupper : ν (Prod.snd ⁻¹' conflict s) ≤ ENNReal.ofReal (exp (n*b)) *
      (P.prod P (conflict s)) + ENNReal.ofReal (1/8) := by
    have hprod : ((G.prod G) ⊗ₘ K).map Prod.snd = P.prod P := by
      rw [show K = κ ∥ₖ κ from rfl,snd_compProd_parallelComp G G κ κ,hdis,hsnd]
    have heq : (Prod.snd ⁻¹' conflict s : Set ((Euc n × Euc n) × (Euc n × Euc n))) =
        Set.univ ×ˢ conflict s := by ext z; simp
    unfold ν
    rw [← hprod,Measure.map_apply measurable_snd hconf,heq,
      Measure.compProd_apply_prod MeasurableSet.univ hconf,
      Measure.compProd_apply_prod MeasurableSet.univ hconf,setLIntegral_univ,setLIntegral_univ]
    exact hc _ (K.measurable_coe hconf) (fun _ => prob_le_one)
  have ht' := ENNReal.toReal_mono (by finiteness) hupper
  rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at ht'
  rw [measureReal_def] at hlow
  linarith only [ht',hlow]

/-- A uniform eventual estimate with a little slack in the KL threshold.
The additional slack is used to cover the non-strict limsup premise. -/
theorem quadratic_uniform {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (ha' : a < (1-s)/2)
    (hT1 : Theorem1CitedInputs) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : GaussianRadialModel n), G.gamma = stdGaussianEuc n →
    ∀ (P : Measure (Euc n)), IsProbabilityMeasure P → (∀ᵐ x ∂P, ‖x‖ = 1) →
    klDiv P G.sigma ≤ ENNReal.ofReal (n*(a^2/30)) →
    conflictRate n s P ≤ gaussianRate (s+2*a) + (s+2*a)*a := by
  let r := s+2*a
  let b := gaussianRate r + r*a/2
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := by unfold r; linarith
  have hb : gaussianRate r < b := lt_add_of_pos_right _ (by positivity)
  have ht (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  filter_upwards [gaussian_pair_transfer hr hr1 (by positivity : 0 < a/2) hb hT1,
    eventually_ge_atTop (2 : ℕ),ht (2/(a/20)^2),ht (log 12/(r*a/2))] with n hpair hn hn1 hn2
  intro G hg P hP hu hk
  have hn0 : 0 < (n : ℝ) := by positivity
  have hfin := ne_of_lt (hk.trans_lt ENNReal.ofReal_lt_top)
  let δ := (klDiv P G.sigma).toReal / n
  have hd : δ ≤ a^2/30 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact (div_le_iff₀' hn0).mpr h
  have h1 : √(2/(n : ℝ)) ≤ a/20 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,(div_le_iff₀' hn0).mpr ((div_le_iff₀ (by positivity)).mp hn1)⟩
  have h2 : √(2*δ) ≤ 3*a/10 := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hw : HasW2SqLe P G.gamma (a^2/8) := by
    refine hasW2SqLe_mono (theorem_4a_radial_w2_bound hn G P hu hfin) ?_
    change (√(2 / (n : ℝ)) + √(2*δ))^2 ≤ a^2/8
    refine (pow_le_pow_left₀ (by positivity) (add_le_add h1 h2) 2).trans ?_
    nlinarith
  obtain ⟨Q,hQ,hdev,htran⟩ := hpair
  have := G.hGammaProb
  rw [← hg] at hQ htran
  have htest := transport_test (s := s) (b := b) ha (by linarith) G.gamma P hu hw Q hQ hdev htran
  have hp := ENNReal.toReal_pos (conflict_pos_of_unit P hs.le (by linarith) hu).ne' (measure_ne_top _ _)
  have hl := Real.log_le_log (by norm_num) htest
  rw [Real.log_div one_ne_zero (by norm_num),Real.log_one,
    Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp] at hl
  have hlog := (div_le_iff₀ (by positivity : 0 < r*a/2)).mp hn2
  unfold conflictRate
  rw [div_le_iff₀ hn0]
  change _ ≤ (gaussianRate r + r*a)*n
  unfold b at hl
  linarith only [hl,hlog]

/-- Proposition 2, first display. Both the extended-real KL limsup and
the real-valued rate limsup use their eventual upper-bound formulation. -/
theorem proposition_2_quadratic_kl_rate {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (ha' : a < (1-s)/2)
    (G : ∀ n, 2 ≤ n → GaussianRadialModel n)
    (hg : ∀ n (hn : 2 ≤ n), (G n hn).gamma = stdGaussianEuc n)
    (P : ∀ n, Measure (Euc n)) [∀ n, IsProbabilityMeasure (P n)]
    (hu : ∀ n, 2 ≤ n → ∀ᵐ x ∂(P n), ‖x‖ = 1)
    (hk : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      klDiv (P n) (G n hn).sigma ≤ ENNReal.ofReal (n*(a^2/32 + ε)))
    (hT1 : Theorem1CitedInputs) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, conflictRate n s (P n) ≤
      gaussianRate (s+2*a) + (s+2*a)*a + ε := by
  intro ε he
  filter_upwards [quadratic_uniform hs ha ha' hT1,eventually_ge_atTop (2 : ℕ),
    hk (a^2/30 - a^2/32) (by nlinarith)] with n h hn hd
  have hkl := hd hn
  rw [show a^2/32 + (a^2/30 - a^2/32) = a^2/30 by ring] at hkl
  exact (h (G n hn) (hg n hn) _ inferInstance (hu n hn) hkl).trans (le_add_of_nonneg_right he.le)

/-- Proposition 2, second display. The stated lower bound in fact holds
eventually, with no loss, including when the divergence is infinite. -/
theorem proposition_2_quadratic_kl_converse {s γ : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hγ : 0 < γ)
    (G : ∀ n, 2 ≤ n → GaussianRadialModel n)
    (hg : ∀ n (hn : 2 ≤ n), (G n hn).gamma = stdGaussianEuc n)
    (P : ∀ n, Measure (Euc n)) [∀ n, IsProbabilityMeasure (P n)]
    (hu : ∀ n, 2 ≤ n → ∀ᵐ x ∂(P n), ‖x‖ = 1)
    (hrate : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, gaussianRate s + γ - ε ≤ conflictRate n s (P n))
    (hT1 : Theorem1CitedInputs) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      ENNReal.ofReal (n*((min ((1-s)/4) (γ/(2*rateLipConst s+1)))^2/32)) ≤
        klDiv (P n) (G n hn).sigma := by
  let L := rateLipConst s
  let a := min ((1-s)/4) (γ/(2*L+1))
  have h0 : 0 < 1-s := by linarith
  have hL : 0 < L := by unfold L rateLipConst; positivity
  have ha : 0 < a := by unfold a; positivity
  have h1 : a ≤ (1-s)/4 := min_le_left _ _
  have ha' : a < (1-s)/2 := by linarith
  have h2 : (2*L+1)*a ≤ γ := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  let B := gaussianRate (s+2*a) + (s+2*a)*a
  have hB : B < gaussianRate s + γ := by
    have hl := gaussianRate_add_le_lip hs hs1 (by positivity : 0 ≤ 2*a) (by linarith)
    have h3 : (s+2*a)*a < a := mul_lt_of_lt_one_left ha (by linarith)
    unfold B
    unfold L at h2
    linarith only [hl,h2,h3]
  filter_upwards [quadratic_uniform hs ha ha' hT1,
    hrate ((gaussianRate s+γ-B)/2) (by linarith)] with n h hr hn
  by_contra! hbad
  have hk : klDiv (P n) (G n hn).sigma ≤ ENNReal.ofReal (n*(a^2/30)) :=
    hbad.le.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (show a^2/32 ≤ a^2/30 by nlinarith) (Nat.cast_nonneg n)))
  have hle : conflictRate n s (P n) ≤ B := h _ (hg n hn) _ inferInstance (hu n hn) hk
  linarith only [hle,hB,hr]

end
open Lean in
run_cmd do
  for name in #[``quadratic_uniform,``proposition_2_quadratic_kl_rate,
      ``proposition_2_quadratic_kl_converse] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
