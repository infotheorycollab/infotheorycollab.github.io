import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CritUpper

/-!
# Theorem 6(1): the critical high-privacy scale
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology MeasureTheory WithLp ProbabilityTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ}

lemma critVal_nonneg (j : Fin k) (a : ℝ) : 0 ≤ critVal j a := integral_nonneg fun z => Real.log_nonneg (by
  have : 0 ≤ ∑ i ∈ Finset.univ.erase j, Real.exp (-a + Real.sqrt a * (z.ofLp i - z.ofLp j)) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  linarith)

/-! ### The conditional entropy `H(J | √a e_J + Z)` -/

/-- Posterior of `J ~ Unif([k])` given `Y = √a e_J + Z = y`, by Bayes' rule with the standard Gaussian density. -/
noncomputable def postJ (a : ℝ) (y : EuclideanSpace ℝ (Fin k)) (j : Fin k) : ℝ :=
  Real.exp (-(∑ i, (y.ofLp i - Real.sqrt a * (if i = j then 1 else 0)) ^ 2) / 2) /
    ∑ j', Real.exp (-(∑ i, (y.ofLp i - Real.sqrt a * (if i = j' then 1 else 0)) ^ 2) / 2)

/-- `H(J | √a e_J + Z)` in nats. -/
noncomputable def HJ (k : ℕ) (a : ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j : Fin k, ∫ y, shannonEntropyNat (postJ a y) ∂(gN (fun i => Real.sqrt a * (if i = j then 1 else 0)) 1)

lemma postJ_eq (a : ℝ) (y : EuclideanSpace ℝ (Fin k)) : postJ a y = sm fun i => Real.sqrt a * y.ofLp i := by
  have h : ∀ j : Fin k, Real.exp (-(∑ i, (y.ofLp i - Real.sqrt a * (if i = j then 1 else 0)) ^ 2) / 2) =
      Real.exp (-(∑ i, y.ofLp i ^ 2) / 2 - Real.sqrt a ^ 2 / 2) * Real.exp (Real.sqrt a * y.ofLp j) := by
    intro j
    rw [← Real.exp_add]; congr 1
    have : ∑ i, (y.ofLp i - Real.sqrt a * (if i = j then 1 else 0)) ^ 2 =
        ∑ i, y.ofLp i ^ 2 + (Real.sqrt a ^ 2 - 2 * Real.sqrt a * y.ofLp j) := by
      have e : ∀ i, (y.ofLp i - Real.sqrt a * (if i = j then 1 else 0)) ^ 2 =
          y.ofLp i ^ 2 + if i = j then Real.sqrt a ^ 2 - 2 * Real.sqrt a * y.ofLp i else 0 := fun i => by split_ifs <;> ring
      simp only [e, Finset.sum_add_distrib]; simp
    rw [this]; ring
  funext j
  unfold postJ sm Zs
  simp only [h]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

lemma integral_scaled {a : ℝ} (ha : 0 ≤ a) (j : Fin k) {F : (Fin k → ℝ) → ℝ} (hF : Continuous F) :
    ∫ y, F (fun i => Real.sqrt a * y.ofLp i) ∂(gN (fun i => Real.sqrt a * (if i = j then 1 else 0)) 1) =
      ∫ z, F z.ofLp ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) := by
  have h2 := gN_map Matrix.PosSemidef.one (Real.sqrt a • (1 : Matrix (Fin k) (Fin k) ℝ)) (fun i => Real.sqrt a * (if i = j then 1 else 0)) 0
  have e2 : (Real.sqrt a • (1 : Matrix (Fin k) (Fin k) ℝ)) * 1 * (Real.sqrt a • (1 : Matrix (Fin k) (Fin k) ℝ))ᵀ = a • 1 := by
    simp [smul_smul, Real.mul_self_sqrt ha]
  have e3 : (Real.sqrt a • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ (fun i => Real.sqrt a * (if i = j then (1:ℝ) else 0)) + 0 =
      fun i => a * (if i = j then 1 else 0) := by
    funext i; simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero]
    rw [← mul_assoc, Real.mul_self_sqrt ha]
  have e4 : ∀ v : Fin k → ℝ, (Real.sqrt a • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ v + 0 = fun i => Real.sqrt a * v i := fun v => by
    funext i; simp [Matrix.smul_mulVec]
  rw [e2, e3] at h2
  simp only [e4] at h2
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin k) => (toLp 2 (fun i => Real.sqrt a * x.ofLp i) : EuclideanSpace ℝ (Fin k)) :=
    ((PiLp.continuous_toLp 2 _).comp (by fun_prop)).measurable
  rw [← h2]
  exact (integral_map hm.aemeasurable (hF.comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable).symm

lemma iso_term (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) (j : Fin k) :
    ∫ z, Hs z.ofLp ∂(gN (fun l => (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l j - (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l l / 2) (a • 1)) =
      ∫ z, Hs z.ofLp ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) := by
  have h1 := integral_invariant (A := a • (1 : Matrix (Fin k) (Fin k) ℝ)) (Matrix.PosSemidef.one.smul ha) (le_refl (0:ℝ))
    (fun i => a * (if i = j then 1 else 0)) (-(a / 2)) (F := Hs) (continuous_Hs hk).measurable Hs_add_const
  rw [zero_smul, add_zero] at h1
  have e1 : (fun i => a * (if i = j then (1:ℝ) else 0) + -(a / 2)) = fun l =>
      (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l j - (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l l / 2 := by
    funext l; simp [Matrix.one_apply]; ring
  rwa [e1] at h1

lemma HJ_term (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) (j : Fin k) :
    ∫ y, shannonEntropyNat (postJ a y) ∂(gN (fun i => Real.sqrt a * (if i = j then 1 else 0)) 1) =
      ∫ z, Hs z.ofLp ∂(gN (fun i => a * (if i = j then 1 else 0)) (a • (1 : Matrix (Fin k) (Fin k) ℝ))) := by
  rw [← integral_scaled ha j (F := Hs) (continuous_Hs hk)]
  simp only [postJ_eq, Hs]

theorem HJ_eq (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) (j₀ : Fin k) : HJ k a = critVal j₀ a := by
  rw [← (crit_values hk ha j₀).1]
  have h : ∀ j : Fin k, ∫ y, shannonEntropyNat (postJ a y) ∂(gN (fun i => Real.sqrt a * (if i = j then 1 else 0)) 1) =
      ∫ z, Hs z.ofLp ∂(gN (fun l => (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l j - (a • (1 : Matrix (Fin k) (Fin k) ℝ)) l l / 2) (a • 1)) :=
    fun j => (HJ_term hk ha j).trans (iso_term hk ha j).symm
  unfold HJ
  simp only [h]
  rfl

/-! ### Compactness and the converse -/

section Seq
variable {N : ℕ → ℕ} {ε : ℕ → ℝ} {τ : ℝ}

lemma delta_tendsto (hN : Tendsto N atTop atTop) (hτ : Tendsto (fun j => Real.sqrt (N j) * (Real.exp (ε j) - 1)) atTop (𝓝 τ)) :
    Tendsto (fun j => Real.exp (ε j) - 1) atTop (𝓝 0) := by
  have hs := tendsto_sqrt_natCast hN
  have h1 := (tendsto_inv_atTop_zero.comp hs).mul hτ
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 0] with j hj
  simp only [Function.comp]; rw [← mul_assoc, inv_mul_cancel₀ hj.ne', one_mul]

lemma b_tendsto (hτ : Tendsto (fun j => Real.sqrt (N j) * (Real.exp (ε j) - 1)) atTop (𝓝 τ)) :
    Tendsto (fun j => (N j : ℝ) * (Real.exp (ε j) - 1) ^ 2) atTop (𝓝 (τ ^ 2)) := by
  refine (hτ.pow 2).congr fun j => ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Limits of score covariances are centred, positive semidefinite and of trace at most `M_k`; along a convergent
subsequence the vertex-prior risk converges. -/
theorem crit_extract (hk : 2 ≤ k) (hN : Tendsto N atTop atTop) (hε : ∀ j, 0 < ε j)
    (hτ : Tendsto (fun j => Real.sqrt (N j) * (Real.exp (ε j) - 1)) atTop (𝓝 τ)) {β : ℕ → Type} [∀ j, Fintype (β j)]
    (Q : ∀ j, DMC (Fin k) (β j)) (hQ : ∀ j, IsEpsLDP (ε j) (Q j)) :
    ∃ (ψ : ℕ → ℕ) (G : Matrix (Fin k) (Fin k) ℝ), StrictMono ψ ∧
      Tendsto (fun j => GM (Q (ψ j)) (Real.exp (ε (ψ j)) - 1)) atTop (𝓝 G) ∧ (τ ^ 2 • G).PosSemidef ∧
      (∀ i, ∑ j, (τ ^ 2 • G) i j = 0) ∧ (τ ^ 2 • G).trace ≤ ((k:ℝ) - 1) * (critC k * τ ^ 2) ∧
      Tendsto (fun j => vBayes (Q (ψ j)) (Real.exp (ε (ψ j)) - 1) (N (ψ j))) atTop (𝓝 (condEnt (τ ^ 2 • G))) := by
  have hk1 : 1 ≤ k := by omega
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hK : IsCompact (Set.pi univ fun _ => Set.pi univ fun _ => Icc (-1) 1 : Set (Fin k → Fin k → ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨G₀, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := fun j r c => GM (Q j) (Real.exp (ε j) - 1) r c)
    fun j r _ c _ => abs_le.mp (GM_abs_le hk1 (hε j) (hQ j) r c)
  obtain ⟨G, hGG⟩ : ∃ G : Matrix (Fin k) (Fin k) ℝ, G = G₀ := ⟨G₀, rfl⟩
  subst hGG
  have hlim' : Tendsto (fun j => GM (Q (ψ j)) (Real.exp (ε (ψ j)) - 1)) atTop (𝓝 (G : Matrix (Fin k) (Fin k) ℝ)) := hlim
  have hent : ∀ r c, Tendsto (fun j => GM (Q (ψ j)) (Real.exp (ε (ψ j)) - 1) r c) atTop (𝓝 (G r c)) := fun r c =>
    ((continuous_apply_apply r c).tendsto G).comp hlim
  have hpsd : (G : Matrix (Fin k) (Fin k) ℝ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext r c
      have h1 := hent c r
      have h2 : Tendsto (fun j => GM (Q (ψ j)) (Real.exp (ε (ψ j)) - 1) c r) atTop (𝓝 (G r c)) :=
        (hent r c).congr fun j => by simp only [GM, Matrix.of_apply]; exact Finset.sum_congr rfl fun y _ => by ring
      simpa using tendsto_nhds_unique h1 h2
    · have h1 : Tendsto (fun j => star x ⬝ᵥ GM (Q (ψ j)) (Real.exp (ε (ψ j)) - 1) *ᵥ x) atTop
          (𝓝 (star x ⬝ᵥ (G : Matrix (Fin k) (Fin k) ℝ) *ᵥ x)) :=
        ((continuous_const.dotProduct (Continuous.matrix_mulVec continuous_id continuous_const)).tendsto
          (G : Matrix (Fin k) (Fin k) ℝ)).comp hlim'
      exact ge_of_tendsto' h1 fun j => (GM_posSemidef _ _).dotProduct_mulVec_nonneg x
  have hrow : ∀ i, ∑ j, G i j = 0 := fun i => by
    refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun j _ => hent i j) ?_
    simp only [GM_row hk1]; exact tendsto_const_nhds
  have htr : (G : Matrix (Fin k) (Fin k) ℝ).trace ≤ criticalMk k := by
    have h1 : Tendsto (fun j => (GM (Q (ψ j)) (Real.exp (ε (ψ j)) - 1)).trace) atTop (𝓝 (G : Matrix (Fin k) (Fin k) ℝ).trace) :=
      tendsto_finsetSum Finset.univ fun j _ => hent j j
    exact le_of_tendsto' h1 fun j => trace_GM_le hk1 (hε _) (hQ _)
  have hA := hpsd.smul (sq_nonneg τ)
  refine ⟨ψ, G, hψ, hlim', hA, fun i => ?_, ?_, ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (congrArg _ (hrow i)).trans (mul_zero _)
  · rw [Matrix.trace_smul, smul_eq_mul]
    have : ((k:ℝ) - 1) * (critC k * τ ^ 2) = τ ^ 2 * criticalMk k := by
      unfold critC; have : (k:ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left htr (sq_nonneg _)
  · exact vBayes_tendsto hk1 (hN.comp hψ.tendsto_atTop) (fun j => hε _) (hτ.comp hψ.tendsto_atTop) (Q := fun j => Q (ψ j))
      (fun j => hQ _) hA (((b_tendsto hτ).comp hψ.tendsto_atTop).smul hlim')

/-- **Uniform converse at the critical scale.** -/
theorem crit_lower (hcite : GaussianMIDerivatives) (hk : 2 ≤ k) (hN : Tendsto N atTop atTop) (hε : ∀ j, 0 < ε j)
    (hτ : Tendsto (fun j => Real.sqrt (N j) * (Real.exp (ε j) - 1)) atTop (𝓝 τ)) (j₀ : Fin k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (m : ℕ) (Q : DMC (Fin k) (Fin m)), IsEpsLDP (ε j) Q →
      critVal j₀ (critC k * τ ^ 2) - η ≤ vBayes Q (Real.exp (ε j) - 1) (N j) := by
  by_contra hcon
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.mp hcon)
  push Not at h1
  choose m Q hQ hlt using h1
  obtain ⟨ψ, G, hψ, -, hA, hrow, htr, hlim⟩ := crit_extract hk (hN.comp hφ.tendsto_atTop) (fun j => hε (φ j))
    (hτ.comp hφ.tendsto_atTop) Q hQ
  have ha : 0 ≤ critC k * τ ^ 2 := mul_nonneg (critC_pos hk).le (sq_nonneg _)
  have h2 := (condEnt_opt hcite hk ha hA hrow htr).1
  rw [(crit_values (by omega) ha j₀).1] at h2
  have h3 := le_of_tendsto' hlim fun j => (hlt (ψ j)).le
  linarith

lemma vBayes_le_ev (hk : 1 ≤ k) (hN : Tendsto N atTop atTop) (hε : ∀ j, 0 < ε j)
    (hτ : Tendsto (fun j => Real.sqrt (N j) * (Real.exp (ε j) - 1)) atTop (𝓝 τ)) :
    ∀ᶠ j in atTop, ∀ {α : Type} [Fintype α] (Q : DMC (Fin k) α), IsEpsLDP (ε j) Q →
      ENNReal.ofReal (vBayes Q (Real.exp (ε j) - 1) (N j)) ≤ minimaxRisk Q (N j) := by
  filter_upwards [(delta_tendsto hN hτ).eventually_le_const (by norm_num : (0:ℝ) < 1 / 2)] with j hj
  intro α _ Q hQ
  exact vBayes_le hk (hε j) hj hQ (N j)

lemma ennreal_tendsto_of {f : ℕ → ℝ≥0∞} {c : ℝ} (hl : ∀ η > 0, ∀ᶠ j in atTop, ENNReal.ofReal (c - η) ≤ f j)
    (hu : ∀ η > 0, ∀ᶠ j in atTop, f j ≤ ENNReal.ofReal (c + η)) : Tendsto f atTop (𝓝 (ENNReal.ofReal c)) := by
  have cont : ∀ s : ℝ, Tendsto (fun η : ℝ => ENNReal.ofReal (c + s * η)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal c)) := by
    intro s
    have : Tendsto (fun η : ℝ => c + s * η) (𝓝 0) (𝓝 (c + s * 0)) := (tendsto_id.const_mul s).const_add c
    rw [mul_zero, add_zero] at this
    exact ((ENNReal.continuous_ofReal.tendsto c).comp this).mono_left nhdsWithin_le_nhds
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := (cont (-1)).eventually_const_lt hx
    obtain ⟨η, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    filter_upwards [hl η h3] with j hj
    refine lt_of_lt_of_le ?_ hj
    simpa [sub_eq_add_neg] using h2
  · have h1 := (cont 1).eventually_lt_const hx
    obtain ⟨η, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    filter_upwards [hu η h3] with j hj
    refine lt_of_le_of_lt hj ?_
    simpa using h2

/-- Attainment characterization along an arbitrary sample-size sequence. -/
theorem crit_attain_iff (hcite : GaussianMIDerivatives) (hk : 2 ≤ k) (hN : Tendsto N atTop atTop) (hε : ∀ j, 0 < ε j)
    (hτ : Tendsto (fun j => Real.sqrt (N j) * (Real.exp (ε j) - 1)) atTop (𝓝 τ)) (j₀ : Fin k)
    (ha : critC k * τ ^ 2 ≤ 2 * Real.log 2) {β : ℕ → Type} [∀ j, Fintype (β j)]
    (Q : ∀ j, DMC (Fin k) (β j)) (hQ : ∀ j, IsEpsLDP (ε j) (Q j)) :
    (Tendsto (fun j => GM (Q j) (Real.exp (ε j) - 1)) atTop (𝓝 (critC k • cenP k)) →
      ∀ η > 0, ∀ᶠ j in atTop, minimaxRisk (Q j) (N j) ≤ ENNReal.ofReal (critVal j₀ (critC k * τ ^ 2) + η)) ∧
    (0 < τ → Tendsto (fun j => minimaxRisk (Q j) (N j)) atTop (𝓝 (ENNReal.ofReal (critVal j₀ (critC k * τ ^ 2)))) →
      Tendsto (fun j => GM (Q j) (Real.exp (ε j) - 1)) atTop (𝓝 (critC k • cenP k))) := by
  have ha0 : 0 ≤ critC k * τ ^ 2 := mul_nonneg (critC_pos hk).le (sq_nonneg _)
  constructor
  · intro hG η hη
    refine crit_upper (by omega) hN hε hτ hQ ha0 ha j₀ ?_ hη
    have := (b_tendsto hτ).smul hG
    rwa [smul_smul, mul_comm (τ ^ 2)] at this
  · intro hτ0 hR
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ψ, G, hψ, hGl, hA, hrow, htr, hlim⟩ := crit_extract hk (hN.comp hns) (fun j => hε (ns j)) (hτ.comp hns)
      (fun j => Q (ns j)) fun j => hQ (ns j)
    refine ⟨ψ, ?_⟩
    have hle : condEnt (τ ^ 2 • G) ≤ critVal j₀ (critC k * τ ^ 2) := by
      have h1 : Tendsto (fun j => (minimaxRisk (Q (ns (ψ j))) (N (ns (ψ j)))).toReal) atTop (𝓝 (critVal j₀ (critC k * τ ^ 2))) := by
        have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (hR.comp (hns.comp hψ.tendsto_atTop))
        rwa [ENNReal.toReal_ofReal (critVal_nonneg _ _)] at this
      refine le_of_tendsto_of_tendsto hlim h1 ?_
      have h2 := (hns.comp hψ.tendsto_atTop).eventually (vBayes_le_ev (by omega : 1 ≤ k) hN hε hτ)
      have h3 := (hns.comp hψ.tendsto_atTop).eventually (hR.eventually_lt_const (ENNReal.ofReal_lt_top))
      filter_upwards [h2, h3] with j hj hj3
      exact (ENNReal.ofReal_le_iff_le_toReal hj3.ne).mp (hj (Q (ns (ψ j))) (hQ _))
    have heq : τ ^ 2 • G = (critC k * τ ^ 2) • cenP k := by
      by_contra hne
      have := (condEnt_opt hcite hk ha0 hA hrow htr).2 hne
      rw [(crit_values (by omega) ha0 j₀).1] at this; linarith
    have hG : G = critC k • cenP k := by
      have h1 := congrArg (fun M => (τ ^ 2)⁻¹ • M) heq
      simp only [smul_smul] at h1
      have h2 : (τ ^ 2)⁻¹ * (critC k * τ ^ 2) = critC k := by field_simp
      rwa [inv_mul_cancel₀ (pow_pos hτ0 2).ne', one_smul, h2] at h1
    rw [← hG]; exact hGl

end Seq

/-- Uniform half-subset layers have isotropic limiting scores. -/
lemma half_GM_tendsto (hk : 2 ≤ k) {s : ℕ} (hs : IsHalf k s) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hδ : Tendsto (fun n => Real.exp (ε n) - 1) atTop (𝓝 0)) :
    Tendsto (fun n => GM (ssCh (by omega : 1 ≤ k) (hs.range hk).2.le (hε n)) (Real.exp (ε n) - 1)) atTop (𝓝 (critC k • cenP k)) := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  simp only [GM_ssCh_eq hk (hs.range hk).2.le (hε _)]
  have hc : (s:ℝ) * (k - s) / (k * (k - 1)) = critC k := by
    unfold critC; rw [← hs.prod hk, div_div]
  rw [hc]
  refine Tendsto.smul_const ?_ _
  have h1 : Tendsto (fun n => (1 + (Real.exp (ε n) - 1) * ((s:ℝ) / k)) ^ 2) atTop (𝓝 ((1 + 0 * ((s:ℝ) / k)) ^ 2)) :=
    ((hδ.mul_const _).const_add 1).pow 2
  have h2 := (tendsto_const_nhds (x := critC k)).div h1 (by norm_num)
  have e : critC k / (1 + 0 * ((s:ℝ) / k)) ^ 2 = critC k := by norm_num
  rw [e] at h2; exact h2

/-- **Theorem 6(1): the critical scale `√n (e^{ε_n} - 1) → τ` with `a = c_k τ² ≤ 2 log 2`.** -/
theorem critical_scale (hcite : GaussianMIDerivatives) (hk : 2 ≤ k) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) {τ : ℝ}
    (hτ : Tendsto (fun n : ℕ => Real.sqrt n * (Real.exp (ε n) - 1)) atTop (𝓝 τ)) (ha : critC k * τ ^ 2 ≤ 2 * Real.log 2)
    (j₀ : Fin k) :
    HJ k (critC k * τ ^ 2) = critVal j₀ (critC k * τ ^ 2) ∧
    Tendsto (fun n => ldpRisk k (ε n) n) atTop (𝓝 (ENNReal.ofReal (HJ k (critC k * τ ^ 2)))) ∧
    Tendsto (fun n => ssRisk k (ε n) n) atTop (𝓝 (ENNReal.ofReal (HJ k (critC k * τ ^ 2)))) ∧
    (∀ (s : ℕ) (hs : IsHalf k s), Tendsto (fun n => minimaxRisk (ssCh (by omega : 1 ≤ k) (hs.range hk).2.le (hε n)) n) atTop
      (𝓝 (ENNReal.ofReal (HJ k (critC k * τ ^ 2))))) ∧
    (0 < τ → ∀ (m : ℕ → ℕ) (Q : ∀ n, DMC (Fin k) (Fin (m n))), (∀ n, IsEpsLDP (ε n) (Q n)) →
      (Tendsto (fun n => minimaxRisk (Q n) n) atTop (𝓝 (ENNReal.ofReal (HJ k (critC k * τ ^ 2)))) ↔
        Tendsto (fun n => GM (Q n) (Real.exp (ε n) - 1)) atTop (𝓝 (critC k • cenP k)))) := by
  have ha0 : 0 ≤ critC k * τ ^ 2 := mul_nonneg (critC_pos hk).le (sq_nonneg _)
  have hN : Tendsto (fun n : ℕ => n) atTop atTop := tendsto_id
  have hH := HJ_eq (by omega : 1 ≤ k) ha0 j₀
  rw [hH]
  have hlow : ∀ η > 0, ∀ᶠ n in atTop, ENNReal.ofReal (critVal j₀ (critC k * τ ^ 2) - η) ≤ ldpRisk k (ε n) n := by
    intro η hη
    filter_upwards [crit_lower hcite hk hN hε hτ j₀ hη, vBayes_le_ev (by omega : 1 ≤ k) hN hε hτ] with n h1 h2
    exact le_iInf fun m => le_iInf fun Q => le_iInf fun hQ => (ENNReal.ofReal_le_ofReal (h1 m Q hQ)).trans (h2 Q hQ)
  have hup : ∀ (s : ℕ) (hs : IsHalf k s), ∀ η > 0, ∀ᶠ n in atTop,
      minimaxRisk (ssCh (by omega : 1 ≤ k) (hs.range hk).2.le (hε n)) n ≤ ENNReal.ofReal (critVal j₀ (critC k * τ ^ 2) + η) :=
    fun s hs => (crit_attain_iff hcite hk hN hε hτ j₀ ha (fun n => ssCh (by omega : 1 ≤ k) (hs.range hk).2.le (hε n))
      fun n => ssCh_ldp _ _ (hε n)).1 (half_GM_tendsto hk hs hε (delta_tendsto hN hτ))
  have hss : ∀ n s (hs : IsHalf k s), ssRisk k (ε n) n ≤ minimaxRisk (ssCh (by omega : 1 ≤ k) (hs.range hk).2.le (hε n)) n :=
    fun n s hs => ssRisk_le_ssCh (by omega) (hs.range hk) (hε n) n
  have hhalf : IsHalf k (k / 2) := Or.inl rfl
  refine ⟨rfl, ennreal_tendsto_of hlow fun η hη => ?_, ennreal_tendsto_of (fun η hη => ?_) fun η hη => ?_,
    fun s hs => ennreal_tendsto_of (fun η hη => ?_) (hup s hs), fun hτ0 m Q hQ => ?_⟩
  · filter_upwards [hup _ hhalf η hη] with n hn
    exact (ldpRisk_le_ssRisk (hε n).le n).trans ((hss n _ hhalf).trans hn)
  · filter_upwards [hlow η hη] with n hn using hn.trans (ldpRisk_le_ssRisk (hε n).le n)
  · filter_upwards [hup _ hhalf η hη] with n hn using (hss n _ hhalf).trans hn
  · filter_upwards [hlow η hη] with n hn using hn.trans ((ldpRisk_le_ssRisk (hε n).le n).trans (hss n s hs))
  · have h := crit_attain_iff hcite hk hN hε hτ j₀ ha Q hQ
    refine ⟨h.2 hτ0, fun hG => ennreal_tendsto_of (fun η hη => ?_) (h.1 hG)⟩
    filter_upwards [hlow η hη] with n hn
    exact hn.trans (iInf_le_of_le (m n) (iInf_le_of_le (Q n) (iInf_le _ (hQ n))))

/-! ### Rank-one membership mechanisms -/

/-- Membership mechanism with outputs indexed by `Fin 2`. -/
noncomputable def memF (S : Finset (Fin k)) (ε : ℝ) : DMC (Fin k) (Fin 2) := relabel (memCh S ε) finTwoEquiv

lemma GM_relabel {α β : Type*} [Fintype α] [Fintype β] (Q : DMC (Fin k) α) (e : β ≃ α) (δ : ℝ) : GM (relabel Q e) δ = GM Q δ := by
  ext i j
  simp only [GM, Matrix.of_apply]
  exact e.sum_comp fun y => qu Q y * (vS Q δ y i * vS Q δ y j)

lemma memF_ldp (S : Finset (Fin k)) {ε : ℝ} (hε : 0 ≤ ε) : IsEpsLDP ε (memF S ε) := fun x x' y => memCh_ldp S hε x x' _

lemma memG_ne (hk : 3 ≤ k) (S : Finset (Fin k)) {c : ℝ} (hc : 0 < c) (t : ℝ) (ht : 0 ≤ t) : t • memG S ≠ c • cenP k := by
  have hkr : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨i, j, hij, hm⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin k => decide (i ∈ S)) (by simp; omega)
  intro h
  have h1 := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, memG, Matrix.vecMulVec_apply, cenP, Matrix.of_apply, if_neg hij, smul_eq_mul, zero_sub] at h1
  have hiff : i ∈ S ↔ j ∈ S := by simpa using hm
  have h2 : (if i ∈ S then (1:ℝ) else 0) = if j ∈ S then 1 else 0 := by simp only [hiff]
  rw [h2] at h1
  have h3 := mul_nonneg ht (mul_self_nonneg ((if j ∈ S then (1:ℝ) else 0) - S.card / k))
  have h4 : 0 < c * (1 / (k:ℝ)) := by positivity
  linarith

/-- **Theorem 6(2), final assertion.** For `k ≥ 3` and `|S| = ⌊k/2⌋`, randomized response on the bit `1{x ∈ S}` is
`ε`-LDP, has a rank-one limiting score covariance of trace `M_k`, attains the sharp vanishing-signal coefficient, and is
strictly suboptimal at every critical scale `τ > 0`. -/
theorem membership_mechanism (hcite : GaussianMIDerivatives) (hk : 3 ≤ k) (S : Finset (Fin k)) (hS : S.card = k / 2) :
    (memG S).rank = 1 ∧ (memG S).trace = criticalMk k ∧
    (∀ ε : ℝ, 0 ≤ ε → IsEpsLDP ε (memF S ε)) ∧
    (∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto (fun n => Real.exp (ε n) - 1) atTop (𝓝 0) →
      Tendsto (fun n => GM (memF S (ε n)) (Real.exp (ε n) - 1)) atTop (𝓝 (memG S))) ∧
    (∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto (fun n : ℕ => (n:ℝ) * (Real.exp (ε n) - 1) ^ 2) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (Real.log k - (minimaxRisk (memF S (ε n)) n).toReal) / (n * (Real.exp (ε n) - 1) ^ 2)) atTop
        (𝓝 (criticalMk k / (2 * k)))) ∧
    (∀ (ε : ℕ → ℝ) (τ : ℝ), (∀ n, 0 < ε n) → 0 < τ → Tendsto (fun n : ℕ => Real.sqrt n * (Real.exp (ε n) - 1)) atTop (𝓝 τ) →
      ∃ L : ℝ, HJ k (critC k * τ ^ 2) < L ∧ ENNReal.ofReal L ≤ liminf (fun n => minimaxRisk (memF S (ε n)) n) atTop) := by
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have htr : (memG S).trace = criticalMk k := by
    rw [memG_trace hk1, hS]; exact IsHalf.prod (s := k / 2) hk2 (Or.inl rfl)
  have hG : ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto (fun n => Real.exp (ε n) - 1) atTop (𝓝 0) →
      Tendsto (fun n => GM (memF S (ε n)) (Real.exp (ε n) - 1)) atTop (𝓝 (memG S)) := fun ε hε hδ => by
    simp only [memF, GM_relabel]; exact GM_memCh_tendsto hk1 S hε hδ
  refine ⟨le_antisymm (memG_rank_le S) (Nat.one_le_iff_ne_zero.mpr fun h => ?_), htr, fun ε hε => memF_ldp S hε, hG,
    fun ε hε hb => ?_, fun ε τ hε hτ0 hτ => ?_⟩
  · have h0 : memG S = 0 := by
      have h1 : Module.finrank ℝ (LinearMap.range (memG S).mulVecLin) = 0 := h
      rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h1
      ext i j
      have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single j 1)) i
      simpa using h2
    rw [h0, Matrix.trace_zero] at htr
    exact (criticalMk_bounds hk2).1.ne htr
  · refine (vanishing_attain_iff hk2 hε hb (m := fun _ => 2) (fun n => memF S (ε n)) fun n => memF_ldp S (hε n).le).mpr ?_
    have hδ : Tendsto (fun n => Real.exp (ε n) - 1) atTop (𝓝 0) := by
      have hτ : Tendsto (fun n : ℕ => Real.sqrt n * (Real.exp (ε n) - 1)) atTop (𝓝 0) := by
        have h1 := (Real.continuous_sqrt.tendsto 0).comp hb
        rw [Real.sqrt_zero] at h1
        refine h1.congr fun n => ?_
        have hδ0 : 0 < Real.exp (ε n) - 1 := by linarith [Real.one_lt_exp_iff.mpr (hε n)]
        simp only [Function.comp]; rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ0.le]
      exact delta_tendsto (N := fun n => n) tendsto_id hτ
    have h1 := hG ε hε hδ
    have h2 := (tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => ((continuous_apply_apply j j).tendsto (memG S)).comp h1)
    rw [← htr]; exact h2
  · have ha0 : 0 ≤ critC k * τ ^ 2 := mul_nonneg (critC_pos hk2).le (sq_nonneg _)
    have hN : Tendsto (fun n : ℕ => n) atTop atTop := tendsto_id
    have hGl := hG ε hε (delta_tendsto hN hτ)
    obtain ⟨ψ, G, hψ, hGl', hA, hrow, htrA, -⟩ := crit_extract hk2 hN hε hτ (β := fun _ => Fin 2) (fun n => memF S (ε n))
      fun n => memF_ldp S (hε n).le
    have hGeq : G = memG S := tendsto_nhds_unique hGl' (hGl.comp hψ.tendsto_atTop)
    rw [hGeq] at hA hrow htrA
    have hlt := (condEnt_opt hcite hk2 ha0 hA hrow htrA).2
      (memG_ne hk S (mul_pos (critC_pos hk2) (pow_pos hτ0 2)) (τ ^ 2) (sq_nonneg _))
    have j₀ : Fin k := ⟨0, by omega⟩
    rw [(crit_values hk1 ha0 j₀).1, ← HJ_eq hk1 ha0 j₀] at hlt
    refine ⟨condEnt (τ ^ 2 • memG S), hlt, ?_⟩
    have hv := vBayes_tendsto hk1 hN hε hτ (β := fun _ => Fin 2) (Q := fun n => memF S (ε n)) (fun n => memF_ldp S (hε n).le) hA
      ((b_tendsto hτ).smul hGl)
    have hv2 := (ENNReal.continuous_ofReal.tendsto _).comp hv
    rw [← hv2.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [vBayes_le_ev hk1 hN hε hτ] with n hn
    exact hn (memF S (ε n)) (memF_ldp S (hε n).le)

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
