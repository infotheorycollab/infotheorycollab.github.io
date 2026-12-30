import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.InfoBound
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.RandomCoding

/-! # Many independent blocks: threshold tests that tolerate small deterministic interference -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Euclidean length of a finite vector. -/
noncomputable def nd {H : ℕ} (d : Fin H → ℝ) : ℝ := Real.sqrt (∑ k, d k ^ 2)

lemma nd_nonneg {H : ℕ} (d : Fin H → ℝ) : 0 ≤ nd d := Real.sqrt_nonneg _

lemma continuous_nd {H : ℕ} : Continuous (nd : (Fin H → ℝ) → ℝ) := by unfold nd; fun_prop

variable {A : Type*} [Fintype A] [Nonempty A] {H : ℕ} {u : A → Fin H → ℝ}

lemma abs_dt_le {E : ℝ} (hE : ∀ a, en u a ≤ E) (a : A) (d : Fin H → ℝ) :
    |dt u a d| ≤ Real.sqrt E * nd d := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u a) d
  have hs : 0 ≤ ∑ k, d k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : dt u a d ^ 2 ≤ E * ∑ k, d k ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_right (hE a) hs)
  have h3 := Real.abs_le_sqrt h2
  rwa [Real.sqrt_mul ((en_nonneg a).trans (hE a))] at h3

lemma dt_add (a : A) (y d : Fin H → ℝ) : dt u a (fun k => y k + d k) = dt u a y + dt u a d := by
  simp only [dt, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The information density is Lipschitz in the output. -/
lemma sc_lipschitz {E : ℝ} (hE : ∀ a, en u a ≤ E) (a : A) (y d : Fin H → ℝ) :
    sc u a y - 2 * Real.sqrt E * nd d ≤ sc u a (fun k => y k + d k) := by
  have h1 := abs_le.1 (abs_dt_le hE a d)
  have h2 : mix u (fun k => y k + d k) ≤ Real.exp (Real.sqrt E * nd d) * mix u y := by
    unfold mix
    rw [mul_div_assoc', Finset.mul_sum]
    gcongr with b _
    unfold lr
    rw [← Real.exp_add, dt_add]
    apply Real.exp_le_exp.2
    linarith [(abs_le.1 (abs_dt_le hE b d)).2]
  have h3 : Real.log (mix u fun k => y k + d k) ≤ Real.sqrt E * nd d + Real.log (mix u y) := by
    have := Real.log_le_log (mix_pos _) h2
    rwa [Real.log_mul (Real.exp_pos _).ne' (mix_pos y).ne', Real.log_exp] at this
  unfold sc
  rw [dt_add]
  linarith

lemma abs_sc_shift {E : ℝ} (hE : ∀ a, en u a ≤ E) (a : A) (z : Fin H → ℝ) :
    |sc u a (fun k => u a k + z k)| ≤ |sc u a (u a)| + 2 * Real.sqrt E * nd z := by
  have h1 := sc_lipschitz hE a (u a) z
  have h2 := sc_lipschitz hE a (fun k => u a k + z k) (fun k => -z k)
  have h3 : (fun k => u a k + z k + -z k) = u a := by funext k; ring
  have h4 : nd (fun k => -z k) = nd z := by unfold nd; simp
  rw [h3, h4] at h2
  have := neg_abs_le (sc u a (u a)); have := le_abs_self (sc u a (u a))
  rw [abs_le]; constructor <;> linarith

lemma memLp_nd : MemLp (nd : (Fin H → ℝ) → ℝ) 2 (gs H) := by
  rw [memLp_two_iff_integrable_sq continuous_nd.aestronglyMeasurable]
  have h : (fun z : Fin H → ℝ => nd z ^ 2) = fun z => ∑ k, z k ^ 2 := by
    funext z; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [h]
  exact integrable_finsetSum _ fun k _ => integrable_comp_coord (μ := fun _ => gaussianReal 0 1)
    (g := fun x => x ^ 2) k (integrable_sq_gaussian 0 1)

/-- Threshold test for a word of `B` letters. -/
def accept {B : ℕ} (u : A → Fin H → ℝ) (γ : ℝ) (x : Fin B → A) : Set (Fin B → Fin H → ℝ) :=
  {y | γ < ∑ m, sc u (x m) (y m)}

lemma measurableSet_accept {B : ℕ} (γ : ℝ) (x : Fin B → A) : MeasurableSet (accept u γ x) := by
  unfold accept
  refine measurableSet_lt measurable_const (Finset.measurable_sum _ fun m _ => ?_)
  exact (continuous_sc (x m)).measurable.comp (measurable_pi_apply m)

/-- At most a fraction `e^{-γ}` of all words is accepted, whatever the output. -/
lemma false_alarm {B : ℕ} (γ : ℝ) (y : Fin B → Fin H → ℝ) :
    ∑ x : Fin B → A, (accept u γ x).indicator (fun _ => (1 : ℝ)) y
      ≤ Real.exp (-γ) * Fintype.card (Fin B → A) := by
  classical
  have h1 : ∀ x : Fin B → A, (accept u γ x).indicator (fun _ => (1 : ℝ)) y
      ≤ Real.exp (-γ) * ∏ m, Real.exp (sc u (x m) (y m)) := fun x => by
    rw [← Real.exp_sum, ← Real.exp_add]
    by_cases hx : y ∈ accept u γ x
    · rw [indicator_of_mem hx]
      have : γ < ∑ m, sc u (x m) (y m) := hx
      exact Real.one_le_exp (by linarith)
    · rw [indicator_of_notMem hx]; exact (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  have h2 := Finset.prod_univ_sum (fun _ : Fin B => (Finset.univ : Finset A))
    (fun m a => Real.exp (sc u a (y m)))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  simp_rw [sum_exp_sc]
  simp

/-- Average over all words of a probability, as a single probability. -/
lemma sum_words {B : ℕ} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (F : Set (Fin B → A × (Fin H → ℝ))) (hF : MeasurableSet F) :
    ∑ x : Fin B → A, (Measure.pi fun _ : Fin B => gs H).real {z | (fun m => (x m, z m)) ∈ F}
      = Fintype.card (Fin B → A) * (Measure.pi fun _ : Fin B =>
        ((Fintype.card A : ℝ≥0∞)⁻¹ • Measure.count : Measure A).prod (gs H)).real F := by
  classical
  have hN0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := by simp
  have hNt : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set ν : Measure A := (Fintype.card A : ℝ≥0∞)⁻¹ • Measure.count with hν
  have hνP : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_fintype_card]
    simpa using ENNReal.inv_mul_cancel hN0 hNt⟩
  set G := Measure.pi fun _ : Fin B => gs H with hG
  have hpi : (Measure.pi fun _ : Fin B => ν)
      = (Fintype.card (Fin B → A) : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin B → A)) := by
    refine Measure.ext_of_singleton fun x => ?_
    rw [Measure.pi_singleton, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
    simp only [hν, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow]
    rw [ENNReal.inv_pow]
  have hmp := measurePreserving_arrowProdEquivProdArrow A (Fin H → ℝ) (Fin B) (fun _ => ν)
    (fun _ => gs H)
  set e := MeasurableEquiv.arrowProdEquivProdArrow A (Fin H → ℝ) (Fin B) with he
  have h1 : (Measure.pi fun _ : Fin B => ν.prod (gs H)) F
      = ((Measure.pi fun _ : Fin B => ν).prod G) (e.symm ⁻¹' F) := by
    rw [← hmp.map_eq, e.map_apply]
    congr 1
  have h2 : ((Measure.pi fun _ : Fin B => ν).prod G) (e.symm ⁻¹' F)
      = (Fintype.card (Fin B → A) : ℝ≥0∞)⁻¹
        * ∑ x : Fin B → A, G {z | (fun m => (x m, z m)) ∈ F} := by
    rw [Measure.prod_apply (e.symm.measurable hF), hpi, lintegral_smul_measure, lintegral_count,
      tsum_fintype, smul_eq_mul]
    rfl
  have hC0 : (Fintype.card (Fin B → A) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (Fin B → A) := Fintype.card_pos
    exact_mod_cast this.ne'
  rw [Measure.real, h1, h2, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun x _ => measure_ne_top _ _, ← mul_assoc, mul_inv_cancel₀ hC0, one_mul]
  rfl

/-- **Threshold decoding of long words.** With `B` blocks, every threshold below
`B (I - 2 √E κ)` is passed by the true word with high average probability, even when the received
mean differs from the nominal one by deterministic interference of total size at most `B κ`. -/
theorem missed_detection {E : ℝ} (hE : ∀ a, en u a ≤ E) {η : ℝ} (hη : 0 < η) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (B : ℕ), 0 < B → ∀ (κ : ℝ) (μ : (Fin B → A) → Fin B → Fin H → ℝ),
      (∀ x, ∑ m, nd (fun k => μ x m k - u (x m) k) ≤ B * κ) →
      ∑ x : Fin B → A, (Measure.pi fun _ : Fin B => gs H).real
        {z | (fun m k => μ x m k + z m k)
          ∈ (accept u (B * (blockInfo u - 2 * Real.sqrt E * κ - η)) x)ᶜ}
        ≤ V / B * Fintype.card (Fin B → A) := by
  classical
  letI : MeasurableSpace A := ⊤
  haveI : DiscreteMeasurableSpace A := ⟨fun _ => trivial⟩
  have hN0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := by simp
  have hNt : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set ν : Measure A := (Fintype.card A : ℝ≥0∞)⁻¹ • Measure.count with hν
  have hνP : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_fintype_card]
    simpa using ENNReal.inv_mul_cancel hN0 hNt⟩
  set s : A × (Fin H → ℝ) → ℝ := fun p => sc u p.1 (fun k => u p.1 k + p.2 k) with hs
  have hsa : ∀ a, Continuous fun z : Fin H → ℝ => s (a, z) := fun a =>
    (continuous_sc a).comp (by fun_prop)
  have hsm : Measurable s := measurable_from_prod_countable_right fun a => (hsa a).measurable
  obtain ⟨K, hK⟩ : ∃ K, ∀ a, |sc u a (u a)| ≤ K :=
    ⟨∑ a, |sc u a (u a)|, fun a => Finset.single_le_sum (f := fun a => |sc u a (u a)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)⟩
  have hsb : ∀ p, ‖s p‖ ≤ ‖K + 2 * Real.sqrt E * nd p.2‖ := fun p => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact ((abs_sc_shift hE p.1 p.2).trans (by linarith [hK p.1])).trans (le_abs_self _)
  have hs2 : MemLp s 2 (ν.prod (gs H)) := by
    have h1 : MemLp (fun z : Fin H → ℝ => K + 2 * Real.sqrt E * nd z) 2 (gs H) :=
      (memLp_const K).add (memLp_nd.const_mul _)
    have h2 : MemLp (fun p : A × (Fin H → ℝ) => K + 2 * Real.sqrt E * nd p.2) 2 (ν.prod (gs H)) :=
      h1.comp_measurePreserving measurePreserving_snd
    exact h2.mono hsm.aestronglyMeasurable (Eventually.of_forall hsb)
  have hmean : ∫ p, s p ∂(ν.prod (gs H)) = blockInfo u := by
    rw [integral_prod _ (hs2.integrable (by norm_num)), hν, integral_smul_measure, integral_count,
      blockInfo, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]
  set v := Var[s; ν.prod (gs H)] with hv
  refine ⟨v / η ^ 2, by have := variance_nonneg s (ν.prod (gs H)); positivity,
    fun B hB κ μ hμ => ?_⟩
  have hBp : (0 : ℝ) < B := by exact_mod_cast hB
  set I := blockInfo u with hI
  set F : Set (Fin B → A × (Fin H → ℝ)) := {w | ∑ m, s (w m) ≤ B * (I - η)} with hF
  have hSm : Measurable fun w : Fin B → A × (Fin H → ℝ) => ∑ m, s (w m) :=
    Finset.measurable_sum _ fun m _ => hsm.comp (measurable_pi_apply m)
  have hFm : MeasurableSet F := measurableSet_le hSm measurable_const
  -- interference costs at most `2 √E κ` per block
  have hstep : ∀ x : Fin B → A, (Measure.pi fun _ : Fin B => gs H).real
        {z | (fun m k => μ x m k + z m k) ∈ (accept u (B * (I - 2 * Real.sqrt E * κ - η)) x)ᶜ}
      ≤ (Measure.pi fun _ : Fin B => gs H).real {z | (fun m => (x m, z m)) ∈ F} := fun x => by
    refine measureReal_mono fun z hz => ?_
    have h1 : ∑ m, sc u (x m) (fun k => μ x m k + z m k)
        ≤ B * (I - 2 * Real.sqrt E * κ - η) := not_lt.1 hz
    have h2 : ∀ m, s (x m, z m) - 2 * Real.sqrt E * nd (fun k => μ x m k - u (x m) k)
        ≤ sc u (x m) (fun k => μ x m k + z m k) := fun m => by
      have := sc_lipschitz hE (x m) (fun k => u (x m) k + z m k) (fun k => μ x m k - u (x m) k)
      convert this using 2
      funext k; ring
    have h3 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => h2 m
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
    have h4 : 2 * Real.sqrt E * ∑ m, nd (fun k => μ x m k - u (x m) k)
        ≤ 2 * Real.sqrt E * (B * κ) := by
      have := hμ x; gcongr
    change ∑ m, s (x m, z m) ≤ B * (I - η)
    linarith
  refine (Finset.sum_le_sum fun x _ => hstep x).trans ?_
  rw [sum_words F hFm, mul_comm]
  gcongr
  -- Chebyshev
  set π := Measure.pi fun _ : Fin B => ν.prod (gs H) with hπ
  set T : (Fin B → A × (Fin H → ℝ)) → ℝ := fun w => ∑ m, s (w m) with hT
  have hcoord : ∀ m : Fin B, MemLp (fun w : Fin B → A × (Fin H → ℝ) => s (w m)) 2 π := fun m =>
    hs2.comp_measurePreserving (measurePreserving_eval _ m)
  have hT2 : MemLp T 2 π := memLp_finsetSum _ fun m _ => hcoord m
  have hTm : ∫ w, T w ∂π = B * I := by
    rw [hT, integral_finsetSum _ fun m _ => (hcoord m).integrable (by norm_num)]
    have h1 : ∀ m : Fin B, ∫ w, s (w m) ∂π = I := fun m => by
      have h2 := (measurePreserving_eval (fun _ : Fin B => ν.prod (gs H)) m).map_eq
      rw [← hmean]
      conv_rhs => rw [← h2]
      exact (integral_map (measurable_pi_apply m).aemeasurable hsm.aestronglyMeasurable).symm
    simp_rw [h1]; simp
  have hTv : Var[T; π] = B * v := by
    have h1 := variance_sum_pi (μ := fun _ : Fin B => ν.prod (gs H)) (X := fun _ => s)
      fun _ => hs2
    have h2 : (∑ m : Fin B, fun w : Fin B → A × (Fin H → ℝ) => s (w m)) = T := by
      funext w; simp [hT]
    rw [h2] at h1
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcheb := meas_ge_le_variance_div_sq hT2 (show 0 < B * η by positivity)
  rw [hTv, hTm] at hcheb
  have hsub : F ⊆ {w | B * η ≤ |T w - B * I|} := fun w hw => by
    have h1 : T w ≤ B * (I - η) := hw
    have h2 := neg_abs_le (T w - B * I)
    change B * η ≤ |T w - B * I|
    linarith
  have h3 := (measure_mono hsub).trans hcheb
  have h4 := ENNReal.toReal_le_of_le_ofReal (by
    have := variance_nonneg s (ν.prod (gs H)); positivity) h3
  refine h4.trans (le_of_eq ?_)
  field_simp

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
