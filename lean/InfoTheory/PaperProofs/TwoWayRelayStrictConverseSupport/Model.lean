import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Downlink
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.ModelDefs

/-! From codes to causal systems, Fano's inequality, and the converse for the capacity region. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

lemma cutset_eq (s : ℝ) : cutset s = Cap s / Real.log 2 := by
  unfold cutset Cap Real.logb; ring

namespace Sys

variable {ι κ : Type*} {n : ℕ}
variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- The deficit is nonnegative: this is the cut-set bound for the downlinks. -/
theorem deficit_nonneg (S : Sys ι κ n) {s : ℝ} (h : S.Pow s) (hn : 0 < n) : 0 ≤ S.deficit s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, d1, d2⟩ := S.downlink_cut h
  have h1 : min S.IA S.IB / n ≤ Cap s := by
    rw [div_le_iff₀ hn']
    linarith [min_le_right S.IA S.IB]
  unfold deficit; linarith

end Sys

/-! ### From codes to causal systems -/

namespace Code

variable {n NA NB : ℕ} (c : Code n NA NB)

lemma measurable_outputs : Measurable fun ω : (Fin NA × Fin NB) × Tr n => c.outputs ω.1 ω.2 :=
  measurable_from_prod_countable_right fun m => (c.toSys.drift m).net.measurable

/-- The law of the code is the marginal of the law used in the converse. -/
lemma lintegral_law [NeZero NA] [NeZero NB] {h : (Fin NA × Fin NB) × Tr n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, h (ω.1, c.outputs ω.1 ω.2) ∂(law n NA NB) =
      ∫⁻ ω : Sys.Om (Fin NA) (Fin NB) n, h (ω.1, ω.2.1) ∂c.toSys.P := by
  have hm : Measurable fun ω : Sys.Om (Fin NA) (Fin NB) n => h (ω.1, ω.2.1) := by fun_prop
  have hm2 : Measurable fun ω : (Fin NA × Fin NB) × Tr n => h (ω.1, c.outputs ω.1 ω.2) :=
    hh.comp (measurable_fst.prodMk c.measurable_outputs)
  have hpr : MeasurePreserving (fun ω : Sys.Om (Fin NA) (Fin NB) n => (ω.1, ω.2.1))
      (Sys.base (Fin NA) (Fin NB) n) (law n NA NB) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  unfold Sys.P
  rw [lintegral_map hm c.toSys.measurable_out, ← hpr.lintegral_comp hm2]
  rfl

lemma pow_of (c : Code n NA NB) [NeZero NA] [NeZero NB] {s : ℝ} (hs : 0 < s) (h : c.PowerLE s) :
    c.toSys.Pow s := by
  have key : ∀ {g : (Fin NA × Fin NB) × Tr n → ℝ}, Measurable g → (∀ ω, 0 ≤ g ω) →
      ∫⁻ ω, ENNReal.ofReal (g (ω.1, c.outputs ω.1 ω.2)) ∂(law n NA NB) ≤ ENNReal.ofReal (n * s) →
      Integrable (fun ω : Sys.Om (Fin NA) (Fin NB) n => g (ω.1, ω.2.1)) c.toSys.P ∧
        ∫ ω : Sys.Om (Fin NA) (Fin NB) n, g (ω.1, ω.2.1) ∂c.toSys.P ≤ n * s := by
    intro g hg h0 hle
    rw [c.lintegral_law hg.ennreal_ofReal] at hle
    have hm : Measurable fun ω : Sys.Om (Fin NA) (Fin NB) n => g (ω.1, ω.2.1) := by fun_prop
    refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => h0 _)]
      exact hle.trans_lt ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => h0 _) hm.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have mA : Measurable fun p : (Fin NA × Fin NB) × Tr n => nsq (c.XA p.1.1 p.2.2.1) :=
    measurable_from_prod_countable_right fun m =>
      measurable_nsq.comp ((c.measurable_XA m.1).comp (by fun_prop))
  have mB : Measurable fun p : (Fin NA × Fin NB) × Tr n => nsq (c.XB p.1.2 p.2.2.2) :=
    measurable_from_prod_countable_right fun m =>
      measurable_nsq.comp ((c.measurable_XB m.2).comp (by fun_prop))
  have mR : Measurable fun p : (Fin NA × Fin NB) × Tr n => nsq (c.XR p.2.1) :=
    measurable_nsq.comp (c.measurable_XR.comp (by fun_prop))
  obtain ⟨a1, a2⟩ := key mA (fun _ => nsq_nonneg _) h.A
  obtain ⟨b1, b2⟩ := key mB (fun _ => nsq_nonneg _) h.B
  obtain ⟨r1, r2⟩ := key mR (fun _ => nsq_nonneg _) h.R
  exact ⟨hs, a1, b1, r1, a2, b2, r2⟩

end Code

/-! ### Fano's inequality -/

/-- Fano's inequality in the form `H(U|O) ≤ ln 2 + P(Û ≠ U) ln |U|`. -/
theorem fano {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Type*} [Fintype M] [Nonempty M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    {𝒪 : Type*} [MeasurableSpace 𝒪] {U : Ω → M} {O : Ω → 𝒪} (hU : Measurable U) (hO : Measurable O)
    {g : 𝒪 → M} (hg : Measurable g) {ε : ℝ} (hε : 0 ≤ ε)
    (h : μ {ω | g (O ω) ≠ U ω} ≤ ENNReal.ofReal ε) :
    condEnt μ U O ≤ Real.log 2 + ε * Real.log (Fintype.card M) := by
  classical
  have hN : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hlN : 0 ≤ Real.log (Fintype.card M) := Real.log_nonneg hN1
  let F : M → 𝒪 → ℝ := fun u o => (if g o = u then 1 / 2 else 0) + 1 / (2 * Fintype.card M)
  have hFp : ∀ u o, 0 < F u o := fun u o => by
    simp only [F]; split_ifs <;> positivity
  have hFm : ∀ u, Measurable (F u) := fun u =>
    (Measurable.ite (hg (measurableSet_singleton u)) measurable_const measurable_const).add_const _
  have hF1 : ∀ o, ∑ u, F u o ≤ 1 := fun o => by
    simp only [F, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply le_of_eq; field_simp; norm_num
  let E : Set Ω := {ω | g (O ω) ≠ U ω}
  have hE : MeasurableSet E := (measurableSet_eq_fun (hg.comp hO) hU).compl
  have hlow : ∀ ω, -(Real.log 2 + E.indicator (fun _ => Real.log (Fintype.card M)) ω) ≤
      Real.log (F (U ω) (O ω)) := fun ω => by
    by_cases hω : g (O ω) = U ω
    · have : ω ∉ E := fun h => h hω
      rw [Set.indicator_of_notMem this, add_zero, ← Real.log_inv]
      refine Real.log_le_log (by positivity) ?_
      simp only [F, hω, if_true]
      have : 0 < 1 / (2 * (Fintype.card M : ℝ)) := by positivity
      rw [← one_div]; linarith
    · have : ω ∈ E := hω
      rw [Set.indicator_of_mem this, ← Real.log_mul two_ne_zero hN.ne', ← Real.log_inv]
      refine Real.log_le_log (by positivity) ?_
      simp only [F, hω, if_false, zero_add, one_div, le_refl]
  have hup : ∀ ω, Real.log (F (U ω) (O ω)) ≤ 0 := fun ω => by
    refine Real.log_nonpos (hFp _ _).le ((hF1 (O ω)).trans' ?_)
    exact Finset.single_le_sum (f := fun u => F u (O ω)) (fun u _ => (hFp u _).le)
      (Finset.mem_univ (U ω))
  have iind : Integrable (E.indicator fun _ => Real.log (Fintype.card M)) μ :=
    (integrable_const _).indicator hE
  have ilow : Integrable (fun ω => -(Real.log 2 +
      E.indicator (fun _ => Real.log (Fintype.card M)) ω)) μ := ((integrable_const _).add iind).neg
  have hFi : Integrable (fun ω => Real.log (F (U ω) (O ω))) μ :=
    integrable_of_between (measurable_eval_finite hFm hU hO).log.aestronglyMeasurable ilow
      (integrable_const (0 : ℝ)) (ae_of_all _ hlow) (ae_of_all _ hup)
  have h1 := condEnt_le_of_test (μ := μ) hU hO hFm (fun u o => (hFp u o).le) hF1
    (ae_of_all _ fun ω => hFp _ _) hFi
  have h2 := integral_mono ilow hFi hlow
  rw [integral_neg, integral_add (integrable_const _) iind, integral_indicator_const _ hE] at h2
  simp only [integral_const, probReal_univ, one_smul, smul_eq_mul] at h2
  have h3 : μ.real E ≤ ε := ENNReal.toReal_le_of_le_ofReal hε h
  have h4 := mul_le_mul_of_nonneg_right h3 hlN
  linarith

namespace Code

variable {n NA NB : ℕ}

/-- Fano's inequality and the deficit of a code. -/
theorem deficit_le (c : Code n NA NB) [NeZero NA] [NeZero NB] (hn : 0 < n) {s RA RB ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hA : (2 : ℝ) ^ (n * RA) ≤ NA) (hB : (2 : ℝ) ^ (n * RB) ≤ NB)
    (he : c.perr ≤ ENNReal.ofReal ε) :
    c.toSys.deficit s ≤ Cap s - (1 - ε) * (min RA RB * Real.log 2) + Real.log 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hE1 : c.toSys.P {ω | c.dA ω.1.1 ω.2.1.2.1 ≠ ω.1.2} ≤ ENNReal.ofReal ε ∧
      c.toSys.P {ω | c.dB ω.1.2 ω.2.1.2.2 ≠ ω.1.1} ≤ ENNReal.ofReal ε := by
    have mA : Measurable fun p : (Fin NA × Fin NB) × Tr n => c.dA p.1.1 p.2.2.1 :=
      measurable_from_prod_countable_right fun m => (c.mdA m.1).comp (by fun_prop)
    have mB : Measurable fun p : (Fin NA × Fin NB) × Tr n => c.dB p.1.2 p.2.2.2 :=
      measurable_from_prod_countable_right fun m => (c.mdB m.2).comp (by fun_prop)
    have key : ∀ {E : Set ((Fin NA × Fin NB) × Tr n)}, MeasurableSet E →
        (∀ ω : (Fin NA × Fin NB) × Tr n, (ω.1, c.outputs ω.1 ω.2) ∈ E → ω ∈ c.errSet) →
        c.toSys.P {ω | (ω.1, ω.2.1) ∈ E} ≤ ENNReal.ofReal ε := by
      intro E hE hsub
      have h1 := c.lintegral_law (h := E.indicator fun _ => 1) (measurable_const.indicator hE)
      have m1 : Measurable fun ω : Sys.Om (Fin NA) (Fin NB) n => (ω.1, ω.2.1) := by fun_prop
      have m2 : Measurable fun ω : (Fin NA × Fin NB) × Tr n => (ω.1, c.outputs ω.1 ω.2) :=
        measurable_fst.prodMk c.measurable_outputs
      have e1 : ∫⁻ ω : Sys.Om (Fin NA) (Fin NB) n, E.indicator (fun _ => (1 : ℝ≥0∞)) (ω.1, ω.2.1)
          ∂c.toSys.P = c.toSys.P {ω | (ω.1, ω.2.1) ∈ E} :=
        lintegral_indicator_one (m1 hE)
      have e2 : ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) (ω.1, c.outputs ω.1 ω.2) ∂(law n NA NB) =
          law n NA NB {ω | (ω.1, c.outputs ω.1 ω.2) ∈ E} := lintegral_indicator_one (m2 hE)
      rw [← e1, ← h1, e2]
      exact (measure_mono fun ω hω => hsub ω hω).trans he
    exact ⟨key (E := {p | c.dA p.1.1 p.2.2.1 ≠ p.1.2})
        (measurableSet_eq_fun mA (by fun_prop)).compl fun ω h => Or.inl h,
      key (E := {p | c.dB p.1.2 p.2.2.2 ≠ p.1.1})
        (measurableSet_eq_fun mB (by fun_prop)).compl fun ω h => Or.inr h⟩
  have gA : Measurable fun p : Fin NA × V n => c.dA p.1 p.2 :=
    measurable_from_prod_countable_right fun a => c.mdA a
  have gB : Measurable fun p : Fin NB × V n => c.dB p.1 p.2 :=
    measurable_from_prod_countable_right fun b => c.mdB b
  have f1 := fano (μ := c.toSys.P) (U := fun ω => ω.1.2) (O := fun ω => (ω.1.1, ω.2.1.2.1))
    (by fun_prop) (by fun_prop) gA hε0 hE1.1
  have f2 := fano (μ := c.toSys.P) (U := fun ω => ω.1.1) (O := fun ω => (ω.1.2, ω.2.1.2.2))
    (by fun_prop) (by fun_prop) gB hε0 hE1.2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have rate : ∀ {N : ℕ} {R : ℝ}, (2 : ℝ) ^ (n * R) ≤ N → n * R * Real.log 2 ≤ Real.log N :=
    fun h => by
      have := Real.log_le_log (by positivity) h
      rwa [Real.log_rpow two_pos] at this
  have k1 : n * ((1 - ε) * (min RA RB * Real.log 2)) - Real.log 2 ≤ c.toSys.IB := by
    unfold Sys.IB
    simp only [Fintype.card_fin] at f1 ⊢
    have h1 := mul_le_mul_of_nonneg_left (rate hB) (by linarith : 0 ≤ 1 - ε)
    have h2 : (1 - ε) * (n * min RA RB * Real.log 2) ≤ (1 - ε) * (n * RB * Real.log 2) := by
      have := min_le_right RA RB
      have : 0 ≤ 1 - ε := by linarith
      gcongr
    linarith
  have k2 : n * ((1 - ε) * (min RA RB * Real.log 2)) - Real.log 2 ≤ c.toSys.IA := by
    unfold Sys.IA
    simp only [Fintype.card_fin] at f2 ⊢
    have h1 := mul_le_mul_of_nonneg_left (rate hA) (by linarith : 0 ≤ 1 - ε)
    have h2 : (1 - ε) * (n * min RA RB * Real.log 2) ≤ (1 - ε) * (n * RA * Real.log 2) := by
      have := min_le_left RA RB
      have : 0 ≤ 1 - ε := by linarith
      gcongr
    linarith
  have k3 := le_min k2 k1
  unfold Sys.deficit
  have k4 : (n * ((1 - ε) * (min RA RB * Real.log 2)) - Real.log 2) / n ≤
      min c.toSys.IA c.toSys.IB / n := by gcongr
  rw [sub_div, mul_div_cancel_left₀ _ hn'.ne'] at k4
  linarith

end Code

/-! ### The converse for rate pairs -/

/-- Rates of codes whose deficits are bounded below. It is enough that good codes exist for
infinitely many block lengths. -/
theorem converse_of_deficit {s xs : ℝ}
    (H : ∀ (n NA NB : ℕ) (c : Code n NA NB) (_ : NeZero NA) (_ : NeZero NB), 0 < n → c.PowerLE s →
      xs ≤ c.toSys.deficit s) {RA RB : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ n₀ : ℕ, ∃ n ≥ n₀, GoodCode s RA RB ε n) :
    min RA RB ≤ cutset s - xs / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ δ : ℝ, 0 < δ → δ < 1 → xs ≤ Cap s - (1 - δ) * (min RA RB * Real.log 2) + δ := by
    intro δ h0 h1
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (Real.log 2 / δ)
    obtain ⟨n, hn, NA, NB, c, hA, hB, hp, he⟩ := h δ h0 (n₀ + 1)
    have hn' : 0 < n := by omega
    have hnr : Real.log 2 / δ < n := hn₀.trans_le (by exact_mod_cast (by omega : n₀ ≤ n))
    have hNA : NeZero NA := neZero_of_rate hA
    have hNB : NeZero NB := neZero_of_rate hB
    have m3 := H n NA NB c hNA hNB hn' hp
    have m4 := c.deficit_le (s := s) hn' h0.le h1.le hA hB he
    have m5 : Real.log 2 / n ≤ δ := by
      have hn2 : (0 : ℝ) < n := by exact_mod_cast hn'
      rw [div_lt_iff₀ h0] at hnr
      rw [div_le_iff₀ hn2]; linarith
    linarith
  have h2 : xs ≤ Cap s - min RA RB * Real.log 2 := by
    have hlim : Filter.Tendsto (fun δ : ℝ => Cap s - (1 - δ) * (min RA RB * Real.log 2) + δ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Cap s - min RA RB * Real.log 2)) := by
      have hc : Continuous fun δ : ℝ => Cap s - (1 - δ) * (min RA RB * Real.log 2) + δ := by fun_prop
      have := hc.tendsto 0
      simp only [sub_zero, one_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with δ hδ using h1 δ hδ.1 hδ.2
  rw [cutset_eq, ← sub_div, le_div_iff₀ hl2]
  linarith

/-- The same bound on the capacity region. -/
theorem region_of_deficit {s xs : ℝ}
    (H : ∀ (n NA NB : ℕ) (c : Code n NA NB) (_ : NeZero NA) (_ : NeZero NB), 0 < n → c.PowerLE s →
      xs ≤ c.toSys.deficit s) {p : ℝ × ℝ} (hp : p ∈ region s) :
    min p.1 p.2 ≤ cutset s - xs / Real.log 2 := by
  have hcl : IsClosed {p : ℝ × ℝ | min p.1 p.2 ≤ cutset s - xs / Real.log 2} :=
    isClosed_le (by fun_prop) continuous_const
  refine closure_minimal ?_ hcl hp
  rintro q ⟨-, -, hq⟩
  exact converse_of_deficit H fun ε hε n₀ => by
    obtain ⟨n₁, h1⟩ := hq ε hε
    exact ⟨max n₀ n₁, le_max_left _ _, h1 _ (le_max_right _ _)⟩

/-- **The cut-set bound** on the capacity region. -/
theorem cutset_bound {s : ℝ} (hs : 0 < s) {p : ℝ × ℝ} (hp : p ∈ region s) :
    min p.1 p.2 ≤ cutset s := by
  have := region_of_deficit (xs := 0) (fun n NA NB c _ _ hn hP =>
    c.toSys.deficit_nonneg (c.pow_of hs hP) hn) hp
  simpa using this

lemma le_Csym {s R : ℝ} (hs : 0 < s) (h : (R, R) ∈ region s) : R ≤ Csym s :=
  le_csSup ⟨cutset s, fun R' hR' => by simpa using cutset_bound hs hR'⟩ h

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
