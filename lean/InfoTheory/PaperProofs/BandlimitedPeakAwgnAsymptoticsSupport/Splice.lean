import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.CodeConverse
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.BlockCode

/-! # Codes for a receiver that sees only a window

The part of each sampling functional outside the window is replaced by an independent copy of the
noise; the copy is then fixed to a good realization. -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Restriction of a test function to a measurable set. -/
noncomputable def cut {S : Set ℝ} (hS : MeasurableSet S) : Sig →ₗ[ℝ] Sig where
  toFun h := ((Lp.memLp h).indicator hS.nullMeasurableSet).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (f + g)).indicator hS.nullMeasurableSet).coeFn_toLp,
      ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp, ((Lp.memLp g).indicator hS.nullMeasurableSet).coeFn_toLp,
      Lp.coeFn_add f g, Lp.coeFn_add (((Lp.memLp f).indicator hS.nullMeasurableSet).toLp _)
        (((Lp.memLp g).indicator hS.nullMeasurableSet).toLp _)] with t h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3]
    by_cases ht : t ∈ S
    · simp only [indicator_of_mem ht]; exact h4
    · simp only [indicator_of_notMem ht, add_zero]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (c • f)).indicator hS.nullMeasurableSet).coeFn_toLp,
      ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (((Lp.memLp f).indicator hS.nullMeasurableSet).toLp _)] with t h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2]
    by_cases ht : t ∈ S
    · simp only [indicator_of_mem ht]; exact h3
    · simp only [indicator_of_notMem ht, smul_zero]

lemma cut_ae {S : Set ℝ} (hS : MeasurableSet S) (h : Sig) :
    cut hS h =ᵐ[volume] S.indicator h := ((Lp.memLp h).indicator hS.nullMeasurableSet).coeFn_toLp

lemma cut_add_cut {S : Set ℝ} (hS : MeasurableSet S) (h : Sig) :
    cut hS h + cut hS.compl h = h := by
  apply Lp.ext
  filter_upwards [cut_ae hS h, cut_ae hS.compl h, Lp.coeFn_add (cut hS h) (cut hS.compl h)]
    with t h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2]
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ht, indicator_of_notMem (by simpa using ht), add_zero]
  · rw [indicator_of_notMem ht, indicator_of_mem (by simpa using ht), zero_add]

lemma cut_inner {S : Set ℝ} (hS : MeasurableSet S) (h h' : Sig) :
    inner ℝ (cut hS h) (cut hS.compl h') = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [cut_ae hS h, cut_ae hS.compl h'] with t h1 h2
  rw [h1, h2]
  by_cases ht : t ∈ S
  · rw [indicator_of_notMem (show t ∉ Sᶜ by simpa using ht)]; simp
  · rw [indicator_of_notMem ht]; simp

lemma cut_norm {S : Set ℝ} (hS : MeasurableSet S) (h : Sig) :
    ‖cut hS h‖₊ ^ 2 + ‖cut hS.compl h‖₊ ^ 2 = ‖h‖₊ ^ 2 := by
  have h1 : ‖cut hS h + cut hS.compl h‖ ^ 2 = ‖cut hS h‖ ^ 2 + ‖cut hS.compl h‖ ^ 2 := by
    rw [norm_add_sq_real, cut_inner]; ring
  rw [cut_add_cut] at h1
  ext; push_cast; exact h1.symm

variable {Ω : Type*} [MeasurableSpace Ω] {W : Sig → Ω → ℝ} {P : Measure Ω}

/-- White noise on `S` from one source and outside `S` from an independent one is white noise. -/
theorem IsWhiteNoise.splice (hW : IsWhiteNoise W P) {S : Set ℝ} (hS : MeasurableSet S) :
    IsWhiteNoise (fun h (ω : Ω × Ω) => W (cut hS h) ω.1 + W (cut hS.compl h) ω.2) (P.prod P) := by
  have hP := hW.isProbabilityMeasure
  refine ⟨fun h => ((hW.measurable _).comp measurable_fst).add
    ((hW.measurable _).comp measurable_snd), fun I c => ?_⟩
  set f : Ω → ℝ := fun ω => ∑ h : I, c h * W (cut hS h) ω with hf
  set g : Ω → ℝ := fun ω => ∑ h : I, c h * W (cut hS.compl h) ω with hg
  have hfm : Measurable f := Finset.measurable_sum _ fun h _ => (hW.measurable _).const_mul _
  have hgm : Measurable g := Finset.measurable_sum _ fun h _ => (hW.measurable _).const_mul _
  have e : (fun ω : Ω × Ω => ∑ h ∈ I, c h * (W (cut hS h) ω.1 + W (cut hS.compl h) ω.2))
      = (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map f g := by
    funext ω
    simp only [Function.comp, Prod.map, hf, hg]
    rw [← Finset.sum_add_distrib, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun h _ => by ring
  have l1 := hW.law_family (fun h : I => cut hS h) (fun h => c h)
  have l2 := hW.law_family (fun h : I => cut hS.compl h) (fun h => c h)
  have v1 : ∀ {S' : Set ℝ} (hS' : MeasurableSet S'),
      ∑ h : I, c h • cut hS' h = cut hS' (∑ h ∈ I, c h • h) := fun hS' => by
    rw [map_sum, ← Finset.sum_coe_sort I (fun h => cut hS' (c h • h))]
    exact Finset.sum_congr rfl fun h _ => (map_smul (cut hS') (c h.1) h.1).symm
  rw [v1 hS] at l1
  rw [v1 hS.compl] at l2
  rw [e, ← Measure.map_map (by fun_prop) (hfm.prodMap hgm), ← Measure.map_prod_map _ _ hfm hgm,
    hf, hg, l1, l2]
  have h3 := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0)
    (v₁ := ‖cut hS (∑ h ∈ I, c h • h)‖₊ ^ 2) (v₂ := ‖cut hS.compl (∑ h ∈ I, c h • h)‖₊ ^ 2)
  rw [cut_norm, add_zero] at h3
  exact h3

/-- Currying a product Gaussian vector. -/
lemma map_curry_gs (B H : ℕ) :
    (Measure.pi fun _ : Fin B × Fin H => gaussianReal 0 1).map (fun z m k => z (m, k))
      = Measure.pi fun _ : Fin B => gs H := by
  have h1 : (Measure.pi fun _ : Fin B => gs H).map (fun z (p : Fin B × Fin H) => z p.1 p.2)
      = Measure.pi fun _ : Fin B × Fin H => gaussianReal 0 1 := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    have hm : Measurable fun (z : Fin B → Fin H → ℝ) (p : Fin B × Fin H) => z p.1 p.2 := by fun_prop
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have h2 : (fun (z : Fin B → Fin H → ℝ) (p : Fin B × Fin H) => z p.1 p.2) ⁻¹' univ.pi s
        = univ.pi fun m => univ.pi fun k => s (m, k) := by
      ext z; simp [Set.mem_pi, Prod.forall]
    rw [h2, Measure.pi_pi, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun m _ => Measure.pi_pi _ _
  rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  have h3 : (fun (z : Fin B × Fin H → ℝ) m k => z (m, k))
      ∘ (fun (z : Fin B → Fin H → ℝ) (p : Fin B × Fin H) => z p.1 p.2) = id := rfl
  rw [h3, Measure.map_id]

/-- **From waveforms to codes.** A family of strictly bandlimited, peak-limited waveforms indexed by
words of `B` letters, whose samples follow the letters up to small interference and which carry
little energy outside `[0, T]`, contains a good code for the receiver that observes only `S`. -/
theorem waveform_code (hW : IsWhiteNoise W P) {A : Type*} [Fintype A] [Nonempty A] {H : ℕ}
    {u : A → Fin H → ℝ} {E : ℝ} (hE : ∀ a, en u a ≤ E) {η : ℝ} (hη : 0 < η) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ {S : Set ℝ} (_ : MeasurableSet S) {T ρ Eext κ : ℝ} {B M : ℕ}
      (X : (Fin B → A) → ℝ → ℝ) (p : Fin B × Fin H → ℤ), Icc 0 T ⊆ S → 0 < ρ → 0 < B → 0 < M →
      Function.Injective p → (∀ x, IsPaleyWiener (X x)) → (∀ x t, |X x t| ≤ 1) →
      (∀ x, ∫ t in (Icc 0 T)ᶜ, X x t ^ 2 ≤ Eext) →
      (∀ x, ∑ m, nd (fun k => Real.sqrt ρ * X x (p (m, k)) - u (x m) k)
        + Real.sqrt (ρ * B * Eext) ≤ B * κ) →
      ∃ (M' : ℕ) (C : Code S M'), (M : ℝ) / 2 ≤ M' ∧ (∀ w, ∃ x, C.word w = X x) ∧
        ∀ w, C.err W P (Real.sqrt ρ)⁻¹ w ≤ ENNReal.ofReal (2 * (V / B
          + M * Real.exp (-(B * (blockInfo u - 2 * Real.sqrt E * κ - η))))) := by
  classical
  obtain ⟨V, hV, HV⟩ := missed_detection hE hη
  refine ⟨V, hV, ?_⟩
  intro S hS T ρ Eext κ B M X p hTS hρ hB hM hp hpw hpk hext hκ
  have hP := hW.isProbabilityMeasure
  have hBp : (0 : ℝ) < B := by exact_mod_cast hB
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hr : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  set s : Fin B × Fin H → Sig := fun q => sncLp ((p q : ℝ) + 0) with hs
  have hson : Orthonormal ℝ s := (sncLp_orthonormal 0).comp p hp
  -- the part of the signal the receiver cannot see
  set o : (Fin B → A) → Fin B × Fin H → ℝ := fun x q => ∫ t, X x t * cut hS.compl (s q) t with ho
  have hobs : ∀ x q, ∫ t, X x t * cut hS (s q) t = X x (p q) - o x q := fun x q => by
    have hxp := (hpw x).memLp
    have h1 : ∫ t, X x t * s q t = X x (p q) := by
      have := (hpw x).integral_mul_sncLp ((p q : ℝ) + 0)
      simpa only [hs, add_zero] using this
    rw [← h1, ho]
    simp only
    rw [integral_mul_eq_inner hxp, integral_mul_eq_inner hxp, integral_mul_eq_inner hxp,
      ← inner_sub_right]
    congr 1
    nth_rewrite 2 [← cut_add_cut hS (s q)]
    abel
  have hosq : ∀ x, ∑ q, o x q ^ 2 ≤ Eext := fun x => by
    have hxp := (hpw x).memLp
    set v := cut hS.compl (hxp.toLp _) with hv
    have h1 : ∀ q, o x q = inner ℝ (s q) v := fun q => by
      have h2 : inner ℝ (cut hS (s q)) v = 0 := cut_inner hS _ _
      have h3 : inner ℝ (cut hS.compl (s q)) (cut hS (hxp.toLp _)) = 0 := by
        rw [real_inner_comm]; exact cut_inner hS _ _
      calc o x q = inner ℝ (hxp.toLp _) (cut hS.compl (s q)) := integral_mul_eq_inner hxp _
        _ = inner ℝ (cut hS.compl (s q)) (cut hS (hxp.toLp _) + v) := by
            rw [real_inner_comm, hv, cut_add_cut]
        _ = inner ℝ (cut hS.compl (s q)) v := by rw [inner_add_right, h3, zero_add]
        _ = inner ℝ (cut hS (s q) + cut hS.compl (s q)) v := by
            rw [inner_add_left, h2, zero_add]
        _ = _ := by rw [cut_add_cut]
    have h4 : ∑ q, o x q ^ 2 ≤ ‖v‖ ^ 2 := by
      have := hson.sum_inner_products_le (s := Finset.univ) v
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) this
      rw [h1, Real.norm_eq_abs, sq_abs]
    refine h4.trans (le_trans ?_ (hext x))
    have h5 : ‖v‖ ^ 2 = ∫ t in Sᶜ, X x t ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hS.compl]
      refine integral_congr_ae ?_
      filter_upwards [cut_ae hS.compl (hxp.toLp _), hxp.coeFn_toLp] with t h6 h7
      rw [h6]
      by_cases ht : t ∈ Sᶜ
      · rw [indicator_of_mem ht, indicator_of_mem ht, h7]; simp [sq]
      · rw [indicator_of_notMem ht, indicator_of_notMem ht]; simp
    rw [h5]
    exact setIntegral_mono_set (hpw x).integrable_sq.integrableOn
      (Eventually.of_forall fun t => sq_nonneg _) (compl_subset_compl.2 hTS).eventuallySubset
  -- effective means in the coordinates of the decoder
  set μ : (Fin B → A) → Fin B → Fin H → ℝ := fun x m k =>
    Real.sqrt ρ * (X x (p (m, k)) - o x (m, k)) with hμ
  have hμκ : ∀ x, ∑ m, nd (fun k => μ x m k - u (x m) k) ≤ B * κ := fun x => by
    refine le_trans ?_ (hκ x)
    have tri : ∀ a b : Fin H → ℝ, nd (fun k => a k - b k) ≤ nd a + nd b := fun a b => by
      have e : ∀ d : Fin H → ℝ, nd d = ‖(WithLp.toLp 2 d : EuclideanSpace ℝ (Fin H))‖ := fun d => by
        rw [EuclideanSpace.norm_eq]; unfold nd; simp
      rw [e, e, e]
      exact norm_sub_le (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin H)) (WithLp.toLp 2 b)
    have h1 : ∀ m, nd (fun k => μ x m k - u (x m) k)
        ≤ nd (fun k => Real.sqrt ρ * X x (p (m, k)) - u (x m) k)
          + nd (fun k => Real.sqrt ρ * o x (m, k)) := fun m => by
      refine le_trans (le_of_eq ?_) (tri _ _)
      congr 1; funext k; simp only [hμ]; ring
    refine (Finset.sum_le_sum fun m _ => h1 m).trans ?_
    rw [Finset.sum_add_distrib]
    gcongr
    -- Cauchy--Schwarz over the blocks
    refine Real.le_sqrt_of_sq_le ?_
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin B)))
      (f := fun m => nd (fun k => Real.sqrt ρ * o x (m, k)))
    rw [Finset.card_univ, Fintype.card_fin] at h2
    refine h2.trans ?_
    have h3 : ∀ m, nd (fun k => Real.sqrt ρ * o x (m, k)) ^ 2 = ρ * ∑ k, o x (m, k) ^ 2 :=
      fun m => by
        unfold nd
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt hρ.le]
    simp_rw [h3]
    rw [← Finset.mul_sum, ← Fintype.sum_prod_type (f := fun q => o x q ^ 2)]
    have := hosq x
    calc _ = ρ * B * ∑ q, o x q ^ 2 := by ring
      _ ≤ _ := by gcongr
  set γ := B * (blockInfo u - 2 * Real.sqrt E * κ - η) with hγ
  set G := Measure.pi fun _ : Fin B => gs H with hG
  have hshm : ∀ x, Measurable fun (z : Fin B → Fin H → ℝ) m k => μ x m k + z m k := fun x => by
    fun_prop
  set Q : (Fin B → A) → Measure (Fin B → Fin H → ℝ) := fun x =>
    G.map fun z m k => μ x m k + z m k with hQ
  have hQP : ∀ x, IsProbabilityMeasure (Q x) := fun x =>
    ⟨by rw [hQ]; simp only; rw [Measure.map_apply (hshm x) MeasurableSet.univ]; simp⟩
  obtain ⟨c, dec, hdm, hdec⟩ := exists_code Q (accept u γ) (measurableSet_accept γ)
    (Real.exp_pos (-γ)).le (false_alarm γ) (p := V / B) (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (HV B hB κ μ hμκ)
      rw [Measure.real, Measure.real, hQ]
      simp only
      rw [Measure.map_apply (hshm x) (measurableSet_accept γ x).compl]; rfl) hM
  -- realize the coordinates by spliced white noise
  set Y : (Fin B → A) → Ω × Ω → Fin B → Fin H → ℝ := fun x ω m k =>
    μ x m k + (W (cut hS (s (m, k))) ω.1 + W (cut hS.compl (s (m, k))) ω.2) with hY
  have hYm : ∀ x, Measurable (Y x) := fun x => measurable_pi_iff.2 fun m => measurable_pi_iff.2
    fun k => (((hW.measurable _).comp measurable_fst).add
      ((hW.measurable _).comp measurable_snd)).const_add _
  have hYQ : ∀ x, (P.prod P).map (Y x) = Q x := fun x => by
    have h1 := (hW.splice hS).map_orthonormal hson
    have h2 : Measurable fun (ω : Ω × Ω) q => W (cut hS (s q)) ω.1 + W (cut hS.compl (s q)) ω.2 :=
      measurable_pi_iff.2 fun q => ((hW.measurable _).comp measurable_fst).add
        ((hW.measurable _).comp measurable_snd)
    have h3 : Measurable fun (z : Fin B × Fin H → ℝ) m k => z (m, k) := by fun_prop
    change (P.prod P).map (Y x) = G.map fun z m k => μ x m k + z m k
    rw [hG, ← map_curry_gs, ← h1, Measure.map_map h3 h2, Measure.map_map (hshm x) (h3.comp h2)]
    rfl
  set bad : Fin M → Ω → ℝ := fun w ω' => P.real {ω | dec (Y (c w) (ω, ω')) ≠ w} with hbad
  have hbadset : ∀ w, MeasurableSet {ω : Ω × Ω | dec (Y (c w) ω) ≠ w} := fun w =>
    (hdm.comp (hYm (c w))) (measurableSet_singleton w).compl
  have hbadm : ∀ w, Measurable (bad w) := fun w =>
    (measurable_measure_prodMk_right (hbadset w)).ennreal_toReal
  have hbadi : ∀ w, Integrable (bad w) P := fun w =>
    Integrable.of_bound (hbadm w).aestronglyMeasurable 1 (Eventually.of_forall fun ω' => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hbadI : ∀ w, ∫ ω', bad w ω' ∂P = (Q (c w)).real {y | dec y ≠ w} := fun w => by
    have h1 : (Q (c w)) {y | dec y ≠ w} = ∫⁻ ω', P {ω | dec (Y (c w) (ω, ω')) ≠ w} ∂P := by
      have hset : MeasurableSet {y | dec y ≠ w} := hdm (measurableSet_singleton w).compl
      rw [← hYQ, Measure.map_apply (hYm _) hset]
      exact Measure.prod_apply_symm (hbadset w)
    rw [Measure.real, h1]
    exact integral_toReal (measurable_measure_prodMk_right (hbadset w)).aemeasurable
      (Eventually.of_forall fun ω' => measure_lt_top _ _)
  obtain ⟨ω', hω'⟩ := exists_le_integral (μ := P) (f := fun ω' => ∑ w, bad w ω')
    (integrable_finsetSum _ fun w _ => hbadi w)
  rw [integral_finsetSum _ fun w _ => hbadi w] at hω'
  simp_rw [hbadI] at hω'
  have hqpos : 0 < V / B + M * Real.exp (-γ) := by positivity
  obtain ⟨M', f, hfi, hM', hfe⟩ := expurgate (fun w => bad w ω') (fun w => measureReal_nonneg) hqpos
    (hω'.trans hdec)
  have hM'0 : 0 < M' := by
    have : (0 : ℝ) < M' := lt_of_lt_of_le (by positivity) hM'
    exact_mod_cast this
  haveI : Nonempty (Fin M') := ⟨⟨0, hM'0⟩⟩
  -- the decoder: read the visible coordinates, add the frozen noise outside the window
  have hcutS : ∀ q, ∀ᵐ t : ℝ, t ∉ S → cut hS (s q) t = 0 := fun q => by
    filter_upwards [cut_ae hS (s q)] with t ht hn
    rw [ht, indicator_of_notMem hn]
  set rd : (SigOn S → ℝ) → Fin B → Fin H → ℝ := fun y m k =>
    Real.sqrt ρ * y ⟨cut hS (s (m, k)), hcutS (m, k)⟩ + W (cut hS.compl (s (m, k))) ω' with hrd
  have hrdm : Measurable rd := measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun k =>
    ((measurable_pi_apply _).const_mul _).add_const _
  refine ⟨M', ⟨fun w => X (c (f w)), fun w => hpw _, fun w => hpk _,
    fun y => Function.invFun f (dec (rd y)),
    (measurable_of_finite (Function.invFun f)).comp (hdm.comp hrdm)⟩, hM', fun w => ⟨_, rfl⟩, fun w => ?_⟩
  have hread : ∀ ω, rd (obs W S (Real.sqrt ρ)⁻¹ (X (c (f w))) ω) = Y (c (f w)) (ω, ω') := fun ω => by
    funext m k
    simp only [hrd, obs, hY, hμ, hobs]
    field_simp
    ring
  unfold Code.err
  have h1 : {ω | Function.invFun f (dec (rd (obs W S (Real.sqrt ρ)⁻¹ (X (c (f w))) ω))) ≠ w}
      ⊆ {ω | dec (Y (c (f w)) (ω, ω')) ≠ f w} := fun ω hω hcon => by
    apply hω
    rw [hread, hcon]
    exact Function.leftInverse_invFun hfi w
  refine (measure_mono h1).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (hfe w)

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
