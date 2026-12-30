import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Noise
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Fano
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Sampling

/-! # From a decoder that sees a whole waveform to finitely many Gaussian coordinates -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology symmDiff

/-- Extend a finite orthonormal family so that its span contains finitely many given vectors. -/
lemma exists_orthonormal_extension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Finite κ] {e : ι → E} (he : Orthonormal ℝ e) (h : κ → E) :
    ∃ (n : ℕ) (e' : Fin n → E), Orthonormal ℝ (Sum.elim e e') ∧
      ∀ k, h k = ∑ i, inner ℝ (Sum.elim e e' i) (h k) • Sum.elim e e' i := by
  classical
  set U : Submodule ℝ E := Submodule.span ℝ (range e) with hU
  set V : Submodule ℝ E := U ⊔ Submodule.span ℝ (range h) with hV
  have fU : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (finite_range e)
  have fH : FiniteDimensional ℝ (Submodule.span ℝ (range h)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range h)
  have fV : FiniteDimensional ℝ V := Submodule.finiteDimensional_sup _ _
  set K : Submodule ℝ E := V ⊓ Uᗮ with hK
  have fK : FiniteDimensional ℝ K := Submodule.finiteDimensional_of_le inf_le_left
  set b := stdOrthonormalBasis ℝ K with hb
  have heb : ∀ i j, inner ℝ (e i) (b j : E) = 0 := fun i j =>
    (Submodule.mem_orthogonal U _).1 (b j).2.2 (e i) (Submodule.subset_span (mem_range_self i))
  refine ⟨_, fun j => (b j : E), ⟨?_, ?_⟩, fun k => ?_⟩
  · rintro (i | j)
    · exact he.1 i
    · exact b.orthonormal.1 j
  · rintro (i | j) (i' | j') hne
    · exact he.2 (fun h => hne (congrArg _ h))
    · exact heb i j'
    · rw [real_inner_comm]; exact heb i' j
    · exact b.orthonormal.2 (fun h => hne (congrArg _ h))
  · set p := ∑ i, inner ℝ (e i) (h k) • e i with hp
    have hpU : p ∈ U := Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
    have hq : h k - p ∈ K := by
      refine ⟨Submodule.sub_mem _ ?_ ?_, ?_⟩
      · exact (le_sup_right : _ ≤ V) (Submodule.subset_span (mem_range_self k))
      · exact (le_sup_left : _ ≤ V) hpU
      · rw [SetLike.mem_coe, Submodule.mem_orthogonal]
        intro u hu
        induction hu using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          rw [inner_sub_right, hp, he.inner_right_fintype, sub_self]
        | zero => exact inner_zero_left _
        | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
        | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    have h1 := congrArg (Subtype.val) (b.sum_repr' ⟨h k - p, hq⟩)
    have h2 : ∀ j, inner ℝ (b j) (⟨h k - p, hq⟩ : K) = inner ℝ (b j : E) (h k) := fun j => by
      rw [Submodule.coe_inner, inner_sub_right]
      have : inner ℝ (b j : E) p = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal U _).1 (b j).2.2 p hpU
      rw [this, sub_zero]
    simp_rw [h2] at h1
    rw [Submodule.coe_sum] at h1
    simp only [Submodule.coe_smul] at h1
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← hp, h1]; abel

variable {Ω : Type*} [MeasurableSpace Ω] {W : Sig → Ω → ℝ} {P : Measure Ω}

lemma integral_mul_eq_inner {x : ℝ → ℝ} (hx : MemLp x 2 volume) (h : Sig) :
    ∫ t, x t * h t = inner ℝ (hx.toLp x) h := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx.coeFn_toLp] with t ht
  rw [ht]; simp [mul_comm]

lemma measurable_obs (hW : IsWhiteNoise W P) (S : Set ℝ) (σ : ℝ) (x : ℝ → ℝ) :
    Measurable (obs W S σ x) :=
  measurable_pi_iff.2 fun h => ((hW.measurable h.1).const_mul σ).const_add _

/-- The law of the shifted noise coordinates. -/
lemma map_shift_orthonormal (hW : IsWhiteNoise W P) {ι : Type*} [Fintype ι] {e : ι → Sig}
    (he : Orthonormal ℝ e) (b : ι → ℝ) :
    P.map (fun ω i => b i + W (e i) ω) = Measure.pi fun i => gaussianReal (b i) 1 := by
  have h1 : (fun ω i => b i + W (e i) ω)
      = (fun (z : ι → ℝ) i => b i + z i) ∘ fun ω i => W (e i) ω := rfl
  have hm : Measurable fun ω => fun i => W (e i) ω :=
    measurable_pi_iff.2 fun i => hW.measurable (e i)
  have hm2 : Measurable fun (z : ι → ℝ) i => b i + z i :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply i).const_add _
  rw [h1, ← Measure.map_map hm2 hm, hW.map_orthonormal he]
  rw [Measure.pi_map_pi fun i => (measurable_const_add (b i)).aemeasurable]
  congr 1
  funext i
  rw [gaussianReal_map_const_add, zero_add]

/-- Any code can be decoded, up to an arbitrarily small loss, from finitely many orthonormal
coordinates of the output; a prescribed orthonormal family may be included. -/
theorem reduce_decoder (hW : IsWhiteNoise W P) {S : Set ℝ} {M : ℕ} (C : Code S M) {σ : ℝ}
    (hσ : 0 < σ) {ε : ℝ} (hε : 0 ≤ ε) (herr : ∀ w, C.err W P σ w ≤ ENNReal.ofReal ε)
    {ι : Type*} [Fintype ι] {e : ι → Sig} (he : Orthonormal ℝ e) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (e' : Fin n → Sig), Orthonormal ℝ (Sum.elim e e') ∧
      ∃ D : Fin M → Set (ι ⊕ Fin n → ℝ), (∀ w, MeasurableSet (D w)) ∧
        (Pairwise fun w w' => Disjoint (D w) (D w')) ∧
        ∀ w, (Measure.pi fun i =>
          gaussianReal ((∫ t, C.word w t * Sum.elim e e' i t) / σ) 1).real (D w)ᶜ ≤ ε + η := by
  classical
  have hP := hW.isProbabilityMeasure
  set μ : Fin M → Measure (SigOn S → ℝ) := fun w => P.map (obs W S σ (C.word w)) with hμ
  set ν : Measure (SigOn S → ℝ) := ∑ w, μ w with hν
  have hνf : IsFiniteMeasure ν := by rw [hν]; infer_instance
  set A : Fin M → Set (SigOn S → ℝ) := fun w => C.dec ⁻¹' {w} with hA
  have hAm : ∀ w, MeasurableSet (A w) := fun w => C.dec_meas (measurableSet_singleton w)
  set δ : ℝ≥0∞ := ENNReal.ofReal (η / (M + 1)) with hδ
  have hδ0 : 0 < δ := ENNReal.ofReal_pos.2 (by positivity)
  have hex : ∀ w, ∃ B ∈ measurableCylinders (fun _ : SigOn S => ℝ), ν (B ∆ A w) < δ := fun w =>
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing isSetRing_measurableCylinders
      ⟨{univ}, countable_singleton _, by simpa using univ_mem_measurableCylinders (fun _ : SigOn S => ℝ), by simp⟩
      generateFrom_measurableCylinders.symm (hAm w) hδ0
  choose B hB hBA using hex
  have hB2 : ∀ w, ∃ (I : Finset (SigOn S)) (t : Set (∀ _ : I, ℝ)), MeasurableSet t ∧
      B w = cylinder I t := fun w => (mem_measurableCylinders _).1 (hB w)
  choose I t ht hBt using hB2
  set J : Finset (SigOn S) := Finset.univ.biUnion I with hJ
  have hIJ : ∀ w, I w ⊆ J := fun w => Finset.subset_biUnion_of_mem I (Finset.mem_univ w)
  set r : ∀ w, (J → ℝ) → (I w → ℝ) := fun w y i => y ⟨i.1, hIJ w i.2⟩ with hr
  have hrm : ∀ w, Measurable (r w) := fun w =>
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  set t' : Fin M → Set (J → ℝ) := fun w => r w ⁻¹' t w with ht'
  have hBJ : ∀ w y, y ∈ B w ↔ (fun i : J => y i.1) ∈ t' w := fun w y => by
    rw [hBt w]; exact Iff.rfl
  set D0 : Fin M → Set (J → ℝ) := fun w => t' w \ ⋃ v ∈ Finset.univ.filter (· < w), t' v with hD0
  have ht'm : ∀ w, MeasurableSet (t' w) := fun w => hrm w (ht w)
  have hD0m : ∀ w, MeasurableSet (D0 w) := fun w =>
    (ht'm w).diff (Finset.measurableSet_biUnion _ fun v _ => ht'm v)
  obtain ⟨n, e', hon, hspan⟩ := exists_orthonormal_extension he (fun h : J => h.1.1)
  set E := Sum.elim e e' with hE
  refine ⟨n, e', hon, ?_⟩
  set Φ : (ι ⊕ Fin n → ℝ) → (J → ℝ) := fun z h => σ * ∑ i, inner ℝ (E i) h.1.1 * z i with hΦ
  have hΦm : Measurable Φ := measurable_pi_iff.2 fun h =>
    (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _).const_mul _
  refine ⟨fun w => Φ ⁻¹' D0 w, fun w => hΦm (hD0m w), ?_, fun w => ?_⟩
  · intro w w' hne
    refine Disjoint.preimage _ ?_
    rw [Set.disjoint_left]
    intro y hy hy'
    rcases lt_or_gt_of_ne hne with h | h
    · exact hy'.2 (mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ w, h⟩)) hy.1)
    · exact hy.2 (mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ w', h⟩)) hy'.1)
  · set x := C.word w with hx
    have hxp : MemLp x 2 volume := (C.bandlimited w).memLp
    rw [← map_shift_orthonormal hW hon, Measure.real]
    have hbm : Measurable fun ω => fun i => (∫ s, x s * E i s) / σ + W (E i) ω :=
      measurable_pi_iff.2 fun i => (hW.measurable (E i)).const_add _
    rw [Measure.map_apply hbm (hΦm (hD0m w)).compl]
    have hae : ∀ᵐ ω ∂P, ∀ h : J, Φ (fun i => (∫ s, x s * E i s) / σ + W (E i) ω) h
        = obs W S σ x ω h.1 := by
      rw [ae_all_iff]
      intro h
      filter_upwards [hW.ae_linear E (fun i => inner ℝ (E i) h.1.1) h.1.1 (hspan h)] with ω hω
      have h1 : ∫ s, x s * h.1.1 s = ∑ i, inner ℝ (E i) h.1.1 * ∫ s, x s * E i s := by
        rw [integral_mul_eq_inner hxp]
        conv_lhs => rw [hspan h]
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_right, integral_mul_eq_inner hxp]
      simp only [hΦ, obs]
      rw [hω, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have hsub : P ((fun ω => fun i => (∫ s, x s * E i s) / σ + W (E i) ω) ⁻¹' (Φ ⁻¹' D0 w)ᶜ)
        ≤ ENNReal.ofReal ε + ∑ _v : Fin M, δ := by
      calc _ ≤ P ({ω | C.dec (obs W S σ x ω) ≠ w} ∪
              ⋃ v, (obs W S σ x) ⁻¹' (B v ∆ A v)) := by
            refine measure_mono_ae ?_
            filter_upwards [hae] with ω hω hmem
            by_contra hcon
            simp only [mem_union, mem_setOf_eq, mem_iUnion, mem_preimage, not_or, not_not,
              not_exists] at hcon
            obtain ⟨hdec, hno⟩ := hcon
            have hiff : ∀ v, obs W S σ x ω ∈ B v ↔ v = w := fun v => by
              have h1 : obs W S σ x ω ∈ A v ↔ v = w := by
                simp only [hA, mem_preimage, mem_singleton_iff, hdec]; exact eq_comm
              have h2 := hno v
              rw [Set.mem_symmDiff] at h2
              tauto
            apply hmem
            have hfun : Φ (fun i => (∫ s, x s * E i s) / σ + W (E i) ω)
                = fun h : J => obs W S σ x ω h.1 := funext hω
            change Φ (fun i => (∫ s, x s * E i s) / σ + W (E i) ω) ∈ D0 w
            rw [hfun]
            refine ⟨(hBJ w _).1 ((hiff w).2 rfl), ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, not_exists]
            intro v hv hmem'
            exact hv.ne ((hiff v).1 ((hBJ v _).2 hmem'))
        _ ≤ P {ω | C.dec (obs W S σ x ω) ≠ w} + ∑ v, P ((obs W S σ x) ⁻¹' (B v ∆ A v)) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
        _ ≤ _ := by
            refine add_le_add (herr w) (Finset.sum_le_sum fun v _ => ?_)
            have hBv : MeasurableSet (B v ∆ A v) :=
              (MeasurableSet.of_mem_measurableCylinders (hB v)).symmDiff (hAm v)
            rw [← Measure.map_apply (measurable_obs hW S σ x) hBv]
            refine le_trans ?_ (hBA v).le
            rw [hν, Measure.finsetSum_apply]
            exact Finset.single_le_sum (f := fun w => μ w (B v ∆ A v)) (fun _ _ => zero_le)
              (Finset.mem_univ w)
    have hfin : ENNReal.ofReal ε + ∑ _v : Fin M, δ ≤ ENNReal.ofReal (ε + η) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_add hε hη.le, hδ, ← ENNReal.ofReal_natCast M,
        ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hsub.trans hfin)

/-- **Converse in orthonormal coordinates.** For any code and any finite orthonormal family `e`,
the code size is controlled by the message-averaged energies `λ i` along `e` and by the
remaining energy. -/
theorem code_converse (hW : IsWhiteNoise W P) {S : Set ℝ} {M : ℕ} (hM : 0 < M) (C : Code S M)
    {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε : 0 ≤ ε) (herr : ∀ w, C.err W P σ w ≤ ENNReal.ofReal ε)
    {ι : Type*} [Fintype ι] {e : ι → Sig} (he : Orthonormal ℝ e) :
    (1 - ε) * Real.log M ≤ Real.log 2
      + ∑ i, Real.log (1 + (∑ w, (∫ t, C.word w t * e i t) ^ 2) / M / σ ^ 2) / 2
      + ((∑ w, ∫ t, C.word w t ^ 2) / M
          - ∑ i, (∑ w, (∫ t, C.word w t * e i t) ^ 2) / M) / σ ^ 2 / 2 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM1
  refine le_of_forall_pos_le_add fun η' hη' => ?_
  set η := η' / (Real.log M + 1) with hη
  have hηp : 0 < η := by positivity
  obtain ⟨n, e', hon, D, hDm, hdis, hDe⟩ := reduce_decoder hW C hσ hε herr he hηp
  set E := Sum.elim e e' with hE
  set b : Fin M → ι ⊕ Fin n → ℝ := fun w i => (∫ t, C.word w t * E i t) / σ with hb
  set lam : ι → ℝ := fun i => (∑ w, (∫ t, C.word w t * e i t) ^ 2) / M / σ ^ 2 with hlam
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => by
    simp only [hlam]; exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      hMp.le) (sq_nonneg _)
  set v : ι ⊕ Fin n → ℝ := Sum.elim (fun i => 1 + lam i) fun _ => 1 with hv
  have hvp : ∀ i, 0 < v i := by
    rintro (i | j)
    · simp only [hv, Sum.elim_inl]; linarith [hlam0 i]
    · simp only [hv, Sum.elim_inr]; exact one_pos
  have hf := fano_gaussian hM b hvp D hDm hdis hDe
  have hbess : ∀ w, ∑ i, b w i ^ 2 ≤ (∫ t, C.word w t ^ 2) / σ ^ 2 := fun w => by
    have hxp := (C.bandlimited w).memLp
    have h1 := hon.sum_inner_products_le (s := Finset.univ) (hxp.toLp _)
    have h2 : ‖hxp.toLp _‖ ^ 2 = ∫ t, C.word w t ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← integral_mul_eq_inner hxp]
      refine integral_congr_ae ?_
      filter_upwards [hxp.coeFn_toLp] with t ht
      rw [ht, sq]
    rw [h2] at h1
    simp only [hb, div_pow]
    rw [← Finset.sum_div]
    gcongr
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
    rw [integral_mul_eq_inner hxp, real_inner_comm, Real.norm_eq_abs, sq_abs]
  have hsumb : ∀ i, ∑ w, b w (Sum.inl i) ^ 2 = M * lam i := fun i => by
    simp only [hb, hlam, hE, Sum.elim_inl, div_pow]
    rw [← Finset.sum_div]; field_simp
  have hsplit : ∑ w, ∑ i, (Real.log (v i) / 2 + (1 + b w i ^ 2) / (2 * v i) - 1 / 2)
      = M * ∑ i, Real.log (1 + lam i) / 2 + (∑ w, ∑ j, b w (Sum.inr j) ^ 2) / 2 := by
    rw [Finset.sum_comm, Fintype.sum_sum_type, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hp : 0 < 1 + lam i := by linarith [hlam0 i]
      simp only [hv, Sum.elim_inl]
      have h1 : ∀ w, Real.log (1 + lam i) / 2 + (1 + b w (Sum.inl i) ^ 2) / (2 * (1 + lam i)) - 1 / 2
          = (Real.log (1 + lam i) / 2 + 1 / (2 * (1 + lam i)) - 1 / 2)
            + 1 / (2 * (1 + lam i)) * b w (Sum.inl i) ^ 2 := fun w => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumb, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    · rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M))), Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hv, Sum.elim_inr, Real.log_one]; ring
  have hrest : ∑ w, ∑ j, b w (Sum.inr j) ^ 2
      ≤ (∑ w, ∫ t, C.word w t ^ 2) / σ ^ 2 - M * ∑ i, lam i := by
    have h1 : ∑ w, ∑ i, b w i ^ 2 ≤ (∑ w, ∫ t, C.word w t ^ 2) / σ ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_le_sum fun w _ => hbess w
    simp_rw [Fintype.sum_sum_type] at h1
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := (Finset.univ : Finset (Fin M)))
      (t := (Finset.univ : Finset ι))] at h1
    simp_rw [hsumb] at h1
    rw [← Finset.mul_sum] at h1
    linarith
  rw [hsplit, add_div, mul_div_cancel_left₀ _ hMp.ne'] at hf
  have hη2 : η * Real.log M ≤ η' := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h7 : (∑ w, ∑ j, b w (Sum.inr j) ^ 2) / 2 / M
      ≤ ((∑ w, ∫ t, C.word w t ^ 2) / M
          - ∑ i, (∑ w, (∫ t, C.word w t * e i t) ^ 2) / M) / σ ^ 2 / 2 := by
    have h8 : ∑ i, (∑ w, (∫ t, C.word w t * e i t) ^ 2) / M = σ ^ 2 * ∑ i, lam i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hlam]; field_simp
    rw [h8, div_div, div_le_iff₀ (by positivity)]
    refine hrest.trans (le_of_eq ?_)
    field_simp
  have h9 : (1 - (ε + η)) * Real.log M = (1 - ε) * Real.log M - η * Real.log M := by ring
  rw [h9] at hf
  linarith

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
