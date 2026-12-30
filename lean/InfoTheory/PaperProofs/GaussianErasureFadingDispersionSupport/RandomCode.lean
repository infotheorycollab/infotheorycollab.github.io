import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Model

/-! # Random coding with a maximum-score decoder -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

/-- Two received blocks have the same gains, and the same outputs wherever the gain is not zero. -/
def SameActive {n : ℕ} (o o' : Fin n → ℝ × ℝ) : Prop :=
  ∀ i, (o i).1 = (o' i).1 ∧ ((o i).1 ≠ 0 → (o i).2 = (o' i).2)

/-- A decoder that does not use the outputs at zero gain. -/
def Blind {n M : ℕ} (dec : (Fin n → ℝ × ℝ) → Fin M) : Prop :=
  ∀ o o', SameActive o o' → dec o = dec o'

/-- Some codebook does at least as well as the average of the union bound over independent
codewords with law `Q`.  The first error term is bounded word by word by `F + R x`; the excess
`t m` over `F` of each message is controlled on average over the messages. -/
theorem exists_codebook {n M : ℕ} (hM : 1 ≤ M) (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q]
    {S : (Fin n → ℝ) × (Fin n → ℝ × ℝ) → ℝ} (hS : Measurable S)
    (hSb : ∀ x o o', SameActive o o' → S (x, o) = S (x, o'))
    {B : Set (Fin n → ℝ)} (hB : ∀ᵐ x ∂Q, x ∈ B)
    {Gd : Set (Fin n → ℝ × ℝ)} (hGd : MeasurableSet Gd) (a : ℝ)
    {F : ℝ} {R : (Fin n → ℝ) → ℝ} (hR : ∀ x, 0 ≤ R x) (hRi : Integrable R Q)
    (hFR : ∀ x ∈ B, (blockLaw μH n).real
      {ω | ¬ (received x ω ∈ Gd ∧ a < S (x, received x ω))} ≤ F + R x) :
    ∃ (enc : Fin M → Fin n → ℝ) (dec : (Fin n → ℝ × ℝ) → Fin M) (t : Fin M → ℝ),
      Measurable dec ∧ Blind dec ∧ (∀ m, enc m ∈ B) ∧ (∀ m, 0 ≤ t m) ∧
      (∀ m, errorProb μH enc dec m ≤ F + t m) ∧ (∑ m, t m) / M ≤ (∫ x, R x ∂Q) +
        M * ∫ x, ∫ x', (blockLaw μH n).real {ω | received x ω ∈ Gd ∧ a < S (x, received x ω) ∧
          S (x, received x ω) ≤ S (x', received x ω)} ∂Q ∂Q := by
  classical
  set Λ := blockLaw μH n with hΛ
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  let m0 : Fin M := ⟨0, hM⟩
  -- joint measurability of the received block
  have hrec : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ × ℝ) => received p.1 p.2 := by
    refine Measurable.of_eval fun i => ?_
    unfold received receive
    have h1 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ × ℝ) => p.1 i :=
      (measurable_pi_apply i).comp measurable_fst
    have h2 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ × ℝ) => p.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    fun_prop
  -- the decoder
  let pat (enc : Fin M → Fin n → ℝ) (o : Fin n → ℝ × ℝ) : Fin M → Fin M → Bool :=
    fun m m' => decide (S (enc m', o) < S (enc m, o))
  let pick (p : Fin M → Fin M → Bool) : Fin M :=
    if h : ∃ m, ∀ m', m' ≠ m → p m m' = true then h.choose else m0
  have hdec (enc : Fin M → Fin n → ℝ) : Measurable fun o => pick (pat enc o) := by
    have h1 : Measurable (pat enc) := by
      refine Measurable.of_eval fun m => Measurable.of_eval fun m' => ?_
      apply measurable_to_bool
      have e : (fun o => pat enc o m m') ⁻¹' {true} = {o | S (enc m', o) < S (enc m, o)} := by
        ext o; simp [pat]
      rw [e]
      exact measurableSet_lt (hS.comp (measurable_const.prodMk measurable_id))
        (hS.comp (measurable_const.prodMk measurable_id))
    exact (measurable_of_finite pick).comp h1
  have hpick (p : Fin M → Fin M → Bool) (m : Fin M) (hm : ∀ m', m' ≠ m → p m m' = true)
      (hanti : ∀ m m', p m m' = true → p m' m = false) : pick p = m := by
    have h : ∃ m, ∀ m', m' ≠ m → p m m' = true := ⟨m, hm⟩
    simp only [pick, dif_pos h]
    by_contra hne
    have h1 := h.choose_spec m (Ne.symm hne)
    have h2 := hanti _ _ h1
    rw [hm _ hne] at h2
    exact Bool.noConfusion h2
  -- the two error terms
  let e1 : (Fin n → ℝ) → ℝ := fun x =>
    Λ.real {ω | ¬ (received x ω ∈ Gd ∧ a < S (x, received x ω))}
  let e2 : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p =>
    Λ.real {ω | received p.1 ω ∈ Gd ∧ a < S (p.1, received p.1 ω) ∧
      S (p.1, received p.1 ω) ≤ S (p.2, received p.1 ω)}
  have he2m : Measurable e2 := by
    have r1 : Measurable fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ × ℝ) =>
        received q.1.1 q.2 :=
      hrec.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have s1 : Measurable fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ × ℝ) =>
        S (q.1.1, received q.1.1 q.2) :=
      hS.comp ((measurable_fst.comp measurable_fst).prodMk r1)
    have s2 : Measurable fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ × ℝ) =>
        S (q.1.2, received q.1.1 q.2) :=
      hS.comp ((measurable_snd.comp measurable_fst).prodMk r1)
    have hA : MeasurableSet {q : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ × ℝ) |
        received q.1.1 q.2 ∈ Gd ∧ a < S (q.1.1, received q.1.1 q.2) ∧
          S (q.1.1, received q.1.1 q.2) ≤ S (q.1.2, received q.1.1 q.2)} :=
      (r1 hGd).inter ((measurableSet_lt measurable_const s1).inter (measurableSet_le s1 s2))
    exact (measurable_measure_prodMk_left (ν := Λ) hA).ennreal_toReal
  have hb2 (p) : 0 ≤ e2 p ∧ e2 p ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  -- union bound for a fixed codebook
  have herr (enc : Fin M → Fin n → ℝ) (m : Fin M) :
      errorProb μH enc (fun o => pick (pat enc o)) m ≤ e1 (enc m) +
        ∑ m' ∈ Finset.univ.erase m, e2 (enc m, enc m') := by
    have hsub : {ω | pick (pat enc (received (enc m) ω)) ≠ m} ⊆
        {ω | ¬ (received (enc m) ω ∈ Gd ∧ a < S (enc m, received (enc m) ω))} ∪
        ⋃ m' ∈ Finset.univ.erase m, {ω | received (enc m) ω ∈ Gd ∧
          a < S (enc m, received (enc m) ω) ∧
          S (enc m, received (enc m) ω) ≤ S (enc m', received (enc m) ω)} := by
      intro ω hω
      by_cases h : received (enc m) ω ∈ Gd ∧ a < S (enc m, received (enc m) ω)
      · refine Or.inr ?_
        by_contra hno
        apply hω
        refine hpick _ m (fun m' hm' => ?_) fun i j hij => ?_
        · simp only [pat, decide_eq_true_eq]
          by_contra hle
          exact hno (mem_iUnion₂.2 ⟨m', Finset.mem_erase.2 ⟨hm', Finset.mem_univ _⟩,
            h.1, h.2, not_lt.1 hle⟩)
        · simp only [pat, decide_eq_true_eq, decide_eq_false_iff_not] at hij ⊢
          exact not_lt.2 hij.le
      · exact Or.inl h
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    gcongr
    exact measureReal_biUnion_finset_le _ _
  -- averaging over the codebook
  let Pm : Measure (Fin M → Fin n → ℝ) := Measure.pi fun _ => Q
  let f : (Fin M → Fin n → ℝ) → ℝ := fun enc =>
    (∑ m, (R (enc m) + ∑ m' ∈ Finset.univ.erase m, e2 (enc m, enc m'))) / M
  have hev (m : Fin M) : Measurable fun enc : Fin M → Fin n → ℝ => enc m := measurable_pi_apply m
  have hmp (m : Fin M) : MeasurePreserving (fun enc : Fin M → Fin n → ℝ => enc m) Pm Q :=
    measurePreserving_eval (fun _ : Fin M => Q) m
  have i1 (m : Fin M) : Integrable (fun enc : Fin M → Fin n → ℝ => R (enc m)) Pm :=
    (hmp m).integrable_comp_of_integrable hRi
  have i2 (m m' : Fin M) : Integrable (fun enc : Fin M → Fin n → ℝ => e2 (enc m, enc m')) Pm :=
    .of_bound (he2m.comp ((hev m).prodMk (hev m'))).aestronglyMeasurable 1
      (.of_forall fun enc => by rw [Real.norm_of_nonneg (hb2 _).1]; exact (hb2 _).2)
  have v1 (m : Fin M) : ∫ enc : Fin M → Fin n → ℝ, R (enc m) ∂Pm = ∫ x, R x ∂Q := by
    have h := integral_map (μ := Pm) (hev m).aemeasurable (f := R)
      (by rw [(hmp m).map_eq]; exact hRi.aestronglyMeasurable)
    rw [(hmp m).map_eq] at h; exact h.symm
  have v2 (m m' : Fin M) (hne : m ≠ m') : ∫ enc : Fin M → Fin n → ℝ, e2 (enc m, enc m') ∂Pm =
      ∫ x, ∫ x', e2 (x, x') ∂Q ∂Q := by
    have hind : iIndepFun (fun (i : Fin M) (enc : Fin M → Fin n → ℝ) => enc i) Pm :=
      iIndepFun_pi (μ := fun _ : Fin M => Q) (X := fun _ x => x) fun _ => aemeasurable_id
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hev m).aemeasurable (hev m').aemeasurable).1
      (hind.indepFun hne)
    rw [(hmp m).map_eq, (hmp m').map_eq] at h1
    have h := integral_map (μ := Pm) ((hev m).prodMk (hev m')).aemeasurable (f := e2)
      he2m.aestronglyMeasurable
    rw [h1] at h
    rw [← h]
    exact integral_prod _ (.of_bound he2m.aestronglyMeasurable 1 (.of_forall fun p => by
      rw [Real.norm_of_nonneg (hb2 _).1]; exact (hb2 _).2))
  have i3 (m : Fin M) : Integrable (fun enc : Fin M → Fin n → ℝ =>
      R (enc m) + ∑ m' ∈ Finset.univ.erase m, e2 (enc m, enc m')) Pm :=
    (i1 m).add (integrable_finsetSum _ fun m' _ => i2 m m')
  have hf : Integrable f Pm := (integrable_finsetSum _ fun m _ => i3 m).div_const _
  have hR0 : 0 ≤ ∫ x, ∫ x', e2 (x, x') ∂Q ∂Q :=
    integral_nonneg fun x => integral_nonneg fun x' => (hb2 _).1
  have hfI : ∫ enc, f enc ∂Pm ≤ (∫ x, R x ∂Q) + M * ∫ x, ∫ x', e2 (x, x') ∂Q ∂Q := by
    simp only [f]
    rw [integral_div, integral_finsetSum _ fun m _ => i3 m, div_le_iff₀ hMpos]
    have h1 (m : Fin M) : ∫ enc : Fin M → Fin n → ℝ, (R (enc m) +
        ∑ m' ∈ Finset.univ.erase m, e2 (enc m, enc m')) ∂Pm ≤
        (∫ x, R x ∂Q) + M * ∫ x, ∫ x', e2 (x, x') ∂Q ∂Q := by
      rw [integral_add (i1 m) (integrable_finsetSum _ fun m' _ => i2 m m'),
        integral_finsetSum _ fun m' _ => i2 m m', v1]
      have h2 : ∑ m' ∈ Finset.univ.erase m, ∫ enc : Fin M → Fin n → ℝ, e2 (enc m, enc m') ∂Pm =
          ∑ m' ∈ Finset.univ.erase m, ∫ x, ∫ x', e2 (x, x') ∂Q ∂Q :=
        Finset.sum_congr rfl fun m' hm' => v2 m m' (Finset.ne_of_mem_erase hm').symm
      rw [h2, Finset.sum_const, nsmul_eq_mul]
      gcongr
      have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin M))) (a := m)
      simpa using this
    calc _ ≤ ∑ _m : Fin M, ((∫ x, R x ∂Q) + M * ∫ x, ∫ x', e2 (x, x') ∂Q ∂Q) :=
          Finset.sum_le_sum fun m _ => h1 m
      _ = _ := by simp; ring
  have hnull : Pm {enc | ¬ ∀ m, enc m ∈ B} = 0 := by
    have : ∀ᵐ enc ∂Pm, ∀ m, enc m ∈ B := by
      rw [ae_all_iff]; intro m
      exact (hmp m).quasiMeasurePreserving.ae hB
    exact this
  obtain ⟨enc, henc, hle⟩ := exists_notMem_null_le_integral hf hnull
  have hencB : ∀ m, enc m ∈ B := by simpa using henc
  refine ⟨enc, fun o => pick (pat enc o),
    fun m => R (enc m) + ∑ m' ∈ Finset.univ.erase m, e2 (enc m, enc m'), hdec enc,
    fun o o' h => ?_, hencB, fun m => add_nonneg (hR _) (Finset.sum_nonneg fun m' _ => (hb2 _).1),
    fun m => ?_, hle.trans hfI⟩
  · have : pat enc o = pat enc o' := by
      funext m m'
      simp only [pat, hSb _ o o' h]
    simp only [this]
  · have h1 := herr enc m
    have h2 : e1 (enc m) ≤ F + R (enc m) := hFR _ (hencB m)
    linarith

/-- **Keeping the better half.**  If the excess `t m` has mean at most `ρ` over `2 M` messages, then
`M` messages have excess at most `2 ρ`. -/
theorem keep_half {n M : ℕ} (hM : 1 ≤ M) {F ρ : ℝ} (hρ : 0 < ρ)
    {enc : Fin (2 * M) → Fin n → ℝ} {dec : (Fin n → ℝ × ℝ) → Fin (2 * M)} (hdec : Measurable dec)
    (hb : Blind dec) {t : Fin (2 * M) → ℝ} (ht : ∀ m, 0 ≤ t m)
    (herr : ∀ m, errorProb μH enc dec m ≤ F + t m)
    (havg : (∑ m, t m) / ((2 * M : ℕ) : ℝ) ≤ ρ) :
    ∃ (f : Fin M → Fin (2 * M)) (dec' : (Fin n → ℝ × ℝ) → Fin M), Measurable dec' ∧ Blind dec' ∧
      ∀ m, errorProb μH (fun j => enc (f j)) dec' m ≤ F + 2 * ρ := by
  classical
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set G : Finset (Fin (2 * M)) := Finset.univ.filter fun m => t m ≤ 2 * ρ with hG
  have hbad : (Gᶜ.card : ℝ) ≤ M := by
    push_cast at havg
    rw [div_le_iff₀ (by positivity)] at havg
    have h1 : 2 * ρ * (Gᶜ.card : ℝ) ≤ 2 * ρ * M := by
      calc 2 * ρ * (Gᶜ.card : ℝ) = ∑ _m ∈ Gᶜ, 2 * ρ := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ m ∈ Gᶜ, t m := Finset.sum_le_sum fun m hm => by
            simp only [hG, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              not_le] at hm
            exact hm.le
        _ ≤ ∑ m, t m := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun m _ _ => ht m
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hcard : Fintype.card (Fin M) ≤ Fintype.card G := by
    rw [Fintype.card_fin, Fintype.card_coe]
    have h2 := Finset.card_add_card_compl G
    rw [Fintype.card_fin] at h2
    have h3 : Gᶜ.card ≤ M := by exact_mod_cast hbad
    omega
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : Fin M → Fin (2 * M) := fun j => (i j : Fin (2 * M))
  have hf : Function.Injective f := Subtype.val_injective.comp i.injective
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine ⟨f, fun o => Function.invFun f (dec o),
    (measurable_of_finite (Function.invFun f)).comp hdec,
    fun o o' h => congrArg (Function.invFun f) (hb o o' h), fun j => ?_⟩
  have h1 : t (f j) ≤ 2 * ρ := (Finset.mem_filter.1 (i j).2).2
  have h2 : errorProb μH (fun j => enc (f j)) (fun o => Function.invFun f (dec o)) j ≤
      errorProb μH enc dec (f j) := by
    refine measureReal_mono fun ω hω => ?_
    intro h
    apply hω
    show Function.invFun f (dec (received (enc (f j)) ω)) = j
    rw [h]
    exact Function.leftInverse_invFun hf j
  linarith [herr (f j)]

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
