import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Model

/-! Time sharing between two codes for the two-way relay channel, by concatenation in time. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-! ### Projections of uniform and Gaussian laws -/

lemma mp_unif_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] :
    MeasurePreserving (Prod.fst : α × β → α) (unif (α × β)) (unif α) := by
  refine ⟨measurable_fst, Measure.ext fun s hs => ?_⟩
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_map (measurable_one.indicator hs) measurable_fst, lintegral_unif, lintegral_unif,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hb : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp
  have hb' : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := by simp
  have ha : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  rw [← mul_assoc, ENNReal.mul_inv (Or.inl ha) (Or.inr hb), mul_comm (Fintype.card α : ℝ≥0∞)⁻¹,
    ← mul_assoc, ENNReal.mul_inv_cancel hb hb', one_mul]

lemma mp_unif_equiv {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] (e : α ≃ β) :
    MeasurePreserving e (unif α) (unif β) := by
  haveI : Nonempty β := e.symm.nonempty
  have he : Measurable e := measurable_of_countable _
  refine ⟨he, Measure.ext fun s hs => ?_⟩
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_map (measurable_one.indicator hs) he, lintegral_unif, lintegral_unif,
    Fintype.card_congr e]
  exact Equiv.sum_comp e fun b => (Fintype.card β : ℝ≥0∞)⁻¹ * s.indicator 1 b

lemma mp_gam_comp {n k : ℕ} (e : Fin k → Fin n) (he : Function.Injective e) :
    MeasurePreserving (fun z : V n => fun i => z (e i)) (gam n 1) (gam k 1) := by
  refine ⟨by fun_prop, ?_⟩
  have h1 : iIndepFun (fun (i : Fin n) (z : V n) => z i) (gam n 1) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h2 := h1.precomp he
  have h3 := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (e i)).aemeasurable)).1 h2
  refine h3.trans ?_
  unfold gam
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal) (e i)).map_eq

/-- Restriction of three blocks to some of their coordinates. -/
def sub3 {n k : ℕ} (e : Fin k → Fin n) (z : Tr n) : Tr k :=
  (fun i => z.1 (e i), fun i => z.2.1 (e i), fun i => z.2.2 (e i))

lemma mp_sub3 {n k : ℕ} (e : Fin k → Fin n) (he : Function.Injective e) :
    MeasurePreserving (sub3 e) (Drift.noise n 1 1 1) (Drift.noise k 1 1 1) :=
  (mp_gam_comp e he).prod ((mp_gam_comp e he).prod (mp_gam_comp e he))

/-! ### Concatenated encoders -/

section Glue

variable {n₁ n₂ : ℕ} {α₁ α₂ : Type*}

/-- A causal encoder for the first `n₁` symbols followed by one for the last `n₂` symbols. -/
def glue (f₁ : (i : Fin n₁) → α₁ → (Fin i → ℝ) → ℝ) (f₂ : (i : Fin n₂) → α₂ → (Fin i → ℝ) → ℝ)
    (i : Fin (n₁ + n₂)) (m : α₁ × α₂) (p : Fin i → ℝ) : ℝ :=
  if h : (i : ℕ) < n₁ then f₁ ⟨i, h⟩ m.1 p
  else f₂ ⟨i - n₁, by have := i.2; omega⟩ m.2
    fun t => p ⟨n₁ + t, by have := t.2; simp only at this; omega⟩

variable (f₁ : (i : Fin n₁) → α₁ → (Fin i → ℝ) → ℝ) (f₂ : (i : Fin n₂) → α₂ → (Fin i → ℝ) → ℝ)

lemma glue_left (i : Fin n₁) (m : α₁ × α₂) (y : V (n₁ + n₂)) :
    glue f₁ f₂ (Fin.castAdd n₂ i) m (past _ y) =
      f₁ i m.1 (past i fun t => y (Fin.castAdd n₂ t)) := by
  have h : ((Fin.castAdd n₂ i : Fin (n₁ + n₂)) : ℕ) < n₁ := i.2
  unfold glue
  rw [dif_pos h]
  rfl

lemma index_congr {j j' : Fin n₂} (h : j = j') (m : α₂) (y : V n₂) :
    f₂ j m (past j y) = f₂ j' m (past j' y) := by subst h; rfl

lemma glue_right (i : Fin n₂) (m : α₁ × α₂) (y : V (n₁ + n₂)) :
    glue f₁ f₂ (Fin.natAdd n₁ i) m (past _ y) =
      f₂ i m.2 (past i fun t => y (Fin.natAdd n₁ t)) := by
  have h : ¬ ((Fin.natAdd n₁ i : Fin (n₁ + n₂)) : ℕ) < n₁ := by simp
  unfold glue
  rw [dif_neg h]
  exact index_congr f₂ (j := ⟨(Fin.natAdd n₁ i : Fin (n₁ + n₂)) - n₁, by simp⟩) (j' := i)
    (Fin.ext (by simp)) m.2 fun t => y (Fin.natAdd n₁ t)

lemma measurable_glue (h₁ : ∀ i m, Measurable (f₁ i m)) (h₂ : ∀ i m, Measurable (f₂ i m))
    (i : Fin (n₁ + n₂)) (m : α₁ × α₂) : Measurable (glue f₁ f₂ i m) := by
  by_cases h : (i : ℕ) < n₁
  · have : glue f₁ f₂ i m = f₁ ⟨i, h⟩ m.1 := by funext p; unfold glue; rw [dif_pos h]
    rw [this]; exact h₁ _ _
  · have : glue f₁ f₂ i m = fun p => f₂ ⟨i - n₁, by have := i.2; omega⟩ m.2
        fun t => p ⟨n₁ + t, by have := t.2; simp only at this; omega⟩ := by
      funext p; unfold glue; rw [dif_neg h]
    rw [this]
    exact (h₂ _ _).comp (measurable_pi_iff.mpr fun t => measurable_pi_apply _)

end Glue

namespace Code

variable {n₁ n₂ A₁ A₂ B₁ B₂ : ℕ}

/-- Concatenation of two codes in time. -/
def concat (c₁ : Code n₁ A₁ B₁) (c₂ : Code n₂ A₂ B₂) : Code (n₁ + n₂) (A₁ * A₂) (B₁ * B₂) where
  fA i a := glue c₁.fA c₂.fA i (finProdFinEquiv.symm a)
  fB i b := glue c₁.fB c₂.fB i (finProdFinEquiv.symm b)
  fR i := glue (fun i (_ : Unit) => c₁.fR i) (fun i (_ : Unit) => c₂.fR i) i ((), ())
  dA a y := finProdFinEquiv (c₁.dA (finProdFinEquiv.symm a).1 fun i => y (Fin.castAdd n₂ i),
    c₂.dA (finProdFinEquiv.symm a).2 fun i => y (Fin.natAdd n₁ i))
  dB b y := finProdFinEquiv (c₁.dB (finProdFinEquiv.symm b).1 fun i => y (Fin.castAdd n₂ i),
    c₂.dB (finProdFinEquiv.symm b).2 fun i => y (Fin.natAdd n₁ i))
  mfA i a := measurable_glue _ _ c₁.mfA c₂.mfA i _
  mfB i b := measurable_glue _ _ c₁.mfB c₂.mfB i _
  mfR i := measurable_glue _ _ (fun i _ => c₁.mfR i) (fun i _ => c₂.mfR i) i _
  mdA a := (measurable_of_countable _).comp
    (((c₁.mdA _).comp (by fun_prop)).prodMk ((c₂.mdA _).comp (by fun_prop)))
  mdB b := (measurable_of_countable _).comp
    (((c₁.mdB _).comp (by fun_prop)).prodMk ((c₂.mdB _).comp (by fun_prop)))

variable (c₁ : Code n₁ A₁ B₁) (c₂ : Code n₂ A₂ B₂)

/-- Messages of the first code. -/
def msg₁ (m : Fin (A₁ * A₂) × Fin (B₁ * B₂)) : Fin A₁ × Fin B₁ :=
  ((finProdFinEquiv.symm m.1).1, (finProdFinEquiv.symm m.2).1)
/-- Messages of the second code. -/
def msg₂ (m : Fin (A₁ * A₂) × Fin (B₁ * B₂)) : Fin A₂ × Fin B₂ :=
  ((finProdFinEquiv.symm m.1).2, (finProdFinEquiv.symm m.2).2)

lemma concat_outputs₁ (m : Fin (A₁ * A₂) × Fin (B₁ * B₂)) (z : Tr (n₁ + n₂)) :
    sub3 (Fin.castAdd n₂) ((c₁.concat c₂).outputs m z) =
      c₁.outputs (msg₁ m) (sub3 (Fin.castAdd n₂) z) := by
  refine c₁.outputs_unique _ _ _ fun i => ?_
  obtain ⟨h1, h2, h3⟩ := (c₁.concat c₂).outputs_spec m z (Fin.castAdd n₂ i)
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (glue_left c₁.fA c₂.fA i _ _)
      (glue_left c₁.fB c₂.fB i _ _)) rfl
  · exact congrArg₂ (· + ·) (glue_left (fun i (_ : Unit) => c₁.fR i) (fun i (_ : Unit) => c₂.fR i)
      i ((), ()) _) rfl
  · exact congrArg₂ (· + ·) (glue_left (fun i (_ : Unit) => c₁.fR i) (fun i (_ : Unit) => c₂.fR i)
      i ((), ()) _) rfl

lemma concat_outputs₂ (m : Fin (A₁ * A₂) × Fin (B₁ * B₂)) (z : Tr (n₁ + n₂)) :
    sub3 (Fin.natAdd n₁) ((c₁.concat c₂).outputs m z) =
      c₂.outputs (msg₂ m) (sub3 (Fin.natAdd n₁) z) := by
  refine c₂.outputs_unique _ _ _ fun i => ?_
  obtain ⟨h1, h2, h3⟩ := (c₁.concat c₂).outputs_spec m z (Fin.natAdd n₁ i)
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (glue_right c₁.fA c₂.fA i _ _)
      (glue_right c₁.fB c₂.fB i _ _)) rfl
  · exact congrArg₂ (· + ·) (glue_right (fun i (_ : Unit) => c₁.fR i) (fun i (_ : Unit) => c₂.fR i)
      i ((), ()) _) rfl
  · exact congrArg₂ (· + ·) (glue_right (fun i (_ : Unit) => c₁.fR i) (fun i (_ : Unit) => c₂.fR i)
      i ((), ()) _) rfl

/-- Projection to the first code. -/
def pr₁ (ω : (Fin (A₁ * A₂) × Fin (B₁ * B₂)) × Tr (n₁ + n₂)) : (Fin A₁ × Fin B₁) × Tr n₁ :=
  (msg₁ ω.1, sub3 (Fin.castAdd n₂) ω.2)
/-- Projection to the second code. -/
def pr₂ (ω : (Fin (A₁ * A₂) × Fin (B₁ * B₂)) × Tr (n₁ + n₂)) : (Fin A₂ × Fin B₂) × Tr n₂ :=
  (msg₂ ω.1, sub3 (Fin.natAdd n₁) ω.2)

/-- Splitting of the message pairs. -/
def splitE : Fin (A₁ * A₂) × Fin (B₁ * B₂) ≃ (Fin A₁ × Fin B₁) × (Fin A₂ × Fin B₂) :=
  (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
    (Equiv.prodProdProdComm _ _ _ _)

lemma mp_pr₁ [NeZero A₁] [NeZero A₂] [NeZero B₁] [NeZero B₂] :
    MeasurePreserving (pr₁ (n₁ := n₁) (n₂ := n₂) (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂))
      (law (n₁ + n₂) (A₁ * A₂) (B₁ * B₂)) (law n₁ A₁ B₁) := by
  haveI : Nonempty (Fin (A₁ * A₂) × Fin (B₁ * B₂)) := splitE.nonempty
  have h1 : MeasurePreserving (msg₁ (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂)) (unif _) (unif _) :=
    mp_unif_fst.comp (mp_unif_equiv splitE)
  exact h1.prod (mp_sub3 (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂))

lemma mp_pr₂ [NeZero A₁] [NeZero A₂] [NeZero B₁] [NeZero B₂] :
    MeasurePreserving (pr₂ (n₁ := n₁) (n₂ := n₂) (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂))
      (law (n₁ + n₂) (A₁ * A₂) (B₁ * B₂)) (law n₂ A₂ B₂) := by
  haveI : Nonempty (Fin (A₁ * A₂) × Fin (B₁ * B₂)) := splitE.nonempty
  have h1 : MeasurePreserving (msg₂ (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂)) (unif _) (unif _) :=
    mp_unif_fst.comp (mp_unif_equiv (splitE.trans (Equiv.prodComm _ _)))
  exact h1.prod (mp_sub3 (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁))

lemma concat_errSet : (c₁.concat c₂).errSet ⊆ pr₁ ⁻¹' c₁.errSet ∪ pr₂ ⁻¹' c₂.errSet := by
  intro ω hω
  by_contra hc
  simp only [Set.mem_union, Set.mem_preimage, not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [errSet, Set.mem_setOf_eq, not_or, not_not, pr₁, pr₂] at h1 h2
  rw [← concat_outputs₁ c₁ c₂] at h1
  rw [← concat_outputs₂ c₁ c₂] at h2
  refine hω.elim (fun h => h ?_) fun h => h ?_
  · refine (congrArg finProdFinEquiv (Prod.ext h1.1 h2.1)).trans ?_
    exact finProdFinEquiv.apply_symm_apply _
  · refine (congrArg finProdFinEquiv (Prod.ext h1.2 h2.2)).trans ?_
    exact finProdFinEquiv.apply_symm_apply _

lemma measurableSet_errSet {n NA NB : ℕ} (c : Code n NA NB) : MeasurableSet c.errSet := by
  have mA : Measurable fun p : (Fin NA × Fin NB) × Tr n => c.dA p.1.1 (c.outputs p.1 p.2).2.1 :=
    measurable_from_prod_countable_right fun m => (c.mdA m.1).comp
      (measurable_fst.comp (measurable_snd.comp (c.toSys.drift m).net.measurable))
  have mB : Measurable fun p : (Fin NA × Fin NB) × Tr n => c.dB p.1.2 (c.outputs p.1 p.2).2.2 :=
    measurable_from_prod_countable_right fun m => (c.mdB m.2).comp
      (measurable_snd.comp (measurable_snd.comp (c.toSys.drift m).net.measurable))
  exact (measurableSet_eq_fun mA (by fun_prop)).compl.union
    (measurableSet_eq_fun mB (by fun_prop)).compl

lemma concat_perr [NeZero A₁] [NeZero A₂] [NeZero B₁] [NeZero B₂] :
    (c₁.concat c₂).perr ≤ c₁.perr + c₂.perr := by
  unfold perr
  refine (measure_mono (concat_errSet c₁ c₂)).trans ((measure_union_le _ _).trans (le_of_eq ?_))
  rw [mp_pr₁.measure_preimage c₁.measurableSet_errSet.nullMeasurableSet,
    mp_pr₂.measure_preimage c₂.measurableSet_errSet.nullMeasurableSet]

/-- Splitting of an energy into the energies of the two blocks. -/
lemma energy_split [NeZero A₁] [NeZero A₂] [NeZero B₁] [NeZero B₂]
    {X : (Fin (A₁ * A₂) × Fin (B₁ * B₂)) × Tr (n₁ + n₂) → V (n₁ + n₂)}
    {X₁ : (Fin A₁ × Fin B₁) × Tr n₁ → V n₁} {X₂ : (Fin A₂ × Fin B₂) × Tr n₂ → V n₂}
    (h₁ : ∀ ω i, X ω (Fin.castAdd n₂ i) = X₁ (pr₁ ω) i)
    (h₂ : ∀ ω i, X ω (Fin.natAdd n₁ i) = X₂ (pr₂ ω) i) (m₁ : Measurable X₁) (m₂ : Measurable X₂)
    {P₁ P₂ s : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hs : n₁ * P₁ + n₂ * P₂ ≤ (n₁ + n₂ : ℕ) * s)
    (e₁ : ∫⁻ ω, ENNReal.ofReal (∑ i, X₁ ω i ^ 2) ∂(law n₁ A₁ B₁) ≤ ENNReal.ofReal (n₁ * P₁))
    (e₂ : ∫⁻ ω, ENNReal.ofReal (∑ i, X₂ ω i ^ 2) ∂(law n₂ A₂ B₂) ≤ ENNReal.ofReal (n₂ * P₂)) :
    ∫⁻ ω, ENNReal.ofReal (∑ i, X ω i ^ 2) ∂(law (n₁ + n₂) (A₁ * A₂) (B₁ * B₂)) ≤
      ENNReal.ofReal ((n₁ + n₂ : ℕ) * s) := by
  have g₁ : Measurable fun ω => ENNReal.ofReal (∑ i, X₁ ω i ^ 2) := by fun_prop
  have g₂ : Measurable fun ω => ENNReal.ofReal (∑ i, X₂ ω i ^ 2) := by fun_prop
  have k : ∀ ω, ENNReal.ofReal (∑ i, X ω i ^ 2) = ENNReal.ofReal (∑ i, X₁ (pr₁ ω) i ^ 2) +
      ENNReal.ofReal (∑ i, X₂ (pr₂ ω) i ^ 2) := fun ω => by
    rw [Fin.sum_univ_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [h₁, h₂]
  simp only [k]
  have g₁' : Measurable fun ω : (Fin (A₁ * A₂) × Fin (B₁ * B₂)) × Tr (n₁ + n₂) =>
      ENNReal.ofReal (∑ i, X₁ (pr₁ ω) i ^ 2) := g₁.comp mp_pr₁.measurable
  rw [lintegral_add_left g₁', mp_pr₁.lintegral_comp g₁,
    mp_pr₂.lintegral_comp g₂]
  refine (add_le_add e₁ e₂).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hs

lemma measurable_inputs {n NA NB : ℕ} (c : Code n NA NB) :
    Measurable (fun ω : (Fin NA × Fin NB) × Tr n => c.XA ω.1.1 (c.outputs ω.1 ω.2).2.1) ∧
    Measurable (fun ω : (Fin NA × Fin NB) × Tr n => c.XB ω.1.2 (c.outputs ω.1 ω.2).2.2) ∧
    Measurable (fun ω : (Fin NA × Fin NB) × Tr n => c.XR (c.outputs ω.1 ω.2).1) :=
  ⟨measurable_from_prod_countable_right fun m => (c.measurable_XA m.1).comp
      (measurable_fst.comp (measurable_snd.comp (c.toSys.drift m).net.measurable)),
    measurable_from_prod_countable_right fun m => (c.measurable_XB m.2).comp
      (measurable_snd.comp (measurable_snd.comp (c.toSys.drift m).net.measurable)),
    c.measurable_XR.comp (measurable_fst.comp c.measurable_outputs)⟩

lemma concat_power [NeZero A₁] [NeZero A₂] [NeZero B₁] [NeZero B₂] {P₁ P₂ s : ℝ} (hP₁ : 0 ≤ P₁)
    (hP₂ : 0 ≤ P₂) (hs : n₁ * P₁ + n₂ * P₂ ≤ (n₁ + n₂ : ℕ) * s) (h₁ : c₁.PowerLE P₁)
    (h₂ : c₂.PowerLE P₂) : (c₁.concat c₂).PowerLE s := by
  obtain ⟨a1, b1, r1⟩ := c₁.measurable_inputs
  obtain ⟨a2, b2, r2⟩ := c₂.measurable_inputs
  refine ⟨energy_split (fun ω i => ?_) (fun ω i => ?_) a1 a2 hP₁ hP₂ hs h₁.A h₂.A,
    energy_split (fun ω i => ?_) (fun ω i => ?_) b1 b2 hP₁ hP₂ hs h₁.B h₂.B,
    energy_split (fun ω i => ?_) (fun ω i => ?_) r1 r2 hP₁ hP₂ hs h₁.R h₂.R⟩
  · simp only [pr₁]; rw [← concat_outputs₁ c₁ c₂]; exact glue_left c₁.fA c₂.fA i _ _
  · simp only [pr₂]; rw [← concat_outputs₂ c₁ c₂]; exact glue_right c₁.fA c₂.fA i _ _
  · simp only [pr₁]; rw [← concat_outputs₁ c₁ c₂]; exact glue_left c₁.fB c₂.fB i _ _
  · simp only [pr₂]; rw [← concat_outputs₂ c₁ c₂]; exact glue_right c₁.fB c₂.fB i _ _
  · simp only [pr₁]; rw [← concat_outputs₁ c₁ c₂]
    exact glue_left (fun i (_ : Unit) => c₁.fR i) (fun i (_ : Unit) => c₂.fR i) i ((), ()) _
  · simp only [pr₂]; rw [← concat_outputs₂ c₁ c₂]
    exact glue_right (fun i (_ : Unit) => c₁.fR i) (fun i (_ : Unit) => c₂.fR i) i ((), ()) _

end Code

/-- **Time sharing with power control.** -/
theorem time_sharing {P₁ P₂ θ R₁ R₂ R : ℝ} (hP₁ : 0 ≤ P₁) (hP : P₁ ≤ P₂) (h0 : 0 < θ) (h1 : θ < 1)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (h₁ : Achievable P₁ R₁ R₁) (h₂ : Achievable P₂ R₂ R₂)
    (hR : R < θ * R₁ + (1 - θ) * R₂) : Achievable (θ * P₁ + (1 - θ) * P₂) R R := by
  intro ε hε
  obtain ⟨k₁, g₁⟩ := h₁ (ε / 2) (by positivity)
  obtain ⟨k₂, g₂⟩ := h₂ (ε / 2) (by positivity)
  set δ := θ * R₁ + (1 - θ) * R₂ - R with hδ
  have hδ0 : 0 < δ := by linarith
  have h1' : 0 < 1 - θ := by linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (k₁ / θ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((k₂ + 1) / (1 - θ))
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge (R₂ / δ)
  refine ⟨N₁ + N₂ + N₃, fun n hn => ?_⟩
  have hnr : (N₁ : ℝ) + N₂ + N₃ ≤ n := by exact_mod_cast hn
  have p1 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ N₂ := Nat.cast_nonneg _
  have p3 : (0 : ℝ) ≤ N₃ := Nat.cast_nonneg _
  rw [div_le_iff₀ h0] at hN₁
  rw [div_le_iff₀ h1'] at hN₂
  rw [div_le_iff₀ hδ0] at hN₃
  have q1 : (k₁ : ℝ) ≤ n * θ := hN₁.trans (by gcongr; linarith)
  have q2 : (k₂ : ℝ) + 1 ≤ n * (1 - θ) := hN₂.trans (by gcongr; linarith)
  have q3 : R₂ ≤ n * δ := hN₃.trans (by gcongr; linarith)
  obtain ⟨n₁, c1, c2⟩ : ∃ n₁ : ℕ, (n : ℝ) * θ ≤ n₁ ∧ (n₁ : ℝ) < n * θ + 1 :=
    ⟨⌈(n : ℝ) * θ⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hle : n₁ ≤ n := by
    have : (n₁ : ℝ) < n + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k₂]
    have : n₁ < n + 1 := by exact_mod_cast this
    omega
  obtain ⟨n₂, rfl⟩ := Nat.exists_eq_add_of_le hle
  push_cast at c1 c2 q1 q2 q3
  have hk₁ : k₁ ≤ n₁ := by exact_mod_cast q1.trans c1
  have hk₂ : k₂ ≤ n₂ := by
    have : (k₂ : ℝ) ≤ n₂ := by linarith
    exact_mod_cast this
  obtain ⟨A₁, B₁, d₁, a1, b1, w1, e1⟩ := g₁ n₁ hk₁
  obtain ⟨A₂, B₂, d₂, a2, b2, w2, e2⟩ := g₂ n₂ hk₂
  have := neZero_of_rate a1; have := neZero_of_rate b1
  have := neZero_of_rate a2; have := neZero_of_rate b2
  have hexp : ((n₁ + n₂ : ℕ) : ℝ) * R ≤ n₁ * R₁ + n₂ * R₂ := by
    push_cast
    have hRe : R = θ * R₁ + (1 - θ) * R₂ - δ := by rw [hδ]; ring
    have t1 : 0 ≤ ((n₁ : ℝ) - (n₁ + n₂) * θ) * R₁ := mul_nonneg (by linarith) hR₁
    have t2 : 0 ≤ ((n₁ : ℝ) + n₂) * θ + 1 - n₁ := by linarith
    have t3 := mul_nonneg t2 hR₂
    rw [hRe]
    nlinarith
  have rate : ∀ {A A' : ℕ}, (2 : ℝ) ^ (n₁ * R₁) ≤ A → (2 : ℝ) ^ (n₂ * R₂) ≤ A' →
      (2 : ℝ) ^ (((n₁ + n₂ : ℕ) : ℝ) * R) ≤ (A * A' : ℕ) := fun {A A'} u u' => by
    calc (2 : ℝ) ^ (((n₁ + n₂ : ℕ) : ℝ) * R) ≤ 2 ^ (n₁ * R₁ + n₂ * R₂) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 2 ^ (n₁ * R₁) * 2 ^ (n₂ * R₂) := Real.rpow_add two_pos _ _
      _ ≤ A * A' := by gcongr
      _ = _ := by push_cast; ring
  refine ⟨A₁ * A₂, B₁ * B₂, d₁.concat d₂, rate a1 a2, rate b1 b2,
    Code.concat_power d₁ d₂ hP₁ (hP₁.trans hP) ?_ w1 w2, ?_⟩
  · push_cast
    have : 0 ≤ ((n₁ : ℝ) - (n₁ + n₂) * θ) * (P₂ - P₁) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · refine (Code.concat_perr d₁ d₂).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
