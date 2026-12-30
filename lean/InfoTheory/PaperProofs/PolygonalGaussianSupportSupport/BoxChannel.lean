import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.TheoremOne

/-!
# Corollary 1: the two-antenna box channel `Y = HX + Z`
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

open Noise

/-- The signal `Hx` of a real `2 × 2` channel matrix. -/
def act (H : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (H 0 0 * x.1 + H 0 1 * x.2, H 1 0 * x.1 + H 1 1 * x.2)

/-- Joint law of `(X, HX + Z)` with independent `Z ~ N(0, I₂)`. -/
noncomputable def jointH (H : Matrix (Fin 2) (Fin 2) ℝ) (ρ : Measure (ℝ × ℝ)) :
    Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (ρ.prod pl.γ).map fun p => (p.1, act H p.1 + p.2)

/-- Law of `HX + Z`. -/
noncomputable def outH (H : Matrix (Fin 2) (Fin 2) ℝ) (ρ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (ρ.prod pl.γ).map fun p => act H p.1 + p.2

/-- Mutual information `I(X; HX + Z)`. -/
noncomputable def miH (H : Matrix (Fin 2) (Fin 2) ℝ) (ρ : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  klDiv (jointH H ρ) (ρ.prod (outH H ρ))

/-- The input box `‖x‖_∞ ≤ A`. -/
def box (A : ℝ) : Set (ℝ × ℝ) := {x | |x.1| ≤ A ∧ |x.2| ≤ A}

/-- `ρ` achieves the capacity of `Y = HX + Z` under `‖X‖_∞ ≤ A`. -/
structure IsBoxOpt (H : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (ρ : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure ρ
  supp : ρ (box A)ᶜ = 0
  max : ∀ ν : Measure (ℝ × ℝ), IsProbabilityMeasure ν → ν (box A)ᶜ = 0 → miH H ν ≤ miH H ρ

/-- Relative entropy is invariant under measurable bijections. -/
lemma kl_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : klDiv (P.map e) (Q.map e) = klDiv P Q := by
  refine le_antisymm (klDiv_map_le P Q e.measurable) ?_
  have h := klDiv_map_le (P.map e) (Q.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, Measure.map_map e.symm.measurable
    e.measurable, e.symm_comp_self, Measure.map_id, Measure.map_id] at h

lemma act_cont (H : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (act H) := by unfold act; fun_prop

/-- An invertible matrix acts as a homeomorphism of the plane. -/
noncomputable def actE (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.det ≠ 0) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun := act H
  invFun y := ((H 1 1 * y.1 - H 0 1 * y.2) / H.det, (H 0 0 * y.2 - H 1 0 * y.1) / H.det)
  left_inv x := by
    have h := hH
    rw [Matrix.det_fin_two] at h ⊢
    refine Prod.ext ?_ ?_ <;> simp only [act] <;> rw [div_eq_iff h] <;> ring
  right_inv y := by
    have h := hH
    rw [Matrix.det_fin_two] at h ⊢
    refine Prod.ext ?_ ?_ <;> simp only [act] <;>
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h] <;> ring
  continuous_toFun := act_cont H
  continuous_invFun := by fun_prop

/-- `I(X; HX+Z) = I(S; S+Z)` for `S = HX`. -/
lemma miH_eq (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.det ≠ 0) (ρ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ρ] : miH H ρ = pl.mi (ρ.map (act H)) := by
  have hm : Measurable (act H) := (act_cont H).measurable
  let e : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
    (actE H hH).toMeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
  have he : ⇑e = Prod.map (act H) id := rfl
  have h1 : (ρ.map (act H)).prod pl.γ = (ρ.prod pl.γ).map (Prod.map (act H) id) := by
    rw [← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
  have h2 : pl.joint (ρ.map (act H)) = (jointH H ρ).map e := by
    rw [joint, jointH, h1, he, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have h3 : pl.out (ρ.map (act H)) = outH H ρ := by
    rw [out, outH, h1, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  haveI : IsProbabilityMeasure (jointH H ρ) := by unfold jointH; infer_instance
  haveI : IsProbabilityMeasure (outH H ρ) := by unfold outH; infer_instance
  have h4 : (ρ.map (act H)).prod (pl.out (ρ.map (act H))) = (ρ.prod (outH H ρ)).map e := by
    rw [h3, he, ← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
  rw [mi, h2, h4, kl_equiv, miH]

lemma box_eq (A : ℝ) : box A = Icc (-A) A ×ˢ Icc (-A) A := by
  ext x; rw [mem_prod, mem_Icc, mem_Icc, ← abs_le, ← abs_le]; rfl

lemma box_compact (A : ℝ) : IsCompact (box A) := by
  rw [box_eq]; exact isCompact_Icc.prod isCompact_Icc

lemma box_frontier {A : ℝ} {x : ℝ × ℝ} (hx : x ∈ frontier (box A)) : |x.1| = A ∨ |x.2| = A := by
  rw [(box_compact A).isClosed.frontier_eq] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  by_contra hcon
  push Not at hcon
  refine h3 (mem_interior.mpr ⟨{x | |x.1| < A ∧ |x.2| < A}, fun y hy => ⟨hy.1.le, hy.2.le⟩, ?_, ?_⟩)
  · exact (isOpen_lt (by fun_prop : Continuous fun y : ℝ × ℝ => |y.1|) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous fun y : ℝ × ℝ => |y.2|) continuous_const)
  · exact ⟨lt_of_le_of_ne h1 hcon.1, lt_of_le_of_ne h2 hcon.2⟩

lemma box_opt_iff {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.det ≠ 0) {A : ℝ} {ρ : Measure (ℝ × ℝ)} :
    IsBoxOpt H A ρ ↔ pl.IsOpt (act H '' box A) (ρ.map (act H)) := by
  have hE : ∀ x, actE H hH x = act H x := fun _ => rfl
  have hm : Measurable (act H) := (act_cont H).measurable
  have hinj : Function.Injective (act H) := (actE H hH).injective
  have hKc : IsCompact (act H '' box A) := (box_compact A).image (act_cont H)
  have hmass : ∀ ν : Measure (ℝ × ℝ), (ν.map (act H)) (act H '' box A)ᶜ = ν (box A)ᶜ := fun ν => by
    rw [Measure.map_apply hm hKc.isClosed.measurableSet.compl, preimage_compl,
      preimage_image_eq _ hinj]
  have hback : ∀ κ : Measure (ℝ × ℝ), (κ.map (actE H hH).symm).map (act H) = κ := fun κ => by
    rw [Measure.map_map hm (actE H hH).symm.continuous.measurable]
    have : act H ∘ (actE H hH).symm = id := funext fun y => (actE H hH).apply_symm_apply y
    rw [this, Measure.map_id]
  constructor
  · intro h
    haveI := h.prob
    refine ⟨inferInstance, by rw [hmass]; exact h.supp, fun κ hκ hκ0 => ?_⟩
    have h1 := h.max (κ.map (actE H hH).symm) inferInstance (by rw [← hmass, hback]; exact hκ0)
    rwa [miH_eq H hH, miH_eq H hH, hback] at h1
  · intro h
    haveI : IsProbabilityMeasure ρ := by
      have h1 := h.prob
      exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mp h1
    refine ⟨inferInstance, by rw [← hmass]; exact h.supp, fun ν hν hν0 => ?_⟩
    rw [miH_eq H hH, miH_eq H hH]
    exact h.max _ inferInstance (by rw [hmass]; exact hν0)

/-- All contacts of the received parallelogram are finite in number. -/
theorem box_contacts_finite (hdisk : HolomorphicDiskTheorem) {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.det ≠ 0) {A : ℝ} {μ : Measure (ℝ × ℝ)} (h : pl.IsOpt (act H '' box A) μ) :
    (pl.contacts (act H '' box A) μ).Finite := by
  haveI := h.prob
  have hKc : IsCompact (act H '' box A) := (box_compact A).image (act_cont H)
  obtain ⟨R, hKR⟩ := hKc.isBounded.exists_norm_le
  have hμ := bal_of_supp hKR h.supp
  have hinj : Function.Injective (act H) := (actE H hH).injective
  have h0 : act H 0 = 0 := by simp [act, Prod.ext_iff]
  have hv : ∀ v : ℝ × ℝ, v ≠ 0 → act H v ≠ 0 := fun v hv h1 => hv (hinj (h1.trans h0.symm))
  have hlin : ∀ (a v : ℝ × ℝ) (u : ℝ), act H (a + u • v) = act H a + u • act H v := fun a v u => by
    refine Prod.ext ?_ ?_ <;> simp [act] <;> ring
  have e1 : ((0, 1) : ℝ × ℝ) ≠ 0 := by simp [Prod.ext_iff]
  have e2 : ((1, 0) : ℝ × ℝ) ≠ 0 := by simp [Prod.ext_iff]
  refine finite_contacts hdisk hKc h
    (((finite_on_line hμ (act H (A, 0)) _ (hv _ e1) R).union
      (finite_on_line hμ (act H (-A, 0)) _ (hv _ e1) R)).union
      ((finite_on_line hμ (act H (0, A)) _ (hv _ e2) R).union
        (finite_on_line hμ (act H (0, -A)) _ (hv _ e2) R)) |>.subset ?_)
  rintro s ⟨⟨hsK, hs0⟩, hsf⟩
  have hfr : frontier (act H '' box A) = act H '' frontier (box A) :=
    ((actE H hH).image_frontier (box A)).symm
  rw [hfr] at hsf
  obtain ⟨x, hx, rfl⟩ := hsf
  have hR := hKR _ hsK
  have p1 : x = (x.1, 0) + x.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have p2 : x = (0, x.2) + x.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp
  rcases box_frontier hx with h | h
  · left
    rcases abs_choice x.1 with h' | h'
    · left; exact ⟨⟨x.2, by rw [← hlin, ← h, h', ← p1]⟩, hR, hs0⟩
    · right; exact ⟨⟨x.2, by rw [← hlin, ← h, h', neg_neg, ← p1]⟩, hR, hs0⟩
  · right
    rcases abs_choice x.2 with h' | h'
    · left; exact ⟨⟨x.1, by rw [← hlin, ← h, h', ← p2]⟩, hR, hs0⟩
    · right; exact ⟨⟨x.1, by rw [← hlin, ← h, h', neg_neg, ← p2]⟩, hR, hs0⟩

/-- **Corollary 1.**  For every invertible real `2 × 2` matrix `H` and every `A > 0`, the channel
`Y = HX + Z` under `‖X‖_∞ ≤ A` has exactly one capacity-achieving input law, and that law has
finite support. -/
theorem box_channel (hdisk : HolomorphicDiskTheorem) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (hH : H.det ≠ 0) {A : ℝ} (hA : 0 < A) :
    ∃ ρ : Measure (ℝ × ℝ), IsBoxOpt H A ρ ∧ (∀ ρ', IsBoxOpt H A ρ' → ρ' = ρ) ∧
      ρ.support.Finite := by
  have hKc : IsCompact (act H '' box A) := (box_compact A).image (act_cont H)
  have hne : (act H '' box A).Nonempty := ⟨_, mem_image_of_mem _ (show (0 : ℝ × ℝ) ∈ box A by
    simp [box, hA.le])⟩
  have hm : Measurable (act H) := (act_cont H).measurable
  have hm' : Measurable (actE H hH).symm := (actE H hH).symm.continuous.measurable
  have hback : ∀ κ : Measure (ℝ × ℝ), (κ.map (actE H hH).symm).map (act H) = κ := fun κ => by
    rw [Measure.map_map hm hm']
    have : act H ∘ (actE H hH).symm = id := funext fun y => (actE H hH).apply_symm_apply y
    rw [this, Measure.map_id]
  have hforth : ∀ κ : Measure (ℝ × ℝ), (κ.map (act H)).map (actE H hH).symm = κ := fun κ => by
    rw [Measure.map_map hm' hm]
    have : (actE H hH).symm ∘ act H = id := funext fun y => (actE H hH).symm_apply_apply y
    rw [this, Measure.map_id]
  obtain ⟨μ, hμ, huniq⟩ := exists_unique_opt hKc hne
  haveI := hμ.prob
  have hfin := box_contacts_finite hdisk hH hμ
  refine ⟨μ.map (actE H hH).symm, (box_opt_iff hH).mpr (by rw [hback]; exact hμ),
    fun ρ' h' => ?_, ?_⟩
  · rw [← huniq _ ((box_opt_iff hH).mp h'), hforth]
  · have hC := hfin.image (actE H hH).symm
    refine hC.subset (Measure.support_subset_of_isClosed hC.isClosed ?_)
    rw [mem_ae_iff, Measure.map_apply hm' hC.isClosed.measurableSet.compl]
    refine measure_mono_null (t := μ.supportᶜ) (fun s hs => ?_) Measure.measure_compl_support
    intro hs'
    exact hs (mem_image_of_mem _ (support_subset_contacts hKc hμ hs'))

end InfoTheory.PaperProofs.PolygonalGaussianSupport
