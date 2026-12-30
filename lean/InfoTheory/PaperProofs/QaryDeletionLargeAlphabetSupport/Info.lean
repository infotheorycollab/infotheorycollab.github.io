import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Entropy

/-! Entropy of pairs, product spaces, and mutual information of a finite
input with a discrete output. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace InfoTheory.PaperProofs.QaryDeletion

variable {Ω Ω' A B C : Type*} [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω]
  [MeasurableSpace Ω'] [Countable Ω'] [DiscreteMeasurableSpace Ω']
  [Countable A] [Countable B] [Countable C]

section pairs
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]

theorem ent_congr {X : Ω → A} {Y : Ω' → A} (h : ∀ a, pr μ X a = pr ν Y a) :
    ent μ X = ent ν Y := tsum_congr fun a => by rw [h]

theorem finEnt_congr {X : Ω → A} {Y : Ω' → A} (h : ∀ a, pr μ X a = pr ν Y a) :
    FinEnt μ X ↔ FinEnt ν Y := summable_congr fun a => by rw [h]

theorem finEnt_finite [Finite A] (X : Ω → A) : FinEnt μ X := by
  haveI := Fintype.ofFinite A
  exact (hasSum_fintype _).summable

theorem ent_equiv {X : Ω → A} (h : FinEnt μ X) (φ : A → B) (ψ : B → A) (hψ : ∀ a, ψ (φ a) = a) :
    ent μ (fun ω => φ (X ω)) = ent μ X := by
  refine (ent_comp_le μ h φ).antisymm ?_
  have := ent_comp_le μ (finEnt_comp μ h φ) ψ
  simpa only [hψ] using this

theorem ent_const (a : A) : ent μ (fun _ => a) = 0 := by
  rw [ent_eq]
  have (ω : Ω) : sur μ (fun _ => a) ω = 0 := by simp [sur, pr]
  simp [this]

theorem ent_pair_le {X : Ω → A} {Y : Ω → B} (hx : FinEnt μ X) (hy : FinEnt μ Y) :
    FinEnt μ (fun ω => (X ω, Y ω)) ∧ ent μ (fun ω => (X ω, Y ω)) ≤ ent μ X + ent μ Y := by
  obtain ⟨h1, h2⟩ := submodular (Z := fun _ : Ω => ()) (finEnt_comp μ hx (fun a => (a, ())))
    (finEnt_comp μ hy (fun a => (a, ())))
  have e := ent_comp_le μ h1 (fun t => (t.1, t.2.1))
  have ex := ent_comp_le μ hx (fun a => (a, ()))
  have ey := ent_comp_le μ hy (fun a => (a, ()))
  exact ⟨finEnt_comp μ h1 (fun t => (t.1, t.2.1)), by linarith [ent_nonneg μ (fun _ : Ω => ())]⟩

theorem dpi {X : Ω → A} {Y : Ω → B} (hx : FinEnt μ X) (hy : FinEnt μ Y) (φ : B → C) :
    ent μ (fun ω => φ (Y ω)) + ent μ (fun ω => (X ω, Y ω)) ≤
      ent μ (fun ω => (X ω, φ (Y ω))) + ent μ Y := by
  have hY : FinEnt μ (fun ω => (Y ω, φ (Y ω))) := finEnt_comp μ hy (fun b => (b, φ b))
  have hs := submodular (ent_pair_le hx (finEnt_comp μ hy φ)).1 hY
  have e1 : ent μ (fun ω => (Y ω, φ (Y ω))) ≤ ent μ Y := ent_comp_le μ hy (fun b => (b, φ b))
  have e2 : ent μ (fun ω => (X ω, Y ω)) ≤ ent μ (fun ω => (X ω, Y ω, φ (Y ω))) :=
    ent_comp_le μ hs.1 (fun t => (t.1, t.2.1))
  linarith [hs.2]

theorem ent_pair_indep {X : Ω → A} {Y : Ω → B} (hx : FinEnt μ X) (hy : FinEnt μ Y)
    (h : ∀ a b, pr μ (fun ω => (X ω, Y ω)) (a, b) = pr μ X a * pr μ Y b) :
    ent μ (fun ω => (X ω, Y ω)) = ent μ X + ent μ Y := by
  rw [ent_eq, ent_eq, ent_eq, ← integral_add ((finEnt_iff _ _).mp hx) ((finEnt_iff _ _).mp hy)]
  apply integral_congr_ae
  filter_upwards [ae_pr_pos μ X, ae_pr_pos μ Y] with ω h1 h2
  simp only [sur, h]
  rw [log_mul h1.ne' h2.ne']
  ring

end pairs

section products
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Measure Ω'} [IsProbabilityMeasure κ]

theorem pr_fst (X : Ω' → A) (a : A) : pr (κ.prod μ) (fun z => X z.1) a = pr κ X a := by
  unfold pr
  rw [measureReal_def, measureReal_def, show (fun z : Ω' × Ω => X z.1) ⁻¹' {a} =
    (X ⁻¹' {a}) ×ˢ Set.univ by ext; simp, Measure.prod_prod, measure_univ, mul_one]

theorem pr_snd (X : Ω → A) (a : A) : pr (κ.prod μ) (fun z => X z.2) a = pr μ X a := by
  unfold pr
  rw [measureReal_def, measureReal_def, show (fun z : Ω' × Ω => X z.2) ⁻¹' {a} =
    Set.univ ×ˢ (X ⁻¹' {a}) by ext; simp, Measure.prod_prod, measure_univ, one_mul]

theorem pr_prod_pair (X : Ω' → A) (Y : Ω → B) (a : A) (b : B) :
    pr (κ.prod μ) (fun z => (X z.1, Y z.2)) (a, b) = pr κ X a * pr μ Y b := by
  unfold pr
  rw [measureReal_def, measureReal_def, measureReal_def,
    show (fun z : Ω' × Ω => (X z.1, Y z.2)) ⁻¹' {(a, b)} =
    (X ⁻¹' {a}) ×ˢ (Y ⁻¹' {b}) by ext; simp, Measure.prod_prod, ENNReal.toReal_mul]

/-- The law of a mixture is the average of the laws. -/
theorem pr_mix (f : Ω' → Ω → B) (b : B) :
    pr (κ.prod μ) (fun z => f z.1 z.2) b = ∫ x, pr μ (f x) b ∂κ := by
  unfold pr
  rw [measureReal_def, Measure.prod_apply .of_discrete, ← integral_toReal .of_discrete]
  · rfl
  · exact .of_forall fun x => measure_lt_top _ _

theorem pr_graph (f : Ω' → Ω → B) (x : Ω') (b : B) :
    pr (κ.prod μ) (fun z => (z.1, f z.1 z.2)) (x, b) = κ.real {x} * pr μ (f x) b := by
  unfold pr
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
    ← Measure.prod_prod]
  congr 2
  ext ⟨u, v⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod]
  constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

theorem pr_id (x : Ω') : pr κ (fun x => x) x = κ.real {x} := rfl

/-- Chain rule on a product space: `H(X, f(X,ω)) = H(X) + ∑ P(x) H(f(x,ω))`. -/
theorem ent_graph (hX : FinEnt κ (fun x => x)) (f : Ω' → Ω → B)
    (h : FinEnt (κ.prod μ) (fun z => (z.1, f z.1 z.2))) :
    Integrable (fun x => ent μ (f x)) κ ∧ (∀ᵐ x ∂κ, FinEnt μ (f x)) ∧
    ent (κ.prod μ) (fun z => (z.1, f z.1 z.2)) = ent κ (fun x => x) + ∫ x, ent μ (f x) ∂κ := by
  have h1 := (finEnt_iff _ _).mp h
  have h2 : Integrable (fun z : Ω' × Ω => sur κ (fun x => x) z.1) (κ.prod μ) :=
    ((finEnt_iff _ _).mp hX).comp_fst μ
  have he : ∀ᵐ z ∂(κ.prod μ), sur (κ.prod μ) (fun z => (z.1, f z.1 z.2)) z -
      sur κ (fun x => x) z.1 = sur μ (f z.1) z.2 := by
    filter_upwards [ae_pr_pos (κ.prod μ) (fun z => (z.1, f z.1 z.2))] with z hz
    simp only [sur, pr_graph] at hz ⊢
    have a1 := (pos_iff_pos_of_mul_pos hz)
    have a2 : 0 < κ.real {z.1} := (measureReal_nonneg).lt_of_ne
      (fun h0 => by rw [← h0] at hz; simp at hz)
    rw [log_mul a2.ne' (a1.mp a2).ne', pr_id]
    ring
  have h3 := (h1.sub h2).congr he
  have h4 := h3.integral_prod_left
  simp only [← ent_eq] at h4
  refine ⟨h4, ?_, ?_⟩
  · filter_upwards [h3.prod_right_ae] with x hx
    exact (finEnt_iff _ _).mpr hx
  have e1 := integral_congr_ae he
  rw [integral_sub h1 h2, integral_prod _ h3, integral_prod _ h2, ← ent_eq] at e1
  simp only [← ent_eq, integral_const, probReal_univ, one_smul] at e1
  linarith

theorem ent_fst {X : Ω' → A} : ent (κ.prod μ) (fun z => X z.1) = ent κ X := ent_congr (pr_fst X)
theorem ent_snd {X : Ω → A} : ent (κ.prod μ) (fun z => X z.2) = ent μ X := ent_congr (pr_snd X)
theorem finEnt_fst {X : Ω' → A} : FinEnt (κ.prod μ) (fun z => X z.1) ↔ FinEnt κ X :=
  finEnt_congr (pr_fst X)
theorem finEnt_snd {X : Ω → A} : FinEnt (κ.prod μ) (fun z => X z.2) ↔ FinEnt μ X :=
  finEnt_congr (pr_snd X)

theorem ent_prod_indep {X : Ω' → A} {Y : Ω → B} (hx : FinEnt κ X) (hy : FinEnt μ Y) :
    ent (κ.prod μ) (fun z => (X z.1, Y z.2)) = ent κ X + ent μ Y := by
  rw [ent_pair_indep (finEnt_fst.mpr hx) (finEnt_snd.mpr hy), ent_fst, ent_snd]
  intro a b
  rw [pr_prod_pair, pr_fst, pr_snd]

end products

/-- Mutual information in nats between `X ~ P` and `f(X, ω)`, as `H(Y) - H(Y|X)`. -/
def info (P : Measure Ω') (μ : Measure Ω) (f : Ω' → Ω → B) : ℝ :=
  ent (P.prod μ) (fun z => f z.1 z.2) - ∫ x, ent μ (f x) ∂P

section information
variable [Finite Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : Measure Ω'} [IsProbabilityMeasure P]

theorem finEnt_graph {f : Ω' → Ω → B} (h : FinEnt (P.prod μ) (fun z => f z.1 z.2)) :
    FinEnt (P.prod μ) (fun z => (z.1, f z.1 z.2)) :=
  (ent_pair_le (finEnt_finite _) h).1

/-- `I(X;Y) = H(X) + H(Y) - H(X,Y)`. -/
theorem info_eq {f : Ω' → Ω → B} (h : FinEnt (P.prod μ) (fun z => f z.1 z.2)) :
    info P μ f = ent P (fun x => x) + ent (P.prod μ) (fun z => f z.1 z.2) -
      ent (P.prod μ) (fun z => (z.1, f z.1 z.2)) := by
  rw [(ent_graph (finEnt_finite _) f (finEnt_graph h)).2.2, info]
  ring

theorem integral_fin (g : Ω' → ℝ) : Integrable g P := by
  haveI := Fintype.ofFinite Ω'
  exact .of_finite

theorem info_congr {ν : Measure Ω} [IsProbabilityMeasure ν] {f g : Ω' → Ω → B}
    (h : ∀ x b, pr μ (f x) b = pr ν (g x) b) : info P μ f = info P ν g := by
  unfold info
  congr 1
  · refine ent_congr fun b => ?_
    rw [pr_mix, pr_mix]
    simp_rw [h]
  · exact integral_congr_ae (.of_forall fun x => ent_congr (h x))

/-- Data processing for a deterministic function of the output. -/
theorem info_comp_le {f : Ω' → Ω → B} (h : FinEnt (P.prod μ) (fun z => f z.1 z.2)) (φ : B → C) :
    info P μ (fun x ω => φ (f x ω)) ≤ info P μ f := by
  have h' : FinEnt (P.prod μ) (fun z => φ (f z.1 z.2)) := finEnt_comp _ h φ
  rw [info_eq h, info_eq (f := fun x ω => φ (f x ω)) h']
  have := dpi (μ := P.prod μ) (X := fun z => z.1) (finEnt_finite _) h φ
  linarith

theorem info_nonneg {f : Ω' → Ω → B} (h : FinEnt (P.prod μ) (fun z => f z.1 z.2)) :
    0 ≤ info P μ f := by
  rw [info_eq h]
  have := (ent_pair_le (finEnt_finite (μ := P.prod μ) (fun z => z.1)) h).2
  rw [ent_fst (X := fun x => x)] at this
  linarith

theorem info_le_ent {f : Ω' → Ω → B} (h : FinEnt (P.prod μ) (fun z => f z.1 z.2)) :
    info P μ f ≤ ent P (fun x => x) := by
  rw [info_eq h]
  have := ent_comp_le _ (finEnt_graph h) (fun t => t.2)
  simp only at this
  linarith

/-- Reparametrizing the input. -/
theorem info_input {Ω'' : Type*} [MeasurableSpace Ω''] [Countable Ω''] [DiscreteMeasurableSpace Ω'']
    (g : Ω' → Ω'') (f : Ω'' → Ω → B) :
    info P μ (fun x => f (g x)) = info (P.map g) μ f := by
  haveI : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance
  unfold info
  congr 1
  · refine ent_congr fun b => ?_
    rw [pr_mix (fun x => f (g x)) b, pr_mix f b, integral_map .of_discrete .of_discrete]
  · rw [integral_map .of_discrete .of_discrete]

end information
end InfoTheory.PaperProofs.QaryDeletion
end
