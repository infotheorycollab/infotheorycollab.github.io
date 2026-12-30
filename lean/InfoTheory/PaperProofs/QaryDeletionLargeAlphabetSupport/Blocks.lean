import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Info

/-! Block and mixture inequalities for mutual information. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace InfoTheory.PaperProofs.QaryDeletion

variable {Ω Ω' Ω₂ X₂ A B C : Type*} [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω]
  [MeasurableSpace Ω'] [Countable Ω'] [DiscreteMeasurableSpace Ω']
  [MeasurableSpace Ω₂] [Countable Ω₂] [DiscreteMeasurableSpace Ω₂]
  [MeasurableSpace X₂] [Countable X₂] [DiscreteMeasurableSpace X₂]
  [Countable A] [Countable B] [Countable C]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]

theorem pr_comp (X : Ω → A) (φ : A → B) (b : B) [DecidableEq B] :
    pr μ (fun ω => φ (X ω)) b = ∑' a, pr μ X a * (if φ a = b then 1 else 0) := by
  rw [← integral_fiber μ X (fun a => if φ a = b then (1:ℝ) else 0)]
  have : (fun ω => if φ (X ω) = b then (1:ℝ) else 0) =
      Set.indicator ((fun ω => φ (X ω)) ⁻¹' {b}) 1 := by
    ext ω; simp [Set.indicator]
  rw [this, integral_indicator_one .of_discrete, pr]

/-- Equality of laws passes to functions. -/
theorem pr_comp_congr {X : Ω → A} {Y : Ω₂ → A} (h : ∀ a, pr μ X a = pr μ₂ Y a) (φ : A → B)
    (b : B) : pr μ (fun ω => φ (X ω)) b = pr μ₂ (fun ω => φ (Y ω)) b := by
  classical
  rw [pr_comp, pr_comp]
  simp_rw [h]

variable [Finite Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

/-- A finite mixture of finite-entropy laws has finite entropy. -/
theorem finEnt_mix {f : Ω' → Ω → B} (hf : ∀ x, FinEnt μ (f x)) :
    FinEnt (P.prod μ) (fun z => (z.1, f z.1 z.2)) ∧ FinEnt (P.prod μ) (fun z => f z.1 z.2) := by
  have h1 : Integrable (fun z : Ω' × Ω => sur P (fun x => x) z.1) (P.prod μ) :=
    (integral_fin (P := P) (sur P (fun x => x))).comp_fst μ
  have h2 : Integrable (fun z : Ω' × Ω => sur μ (f z.1) z.2) (P.prod μ) := by
    have hm : AEStronglyMeasurable (fun z : Ω' × Ω => sur μ (f z.1) z.2) (P.prod μ) :=
      .of_discrete
    refine (integrable_prod_iff hm).mpr
      ⟨.of_forall fun x => (finEnt_iff μ (f x)).mp (hf x), integral_fin _⟩
  have h3 : Integrable (sur (P.prod μ) (fun z => (z.1, f z.1 z.2))) (P.prod μ) := by
    refine (h1.add h2).congr ?_
    filter_upwards [ae_pr_pos (P.prod μ) (fun z => (z.1, f z.1 z.2))] with z hz
    simp only [Pi.add_apply, sur, pr_graph] at hz ⊢
    have a1 := (pos_iff_pos_of_mul_pos hz)
    have a2 : 0 < P.real {z.1} := (measureReal_nonneg).lt_of_ne
      (fun h0 => by rw [← h0] at hz; simp at hz)
    rw [log_mul a2.ne' (a1.mp a2).ne', pr_id]
    ring
  have h := (finEnt_iff (P.prod μ) (fun z => (z.1, f z.1 z.2))).mpr h3
  exact ⟨h, finEnt_comp (P.prod μ) h (fun t : Ω' × B => t.2)⟩

theorem mix_law {κ : Measure Ω₂} [IsProbabilityMeasure κ] (f : Ω' → Ω₂ → Ω → B) (t : Ω' × B) :
    pr (κ.prod (P.prod μ)) (fun z => (z.2.1, f z.2.1 z.1 z.2.2)) t =
      pr (P.prod (κ.prod μ)) (fun z => (z.1, f z.1 z.2.1 z.2.2)) t := by
  obtain ⟨x, b⟩ := t
  have e1 := pr_graph (κ := P) (μ := κ.prod μ) (fun x z => f x z.1 z.2) x b
  have e2 := pr_mix (κ := κ) (μ := P.prod μ) (fun a z => (z.1, f z.1 a z.2)) (x, b)
  refine e2.trans (Eq.trans ?_ e1.symm)
  rw [pr_mix (κ := κ) (μ := μ) (fun a ω => f x a ω) b, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun a => pr_graph (fun x ω => f x a ω) x b)

theorem reveal_bound {X' : Ω → A} {A' : Ω → C} {Y : Ω → B} (hx : FinEnt μ (fun ω => (X' ω, Y ω)))
    (hy : FinEnt μ Y) (ha : FinEnt μ A') :
    FinEnt μ (fun ω => (A' ω, Y ω)) ∧ FinEnt μ (fun ω => (A' ω, (X' ω, Y ω))) ∧
    ent μ (fun ω => (A' ω, (X' ω, Y ω))) + ent μ Y ≤
      ent μ (fun ω => (X' ω, Y ω)) + ent μ (fun ω => (A' ω, Y ω)) := by
  have h1 := (ent_pair_le ha hy).1
  have h2 := (ent_pair_le ha hx).1
  obtain ⟨g1, g2⟩ := submodular hx h1
  have e : ent μ (fun ω => (A' ω, (X' ω, Y ω))) ≤ ent μ (fun ω => (X' ω, A' ω, Y ω)) :=
    ent_comp_le μ g1 (fun t => (t.2.1, (t.1, t.2.2)))
  exact ⟨h1, h2, by linarith⟩

set_option maxHeartbeats 400000 in
/-- Mutual information is convex in the channel: revealing independent
channel randomness cannot decrease it. -/
theorem info_convex {κ : Measure Ω₂} [IsProbabilityMeasure κ] (hκ : FinEnt κ (fun a => a))
    {f : Ω' → Ω₂ → Ω → B} (hf : ∀ x, FinEnt (κ.prod μ) (fun z => f x z.1 z.2)) :
    Integrable (fun a => info P μ (fun x ω => f x a ω)) κ ∧
    info P (κ.prod μ) (fun x z => f x z.1 z.2) ≤ ∫ a, info P μ (fun x ω => f x a ω) ∂κ := by
  obtain ⟨m1, m2⟩ := finEnt_mix (P := P) hf
  have hl := mix_law (P := P) (μ := μ) (κ := κ) f
  have hY : ∀ b, pr (κ.prod (P.prod μ)) (fun z => f z.2.1 z.1 z.2.2) b =
      pr (P.prod (κ.prod μ)) (fun z => f z.1 z.2.1 z.2.2) b :=
    pr_comp_congr hl (fun t => t.2)
  have fXY := (finEnt_congr hl).mpr m1
  have fY := (finEnt_congr hY).mpr m2
  have fA : FinEnt (κ.prod (P.prod μ)) (fun z => z.1) :=
    (finEnt_fst (κ := κ) (μ := P.prod μ) (X := fun a : Ω₂ => a)).mpr hκ
  obtain ⟨fAY, fAXY, g⟩ := reveal_bound fXY fY fA
  obtain ⟨i1, i2, i3⟩ := ent_graph (κ := κ) (μ := P.prod μ) hκ (fun a z => f z.1 a z.2) fAY
  obtain ⟨j1, j2, j3⟩ := ent_graph (κ := κ) (μ := P.prod μ) hκ (fun a z => (z.1, f z.1 a z.2)) fAXY
  have hc : (fun a => ent P (fun x => x) + ent (P.prod μ) (fun z => f z.1 a z.2) -
      ent (P.prod μ) (fun z => (z.1, f z.1 a z.2))) =ᵐ[κ]
      (fun a => info P μ (fun x ω => f x a ω)) := by
    filter_upwards [i2] with a ha
    exact (info_eq (f := fun x ω => f x a ω) ha).symm
  have hk : Integrable (fun _ : Ω₂ => ent P (fun x => x)) κ := integrable_const _
  have hi : Integrable (fun a => ent P (fun x => x) + ent (P.prod μ) (fun z => f z.1 a z.2) -
      ent (P.prod μ) (fun z => (z.1, f z.1 a z.2))) κ := (hk.add i1).sub j1
  refine ⟨hi.congr hc, ?_⟩
  rw [← integral_congr_ae hc]
  have e1 := integral_sub (hk.add i1) j1
  have e2 := integral_add hk i1
  simp only [Pi.add_apply] at e1
  rw [e1, e2, info_eq (f := fun x (z : Ω₂ × Ω) => f x z.1 z.2) m2, integral_const, probReal_univ,
    one_smul]
  have k1 := ent_congr hY
  have k2 := ent_congr hl
  rw [k1, k2, i3, j3] at g
  linarith

/-- Two parallel independent channels sharing one input. -/
theorem info_pair_le {f : Ω' → Ω → B} {g : Ω' → Ω₂ → C} (hf : ∀ x, FinEnt μ (f x))
    (hg : ∀ x, FinEnt μ₂ (g x)) :
    info P (μ.prod μ₂) (fun x z => (f x z.1, g x z.2)) ≤ info P μ f + info P μ₂ g := by
  have e1 : ∀ b, pr (P.prod (μ.prod μ₂)) (fun z => f z.1 z.2.1) b =
      pr (P.prod μ) (fun z => f z.1 z.2) b := fun b => by
    rw [pr_mix (fun x (z : Ω × Ω₂) => f x z.1), pr_mix f]
    simp_rw [pr_fst]
  have e2 : ∀ b, pr (P.prod (μ.prod μ₂)) (fun z => g z.1 z.2.2) b =
      pr (P.prod μ₂) (fun z => g z.1 z.2) b := fun b => by
    rw [pr_mix (fun x (z : Ω × Ω₂) => g x z.2), pr_mix g]
    simp_rw [pr_snd]
  have h := (ent_pair_le ((finEnt_congr e1).mpr (finEnt_mix hf).2)
    ((finEnt_congr e2).mpr (finEnt_mix hg).2)).2
  rw [ent_congr e1, ent_congr e2] at h
  unfold info
  have hi : ∀ x, ent (μ.prod μ₂) (fun z => (f x z.1, g x z.2)) = ent μ (f x) + ent μ₂ (g x) :=
    fun x => ent_prod_indep (hf x) (hg x)
  simp_rw [hi]
  rw [integral_add (integral_fin _) (integral_fin _)]
  linarith

variable [Finite X₂] {P₂ : Measure X₂} [IsProbabilityMeasure P₂]

/-- Independent inputs through independent channels. -/
theorem info_prod {f : Ω' → Ω → B} {g : X₂ → Ω₂ → C} (hf : ∀ x, FinEnt μ (f x))
    (hg : ∀ x, FinEnt μ₂ (g x)) :
    info (P.prod P₂) (μ.prod μ₂) (fun x z => (f x.1 z.1, g x.2 z.2)) =
      info P μ f + info P₂ μ₂ g := by
  have e : ∀ t : B × C, pr ((P.prod P₂).prod (μ.prod μ₂)) (fun z => (f z.1.1 z.2.1, g z.1.2 z.2.2)) t =
      pr ((P.prod μ).prod (P₂.prod μ₂)) (fun z => (f z.1.1 z.1.2, g z.2.1 z.2.2)) t := by
    rintro ⟨b, c⟩
    rw [pr_mix (fun (x : Ω' × X₂) (z : Ω × Ω₂) => (f x.1 z.1, g x.2 z.2)),
      pr_prod_pair (fun z : Ω' × Ω => f z.1 z.2) (fun z : X₂ × Ω₂ => g z.1 z.2),
      pr_mix f, pr_mix g, ← integral_prod_mul]
    exact integral_congr_ae (.of_forall fun x => pr_prod_pair _ _ _ _)
  unfold info
  rw [ent_congr e, ent_prod_indep (X := fun z : Ω' × Ω => f z.1 z.2) (Y := fun z : X₂ × Ω₂ => g z.1 z.2)
    (finEnt_mix hf).2 (finEnt_mix hg).2]
  have hi : ∀ x : Ω' × X₂, ent (μ.prod μ₂) (fun z => (f x.1 z.1, g x.2 z.2)) =
    ent μ (f x.1) + ent μ₂ (g x.2) := fun x => ent_prod_indep (hf x.1) (hg x.2)
  simp_rw [hi]
  rw [integral_add (integral_fin _) (integral_fin _),
    integral_fun_fst (fun x => ent μ (f x)), integral_fun_snd (fun x => ent μ₂ (g x))]
  simp
  ring

/-- Cost of a side description `u` that restores the refined output `h`. -/
theorem info_refine {f : Ω' → Ω → B} {h : Ω' → Ω → A} {c : ℝ} (hh : ∀ x, FinEnt μ (h x))
    (φ : A → B) (hφ : ∀ x ω, f x ω = φ (h x ω))
    (hc : ent (P.prod μ) (fun z => h z.1 z.2) ≤ ent (P.prod μ) (fun z => f z.1 z.2) + c) :
    info P μ h ≤ info P μ f + c := by
  unfold info
  have : ∫ x, ent μ (f x) ∂P ≤ ∫ x, ent μ (h x) ∂P := by
    refine integral_mono (integral_fin _) (integral_fin _) fun x => ?_
    have : f x = fun ω => φ (h x ω) := funext (hφ x)
    rw [this]
    exact ent_comp_le μ (hh x) φ
  linarith

end InfoTheory.PaperProofs.QaryDeletion
end
