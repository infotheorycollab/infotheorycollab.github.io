import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Stage23
import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Operators

/-!
# Exposed faces and closure transfer (Theorem 1, parts 2 and 3)
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

/-- `ℓ` is nonnegative on the rank vector of every exact-format packed arrangement over `Φ`. -/
def NonnegOnPacked (Φ : FieldClass.{u}) (ℓ : RankSpace 10 →ₗ[ℝ] ℝ) : Prop :=
  ∀ (K : Type u) [Field K] (W : Type u) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (T U M X Y : W ≃ₗ[K] W) (P S : Submodule K W), Φ K → 0 ≤ ℓ (rankVec (packed T U M X Y P S))

/-- The rank vector of an exact-format arrangement is the one of its packed model. -/
theorem ExactFormat.rankVec_eq {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]
    {V : Fin 10 → Submodule K W} (h : ExactFormat V) :
    ∃ (W' : Type v) (_ : AddCommGroup W') (_ : Module K W') (_ : FiniteDimensional K W')
      (T U M X Y : W' ≃ₗ[K] W') (P S : Submodule K W'),
      rankVec V = rankVec (packed T U M X Y P S) := by
  obtain ⟨W', _, _, _, T, U, M, X, Y, P, S, ψ, hψ, hV⟩ := h
  refine ⟨W', _, _, ‹_›, T, U, M, X, Y, P, S, ?_⟩
  rw [← rankVec_map ψ hψ, ← funext hV]

theorem deltaF_nonneg {Φ : FieldClass.{u}} {h : RankSpace 10} (hh : h ∈ closedRankCone Φ 10) :
    0 ≤ deltaF h := by
  refine nonneg_on_closedRankCone _ ?_ hh
  rintro _ ⟨K, _, W, _, _, _, V, -, rfl⟩
  rw [deltaF_rankVec]
  have h1 : rdim (supE V) ≤ ∑ i, rdim (V (ax i)) := by
    rw [supE_eq]; exact rdim_finsetSup_le _ _
  have h2 (U : Submodule K W) : 0 ≤ rdim (U ⊔ supE V) - rdim (supE V) :=
    sub_nonneg.2 (rdim_mono le_sup_right)
  have h3 : 0 ≤ ∑ g, (rdim (V (gr g) ⊔ supE V) - rdim (supE V)) := Finset.sum_nonneg fun g _ => h2 _
  have h4 : 0 ≤ ∑ g, ∑ i, ((rdim (V (gr g)) + rdim (supOff V i) - rdim (V (gr g) ⊔ supOff V i))
        + (rdim (V (gr g) ⊔ supE V) - rdim (V (gr g) ⊔ supOff V i))) := by
    refine Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun i _ => ?_
    have a1 := rdim_sup_le (V (gr g)) (supOff V i)
    have a2 : rdim (V (gr g) ⊔ supOff V i) ≤ rdim (V (gr g) ⊔ supE V) := by
      refine rdim_mono (sup_le_sup_left ?_ _)
      rw [supOff_eq, supE_eq]; exact Finset.sup_mono (Finset.filter_subset _ _)
    linarith
  have h5 := h2 (V 9)
  linarith

theorem etaF_ge {Φ : FieldClass.{u}} {h : RankSpace 10} (hh : h ∈ closedRankCone Φ 10) :
    0 ≤ etaF h + 1365 * deltaF h := by
  have := nonneg_on_closedRankCone (Φ := Φ) (etaF + (1365 : ℝ) • deltaF) ?_ hh
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this; exact this
  · rintro _ ⟨K, _, W, _, _, _, V, -, rfl⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; exact (repair_full V).1

theorem thetaF_ge {Φ : FieldClass.{u}} {h : RankSpace 10} (hh : h ∈ closedRankCone Φ 10) :
    0 ≤ thetaF h + 40 * (4 * etaF h + 5495 * deltaF h) := by
  have := nonneg_on_closedRankCone (Φ := Φ)
    (thetaF + (40 : ℝ) • ((4 : ℝ) • etaF + (5495 : ℝ) • deltaF)) ?_ hh
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this; exact this
  · rintro _ ⟨K, _, W, _, _, _, V, -, rfl⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; exact (repair_full V).2.1

/-- **Theorem 1(3), closure transfer.** -/
theorem transfer {Φ : FieldClass.{u}} (ℓ : RankSpace 10 →ₗ[ℝ] ℝ) (hℓ : NonnegOnPacked Φ ℓ)
    {h : RankSpace 10} (hh : h ∈ closedRankCone Φ 10) : 0 ≤ ℓ h + l1norm ℓ * B3 h := by
  have := nonneg_on_closedRankCone (Φ := Φ) (ℓ + l1norm ℓ • B3) ?_ hh
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this; exact this
  · rintro _ ⟨K, _, W, _, _, _, V, hK, rfl⟩
    obtain ⟨-, -, V', hV', hd⟩ := repair_full V
    obtain ⟨W', _, _, _, T, U, M, X, Y, P, S, he⟩ := hV'.rankVec_eq
    have h1 := hℓ K W' T U M X Y P S hK
    rw [← he] at h1
    have h2 := abs_le.1 (lip_l1norm ℓ _ _ _ fun S => (abs_rankVec_sub_le V V' S).trans hd)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith

theorem B3_eq_zero {h : RankSpace 10} (h1 : deltaF h = 0) (h2 : etaF h = 0) (h3 : thetaF h = 0) :
    B3 h = 0 := by simp [B3, h1, h2, h3]

/-- **Theorem 1(3), on the format face.** -/
theorem transfer_face {Φ : FieldClass.{u}} (ℓ : RankSpace 10 →ₗ[ℝ] ℝ) (hℓ : NonnegOnPacked Φ ℓ)
    {h : RankSpace 10} (hh : h ∈ faceFmt Φ) : 0 ≤ ℓ h := by
  have := transfer ℓ hℓ hh.1
  rwa [B3_eq_zero hh.2.1 hh.2.2.1 hh.2.2.2, mul_zero, add_zero] at this

/-- `F` is cut out of `C` by one linear functional that is nonnegative on `C`. -/
def IsExposedFace (C F : Set (RankSpace 10)) : Prop :=
  ∃ ψ : RankSpace 10 →ₗ[ℝ] ℝ, (∀ h ∈ C, 0 ≤ ψ h) ∧ F = {h | h ∈ C ∧ ψ h = 0}

/-- The functional exposing the format face. -/
def psiFmt : RankSpace 10 →ₗ[ℝ] ℝ :=
  deltaF + (etaF + (1365 : ℝ) • deltaF)
    + (thetaF + (40 : ℝ) • ((4 : ℝ) • etaF + (5495 : ℝ) • deltaF))

theorem psiFmt_nonneg {Φ : FieldClass.{u}} {h : RankSpace 10} (hh : h ∈ closedRankCone Φ 10) :
    0 ≤ psiFmt h := by
  have h1 := deltaF_nonneg hh; have h2 := etaF_ge hh; have h3 := thetaF_ge hh
  simp only [psiFmt, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linarith

theorem psiFmt_eq_zero {Φ : FieldClass.{u}} {h : RankSpace 10} (hh : h ∈ closedRankCone Φ 10)
    (h0 : psiFmt h = 0) : deltaF h = 0 ∧ etaF h = 0 ∧ thetaF h = 0 := by
  have h1 := deltaF_nonneg hh; have h2 := etaF_ge hh; have h3 := thetaF_ge hh
  simp only [psiFmt, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
  have e1 : deltaF h = 0 := by linarith
  have e2 : etaF h = 0 := by rw [e1] at h0 h2 h3; linarith
  exact ⟨e1, e2, by rw [e1, e2] at h0; linarith⟩

/-- **Theorem 1(2), first face.** -/
theorem faceFmt_exposed (Φ : FieldClass.{u}) : IsExposedFace (closedRankCone Φ 10) (faceFmt Φ) := by
  refine ⟨psiFmt, fun h hh => psiFmt_nonneg hh, ?_⟩
  ext h
  constructor
  · rintro ⟨hh, h1, h2, h3⟩
    exact ⟨hh, by simp [psiFmt, h1, h2, h3]⟩
  · rintro ⟨hh, h0⟩
    exact ⟨hh, psiFmt_eq_zero hh h0⟩

theorem r1_packed_nonneg (Φ : FieldClass.{u}) : NonnegOnPacked Φ r1 :=
  fun K _ W _ _ _ T U M X Y P S _ => by rw [r1_packed]; exact rho_nonneg _ _
theorem r2_packed_nonneg (Φ : FieldClass.{u}) : NonnegOnPacked Φ r2 :=
  fun K _ W _ _ _ T U M X Y P S _ => by rw [r2_packed]; exact rho_nonneg _ _
theorem r3_packed_nonneg (Φ : FieldClass.{u}) : NonnegOnPacked Φ r3 :=
  fun K _ W _ _ _ T U M X Y P S _ => by rw [r3_packed]; exact rho_nonneg _ _
theorem r4_packed_nonneg (Φ : FieldClass.{u}) : NonnegOnPacked Φ r4 :=
  fun K _ W _ _ _ T U M X Y P S _ => by rw [r4_packed]; exact rho_nonneg _ _
theorem fc_packed_nonneg (Φ : FieldClass.{u}) : NonnegOnPacked Φ fc :=
  fun K _ W _ _ _ T U M X Y P S _ => by rw [fc_packed]; exact Config.defC_nonneg _
theorem fe_packed_nonneg (Φ : FieldClass.{u}) : NonnegOnPacked Φ fe :=
  fun K _ W _ _ _ T U M X Y P S _ => by rw [fe_packed]; exact Config.defE_nonneg _

/-- The functional exposing `𝓕₁₀`. -/
noncomputable def psi10 : RankSpace 10 →ₗ[ℝ] ℝ :=
  psiFmt + ((r1 + l1norm r1 • B3) + (r2 + l1norm r2 • B3) + (r3 + l1norm r3 • B3)
    + (r4 + l1norm r4 • B3) + (fc + l1norm fc • B3) + (fe + l1norm fe • B3))

/-- **Theorem 1(2), second face.** -/
theorem face10_exposed (Φ : FieldClass.{u}) : IsExposedFace (closedRankCone Φ 10) (face10 Φ) := by
  have key {h : RankSpace 10} (hh : h ∈ closedRankCone Φ 10) :=
    And.intro (transfer r1 (r1_packed_nonneg Φ) hh) <|
    And.intro (transfer r2 (r2_packed_nonneg Φ) hh) <|
    And.intro (transfer r3 (r3_packed_nonneg Φ) hh) <|
    And.intro (transfer r4 (r4_packed_nonneg Φ) hh) <|
    And.intro (transfer fc (fc_packed_nonneg Φ) hh) (transfer fe (fe_packed_nonneg Φ) hh)
  refine ⟨psi10, fun h hh => ?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := key hh
    have := psiFmt_nonneg hh
    simp only [psi10, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  · ext h
    constructor
    · rintro ⟨⟨hh, h1, h2, h3⟩, b1, b2, b3, b4, b5, b6⟩
      refine ⟨hh, ?_⟩
      simp [psi10, psiFmt, h1, h2, h3, b1, b2, b3, b4, b5, b6, B3_eq_zero h1 h2 h3]
    · rintro ⟨hh, h0⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := key hh
      have p0 := psiFmt_nonneg hh
      simp only [psi10, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
      have q0 : psiFmt h = 0 := by linarith
      obtain ⟨h1, h2, h3⟩ := psiFmt_eq_zero hh q0
      rw [B3_eq_zero h1 h2 h3] at a1 a2 a3 a4 a5 a6 h0
      simp only [mul_zero, add_zero] at a1 a2 a3 a4 a5 a6 h0
      exact ⟨⟨hh, h1, h2, h3⟩, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith⟩

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
