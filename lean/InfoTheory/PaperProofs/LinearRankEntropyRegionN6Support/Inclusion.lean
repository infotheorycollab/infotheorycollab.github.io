import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Transfer

/-!
# The inequalities of the cone `𝒦` on the face, and realization of configurations
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

/-- `B_l(S, a, v) = 2^l (S - l a) - [2^l (l-1) + 1] v`. -/
def Bl (l : ℕ) (S a v : ℝ) : ℝ := 2 ^ l * (S - l * a) - (2 ^ l * (l - 1) + 1) * v

/-- The closed convex cone `𝒦` of tuples `(D, P, S, a, v)`. -/
def coneK : Set (Fin 5 → ℝ) :=
  {x | 2 * x 1 ≤ x 0 ∧ 0 ≤ x 4 ∧ x 4 ≤ x 1 ∧ 0 ≤ x 3 ∧ x 3 ≤ x 2 ∧
    ∀ l : ℕ, Bl l (x 2) (x 3) (x 4) ≤ x 1}

/-- The projection `π(h) = (D, P, S, a, v)`. -/
def piF : RankSpace 10 →ₗ[ℝ] (Fin 5 → ℝ) := LinearMap.pi ![fD, fP, fS, fa, fv]

theorem piF_apply (h : RankSpace 10) : piF h = ![fD h, fP h, fS h, fa h, fv h] := by
  funext i; fin_cases i <;> rfl

/-- The linear rank inequality behind `P ≥ B_l(S, a, v)`, with all error terms. -/
def ellF (l : ℕ) : RankSpace 10 →ₗ[ℝ] ℝ :=
  fP - (2 ^ l : ℝ) • (fS - (l : ℝ) • fa) + (2 ^ l * (l + 1) : ℝ) • fc
    + (2 ^ l * (l - 1) + 1 : ℝ) • (jF + (2 : ℝ) • kF + fv) + (2 ^ l - 1 : ℝ) • fe

theorem ellF_nonneg (Φ : FieldClass.{u}) (l : ℕ) : NonnegOnPacked Φ (ellF l) := by
  intro K _ W _ _ _ T U M X Y P S _
  have h1 := Config.parity_bound ⟨T, M, S, P⟩ l
  obtain ⟨h2, h3⟩ := defect_bounds T U M X Y P S
  have h4 := Config.coeff_nonneg l
  simp only [ellF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    fP_packed, fS_packed, fa_packed, fc_packed, fe_packed]
  simp only [Config.pdim, Config.sdim] at h1
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) h4
  linarith

theorem dpe_nonneg (Φ : FieldClass.{u}) : NonnegOnPacked Φ (fD - (2 : ℝ) • fP + fe) := by
  intro K _ W _ _ _ T U M X Y P S _
  have h1 := Config.two_parity_le ⟨T, M, S, P⟩
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    fD_packed, fP_packed, fe_packed]
  simp only [Config.pdim] at h1
  linarith

/-- The defining inequalities of `𝒦` on the face `𝓕₁₀(Φ)`. -/
theorem face_ineqs {Φ : FieldClass.{u}} {h : RankSpace 10} (hh : h ∈ face10 Φ) :
    2 * fP h ≤ fD h ∧ 0 ≤ fv h ∧ fv h ≤ fP h ∧ 0 ≤ fa h ∧ fa h ≤ fS h ∧
      ∀ l : ℕ, Bl l (fS h) (fa h) (fv h) ≤ fP h := by
  obtain ⟨hf, h1, h2, h3, h4, hc, he⟩ := hh
  have a1 := transfer_face _ (dpe_nonneg Φ) hf
  have a2 := transfer_face fv (fun K _ W _ _ _ T U M X Y P S _ => fv_packed_nonneg _ _ _ _ _ _ _) hf
  have a3 := transfer_face (fP - fv) (fun K _ W _ _ _ T U M X Y P S _ => by
    rw [LinearMap.sub_apply]; exact sub_nonneg.2 (fv_packed_le _ _ _ _ _ _ _)) hf
  have a4 := transfer_face fa (fun K _ W _ _ _ T U M X Y P S _ => fa_packed_nonneg _ _ _ _ _ _ _) hf
  have a5 := transfer_face (fS - fa) (fun K _ W _ _ _ T U M X Y P S _ => by
    rw [LinearMap.sub_apply]; exact sub_nonneg.2 (fa_packed_le _ _ _ _ _ _ _)) hf
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, he] at a1 a3 a5
  refine ⟨by linarith, a2, by linarith, a4, by linarith, fun l => ?_⟩
  have a6 := transfer_face _ (ellF_nonneg Φ l) hf
  simp only [ellF, jF, kF, gF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, h1, h2, h3, h4, hc, he] at a6
  unfold Bl
  linarith

/-- **Theorem 2, converse half:** `π(𝓕₁₀(Φ)) ⊆ 𝒦`. -/
theorem image_face_subset (Φ : FieldClass.{u}) : piF '' face10 Φ ⊆ coneK := by
  rintro _ ⟨h, hh, rfl⟩
  rw [piF_apply]
  exact face_ineqs hh

/-! ### The face is a convex cone -/

theorem face10_add {Φ : FieldClass.{u}} {x y : RankSpace 10} (hx : x ∈ face10 Φ)
    (hy : y ∈ face10 Φ) : x + y ∈ face10 Φ := by
  obtain ⟨⟨h0, h1, h2, h3⟩, a1, a2, a3, a4, a5, a6⟩ := hx
  obtain ⟨⟨k0, k1, k2, k3⟩, b1, b2, b3, b4, b5, b6⟩ := hy
  exact ⟨⟨add_mem_closedRankCone h0 k0, by simp [*], by simp [*], by simp [*]⟩,
    by simp [*], by simp [*], by simp [*], by simp [*], by simp [*], by simp [*]⟩

theorem face10_smul {Φ : FieldClass.{u}} {x : RankSpace 10} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ face10 Φ) : c • x ∈ face10 Φ := by
  obtain ⟨⟨h0, h1, h2, h3⟩, a1, a2, a3, a4, a5, a6⟩ := hx
  exact ⟨⟨smul_mem_closedRankCone hc h0, by simp [*], by simp [*], by simp [*]⟩,
    by simp [*], by simp [*], by simp [*], by simp [*], by simp [*], by simp [*]⟩

/-! ### Realization of a configuration by a rank vector -/

section Realize

variable {K : Type u} [Field K] {W : Type u} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The packed arrangement of a configuration, with `U = T²`, `X = U⁻¹M`, `Y = U⁻¹X`. -/
noncomputable def Config.point (C : Config K W) : RankSpace 10 :=
  rankVec (packed C.T (C.T * C.T) C.M ((C.T * C.T)⁻¹ * C.M)
    ((C.T * C.T)⁻¹ * ((C.T * C.T)⁻¹ * C.M)) C.parity C.seed)

theorem Config.point_isRankVector {Φ : FieldClass.{u}} (hK : Φ K) (C : Config K W) :
    IsRankVector Φ 10 C.point := isRankVector_rankVec hK _

theorem Config.point_values (C : Config K W) :
    fD C.point = finrank K W ∧ fP C.point = C.pdim ∧ fS C.point = C.sdim ∧ fa C.point = C.defA ∧
      fv C.point = C.defD :=
  ⟨fD_packed _ _ _ _ _ _ _, fP_packed _ _ _ _ _ _ _, fS_packed _ _ _ _ _ _ _,
    fa_packed _ _ _ _ _ _ _, (comparisons_of_square C.T C.M C.parity C.seed).2.2.2.2⟩

theorem Config.point_format (C : Config K W) :
    deltaF C.point = 0 ∧ etaF C.point = 0 ∧ thetaF C.point = 0 ∧ r1 C.point = C.defB ∧
      r2 C.point = C.defB ∧ r3 C.point = 0 ∧ r4 C.point = 0 ∧ fc C.point = C.defC ∧
      fe C.point = C.defE := by
  obtain ⟨h1, h2, h3⟩ := format_packed C.T (C.T * C.T) C.M ((C.T * C.T)⁻¹ * C.M)
    ((C.T * C.T)⁻¹ * ((C.T * C.T)⁻¹ * C.M)) C.parity C.seed
  obtain ⟨k1, k2, k3, k4, -⟩ := comparisons_of_square C.T C.M C.parity C.seed
  exact ⟨h1, h2, h3, k1, k2, k3, k4, fc_packed _ _ _ _ _ _ _, fe_packed _ _ _ _ _ _ _⟩

/-- An exact configuration (`b = c = e = 0`) gives a point of the face. -/
theorem Config.point_mem_face {Φ : FieldClass.{u}} (hK : Φ K) (C : Config K W)
    (hb : C.defB = 0) (hc : C.defC = 0) (he : C.defE = 0) : C.point ∈ face10 Φ := by
  obtain ⟨h1, h2, h3, k1, k2, k3, k4, k5, k6⟩ := C.point_format
  exact ⟨⟨rankCone_subset _ _ (C.point_isRankVector hK).mem_rankCone, h1, h2, h3⟩,
    k1.trans hb, k2.trans hb, k3, k4, k5.trans hc, k6.trans he⟩

end Realize

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
