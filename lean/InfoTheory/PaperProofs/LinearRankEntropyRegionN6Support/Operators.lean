import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Eval

/-!
# The packed arrangement of a configuration: Lemma 2, parts (2)--(4)
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

section
variable (T U M X Y : W ≃ₗ[K] W) (P S : Submodule K W)

theorem fD_packed : fD (rankVec (packed T U M X Y P S)) = finrank K W := by
  rw [fD, ev_apply, rankVec_singleton]; exact rdim_axis 0

theorem fP_packed : fP (rankVec (packed T U M X Y P S)) = rdim P := pF_box _ _ 0

theorem fS_packed : fS (rankVec (packed T U M X Y P S)) = rdim S := pF_box _ _ 2

/-- The value of `v` on a packed arrangement: `dim (𝒫 + U𝒫) - P`. -/
theorem fv_packed : fv (rankVec (packed T U M X Y P S)) =
    rdim (P ⊔ P.map (U : W →ₗ[K] W)) - rdim P := by
  have h1 := pF_box (opTable T U M X Y) ![P, P, S, S] 0
  have h2 := wF_box (opTable T U M X Y) ![P, P, S, S] (show (0 : Fin 4) ≠ 1 by decide) 2
  have h3 : arrow (opTable T U M X Y 2) 0 1 = U := by
    change U * (1 : W ≃ₗ[K] W)⁻¹ = U; group
  rw [h3] at h2
  change wF 0 1 2 (rankVec (packed T U M X Y P S)) = rdim (P.map (U : W →ₗ[K] W) ⊓ P) at h2
  change pF 0 (rankVec (packed T U M X Y P S)) = rdim P at h1
  rw [fv, LinearMap.sub_apply, h1, h2, inf_comm]
  have := rdim_sup_add_inf P (P.map (U : W →ₗ[K] W))
  rw [rdim_map_equiv] at this
  linarith

theorem fv_packed_nonneg : 0 ≤ fv (rankVec (packed T U M X Y P S)) := by
  rw [fv_packed]; exact sub_nonneg.2 (rdim_mono le_sup_left)

theorem fv_packed_le : fv (rankVec (packed T U M X Y P S)) ≤ fP (rankVec (packed T U M X Y P S)) := by
  rw [fv_packed, fP_packed]
  have := rdim_sup_le P (P.map (U : W →ₗ[K] W))
  rw [rdim_map_equiv] at this
  linarith

/-- The value of `a`: `dim (𝒮 + M𝒮) - S`. -/
theorem fa_packed : fa (rankVec (packed T U M X Y P S)) = Config.defA ⟨T, M, S, P⟩ := by
  have h1 := pF_box (opTable T U M X Y) ![P, P, S, S] 2
  have h2 := wF_box (opTable T U M X Y) ![P, P, S, S] (show (2 : Fin 4) ≠ 3 by decide) 2
  have h3 : arrow (opTable T U M X Y 2) 2 3 = M⁻¹ := by
    change (1 : W ≃ₗ[K] W) * M⁻¹ = _; group
  rw [h3] at h2
  change wF 2 3 2 (rankVec (packed T U M X Y P S)) =
    rdim (S.map ((M⁻¹ : W ≃ₗ[K] W) : W →ₗ[K] W) ⊓ S) at h2
  change pF 2 (rankVec (packed T U M X Y P S)) = rdim S at h1
  have h4 : rdim (S.map ((M⁻¹ : W ≃ₗ[K] W) : W →ₗ[K] W) ⊓ S) =
      rdim (S ⊓ S.map (M : W →ₗ[K] W)) := by
    rw [← rdim_map_equiv M, Submodule.map_inf _ M.injective, ← Submodule.map_comp]
    have : (M : W →ₗ[K] W) ∘ₗ ((M⁻¹ : W ≃ₗ[K] W) : W →ₗ[K] W) = LinearMap.id := by
      ext x; exact M.apply_symm_apply x
    rw [this, Submodule.map_id]
  rw [fa, LinearMap.sub_apply, h1, h2, h4]
  have := rdim_sup_add_inf S (S.map (M : W →ₗ[K] W))
  rw [rdim_map_equiv] at this
  simp only [Config.defA, Config.mu]
  linarith

theorem fa_packed_nonneg : 0 ≤ fa (rankVec (packed T U M X Y P S)) := by
  rw [fa_packed]; exact Config.defA_nonneg _

theorem fa_packed_le : fa (rankVec (packed T U M X Y P S)) ≤ fS (rankVec (packed T U M X Y P S)) := by
  rw [fa_packed, fS_packed]
  have := rdim_sup_le S (S.map (M : W →ₗ[K] W))
  rw [rdim_map_equiv] at this
  simp only [Config.defA, Config.mu]
  linarith

/-- The value of `c`: `dim (𝒮 + 𝒫) - P`. -/
theorem fc_packed : fc (rankVec (packed T U M X Y P S)) = Config.defC ⟨T, M, S, P⟩ := by
  have h1 := pF_box (opTable T U M X Y) ![P, P, S, S] 2
  have h2 := wF_box (opTable T U M X Y) ![P, P, S, S] (show (0 : Fin 4) ≠ 2 by decide) 0
  have h3 : ((arrow (opTable T U M X Y 0) 0 2 : W ≃ₗ[K] W) : W →ₗ[K] W) = LinearMap.id := by
    ext x; change ((1 : W ≃ₗ[K] W) * (1 : W ≃ₗ[K] W)⁻¹) x = x; simp
  rw [h3, Submodule.map_id] at h2
  change wF 0 2 0 (rankVec (packed T U M X Y P S)) = rdim (P ⊓ S) at h2
  change pF 2 (rankVec (packed T U M X Y P S)) = rdim S at h1
  rw [fc, LinearMap.sub_apply, h1, h2]
  have := rdim_sup_add_inf S P
  rw [inf_comm] at this
  simp only [Config.defC]
  linarith

/-- The value of `e`: `dim (𝒫 ∩ T𝒫)`. -/
theorem fe_packed : fe (rankVec (packed T U M X Y P S)) = Config.defE ⟨T, M, S, P⟩ := by
  have h2 := wF_box (opTable T U M X Y) ![P, P, S, S] (show (0 : Fin 4) ≠ 1 by decide) 1
  have h3 : arrow (opTable T U M X Y 1) 0 1 = T := by
    change T * (1 : W ≃ₗ[K] W)⁻¹ = T; group
  rw [h3] at h2
  change wF 0 1 1 (rankVec (packed T U M X Y P S)) = rdim (P.map (T : W →ₗ[K] W) ⊓ P) at h2
  rw [fe, h2, inf_comm]; rfl

theorem r1_packed : r1 (rankVec (packed T U M X Y P S)) = rho (X * T⁻¹) (M * U⁻¹) :=
  qF_arr _ _ (by decide) 1 2
theorem r2_packed : r2 (rankVec (packed T U M X Y P S)) = rho (X * T⁻¹) Y := by
  refine (qF_arr _ _ (by decide) 1 4).trans (rho_congr rfl ?_)
  change Y * (1 : W ≃ₗ[K] W)⁻¹ = Y; group
theorem r3_packed : r3 (rankVec (packed T U M X Y P S)) = rho U⁻¹ (X * M⁻¹) := by
  refine (qF_arr _ _ (by decide) 2 3).trans (rho_congr ?_ rfl)
  change (1 : W ≃ₗ[K] W) * U⁻¹ = U⁻¹; group
theorem r4_packed : r4 (rankVec (packed T U M X Y P S)) = rho (X * M⁻¹) (Y * X⁻¹) :=
  qF_arr _ _ (by decide) 3 4

/-- `δ`, `η` and `θ` vanish on every packed arrangement. -/
theorem format_packed : deltaF (rankVec (packed T U M X Y P S)) = 0 ∧
    etaF (rankVec (packed T U M X Y P S)) = 0 ∧ thetaF (rankVec (packed T U M X Y P S)) = 0 := by
  refine ⟨deltaF_arr _ _, ?_, ?_⟩
  · have hz : (ev {9}) (rankVec (packed T U M X Y P S)) = rdim (box ![P, P, S, S]) := by
      rw [ev_apply, rankVec_singleton]; rfl
    have hp : ∑ i, pF i (rankVec (packed T U M X Y P S)) = rdim (box ![P, P, S, S]) := by
      rw [rdim_box]; exact Finset.sum_congr rfl fun i _ => pF_box _ _ i
    have q {i j : Fin 4} (hij : i ≠ j) (a b : Fin 5)
        (h : arrow (opTable T U M X Y a) i j = arrow (opTable T U M X Y b) i j) :
        qF i j a b (rankVec (packed T U M X Y P S)) = 0 := by
      rw [packed, qF_arr _ _ hij, h, rho_self]
    simp only [etaF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, hz, hp]
    rw [q (by decide) 0 4 rfl, q (by decide) 1 4 rfl, q (by decide) 2 3 rfl,
      q (by decide) 0 2 rfl, q (by decide) 1 3 rfl, q (by decide) 1 0, q (by decide) 3 0]
    · ring
    · change M * M⁻¹ = (1 : W ≃ₗ[K] W) * (1 : W ≃ₗ[K] W)⁻¹; group
    · change X * X⁻¹ = (1 : W ≃ₗ[K] W) * (1 : W ≃ₗ[K] W)⁻¹; group
  · have hG (i j : Fin 4) : ((arrow (opTable T U M X Y 0) i j : W ≃ₗ[K] W) : W →ₗ[K] W)
        = LinearMap.id := by
      have h (i : Fin 4) : opTable T U M X Y 0 i = 1 := by fin_cases i <;> rfl
      rw [arrow, h, h]; ext x; simp
    have w1 := wF_box (opTable T U M X Y) ![P, P, S, S] (show (0 : Fin 4) ≠ 1 by decide) 0
    have w2 := wF_box (opTable T U M X Y) ![P, P, S, S] (show (2 : Fin 4) ≠ 3 by decide) 0
    rw [hG, Submodule.map_id] at w1 w2
    change wF 0 1 0 (rankVec (packed T U M X Y P S)) = rdim (P ⊓ P) at w1
    change wF 2 3 0 (rankVec (packed T U M X Y P S)) = rdim (S ⊓ S) at w2
    have p0 : pF 0 (rankVec (packed T U M X Y P S)) = rdim P := pF_box _ _ 0
    have p1 : pF 1 (rankVec (packed T U M X Y P S)) = rdim P := pF_box _ _ 1
    have p2 : pF 2 (rankVec (packed T U M X Y P S)) = rdim S := pF_box _ _ 2
    have p3 : pF 3 (rankVec (packed T U M X Y P S)) = rdim S := pF_box _ _ 3
    simp only [thetaF, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, w1, w2, p0, p1, p2, p3, inf_idem]
    ring

end

/-! ### Part (3): the Baumslag--Solitar comparisons -/

/-- `g = r₂ + r₃ + r₄`. -/
def gF : RankSpace 10 →ₗ[ℝ] ℝ := r2 + r3 + r4
/-- `j = g + 2 r₃`. -/
def jF : RankSpace 10 →ₗ[ℝ] ℝ := gF + (2 : ℝ) • r3
/-- `k = r₁ + r₃ + j`. -/
def kF : RankSpace 10 →ₗ[ℝ] ℝ := r1 + r3 + jF

section
variable (T U M X Y : W ≃ₗ[K] W) (P S : Submodule K W)

/-- **Lemma 2(3).** The four comparisons control the relations `XT = UX`, `MT = UM`, `U = T²`. -/
theorem comparisons : rho (X * T) (U * X) ≤ gF (rankVec (packed T U M X Y P S)) ∧
    rho (M * T) (U * M) ≤ jF (rankVec (packed T U M X Y P S)) ∧
    rho U (T * T) ≤ kF (rankVec (packed T U M X Y P S)) := by
  simp only [gF, jF, kF, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, r1_packed,
    r2_packed, r3_packed, r4_packed]
  set R1 := rho (X * T⁻¹) (M * U⁻¹)
  set R2 := rho (X * T⁻¹) Y
  set R3 := rho U⁻¹ (X * M⁻¹) with hR3
  set R4 := rho (X * M⁻¹) (Y * X⁻¹) with hR4
  -- first path
  have e1 : rho Y (X * M⁻¹ * X) = R4 := by
    rw [hR4, rho_symm (X * M⁻¹) (Y * X⁻¹), ← rho_mul_right (Y * X⁻¹) (X * M⁻¹) X]
    exact rho_congr (by group) rfl
  have e2 : rho (X * M⁻¹ * X) (U⁻¹ * X) = R3 := by rw [rho_mul_right, rho_symm]
  have g1 : rho (X * T⁻¹) (U⁻¹ * X) ≤ R2 + R4 + R3 := by
    have h1 := rho_triangle (X * T⁻¹) Y (U⁻¹ * X)
    have h2 := rho_triangle Y (X * M⁻¹ * X) (U⁻¹ * X)
    linarith
  have g2 : rho (X * T) (U * X) = rho (X * T⁻¹) (U⁻¹ * X) := by
    rw [← rho_mul_left U (X * T⁻¹), ← rho_mul_right (U * (X * T⁻¹)) _ T, rho_symm (X * T)]
    exact rho_congr (by group) (by group)
  -- second path
  have e3 : rho (U⁻¹ * M) X = R3 := by
    rw [hR3, ← rho_mul_right U⁻¹ _ M]; exact rho_congr rfl (by group)
  have g3 : rho (X * T) (U * X) ≤ R2 + R4 + R3 := g2 ▸ g1
  have j1 : rho (U⁻¹ * M * T) M ≤ R2 + R3 + R4 + 2 * R3 := by
    have h1 := rho_triangle (U⁻¹ * M * T) (X * T) M
    have h2 := rho_triangle (X * T) (U * X) M
    have h3 : rho (U⁻¹ * M * T) (X * T) = R3 := by rw [rho_mul_right, e3]
    have h4 : rho (U * X) M = R3 := by
      rw [← e3, rho_symm (U⁻¹ * M), ← rho_mul_left U X]; exact rho_congr rfl (by group)
    linarith
  have j2 : rho (M * T) (U * M) = rho (U⁻¹ * M * T) M := by
    rw [← rho_mul_left U (U⁻¹ * M * T)]; exact rho_congr (by group) rfl
  -- third path
  have k1 : rho (M * U⁻¹) (M * (T * T)⁻¹) ≤ R1 + R3 + (R2 + R3 + R4 + 2 * R3) := by
    have h1 := rho_triangle (M * U⁻¹) (X * T⁻¹) (M * (T * T)⁻¹)
    have h2 := rho_triangle (X * T⁻¹) (U⁻¹ * M * T⁻¹) (M * (T * T)⁻¹)
    have h3 : rho (M * U⁻¹) (X * T⁻¹) = R1 := rho_symm _ _
    have h4 : rho (X * T⁻¹) (U⁻¹ * M * T⁻¹) = R3 := by rw [rho_mul_right, rho_symm, e3]
    have h5 : rho (U⁻¹ * M * T⁻¹) (M * (T * T)⁻¹) = rho (U⁻¹ * M * T) M := by
      rw [← rho_mul_right (U⁻¹ * M * T⁻¹) _ (T * T)]; exact rho_congr (by group) (by group)
    linarith
  have k2 : rho U (T * T) = rho (M * U⁻¹) (M * (T * T)⁻¹) := by rw [rho_mul_left, rho_inv]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem defB_eq_rho : Config.defB ⟨T, M, S, P⟩ = rho (M * T) (T * T * M) := rfl

/-- **Lemma 2(3), consequences.** `b ≤ j + k` and `d ≤ v + k`. -/
theorem defect_bounds :
    Config.defB ⟨T, M, S, P⟩ ≤ jF (rankVec (packed T U M X Y P S))
      + kF (rankVec (packed T U M X Y P S)) ∧
    Config.defD ⟨T, M, S, P⟩ ≤ fv (rankVec (packed T U M X Y P S))
      + kF (rankVec (packed T U M X Y P S)) := by
  obtain ⟨-, h2, h3⟩ := comparisons T U M X Y P S
  constructor
  · rw [defB_eq_rho]
    have h4 := rho_triangle (M * T) (U * M) (T * T * M)
    rw [rho_mul_right] at h4
    linarith
  · rw [fv_packed]
    have h5 : P ⊔ (P.map (T : W →ₗ[K] W)).map (T : W →ₗ[K] W) ≤ (P ⊔ P.map (U : W →ₗ[K] W)) ⊔
        LinearMap.range ((U : W →ₗ[K] W) - ((T * T : W ≃ₗ[K] W) : W →ₗ[K] W)) := by
      refine sup_le (le_sup_left.trans le_sup_left) ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have : (T : W →ₗ[K] W) ((T : W →ₗ[K] W) x) = U x -
          ((U : W →ₗ[K] W) - ((T * T : W ≃ₗ[K] W) : W →ₗ[K] W)) x := by simp
      rw [this]
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hx))
      · exact Submodule.mem_sup_right (LinearMap.mem_range_self _ x)
    have h6 := rdim_mono h5
    have h7 := rdim_sup_le (P ⊔ P.map (U : W →ₗ[K] W))
      (LinearMap.range ((U : W →ₗ[K] W) - ((T * T : W ≃ₗ[K] W) : W →ₗ[K] W)))
    change rho U (T * T) ≤ _ at h3
    unfold rho at h3
    simp only [Config.defD, Config.tr]
    linarith

/-- **Lemma 2(4), general form.** With `U = T²`, `X = U⁻¹M`, `Y = U⁻¹X` the comparisons are
`r₃ = r₄ = 0` and `r₁ = r₂ = rank (MT - T²M)`, and `v = d`. -/
theorem comparisons_of_square :
    let h := rankVec (packed T (T * T) M ((T * T)⁻¹ * M) ((T * T)⁻¹ * ((T * T)⁻¹ * M)) P S)
    r1 h = Config.defB ⟨T, M, S, P⟩ ∧ r2 h = Config.defB ⟨T, M, S, P⟩ ∧ r3 h = 0 ∧ r4 h = 0 ∧
      fv h = Config.defD ⟨T, M, S, P⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [r1_packed, defB_eq_rho, ← rho_mul_left (T * T), ← rho_mul_right _ _ (T * T)]
    exact rho_congr (by group) (by group)
  · rw [r2_packed, defB_eq_rho, ← rho_mul_left (T * T * (T * T)), ← rho_mul_right _ _ T]
    exact (rho_congr (A' := T * T * M) (B' := M * T) (by first | (group; done) | simp [mul_assoc]) (by first | (group; done) | simp [mul_assoc])).trans (rho_symm _ _)
  · rw [r3_packed]
    exact (rho_congr (B' := (T * T)⁻¹) rfl (by group)).trans (rho_self _)
  · rw [r4_packed]
    exact (rho_congr (A' := (T * T)⁻¹) (B' := (T * T)⁻¹) (by group) (by group)).trans (rho_self _)
  · rw [fv_packed]
    have : ((T * T : W ≃ₗ[K] W) : W →ₗ[K] W) = (T : W →ₗ[K] W) ∘ₗ (T : W →ₗ[K] W) := rfl
    rw [this, Submodule.map_comp]; rfl

end

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
