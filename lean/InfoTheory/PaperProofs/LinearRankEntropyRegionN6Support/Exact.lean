import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Closed
import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.ExtraRay

/-!
# The exact five-dimensional projection (Theorem 2)
-/

open Module Filter Topology

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

/-- The projected face. -/
def G (Φ : FieldClass.{u}) : Set (Fin 5 → ℝ) := piF '' face10 Φ

theorem G_add {Φ : FieldClass.{u}} {x y : Fin 5 → ℝ} (hx : x ∈ G Φ) (hy : y ∈ G Φ) :
    x + y ∈ G Φ := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, face10_add ha hb, map_add _ _ _⟩

theorem G_smul {Φ : FieldClass.{u}} {x : Fin 5 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ G Φ) :
    c • x ∈ G Φ := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨c • a, face10_smul hc ha, map_smul _ _ _⟩

section
variable {Φ : FieldClass.{u}} {K : Type u} [Field K] (hK : Φ K)
include hK

/-- An exact configuration gives a point of the projected face. -/
theorem Config.mem_G {W : Type u} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (C : Config K W) (hb : C.defB = 0) (hc : C.defC = 0) (he : C.defE = 0) :
    ![(finrank K W : ℝ), C.pdim, C.sdim, C.defA, C.defD] ∈ G Φ := by
  refine ⟨C.point, C.point_mem_face hK hb hc he, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := C.point_values
  rw [piF_apply, h1, h2, h3, h4, h5]

/-- The ray `e_D`. -/
theorem ray_eD : ![1, 0, 0, 0, 0] ∈ G Φ := by
  let C : Config K K := ⟨1, 1, ⊥, ⊥⟩
  have hb : C.defB = 0 := by
    have : C.bsOp = 0 := by ext; simp [Config.bsOp, C]
    rw [Config.defB, this, LinearMap.range_zero, rdim_bot]
  have h := C.mem_G hK hb (by simp [Config.defC, C]) (by simp [Config.defE, C])
  have e : ![(finrank K K : ℝ), C.pdim, C.sdim, C.defA, C.defD] = ![1, 0, 0, 0, 0] := by
    simp [C, Config.pdim, Config.sdim, Config.defA, Config.defD, Config.mu, Config.tr]
  rwa [e] at h

/-- The corners `p_m`, `m ≥ 1`. -/
theorem ray_p {m : ℕ} (hm : 1 ≤ m) : ![2 ^ (m + 1) - 2, 2 ^ m - 1, (m : ℝ), 0, 1] ∈ G Φ := by
  obtain ⟨h, hh, -, h1, h2, h3, h4, h5⟩ : ∃ h ∈ face10 Φ, True ∧ fD h = 2 ^ (m + 1) - 2 ∧
      fP h = 2 ^ m - 1 ∧ fS h = m ∧ fa h = 0 ∧ fv h = 1 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := cyc_values K m hm
    obtain ⟨k1, k2, k3, k4, k5⟩ := (cyc K m).point_values
    exact ⟨(cyc K m).point, (cyc K m).point_mem_face hK (cyc_defB K m) h5 h7, trivial,
      k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4, k5.trans h6⟩
  exact ⟨h, hh, by rw [piF_apply, h1, h2, h3, h4, h5]⟩

theorem ray_empty (n : ℕ) (hn : 1 ≤ n) : ![2 ^ (n + 1) - 2, 2 ^ n - 1, (0 : ℝ), 0, 1] ∈ G Φ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := zc_values K n hn ∅
  obtain ⟨h6, h7⟩ := zc_empty K n
  have := (zc K n ∅).mem_G hK h3 (zc_defC K (Finset.empty_subset _)) h5
  rwa [h1, h2, h4, h6, h7] at this

/-- The ray `p_0`. -/
theorem ray_p0 : ![2, 1, (0 : ℝ), 0, 1] ∈ G Φ := by
  have := ray_empty hK 1 le_rfl
  norm_num at this; exact this

/-- The ray `r₁₁`. -/
theorem ray_r11 : ![2, 1, (1 : ℝ), 1, 1] ∈ G Φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := rc_values K
  have := (rc K).mem_G hK h4 h5 h7
  rw [h1, h2, h3, h6, (cyc_values K 1 le_rfl).1] at this
  norm_num at this; exact this

/-- The limit ray `q_0`. -/
theorem ray_q0 : ![2, 1, (0 : ℝ), 0, 0] ∈ G Φ := by
  refine (isClosed_image_face Φ).mem_of_tendsto (f := fun n : ℕ =>
    ((2 : ℝ) ^ (n + 1) - 1)⁻¹ • ![(2 : ℝ) ^ (n + 1 + 1) - 2, 2 ^ (n + 1) - 1, (0 : ℝ), 0, 1])
    (b := atTop) ?_ (Eventually.of_forall fun n => ?_)
  · have h0 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ (n + 1) - 1)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ ?_)
      exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
    have hne (n : ℕ) : (2 : ℝ) ^ (n + 1) - 1 ≠ 0 := by
      have : (1 : ℝ) < 2 ^ (n + 1) := one_lt_pow₀ one_lt_two (by omega)
      linarith
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · refine tendsto_const_nhds.congr fun n => ?_
      have := hne n
      change (2 : ℝ) = (2 ^ (n + 1) - 1)⁻¹ * (2 ^ (n + 1 + 1) - 2)
      rw [show (2 : ℝ) ^ (n + 1 + 1) - 2 = (2 ^ (n + 1) - 1) * 2 by ring,
        inv_mul_cancel_left₀ this]
    · refine tendsto_const_nhds.congr fun n => ?_
      exact (inv_mul_cancel₀ (hne n)).symm
    · refine tendsto_const_nhds.congr fun n => ?_
      exact (mul_zero _).symm
    · refine tendsto_const_nhds.congr fun n => ?_
      exact (mul_zero _).symm
    · refine h0.congr fun n => ?_
      exact (mul_one _).symm
  · refine G_smul (inv_nonneg.2 ?_) (ray_empty hK (n + 1) (by omega))
    have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ one_le_two
    linarith

/-- The limit corners `q_m`, `m = i + 2 ≥ 2`. The value `a = 1` of the limit is forced from below
by the inequality `P ≥ B_{m-1}`. -/
theorem ray_q (i : ℕ) : ![2 ^ (i + 2), 2 ^ (i + 1), (i + 2 : ℝ), 1, 0] ∈ G Φ := by
  let C (t : ℕ) := zc K (i + 1 + t) (dyJ i t)
  let h (t : ℕ) : RankSpace 10 := ((2 : ℝ) ^ t)⁻¹ • (C t).point
  have hv (t : ℕ) := zc_values K (i + 1 + t) (by omega) (dyJ i t)
  have hh (t : ℕ) : h t ∈ face10 Φ := face10_smul (by positivity) <|
    (C t).point_mem_face hK (hv t).2.2.1 (zc_defC K (dyJ_subset i t)) (hv t).2.2.2.2
  have hp (t : ℕ) := (C t).point_values
  have h2 (t : ℕ) : (2 : ℝ) ^ t ≠ 0 := by positivity
  have e0 (t : ℕ) : fD (h t) = 2 ^ (i + 2) - 2 * ((2 : ℝ) ^ t)⁻¹ := by
    simp only [h, map_smul, smul_eq_mul, (hp t).1]
    rw [(hv t).1]; have := h2 t; field_simp; ring
  have e1 (t : ℕ) : fP (h t) = 2 ^ (i + 1) - ((2 : ℝ) ^ t)⁻¹ := by
    simp only [h, map_smul, smul_eq_mul, (hp t).2.1]
    rw [(hv t).2.1]; have := h2 t; field_simp; ring
  have e2 (t : ℕ) : fS (h t) = (i + 2) - ((2 : ℝ) ^ t)⁻¹ := by
    simp only [h, map_smul, smul_eq_mul, (hp t).2.2.1]
    rw [(zc_dyJ K i t).1]; have := h2 t; field_simp
  have e3 (t : ℕ) : fa (h t) ≤ 1 := by
    simp only [h, map_smul, smul_eq_mul, (hp t).2.2.2.1]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact (zc_dyJ K i t).2
  have e4 (t : ℕ) : fv (h t) = ((2 : ℝ) ^ t)⁻¹ := by
    simp only [h, map_smul, smul_eq_mul, (hp t).2.2.2.2]
    rw [(hv t).2.2.2.1, mul_one]
  have hinv : Tendsto (fun t : ℕ => ((2 : ℝ) ^ t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨x, hx, φ, hφ, hlim⟩ := exists_limit h hh (2 ^ (i + 2)) fun t => by
    rw [e0]; have : (0 : ℝ) ≤ ((2 : ℝ) ^ t)⁻¹ := by positivity
    linarith
  have hφ' := hinv.comp hφ.tendsto_atTop
  have lim (f : RankSpace 10 →ₗ[ℝ] ℝ) : Tendsto (fun t => f (h (φ t))) atTop (𝓝 (f x)) :=
    (f.continuous_of_finiteDimensional.tendsto x).comp hlim
  have x0 : fD x = 2 ^ (i + 2) := by
    refine tendsto_nhds_unique (lim fD) ?_
    simp only [e0]
    simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ (i + 2))).sub (hφ'.const_mul 2)
  have x1 : fP x = 2 ^ (i + 1) := by
    refine tendsto_nhds_unique (lim fP) ?_
    simp only [e1]
    simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ (i + 1))).sub hφ'
  have x2 : fS x = i + 2 := by
    refine tendsto_nhds_unique (lim fS) ?_
    simp only [e2]
    simpa using (tendsto_const_nhds (x := (i + 2 : ℝ))).sub hφ'
  have x4 : fv x = 0 := by
    refine tendsto_nhds_unique (lim fv) ?_
    simp only [e4]; exact hφ'
  have x3 : fa x = 1 := by
    refine le_antisymm (le_of_tendsto' (lim fa) fun t => e3 _) ?_
    obtain ⟨-, -, -, -, -, i6⟩ := face_ineqs hx
    have i7 := i6 (i + 1)
    rw [x1, x2, x4] at i7
    unfold Bl at i7
    have h3 : (0 : ℝ) < 2 ^ (i + 1) := by positivity
    rw [mul_zero, sub_zero] at i7
    have i8 : ((i : ℝ) + 2) - ((i + 1 : ℕ) : ℝ) * fa x ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have := mul_lt_mul_of_pos_left hcon h3
      linarith
    push_cast at i8
    have h4 : (0 : ℝ) < i + 1 := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith
  exact ⟨x, hx, by rw [piF_apply, x0, x1, x2, x3, x4]⟩

/-- The limit ray `q_ex`. -/
theorem ray_qex : ![2, 1, (1 : ℝ), 1, 0] ∈ G Φ := by
  have ev (t : ℕ) : Even (2 * t + 2) := ⟨t + 1, by ring⟩
  let C (t : ℕ) := qx K (2 * t + 2) (ev t)
  let N (t : ℕ) : ℝ := 2 ^ (2 * t + 2) - 1
  have hv (t : ℕ) := qx_values K (2 * t + 2) (ev t) (by omega)
  have hN (t : ℕ) : 0 < N t := by
    have : (1 : ℝ) < 2 ^ (2 * t + 2) := one_lt_pow₀ one_lt_two (by omega)
    simp only [N]; linarith
  let h (t : ℕ) : RankSpace 10 := (N t)⁻¹ • (C t).point
  have hh (t : ℕ) : h t ∈ face10 Φ := face10_smul (inv_nonneg.2 (hN t).le) <|
    (C t).point_mem_face hK (qx_defB K _ _) (hv t).2.2.2.2.1 (hv t).2.2.2.2.2.2
  have hp (t : ℕ) := (C t).point_values
  have h2 (t : ℕ) : N t ≠ 0 := (hN t).ne'
  have e0 (t : ℕ) : fD (h t) = 2 + (N t)⁻¹ := by
    simp only [h, map_smul, smul_eq_mul, (hp t).1]
    rw [(hv t).1]
    change (N t)⁻¹ * (2 * N t + 1) = _
    have := h2 t; field_simp
  have e1 (t : ℕ) : fP (h t) = 1 := by
    simp only [h, map_smul, smul_eq_mul, (hp t).2.1]
    rw [(hv t).2.1]; exact inv_mul_cancel₀ (h2 t)
  have e2 (t : ℕ) : fS (h t) = 1 := by
    simp only [h, map_smul, smul_eq_mul, (hp t).2.2.1]
    rw [(hv t).2.2.1]; exact inv_mul_cancel₀ (h2 t)
  have e3 (t : ℕ) : 1 - (N t)⁻¹ ≤ fa (h t) := by
    simp only [h, map_smul, smul_eq_mul, (hp t).2.2.2.1]
    have h3 := mul_le_mul_of_nonneg_left (hv t).2.2.2.1 (inv_nonneg.2 (hN t).le)
    refine le_trans (le_of_eq ?_) h3
    rw [show (2 : ℝ) ^ (2 * t + 2) - 2 = N t - 1 by simp only [N]; ring, mul_sub,
      inv_mul_cancel₀ (h2 t), mul_one]
  have e4 (t : ℕ) : fv (h t) = (N t)⁻¹ := by
    simp only [h, map_smul, smul_eq_mul, (hp t).2.2.2.2]
    rw [(hv t).2.2.2.2.2.1, mul_one]
  have hinv : Tendsto (fun t : ℕ => (N t)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ ?_)
    refine (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp ?_
    exact tendsto_atTop_mono (fun t => show t ≤ 2 * t + 2 by omega) tendsto_id
  obtain ⟨x, hx, φ, hφ, hlim⟩ := exists_limit h hh 3 fun t => by
    rw [e0]
    have h4 : (1 : ℝ) ≤ N t := by
      have : (2 : ℝ) ≤ 2 ^ (2 * t + 2) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * t + 2) := pow_le_pow_right₀ one_le_two (by omega)
      simp only [N]; linarith
    have := inv_le_one_of_one_le₀ h4
    linarith
  have hφ' := hinv.comp hφ.tendsto_atTop
  have lim (f : RankSpace 10 →ₗ[ℝ] ℝ) : Tendsto (fun t => f (h (φ t))) atTop (𝓝 (f x)) :=
    (f.continuous_of_finiteDimensional.tendsto x).comp hlim
  have x0 : fD x = 2 := by
    refine tendsto_nhds_unique (lim fD) ?_
    simp only [e0]
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hφ'
  have x1 : fP x = 1 := tendsto_nhds_unique (lim fP) (by simp only [e1]; exact tendsto_const_nhds)
  have x2 : fS x = 1 := tendsto_nhds_unique (lim fS) (by simp only [e2]; exact tendsto_const_nhds)
  have x4 : fv x = 0 := tendsto_nhds_unique (lim fv) (by simp only [e4]; exact hφ')
  have x3 : fa x = 1 := by
    refine le_antisymm ((face_ineqs hx).2.2.2.2.1.trans x2.le) ?_
    refine le_of_tendsto_of_tendsto' (f := fun t => 1 - (N (φ t))⁻¹) ?_ (lim fa) fun t => e3 (φ t)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hφ'
  exact ⟨x, hx, by rw [piF_apply, x0, x1, x2, x3, x4]⟩

/-- **Theorem 2, completeness half:** `𝒦 ⊆ π(𝓕₁₀(Φ))`. -/
theorem coneK_subset : coneK ⊆ G Φ := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  obtain ⟨D, P, S, a, v, rfl⟩ : ∃ D P S a v, x = ![D, P, S, a, v] :=
    ⟨x 0, x 1, x 2, x 3, x 4, by funext i; fin_cases i <;> rfl⟩
  change 2 * P ≤ D at h1; change 0 ≤ v at h2; change v ≤ P at h3; change 0 ≤ a at h4
  change a ≤ S at h5; change ∀ l : ℕ, Bl l S a v ≤ P at h6
  have hD := G_smul (sub_nonneg.2 h1) (ray_eD hK)
  have h0 : S ≤ P := by have := h6 0; simp [Bl] at this; exact this
  by_cases hlow : S ≤ 2 * a + v
  · -- low seed
    have hw : ∃ w, 0 ≤ w ∧ w ≤ v ∧ w ≤ S ∧ S ≤ 2 * a + w ∧ S + v - w ≤ P := by
      rcases le_total v S with h | h
      · exact ⟨v, h2, le_rfl, h, hlow, by linarith⟩
      · exact ⟨S, h4.trans h5, h, le_rfl, by linarith, by linarith⟩
    obtain ⟨w, w0, w1, w2, w3, w4⟩ := hw
    have g1 := G_smul (sub_nonneg.2 w4) (ray_q0 hK)
    have g2 := G_smul (sub_nonneg.2 w1) (ray_p0 hK)
    have q2 := ray_q hK 0
    have p1 := ray_p hK (m := 1) le_rfl
    by_cases ht : 2 * a - S ≤ w
    · have g3 := G_smul (show 0 ≤ (S - w) / 2 by linarith) q2
      have g4 := G_smul (show 0 ≤ (w + S - 2 * a) / 2 by linarith) p1
      have g5 := G_smul (show 0 ≤ (w + 2 * a - S) / 2 by linarith) (ray_r11 hK)
      convert G_add (G_add (G_add (G_add (G_add hD g1) g2) g3) g4) g5 using 1
      funext i; fin_cases i <;> simp <;> ring
    · push Not at ht
      have g3 := G_smul (show 0 ≤ S - a by linarith) q2
      have g4 := G_smul (show 0 ≤ 2 * a - S - w by linarith) (ray_qex hK)
      have g5 := G_smul w0 (ray_r11 hK)
      convert G_add (G_add (G_add (G_add (G_add hD g1) g2) g3) g4) g5 using 1
      funext i; fin_cases i <;> simp <;> ring
  · push Not at hlow
    have hav : 0 < a + v := by
      by_contra hcon
      have ha : a = 0 := by linarith
      have hv : v = 0 := by linarith
      subst ha; subst hv
      have hS : 0 < S := by linarith
      obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (P / S) (one_lt_two : (1 : ℝ) < 2)
      have := h6 l
      simp only [Bl, mul_zero, sub_zero] at this
      rw [div_lt_iff₀ hS] at hl
      linarith
    -- the breakpoint
    have hex : ∃ k : ℕ, S ≤ (k + 2) * a + (k + 1) * v := by
      obtain ⟨k, hk⟩ := exists_nat_ge (S / (a + v))
      rw [div_le_iff₀ hav] at hk
      exact ⟨k, by nlinarith⟩
    classical
    have hk0 : Nat.find hex ≠ 0 := by
      intro h
      have := Nat.find_spec hex
      rw [h] at this; norm_num at this; linarith
    obtain ⟨l, hl⟩ : ∃ l, Nat.find hex = l + 1 := ⟨Nat.find hex - 1, by omega⟩
    have u1 : S ≤ ((l + 1 : ℕ) + 2) * a + ((l + 1 : ℕ) + 1) * v := hl ▸ Nat.find_spec hex
    have u2 : ((l : ℕ) + 2) * a + ((l : ℕ) + 1) * v < S :=
      lt_of_not_ge (Nat.find_min hex (show l < Nat.find hex by omega))
    push_cast at u1
    obtain ⟨c, c0, c1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
        c * (a + v) = S - ((l + 2) * a + (l + 1) * v) := by
      refine ⟨(S - ((l + 2) * a + (l + 1) * v)) / (a + v), div_nonneg (by linarith) hav.le, ?_,
        div_mul_cancel₀ _ hav.ne'⟩
      rw [div_le_one hav]; linarith
    have hB := h6 (l + 1)
    have hPm : Bl (l + 1) S a v = 2 ^ (l + 1) * a + (2 ^ (l + 1) - 1) * v
        + 2 ^ (l + 1) * (c * (a + v)) := by
      rw [hc]; unfold Bl; push_cast; ring
    have c1' : 0 ≤ 1 - c := by linarith
    have g1 := G_smul (sub_nonneg.2 hB) (ray_q0 hK)
    have g2 := G_smul (mul_nonneg c1' h4) (ray_q hK l)
    have g3 := G_smul (mul_nonneg c1' h2) (ray_p hK (m := l + 1) (by omega))
    have g4 := G_smul (mul_nonneg c0 h4) (ray_q hK (l + 1))
    have g5 := G_smul (mul_nonneg c0 h2) (ray_p hK (m := l + 2) (by omega))
    rw [hPm] at g1
    convert G_add (G_add (G_add (G_add (G_add hD g1) g2) g3) g4) g5 using 1
    funext i
    fin_cases i
    · simp; ring
    · simp; ring
    · simp; linear_combination -hc
    · simp; ring
    · simp; ring

end

/-- **Theorem 2.** For every nonempty collection of fields, `π(𝓕₁₀(Φ)) = 𝒦`. -/
theorem exact_projection {Φ : FieldClass.{u}} (hΦ : Φ.Nonempty) : piF '' face10 Φ = coneK := by
  obtain ⟨K, _, hK⟩ := hΦ
  exact (image_face_subset Φ).antisymm (coneK_subset hK)

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
