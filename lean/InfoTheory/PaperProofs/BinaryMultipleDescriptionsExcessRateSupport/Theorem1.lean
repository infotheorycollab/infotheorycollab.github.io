import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Master

/-!
# Theorem 1 (stability converse)

* `bracketSet_bdd`, `psi_mono`, `le_psi`, `psi_shift`: properties of `Ψ` (monotone in `σ`,
  upper semicontinuous in `(d, σ)` with an explicit modulus);
* `code_bound`: every length-`n` code with `d̄₀ ≤ d' ∈ (0,1/2)` satisfies the bound (codebound)
  up to the `L`-dependent term `√(ln2 σ' ln²(1/δ)/L)`;
* `Achievable`, `MDRegion`: the operational region (closure of achievable tuples);
* `stability_converse`: Theorem 1, and `gain_le`: the consequence for `G_d(σ)`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset

/-! ### Properties of `Ψ` -/

lemma hb_nonneg {d : ℝ} (h0 : 0 ≤ d) (h1 : d < 1 / 2) : 0 ≤ InfoTheory.binaryEntropy d :=
  InfoTheory.Known.binaryEntropy_nonneg h0 (by linarith)

lemma bracketSet_bdd (d σ δ : ℝ) (hd : d ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    BddAbove (bracketSet d σ δ) := by
  have hT := Tdel_pos hδ0 hδ1
  refine ⟨Real.sqrt (Real.log 2 * σ * (Tdel δ + 1 / δ)) + Real.sqrt (2 * Real.log 2 * σ), ?_⟩
  rintro v ⟨ω, z, Z, hω, hz, hωz, _, hZ0, hZ1, rfl⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ Ad d := by unfold Ad; linarith
  unfold bracket
  have hZd : Z / δ ≤ 1 / δ := div_le_div_of_nonneg_right hZ1 hδ0.le
  have hZd0 : 0 ≤ Z / δ := div_nonneg hZ0 hδ0.le
  have h1 : Real.sqrt (Real.log 2 * ω * (Tdel δ + Z / δ))
      ≤ Real.sqrt (Real.log 2 * σ * (Tdel δ + 1 / δ)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hl2.le) (by linarith) (by linarith)
      (mul_nonneg hl2.le (by linarith))
  have h2 : Real.sqrt (2 * Real.log 2 * z) ≤ Real.sqrt (2 * Real.log 2 * σ) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h3 : 0 ≤ Ad d * b0C * Z := mul_nonneg (mul_nonneg hA b0C_pos.le) hZ0
  linarith

lemma le_psi (d σ δ ω z Z : ℝ) (hd1 : d < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hω : 0 ≤ ω) (hz : 0 ≤ z) (hωz : ω + z ≤ σ) (hzh : z ≤ InfoTheory.binaryEntropy d)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) :
    Ad d * δ / 2 + bracket d δ ω z Z ≤ Psi d σ δ := by
  unfold Psi
  have := le_csSup (bracketSet_bdd d σ δ hd1.le hδ0 hδ1) ⟨ω, z, Z, hω, hz, hωz, hzh, hZ0, hZ1, rfl⟩
  linarith

lemma psi_mono (d σ1 σ2 δ : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hσ1 : 0 ≤ σ1) (h12 : σ1 ≤ σ2) : Psi d σ1 δ ≤ Psi d σ2 δ := by
  unfold Psi
  have := csSup_le_csSup (bracketSet_bdd d σ2 δ hd1.le hδ0 hδ1)
    (bracketSet_nonempty d σ1 δ hσ1 (hb_nonneg hd0 hd1)) (by
      rintro v ⟨ω, z, Z, h1, h2, h3, h4, h5, h6, rfl⟩
      exact ⟨ω, z, Z, h1, h2, by linarith, h4, h5, h6, rfl⟩)
  linarith

lemma psi_nonneg (d σ δ : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hσ : 0 ≤ σ) : 0 ≤ Psi d σ δ := by
  have h := le_psi d σ δ 0 0 0 hd1 hδ0 hδ1 le_rfl le_rfl (by linarith) (hb_nonneg hd0 hd1)
    le_rfl zero_le_one
  have hA : 0 < Ad d := by unfold Ad; linarith
  have e : bracket d δ 0 0 0 = 0 := by simp [bracket]
  rw [e] at h
  have : 0 < Ad d * δ / 2 := by positivity
  linarith

/-- `√a ≤ √b + √(a - b)` style bound used for the modulus of `Ψ`. -/
lemma sqrt_le_sqrt_add (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ b + c) :
    Real.sqrt a ≤ Real.sqrt b + Real.sqrt c :=
  (Real.sqrt_le_sqrt h).trans (sqrt_add_le' b c hb hc)

/-- **Modulus of upper semicontinuity of `Ψ`.** -/
lemma psi_shift (d d' σ σ' δ : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (hd0' : 0 ≤ d')
    (hd1' : d' < 1 / 2) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ') (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Psi d' σ' δ ≤ Psi d σ δ + |d' - d| * (δ + 2 * b0C)
      + Real.sqrt (Real.log 2 * (Tdel δ + 1 / δ) * max 0 (σ' - σ))
      + Real.sqrt (2 * Real.log 2 * (max 0 (InfoTheory.binaryEntropy d'
          - InfoTheory.binaryEntropy d) + max 0 (σ' - σ))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT := Tdel_pos hδ0 hδ1
  have hh := hb_nonneg hd0 hd1
  set m := max 0 (σ' - σ) with hm
  set X := max 0 (InfoTheory.binaryEntropy d' - InfoTheory.binaryEntropy d) + m with hX
  have hm0 : 0 ≤ m := le_max_left _ _
  have hm1 : σ' - σ ≤ m := le_max_right _ _
  have hX0 : 0 ≤ X := add_nonneg (le_max_left _ _) hm0
  have hX1 : InfoTheory.binaryEntropy d' - InfoTheory.binaryEntropy d ≤ X := by
    have := le_max_right 0 (InfoTheory.binaryEntropy d' - InfoTheory.binaryEntropy d); linarith
  have hXm : m ≤ X := by have := le_max_left 0 (InfoTheory.binaryEntropy d'
    - InfoTheory.binaryEntropy d); linarith
  unfold Psi
  have hsup : sSup (bracketSet d' σ' δ) ≤ sSup (bracketSet d σ δ) + |d' - d| * (2 * b0C)
      + Real.sqrt (Real.log 2 * (Tdel δ + 1 / δ) * m) + Real.sqrt (2 * Real.log 2 * X) := by
    apply csSup_le (bracketSet_nonempty d' σ' δ hσ' (hb_nonneg hd0' hd1'))
    rintro v ⟨ω, z, Z, hω, hz, hωz, hzh, hZ0, hZ1, rfl⟩
    set zt := min z (min (InfoTheory.binaryEntropy d) σ) with hzt
    set ωt := min ω (σ - zt) with hωt
    have hzt0 : 0 ≤ zt := le_min hz (le_min hh hσ)
    have hzt1 : zt ≤ z := min_le_left _ _
    have hzt2 : zt ≤ InfoTheory.binaryEntropy d := (min_le_right _ _).trans (min_le_left _ _)
    have hzt3 : zt ≤ σ := (min_le_right _ _).trans (min_le_right _ _)
    have hωt0 : 0 ≤ ωt := le_min hω (by linarith)
    have hωt1 : ωt ≤ ω := min_le_left _ _
    have hωt2 : ωt + zt ≤ σ := by have := min_le_right ω (σ - zt); linarith
    have hzX : z ≤ zt + X := by
      have : z - X ≤ zt := le_min (by linarith) (le_min (by linarith) (by linarith))
      linarith
    have hωm : ω ≤ ωt + m := by
      have : ω - m ≤ ωt := le_min (by linarith) (by linarith)
      linarith
    have hin := le_csSup (bracketSet_bdd d σ δ hd1.le hδ0 hδ1)
      ⟨ωt, zt, Z, hωt0, hzt0, hωt2, hzt2, hZ0, hZ1, rfl⟩
    have hZd : Z / δ ≤ 1 / δ := div_le_div_of_nonneg_right hZ1 hδ0.le
    have hZd0 : 0 ≤ Z / δ := div_nonneg hZ0 hδ0.le
    have hs1 : Real.sqrt (Real.log 2 * ω * (Tdel δ + Z / δ))
        ≤ Real.sqrt (Real.log 2 * ωt * (Tdel δ + Z / δ))
          + Real.sqrt (Real.log 2 * (Tdel δ + 1 / δ) * m) := by
      apply sqrt_le_sqrt_add _ _ _ (by positivity) (by positivity)
      have : Real.log 2 * ω * (Tdel δ + Z / δ)
          ≤ Real.log 2 * (ωt + m) * (Tdel δ + Z / δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hωm hl2.le) (by linarith)
      have h2 : Real.log 2 * m * (Tdel δ + Z / δ) ≤ Real.log 2 * m * (Tdel δ + 1 / δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hs2 : Real.sqrt (2 * Real.log 2 * z)
        ≤ Real.sqrt (2 * Real.log 2 * zt) + Real.sqrt (2 * Real.log 2 * X) := by
      apply sqrt_le_sqrt_add _ _ _ (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left hzX (by positivity : (0 : ℝ) ≤ 2 * Real.log 2)
      linarith
    have hAd : Ad d - Ad d' = 2 * (d' - d) := by unfold Ad; ring
    have hab := le_abs_self (d' - d)
    have hab' := neg_abs_le (d' - d)
    have hZb : (Ad d - Ad d') * b0C * Z ≤ |d' - d| * (2 * b0C) := by
      rw [hAd]
      have hb0 := b0C_pos
      have : 2 * (d' - d) * b0C * Z ≤ 2 * |d' - d| * b0C * Z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hb0.le) hZ0
      have h2 : 2 * |d' - d| * b0C * Z ≤ 2 * |d' - d| * b0C * 1 :=
        mul_le_mul_of_nonneg_left hZ1 (by positivity)
      linarith
    unfold bracket at hin ⊢
    linarith
  have hAδ : Ad d' * δ / 2 ≤ Ad d * δ / 2 + |d' - d| * δ := by
    have e : Ad d' = Ad d - 2 * (d' - d) := by unfold Ad; ring
    have : -(d' - d) * δ ≤ |d' - d| * δ :=
      mul_le_mul_of_nonneg_right (by have := neg_abs_le (d' - d); linarith) hδ0.le
    rw [e]; linarith
  linarith

/-! ### The bound for a single code -/

namespace MDCode

variable {n K1 K2 : ℕ} (C : MDCode n K1 K2)

lemma K1_pos (C' : MDCode n K1 K2) : 0 < K1 := Fin.pos (C'.f1 fun _ => false)
lemma K2_pos (C' : MDCode n K1 K2) : 0 < K2 := Fin.pos (C'.f2 fun _ => false)

variable {L : ℕ} (Q : (Fin K1 × Fin K2) × (Fin L → Fin (NP (Fin K1) (Fin K2) + 1)) → ℝ)
variable {η : ℕ → ℝ}

lemma Eterm_le (hF : IsFilt L η C.PM Q) (hn : 0 < n) (hη0 : η 0 = 1) (hpos : ∀ j ≤ L, 0 < η j)
    (hanti : ∀ j < L, η (j + 1) ≤ η j) (hηnn : ∀ j, 0 ≤ η j) :
    C.Eterm Q L η ≤ 2 + ∑ j ∈ range L, (η j / η (j + 1) - 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := corr_sum_le L η (fun j => covC Q j C.Av C.Bv) n hη0 hpos hanti
    (fun j hj => (le_abs_self _).trans (C.covC_abs_le Q hF hηnn hη0 j hj))
    ((neg_le_abs _).trans (C.covC_abs_le Q hF hηnn hη0 L le_rfl))
  unfold Eterm
  rw [div_le_iff₀ hnR]
  linarith

lemma Zterm_mem (hF : IsFilt L η C.PM Q) (hn : 0 < n) :
    0 ≤ C.Zterm Q L ∧ C.Zterm Q L ≤ 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ := hF.nonneg
  have h0 : 0 ≤ nsq Q L (halfDiff C.Av C.Bv) := by
    unfold nsq; exact sum_nonneg fun i _ => EQ_nonneg Q hQ _ fun x => sq_nonneg _
  have h1 : nsq Q L (halfDiff C.Av C.Bv) ≤ n := by
    unfold nsq
    calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => by
          rw [← EQ_one Q C.PM C.PM_isLaw hF.marg]
          refine EQ_mono Q hQ fun x => ?_
          exact (sq_le_one_iff_abs_le_one _).mpr
            (cmean_abs_le Q hQ L _ 1 zero_le_one (C.halfDiff_abs_le i) _)
      _ = n := by simp
  unfold Zterm
  exact ⟨div_nonneg h0 hnR.le, (div_le_one hnR).mpr h1⟩

lemma Meq_nonneg (hF : IsFilt L η C.PM Q) : 0 ≤ C.Meq Q L := by
  unfold Meq
  exact div_nonneg (sum_nonneg fun i _ => EQ_nonneg Q hF.nonneg _ fun x => sq_nonneg _)
    (Nat.cast_nonneg n)

end MDCode

/-- The thresholds `η_j = δ^{j/L}`, written as `exp(-a j / L)` with `a = ln(1/δ)`. -/
noncomputable def thr (δ : ℝ) (L : ℕ) (j : ℕ) : ℝ := Real.exp (-(Real.log (1 / δ) * j / L))

lemma thr_facts (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (L : ℕ) (hL : 0 < L) :
    thr δ L 0 = 1 ∧ thr δ L L = δ ∧ (∀ j, 0 < thr δ L j) ∧ (∀ j, thr δ L (j + 1) ≤ thr δ L j) ∧
    (∀ j, thr δ L j / thr δ L (j + 1) = Real.exp (Real.log (1 / δ) / L)) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have ha : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  refine ⟨by simp [thr], ?_, fun j => Real.exp_pos _, fun j => ?_, fun j => ?_⟩
  · unfold thr
    rw [mul_div_assoc, div_self hLR.ne', mul_one, Real.exp_neg, Real.exp_log (by positivity)]
    simp
  · unfold thr
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply div_le_div_of_nonneg_right _ hLR.le
    apply mul_le_mul_of_nonneg_left _ ha
    push_cast; linarith
  · unfold thr
    rw [← Real.exp_sub]
    congr 1
    push_cast
    ring

lemma thr_sum_le (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (L : ℕ) (hL : 0 < L)
    (hLa : Real.log (1 / δ) ≤ L) :
    2 + ∑ j ∈ range L, (thr δ L j / thr δ L (j + 1) - 1)
      ≤ Tdel δ + Real.log (1 / δ) ^ 2 / L := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have ha : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  obtain ⟨-, -, -, -, h5⟩ := thr_facts δ hδ0 hδ1 L hL
  simp_rw [h5]
  rw [sum_const, card_range, nsmul_eq_mul]
  set x := Real.log (1 / δ) / L with hx
  have hx0 : 0 ≤ x := div_nonneg ha hLR.le
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0, div_le_one hLR]; exact hLa
  have he := Real.abs_exp_sub_one_sub_id_le hx1
  have he' : Real.exp x - 1 ≤ x + x ^ 2 := by
    have := le_abs_self (Real.exp x - 1 - x); linarith
  have hLx : (L : ℝ) * x = Real.log (1 / δ) := by rw [hx, mul_div_cancel₀ _ hLR.ne']
  have hLx2 : (L : ℝ) * x ^ 2 = Real.log (1 / δ) ^ 2 / L := by
    rw [sq, ← mul_assoc, hLx, hx]; ring
  unfold Tdel
  have := mul_le_mul_of_nonneg_left he' hLR.le
  linarith

/-- **The code bound (codebound) at finite `L`.** For every length-`n` code with
`d̄₀ ≤ d' ∈ (0,1/2)` and every `L ≥ max(1, ln(1/δ))`, with `σ' = ρ₁ + ρ₂ - 1 + h(d')`:
`σ' ≥ 0` and `2D_*(d') - (d̄₁ + d̄₂) ≤ Ψ_{d'}(σ', δ) + √(ln2 σ' ln²(1/δ)/L)`. -/
theorem code_bound (hC : LowerEnvelopeAttained) {n K1 K2 : ℕ} (C : MDCode n K1 K2) (hn : 0 < n)
    (d' : ℝ) (hd0 : 0 < d') (hd1 : d' < 1 / 2) (hdist : C.dist0 ≤ d') (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (L : ℕ) (hL : 0 < L) (hLa : Real.log (1 / δ) ≤ L) :
    0 ≤ Real.logb 2 K1 / n + Real.logb 2 K2 / n - 1 + InfoTheory.binaryEntropy d' ∧
    2 * d' + Ad d' * sC - (C.dist1 + C.dist2)
      ≤ Psi d' (Real.logb 2 K1 / n + Real.logb 2 K2 / n - 1 + InfoTheory.binaryEntropy d') δ
        + Real.sqrt (Real.log 2 * (Real.logb 2 K1 / n + Real.logb 2 K2 / n - 1
            + InfoTheory.binaryEntropy d') * Real.log (1 / δ) ^ 2 / L) := by
  set σc := Real.logb 2 K1 / n + Real.logb 2 K2 / n - 1 + InfoTheory.binaryEntropy d' with hσc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT := Tdel_pos hδ0 hδ1
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨hω0, hz0, hzh, hωz⟩ := C.budget hn d' hd0 hd1.le hdist
  rw [← hσc] at hωz
  refine ⟨by linarith, ?_⟩
  obtain ⟨h0, hLδ, hpos, hanti, -⟩ := thr_facts δ hδ0 hδ1 L hL
  obtain ⟨Q, hF⟩ := filt_exists hC L (thr δ L) C.PM C.PM_isLaw
  have hM := C.master Q hF hn d' hd0 hd1 h0 (fun j _ => hpos j) (fun j _ => hanti j)
    (fun j => (hpos j).le)
  have hE := C.Eterm_le Q hF hn h0 (fun j _ => hpos j) (fun j _ => hanti j) (fun j => (hpos j).le)
  have hTL := thr_sum_le δ hδ0 hδ1 L hL hLa
  obtain ⟨hZ0, hZ1⟩ := C.Zterm_mem Q hF hn
  have hMe := C.Meq_nonneg Q hF
  rw [hLδ] at hM
  have hA : 0 < Ad d' := by unfold Ad; linarith
  set ωb := C.ωN / Real.log 2 with hωb
  set zb := C.zN d' / Real.log 2 with hzb
  have hωN : C.ωN = Real.log 2 * ωb := by rw [hωb]; field_simp
  have hzN : C.zN d' = Real.log 2 * zb := by rw [hzb]; field_simp
  have hZd0 : 0 ≤ C.Zterm Q L / δ := div_nonneg hZ0 hδ0.le
  -- the energy term with `T_L` replaced by `T_δ`
  have hW : Real.sqrt (C.ωN * (C.Eterm Q L (thr δ L) + C.Zterm Q L / δ))
      ≤ Real.sqrt (Real.log 2 * ωb * (Tdel δ + C.Zterm Q L / δ))
        + Real.sqrt (Real.log 2 * σc * Real.log (1 / δ) ^ 2 / L) := by
    apply sqrt_le_sqrt_add _ _ _ (by positivity) (by
      apply div_nonneg _ hLR.le
      exact mul_nonneg (mul_nonneg hl2.le (by linarith)) (sq_nonneg _))
    rw [hωN]
    have hωσ : ωb ≤ σc := by linarith
    have h1 : Real.log 2 * ωb * (C.Eterm Q L (thr δ L) + C.Zterm Q L / δ)
        ≤ Real.log 2 * ωb * (Tdel δ + Real.log (1 / δ) ^ 2 / L + C.Zterm Q L / δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hl2.le hω0)
    have h2 : Real.log 2 * ωb * (Real.log (1 / δ) ^ 2 / L)
        ≤ Real.log 2 * σc * (Real.log (1 / δ) ^ 2 / L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hωσ hl2.le) (by positivity)
    have e : Real.log 2 * σc * Real.log (1 / δ) ^ 2 / L
        = Real.log 2 * σc * (Real.log (1 / δ) ^ 2 / L) := by ring
    rw [e]; nlinarith
  have hZsq : Real.sqrt (2 * C.zN d') = Real.sqrt (2 * Real.log 2 * zb) := by
    rw [hzN, ← mul_assoc]
  have hpsi := le_psi d' σc δ ωb zb (C.Zterm Q L) hd1 hδ0 hδ1 hω0 hz0 hωz hzh hZ0 hZ1
  unfold bracket at hpsi
  have hAM : 0 ≤ Ad d' / 2 * C.Meq Q L := mul_nonneg (by linarith) hMe
  linarith

/-! ### The operational region and Theorem 1 -/

/-- Achievability: for every `ε > 0`, every large `n` has a code with `|M_j| ≤ 2^{nR_j}` and
average distortions at most `D_j + ε`. (Any tuple achievable in the `limsup` sense of the paper
is achievable in this sense.) -/
def Achievable (R1 R2 D0 D1 D2 : ℝ) : Prop :=
  ∀ ε > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∃ (K1 K2 : ℕ) (C : MDCode n K1 K2),
    (K1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R1) ∧ (K2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R2) ∧
    C.dist0 ≤ D0 + ε ∧ C.dist1 ≤ D1 + ε ∧ C.dist2 ≤ D2 + ε

/-- The operational region: the closure of the achievable tuples `(R₁, R₂, D₀, D₁, D₂)`. -/
def MDRegion : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  closure {t | Achievable t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2}

/-- `D_*(d) = d + A_d s/2`. -/
noncomputable def Dstar (d : ℝ) : ℝ := d + Ad d * sC / 2

lemma logb_le_rate (n K : ℕ) (hn : 0 < n) (hK : 0 < K) (R : ℝ)
    (h : (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R)) : Real.logb 2 K / n ≤ R := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hKR h
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at h1
  rw [div_le_iff₀ hnR]; linarith

/-- Approximation step: from a point of the region, codes give the bound at nearby `(d', σ')`. -/
lemma approx_codes (hC : LowerEnvelopeAttained) (R1 R2 d D1 D2 δ : ℝ)
    (hmem : (R1, R2, d, D1, D2) ∈ MDRegion) (hd0 : 0 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ρ : ℝ) (hρ : 0 < ρ) (hρd : d + 2 * ρ < 1 / 2) :
    ∃ d' σ' : ℝ, 0 < d' ∧ d' < 1 / 2 ∧ |d' - d| < 2 * ρ ∧ 0 ≤ σ' ∧
      σ' ≤ R1 + R2 - 1 + 2 * ρ + InfoTheory.binaryEntropy d' ∧
      ∀ L : ℕ, 0 < L → Real.log (1 / δ) ≤ L →
        2 * Dstar d' - (D1 + D2) - 4 * ρ
          ≤ Psi d' σ' δ + Real.sqrt (Real.log 2 * σ' * Real.log (1 / δ) ^ 2 / L) := by
  obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp hmem ρ hρ
  obtain ⟨R1', R2', d'', D1', D2'⟩ := b
  have hc1 : |R1 - R1'| < ρ := by
    have : dist R1 R1' ≤ dist (R1, R2, d, D1, D2) (R1', R2', d'', D1', D2') := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at this; linarith
  have hrest : dist (R2, d, D1, D2) (R2', d'', D1', D2') < ρ := by
    have : dist (R2, d, D1, D2) (R2', d'', D1', D2')
        ≤ dist (R1, R2, d, D1, D2) (R1', R2', d'', D1', D2') := by
      rw [Prod.dist_eq (x := (R1, R2, d, D1, D2))]; exact le_max_right _ _
    linarith
  have hc2 : |R2 - R2'| < ρ := by
    have : dist R2 R2' ≤ dist (R2, d, D1, D2) (R2', d'', D1', D2') := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at this; linarith
  have hrest2 : dist (d, D1, D2) (d'', D1', D2') < ρ := by
    have : dist (d, D1, D2) (d'', D1', D2') ≤ dist (R2, d, D1, D2) (R2', d'', D1', D2') := by
      rw [Prod.dist_eq (x := (R2, d, D1, D2))]; exact le_max_right _ _
    linarith
  have hc3 : |d - d''| < ρ := by
    have : dist d d'' ≤ dist (d, D1, D2) (d'', D1', D2') := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at this; linarith
  have hrest3 : dist (D1, D2) (D1', D2') < ρ := by
    have : dist (D1, D2) (D1', D2') ≤ dist (d, D1, D2) (d'', D1', D2') := by
      rw [Prod.dist_eq (x := (d, D1, D2))]; exact le_max_right _ _
    linarith
  have hc4 : |D1 - D1'| < ρ := by
    have : dist D1 D1' ≤ dist (D1, D2) (D1', D2') := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at this; linarith
  have hc5 : |D2 - D2'| < ρ := by
    have : dist D2 D2' ≤ dist (D1, D2) (D1', D2') := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    rw [Real.dist_eq] at this; linarith
  have hb' : Achievable R1' R2' d'' D1' D2' := hb
  obtain ⟨N0, hN0⟩ := hb' ρ hρ
  obtain ⟨K1, K2, C, hK1, hK2, hD0, hD1, hD2⟩ := hN0 (N0 + 1) (by omega)
  have hn : 0 < N0 + 1 := by omega
  set d' := max d'' 0 + ρ with hd'
  have hdd : |d' - d| < 2 * ρ := by
    have h1 : |max d'' 0 - d| ≤ |d'' - d| := by
      rcases le_total d'' 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos (show (0 : ℝ) - d ≤ 0 by linarith),
          abs_of_nonpos (show d'' - d ≤ 0 by linarith)]; linarith
      · rw [max_eq_left h]
    have h2 : |d' - d| ≤ |max d'' 0 - d| + ρ := by
      rw [hd']; calc |max d'' 0 + ρ - d| = |(max d'' 0 - d) + ρ| := by ring_nf
        _ ≤ |max d'' 0 - d| + |ρ| := abs_add_le _ _
        _ = |max d'' 0 - d| + ρ := by rw [abs_of_pos hρ]
    rw [abs_sub_comm] at hc3
    linarith
  have hd'0 : 0 < d' := by have := le_max_right d'' 0; linarith
  have hd'1 : d' < 1 / 2 := by have := (abs_lt.mp hdd).2; linarith
  have hdist0 : C.dist0 ≤ d' := by have := le_max_left d'' 0; linarith
  have hr1 := logb_le_rate (N0 + 1) K1 hn C.K1_pos R1' hK1
  have hr2 := logb_le_rate (N0 + 1) K2 hn C.K2_pos R2' hK2
  set σc := Real.logb 2 K1 / ((N0 + 1 : ℕ) : ℝ) + Real.logb 2 K2 / ((N0 + 1 : ℕ) : ℝ) - 1
    + InfoTheory.binaryEntropy d' with hσc
  refine ⟨d', R1' + R2' - 1 + InfoTheory.binaryEntropy d', hd'0, hd'1, hdd, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -, h4⟩ := C.budget hn d' hd'0 hd'1.le hdist0
    linarith
  · have := (abs_lt.mp hc1).1; have := (abs_lt.mp hc2).1; linarith
  · intro L hL hLa
    obtain ⟨hσ0, hcb⟩ := code_bound hC C hn d' hd'0 hd'1 hdist0 δ hδ0 hδ1 L hL hLa
    have hmono := psi_mono d' σc (R1' + R2' - 1 + InfoTheory.binaryEntropy d') δ hd'0.le hd'1
      hδ0 hδ1 hσ0 (by linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL
    have hsq : Real.sqrt (Real.log 2 * σc * Real.log (1 / δ) ^ 2 / L)
        ≤ Real.sqrt (Real.log 2 * (R1' + R2' - 1 + InfoTheory.binaryEntropy d')
            * Real.log (1 / δ) ^ 2 / L) := by
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ hLR.le
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hl2.le
      linarith
    have hD1' := (abs_lt.mp hc4).1
    have hD2' := (abs_lt.mp hc5).1
    unfold Dstar
    linarith

lemma sqrt_le_of_sq (x y : ℝ) (hy : 0 ≤ y) (h : x ≤ y ^ 2) : Real.sqrt x ≤ y := by
  calc Real.sqrt x ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt h
    _ = y := Real.sqrt_sq hy

/-- Continuity of the binary entropy on `[0, 1]`, in `ε`-`ρ` form. -/
lemma binaryEntropy_cont (d : ℝ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ ρ > 0, ∀ d', 0 ≤ d' → d' ≤ 1 → 0 ≤ d → d ≤ 1 → |d' - d| < ρ →
      |InfoTheory.binaryEntropy d' - InfoTheory.binaryEntropy d| < τ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨ρ, hρ, h⟩ := Metric.continuousAt_iff.mp (Real.binEntropy_continuous.continuousAt (x := d))
    (τ * Real.log 2) (by positivity)
  refine ⟨ρ, hρ, fun d' h0 h1 hd0 hd1 hd => ?_⟩
  rw [InfoTheory.Known.binaryEntropy_eq_binEntropy h0 h1,
    InfoTheory.Known.binaryEntropy_eq_binEntropy hd0 hd1, ← sub_div, abs_div,
    abs_of_pos hl2, div_lt_iff₀ hl2]
  have := h (x := d') (by rw [Real.dist_eq]; exact hd)
  rwa [Real.dist_eq] at this

/-- **Theorem 1 (stability converse).** For `(R₁, R₂, d, D₁, D₂)` in the operational region with
`d ∈ [0, 1/2)` and `δ ∈ (0,1)`: `σ = R₁ + R₂ - 1 + h(d) ≥ 0` and
`D_*(d) - (D₁ + D₂)/2 ≤ Ψ_d(σ, δ)/2`. -/
theorem stability_converse (hC : LowerEnvelopeAttained) (R1 R2 d D1 D2 δ : ℝ)
    (hmem : (R1, R2, d, D1, D2) ∈ MDRegion) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    0 ≤ R1 + R2 - 1 + InfoTheory.binaryEntropy d ∧
      Dstar d - (D1 + D2) / 2 ≤ (1 / 2) * Psi d (R1 + R2 - 1 + InfoTheory.binaryEntropy d) δ := by
  set σ := R1 + R2 - 1 + InfoTheory.binaryEntropy d with hσdef
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT := Tdel_pos hδ0 hδ1
  have hb0 := b0C_pos
  have hsC := sC_bounds
  -- `σ ≥ 0`
  have hσ : 0 ≤ σ := by
    apply le_of_forall_pos_le_add
    intro τ hτ
    obtain ⟨ρh, hρh, hcont⟩ := binaryEntropy_cont d (τ / 2) (by positivity)
    set ρ := min (τ / 8) (min (ρh / 4) ((1 / 2 - d) / 8)) with hρ
    have hρ0 : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by linarith))
    have hρ1 : ρ ≤ τ / 8 := min_le_left _ _
    have hρ2 : ρ ≤ ρh / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hρ3 : ρ ≤ (1 / 2 - d) / 8 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨d', σ', hd'0, hd'1, hdd, hσ'0, hσ'1, -⟩ :=
      approx_codes hC R1 R2 d D1 D2 δ hmem hd0 hδ0 hδ1 ρ hρ0 (by linarith)
    have hh := hcont d' hd'0.le (by linarith) hd0 (by linarith) (by linarith)
    have := (abs_lt.mp hh).2
    linarith
  refine ⟨hσ, ?_⟩
  have key : ∀ ε > 0, 2 * Dstar d - (D1 + D2) ≤ Psi d σ δ + ε := by
    intro ε hε
    set c := Real.log 2 * (Tdel δ + 1 / δ) + 2 * Real.log 2 + 1 with hc
    have hc0 : 0 < c := by positivity
    set B := δ + 2 * b0C with hB
    have hB0 : 0 < B := by positivity
    set τ := min (ε ^ 2 / (64 * 3 * c)) (ε / (64 * (B + 1))) with hτ
    have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
    have hτ1 : τ ≤ ε ^ 2 / (64 * 3 * c) := min_le_left _ _
    have hτ2 : τ ≤ ε / (64 * (B + 1)) := min_le_right _ _
    have hτc : 3 * c * τ ≤ ε ^ 2 / 64 := by
      have := mul_le_mul_of_nonneg_left hτ1 (by positivity : (0 : ℝ) ≤ 3 * c)
      have e : 3 * c * (ε ^ 2 / (64 * 3 * c)) = ε ^ 2 / 64 := by field_simp
      linarith
    have hτB : (B + 1) * τ ≤ ε / 64 := by
      have := mul_le_mul_of_nonneg_left hτ2 (by positivity : (0 : ℝ) ≤ B + 1)
      have e : (B + 1) * (ε / (64 * (B + 1))) = ε / 64 := by field_simp
      linarith
    obtain ⟨ρh, hρh, hcont⟩ := binaryEntropy_cont d τ hτ0
    set ρ := min (τ / 2) (min (ρh / 4) ((1 / 2 - d) / 8)) with hρ
    have hρ0 : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by linarith))
    have hρ1 : ρ ≤ τ / 2 := min_le_left _ _
    have hρ2 : ρ ≤ ρh / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hρ3 : ρ ≤ (1 / 2 - d) / 8 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨d', σ', hd'0, hd'1, hdd, hσ'0, hσ'1, hbound⟩ :=
      approx_codes hC R1 R2 d D1 D2 δ hmem hd0 hδ0 hδ1 ρ hρ0 (by linarith)
    have hh := hcont d' hd'0.le (by linarith) hd0 (by linarith) (by linarith)
    -- choose `L`
    set a := Real.log (1 / δ) with ha
    set L : ℕ := Nat.ceil (max a (64 * Real.log 2 * σ' * a ^ 2 / ε ^ 2)) + 1 with hL
    have hL0 : 0 < L := by omega
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL0
    have hLc : max a (64 * Real.log 2 * σ' * a ^ 2 / ε ^ 2) ≤ L := by
      rw [hL]; push_cast
      have := Nat.le_ceil (max a (64 * Real.log 2 * σ' * a ^ 2 / ε ^ 2)); linarith
    have hLa : a ≤ L := (le_max_left _ _).trans hLc
    have hLb : 64 * Real.log 2 * σ' * a ^ 2 / ε ^ 2 ≤ L := (le_max_right _ _).trans hLc
    have hcode := hbound L hL0 hLa
    have hsq1 : Real.sqrt (Real.log 2 * σ' * a ^ 2 / L) ≤ ε / 8 := by
      apply sqrt_le_of_sq _ _ (by positivity)
      rw [div_le_iff₀ hLR]
      rw [div_le_iff₀ (by positivity)] at hLb
      have e : (ε / 8) ^ 2 * L = L * ε ^ 2 / 64 := by ring
      rw [e]; linarith
    -- the shift of `Ψ`
    have hshift := psi_shift d d' σ σ' δ hd0 hd1 hd'0.le hd'1 hσ hσ'0 hδ0 hδ1
    have hm : max 0 (σ' - σ) ≤ 2 * τ := by
      apply max_le (by positivity)
      have := (abs_lt.mp hh).2
      linarith
    have hX : max 0 (InfoTheory.binaryEntropy d' - InfoTheory.binaryEntropy d)
        + max 0 (σ' - σ) ≤ 3 * τ := by
      have : max 0 (InfoTheory.binaryEntropy d' - InfoTheory.binaryEntropy d) ≤ τ :=
        max_le hτ0.le (abs_lt.mp hh).2.le
      linarith
    have hsq2 : Real.sqrt (Real.log 2 * (Tdel δ + 1 / δ) * max 0 (σ' - σ)) ≤ ε / 8 := by
      apply sqrt_le_of_sq _ _ (by positivity)
      have h1 : Real.log 2 * (Tdel δ + 1 / δ) * max 0 (σ' - σ)
          ≤ c * (2 * τ) := mul_le_mul (by linarith) hm (le_max_left _ _) hc0.le
      have hcτ : 0 ≤ c * τ := mul_nonneg hc0.le hτ0.le
      have e : (ε / 8) ^ 2 = ε ^ 2 / 64 := by ring
      rw [e]; linarith
    have hsq3 : Real.sqrt (2 * Real.log 2 * (max 0 (InfoTheory.binaryEntropy d'
        - InfoTheory.binaryEntropy d) + max 0 (σ' - σ))) ≤ ε / 8 := by
      apply sqrt_le_of_sq _ _ (by positivity)
      have h0 : 0 ≤ max 0 (InfoTheory.binaryEntropy d' - InfoTheory.binaryEntropy d)
          + max 0 (σ' - σ) := add_nonneg (le_max_left _ _) (le_max_left _ _)
      have h1 : 2 * Real.log 2 * (max 0 (InfoTheory.binaryEntropy d' - InfoTheory.binaryEntropy d)
          + max 0 (σ' - σ)) ≤ c * (3 * τ) := mul_le_mul (by
            have : 0 ≤ Real.log 2 * (Tdel δ + 1 / δ) :=
              mul_nonneg hl2.le (by have : 0 < 1 / δ := by positivity
                                    linarith)
            linarith) hX h0 hc0.le
      have e : (ε / 8) ^ 2 = ε ^ 2 / 64 := by ring
      rw [e]; linarith
    have hdB : |d' - d| * B ≤ 2 * ρ * B := mul_le_mul_of_nonneg_right hdd.le hB0.le
    have hDs : 2 * Dstar d ≤ 2 * Dstar d' + 2 * (2 * ρ) := by
      unfold Dstar Ad
      have h1 : d - d' ≤ 2 * ρ := by have := (abs_lt.mp hdd).1; linarith
      have h2 : (d - d') * (1 - sC) ≤ 2 * ρ * (1 - sC) :=
        mul_le_mul_of_nonneg_right h1 (by linarith [hsC.2])
      have h3 : 0 ≤ ρ * sC := mul_nonneg hρ0.le (by linarith [hsC.1])
      linarith
    rw [← hB] at hshift
    have h2ρB : 2 * ρ * B ≤ τ * B := mul_le_mul_of_nonneg_right (by linarith) hB0.le
    have hBτ : 0 ≤ B * τ := mul_nonneg hB0.le hτ0.le
    linarith
  have := le_of_forall_pos_le_add key
  linarith

/-- `G_d(σ)`: the largest side-distortion gain at excess `σ`. -/
noncomputable def Gd (d σ : ℝ) : ℝ :=
  sSup {g | ∃ R1 R2 D1 D2 : ℝ, (R1, R2, d, D1, D2) ∈ MDRegion ∧
    R1 + R2 ≤ 1 - InfoTheory.binaryEntropy d + σ ∧ g = Dstar d - (D1 + D2) / 2}

/-- **Theorem 1, consequence:** `G_d(σ) ≤ Ψ_d(σ, δ)/2` for every `δ ∈ (0,1)`. -/
theorem gain_le (hC : LowerEnvelopeAttained) (d σ δ : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) : Gd d σ ≤ (1 / 2) * Psi d σ δ := by
  apply Real.sSup_le _ (by have := psi_nonneg d σ δ hd0 hd1 hδ0 hδ1 hσ; linarith)
  rintro g ⟨R1, R2, D1, D2, hmem, hR, rfl⟩
  obtain ⟨hσ0, hb⟩ := stability_converse hC R1 R2 d D1 D2 δ hmem hd0 hd1 hδ0 hδ1
  have := psi_mono d _ σ δ hd0 hd1 hδ0 hδ1 hσ0 (by linarith)
  linarith

/-- **Corollary 1(a).** `2 G_d(σ) ≤ A_d δ/2 + √(ln2 (T_δ + θ) σ) + ln2 σ/(4 A_d b₀ δ)`. -/
theorem cor1a (hC : LowerEnvelopeAttained) (d σ δ : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    2 * Gd d σ ≤ Ad d * δ / 2
      + Real.sqrt (Real.log 2 * (Tdel δ + (if d = 0 then 0 else 2)) * σ)
      + Real.log 2 * σ / (4 * Ad d * b0C * δ) := by
  have h1 := gain_le hC d σ δ hd0 hd1 hσ hδ0 hδ1
  have h2 := psi_explicit_a d σ δ hd0 hd1 hσ hδ0 hδ1
  linarith

/-- **Corollary 1(b).** If `δ ≥ √(ln2 σ/T_δ)/(2 A_d b₀)`, then
`2 G_d(σ) ≤ A_d δ/2 + √(ln2 (T_δ + θ) σ)`. -/
theorem cor1b (hC : LowerEnvelopeAttained) (d σ δ : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : Real.sqrt (Real.log 2 * σ / Tdel δ) / (2 * Ad d * b0C) ≤ δ) :
    2 * Gd d σ ≤ Ad d * δ / 2
      + Real.sqrt (Real.log 2 * (Tdel δ + (if d = 0 then 0 else 2)) * σ) := by
  have h1 := gain_le hC d σ δ hd0 hd1 hσ hδ0 hδ1
  have h2 := psi_explicit_b d σ δ hd0 hd1 hσ hδ0 hδ1 hδ
  linarith

/-- **Corollary 1(c), converse half:** `G_d(0) ≤ 0`, i.e. `D₁ + D₂ ≥ 2 D_*(d)` on the
no-excess line. -/
theorem cor1c_le (hC : LowerEnvelopeAttained) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) :
    Gd d 0 ≤ 0 := by
  have hA : 0 < Ad d := by unfold Ad; linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  set δ := min (1 / 2) (ε / Ad d) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ2 : δ ≤ ε / Ad d := min_le_right _ _
  have h := cor1a hC d 0 δ hd0 hd1 le_rfl hδ0 hδ1
  simp only [mul_zero, Real.sqrt_zero, zero_div, add_zero] at h
  have : Ad d * δ ≤ ε := by
    have := mul_le_mul_of_nonneg_left hδ2 hA.le
    rwa [mul_div_cancel₀ _ hA.ne'] at this
  linarith

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
