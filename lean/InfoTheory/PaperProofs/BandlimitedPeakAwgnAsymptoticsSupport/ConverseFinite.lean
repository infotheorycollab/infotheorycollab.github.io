import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.CodeConverse
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Crossing
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Diag
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Triangle

/-! # A non-asymptotic converse for bandlimited peak-limited codes -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {W : Sig → Ω → ℝ} {P : Measure Ω}

/-- Message-averaged correlation of the codebook at two instants. -/
noncomputable def Code.corr {S : Set ℝ} {M : ℕ} (C : Code S M) (s t : ℝ) : ℝ :=
  (∑ w, C.word w s * C.word w t) / M

/-- Converse from the samples in `J` consecutive blocks of `n` samples, starting at `θ`. -/
theorem converse_blocks (hW : IsWhiteNoise W P) {S : Set ℝ} {M : ℕ} (hM : 0 < M) (C : Code S M)
    {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ w, C.err W P (Real.sqrt ρ)⁻¹ w ≤ ENNReal.ofReal ε) (J n : ℕ) (θ : ℝ) :
    (1 - ε) * Real.log M ≤ Real.log 2 + J * ((ρ * n) ^ 3 / 6)
      + ρ / 2 * ((∑ w, ∫ t, C.word w t ^ 2) / M)
      - ρ ^ 2 / 4 * ∑ j : Fin J, ∑ k : Fin n, ∑ l : Fin n,
        C.corr ((j * n : ℕ) + k + θ) ((j * n : ℕ) + l + θ) ^ 2 := by
  classical
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  set idx : Fin J × Fin n → ℤ := fun p => ((p.1 * n + p.2 : ℕ) : ℤ) with hidx
  have hinj : Function.Injective idx := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    have h0 : (((j : ℕ) * n + k : ℕ) : ℤ) = (((j' : ℕ) * n + k' : ℕ) : ℤ) := h
    have h1 : (j : ℕ) * n + k = j' * n + k' := by exact_mod_cast h0
    have hk := k.2; have hk' := k'.2
    have hn : 0 < n := by omega
    have h2 : (j : ℕ) = j' := by
      have e1 : ((j : ℕ) * n + k) / n = j := by
        rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hk, add_zero]
      have e2 : ((j' : ℕ) * n + k') / n = j' := by
        rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hk', add_zero]
      rw [← e1, h1, e2]
    have h3 : (k : ℕ) = k' := by rw [h2] at h1; omega
    exact Prod.ext (Fin.ext h2) (Fin.ext h3)
  set s : Fin J × Fin n → Sig := fun p => sncLp ((idx p : ℝ) + θ) with hs
  have hson : Orthonormal ℝ s := (sncLp_orthonormal θ).comp idx hinj
  set τ : Fin J → Fin n → ℝ := fun j k => ((j * n : ℕ) : ℝ) + k + θ with hτ
  have hτs : ∀ j k, (idx (j, k) : ℝ) + θ = τ j k := fun j k => by
    simp only [hidx, hτ]; push_cast; ring
  set K : Fin J → Matrix (Fin n) (Fin n) ℝ := fun j => Matrix.of fun k l =>
    C.corr (τ j k) (τ j l) with hK
  have hKp : ∀ j, (K j).PosSemidef := fun j => by
    set B : Matrix (Fin M) (Fin n) ℝ := Matrix.of fun w k => C.word w (τ j k) / Real.sqrt M with hB
    have h1 : K j = B.conjTranspose * B := by
      ext k l
      simp only [hK, hB, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        Code.corr]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [div_mul_div_comm, Real.mul_self_sqrt hMp.le]
    rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self B
  choose V hV1 hV2 hV3 hV4 using fun j => exists_diag (hKp j)
  set e : Fin J × Fin n → Sig := fun p => ∑ k, V p.1 p.2 k • s (p.1, k) with he
  have heon : Orthonormal ℝ e := block_orthonormal hson V hV1
  set lam : Fin J → Fin n → ℝ := fun j i => ∑ k, ∑ l, V j i k * V j i l * K j k l with hlam
  have hproj : ∀ w p, ∫ t, C.word w t * e p t = ∑ k, V p.1 p.2 k * C.word w (τ p.1 k) :=
    fun w p => by
      have hxp := (C.bandlimited w).memLp
      rw [integral_mul_eq_inner hxp, he]
      simp only
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, ← integral_mul_eq_inner hxp]
      simp only [hs]
      rw [(C.bandlimited w).integral_mul_sncLp, hτs]
  have hen : ∀ p : Fin J × Fin n,
      (∑ w, (∫ t, C.word w t * e p t) ^ 2) / M = lam p.1 p.2 := fun p => by
    simp_rw [hproj]
    simp only [hlam, hK, Matrix.of_apply, Code.corr]
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_div, Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ)
      (by simp)]
    simp_rw [Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun w _ => ?_
    ring
  have key := code_converse hW hM C (inv_pos.2 (Real.sqrt_pos.2 hρ)) hε herr heon
  have hσ : ∀ y : ℝ, y / (Real.sqrt ρ)⁻¹ ^ 2 = ρ * y := fun y => by
    rw [inv_pow, Real.sq_sqrt hρ.le, div_inv_eq_mul, mul_comm]
  simp_rw [hσ, hen] at key
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  simp only at key
  have hdiag : ∀ j k, K j k k ≤ 1 := fun j k => by
    simp only [hK, Matrix.of_apply, Code.corr]
    rw [div_le_one hMp]
    calc _ ≤ ∑ _w : Fin M, (1 : ℝ) := Finset.sum_le_sum fun w _ => by
          have := (sq_le_one_iff_abs_le_one _).2 (C.peak w (τ j k)); nlinarith
      _ = M := by simp
  have hblock : ∀ j, ∑ i, Real.log (1 + ρ * lam j i) / 2 ≤ ρ / 2 * ∑ i, lam j i
      - ρ ^ 2 / 4 * ∑ k, ∑ l, K j k l ^ 2 + (ρ * n) ^ 3 / 6 := fun j => by
    have h1 := sum_log_le (lam := lam j) (hV2 j) hρ.le (by
      simp only [hlam]; rw [hV3 j]
      calc _ ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ => hdiag j k
        _ = n := by simp)
    have h2 : ∑ i, lam j i ^ 2 = ∑ k, ∑ l, K j k l ^ 2 := hV4 j
    rwa [h2] at h1
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hblock j
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hKK : ∑ j, ∑ k, ∑ l, K j k l ^ 2 = ∑ j : Fin J, ∑ k : Fin n, ∑ l : Fin n,
        C.corr ((j * n : ℕ) + k + θ) ((j * n : ℕ) + l + θ) ^ 2 := rfl
  rw [← hKK]
  linarith

/-- Time-averaged deficit seen through a sliding window. -/
lemma sliding {h : ℝ → ℝ} (hc : Continuous h) (h0 : ∀ t, 0 ≤ h t) {a b α β T : ℝ} (hab : a ≤ b)
    (hαβ : α ≤ β) (h1 : 0 ≤ a + α) (h2 : b + β ≤ T) :
    Continuous (fun s => ∫ t in Icc (s + α) (s + β), h t) ∧
      ∫ s in a..b, ∫ t in Icc (s + α) (s + β), h t ≤ (β - α) * ∫ t in Icc 0 T, h t := by
  have e : ∀ s, ∫ t in Icc (s + α) (s + β), h t = ∫ v in α..β, h (s + v) := fun s => by
    rw [intervalIntegral.integral_comp_add_left (fun t => h t) s, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith)]
  simp_rw [e]
  have hcu : Continuous (Function.uncurry fun s v => h (s + v)) := hc.comp continuous_add
  refine ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcu α β, ?_⟩
  rw [intervalIntegral_intervalIntegral_swap (F := fun s v => h (s + v))
    ((hcu.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))]
  have hcu' : Continuous (Function.uncurry fun v s => h (s + v)) :=
    hc.comp (continuous_snd.add continuous_fst)
  calc ∫ v in α..β, ∫ s in a..b, h (s + v) ≤ ∫ _v in α..β, ∫ t in Icc 0 T, h t := by
        refine intervalIntegral.integral_mono_on hαβ
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcu' a b)
            |>.intervalIntegrable _ _) (by simp) fun v hv => ?_
        rw [intervalIntegral.integral_comp_add_right (fun t => h t) v,
          intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
        exact setIntegral_mono_set hc.continuousOn.integrableOn_Icc (Eventually.of_forall h0)
          (Icc_subset_Icc (by linarith [hv.1]) (by linarith [hv.2])).eventuallySubset
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Linearity of the integral for the combination used below. -/
lemma integral_split {f₁ f₂ g₁ g₂ g₃ : ℝ → ℝ} (h1 : Continuous f₁) (h2 : Continuous f₂)
    (h3 : Continuous g₁) (h4 : Continuous g₂) (h5 : Continuous g₃) (α β a b : ℝ) :
    ∫ s in a..b, (1 - f₁ s - f₂ s - α * g₁ s - β * (g₂ s + g₃ s))
      = (b - a) - (∫ s in a..b, f₁ s) - (∫ s in a..b, f₂ s) - α * (∫ s in a..b, g₁ s)
        - β * ((∫ s in a..b, g₂ s) + ∫ s in a..b, g₃ s) := by
  have sub : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
      ∫ s in a..b, (f s - g s) = (∫ s in a..b, f s) - ∫ s in a..b, g s := fun hf hg =>
    intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have c1 : Continuous fun s => 1 - f₁ s := continuous_const.sub h1
  have c2 : Continuous fun s => 1 - f₁ s - f₂ s := c1.sub h2
  have c3 : Continuous fun s => α * g₁ s := continuous_const.mul h3
  have c4 : Continuous fun s => 1 - f₁ s - f₂ s - α * g₁ s := c2.sub c3
  have c5 : Continuous fun s => g₂ s + g₃ s := h4.add h5
  have c6 : Continuous fun s => β * (g₂ s + g₃ s) := continuous_const.mul c5
  have e1 := sub c4 c6
  have e2 := sub c2 c3
  have e3 := sub c1 h2
  have e4 := sub (f := fun _ => (1 : ℝ)) continuous_const h1
  have e5 : ∫ s in a..b, α * g₁ s = α * ∫ s in a..b, g₁ s := intervalIntegral.integral_const_mul _ _
  have e6 : ∫ s in a..b, β * (g₂ s + g₃ s) = β * ∫ s in a..b, (g₂ s + g₃ s) :=
    intervalIntegral.integral_const_mul _ _
  have e7 : ∫ s in a..b, (g₂ s + g₃ s) = (∫ s in a..b, g₂ s) + ∫ s in a..b, g₃ s :=
    intervalIntegral.integral_add (h4.intervalIntegrable _ _) (h5.intervalIntegrable _ _)
  have e8 : ∫ _s in a..b, (1 : ℝ) = b - a := by simp
  try simp only at e1 e2 e3 e4
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

/-- Integrated correlation inequality for one signal. -/
lemma integrated_correlation {D' R : ℝ} (hD' : 0 < D') (hR : 0 < R) {x : ℝ → ℝ}
    (hx : IsBernstein Real.pi x) (hb : ∀ t, |x t| ≤ 1)
    (H : ∀ s u : ℝ, s ≤ u →
      1 - (1 - x s ^ 2) - (1 - x u ^ 2) - 2 / D' * (∫ t in Icc (s - R) (u + R), (1 - x t ^ 2))
        - 2 / zeroCost * ((∫ t in Icc (s - R) (s + R), (1 - x t ^ 2))
            + ∫ t in Icc (u - R) (u + R), (1 - x t ^ 2)) ≤ x s * x u)
    {a b T k l : ℝ} (hab : a ≤ b) (hk : 0 ≤ k) (hkl : k ≤ l) (ha : R ≤ a) (hbT : b + l + R ≤ T) :
    (b - a) - (2 + 4 * R / D' + 8 * R / zeroCost + 2 * (l - k) / D')
        * (∫ t in Icc 0 T, (1 - x t ^ 2)) ≤ ∫ s in a..b, x (s + k) * x (s + l) := by
  have hc := hx.continuous
  have hz := zeroCost_pos
  set h : ℝ → ℝ := fun t => 1 - x t ^ 2 with hh
  have hhc : Continuous h := continuous_deficit hc
  have hh0 : ∀ t, 0 ≤ h t := deficit_nonneg hb
  set I := ∫ t in Icc 0 T, h t with hI
  have hpt : ∀ v, 0 ≤ a + v → b + v ≤ T → ∫ s in a..b, h (s + v) ≤ I := fun v h1 h2 => by
    rw [intervalIntegral.integral_comp_add_right (fun t => h t) v,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hhc.continuousOn.integrableOn_Icc (Eventually.of_forall hh0)
      (Icc_subset_Icc h1 h2).eventuallySubset
  obtain ⟨c1, s1⟩ := sliding hhc hh0 (T := T) hab (show k - R ≤ l + R by linarith)
    (by linarith) (by linarith)
  obtain ⟨c2, s2⟩ := sliding hhc hh0 (T := T) hab (show k - R ≤ k + R by linarith)
    (by linarith) (by linarith)
  obtain ⟨c3, s3⟩ := sliding hhc hh0 (T := T) hab (show l - R ≤ l + R by linarith)
    (by linarith) (by linarith)
  have p1 := hpt k (by linarith) (by linarith)
  have p2 := hpt l (by linarith) (by linarith)
  have ck : Continuous fun s => h (s + k) := hhc.comp (continuous_id.add continuous_const)
  have cl : Continuous fun s => h (s + l) := hhc.comp (continuous_id.add continuous_const)
  set F1 := fun s => ∫ t in Icc (s + (k - R)) (s + (l + R)), h t with hF1
  set F2 := fun s => ∫ t in Icc (s + (k - R)) (s + (k + R)), h t with hF2
  set F3 := fun s => ∫ t in Icc (s + (l - R)) (s + (l + R)), h t with hF3
  have hlow : ∀ s, 1 - h (s + k) - h (s + l) - 2 / D' * F1 s - 2 / zeroCost * (F2 s + F3 s)
      ≤ x (s + k) * x (s + l) := fun s => by
    have := H (s + k) (s + l) (by linarith)
    simp only [hF1, hF2, hF3]
    convert this using 6 <;> ring_nf
  have hcL : Continuous fun s => 1 - h (s + k) - h (s + l) - 2 / D' * F1 s
      - 2 / zeroCost * (F2 s + F3 s) :=
    (((continuous_const.sub ck).sub cl).sub (continuous_const.mul c1)).sub
      (continuous_const.mul (c2.add c3))
  have hcR : Continuous fun s => x (s + k) * x (s + l) :=
    (hc.comp (continuous_id.add continuous_const)).mul (hc.comp (continuous_id.add continuous_const))
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab (hcL.intervalIntegrable a b)
    (hcR.intervalIntegrable a b) fun s _ => hlow s
  refine le_trans ?_ hmono
  rw [integral_split (f₁ := fun s => h (s + k)) (f₂ := fun s => h (s + l)) ck cl c1 c2 c3 (2 / D')
    (2 / zeroCost) a b]
  have q1 : 2 / D' * ∫ s in a..b, F1 s ≤ 2 / D' * ((l + R - (k - R)) * I) := by gcongr
  have q2 : 2 / zeroCost * ((∫ s in a..b, F2 s) + ∫ s in a..b, F3 s)
      ≤ 2 / zeroCost * ((k + R - (k - R)) * I + (l + R - (l - R)) * I) := by gcongr
  have e1 : (2 + 4 * R / D' + 8 * R / zeroCost + 2 * (l - k) / D') * I
      = I + I + 2 / D' * ((l + R - (k - R)) * I)
        + 2 / zeroCost * ((k + R - (k - R)) * I + (l + R - (l - R)) * I) := by
    field_simp; ring
  rw [e1]
  linarith

/-- **Non-asymptotic converse.** Here `D' < transitionCost`, `R` is the window of the correlation
inequality, `L` is the lag up to which correlations are used, and `n` is the block length. -/
theorem converse_finite {ε' : ℝ} (hε' : 0 < ε') (hε'D : ε' < transitionCost) :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {W : Sig → Ω → ℝ} {P : Measure Ω},
      IsWhiteNoise W P → ∀ {S : Set ℝ} {M : ℕ}, 0 < M → ∀ (C : Code S M) {ρ ε δ T : ℝ} {L n J : ℕ},
      0 < ρ → 0 ≤ ε → (∀ w, C.err W P (Real.sqrt ρ)⁻¹ w ≤ ENNReal.ofReal ε) →
      (∀ w, C.exterior T w ≤ δ) → 0 < L → L ≤ n → n + 2 * R ≤ T → T ≤ J * n →
      ρ * (A * L + 2 * L ^ 2 / (3 * (transitionCost - ε'))) ≤ 1 →
      (1 - ε) * Real.log M ≤ Real.log 2 + J * ((ρ * n) ^ 3 / 6) + ρ / 2 * (T + δ)
        - ρ ^ 2 / 4 * ((T - n - 2 * R) * ((n - L) / n) * (2 * L - (2 * L ^ 2 + 1) / (3 * L))) := by
  classical
  obtain ⟨R, hR, Hcorr⟩ := correlation_lower hε' hε'D
  set D' := transitionCost - ε' with hD'
  have hD'0 : 0 < D' := by rw [hD']; linarith
  have hz := zeroCost_pos
  set A := 2 + 4 * R / D' + 8 * R / zeroCost with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A, R, hA0, hR, ?_⟩
  intro Ω _ W P hW S M hM C ρ ε δ T L n J hρ hε herr hext hL hLn hnT hTJ hcond
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hn : 0 < n := lt_of_lt_of_le hL hLn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hLn' : (L : ℝ) ≤ n := by exact_mod_cast hLn
  have hT0 : 0 ≤ T := by linarith
  set a := R with ha
  set b := T - n - R with hb
  have hab : a ≤ b := by linarith
  set I : Fin M → ℝ := fun w => ∫ t in Icc 0 T, (1 - C.word w t ^ 2) with hI
  set Ibar := (∑ w, I w) / M with hIbar
  have hI0 : ∀ w, 0 ≤ I w := fun w => deficit_integral_nonneg (C.peak w) _
  have hIbar0 : 0 ≤ Ibar := div_nonneg (Finset.sum_nonneg fun w _ => hI0 w) hMp.le
  have hcont : ∀ w, Continuous (C.word w) := fun w => (C.bandlimited w).continuous
  -- energy
  have hE : (∑ w, ∫ t, C.word w t ^ 2) / M ≤ T + δ - Ibar := by
    have h1 : ∀ w, ∫ t, C.word w t ^ 2 ≤ T + δ - I w := fun w => by
      have h2 := integral_add_compl (μ := volume) (s := Icc 0 T) measurableSet_Icc
        (C.bandlimited w).integrable_sq
      have h3 : ∫ t in Icc 0 T, C.word w t ^ 2 = T - I w := by
        have h4 : I w = (∫ _t in Icc 0 T, (1 : ℝ)) - ∫ t in Icc 0 T, C.word w t ^ 2 :=
          integral_sub (integrable_const _) ((C.bandlimited w).integrable_sq.integrableOn)
        rw [h4, setIntegral_const, Real.volume_real_Icc_of_le hT0]; simp
      have h5 := hext w
      unfold Code.exterior at h5
      linarith
    rw [div_le_iff₀ hMp]
    calc _ ≤ ∑ w, (T + δ - I w) := Finset.sum_le_sum fun w _ => h1 w
      _ = M * (T + δ) - ∑ w, I w := by rw [Finset.sum_sub_distrib]; simp; ring
      _ = _ := by rw [hIbar]; field_simp
  -- the correlation of the codebook, integrated
  have hcorrc : ∀ k l : ℝ, Continuous fun s => C.corr (s + k) (s + l) := fun k l => by
    unfold Code.corr
    exact (continuous_finsetSum _ fun w _ =>
      ((hcont w).comp (continuous_id.add continuous_const)).mul
        ((hcont w).comp (continuous_id.add continuous_const))).div_const _
  have hcorr : ∀ k l : ℕ, k < n → l < n →
      (b - a) - (A + 2 * (gap k l : ℝ) / D') * Ibar ≤ ∫ s in a..b, C.corr (s + k) (s + l) := by
    have main : ∀ k l : ℕ, k ≤ l → l < n →
        (b - a) - (A + 2 * (gap k l : ℝ) / D') * Ibar ≤ ∫ s in a..b, C.corr (s + k) (s + l) := by
      intro k l hkl hl
      have hl' : (l : ℝ) ≤ n := by exact_mod_cast hl.le
      have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
      have hgap : (gap k l : ℝ) = l - k := by
        have : gap k l = l - k := by unfold gap; omega
        rw [this, Nat.cast_sub hkl]
      have h1 : ∀ w, (b - a) - (A + 2 * ((l : ℝ) - k) / D') * I w
          ≤ ∫ s in a..b, C.word w (s + k) * C.word w (s + l) := fun w =>
        integrated_correlation hD'0 hR (C.bandlimited w).isBernstein (C.peak w)
          (fun s u hsu => Hcorr _ s u (C.bandlimited w).isBernstein (C.peak w) hsu) hab
          (Nat.cast_nonneg k) hkl' le_rfl (by linarith)
      have h2 : ∫ s in a..b, C.corr (s + k) (s + l)
          = (∑ w, ∫ s in a..b, C.word w (s + k) * C.word w (s + l)) / M := by
        unfold Code.corr
        rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
        intro w _
        exact (((hcont w).comp (continuous_id.add continuous_const)).mul
          ((hcont w).comp (continuous_id.add continuous_const))).intervalIntegrable _ _
      rw [h2, le_div_iff₀ hMp, hgap]
      calc _ = ∑ w, ((b - a) - (A + 2 * ((l : ℝ) - k) / D') * I w) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hIbar]; simp; field_simp
        _ ≤ _ := Finset.sum_le_sum fun w _ => h1 w
    intro k l hk hl
    rcases le_total k l with h | h
    · exact main k l h hl
    · have h3 := main l k h hk
      rw [gap_comm]
      refine h3.trans (le_of_eq ?_)
      congr 1; funext s; unfold Code.corr
      congr 1; exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  -- average the block converse over the starting time
  set G := Real.log 2 + J * ((ρ * n) ^ 3 / 6) + ρ / 2 * ((∑ w, ∫ t, C.word w t ^ 2) / M)
    - (1 - ε) * Real.log M with hG
  set c : ℕ → ℕ → ℝ → ℝ := fun k l s => C.corr (s + k) (s + l) ^ 2 with hc
  have hcc : ∀ k l, Continuous (c k l) := fun k l => (hcorrc k l).pow 2
  have hc0 : ∀ k l s, 0 ≤ c k l s := fun k l s => sq_nonneg _
  have hθ : ∀ θ : ℝ, ρ ^ 2 / 4 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
      ∑ j ∈ Finset.range J, c k l (j * n + θ) ≤ G := fun θ => by
    have h1 := converse_blocks hW hM C hρ hε herr J n θ
    have h2 : ∑ j : Fin J, ∑ k : Fin n, ∑ l : Fin n,
        C.corr ((j * n : ℕ) + k + θ) ((j * n : ℕ) + l + θ) ^ 2
        = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ∑ j ∈ Finset.range J, c k l (j * n + θ) := by
      have h3 : ∀ j k l : ℕ, C.corr ((j * n : ℕ) + k + θ) ((j * n : ℕ) + l + θ) ^ 2
          = c k l (j * n + θ) := fun j k l => by
        simp only [hc]; push_cast; congr 2 <;> ring
      simp_rw [h3]
      rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ Finset.range n,
        ∑ j ∈ Finset.range J, c k l (j * n + θ))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun l =>
        ∑ j ∈ Finset.range J, c k l (j * n + θ))]
      exact Finset.sum_congr rfl fun l _ =>
        Fin.sum_univ_eq_sum_range (fun j => c k l (j * n + θ)) J
    rw [h2] at h1
    rw [hG]; linarith
  have hshift : ∀ k l (j : ℕ), Continuous fun θ : ℝ => c k l (j * n + θ) := fun k l j =>
    (hcc k l).comp (continuous_const.add continuous_id)
  have hint : ρ ^ 2 / 4 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ∫ s in a..b, c k l s
      ≤ n * G := by
    have h1 : ∫ θ in (0 : ℝ)..n, ρ ^ 2 / 4 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        ∑ j ∈ Finset.range J, c k l (j * n + θ) ≤ ∫ _θ in (0 : ℝ)..n, G := by
      refine intervalIntegral.integral_mono_on hnp.le (Continuous.intervalIntegrable ?_ _ _)
        (by simp) fun θ _ => hθ θ
      have hsc : Continuous fun θ : ℝ => ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          ∑ j ∈ Finset.range J, c k l (j * n + θ) :=
        continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
          continuous_finsetSum _ fun j _ => hshift k l j
      exact continuous_const.mul hsc
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul] at h1
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.integral_finsetSum fun k _ => (continuous_finsetSum _ fun l _ =>
      continuous_finsetSum _ fun j _ => hshift k l j).intervalIntegrable _ _]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [intervalIntegral.integral_finsetSum fun l _ => (continuous_finsetSum _ fun j _ =>
      hshift k l j).intervalIntegrable _ _]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (hshift k l j).intervalIntegrable _ _]
    have h2 : ∑ j ∈ Finset.range J, ∫ θ in (0 : ℝ)..n, c k l (j * n + θ)
        = ∫ s in (0 : ℝ)..(J * n : ℝ), c k l s := by
      have h3 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := c k l)
        (a := fun j : ℕ => (j : ℝ) * n) (n := J) fun j _ => (hcc k l).intervalIntegrable _ _
      simp only [Nat.cast_zero, zero_mul] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_comp_add_left (fun s => c k l s)]
      congr 1 <;> push_cast <;> ring
    rw [h2, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (by positivity)]
    exact setIntegral_mono_set ((hcc k l).integrableOn_Ioc) (Eventually.of_forall (hc0 k l))
      (Ioc_subset_Ioc hR.le (by linarith)).eventuallySubset
  -- tangent line
  have htan : ∀ k ∈ Finset.range n, ∀ l ∈ Finset.range n,
      (b - a) * (2 * tri L (gap k l) - tri L (gap k l) ^ 2)
        - 2 * Ibar * (A * tri L (gap k l) + 2 / D' * (tri L (gap k l) * (gap k l : ℝ)))
        ≤ ∫ s in a..b, c k l s := fun k hk l hl => by
    set q := tri L (gap k l) with hq
    have hq0 : 0 ≤ q := tri_nonneg _ _
    have h1 := hcorr k l (Finset.mem_range.1 hk) (Finset.mem_range.1 hl)
    have h2 : ∫ s in a..b, (2 * q * C.corr (s + k) (s + l) - q ^ 2) ≤ ∫ s in a..b, c k l s := by
      refine intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable
        ((continuous_const.mul (hcorrc k l)).sub continuous_const) _ _)
        ((hcc k l).intervalIntegrable _ _) fun s _ => ?_
      simp only [hc]
      nlinarith [sq_nonneg (C.corr (s + k) (s + l) - q)]
    refine le_trans ?_ h2
    have hs := intervalIntegral.integral_sub (μ := volume) (a := a) (b := b)
      (f := fun s => 2 * q * C.corr (s + k) (s + l)) (g := fun _ => q ^ 2)
      ((continuous_const.mul (hcorrc k l)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    rw [hs, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    have h3 : 2 * q * ((b - a) - (A + 2 * (gap k l : ℝ) / D') * Ibar)
        ≤ 2 * q * ∫ s in a..b, C.corr (s + k) (s + l) := by gcongr
    refine le_trans (le_of_eq ?_) (sub_le_sub_right h3 _)
    ring
  have hsum := Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => htan k hk l hl
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    at hsum
  have hT1 : ((n : ℝ) - L) * (2 * L - (2 * L ^ 2 + 1) / (3 * L))
      ≤ 2 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, tri L (gap k l)
        - ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, tri L (gap k l) ^ 2 := by
    have h1 := le_sum_square (f := fun t => 2 * tri L t - tri L t ^ 2) (L := L) (n := n)
      (fun t => by nlinarith [tri_nonneg L t, tri_le_one L t])
      (fun t ht => by simp [tri_of_le ht]) hL hLn
    have h2 : 2 * ∑ t ∈ Finset.range L, (2 * tri L t - tri L t ^ 2) - (2 * tri L 0 - tri L 0 ^ 2)
        = 2 * L - (2 * L ^ 2 + 1) / (3 * L) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_tri_sq hL]
      linarith [sum_tri hL]
    rw [h2] at h1
    refine h1.trans (le_of_eq ?_)
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hT2 : ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, tri L (gap k l) ≤ n * L := by
    have h1 := sum_square_le (f := tri L) (n := n) (tri_nonneg L) (fun t ht => tri_of_le ht) hL
    rwa [sum_tri hL] at h1
  have hT3 : ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, tri L (gap k l) * (gap k l : ℝ)
      ≤ n * (L ^ 2 / 3) := by
    have h1 := sum_square_le (f := fun t => tri L t * t) (n := n)
      (fun t => mul_nonneg (tri_nonneg L t) (Nat.cast_nonneg t))
      (fun t ht => by simp [tri_of_le ht]) hL
    rw [sum_tri_mul hL] at h1
    refine h1.trans ?_
    gcongr; linarith
  have hba : 0 ≤ b - a := by linarith
  have hfin : (b - a) * (((n : ℝ) - L) * (2 * L - (2 * L ^ 2 + 1) / (3 * L)))
      - 2 * Ibar * (n * (A * L + 2 * L ^ 2 / (3 * D')))
      ≤ ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ∫ s in a..b, c k l s := by
    refine le_trans ?_ hsum
    have hT1' : ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        (2 * tri L (gap k l) - tri L (gap k l) ^ 2)
        = 2 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, tri L (gap k l)
          - ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, tri L (gap k l) ^ 2 := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hT1']
    have h1 := mul_le_mul_of_nonneg_left hT1 hba
    have h2 : A * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, tri L (gap k l)
        + 2 / D' * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, tri L (gap k l) * (gap k l : ℝ)
        ≤ n * (A * L + 2 * L ^ 2 / (3 * D')) := by
      calc _ ≤ A * (n * L) + 2 / D' * (n * (L ^ 2 / 3)) := by gcongr
        _ = _ := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Ibar by positivity)
    linarith
  have hfin2 := (mul_le_mul_of_nonneg_left hfin (show 0 ≤ ρ ^ 2 / 4 by positivity)).trans hint
  -- divide by `n`
  have hcond' : ρ ^ 2 / 4 * (2 * Ibar * (n * (A * L + 2 * L ^ 2 / (3 * D'))))
      ≤ n * (ρ / 2 * Ibar) := by
    have h1 : 0 ≤ n * (ρ / 2 * Ibar) := by positivity
    calc _ = n * (ρ / 2 * Ibar) * (ρ * (A * L + 2 * L ^ 2 / (3 * D'))) := by ring
      _ ≤ n * (ρ / 2 * Ibar) * 1 := by gcongr
      _ = _ := mul_one _
  have hE' : ρ / 2 * ((∑ w, ∫ t, C.word w t ^ 2) / M) ≤ ρ / 2 * (T + δ - Ibar) := by gcongr
  have hlast : ρ ^ 2 / 4 * ((b - a) * (((n : ℝ) - L) * (2 * L - (2 * L ^ 2 + 1) / (3 * L))))
      ≤ n * (G + ρ / 2 * Ibar) := by linarith
  have hlast' : ρ ^ 2 / 4 * ((T - n - 2 * R) * ((n - L) / n) * (2 * L - (2 * L ^ 2 + 1) / (3 * L)))
      ≤ G + ρ / 2 * Ibar := by
    rw [← mul_le_mul_iff_right₀ hnp]
    refine le_trans (le_of_eq ?_) hlast
    rw [hb, ha]; field_simp; ring
  rw [hG] at hlast'
  linarith

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
