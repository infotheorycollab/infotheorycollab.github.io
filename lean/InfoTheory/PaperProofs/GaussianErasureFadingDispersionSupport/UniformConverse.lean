import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Reference
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.RealBounds
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.SumApprox

/-!
# A lower-tail bound that is uniform over the whole input power ball

This is the key step of the converse.  There is no restriction on the peak or on the empirical
distribution of a codeword.
-/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

lemma sum_linear {n : ℕ} (a b1 b2 b3 b4 b5 : ℝ) (f1 f2 f3 f4 f5 : Fin n → ℝ) :
    ∑ i, (a + b1 * f1 i + b2 * f2 i + b3 * f3 i + b4 * f4 i + b5 * f5 i) =
      n * a + b1 * ∑ i, f1 i + b2 * ∑ i, f2 i + b3 * ∑ i, f3 i + b4 * ∑ i, f4 i +
        b5 * ∑ i, f5 i := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

lemma block_gain {n : ℕ} (i : Fin n) {E : Set ℝ} (hE : MeasurableSet E) :
    (blockLaw μH n).real {ω | (ω i).1 ∈ E} = μH.real E := by
  have h1 := (measurePreserving_eval (fun _ : Fin n => useLaw μH) i).measure_preimage
    (s := Prod.fst ⁻¹' E) (measurable_fst hE).nullMeasurableSet
  have h2 := (measurePreserving_fst (μ := μH) (ν := gaussianReal 0 1)).measure_preimage
    hE.nullMeasurableSet
  rw [measureReal_def, measureReal_def, ← h2]
  exact congrArg _ h1

lemma trunc_onUse {P κ : ℝ} (hP : 0 < P) {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ)
    (hc2 : Integrable (fun h => cfun P h ^ 2) μH) :
    Integrable (fun o : ℝ × ℝ => |c' o.1| ^ 3) (useLaw μH) ∧
    ∫ o, c' o.1 ∂useLaw μH = ∫ h, c' h ∂μH ∧
    0 ≤ Var[fun o : ℝ × ℝ => c' o.1; useLaw μH] ∧
    Var[fun o : ℝ × ℝ => c' o.1; useLaw μH] ≤ ∫ h, cfun P h ^ 2 ∂μH ∧
    ∫ o, |c' o.1 - ∫ o, c' o.1 ∂useLaw μH| ^ 3 ∂useLaw μH ≤ 8 * κ := by
  have hfst := measurePreserving_fst (μ := μH) (ν := gaussianReal 0 1)
  have hint {f : ℝ → ℝ} (hf : Measurable f) : ∫ o, f o.1 ∂useLaw μH = ∫ h, f h ∂μH := by
    have h2 := integral_map (μ := useLaw μH) (φ := Prod.fst) measurable_fst.aemeasurable (f := f)
      hf.aestronglyMeasurable
    rw [useLaw, hfst.map_eq] at h2
    exact h2.symm
  have i3 : Integrable (fun h => |c' h| ^ 3) μH := by
    simpa only [abs_of_nonneg (hc.nonneg _)] using hc.int3
  have i3' : Integrable (fun o : ℝ × ℝ => |c' o.1| ^ 3) (useLaw μH) :=
    hfst.integrable_comp_of_integrable i3
  have i1' : Integrable (fun o : ℝ × ℝ => c' o.1) (useLaw μH) :=
    hfst.integrable_comp_of_integrable hc.int1
  have hm := hc.meas
  refine ⟨i3', hint hm, variance_nonneg _ _, ?_, ?_⟩
  · have h1 := variance_le_expectation_sq (μ := useLaw μH) (X := fun o : ℝ × ℝ => c' o.1)
      i1'.aestronglyMeasurable
    refine h1.trans ?_
    simp only [Pi.pow_apply]
    rw [hint (f := fun h => c' h ^ 2) (by fun_prop)]
    exact integral_mono hc.int2 hc2 fun h => pow_le_pow_left₀ (hc.nonneg h) (hc.le h) 2
  · refine (third_central_le i1' i3').trans ?_
    rw [hint (f := fun h => |c' h| ^ 3) (by fun_prop)]
    simp only [abs_of_nonneg (hc.nonneg _)]
    linarith [hc.bound]

lemma disp_upper {P κ : ℝ} (hP : 0 < P) {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ)
    (hc2 : Integrable (fun h => cfun P h ^ 2) μH) :
    disp μH P c' ≤ (∫ h, cfun P h ^ 2 ∂μH) + 1 := by
  have h1 : ∫ h, c' h ^ 2 ∂μH ≤ ∫ h, cfun P h ^ 2 ∂μH :=
    integral_mono hc.int2 hc2 fun h => pow_le_pow_left₀ (hc.nonneg h) (hc.le h) 2
  have h2 := P_mul_bbar_le (μH := μH) hP
  unfold disp
  nlinarith [sq_nonneg (∫ h, c' h ∂μH), sq_nonneg (P * bbar μH P)]

set_option maxHeartbeats 4000000 in
/-- **Uniform lower-tail bound.** -/
theorem uniform_tail {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1)
    (hc2 : Integrable (fun h => cfun P h ^ 2) μH) (z0 : ℝ) :
    ∃ A lam K c κ0 : ℝ, 0 ≤ K ∧ 0 < c ∧ 0 < κ0 ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n →
      (∀ k, ∫⁻ o, ENNReal.ofReal (refK μH P A lam n k o) ∂useLaw μH ≤ 1) ∧
      ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 ≤ n * P → ∃ k : Bool, ∀ c' κ, IsTrunc μH P c' κ →
        κ ≤ κ0 * √n → ∀ t, 0 ≤ t →
        Phi z0 + c * min 1 ((1 + t) / √n) - n * μH.real {h | c' h ≠ cfun P h} ≤
          (blockLaw μH n).real {ω | blockU μH P A lam k x (received x ω) ≤
            n * (∫ h, c' h ∂μH) + √(n * disp μH P c') * z0 + K * (1 + κ) + t} := by
  have hci : Integrable (cfun P) μH := by
    refine (hc2.add (integrable_const 1)).mono' (measurable_cfun P).aestronglyMeasurable
      (.of_forall fun h => ?_)
    rw [Real.norm_of_nonneg (cfun_nonneg hP h)]
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (cfun P h - 1)]
  -- constants of the gain law
  set β := bbar μH P with hβdef
  have hβ : 0 < β := bbar_pos hP hH
  set a4 := afour μH P with ha4def
  have ha4 : 0 ≤ a4 := afour_nonneg hP
  set E2 := ∫ h, cfun P h ^ 2 ∂μH with hE2def
  have hE2 : 0 ≤ E2 := integral_nonneg fun h => sq_nonneg _
  set V0 := P * β with hV0def
  have hV0 : 0 < V0 := by positivity
  have hsV0 : 0 < √V0 := Real.sqrt_pos.2 hV0
  set A := |z0| * a4 / √V0 + 1 with hAdef
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨K1, hK1, hone⟩ := oneUse_estimates hP hH hc2 hA0
  have hK10 : 0 < K1 := by linarith
  obtain ⟨p, hp0, hp1, hΦ⟩ := Phi_increase z0
  set bs := P ^ 2 * bsq μH P with hbsdef
  have hbs : 0 < bs := mul_pos (by positivity) (bsq_pos hP hH)
  set c0 := bs / 2 with hc0def
  have hc0 : 0 < c0 := by positivity
  have hsc0 : 0 < √c0 := Real.sqrt_pos.2 hc0
  set K0 := 240 * K1 / c0 with hK0def
  have hK0 : 0 < K0 := by positivity
  set L := (K0 + p) / p with hLdef
  have hL : 0 < L := by positivity
  have hpL : K0 + p ≤ p * L := by rw [hLdef]; field_simp; exact le_refl _
  set ρ3 := rho μH P 3 with hρ3def
  have hρ3 : 0 < ρ3 := rho_pos hP hH (by norm_num)
  set Lz := |z0| * (4 * K1) / √V0 with hLz
  have hLz0 : 0 ≤ Lz := by positivity
  set lam := (4 * K1 + Lz + L) * (2 / ρ3) with hlamdef
  have hlam0 : 0 ≤ lam := by positivity
  have hlam : 4 * K1 + Lz + L ≤ lam * (ρ3 / 2) := by rw [hlamdef]; field_simp; exact le_refl _
  obtain ⟨u0, hu01, hone⟩ := hone lam hlam0
  set a2m := 2 * (∫ h, cfun P h ∂μH) / P + 3 / P with ha2m
  have hC0 : 0 ≤ ∫ h, cfun P h ∂μH := integral_nonneg fun h => cfun_nonneg hP h
  have ha2m0 : 0 ≤ a2m := by positivity
  set K2 := E2 + 1 + a2m * (P + 1) + 3 * P ^ 2 * a4 + E2 with hK2def
  have hK20 : 0 ≤ K2 := by positivity
  set C9 := (E2 + 1) + a4 + K2 * P + 4 * K1 * (1 + P) with hC9
  have hC90 : 0 ≤ C9 := by positivity
  set Cs := 1 + C9 with hCs
  have hCs1 : 1 ≤ Cs := by linarith
  set κ0 := p * √c0 / (4 * K0) with hκ0def
  have hκ0 : 0 < κ0 := by positivity
  set K := 6 * K1 + K1 * lam + 1 + Lz + L with hKdef
  have hKL : L ≤ K := by
    have : 0 ≤ K1 * lam := by positivity
    rw [hKdef]; linarith
  -- largeness of the blocklength
  have hev : ∀ᶠ n : ℕ in Filter.atTop, u0 + 2 * (β * P + 3 * P ^ 2 * A + 81) / β +
      2 * (|z0| * K2 / √V0) / β + 8 * K1 / bs + 2 * P + 4 * (K0 * (1 + P)) / (p * √c0) + 2 ≤
        root n := tendsto_root.eventually_ge_atTop _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨A, lam, K, p / (2 * Cs), κ0, by linarith [hKL], by positivity, hκ0, max N 2,
    le_max_right _ _, fun n hn => ?_⟩
  have hNn := hN n ((le_max_left _ _).trans hn)
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set u := root n with hudef
  have hu32 : u ^ 32 = n := root_pow n
  have hu16 : u ^ 16 = √n := root_pow16 n
  have q1 : 0 ≤ 2 * (β * P + 3 * P ^ 2 * A + 81) / β := by positivity
  have q2 : 0 ≤ 2 * (|z0| * K2 / √V0) / β := by positivity
  have q3 : 0 ≤ 8 * K1 / bs := by positivity
  have q4 : 0 ≤ 4 * (K0 * (1 + P)) / (p * √c0) := by positivity
  have huu0 : u0 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hupos : 0 < u := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have e1 : 2 * (β * P + 3 * P ^ 2 * A + 81) / β ≤ u := by linarith
  have e2 : 2 * (|z0| * K2 / √V0) / β ≤ u := by linarith
  have e3 : 8 * K1 / bs ≤ u := by linarith
  have e4 : 2 * P ≤ u := by linarith
  have e5 : 4 * (K0 * (1 + P)) / (p * √c0) ≤ u := by linarith
  set e := 1 / (n : ℝ) ^ 2 with hedef
  have he0 : 0 < e := by positivity
  have he1 : e < 1 := by rw [hedef, div_lt_one (by positivity)]; nlinarith
  refine ⟨fun k => refMix_mass hP (by positivity) he0.le he1.le
    (hone u huu0 (slope A u k) (abs_slope hA0 hupos.le k)).1, fun x hx => ?_⟩
  -- truncated coordinates
  set y : Fin n → ℝ := fun i => if x i ^ 2 ≤ u ^ 4 then x i else 0 with hydef
  set j : Fin n → ℝ := fun i => if x i ^ 2 ≤ u ^ 4 then 0 else 1 with hjdef
  set Q4 := ∑ i, y i ^ 4 with hQ4
  set Q6 := ∑ i, y i ^ 6 with hQ6
  set Q2 := ∑ i, y i ^ 2 with hQ2
  set J := ∑ i, j i with hJ
  set D := n * P - Q2 with hD
  set Δ := Q4 / n - 3 * P ^ 2 with hΔ
  set G6 := Q6 / n with hG6
  have hQ60 : 0 ≤ Q6 := Finset.sum_nonneg fun i _ => by positivity
  have hG60 : 0 ≤ G6 := by positivity
  have hJ0 : 0 ≤ J := Finset.sum_nonneg fun i _ => by simp only [hjdef]; split_ifs <;> norm_num
  have hJD : J * u ^ 4 ≤ D := by
    have h1 : J * u ^ 4 ≤ ∑ i, (x i ^ 2 - y i ^ 2) := by
      rw [hJ, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [hjdef, hydef]
      split_ifs with h
      · simp
      · push Not at h; simp; exact h.le
    rw [Finset.sum_sub_distrib] at h1
    rw [hD]; linarith
  have hD0 : 0 ≤ D := (by positivity : 0 ≤ J * u ^ 4).trans hJD
  have hQ20 : 0 ≤ Q2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hDn : D ≤ n * P := by rw [hD]; linarith
  have hyu (i) : y i ^ 2 ≤ u ^ 4 := by
    simp only [hydef]; split_ifs with h
    · exact h
    · simp; positivity
  have hG6u : G6 ≤ u ^ 8 * P := by
    rw [hG6, div_le_iff₀ hn0]
    calc Q6 ≤ ∑ i, u ^ 8 * y i ^ 2 := Finset.sum_le_sum fun i _ => by
          have := pow_le_pow_left₀ (sq_nonneg (y i)) (hyu i) 2
          calc y i ^ 6 = (y i ^ 2) ^ 2 * y i ^ 2 := by ring
            _ ≤ (u ^ 4) ^ 2 * y i ^ 2 := by gcongr
            _ = _ := by ring
      _ = u ^ 8 * Q2 := by rw [← Finset.mul_sum]
      _ ≤ u ^ 8 * (n * P) := by
          have : 0 ≤ D := (by positivity : 0 ≤ J * u ^ 4).trans hJD
          gcongr; linarith
      _ = _ := by ring
  have hcube : ∑ i, (1 + y i ^ 2) ^ 3 ≤ 4 * (n * (1 + G6)) := by
    have h1 : ∑ i, (1 + y i ^ 2) ^ 3 ≤ ∑ i, 4 * (1 + y i ^ 6) := Finset.sum_le_sum fun i _ => by
      have := add_cube_le zero_le_one (sq_nonneg (y i))
      calc _ ≤ _ := this
        _ = _ := by ring
    refine h1.trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have e1 : (n : ℝ) * (1 + G6) = n + Q6 := by rw [hG6]; field_simp
    rw [e1]
  -- the sign of the quartic tilt
  obtain ⟨k, hk⟩ : ∃ k : Bool, slope A u k * Δ = A / u ^ 16 * |Δ| := by
    rcases le_total 0 Δ with h | h
    · exact ⟨true, by simp [slope, abs_of_nonneg h]⟩
    · exact ⟨false, by simp [slope, abs_of_nonpos h]⟩
  refine ⟨k, fun c' κ hc hκ t ht => ?_⟩
  set θ := slope A u k with hθdef
  have hθ' : |θ| = A / u ^ 16 := abs_slope hA0 hupos.le k
  obtain ⟨-, hψ, hx1⟩ := hone u huu0 θ hθ'
  replace hx1 := hx1 c' κ hc
  set η := lam / u ^ 32 with hηdef
  set ψ := psi μH P (rho μH P 2) u θ η with hψdef
  set ℓ := -Real.log (1 - e) with hℓ
  set cap := Real.log n / 2 + 1 / 2 - Real.log e with hcapdef
  have hκn : 0 ≤ κ := (integral_nonneg fun h => pow_nonneg (hc.nonneg h) 3).trans hc.bound
  obtain ⟨w3, w1, wv0, wv, wt⟩ := trunc_onUse hP hc hc2
  have hℓn : n * ℓ ≤ 1 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - e)
    have h2 : (1 - e)⁻¹ - 1 ≤ 1 / n := by
      have h3 : (0 : ℝ) < n ^ 2 - 1 := by nlinarith
      have h4 : (1 - e)⁻¹ - 1 = 1 / ((n : ℝ) ^ 2 - 1) := by
        have : 1 - e = ((n : ℝ) ^ 2 - 1) / n ^ 2 := by rw [hedef]; field_simp
        rw [this, inv_div]; field_simp; ring
      rw [h4]
      apply one_div_le_one_div_of_le hn0; nlinarith
    calc n * ℓ ≤ n * (1 / n) := by gcongr; rw [hℓ]; linarith
      _ = 1 := by field_simp
  have hcapu : cap ≤ 81 * u := by
    have h1 : Real.log n = 32 * Real.log u := by
      rw [← hu32, Real.log_pow]; norm_num
    have h2 : Real.log e = -(2 * Real.log n) := by
      rw [hedef, one_div, Real.log_inv, Real.log_pow]; norm_num
    have h3 := Real.log_le_sub_one_of_pos hupos
    rw [hcapdef, h2, h1]; linarith
  have hcap : β * P + 3 * P ^ 2 * A + cap ≤ β / 2 * u ^ 4 := by
    have h1 : 2 * (β * P + 3 * P ^ 2 * A + 81) ≤ u * β := by rwa [div_le_iff₀ hβ] at e1
    have h2 : 0 ≤ β * P + 3 * P ^ 2 * A := by positivity
    have h3 : (β * P + 3 * P ^ 2 * A + 81) * u ≤ β / 2 * u ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 hupos.le
      linarith
    have h4 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
    have h5 : β / 2 * u ^ 2 ≤ β / 2 * u ^ 4 := by gcongr
    have h6 := le_mul_of_one_le_right h2 hu1
    linarith
  set a2 := atwo μH P c' with ha2def
  have ha2 : |a2| ≤ a2m := abs_atwo_le hP hc hci
  set K2' := E2 + 1 + |a2| * (P + 1) + 3 * P ^ 2 * a4 + E2 with hK2'
  have hK2le : K2' ≤ K2 := by rw [hK2', hK2def]; gcongr
  have hK2'0 : 0 ≤ K2' := by positivity
  have hK2u : |z0| * K2' / √V0 ≤ β / 2 * u ^ 16 := by
    have h1 : |z0| * K2' / √V0 ≤ |z0| * K2 / √V0 := by gcongr
    have h2 : 2 * (|z0| * K2 / √V0) ≤ u * β := by rwa [div_le_iff₀ hβ] at e2
    have h3 : u ≤ u ^ 16 := le_self_pow₀ hu1 (by norm_num)
    have h4 : β / 2 * u ≤ β / 2 * u ^ 16 := by gcongr
    linarith
  -- the independent summands
  set X : Fin n → ℝ × ℝ → ℝ := fun i => if x i ^ 2 ≤ u ^ 4 then
    xi P c' (rho μH P 2) u θ η (x i) else fun o => c' o.1 with hXdef
  set cs : Fin n → ℝ := fun i => if x i ^ 2 ≤ u ^ 4 then ψ + ℓ else cap with hcsdef
  set m : Fin n → ℝ := fun i => ∫ o, X i o ∂useLaw μH with hmdef
  set v : Fin n → ℝ := fun i => Var[X i; useLaw μH] with hvdef
  set vJ : Fin n → ℝ := fun i => if x i ^ 2 ≤ u ^ 4 then 0 else
    Var[fun o : ℝ × ℝ => c' o.1; useLaw μH] with hvJdef
  set C := ∫ h, c' h ∂μH with hCdef
  set V := disp μH P c' with hVdef
  have hXm (i) : Measurable (X i) := by
    simp only [hXdef]; split_ifs
    · exact (measurable_idens_receive hP hc _).sub ((measurable_tilt _ _ _ _ _).comp
        (measurable_receive _))
    · exact hc.meas.comp measurable_fst
  have hX3 (i) : Integrable (fun o => |X i o| ^ 3) (useLaw μH) := by
    simp only [hXdef]; split_ifs with h
    · exact (hx1 (x i) h).2.2.1
    · exact w3
  have hu32' : (0 : ℝ) < u ^ 32 := by positivity
  -- means
  have hmi (i) : m i + cs i ≤ (C - β * P + 3 * P ^ 2 * θ + (K1 * (1 + lam) / u ^ 32 + ℓ)) +
      β * y i ^ 2 + (-θ) * y i ^ 4 + (-(η * (ρ3 / 2))) * y i ^ 6 +
        K1 / u ^ 32 * (1 + y i ^ 2) ^ 3 + (β * P - 3 * P ^ 2 * θ + cap) * j i := by
    simp only [hmdef, hcsdef, hXdef, hydef, hjdef]
    split_ifs with h
    · have h1 := (hx1 (x i) h).1
      have h2 : K1 * (1 + x i ^ 2) ^ 3 / u ^ 32 = K1 / u ^ 32 * (1 + x i ^ 2) ^ 3 := by ring
      have h3 : η * (ρ3 / 2 * x i ^ 6) = η * (ρ3 / 2) * x i ^ 6 := by ring
      linarith
    · rw [w1]
      have h1 : 0 ≤ K1 * (1 + lam) / u ^ 32 := by positivity
      have h2 : 0 ≤ K1 / u ^ 32 := by positivity
      have h3 : 0 ≤ ℓ := by
        rw [hℓ]; exact neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))
      simp
      linarith
  have hm : ∑ i, m i + ∑ i, cs i ≤ u ^ 32 * C + β * (J * P - D) -
      θ * (u ^ 32 * Δ + J * (3 * P ^ 2)) -
      lam * (ρ3 / 2) * G6 + 4 * K1 * (1 + G6) + K1 * (1 + lam) + 1 + J * cap := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hmi i
    rw [Finset.sum_add_distrib, sum_linear] at h1
    have h2 : K1 / u ^ 32 * ∑ i, (1 + y i ^ 2) ^ 3 ≤ 4 * K1 * (1 + G6) := by
      calc _ ≤ K1 / u ^ 32 * (4 * (n * (1 + G6))) := by gcongr
        _ = _ := by rw [hu32]; field_simp
    have h3 : η * (ρ3 / 2) * Q6 = lam * (ρ3 / 2) * G6 := by rw [hηdef, hG6, hu32]; ring
    have h4 : (n : ℝ) * (K1 * (1 + lam) / u ^ 32) = K1 * (1 + lam) := by rw [hu32]; field_simp
    have h5 : u ^ 32 * Δ = Q4 - n * (3 * P ^ 2) := by rw [hu32, hΔ]; field_simp
    rw [h5, hu32, hD]
    refine h1.trans ?_
    linarith
  -- variances
  have hvi (i) : |v i - (((V - a2 * P - 3 * P ^ 2 * a4) + a2 * y i ^ 2 + a4 * y i ^ 4 + 0 * 0 +
      1 * vJ i + (-V + a2 * P + 3 * P ^ 2 * a4) * j i))| ≤ K1 / u ^ 16 * (1 + y i ^ 2) ^ 3 := by
    simp only [hvdef, hXdef, hydef, hjdef, hvJdef]
    split_ifs with h
    · have h1 := (hx1 (x i) h).2.1
      have h2 : K1 * (1 + x i ^ 2) ^ 3 / u ^ 16 = K1 / u ^ 16 * (1 + x i ^ 2) ^ 3 := by ring
      rw [h2] at h1
      convert h1 using 2
      ring
    · have h2 : 0 ≤ K1 / u ^ 16 := by positivity
      have : ∀ w : ℝ, w - ((V - a2 * P - 3 * P ^ 2 * a4) + a2 * 0 ^ 2 + a4 * 0 ^ 4 + 0 * 0 +
        1 * w + (-V + a2 * P + 3 * P ^ 2 * a4) * 1) = 0 := fun w => by ring
      rw [this, abs_zero]; positivity
  have hv : |∑ i, v i - (u ^ 32 * V - J * V + a2 * (J * P - D) +
      a4 * (u ^ 32 * Δ + J * (3 * P ^ 2)) + ∑ i, vJ i)| ≤ 4 * K1 * u ^ 16 * (1 + G6) := by
    have h1 := (Finset.abs_sum_le_sum_abs (fun i => v i - (((V - a2 * P - 3 * P ^ 2 * a4) +
      a2 * y i ^ 2 + a4 * y i ^ 4 + 0 * 0 +
      1 * vJ i + (-V + a2 * P + 3 * P ^ 2 * a4) * j i))) Finset.univ).trans
      (Finset.sum_le_sum fun i _ => hvi i)
    rw [Finset.sum_sub_distrib, sum_linear (f3 := fun _ => 0), ← Finset.mul_sum] at h1
    have h2 : K1 / u ^ 16 * ∑ i, (1 + y i ^ 2) ^ 3 ≤ 4 * K1 * u ^ 16 * (1 + G6) := by
      calc _ ≤ K1 / u ^ 16 * (4 * (n * (1 + G6))) := by gcongr
        _ = _ := by rw [← hu32]; field_simp
    have h5 : u ^ 32 * Δ = Q4 - n * (3 * P ^ 2) := by rw [hu32, hΔ]; field_simp
    refine le_trans (le_of_eq ?_) (h1.trans h2)
    rw [h5, hu32, hD]
    congr 1
    ring
  have hvJ0 : 0 ≤ ∑ i, vJ i := Finset.sum_nonneg fun i _ => by
    simp only [hvJdef]; split_ifs
    · exact le_refl _
    · exact wv0
  have hvJ : ∑ i, vJ i ≤ J * E2 := by
    rw [hJ, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [hvJdef, hjdef]; split_ifs
    · simp
    · rw [one_mul]; exact wv
  have hv00 (i) : 0 ≤ v i := variance_nonneg _ _
  have hv0 : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hv00 i
  have hVV0 : V0 ≤ V := disp_lower hP hc
  have hV1 : V ≤ E2 + 1 := disp_upper hP hc hc2
  obtain ⟨hvar, hmar⟩ := margin (L := L) (K2 := K2') hu1 hβ hP ha4 hV0 hVV0 hV1 hK10.le hG60 hJ0
    hJD hvJ0 hvJ hE2 hK2' hAdef hlam0 hlam hk hθ' hcap hK2u hm hv0 hv
  -- size of the variance
  set vs := ∑ i, v i with hvs
  have hvlow : c0 * n ≤ vs := by
    have h1 (i) : bs * (1 - j i) ≤ v i := by
      by_cases h : x i ^ 2 ≤ u ^ 4
      · have h2 := (hx1 (x i) h).2.1
        have h3 := variance_idens_lower hP hc (x i)
        rw [variance_idens hP hc] at h3
        have h4 : K1 * (1 + x i ^ 2) ^ 3 / u ^ 16 ≤ bs := by
          have h5 : 1 + x i ^ 2 ≤ 2 * u ^ 4 := by
            have : 1 ≤ u ^ 4 := one_le_pow₀ hu1
            linarith
          calc _ ≤ K1 * (2 * u ^ 4) ^ 3 / u ^ 16 := by gcongr
            _ = 8 * K1 / u ^ 4 := by field_simp; ring
            _ ≤ bs := by
                rw [div_le_iff₀ (by positivity)]
                rw [div_le_iff₀ hbs] at e3
                calc _ ≤ u * bs := e3
                  _ ≤ u ^ 4 * bs := by gcongr; exact le_self_pow₀ hu1 (by norm_num)
                  _ = _ := by ring
        have h6 := (abs_le.1 h2).1
        have h7 : v i = Var[xi P c' (rho μH P 2) u θ η (x i); useLaw μH] := by
          simp only [hvdef, hXdef, if_pos h]
        have h8 : j i = 0 := by simp only [hjdef, if_pos h]
        rw [h7, h8]
        have h9 : 2 * P ^ 2 * bsq μH P = 2 * bs := by rw [hbsdef]; ring
        rw [h9] at h3
        linarith
      · have h8 : j i = 1 := by simp only [hjdef, if_neg h]
        rw [h8, sub_self, mul_zero]; exact hv00 i
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    have h3 : J ≤ n / 2 := by
      have h4 : J * u ^ 4 ≤ n * P := hJD.trans hDn
      have h5 : 2 * P ≤ u ^ 4 := e4.trans (le_self_pow₀ hu1 (by norm_num))
      have h6 : J * (2 * P) ≤ n * P := (mul_le_mul_of_nonneg_left h5 hJ0).trans h4
      have h7 : (2 * J) * P ≤ n * P := by linarith
      have := le_of_mul_le_mul_right h7 hP
      linarith
    calc c0 * n = bs * (n - n / 2) := by rw [hc0def]; ring
      _ ≤ bs * (n - J) := by gcongr
      _ ≤ _ := h2
  have hvpos : 0 < vs := (by positivity : 0 < c0 * n).trans_le hvlow
  set σ := √vs with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 hvpos
  have hσ2 : σ ^ 2 = vs := Real.sq_sqrt hvpos.le
  have hu16' : 1 ≤ u ^ 16 := one_le_pow₀ hu1
  have hσup : σ ≤ Cs * (u ^ 16 * (1 + |Δ|)) := by
    have hd := abs_nonneg Δ
    have h1 : vs ≤ C9 * (u ^ 32 * (1 + |Δ|)) := by
      have h2 := (abs_le.1 hvar).2
      have h3 : K2' * D ≤ K2 * P * u ^ 32 := by
        calc _ ≤ K2 * (n * P) := by gcongr
          _ = _ := by rw [hu32]; ring
      have h4 : 4 * K1 * u ^ 16 * (1 + G6) ≤ 4 * K1 * (1 + P) * u ^ 32 := by
        have h5 : 1 + G6 ≤ (1 + P) * u ^ 16 := by
          have h6 : u ^ 8 * P ≤ u ^ 16 * P := by gcongr <;> norm_num
          linarith
        calc _ ≤ 4 * K1 * u ^ 16 * ((1 + P) * u ^ 16) := by gcongr
          _ = _ := by ring
      have h5 : u ^ 32 * V ≤ u ^ 32 * (E2 + 1) := by gcongr
      have h6 : 0 ≤ (E2 + 1 + K2 * P + 4 * K1 * (1 + P)) * (u ^ 32 * |Δ|) := by positivity
      have h7 : 0 ≤ a4 * u ^ 32 := by positivity
      rw [hC9]; linarith
    rw [hσdef]
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, h1.trans ?_⟩
    have h2 : C9 ≤ Cs ^ 2 := by rw [hCs]; have := mul_nonneg hC90 hC90; linarith
    have h3 : 1 + |Δ| ≤ (1 + |Δ|) ^ 2 := by have := mul_nonneg hd hd; linarith
    calc _ ≤ Cs ^ 2 * (u ^ 32 * (1 + |Δ|) ^ 2) := by gcongr
      _ = _ := by ring
  -- third moments and the normal approximation
  set T : Fin n → ℝ := fun i => 8 * K1 * κ + K1 * (1 + y i ^ 2) ^ 3 with hTdef
  have hT (i) : ∫ o, |X i o - m i| ^ 3 ∂useLaw μH ≤ T i := by
    simp only [hmdef, hTdef, hXdef, hydef]
    split_ifs with h
    · have h1 := (hx1 (x i) h).2.2.2
      have : 0 ≤ K1 * κ := by positivity
      linarith
    · have h1 : 8 * κ ≤ 8 * K1 * κ := by
        have := mul_le_mul_of_nonneg_right hK1 hκn; linarith
      have h2 : 0 ≤ K1 * (1 + (0 : ℝ) ^ 2) ^ 3 := by positivity
      linarith
  set G := 1 + κ + G6 with hGdef
  have hG1 : 1 ≤ G := by linarith
  have hTsum : ∑ i, T i ≤ 8 * K1 * (n * G) := by
    have h0 : ∑ i, T i = n * (8 * K1 * κ) + K1 * ∑ i, (1 + y i ^ 2) ^ 3 := by
      simp only [hTdef]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h0]
    have h1 : K1 * ∑ i, (1 + y i ^ 2) ^ 3 ≤ K1 * (4 * (n * (1 + G6))) := by gcongr
    have h2 : 0 ≤ K1 * (n * (1 + G6)) := by positivity
    rw [hGdef]; linarith
  set a := n * C + √(n * V) * z0 + K * (1 + κ) + t with hadef
  set B := a - ∑ i, cs i - ∑ i, m i with hBdef
  have hBE := sum_berryEsseen hXm hX3 (m := m) (v := v) (fun i => rfl) (fun i => rfl) hT hσ hσ2
    (a - ∑ i, cs i)
  have hBEerr : 30 * (∑ i, T i) / σ ^ 3 ≤ K0 * G / σ := by
    rw [div_le_div_iff₀ (by positivity) hσ]
    have h1 : 30 * (∑ i, T i) ≤ K0 * G * vs := by
      calc _ ≤ 30 * (8 * K1 * (n * G)) := by gcongr
        _ = K0 * G * (c0 * n) := by rw [hK0def]; field_simp; ring
        _ ≤ _ := by gcongr
    calc _ ≤ K0 * G * vs * σ := by gcongr
      _ = _ := by rw [← hσ2]; ring
  set F := (blockLaw μH n).real {ω | ∑ i, X i (ω i) ≤ a - ∑ i, cs i} with hFdef
  have hF : Phi (B / σ) - K0 * G / σ ≤ F := by
    have := (abs_le.1 hBE).1
    rw [hBdef]; linarith
  have hKineq : 6 * K1 + K1 * lam + 1 + Lz + L * (1 + κ) ≤ K * (1 + κ) := by
    have h1 : 0 ≤ (6 * K1 + K1 * lam + 1 + Lz) * κ := by positivity
    rw [hKdef]; linarith
  have hB : z0 * σ + (t + u ^ 16 * |Δ| + L * G) ≤ B := by
    rw [hBdef, hadef, ← hu32, hGdef]
    linarith
  have hG2 : K0 * G ≤ p / 2 * σ := by
    have h1 : √c0 * u ^ 16 ≤ σ := by
      rw [hσdef, hu16, ← Real.sqrt_mul hc0.le]
      exact Real.sqrt_le_sqrt hvlow
    have h2 : K0 * κ ≤ p / 4 * (√c0 * u ^ 16) := by
      calc _ ≤ K0 * (κ0 * √n) := by gcongr
        _ = _ := by rw [hκ0def, hu16]; field_simp
    have h3 : K0 * (1 + G6) ≤ p / 4 * (√c0 * u ^ 16) := by
      have h4 : 1 + G6 ≤ (1 + P) * u ^ 8 := by
        have : 1 ≤ u ^ 8 := one_le_pow₀ hu1
        linarith
      have h5 : K0 * (1 + P) ≤ p / 4 * √c0 * u := by
        rw [div_le_iff₀ (by positivity)] at e5; linarith
      calc _ ≤ K0 * ((1 + P) * u ^ 8) := by gcongr
        _ = K0 * (1 + P) * u ^ 8 := by ring
        _ ≤ p / 4 * √c0 * u * u ^ 8 := by gcongr
        _ = p / 4 * √c0 * u ^ 9 := by ring
        _ ≤ p / 4 * √c0 * u ^ 16 := by gcongr <;> norm_num
        _ = _ := by ring
    calc K0 * G = K0 * κ + K0 * (1 + G6) := by rw [hGdef]; ring
      _ ≤ p / 2 * (√c0 * u ^ 16) := by linarith
      _ ≤ _ := by gcongr
  have hmain := tail_from_margin hp0 hp1 hΦ hu16' ht (abs_nonneg Δ) hG1 hσ hK0.le hpL hCs1 hσup hG2
    hB hF (q := min 1 ((1 + t) / √n)) (by rw [hu16])
  -- passage back to the block bound
  have hE : MeasurableSet {h | c' h ≠ cfun P h} :=
    (measurableSet_eq_fun hc.meas (measurable_cfun P)).compl
  have hincl : {ω : Fin n → ℝ × ℝ | ∑ i, X i (ω i) ≤ a - ∑ i, cs i} ⊆
      {ω | blockU μH P A lam k x (received x ω) ≤ a} ∪
        ⋃ i, {ω | (ω i).1 ∈ {h | c' h ≠ cfun P h}} := by
    intro ω hω
    by_cases hbad : ∃ i, c' (ω i).1 ≠ cfun P (ω i).1
    · exact Or.inr (mem_iUnion.2 hbad)
    · push Not at hbad
      refine Or.inl ?_
      show blockU μH P A lam k x (received x ω) ≤ a
      have h1 : blockU μH P A lam k x (received x ω) = ∑ i, (X i (ω i) + cs i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hXdef, hcsdef]
        split_ifs with h
        · have h2 : idens P (cfun P) (x i) (received x ω i) =
              idens P c' (x i) (receive (x i) (ω i)) := by
            simp only [idens, received, receive, hbad i]
          rw [h2]
          show _ = idens P c' (x i) (receive (x i) (ω i)) - _ + (ψ + ℓ)
          rw [hℓ]
          rfl
        · show cfun P (ω i).1 + _ = c' (ω i).1 + cap
          rw [hbad i]
      rw [h1, Finset.sum_add_distrib]
      have : ∑ i, X i (ω i) ≤ a - ∑ i, cs i := hω
      linarith
  have hunion : (blockLaw μH n).real (⋃ i, {ω : Fin n → ℝ × ℝ | (ω i).1 ∈ {h | c' h ≠ cfun P h}}) ≤
      n * μH.real {h | c' h ≠ cfun P h} := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simp_rw [block_gain (μH := μH) _ hE]
    simp
  have hfin := (measureReal_mono (μ := blockLaw μH n) hincl (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  linarith

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
