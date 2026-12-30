import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Attain

/-! # Monotonicity, KKT divergence transfer, zero-mass criterion, tail-augmented duality -/

open scoped BigOperators ENNReal
open Finset Filter Topology

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel

variable {p : ℝ}

/-! ### Data processing and monotonicity -/

/-- Log-sum inequality for finitely many weighted terms. -/
lemma kt_sum_le (F : Finset ℕ) {U V k : ℕ → ℝ} (hU : ∀ u, 0 ≤ U u) (hV : ∀ u, 0 ≤ V u)
    (hk : ∀ u, 0 ≤ k u) :
    kt (∑ u ∈ F, U u * k u) (∑ u ∈ F, V u * k u) ≤ ∑ u ∈ F, ENNReal.ofReal (k u) * kt (U u) (V u) := by
  by_cases hbad : ∃ u ∈ F, k u ≠ 0 ∧ V u = 0 ∧ U u ≠ 0
  · obtain ⟨u, hu, hku, hVu, hUu⟩ := hbad
    have : ENNReal.ofReal (k u) * kt (U u) (V u) = ⊤ := by
      rw [hVu, kt_eq_top hUu, ENNReal.mul_top]
      simpa using (hk u).lt_of_ne' hku
    calc _ ≤ (⊤ : ℝ≥0∞) := le_top
      _ = ENNReal.ofReal (k u) * kt (U u) (V u) := this.symm
      _ ≤ _ := single_le_sum (f := fun u => ENNReal.ofReal (k u) * kt (U u) (V u))
        (fun _ _ => zero_le) hu
  push_neg at hbad
  have hterm : ∀ u ∈ F, ENNReal.ofReal (k u) * kt (U u) (V u) =
      ENNReal.ofReal (k u * klt (U u) (V u)) ∧ 0 ≤ k u * klt (U u) (V u) := by
    intro u hu
    by_cases hku : k u = 0
    · simp [hku]
    rcases (hV u).eq_or_lt with hv | hv
    · have := hbad u hu hku hv.symm
      rw [this, ← hv]; simp
    · rw [kt_of_pos hv, ENNReal.ofReal_mul (hk u)]
      exact ⟨rfl, mul_nonneg (hk u) (klt_nonneg (hU u) hv)⟩
  rw [sum_congr rfl fun u hu => (hterm u hu).1, ← ENNReal.ofReal_sum_of_nonneg
    fun u hu => (hterm u hu).2]
  have hB : 0 ≤ ∑ u ∈ F, V u * k u := sum_nonneg fun u _ => mul_nonneg (hV u) (hk u)
  have hA : 0 ≤ ∑ u ∈ F, U u * k u := sum_nonneg fun u _ => mul_nonneg (hU u) (hk u)
  rcases hB.eq_or_lt with hB | hB
  · have hz : ∀ u ∈ F, V u * k u = 0 :=
      (sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (hV u) (hk u)).1 hB.symm
    have : ∑ u ∈ F, U u * k u = 0 := sum_eq_zero fun u hu => by
      by_cases hku : k u = 0
      · simp [hku]
      · rw [hbad u hu hku ((mul_eq_zero.1 (hz u hu)).resolve_right hku), zero_mul]
    rw [this, ← hB]; simp
  · rw [kt_of_pos hB]
    apply ENNReal.ofReal_le_ofReal
    rcases hA.eq_or_lt with hA | hA
    · rw [← hA, klt_zero_left]
      refine sum_le_sum fun u hu => ?_
      have h0 := (sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (hU u) (hk u)).1 hA.symm u hu
      rcases mul_eq_zero.1 h0 with h | h
      · rw [h, klt_zero_left]; linarith
      · simp [h]
    · set A := ∑ u ∈ F, U u * k u
      set B := ∑ u ∈ F, V u * k u
      have hab : 0 < A / B := by positivity
      have h1 : klt A B = ∑ u ∈ F, k u * (U u * Real.log (A / B) - A / B * V u + V u) := by
        have : ∑ u ∈ F, k u * (U u * Real.log (A / B) - A / B * V u + V u) =
            A * Real.log (A / B) - A / B * B + B := by
          simp only [A, B]
          rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun u _ => by ring
        rw [this, div_mul_cancel₀ _ hB.ne']; rfl
      rw [h1]
      refine sum_le_sum fun u hu => ?_
      by_cases hku : k u = 0
      · simp [hku]
      rcases (hV u).eq_or_lt with hv | hv
      · rw [hbad u hu hku hv.symm, ← hv]; simp
      · exact mul_le_mul_of_nonneg_left (klt_tangent (hU u) hv hab) (hk u)

/-- Data processing through a lower-triangular stochastic kernel. -/
lemma D_dpi {U V U' V' : ℕ → ℝ} {k : ℕ → ℕ → ℝ} (hU : ∀ u, 0 ≤ U u) (hV : ∀ u, 0 ≤ V u)
    (hk : ∀ u s, 0 ≤ k u s) (hk1 : ∀ u, HasSum (k u) 1)
    (hU' : ∀ s, U' s = ∑ u ∈ range (s + 1), U u * k u s)
    (hV' : ∀ s, V' s = ∑ u ∈ range (s + 1), V u * k u s) : D U' V' ≤ D U V := by
  calc D U' V' ≤ ∑' s, ∑' u, ENNReal.ofReal (k u s) * kt (U u) (V u) := by
        refine ENNReal.tsum_le_tsum fun s => ?_
        rw [hU' s, hV' s]
        exact (kt_sum_le _ hU hV fun u => hk u s).trans (ENNReal.sum_le_tsum _)
    _ = ∑' u, ∑' s, ENNReal.ofReal (k u s) * kt (U u) (V u) := ENNReal.tsum_comm
    _ = D U V := by
        refine tsum_congr fun u => ?_
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (hk u) (hk1 u).summable,
          (hk1 u).tsum_eq]
        simp

/-- **Monotonicity of mutual information in the duplication probability.** -/
theorem info_antitone {p₁ p₂ : ℝ} (h0 : 0 < p₁) (h12 : p₁ ≤ p₂) (h1 : p₂ < 1) (P : PosIntDist) :
    info p₂ P ≤ info p₁ P := by
  rcases h12.eq_or_lt with rfl | h12
  · exact le_rfl
  have hq1 : 0 < 1 - p₁ := by linarith
  set p' := 1 - (1 - p₂) / (1 - p₁) with hp'
  have a0 : 0 < p' := by
    rw [hp', sub_pos, div_lt_one hq1]; linarith
  have a1 : p' < 1 := by
    have : 0 < (1 - p₂) / (1 - p₁) := div_pos (by linarith) hq1
    linarith
  have hp2 : 1 - (1 - p₁) * (1 - p') = p₂ := by rw [hp']; field_simp; ring
  have hW : ∀ r s, W p₂ r s = ∑ u ∈ range (s + 1), W p₁ r u * W p' u s := by
    intro r s
    have := DuplicationYuleSemigroup.dupRunTrans_comp p₁ p' r s
    rw [hp2] at this; exact this.symm
  have hO : ∀ s, out p₂ P s = ∑ u ∈ range (s + 1), out p₁ P u * W p' u s := by
    intro s
    unfold out
    simp_rw [hW, sum_mul, mul_sum]
    rw [sum_sigma', sum_sigma']
    have : ∀ r ∈ range (s + 1), ∑ u ∈ range (s + 1), P.pmf r * (W p₁ r u * W p' u s) =
        ∑ u ∈ range (s + 1), P.pmf r * (W p₁ r u * W p' u s) := fun _ _ => rfl
    rw [← sum_sigma' (range (s + 1)) (fun _ => range (s + 1))
      (fun r u => P.pmf r * (W p₁ r u * W p' u s)), sum_comm,
      ← sum_sigma' (range (s + 1)) (fun u => range (u + 1))
      (fun u r => P.pmf r * W p₁ r u * W p' u s)]
    refine sum_congr rfl fun u hu => ?_
    have hsub : range (u + 1) ⊆ range (s + 1) := by
      intro x; simp only [mem_range] at *; omega
    rw [← sum_subset hsub fun r _ hr => by rw [W_zero (by simpa using hr)]; ring]
    exact sum_congr rfl fun r _ => by ring
  unfold info
  refine ENNReal.tsum_le_tsum fun r => mul_le_mul_right ?_ _
  exact D_dpi (W_nonneg h0 (h12.trans h1) r) (out_nonneg h0 (h12.trans h1) P)
    (W_nonneg a0 a1) (W_hasSum a0 a1) (hW r) hO

theorem rate_antitone {κ p₁ p₂ : ℝ} (h0 : 0 < p₁) (h12 : p₁ ≤ p₂) (h1 : p₂ < 1)
    (P : PosIntDist) : rate κ p₂ P ≤ rate κ p₁ P := by
  unfold rate
  have := ENNReal.toReal_mono (info_ne_top h0 (h12.trans_lt h1) P) (info_antitone h0 h12 h1 P)
  have := mean_pos P
  gcongr

theorem cap_antitone {κ p₁ p₂ : ℝ} (h0 : 0 < p₁) (h12 : p₁ ≤ p₂) (h1 : p₂ < 1) :
    cap κ p₂ ≤ cap κ p₁ :=
  csSup_le ⟨_, pm 0, rfl⟩ (by
    rintro _ ⟨P, rfl⟩
    exact (rate_antitone h0 h12 h1 P).trans (rate_le_cap h0 (h12.trans_lt h1) κ P))

/-! ### KKT divergence transfer -/

/-- **Divergence transfer**: `D(f‖Q) ≤ D(f‖V) + 2 √(M δ)` when `f ≤ M V` and `D(V‖Q) ≤ δ`. -/
theorem divergence_transfer {f V Q : ℕ → ℝ} {M δ : ℝ} (hf : ∀ s, 0 ≤ f s) (hf1 : HasSum f 1)
    (hV : ∀ s, 0 < V s) (hV1 : HasSum V 1) (hQ : ∀ s, 0 ≤ Q s) (hQ1 : HasSum Q 1)
    (hM : 1 ≤ M) (hdom : ∀ s, f s ≤ M * V s) (hδ : 0 ≤ δ) (hD : D V Q ≤ ENNReal.ofReal δ)
    (hMδ : M * δ ≤ 1) : D f Q ≤ D f V + ENNReal.ofReal (2 * √(M * δ)) := by
  have hM0 : 0 < M := by linarith
  have hDfin : D V Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
  have hQpos : ∀ s, 0 < Q s := fun s => D_ne_top_pos hQ hDfin (hV s).ne'
  set d := (D V Q).toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdδ : d ≤ δ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
    rwa [ENNReal.toReal_ofReal hδ] at this
  rcases hd0.eq_or_lt with hz | hdpos
  · have : D V Q = 0 := (ENNReal.toReal_eq_zero_iff _).1 hz.symm |>.resolve_right hDfin
    rw [eq_of_D_eq_zero (fun s => (hV s).le) hQ this]; exact le_self_add
  -- finiteness of `D f V`
  have hfV : D f V ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (D_le_of_dom (a := M⁻¹) (by positivity) hf hf1 (fun s => (hV s).le) hV1 fun s => by
      rw [inv_mul_le_iff₀ hM0]; exact hdom s)
  have toSum : ∀ {A B : ℕ → ℝ}, (∀ s, 0 ≤ A s) → (∀ s, 0 < B s) → D A B ≠ ⊤ →
      HasSum (fun s => klt (A s) (B s)) (D A B).toReal := by
    intro A B hA hB hAB
    have e : D A B = ∑' s, ENNReal.ofReal (klt (A s) (B s)) :=
      tsum_congr fun s => kt_of_pos (hB s)
    have hs : Summable fun s => klt (A s) (B s) := by
      have := ENNReal.summable_toReal (e ▸ hAB)
      exact this.congr fun s => ENNReal.toReal_ofReal (klt_nonneg (hA s) (hB s))
    rw [e, ← ENNReal.ofReal_tsum_of_nonneg (fun s => klt_nonneg (hA s) (hB s)) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun s => klt_nonneg (hA s) (hB s))]
    exact hs.hasSum
  have s1 := toSum hf hV hfV
  have s2 := toSum (fun s => (hV s).le) hQpos hDfin
  set F := (D f V).toReal
  set ε := √(M * d) with hε
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hεsq : ε * ε = M * d := Real.mul_self_sqrt (by positivity)
  have hε1 : ε ≤ 1 := by
    rw [hε, Real.sqrt_le_one]; nlinarith
  set l := ε / M with hl
  have hl0 : 0 < l := by positivity
  set θ := 1 - ε with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have pt : ∀ s, klt (f s) (Q s) ≤ klt (f s) (V s) + M * klt (V s) (Q s) + f s + Q s - V s -
      (2 * θ * (f s - l / 2 * M * f s - klt (V s) (Q s) / (2 * l)) - θ ^ 2 * f s) := by
    intro s
    have v := hV s
    have w := hQpos s
    have hfs := hf s
    set x := Q s / V s with hx
    have hx0 : 0 < x := by positivity
    have hQx : Q s = V s * x := by rw [hx]; field_simp
    set y := √x with hy
    have hy0 : 0 < y := Real.sqrt_pos.2 hx0
    have hxy : x = y * y := (Real.mul_self_sqrt hx0.le).symm
    have hlogx : Real.log (Q s / V s) ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
    have hlogy : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
    have hly : Real.log x = 2 * Real.log y := by
      rw [hxy, Real.log_mul hy0.ne' hy0.ne']; ring
    have e1 : klt (V s) (Q s) = V s * (-Real.log x - 1 + x) := by
      unfold klt
      rw [show V s / Q s = x⁻¹ by rw [hx, inv_div], Real.log_inv, hQx]; ring
    -- Hellinger term
    have e2 : V s * (1 - y) ^ 2 ≤ klt (V s) (Q s) := by
      rw [e1]; apply mul_le_mul_of_nonneg_left _ v.le
      rw [hly]; nlinarith
    -- first pointwise bound
    have e3 : klt (f s) (Q s) + f s * x ≤
        klt (f s) (V s) + M * klt (V s) (Q s) + f s + Q s - V s := by
      have e4 : klt (f s) (Q s) = klt (f s) (V s) - f s * Real.log x + Q s - V s := by
        unfold klt
        rcases hfs.eq_or_lt with h | h
        · rw [← h]; simp
        · rw [hx, Real.log_div h.ne' w.ne', Real.log_div h.ne' v.ne', Real.log_div w.ne' v.ne']
          ring
      rw [e4, e1]
      have := mul_le_mul_of_nonneg_left hlogx (sub_nonneg.2 (hdom s))
      nlinarith
    -- second pointwise bound
    have e5 : f s - l / 2 * M * f s - klt (V s) (Q s) / (2 * l) ≤ f s * y := by
      have h6 : f s * (1 - y) ≤ l / 2 * (M * f s) + V s * (1 - y) ^ 2 / (2 * l) := by
        have h7 : f s ^ 2 ≤ M * f s * V s := by nlinarith [mul_le_mul_of_nonneg_left (hdom s) hfs]
        have h8 : 0 ≤ (l * f s - V s * (1 - y)) ^ 2 := sq_nonneg _
        have h9 : V s * (2 * l * (f s * (1 - y))) ≤
            V s * (l ^ 2 * (M * f s) + V s * (1 - y) ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg l)]
        have h10 := le_of_mul_le_mul_left h9 v
        have h11 : l / 2 * (M * f s) + V s * (1 - y) ^ 2 / (2 * l) =
            (l ^ 2 * (M * f s) + V s * (1 - y) ^ 2) / (2 * l) := by field_simp
        rw [h11, le_div_iff₀ (by positivity)]
        linarith
      have h12 : V s * (1 - y) ^ 2 / (2 * l) ≤ klt (V s) (Q s) / (2 * l) := by gcongr
      nlinarith
    have e6 : 2 * θ * (f s * y) - θ ^ 2 * f s ≤ f s * x := by
      rw [hxy]; nlinarith [mul_nonneg hfs (sq_nonneg (y - θ))]
    have e7 := mul_le_mul_of_nonneg_left e5 (by positivity : 0 ≤ 2 * θ)
    linarith
  have hs : HasSum (fun s => klt (f s) (V s) + M * klt (V s) (Q s) + f s + Q s - V s -
      (2 * θ * (f s - l / 2 * M * f s - klt (V s) (Q s) / (2 * l)) - θ ^ 2 * f s))
      (F + M * d + 1 + 1 - 1 - (2 * θ * (1 - l / 2 * M * 1 - d / (2 * l)) - θ ^ 2 * 1)) :=
    ((((s1.add (s2.mul_left M)).add hf1).add hQ1).sub hV1).sub
      ((((hf1.sub (hf1.mul_left (l / 2 * M))).sub (s2.div_const (2 * l))).mul_left (2 * θ)).sub
        (hf1.mul_left (θ ^ 2)))
  have hval : F + M * d + 1 + 1 - 1 - (2 * θ * (1 - l / 2 * M * 1 - d / (2 * l)) - θ ^ 2 * 1) =
      F + 2 * ε := by
    have e1 : l * M = ε := by rw [hl]; field_simp
    have e2 : d / (2 * l) = ε / 2 := by
      rw [hl, div_eq_div_iff (by positivity) (by norm_num)]
      field_simp; linarith
    rw [e2, show l / 2 * M * 1 = ε / 2 by linarith, ← hεsq, hθ]; ring
  rw [hval] at hs
  have hnn : ∀ s, 0 ≤ klt (f s) (Q s) := fun s => klt_nonneg (hf s) (hQpos s)
  calc D f Q = ∑' s, ENNReal.ofReal (klt (f s) (Q s)) := tsum_congr fun s => kt_of_pos (hQpos s)
    _ ≤ ∑' s, ENNReal.ofReal _ := ENNReal.tsum_le_tsum fun s => ENNReal.ofReal_le_ofReal (pt s)
    _ = ENNReal.ofReal (F + 2 * ε) := by
        rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun s => (hnn s).trans (pt s)) hs.summable]
    _ = D f V + ENNReal.ofReal (2 * ε) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hfV]
    _ ≤ _ := by
        have : ε ≤ √(M * δ) := by
          rw [hε]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdδ hM0.le)
        gcongr

/-- Capacity deficit controls the output divergence to the optimal output. -/
theorem deficit_div (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} {P : PosIntDist} (h : IsOpt κ p P)
    (P' : PosIntDist) : D (out p P') (out p P) ≤
      ENNReal.ofReal (meanRunLen P' * (cap κ p - rate κ p P')) := by
  have g := golden h0 h1 P' (out_nonneg h0 h1 P)
  have l := avgD_le P' (kap_le h0 h1 κ) (kkt_le h0 h1 h)
  rw [g] at l
  have hfin : D (out p P') (out p P) ≠ ⊤ := by
    intro ht; rw [ht, add_top] at l; exact absurd l (by simp)
  have hn : 0 ≤ cap κ p * meanRunLen P' - κ := by
    have := info_le_cap h0 h1 κ P'
    linarith [ENNReal.toReal_nonneg (a := info p P')]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top l
  rw [ENNReal.toReal_add (info_ne_top h0 h1 P') hfin, ENNReal.toReal_ofReal hn] at this
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  have e : meanRunLen P' * rate κ p P' = (info p P').toReal + κ := by
    unfold rate; field_simp [(mean_pos P').ne']
  linarith

/-- **Interval zero-mass criterion.** -/
theorem zero_mass_criterion {a b Ua Lb M Ds : ℝ} (ha : 0 < a) (hb : b < 1) (r₀ : ℕ)
    {P₀ : PosIntDist} (hP₀ : 0 < P₀.pmf 0) (hUa : cap 0 a ≤ Ua) (hLb : Lb ≤ rate 0 b P₀)
    (hM1 : 1 ≤ M)
    (hM : ∀ p ∈ Set.Icc a b, ∀ s, r₀ ≤ s → W p r₀ s / out p P₀ s ≤ M)
    (hDs0 : 0 ≤ Ds)
    (hDs : ∀ p ∈ Set.Icc a b, D (W p r₀) (out p P₀) ≤ ENNReal.ofReal Ds)
    (hMδ : M * (meanRunLen P₀ * (Ua - Lb)) ≤ 1)
    (htest : Ds + 2 * √(M * (meanRunLen P₀ * (Ua - Lb))) < ((r₀ + 1 : ℕ) : ℝ) * Lb) :
    ∀ p ∈ Set.Icc a b, ∀ P, IsOpt 0 p P → P.pmf r₀ = 0 := by
  intro p hp P hopt
  have h0 : 0 < p := ha.trans_le hp.1
  have h1 : p < 1 := hp.2.trans_lt hb
  by_contra hne
  have hcp : Lb ≤ cap 0 p := hLb.trans ((rate_le_cap (h0.trans_le hp.2) hb 0 P₀).trans
    (cap_antitone h0 hp.2 hb))
  have hcp' : cap 0 p ≤ Ua := (cap_antitone ha hp.1 h1).trans hUa
  have hr : Lb ≤ rate 0 p P₀ := hLb.trans (rate_antitone h0 hp.2 hb P₀)
  have hm := mean_pos P₀
  have hV : ∀ s, 0 < out p P₀ s := fun s =>
    lt_of_lt_of_le (mul_pos hP₀ (W_pos h0 h1 (Nat.zero_le s))) (le_out h0 h1 P₀ 0 s)
  have hδ : 0 ≤ meanRunLen P₀ * (Ua - Lb) := mul_nonneg hm.le (by linarith)
  have hd : D (out p P₀) (out p P) ≤ ENNReal.ofReal (meanRunLen P₀ * (Ua - Lb)) :=
    (deficit_div h0 h1 hopt P₀).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (by linarith) hm.le))
  have t := divergence_transfer (W_nonneg h0 h1 r₀) (W_hasSum h0 h1 r₀) hV
    (out_hasSum_one h0 h1 P₀) (out_nonneg h0 h1 P) (out_hasSum_one h0 h1 P) hM1 (fun s => by
      by_cases hs : r₀ ≤ s
      · exact (div_le_iff₀ (hV s)).1 (hM p hp s hs)
      · rw [W_zero (by omega)]; exact mul_nonneg (by linarith) (hV s).le) hδ hd hMδ
  have t2 := t.trans (add_le_add_left (hDs p hp) _)
  rw [kkt_eq h0 h1 hopt hne, ← ENNReal.ofReal_add hDs0 (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at t2
  have : ((r₀ + 1 : ℕ) : ℝ) * Lb ≤ cap 0 p * ((r₀ + 1 : ℕ) : ℝ) - 0 := by
    have : (0 : ℝ) < ((r₀ + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  linarith

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
