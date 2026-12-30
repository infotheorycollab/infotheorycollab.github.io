import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.VPprops

/-!
# Poisson-window achievability for randomized response (Theorem 5(2), upper bound)
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

lemma tsum_binP {n : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {f : ℕ → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑' y, ENNReal.ofReal (binP n q y * f y) = ENNReal.ofReal (binE n q f) := by
  rw [tsum_eq_sum (s := Finset.range (n + 1)), binE, ENNReal.ofReal_sum_of_nonneg]
  · exact fun y _ => mul_nonneg (binP_nonneg h0 h1 y) (hf y)
  · intro y hy
    have hlt : n < y := by simpa [Nat.lt_succ_iff] using hy
    rw [binP_zero _ hlt, zero_mul, ENNReal.ofReal_zero]

lemma phi_box_le {h v ζ B : ℝ} (hh : 0 ≤ h) (hhB : h ≤ B) (hζ : 0 < ζ) (hv : ζ ≤ v) (hvB : v ≤ B) :
    phi h v ≤ B ^ 2 / ζ := by
  have hv0 := hζ.trans_le hv
  refine (phi_le_quad hh hv0).trans (div_le_div₀ (sq_nonneg _) ?_ hζ hv)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2

lemma continuous_phi_left {v : ℝ} (hv : 0 < v) : ContinuousOn (fun h => phi h v) (Ici 0) := by
  have : EqOn (fun h => phi h v) (fun h => h * Real.log h - h * Real.log v - h + v) (Ici 0) :=
    fun h hh => phi_eq_log hh hv
  refine ContinuousOn.congr ?_ this
  exact (((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).sub continuous_id).add continuous_const).continuousOn

/-- **Uniform Poisson approximation** of bounded-action binomial risks. -/
theorem unif_poisson {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {b d : ℕ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hb0 : ∀ j, 0 ≤ b j) (hd0 : ∀ᶠ j in atTop, 0 ≤ d j)
    (hb : Tendsto (fun j => (m j : ℝ) * b j) atTop (𝓝 l)) (hd : Tendsto d atTop (𝓝 1)) {ζ B : ℝ} (hζ : 0 < ζ)
    {g : ℕ → ℝ} (hg : ∀ c, ζ ≤ g c ∧ g c ≤ B) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ h, 0 ≤ h → h ≤ B → ∫⁻ y, ENNReal.ofReal (phi h (g y)) ∂(poi (l + h)) ≤ ENNReal.ofReal C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ p, 0 ≤ p → p ≤ 1 → b j + d j * p ≤ 1 → (m j : ℝ) * p ≤ B →
      binE (m j) (b j + d j * p) (fun c => phi (m j * p) (g c)) ≤ C + η := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (hcon.and_eventually hd0)
  have hbad' : ∀ i, ∃ p, 0 ≤ p ∧ b (σ i) + d (σ i) * p ≤ 1 ∧ (m (σ i) : ℝ) * p ≤ B ∧
      C + η < binE (m (σ i)) (b (σ i) + d (σ i) * p) (fun c => phi (m (σ i) * p) (g c)) := by
    intro i
    have h1 := (hbad i).1
    push Not at h1
    obtain ⟨p, h2, -, h3, h4, h5⟩ := h1
    exact ⟨p, h2, h3, h4, h5⟩
  choose p hp0 hq1 hpB hlt using hbad'
  have hgpos : ∀ c, 0 < g c := fun c => hζ.trans_le (hg c).1
  let H : ℕ → ℝ := fun i => m (σ i) * p i
  have hH0 : ∀ i, 0 ≤ H i := fun i => mul_nonneg (Nat.cast_nonneg _) (hp0 i)
  obtain ⟨x, hx, ψ, hψ, hψx⟩ := isCompact_Icc.tendsto_subseq (fun i => (⟨hH0 i, hpB i⟩ : H i ∈ Icc 0 B))
  let s : ℕ → ℕ := fun i => σ (ψ i)
  have hs : Tendsto s atTop atTop := hσ.tendsto_atTop.comp hψ.tendsto_atTop
  let q : ℕ → ℝ := fun i => b (s i) + d (s i) * p (ψ i)
  have hq0 : ∀ i, 0 ≤ q i := fun i => add_nonneg (hb0 _) (mul_nonneg (hbad (ψ i)).2 (hp0 _))
  have hq1' : ∀ i, q i ≤ 1 := fun i => hq1 (ψ i)
  have hrate : Tendsto (fun i => (m (s i) : ℝ) * q i) atTop (𝓝 (l + x)) := by
    have h1 := (hb.comp hs).add ((hd.comp hs).mul hψx)
    rw [one_mul] at h1
    refine h1.congr fun i => ?_
    simp only [Function.comp, q, H, s]; ring
  set D : ℝ := B ^ 2 / ζ with hD
  have hDb : ∀ h, 0 ≤ h → h ≤ B → ∀ y, 0 ≤ D - phi h (g y) := fun h h0 h1 y =>
    sub_nonneg.mpr (phi_box_le h0 h1 hζ (hg y).1 (hg y).2)
  have hlx : 0 ≤ l + x := add_nonneg hl hx.1
  -- Fatou for the complement
  have hF : ∑' y, ENNReal.ofReal (poiP (l + x) y * (D - phi x (g y))) ≤
      liminf (fun i => ∑' y, ENNReal.ofReal (binP (m (s i)) (q i) y * (D - phi (H (ψ i)) (g y)))) atTop := by
    refine le_trans (ENNReal.tsum_le_tsum fun y => ?_) (tsum_liminf_le _)
    have h1 := binP_tendsto (hm.comp hs) hrate y
    have h2 : Tendsto (fun i => phi (H (ψ i)) (g y)) atTop (𝓝 (phi x (g y))) := by
      have := (continuous_phi_left (hgpos y)) x hx.1
      exact this.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hψx, Eventually.of_forall fun i => hH0 _⟩)
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (h1.mul (h2.const_sub D))).liminf_eq.ge
  have hbin : ∀ i, ∑' y, ENNReal.ofReal (binP (m (s i)) (q i) y * (D - phi (H (ψ i)) (g y))) ≤ ENNReal.ofReal (D - C - η) := by
    intro i
    rw [tsum_binP (hq0 i) (hq1' i) fun y => hDb _ (hH0 _) (hpB _) y]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : binE (m (s i)) (q i) (fun y => D - phi (H (ψ i)) (g y)) = D - binE (m (s i)) (q i) (fun y => phi (H (ψ i)) (g y)) := by
      have := binE_add (m (s i)) (q i) (fun _ => D) (fun y => -1 * phi (H (ψ i)) (g y))
      rw [binE_const_mul, binE_one] at this
      have e : (fun y => D - phi (H (ψ i)) (g y)) = fun y => D + -1 * phi (H (ψ i)) (g y) := by funext y; ring
      rw [e, this]; ring
    rw [h1]
    have := hlt (ψ i)
    show D - binE (m (s i)) (q i) (fun y => phi (H (ψ i)) (g y)) ≤ _
    simp only [s, q, H] at *
    linarith
  have hnn : 0 ≤ D - C - η := by
    by_contra hneg
    push Not at hneg
    have h1 := hbin 0
    rw [ENNReal.ofReal_of_nonpos hneg.le, tsum_binP (hq0 0) (hq1' 0) fun y => hDb _ (hH0 _) (hpB _) y] at h1
    have h3 : binE (m (s 0)) (q 0) (fun y => phi (H (ψ 0)) (g y)) ≤ D := by
      calc _ ≤ binE (m (s 0)) (q 0) (fun _ => D) := binE_mono (hq0 0) (hq1' 0) fun y => phi_box_le (hH0 _) (hpB _) hζ (hg y).1 (hg y).2
        _ = D := binE_one _ _ _
    have h4 := hlt (ψ 0)
    simp only [s, q, H] at h3
    linarith
  have h1 : ∑' y, ENNReal.ofReal (poiP (l + x) y * (D - phi x (g y))) ≤ ENNReal.ofReal (D - C - η) :=
    hF.trans (liminf_le_of_le (by isBoundedDefault) fun c hc => by
      obtain ⟨i, hi⟩ := hc.exists; exact hi.trans (hbin i))
  have h2 : ∑' y, ENNReal.ofReal (phi x (g y) * poiP (l + x) y) ≤ ENNReal.ofReal C := by
    rw [← lintegral_poi hlx fun y => phi_nonneg hx.1 (hgpos y)]; exact hC x hx.1 hx.2
  have h3 : ENNReal.ofReal D ≤ ENNReal.ofReal (D - C - η) + ENNReal.ofReal C := by
    refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
    rw [← ENNReal.tsum_add]
    have h4 : ∀ y, ENNReal.ofReal (poiP (l + x) y * (D - phi x (g y))) + ENNReal.ofReal (phi x (g y) * poiP (l + x) y) =
        ENNReal.ofReal D * ENNReal.ofReal (poiP (l + x) y) := by
      intro y
      have hp := poiP_nonneg hlx y
      rw [← ENNReal.ofReal_add (mul_nonneg hp (hDb x hx.1 hx.2 y)) (mul_nonneg (phi_nonneg hx.1 (hgpos y)) hp),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp only [h4]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (poiP_nonneg hlx) (hasSum_poiP hlx).summable,
      (hasSum_poiP hlx).tsum_eq, ENNReal.ofReal_one, mul_one]
  rw [← ENNReal.ofReal_add hnn hC0, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h3
  linarith

/-- Clipped near-optimal Poisson rule. -/
lemma exists_poisson_rule {l : ℝ} (hl : 0 ≤ l) {ζ B : ℝ} (hζ : 0 < ζ) (hζB : ζ ≤ B) :
    ∃ g : ℕ → ℝ, (∀ c, ζ ≤ g c ∧ g c ≤ B) ∧ ∀ h, 0 ≤ h → h ≤ B →
      ∫⁻ y, ENNReal.ofReal (phi h (g y)) ∂(poi (l + h)) ≤ ENNReal.ofReal ((VP l).toReal + 2 * ζ) := by
  have h1 : VP l < VP l + ENNReal.ofReal ζ := ENNReal.lt_add_right (VP_ne_top hl) (ENNReal.ofReal_pos.mpr hζ).ne'
  unfold VP mmx at h1
  obtain ⟨v, hv⟩ := iInf_lt_iff.mp h1
  refine ⟨fun c => (v.clip ζ B hζ (hζ.trans_le hζB)).1 c (), fun c => ⟨?_, min_le_right _ _⟩, fun h h0 hB => ?_⟩
  · exact le_min (le_max_right _ _) hζB
  · have h2 := mRisk_clip_le (P := poi (l + h)) (h := fun _ : Unit => h) (fun _ => h0) (fun _ => hB) hζ hζB v
    have h3 : mRisk (poi (l + h)) (fun _ : Unit => h) v.1 ≤ VP l + ENNReal.ofReal ζ :=
      (le_iSup (fun θ : Set.Ici (0:ℝ) => mRisk (poi (l + θ)) (fun _ : Unit => (θ:ℝ)) v.1) ⟨h, h0⟩).trans hv.le
    have h4 : ∫⁻ y, ENNReal.ofReal (phi h ((v.clip ζ B hζ (hζ.trans_le hζB)).1 y ())) ∂(poi (l + h)) =
        mRisk (poi (l + h)) (fun _ : Unit => h) (v.clip ζ B hζ (hζ.trans_le hζB)).1 := by
      unfold mRisk; exact lintegral_congr fun y => by simp [loss]
    rw [h4]
    refine h2.trans ((add_le_add h3 le_rfl).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_toReal (VP_ne_top hl), ← ENNReal.ofReal_add ENNReal.toReal_nonneg hζ.le,
      ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg hζ.le) (by positivity),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1; simp; ring

/-! ### Scaling limits of the randomized-response parameters -/

lemma rrb_nonneg {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) : 0 ≤ rrb k ε := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have := Real.exp_pos ε
  exact one_div_nonneg.mpr (by linarith)

lemma rr_sum {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) : 1 - rrd k ε = k * rrb k ε := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have := Real.exp_pos ε
  have h : Real.exp ε + k - 1 ≠ 0 := by linarith
  unfold rrd rrb; field_simp; ring

lemma rrb_tendsto (k : ℕ) {ε : ℕ → ℝ} (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop) :
    Tendsto (fun j => rrb k (ε j)) atTop (𝓝 0) := by
  unfold rrb
  have := tendsto_atTop_add_const_right _ ((k:ℝ) - 1) hE
  refine (this.const_div_atTop 1).congr fun j => ?_
  rw [add_sub_assoc]

lemma rrd_tendsto {k : ℕ} (hk : 1 ≤ k) {ε : ℕ → ℝ} (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop) :
    Tendsto (fun j => rrd k (ε j)) atTop (𝓝 1) := by
  have h1 := ((rrb_tendsto k hE).const_mul (k:ℝ)).const_sub 1
  rw [mul_zero, sub_zero] at h1
  refine h1.congr fun j => ?_
  rw [← rr_sum hk]; ring

lemma nrrb_tendsto (k : ℕ) {ε : ℕ → ℝ} (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop) {M : ℕ → ℕ} {l : ℝ}
    (hl : Tendsto (fun j => (M j : ℝ) / Real.exp (ε j)) atTop (𝓝 l)) :
    Tendsto (fun j => (M j : ℝ) * rrb k (ε j)) atTop (𝓝 l) := by
  have h1 := hl.mul (tendsto_Eratio hE ((k:ℝ) - 1))
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [hE.eventually_gt_atTop (1 - (k:ℝ))] with j hj
  have h2 := (Real.exp_pos (ε j)).ne'
  have h3 : Real.exp (ε j) + (k - 1) ≠ 0 := by linarith
  have h4 : Real.exp (ε j) + k - 1 ≠ 0 := by linarith
  unfold rrb; field_simp; ring

/-- Main-stage size: `m = K ⌊N/(K+1)⌋`. -/
lemma ratio_tendsto {K : ℕ} (hK : 1 ≤ K) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => ((K * (N j / (K + 1)) : ℕ) : ℝ) / N j) atTop (𝓝 (K / (K + 1))) := by
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have hNr : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have h1 : Tendsto (fun j => (K:ℝ) / (K + 1) - K / N j) atTop (𝓝 (K / (K + 1))) := by
    simpa using (hNr.const_div_atTop (K:ℝ)).const_sub ((K:ℝ) / (K + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [hNr.eventually_gt_atTop 0] with j hj
    have h2 : N j < (N j / (K + 1) + 1) * (K + 1) := by
      have := Nat.lt_div_mul_add (a := N j) (b := K + 1) (Nat.succ_pos K); linarith
    have h3 : (N j : ℝ) < ((N j / (K + 1) : ℕ) + 1) * (K + 1) := by exact_mod_cast h2
    push_cast
    rw [div_sub_div _ _ (by positivity) hj.ne', div_le_div_iff₀ (by positivity) hj]
    nlinarith [mul_pos hj hKr, mul_pos (mul_pos hj hj) hKr]
  · filter_upwards [hNr.eventually_gt_atTop 0] with j hj
    have h2 : (N j / (K + 1)) * (K + 1) ≤ N j := Nat.div_mul_le_self _ _
    have h3 : ((N j / (K + 1) : ℕ) : ℝ) * (K + 1) ≤ N j := by exact_mod_cast h2
    push_cast
    rw [div_le_div_iff₀ hj (by positivity)]
    nlinarith

/-- One fixed pilot fraction, clipping level and threshold. -/
theorem rr_upper_step {k : ℕ} (hk : 1 ≤ k) {N : ℕ → ℕ} {ε : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop) {lam : ℝ} (hl : 0 ≤ lam)
    (hlam : Tendsto (fun j => (N j : ℝ) / Real.exp (ε j)) atTop (𝓝 lam)) {K : ℕ} (hK : 1 ≤ K) {ζ : ℝ} (hζ : 0 < ζ)
    (hζ1 : ζ ≤ 1) {T : ℝ} (hT : 4 ≤ T) :
    limsup (fun j => (N j : ℝ≥0∞) * rrRisk k (ε j) (N j)) atTop ≤
      ENNReal.ofReal (((K:ℝ) + 1) / K * (((k:ℝ) - 1) * ((VP lam).toReal + 3 * ζ) + k * (C2 K (k * lam + 1) ζ / Real.sqrt T))) := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have hNr : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  let t : ℕ → ℕ := fun j => N j / (K + 1)
  let m : ℕ → ℕ := fun j => K * t j
  have ht : Tendsto t atTop atTop := (Nat.tendsto_div_const_atTop (Nat.succ_ne_zero K)).comp hN
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (by omega)) ht
  have hmr : Tendsto (fun j => (m j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hrat : Tendsto (fun j => (m j : ℝ) / N j) atTop (𝓝 (K / (K + 1))) := ratio_tendsto hK hN
  set l : ℝ := K / (K + 1) * lam with hldef
  have hfr1 : (K:ℝ) / (K + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hl0 : 0 ≤ l := by positivity
  have hll : l ≤ lam := mul_le_of_le_one_left hl hfr1
  have hml : Tendsto (fun j => (m j : ℝ) / Real.exp (ε j)) atTop (𝓝 l) := by
    refine (hrat.mul hlam).congr' ?_
    filter_upwards [hNr.eventually_gt_atTop 0] with j hj
    have := (Real.exp_pos (ε j)).ne'
    field_simp
  have hmb := nrrb_tendsto k hE hml
  have hd := rrd_tendsto hk hE
  set Lam : ℝ := k * lam + 1 with hLam
  have hW : ∀ᶠ j in atTop, Window Lam (rrb k (ε j)) (rrd k (ε j)) (m j) := by
    have h1 : l < Lam := by nlinarith
    have h2 : (k:ℝ) * l < Lam := by nlinarith
    have hE1 : ∀ᶠ j in atTop, 1 ≤ Real.exp (ε j) := hE.eventually_ge_atTop 1
    filter_upwards [hmb.eventually_lt_const h1, (hmb.const_mul (k:ℝ)).eventually_lt_const h2,
      hd.eventually_const_lt (by norm_num : (1/2:ℝ) < 1)] with j h3 h4 h5
    refine ⟨rrb_nonneg hk _, h5.le, ?_, h3.le, ?_⟩
    · have := rr_sum hk (ε j); have := mul_nonneg (by linarith : (0:ℝ) ≤ k) (rrb_nonneg hk (ε j)); linarith
    · rw [rr_sum hk]; linarith
  have hζT : ζ ≤ 2 * T := by linarith
  obtain ⟨g, hg, hgC⟩ := exists_poisson_rule hl0 hζ hζT
  have hV0 : 0 ≤ (VP l).toReal + 2 * ζ := add_nonneg ENNReal.toReal_nonneg (by linarith)
  have hunif := unif_poisson hm hl0 (fun j => rrb_nonneg hk (ε j)) (hd.eventually_const_le (by norm_num : (0:ℝ) < 1)) hmb hd
    hζ hg hV0 hgC hζ
  set V : ℝ := (VP lam).toReal + 3 * ζ with hV
  have hVl : (VP l).toReal ≤ (VP lam).toReal := ENNReal.toReal_mono (VP_ne_top hl) (VP_mono hl0 hll)
  have hVhalf : 1 / 2 ≤ V := by have := half_le_VP_real hl; linarith
  set e : ℝ := C2 K Lam ζ / Real.sqrt T with he
  -- finite-n bound
  have hfin : ∀ᶠ j in atTop, (N j : ℝ≥0∞) * rrRisk k (ε j) (N j) ≤
      ENNReal.ofReal ((N j : ℝ) / m j * (((k:ℝ) - 1) * V + k * T / m j + k * e)) := by
    filter_upwards [hW, hunif, hmr.eventually_gt_atTop (2 * T * k), hNr.eventually_gt_atTop 0] with j h1 h2 h3 h4
    have hm0 : (0:ℝ) < m j := lt_trans (by positivity) h3
    have h5 := rr_two_stage (k := k) (by omega) (ε j) (t j) (m j) hm0
      (pilotRule K (t j) (rrb k (ε j)) (rrd k (ε j)) T g) (fun a c => by
        unfold pilotRule; split_ifs
        · exact hζ.trans_le (hg c).1
        · exact lt_max_of_lt_left one_pos) (B := ((k:ℝ) - 1) * V + k * T / m j + k * e) fun p => by
      have hs : ∀ i, _ := fun i => pilot_scalar (p := p.pmf i) hK h1 hζ hT hg hVhalf (p.nonneg i) (probDist_le_one p i)
        (rr_le_one p i) fun h6 => (h2 (p.pmf i) (p.nonneg i) (probDist_le_one p i) (rr_le_one p i) h6).trans (by linarith)
      exact combine_poisson hk p hm0 (by linarith) hVhalf h3 (fun i => (hs i).1) fun i => (hs i).2
    have h6 : rrRisk k (ε j) (N j) ≤ rrRisk k (ε j) (t j + m j) := by
      refine minimaxRisk_antitone _ ?_
      have : N j / (K + 1) * (K + 1) ≤ N j := Nat.div_mul_le_self _ _
      calc t j + m j = N j / (K + 1) * (K + 1) := by simp only [t, m]; ring
        _ ≤ N j := this
    have h7 : (N j : ℝ≥0∞) = ENNReal.ofReal ((N j : ℝ) / m j) * ENNReal.ofReal (m j) := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hm0.ne', ENNReal.ofReal_natCast]
    rw [h7, mul_assoc, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right ((mul_le_mul_right h6 _).trans h5) _
  have hlim : Tendsto (fun j => (N j : ℝ) / m j * (((k:ℝ) - 1) * V + k * T / m j + k * e)) atTop
      (𝓝 (((K:ℝ) + 1) / K * (((k:ℝ) - 1) * V + 0 + k * e))) := by
    refine Tendsto.mul ?_ (Tendsto.add_const _ (Tendsto.const_add _ (hmr.const_div_atTop _)))
    have := hrat.inv₀ (by positivity)
    rw [inv_div] at this
    exact this.congr fun j => inv_div _ _
  rw [add_zero] at hlim
  exact (limsup_le_limsup hfin).trans ((ENNReal.continuous_ofReal.tendsto _).comp hlim).limsup_eq.le

/-- **Poisson-window upper bound for randomized response.** -/
theorem rr_upper_poisson {k : ℕ} (hk : 1 ≤ k) {N : ℕ → ℕ} {ε : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop) {lam : ℝ} (hl : 0 ≤ lam)
    (hlam : Tendsto (fun j => (N j : ℝ) / Real.exp (ε j)) atTop (𝓝 lam)) :
    limsup (fun j => (N j : ℝ≥0∞) * rrRisk k (ε j) (N j)) atTop ≤ ((k - 1 : ℕ) : ℝ≥0∞) * VP lam := by
  have hstep := fun (K : ℕ) (hK : 1 ≤ K) (ζ : ℝ) (h1 : 0 < ζ) (h2 : ζ ≤ 1) (T : ℝ) (h3 : 4 ≤ T) =>
    rr_upper_step hk hN hE hl hlam hK h1 h2 h3
  set X := limsup (fun j => (N j : ℝ≥0∞) * rrRisk k (ε j) (N j)) atTop
  set v := (VP lam).toReal
  -- `T → ∞`
  have s1 : ∀ (K : ℕ), 1 ≤ K → ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → X ≤ ENNReal.ofReal (((K:ℝ) + 1) / K * (((k:ℝ) - 1) * (v + 3 * ζ))) := by
    intro K hK ζ h1 h2
    have h3 : Tendsto (fun T : ℝ => ((K:ℝ) + 1) / K * (((k:ℝ) - 1) * (v + 3 * ζ) + k * (C2 K (k * lam + 1) ζ / Real.sqrt T))) atTop
        (𝓝 (((K:ℝ) + 1) / K * (((k:ℝ) - 1) * (v + 3 * ζ) + k * 0))) :=
      ((((Real.tendsto_sqrt_atTop.const_div_atTop _).const_mul _).const_add _).const_mul _)
    rw [mul_zero, add_zero] at h3
    refine ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp h3) ?_
    filter_upwards [eventually_ge_atTop 4] with T hT
    exact hstep K hK ζ h1 h2 T hT
  -- `ζ = 1/(n+1)`, `K = n+1`
  have h4 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) * (((k:ℝ) - 1) * (v + 3 * (1 / ((n:ℝ) + 1))))) atTop
      (𝓝 (1 * (((k:ℝ) - 1) * (v + 3 * 0)))) := by
    have e1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine Tendsto.mul ?_ (((e1.const_mul 3).const_add v).const_mul _)
    have e2 := e1.const_add 1
    rw [add_zero] at e2
    refine e2.congr fun n => ?_
    have : ((n:ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
  rw [mul_zero, add_zero, one_mul] at h4
  have h5 : X ≤ ENNReal.ofReal (((k:ℝ) - 1) * v) := by
    refine ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp h4) fun n => ?_
    refine s1 (n + 1) (by omega) (1 / ((n:ℝ) + 1)) (by positivity) ?_
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine h5.trans (le_of_eq ?_)
  have e : ((k:ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by push_cast [Nat.cast_sub hk]; ring
  rw [e, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (VP_ne_top hl)]

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
