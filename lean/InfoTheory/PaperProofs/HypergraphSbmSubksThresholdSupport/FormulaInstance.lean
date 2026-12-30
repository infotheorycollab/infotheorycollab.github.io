import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.DivergingDegree
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.DivergenceRate

/-! A proved instance of the cited mutual-information formula: the bound at overlap parameter
`t = 0`, for every number of communities and every signal strength. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q : ℕ}

/-- Mutual information is at most the mean relative entropy to any fixed output law. -/
theorem chanInfo_le_kl {S B : Type*} [Fintype S] {T : Finset B} {u : S → ℝ} (hu : ∀ s, 0 ≤ u s)
    (hu1 : ∑ s, u s = 1) {W : S → B → ℝ} (hW : ∀ s, ∀ g ∈ T, 0 < W s g)
    (hW1 : ∀ s, ∑ g ∈ T, W s g = 1) {Q : B → ℝ} (hQ : ∀ g ∈ T, 0 < Q g) (hQ1 : ∑ g ∈ T, Q g = 1) :
    chanInfo T u W ≤ ∑ s, u s * ∑ g ∈ T, W s g * Real.log (W s g / Q g) := by
  have hpt : ∀ g ∈ T, Real.negMulLog (∑ s, u s * W s g) - ∑ s, u s * Real.negMulLog (W s g) ≤
      ∑ s, u s * (W s g * Real.log (W s g / Q g)) + (Q g - ∑ s, u s * W s g) := by
    intro g hg
    set m := ∑ s, u s * W s g with hm
    have hm0 : 0 ≤ m := Finset.sum_nonneg fun s _ => mul_nonneg (hu s) (hW s g hg).le
    have h1 : ∑ s, u s * (W s g * Real.log (W s g / Q g)) =
        -(∑ s, u s * Real.negMulLog (W s g)) - m * Real.log (Q g) := by
      rw [hm, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Real.log_div (hW s g hg).ne' (hQ g hg).ne', Real.negMulLog]; ring
    rw [h1]
    have h2 : Real.negMulLog m + m * Real.log (Q g) ≤ Q g - m := by
      rcases hm0.eq_or_lt with h | h
      · rw [← h]; simp [(hQ g hg).le]
      · have h3 := Real.log_le_sub_one_of_pos (div_pos (hQ g hg) h)
        rw [Real.log_div (hQ g hg).ne' h.ne'] at h3
        have h4 := mul_le_mul_of_nonneg_left h3 h.le
        have h5 : m * (Q g / m - 1) = Q g - m := by field_simp
        rw [h5] at h4
        rw [Real.negMulLog]; linarith
    linarith
  unfold chanInfo
  refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hQ1, Finset.sum_comm,
    Finset.sum_comm (s := T) (t := univ) (f := fun g s => u s * W s g)]
  simp only [← Finset.mul_sum, hW1, mul_one, hu1, sub_self, add_zero]

/-- Two vertices share a label with probability `1 / q` under i.i.d. uniform labels. -/
theorem iid_mono_prob (hq : 0 < q) {e : Finset (Fin n)} (he : e ∈ slots n 2) :
    ∑ σ : Fin n → Fin q, (if Monochromatic σ e then iidPrior n q σ else 0) = (q : ℝ)⁻¹ := by
  classical
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hc : e.card = 2 := (Finset.mem_powersetCard.mp he).2
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
  have h1 (σ : Fin n → Fin q) : (if Monochromatic σ {i, j} then iidPrior n q σ else 0) =
      ∑ r : Fin q, ((q : ℝ) ^ n)⁻¹ *
        ∏ v, (if v ∈ ({i, j} : Finset (Fin n)) then (if σ v = r then (1 : ℝ) else 0) else 1) := by
    have h2 (r : Fin q) : ∏ v, (if v ∈ ({i, j} : Finset (Fin n)) then
        (if σ v = r then (1 : ℝ) else 0) else 1) = if σ i = r ∧ σ j = r then 1 else 0 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pair hij]
      by_cases a : σ i = r <;> by_cases b : σ j = r <;> simp [a, b]
    simp only [h2, ← Finset.mul_sum]
    have h3 : Monochromatic σ {i, j} ↔ σ i = σ j := by
      unfold Monochromatic
      constructor
      · intro h; exact h i (by simp) j (by simp)
      · intro h a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h]
    by_cases h : σ i = σ j
    · rw [if_pos (h3.mpr h), Finset.sum_eq_single (σ i)]
      · simp [iidPrior, h]
      · intro r _ hr; exact if_neg fun h' => hr h'.1.symm
      · simp
    · rw [if_neg (fun h' => h (h3.mp h')), Finset.sum_eq_zero, mul_zero]
      intro r _; exact if_neg fun h' => h (h'.1.trans h'.2.symm)
  simp only [h1]
  rw [Finset.sum_comm]
  have h4 (r : Fin q) : ∑ σ : Fin n → Fin q, ((q : ℝ) ^ n)⁻¹ *
      ∏ v, (if v ∈ ({i, j} : Finset (Fin n)) then (if σ v = r then (1 : ℝ) else 0) else 1) =
      ((q : ℝ) ^ 2)⁻¹ := by
    rw [← Finset.mul_sum]
    have h5 := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin q)))
      (fun v s => if v ∈ ({i, j} : Finset (Fin n)) then (if s = r then (1 : ℝ) else 0) else 1)
    rw [Fintype.piFinset_univ] at h5
    rw [← h5]
    have h6 (v : Fin n) : ∑ s : Fin q, (if v ∈ ({i, j} : Finset (Fin n)) then
        (if s = r then (1 : ℝ) else 0) else 1) =
        if v ∈ ({i, j} : Finset (Fin n)) then 1 else (q : ℝ) := by split_ifs <;> simp
    simp only [h6]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have h7 : (univ.filter fun v => v ∉ ({i, j} : Finset (Fin n))).card + 2 = n := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun v => v ∈ ({i, j} : Finset (Fin n)))
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hc, Finset.card_univ,
        Fintype.card_fin] at this
      omega
    nth_rewrite 1 [← h7]
    rw [pow_add]
    field_simp
  simp only [h4]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Mutual information of the i.i.d. model against the Erdős--Rényi law. -/
theorem sbmInfo_iid_le (hq : 0 < q) {x y z : ℝ} (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y)
    (hy1 : y < 1) (hz : 0 < z) (hz1 : z < 1) :
    sbmInfo 2 (iidPrior n q) x y ≤ (n.choose 2 : ℝ) *
      ((q : ℝ)⁻¹ * bernoulliKL x z + (1 - (q : ℝ)⁻¹) * bernoulliKL y z) := by
  have hp0 (σ : Fin n → Fin q) : ∀ e ∈ slots n 2, 0 < edgeProb x y σ e := fun e _ => by
    unfold edgeProb; split_ifs <;> assumption
  have hp1 (σ : Fin n → Fin q) : ∀ e ∈ slots n 2, edgeProb x y σ e < 1 := fun e _ => by
    unfold edgeProb; split_ifs <;> assumption
  have hQ1 : ∑ G ∈ (slots n 2).powerset, edgeWeight (slots n 2) (fun _ => z) G = 1 := by
    simpa [edgeExp] using edgeExp_const (slots n 2) (fun _ => z) 1
  have h := chanInfo_le_kl (T := (slots n 2).powerset) (u := iidPrior n q)
    (W := fun σ G => condLaw 2 x y σ G) (Q := edgeWeight (slots n 2) (fun _ => z))
    (fun σ => by unfold iidPrior; positivity) (iidPrior_sum hq)
    (fun σ G hG => edgeWeight_pos (hp0 σ) (hp1 σ) (Finset.mem_powerset.mp hG))
    (condLaw_sum x y)
    (fun G hG => edgeWeight_pos (fun _ _ => hz) (fun _ _ => hz1) (Finset.mem_powerset.mp hG)) hQ1
  refine h.trans (le_of_eq ?_)
  have h1 (σ : Fin n → Fin q) : ∑ G ∈ (slots n 2).powerset, condLaw 2 x y σ G *
      Real.log (condLaw 2 x y σ G / edgeWeight (slots n 2) (fun _ => z) G) =
      ∑ e ∈ slots n 2, bernoulliKL (edgeProb x y σ e) z :=
    product_kl (slots n 2) (hp0 σ) (hp1 σ) (fun _ _ => hz) fun _ _ => hz1
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ slots n 2, ∑ σ : Fin n → Fin q,
      iidPrior n q σ * bernoulliKL (edgeProb x y σ e) z =
      (q : ℝ)⁻¹ * bernoulliKL x z + (1 - (q : ℝ)⁻¹) * bernoulliKL y z := by
    intro e he
    have h3 (σ : Fin n → Fin q) : iidPrior n q σ * bernoulliKL (edgeProb x y σ e) z =
        (if Monochromatic σ e then iidPrior n q σ else 0) * (bernoulliKL x z - bernoulliKL y z) +
          iidPrior n q σ * bernoulliKL y z := by
      unfold edgeProb; split_ifs <;> ring
    simp only [h3]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, iid_mono_prob hq he,
      iidPrior_sum hq]
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  congr 2
  simp [slots, Finset.card_powersetCard]

theorem log_one_add_le_cubic {w : ℝ} (hw : -1 < w) :
    Real.log (1 + w) ≤ w - w ^ 2 / 2 + w ^ 3 / 3 := by
  let f : ℝ → ℝ := fun w => w - w ^ 2 / 2 + w ^ 3 / 3 - Real.log (1 + w)
  have hf (x : ℝ) (hx : -1 < x) : HasDerivAt f (x ^ 3 / (1 + x)) x := by
    have h1 := hasDerivAt_id x
    have hpos : (1 + x) ≠ 0 := by linarith
    have h := ((h1.sub ((h1.pow 2).div_const 2)).add ((h1.pow 3).div_const 3)).sub
      ((h1.const_add 1).log hpos)
    have h' : HasDerivAt f _ x := h
    refine h'.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hf0 : f 0 = 0 := by simp [f]
  have key : 0 ≤ f w := by
    rcases le_total w 0 with h | h
    · have : AntitoneOn f (Set.Icc w 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc w 0)
          (fun z hz => (hf z (hw.trans_le hz.1)).continuousAt.continuousWithinAt) ?_ ?_ <;>
          rw [interior_Icc] <;> intro z hz
        · exact (hf z (hw.trans hz.1)).differentiableAt.differentiableWithinAt
        · rw [(hf z (hw.trans hz.1)).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (by
            have := hz.2.le
            nlinarith [sq_nonneg z]) (by linarith [hz.1])
      rw [← hf0]; exact this ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    · have : MonotoneOn f (Set.Icc 0 w) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 w)
          (fun z hz => (hf z (by linarith [hz.1])).continuousAt.continuousWithinAt) ?_ ?_ <;>
          rw [interior_Icc] <;> intro z hz
        · exact (hf z (by linarith [hz.1])).differentiableAt.differentiableWithinAt
        · rw [(hf z (by linarith [hz.1])).deriv]
          have := hz.1
          positivity
      rw [← hf0]; exact this ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  simp only [f] at key
  linarith

/-- Second-order bound for the Bernoulli divergence. -/
theorem bernoulliKL_le_quadratic {z w W : ℝ} (hz : 0 < z) (hz1 : z < 1) (hw : |w| ≤ W) (hW : W < 1)
    (h1 : z * (1 + w) < 1) :
    bernoulliKL (z * (1 + w)) z ≤ z * w ^ 2 * (1 / 2 + W / 2 + z / (1 - z)) := by
  have hw' := abs_le.mp hw
  have hW0 : 0 ≤ W := (abs_nonneg w).trans hw
  have hpos : 0 < 1 + w := by linarith
  have hz' : 0 < 1 - z := by linarith
  unfold bernoulliKL
  have e1 : z * (1 + w) / z = 1 + w := by field_simp
  rw [e1]
  have a1 := mul_le_mul_of_nonneg_left (log_one_add_le_cubic (by linarith : -1 < w))
    (mul_pos hz hpos).le
  have a2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr h1) hz')) (sub_pos.mpr h1).le
  have e2 : (1 - z * (1 + w)) * ((1 - z * (1 + w)) / (1 - z) - 1) =
      -(z * w) + z * w ^ 2 * (z / (1 - z)) := by field_simp; ring
  rw [e2] at a2
  have a3 : z * (1 + w) * (w - w ^ 2 / 2 + w ^ 3 / 3) - z * w ≤ z * w ^ 2 * (1 / 2 + W / 2) := by
    have e3 : z * (1 + w) * (w - w ^ 2 / 2 + w ^ 3 / 3) - z * w =
        z * w ^ 2 * (1 / 2 + (-w / 6 + w ^ 2 / 3)) := by ring
    rw [e3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : w ^ 2 ≤ W := by
      have : w ^ 2 ≤ W ^ 2 := by rw [← sq_abs w]; gcongr
      nlinarith
    nlinarith
  calc _ ≤ z * (1 + w) * (w - w ^ 2 / 2 + w ^ 3 / 3) + (-(z * w) + z * w ^ 2 * (z / (1 - z))) :=
        add_le_add a1 a2
    _ ≤ _ := by nlinarith

theorem gaussianEntropy_zero (hq : 0 < q) : gaussianEntropy q 0 = Real.log q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h (g : Fin q → ℝ) : softmaxEntropy (gaussianLogits 0 g) = Real.log q := by
    have h1 : gaussianLogits 0 g = fun _ => 0 := by funext i; simp [gaussianLogits]
    rw [h1]
    simp only [softmaxEntropy, softmax, Real.exp_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, one_div, Real.negMulLog, Real.log_inv]
    field_simp
  unfold gaussianEntropy
  simp only [h]
  simp

set_option maxHeartbeats 1600000 in
/-- **Proved instance.** The bound of `DivergingDegreeFormula` at `t = 0`, for every `q ≥ 2`
and every `ρ`: the mutual information per vertex is asymptotically at most `(q - 1) ρ / 4`. -/
theorem divergingDegreeFormula_zero (hq : 2 ≤ q) {ρ : ℝ} (hρ : 0 < ρ) {D : ℕ → ℝ}
    (hD : Tendsto D atTop atTop) (hDn : Tendsto (fun n => D n / n) atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      sbmInfo 2 (iidPrior n q) (rmvIn q ρ (D n) n) (rmvOut q ρ (D n) n) / n ≤
        rmvPotential q ρ 0 + ε := by
  have hq0 : 0 < q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q - 1 := by linarith
  let W : ℕ → ℝ := fun n => (q - 1) * Real.sqrt (ρ / D n)
  have hW : Tendsto W atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ρ / D n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hD
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    simpa using h2.const_mul ((q : ℝ) - 1)
  have herr : Tendsto (fun n : ℕ => (q - 1) * ρ / 2 *
      (1 / 2 + W n / 2 + D n / n / (1 - D n / n))) atTop (𝓝 ((q - 1) * ρ / 2 *
        (1 / 2 + 0 / 2 + 0 / (1 - 0)))) :=
    (((tendsto_const_nhds.add (hW.div_const 2)).add
      (hDn.div (tendsto_const_nhds.sub hDn) (by norm_num))).const_mul _)
  have hval : (q - 1) * ρ / 2 * (1 / 2 + 0 / 2 + 0 / (1 - 0)) = rmvPotential q ρ 0 := by
    unfold rmvPotential
    rw [mul_zero, gaussianEntropy_zero hq0]
    field_simp
    ring
  rw [hval] at herr
  filter_upwards [herr.eventually (eventually_le_nhds (show rmvPotential q ρ 0 <
      rmvPotential q ρ 0 + ε by linarith)), hW.eventually (eventually_lt_nhds one_pos),
    hDn.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    hD.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h1 h2 h3 h4 h5
  refine le_trans ?_ h1
  have hn : (0 : ℝ) < n := by exact_mod_cast h5
  set z := D n / n with hz
  have hz0 : 0 < z := div_pos h4 hn
  have hDz : D n = n * z := by rw [hz]; field_simp
  set δ := Real.sqrt (D n * (1 - z)) / n * Real.sqrt ρ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδsq : δ ^ 2 = z * (1 - z) * ρ / n := by
    rw [hδ, mul_pow, div_pow, Real.sq_sqrt (mul_nonneg h4.le (by linarith)), Real.sq_sqrt hρ.le,
      hDz]
    field_simp
  have hin : rmvIn q ρ (D n) n = z * (1 + δ / z * (q - 1)) := by
    unfold rmvIn; rw [← hz, hδ]; field_simp
  have hout : rmvOut q ρ (D n) n = z * (1 + -(δ / z)) := by
    unfold rmvOut; rw [← hz, hδ]; field_simp; ring
  have hδW : δ / z ≤ Real.sqrt (ρ / D n) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, hδsq, hDz, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : z * (1 - z) * ρ / n * (n * z) = z ^ 2 * ((1 - z) * ρ) := by field_simp
    rw [e]
    nlinarith [mul_pos (pow_pos hz0 2) (mul_pos hz0 hρ)]
  have hr0 : 0 ≤ δ / z := by positivity
  have hW1 : δ / z * (q - 1) ≤ W n := by
    simp only [W]; nlinarith
  have hW2 : δ / z ≤ W n := by nlinarith
  have hx1 : z * (1 + δ / z * (q - 1)) < 1 := by nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ q - 1)]
  have hy0 : 0 < 1 + -(δ / z) := by linarith
  have hy1 : z * (1 + -(δ / z)) < 1 := by nlinarith
  rw [hin, hout]
  have hI := sbmInfo_iid_le (n := n) hq0 (z := z) (x := z * (1 + δ / z * (q - 1)))
    (y := z * (1 + -(δ / z))) (mul_pos hz0 (by positivity)) hx1 (mul_pos hz0 hy0) hy1 hz0
    (by linarith)
  have b1 := bernoulliKL_le_quadratic hz0 (by linarith)
    (show |δ / z * (q - 1)| ≤ W n by rwa [abs_of_nonneg (by positivity)]) h2 hx1
  have b2 := bernoulliKL_le_quadratic hz0 (by linarith)
    (show |-(δ / z)| ≤ W n by rwa [abs_neg, abs_of_nonneg hr0]) h2 hy1
  set A := 1 / 2 + W n / 2 + z / (1 - z) with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ W n := hr0.trans hW2
    have : 0 ≤ z / (1 - z) := div_nonneg hz0.le (by linarith)
    positivity
  have hqi : (0 : ℝ) ≤ 1 - (q : ℝ)⁻¹ := by
    have : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hsum : (q : ℝ)⁻¹ * bernoulliKL (z * (1 + δ / z * (q - 1))) z +
      (1 - (q : ℝ)⁻¹) * bernoulliKL (z * (1 + -(δ / z))) z ≤ (q - 1) * ρ / n * A := by
    have c1 := mul_le_mul_of_nonneg_left b1 (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ q))
    have c2 := mul_le_mul_of_nonneg_left b2 hqi
    refine (add_le_add c1 c2).trans ?_
    have e : (q : ℝ)⁻¹ * (z * (δ / z * (q - 1)) ^ 2 * A) +
        (1 - (q : ℝ)⁻¹) * (z * (-(δ / z)) ^ 2 * A) = (q - 1) * (δ ^ 2 / z) * A := by
      field_simp; ring
    rw [e, hδsq]
    have e2 : z * (1 - z) * ρ / n / z = (1 - z) * ρ / n := by field_simp
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ hA0
    rw [show ((q : ℝ) - 1) * ρ / n = (q - 1) * (ρ / n) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine div_le_div_of_nonneg_right ?_ hn.le
    have h6 : 0 ≤ z * ρ := (mul_pos hz0 hρ).le
    linarith
  have hch : (n.choose 2 : ℝ) ≤ n ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    have h6 : (n : ℝ) * (n - 1) = n ^ 2 - n := by ring
    rw [h6]; linarith
  have hR0 : 0 ≤ (q - 1) * ρ / n * A := mul_nonneg (by positivity) hA0
  rw [div_le_iff₀ hn]
  calc _ ≤ (n.choose 2 : ℝ) * ((q - 1) * ρ / n * A) :=
        hI.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
    _ ≤ n ^ 2 / 2 * ((q - 1) * ρ / n * A) := mul_le_mul_of_nonneg_right hch hR0
    _ = _ := by field_simp

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
