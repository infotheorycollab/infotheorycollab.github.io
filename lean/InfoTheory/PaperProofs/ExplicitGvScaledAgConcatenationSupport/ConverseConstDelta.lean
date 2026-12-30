import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConverseTowerAssembly
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConverseLowRate
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GvPositive
import Lean.Util.CollectAxioms

/-!
# Theorem 4(b): Constant-`δ` Sharp Averaged-Chernoff Alphabet Exponent (`r / η`)

Instantiates `agTower_converse_three_region` in the constant-`δ` regime
`r ∈ (rCrit δ, binEnt (collP1 (1 - 2δ)))`, discharging `hcoll_mid` via Proposition 1
(`prop1_collision_tail`), Chebyshev's lower bound on `Bin(m, p₁(s'))`, and the
KL-divergence Chernoff bound (`binTailGe_chernoff_kl`) on `Bin(m, p₂(s'))`.
-/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

universe v

noncomputable section

/-- Continuity of `collT`, `collP1`, and `collP2` on `(0, 1)`. -/
lemma continuousOn_collParams :
    ContinuousOn collT (Set.Ioo 0 1) ∧
    ContinuousOn collP1 (Set.Ioo 0 1) ∧
    ContinuousOn collP2 (Set.Ioo 0 1) := by
  have hT : ContinuousOn collT (Set.Ioo 0 1) := by
    refine ContinuousOn.div continuousOn_id ?_ ?_
    · exact continuousOn_const.add (ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_id.pow 2)))
    · intro x _
      show 1 + Real.sqrt (1 - x ^ 2) ≠ 0
      positivity
  have hP1 : ContinuousOn collP1 (Set.Ioo 0 1) := by
    refine ContinuousOn.div hT (continuousOn_const.add hT) ?_
    intro x hx
    show 1 + collT x ≠ 0
    have ht := (prop1_algebraic_ids hx.1 hx.2).1
    positivity
  have hP2 : ContinuousOn collP2 (Set.Ioo 0 1) := by
    refine ContinuousOn.div (hT.pow 2) (continuousOn_const.add (hT.pow 2)) ?_
    intro x _
    show 1 + collT x ^ 2 ≠ 0
    positivity
  exact ⟨hT, hP1, hP2⟩

/-- Derivative of `q ↦ binKL q p` on `(0, 1)` for fixed `p ∈ (0, 1)`. -/
lemma hasDerivAt_binKL_left {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun x => binKL x p) (log2 (q / p) - log2 ((1 - q) / (1 - p))) q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1 : HasDerivAt (fun x => x * Real.log (x / p)) (Real.log (q / p) + 1) q := by
    have hd_div : HasDerivAt (fun x => x / p) (1 / p) q := (hasDerivAt_id q).div_const p
    have hd_log : HasDerivAt (fun x => Real.log (x / p)) ((1 / p) / (q / p)) q :=
      hd_div.log (div_pos hq0 hp0).ne'
    have hmul := (hasDerivAt_id q).mul hd_log
    exact hmul.congr_deriv (by simp only [id_eq]; field_simp [hq0.ne', hp0.ne'])
  have h2 : HasDerivAt (fun x => (1 - x) * Real.log ((1 - x) / (1 - p)))
      (-(Real.log ((1 - q) / (1 - p)) + 1)) q := by
    have hd_sub : HasDerivAt (fun x => 1 - x) (-1) q :=
      ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).congr_deriv (by ring)
    have hd_div : HasDerivAt (fun x => (1 - x) / (1 - p)) (-1 / (1 - p)) q := hd_sub.div_const (1 - p)
    have hd_log : HasDerivAt (fun x => Real.log ((1 - x) / (1 - p))) ((-1 / (1 - p)) / ((1 - q) / (1 - p))) q :=
      hd_div.log (div_pos h1q h1p).ne'
    have hmul := hd_sub.mul hd_log
    exact hmul.congr_deriv (by field_simp [h1q.ne', h1p.ne']; ring)
  have hsum : HasDerivAt (fun x => (x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p))) / Real.log 2)
      ((Real.log (q / p) + 1 + -(Real.log ((1 - q) / (1 - p)) + 1)) / Real.log 2) q :=
    (h1.add h2).div_const (Real.log 2)
  have heq_fun : (fun x => binKL x p) =
      (fun x => (x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p))) / Real.log 2) := by
    funext x; simp only [binKL, log2]; ring
  rw [heq_fun]
  exact hsum.congr_deriv (by simp only [log2]; ring)

/-- Uniform Lipschitz bound on `q ↦ binKL q p` for `q, p ∈ [a, 1 - a]` (`0 < a < 1/2`). -/
lemma binKL_lipschitz_left {a p q₁ q₂ : ℝ} (ha0 : 0 < a) (_ha1 : a < 1 / 2)
    (hp_lo : a ≤ p) (hp_hi : p ≤ 1 - a)
    (hq1_lo : a ≤ q₁) (hq1_hi : q₁ ≤ 1 - a)
    (hq2_lo : a ≤ q₂) (hq2_hi : q₂ ≤ 1 - a) :
    |binKL q₁ p - binKL q₂ p| ≤ (4 * |Real.log a| / Real.log 2) * |q₁ - q₂| := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_nn : 0 ≤ 4 * |Real.log a| / Real.log 2 := by positivity
  -- Bound the derivative on `[a, 1 - a]`
  have hderiv_bound : ∀ x ∈ Set.Icc a (1 - a),
      |log2 (x / p) - log2 ((1 - x) / (1 - p))| ≤ 4 * |Real.log a| / Real.log 2 := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 (by linarith)
    have hp0 : 0 < p := lt_of_lt_of_le ha0 hp_lo
    have hp1 : p < 1 := lt_of_le_of_lt hp_hi (by linarith)
    have hlog_abs : ∀ u : ℝ, a ≤ u → u ≤ 1 → |Real.log u| ≤ |Real.log a| := by
      intro u hu_lo hu_hi
      have hu0 : 0 < u := lt_of_lt_of_le ha0 hu_lo
      have hlu_le : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu_hi
      have hla_le : Real.log a ≤ Real.log u := Real.log_le_log ha0 hu_lo
      rw [abs_of_nonpos hlu_le, abs_of_nonpos (hla_le.trans hlu_le)]
      linarith
    have h1 : |Real.log (x / p)| ≤ 2 * |Real.log a| := by
      rw [Real.log_div hx0.ne' hp0.ne']
      calc |Real.log x - Real.log p| ≤ |Real.log x| + |Real.log p| := abs_sub _ _
        _ ≤ |Real.log a| + |Real.log a| := add_le_add (hlog_abs x hx.1 hx1.le) (hlog_abs p hp_lo hp1.le)
        _ = 2 * |Real.log a| := by ring
    have h2 : |Real.log ((1 - x) / (1 - p))| ≤ 2 * |Real.log a| := by
      rw [Real.log_div (by linarith) (by linarith)]
      calc |Real.log (1 - x) - Real.log (1 - p)| ≤ |Real.log (1 - x)| + |Real.log (1 - p)| := abs_sub _ _
        _ ≤ |Real.log a| + |Real.log a| :=
            add_le_add (hlog_abs (1 - x) (by linarith [hx.2]) (by linarith))
              (hlog_abs (1 - p) (by linarith [hp_hi]) (by linarith))
        _ = 2 * |Real.log a| := by ring
    calc |log2 (x / p) - log2 ((1 - x) / (1 - p))|
        = |(Real.log (x / p) - Real.log ((1 - x) / (1 - p))) / Real.log 2| := by
            simp only [log2, sub_div]
      _ = |Real.log (x / p) - Real.log ((1 - x) / (1 - p))| / Real.log 2 := by
            rw [abs_div, abs_of_pos hl]
      _ ≤ (|Real.log (x / p)| + |Real.log ((1 - x) / (1 - p))|) / Real.log 2 :=
            div_le_div_of_nonneg_right (abs_sub _ _) hl.le
      _ ≤ (2 * |Real.log a| + 2 * |Real.log a|) / Real.log 2 :=
            div_le_div_of_nonneg_right (add_le_add h1 h2) hl.le
      _ = 4 * |Real.log a| / Real.log 2 := by ring
  -- Apply Mean Value Theorem on `min q₁ q₂` to `max q₁ q₂`
  rcases eq_or_ne q₁ q₂ with rfl | hne
  · simp
  wlog hlt : q₁ < q₂ generalizing q₁ q₂
  · have hgt : q₂ < q₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    rw [abs_sub_comm (binKL q₁ p), abs_sub_comm q₁ q₂]
    exact this hq2_lo hq2_hi hq1_lo hq1_hi hne.symm hgt
  have hcont : ContinuousOn (fun x => binKL x p) (Set.Icc q₁ q₂) := by
    intro x hx
    have hx_mem : x ∈ Set.Icc a (1 - a) := ⟨hq1_lo.trans hx.1, hx.2.trans hq2_hi⟩
    have hd := hasDerivAt_binKL_left (lt_of_lt_of_le ha0 hx_mem.1)
      (lt_of_le_of_lt hx_mem.2 (by linarith)) (lt_of_lt_of_le ha0 hp_lo)
      (lt_of_le_of_lt hp_hi (by linarith))
    exact hd.continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo q₁ q₂,
      HasDerivAt (fun y => binKL y p) (log2 (x / p) - log2 ((1 - x) / (1 - p))) x := by
    intro x hx
    have hx_mem : x ∈ Set.Icc a (1 - a) := ⟨hq1_lo.trans hx.1.le, hx.2.le.trans hq2_hi⟩
    exact hasDerivAt_binKL_left (lt_of_lt_of_le ha0 hx_mem.1)
      (lt_of_le_of_lt hx_mem.2 (by linarith)) (lt_of_lt_of_le ha0 hp_lo)
      (lt_of_le_of_lt hp_hi (by linarith))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => binKL x p) _ hlt hcont hderiv
  have hc_mem : c ∈ Set.Icc a (1 - a) := ⟨hq1_lo.trans hc.1.le, hc.2.le.trans hq2_hi⟩
  have hbd := hderiv_bound c hc_mem
  have hdiff_pos : 0 < q₂ - q₁ := sub_pos.mpr hlt
  have hval : binKL q₂ p - binKL q₁ p = (log2 (c / p) - log2 ((1 - c) / (1 - p))) * (q₂ - q₁) := by
    rw [hslope, div_mul_cancel₀ _ hdiff_pos.ne']
  rw [abs_sub_comm (binKL q₁ p), hval, abs_mul, abs_sub_comm q₁ q₂, abs_of_pos hdiff_pos]
  exact mul_le_mul_of_nonneg_right hbd hdiff_pos.le

set_option maxHeartbeats 1600000 in
/-- **Theorem 4(b) (Constant-`δ` Sharp Averaged-Chernoff Alphabet Exponent `r / η`).**
    For any `δ ∈ (0, 1/2)` and `r ∈ (rCrit δ, binEnt (collP1 (1 - 2δ)))` with
    `η = r - rCrit δ > 0`, there exists `m₀(δ, r)` such that for every `γ ∈ (0, 1)`
    there exists `ε₀(δ, r, γ) > 0` such that for all `ε ∈ (0, ε₀]`, all
    `m₀ ≤ m ≤ ((1 - γ) / η) * log2 (1 / ε)`, all even `k` with `|(k : ℝ) - r * m| ≤ 2`,
    all compatible `AbstractAGTower F`, and all sufficiently large tower levels `i`,
    every one-point AG code `C` of dimension `⌊u * n⌋₊` (`u = (RGV δ - ε) / (k / m)`) and
    every injective inner map `G` satisfy
    `2 ^ (ε * N / 2) ≤ chernoffSum iso G C δ s'` (and hence `1 < chernoffSum iso G C δ s'`)
    for all `s' ∈ [0, 1)`. -/
theorem theorem4b_constDelta_converse_tower
    {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hr_lo : rCrit δ < r) (hr_hi : r < binEnt (collP1 (1 - 2 * δ))) :
    let η := r - rCrit δ
    ∃ m₀ : ℕ, ∀ {γ : ℝ}, 0 < γ → γ < 1 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {m k : ℕ}, m₀ ≤ m → (m : ℝ) ≤ ((1 - γ) / η) * log2 (1 / ε) →
          Even k → |(k : ℝ) - r * (m : ℝ)| ≤ 2 →
          let u := (RGV δ - ε) / ((k : ℝ) / (m : ℝ))
          ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
            (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
            ∀ᶠ i in atTop,
              let n := tower.n i
              let K := ⌊u * (n : ℝ)⌋₊
              ∀ (C : AbstractAGCode F n K (tower.g i)) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
                Function.Injective (innerEncode G) →
                ∀ s' : ℝ, 0 ≤ s' → s' < 1 →
                  (2 : ℝ) ^ (ε * ((n : ℝ) * (m : ℝ)) / 2) ≤ chernoffSum iso G C δ s' ∧
                  1 < chernoffSum iso G C δ s' := by
  intro η
  let l := Real.log 2
  let s := 1 - 2 * δ
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hη_pos : 0 < η := sub_pos.mpr hr_lo
  have hRGV_pos : 0 < RGV δ := RGV_pos_of_lt_half hδ0 hδ1
  have hr_pos : 0 < r := lt_trans (lt_trans hRGV_pos (sub_pos.mp (rCrit_identities hδ0 hδ1).2.1)) hr_lo
  -- `r < binEnt (collP1 s) < 1` since `collP1 s < 1/2`
  obtain ⟨_, _, _, _, hp2_s_pos, hp2_s_lt_p1, hp1_s_lt_half⟩ := prop1_algebraic_ids hs0 hs1
  have hr_lt1 : r < 1 := by
    have hp1_pos : 0 < collP1 s := lt_trans hp2_s_pos hp2_s_lt_p1
    have hEnt_lt1 : binEnt (collP1 s) < 1 := by
      have hRGV_p1 := RGV_pos_of_lt_half hp1_pos hp1_s_lt_half
      rw [RGV] at hRGV_p1; linarith
    exact lt_trans hr_hi hEnt_lt1
  -- Exact KL identity at `s`: `binKL (collP1 s) (collP2 s) - η > 0`
  obtain ⟨hKL_id, hKL_pos⟩ := theorem4b_hp1_identity hδ0 hδ1
  have hgap_s : 0 < binKL (collP1 s) (collP2 s) - η := by linarith
  have hrcrit_eq : rCrit δ = log2 (1 + s) := by
    have h1s : 1 + s = 2 * (1 - δ) := by dsimp [s]; ring
    rw [rCrit, h1s, log2, log2, Real.log_mul (by norm_num) (by linarith), add_div, div_self hl.ne']
  -- Step 1: Choose `Δ₀(δ, r) > 0` by continuity at `s`
  let κ₁ := (binKL (collP1 s) (collP2 s) - η) / 2
  have hκ₁_pos : 0 < κ₁ := by positivity
  -- Continuity of `s' ↦ binKL (collP1 s') (collP2 s') - (r - log2 (1 + s'))` and `r - log2 (1 + s')` at `s`
  obtain ⟨hT_cont, hP1_cont, hP2_cont⟩ := continuousOn_collParams
  have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
  have hP1_at : ContinuousAt collP1 s := hP1_cont.continuousAt (Ioo_mem_nhds hs0 hs1)
  have hP2_at : ContinuousAt collP2 s := hP2_cont.continuousAt (Ioo_mem_nhds hs0 hs1)
  have hlog1_at : ContinuousAt (fun x : ℝ => log2 (1 + x)) s := by
    have : ContinuousAt (fun x : ℝ => Real.log (1 + x)) s :=
      (continuousAt_const.add continuousAt_id).log (show 1 + s ≠ 0 by linarith only [hs0])
    exact this.div_const l
  have hKL_at : ContinuousAt (fun x : ℝ => binKL (collP1 x) (collP2 x)) s := by
    have hp1_pos : 0 < collP1 s := lt_trans hp2_s_pos hp2_s_lt_p1
    have h1p1 : 0 < 1 - collP1 s := by linarith
    have h1p2 : 0 < 1 - collP2 s := by linarith
    have hterm1 : ContinuousAt (fun x : ℝ => collP1 x * log2 (collP1 x / collP2 x)) s :=
      hP1_at.mul (((hP1_at.div hP2_at hp2_s_pos.ne').log (div_pos hp1_pos hp2_s_pos).ne').div_const l)
    have hterm2 : ContinuousAt (fun x : ℝ => (1 - collP1 x) * log2 ((1 - collP1 x) / (1 - collP2 x))) s :=
      (continuousAt_const.sub hP1_at).mul
        ((((continuousAt_const.sub hP1_at).div (continuousAt_const.sub hP2_at) h1p2.ne').log
          (div_pos h1p1 h1p2).ne').div_const l)
    exact hterm1.add hterm2
  have hf_at : ContinuousAt (fun x : ℝ => binKL (collP1 x) (collP2 x) - (r - log2 (1 + x))) s :=
    hKL_at.sub (continuousAt_const.sub hlog1_at)
  have hf_val : binKL (collP1 s) (collP2 s) - (r - log2 (1 + s)) = 2 * κ₁ := by
    rw [← hrcrit_eq]; dsimp [κ₁, η]; ring
  have hg_at : ContinuousAt (fun x : ℝ => r - log2 (1 + x)) s := continuousAt_const.sub hlog1_at
  have hg_val : r - log2 (1 + s) = η := by rw [← hrcrit_eq]
  -- Also keep `collP1 x - collP2 x ≥ (collP1 s - collP2 s) / 2` and `collP2 x ≥ collP2 s / 2` and `collP1 x ≤ (1 + collP1 s) / 2`
  have hdiff_at : ContinuousAt (fun x : ℝ => collP1 x - collP2 x) s := hP1_at.sub hP2_at
  have hev_s : ∀ᶠ x in 𝓝 s,
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
      η / 2 ≤ r - log2 (1 + x) ∧
      κ₁ ≤ binKL (collP1 x) (collP2 x) - (r - log2 (1 + x)) ∧
      (collP1 s - collP2 s) / 2 ≤ collP1 x - collP2 x ∧
      collP2 s / 2 ≤ collP2 x ∧
      collP1 x ≤ (1 + collP1 s) / 2 := by
    filter_upwards [
      Ioo_mem_nhds hs0 hs1,
      (tendsto_order.1 hg_at).1 (η / 2) (by dsimp only; rw [hg_val]; linarith),
      (tendsto_order.1 hf_at).1 κ₁ (by dsimp only; rw [hf_val]; linarith),
      (tendsto_order.1 hdiff_at).1 ((collP1 s - collP2 s) / 2) (by dsimp only; linarith),
      (tendsto_order.1 hP2_at).1 (collP2 s / 2) (by linarith),
      (tendsto_order.1 hP1_at).2 ((1 + collP1 s) / 2) (by linarith)
    ] with x h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2.le, h3.le, h4.le, h5.le, h6.le⟩
  rw [Metric.eventually_nhds_iff] at hev_s
  obtain ⟨rΔ, hrΔ_pos, hrΔ⟩ := hev_s
  let Δ₀ := rΔ / 2
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  have hIcc_prop : ∀ x : ℝ, s - Δ₀ ≤ x → x ≤ s + Δ₀ →
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
      η / 2 ≤ r - log2 (1 + x) ∧
      κ₁ ≤ binKL (collP1 x) (collP2 x) - (r - log2 (1 + x)) ∧
      (collP1 s - collP2 s) / 2 ≤ collP1 x - collP2 x ∧
      collP2 s / 2 ≤ collP2 x ∧
      collP1 x ≤ (1 + collP1 s) / 2 := by
    intro x hx1 hx2
    apply hrΔ
    rw [Real.dist_eq, abs_lt]
    dsimp [Δ₀] at hx1 hx2
    constructor <;> linarith
  -- Uniform Lipschitz constant `M_KL` on `[a_kl, 1 - a_kl]`
  let a_kl := min (collP2 s / 2) ((1 - collP1 s) / 4)
  have ha_kl_pos : 0 < a_kl := lt_min (by positivity) (by linarith)
  have ha_kl_half : a_kl < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let M_KL := 4 * |Real.log a_kl| / l
  have hM_KL_nn : 0 ≤ M_KL := by positivity
  -- Step 2: Choose `m₀(δ, r)` (independent of `ε, γ`)
  let u₀ := 3 * RGV δ / 8
  have hu₀_pos : 0 < u₀ := by positivity
  have hm_ev : ∀ᶠ m : ℕ in atTop,
      4 ≤ m ∧
      2 ≤ r * (m : ℝ) - 2 ∧
      r + 2 / (m : ℝ) < 1 ∧
      RGV δ < r - 2 / (m : ℝ) ∧
      -- `γ_Q < RGV δ / 8` and `γ_Q < u₀ * (η / 4)` where `Q ≥ 2^(r m - 2)`
      (Real.sqrt ((2 : ℝ) ^ (r * (m : ℝ) - 2)) - 1)⁻¹ < min (RGV δ / 8) (u₀ * (η / 4)) ∧
      -- `qbar = 4 * 2^(-m * η / 2) < RGV δ / 4` and contraction `e * qbar / u₀ ≤ 2^(-m * η / 4)`
      4 * (2 : ℝ) ^ (-(m : ℝ) * η / 2) < RGV δ / 4 ∧
      Real.exp 1 * (4 * (2 : ℝ) ^ (-(m : ℝ) * η / 2)) / u₀ ≤ (2 : ℝ) ^ (-(m : ℝ) * η / 4) ∧
      -- Collision conditions on `[s - Δ₀, s + Δ₀]`
      2 / Real.sqrt (m : ℝ) < (collP1 s - collP2 s) / 2 ∧
      2 * M_KL / Real.sqrt (m : ℝ) ≤ κ₁ / 2 ∧
      (2 : ℝ) ^ (-(m : ℝ) * κ₁ / 2) ≤ 1 / 64 := by
    have hm_top : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hsqrt_top : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hm_top
    have hinv_m : Tendsto (fun m : ℕ => 2 / (m : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hm_top)
      simp only [mul_zero] at h
      exact h.congr fun m => by simp only [Function.comp_def, div_eq_mul_inv]
    have hinv_sqrt : Tendsto (fun m : ℕ => 1 / Real.sqrt (m : ℝ)) atTop (𝓝 0) := by
      exact (tendsto_inv_atTop_zero.comp hsqrt_top).congr fun m => by
        simp only [Function.comp_def, one_div]
    have hexp_decay : ∀ c > (0 : ℝ), Tendsto (fun m : ℕ => (2 : ℝ) ^ (-(m : ℝ) * c)) atTop (𝓝 0) := by
      intro c hc
      have h1 : Tendsto (fun m : ℕ => -(m : ℝ) * c) atTop atBot := by
        have := Tendsto.atTop_mul_const hc hm_top
        have hneg := tendsto_neg_atTop_atBot.comp this
        simpa only [Function.comp_def, neg_mul] using hneg
      have h2 : Tendsto (fun m : ℕ => Real.exp (l * (-(m : ℝ) * c))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hl h1)
      refine h2.congr fun m => ?_
      dsimp only [l]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hγQ_zero : Tendsto (fun m : ℕ => (Real.sqrt ((2 : ℝ) ^ (r * (m : ℝ) - 2)) - 1)⁻¹) atTop (𝓝 0) := by
      have htop : Tendsto (fun m : ℕ => Real.sqrt ((2 : ℝ) ^ (r * (m : ℝ) - 2)) - 1) atTop atTop := by
        have h1 : Tendsto (fun m : ℕ => r * (m : ℝ) - 2) atTop atTop := by
          have h := (Tendsto.const_mul_atTop hr_pos hm_top).atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))
          exact h.congr fun m => by ring
        have h2 : Tendsto (fun m : ℕ => (2 : ℝ) ^ (r * (m : ℝ) - 2)) atTop atTop := by
          have h := Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hl h1)
          refine h.congr fun m => ?_
          dsimp only [l]
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          rfl
        have h3 := (Real.tendsto_sqrt_atTop.comp h2).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
        exact h3.congr fun m => by simp only [Function.comp_def]; ring
      exact tendsto_inv_atTop_zero.comp htop
    have hqbar_zero := (hexp_decay (η / 2) (by positivity)).const_mul 4
    simp only [mul_zero] at hqbar_zero
    have hcont_zero := hexp_decay (η / 4) (by positivity)
    have hκ_zero := hexp_decay (κ₁ / 2) (by positivity)
    filter_upwards [
      eventually_ge_atTop 4,
      hm_top.eventually_ge_atTop (4 / r),
      (tendsto_order.1 hinv_m).2 (min (1 - r) (r - RGV δ))
        (lt_min (sub_pos.mpr hr_lt1) (sub_pos.mpr (lt_trans (sub_pos.mp (rCrit_identities hδ0 hδ1).2.1) hr_lo))),
      (tendsto_order.1 hγQ_zero).2 (min (RGV δ / 8) (u₀ * (η / 4))) (lt_min (by positivity) (by positivity)),
      (tendsto_order.1 hqbar_zero).2 (RGV δ / 4) (by positivity),
      (tendsto_order.1 hcont_zero).2 (u₀ / (4 * Real.exp 1)) (by positivity),
      (tendsto_order.1 hinv_sqrt).2 ((collP1 s - collP2 s) / 4) (by linarith),
      (tendsto_order.1 hinv_sqrt).2 (κ₁ / (4 * (M_KL + 1))) (by positivity),
      (tendsto_order.1 hκ_zero).2 (1 / 64) (by norm_num)
    ] with m hm4 hmr hinv_r hγQ hqbar hcont hsqrt1 hsqrt2 hκ
    refine ⟨hm4, ?_, by linarith [lt_of_lt_of_le hinv_r (min_le_left _ _)],
      by linarith [lt_of_lt_of_le hinv_r (min_le_right _ _)], hγQ, ?_, ?_, ?_, ?_, ?_⟩
    · have := (div_le_iff₀ hr_pos).mp hmr
      linarith
    · rwa [show -(m : ℝ) * (η / 2) = -(m : ℝ) * η / 2 by ring] at hqbar
    · have h1 : Real.exp 1 * 4 * (2 : ℝ) ^ (-(m : ℝ) * (η / 4)) / u₀ ≤ 1 := by
        rw [div_le_one hu₀_pos]
        have := (lt_div_iff₀ (show 0 < 4 * Real.exp 1 by positivity)).mp hcont
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(m : ℝ) * η / 4))
      rw [one_mul] at hmul
      have hpow : (2 : ℝ) ^ (-(m : ℝ) * (η / 4)) * (2 : ℝ) ^ (-(m : ℝ) * η / 4) =
          (2 : ℝ) ^ (-(m : ℝ) * η / 2) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have heq : Real.exp 1 * (4 * (2 : ℝ) ^ (-(m : ℝ) * η / 2)) / u₀ =
          Real.exp 1 * 4 * (2 : ℝ) ^ (-(m : ℝ) * (η / 4)) / u₀ * (2 : ℝ) ^ (-(m : ℝ) * η / 4) := by
        rw [← hpow]; ring
      linarith
    · linarith [show 2 / Real.sqrt (m : ℝ) = 2 * (1 / Real.sqrt (m : ℝ)) by ring]
    · have h1 : 2 * M_KL / Real.sqrt (m : ℝ) ≤ 2 * (M_KL + 1) * (1 / Real.sqrt (m : ℝ)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have h2 : 2 * (M_KL + 1) * (1 / Real.sqrt (m : ℝ)) < κ₁ / 2 := by
        have := (lt_div_iff₀ (show 0 < 4 * (M_KL + 1) by positivity)).mp hsqrt2
        linarith
      linarith
    · rw [show -(m : ℝ) * (κ₁ / 2) = -(m : ℝ) * κ₁ / 2 by ring] at hκ; exact hκ.le
  rw [eventually_atTop] at hm_ev
  obtain ⟨m₀, hm₀⟩ := hm_ev
  refine ⟨m₀, ?_⟩
  -- Step 3: Given `γ ∈ (0, 1)`, choose `ε₀(δ, r, γ) > 0`
  intro γ hγ0 hγ1
  let C_b := Real.sqrt (4 * l / (1 - s ^ 2))
  have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
  have hC_b : 0 < C_b := Real.sqrt_pos.mpr (by positivity)
  have hε_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ ε ≤ RGV δ / 2 ∧ ε < 1 / 2 ∧
      C_b * Real.sqrt ε ≤ Δ₀ ∧
      C_b * Real.sqrt ε / (1 + s) ≤ 1 / 2 ∧
      (((1 - γ) / η) * log2 (1 / ε)) * (2 * (C_b * Real.sqrt ε) / (1 + s)) ≤ l ∧
      (1 / 16 : ℝ) * ε ^ (1 - γ) ≤ 1 ∧
      2 * ε ≤ ((1 / 16 : ℝ) * ε ^ (1 - γ) / (2 * l)) / (((1 - γ) / η) * log2 (1 / ε)) := by
    have hsqrt_log := rpow_mul_log2_inv_tendsto_zero (show (0 : ℝ) < 1 / 2 by norm_num)
    have hγ_top := rpow_neg_div_log2_inv_tendsto_atTop hγ0
    have hsqrt_zero : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1γ_zero : Tendsto (fun ε : ℝ => ε ^ (1 - γ)) (𝓝[>] 0) (𝓝 0) :=
      rpow_tendsto_zero_nhdsGT (sub_pos.mpr hγ1)
    filter_upwards [
      self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      (eventually_lt_nhds (lt_min (by positivity : (0 : ℝ) < RGV δ / 2) (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono
        nhdsWithin_le_nhds,
      (tendsto_order.1 hsqrt_zero).2 (min (Δ₀ / C_b) ((1 + s) / (2 * C_b))) (lt_min (by positivity) (by positivity)),
      (tendsto_order.1 hsqrt_log).2 (l / (((1 - γ) / η) * (2 * C_b / (1 + s)))) (by positivity),
      (tendsto_order.1 h1γ_zero).2 16 (by norm_num),
      hγ_top.eventually_ge_atTop (2 * (2 * l) * 16 * ((1 - γ) / η))
    ] with ε hε0_mem hε_small hsqrt_small hsqrt_log_ev h1γ_ev hγ_top_ev
    have hε0 : 0 < ε := hε0_mem
    have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε_small (min_le_right _ _)
    have hlog_pos : 0 < log2 (1 / ε) := by
      rw [log2]; exact div_pos (Real.log_pos ((one_lt_div hε0).mpr (by linarith))) hl
    refine ⟨hε0, le_of_lt (lt_of_lt_of_le hε_small (min_le_left _ _)), hε_half, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : Real.sqrt ε < Δ₀ / C_b := lt_of_lt_of_le hsqrt_small (min_le_left _ _)
      exact ((lt_div_iff₀ hC_b).mp h1 |> fun h => by linarith)
    · have h1 : Real.sqrt ε < (1 + s) / (2 * C_b) := lt_of_lt_of_le hsqrt_small (min_le_right _ _)
      have h2 := (lt_div_iff₀ (show 0 < 2 * C_b by positivity)).mp h1
      rw [div_le_iff₀ (show 0 < 1 + s by linarith)]
      linarith
    · have h1 := (lt_div_iff₀ (show 0 < ((1 - γ) / η) * (2 * C_b / (1 + s)) by positivity)).mp hsqrt_log_ev
      rw [← Real.sqrt_eq_rpow] at h1
      linarith [show (((1 - γ) / η) * log2 (1 / ε)) * (2 * (C_b * Real.sqrt ε) / (1 + s)) =
        Real.sqrt ε * log2 (1 / ε) * (((1 - γ) / η) * (2 * C_b / (1 + s))) by ring]
    · linarith
    · have hmul := mul_le_mul_of_nonneg_right hγ_top_ev hε0.le
      have hrpow : ε ^ (-γ) / log2 (1 / ε) * ε = ε ^ (1 - γ) / log2 (1 / ε) := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add_one hε0.ne', show -γ + 1 = 1 - γ by ring]
      rw [hrpow] at hmul
      have hdiv : 2 * ε ≤ (ε ^ (1 - γ) / log2 (1 / ε)) / ((2 * l) * 16 * ((1 - γ) / η)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc 2 * ε
          ≤ (ε ^ (1 - γ) / log2 (1 / ε)) / ((2 * l) * 16 * ((1 - γ) / η)) := hdiv
        _ = (1 / 16 * ε ^ (1 - γ) / (2 * l)) / ((1 - γ) / η * log2 (1 / ε)) := by
            field_simp [hlog_pos.ne', hl.ne', hη_pos.ne', (show 1 - γ ≠ 0 by linarith)]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hε_ev
  obtain ⟨rε, hrε_pos, hrε⟩ := hε_ev
  refine ⟨rε / 2, by positivity, ?_⟩
  -- Step 4: Instantiate `agTower_converse_three_region` for all valid `ε, m, k`
  intro ε hε0 hε_le m k hm_ge hm_le _ hk_diff u F _ _ _ iso tower
  have hεp := hrε (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; linarith) hε0
  obtain ⟨_, hε_RGV, hε_half, hΔ_le, hΔ_half, hm_exp_le, h16_le1, hcoll_eps⟩ := hεp
  obtain ⟨hm4, hrm2_ge2, hr2m_lt1, hRGV_lt_r2m, hγQ_ev, hqbar_ev, hcont_ev, hsqrt1_ev, hsqrt2_ev, hκ_ev⟩ := hm₀ m hm_ge
  have hm1 : 1 ≤ m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_ge_rm2 : r * (m : ℝ) - 2 ≤ (k : ℝ) := by linarith [(abs_le.mp hk_diff).1]
  have hk_le_rm2 : (k : ℝ) ≤ r * (m : ℝ) + 2 := by linarith [(abs_le.mp hk_diff).2]
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hρ_lt1 : (k : ℝ) / (m : ℝ) < 1 := by
    rw [div_lt_one hmR_pos]
    have h1 : r * (m : ℝ) + 2 < (m : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hr2m_lt1 hmR_pos
      rw [add_mul, div_mul_cancel₀ _ hmR_pos.ne', one_mul] at hmul
      exact hmul
    linarith only [hk_le_rm2, h1]
  have hρ_pos : 0 < (k : ℝ) / (m : ℝ) := div_pos hk_pos hmR_pos
  have hρ_gt_RGV : RGV δ < (k : ℝ) / (m : ℝ) := by
    have h1 : r - 2 / (m : ℝ) ≤ (k : ℝ) / (m : ℝ) := by
      rw [sub_div' hmR_pos.ne']
      exact div_le_div_of_nonneg_right hk_ge_rm2 hmR_pos.le
    linarith only [hRGV_lt_r2m, h1]
  -- Outer rate `u = (RGV δ - ε) / (k / m)`
  have hu_ge : RGV δ / 2 ≤ u := by
    dsimp only [u]
    calc RGV δ / 2 ≤ (RGV δ - ε) / 1 := by linarith only [hε_RGV]
      _ ≤ (RGV δ - ε) / ((k : ℝ) / (m : ℝ)) :=
          div_le_div_of_nonneg_left (by linarith only [hε_RGV, hRGV_pos]) hρ_pos hρ_lt1.le
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hu1 : u < 1 := by
    dsimp only [u]
    rw [div_lt_one hρ_pos]
    linarith only [hρ_gt_RGV, hε0]
  -- Field size `Q = 2^k` and genus ratio `γ_Q`
  let Q := (2 : ℝ) ^ k
  have hQeq : (Fintype.card F : ℝ) = Q := by
    dsimp only [Q]
    have hCard : Fintype.card F = 2 ^ k := by
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast hCard
  have hQ0 : 0 < Q := by dsimp [Q]; positivity
  have hQ_ge_rm2 : (2 : ℝ) ^ (r * (m : ℝ) - 2) ≤ Q := by
    dsimp only [Q]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge_rm2
  let γQ := (Real.sqrt Q - 1)⁻¹
  have hγQ_le : γQ ≤ (Real.sqrt ((2 : ℝ) ^ (r * (m : ℝ) - 2)) - 1)⁻¹ := by
    have hbase_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (r * (m : ℝ) - 2) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (r * (m : ℝ) - 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hrm2_ge2
    have hsqrt_gt1 : 1 < Real.sqrt ((2 : ℝ) ^ (r * (m : ℝ) - 2)) := by
      have : (2 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ (r * (m : ℝ) - 2)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      linarith
    exact inv_anti₀ (sub_pos.mpr hsqrt_gt1) (sub_le_sub_right (Real.sqrt_le_sqrt hQ_ge_rm2) 1)
  have hγQ_lt_RGV : γQ < RGV δ / 8 := lt_of_le_of_lt hγQ_le (lt_of_lt_of_le hγQ_ev (min_le_left _ _))
  have hγQ_lt_u0η : γQ < u₀ * (η / 4) := lt_of_le_of_lt hγQ_le (lt_of_lt_of_le hγQ_ev (min_le_right _ _))
  have hγQ_half : γQ < u / 2 := by linarith only [hγQ_lt_RGV, hu_ge, hRGV_pos]
  have huγ_ge_u0 : u₀ ≤ u - γQ := by dsimp [u₀]; linarith only [hγQ_lt_RGV, hu_ge]
  -- Tilt window `[s_lo, s_hi]` with `Δ = C_b * √ε ≤ Δ₀`
  let Δ := C_b * Real.sqrt ε
  have hΔ_pos : 0 < Δ := mul_pos hC_b (Real.sqrt_pos.mpr hε0)
  let s_lo := s - Δ
  let s_hi := s + Δ
  have hslo_mem : s_lo ∈ Set.Ioo (0 : ℝ) 1 :=
    (hIcc_prop s_lo (by dsimp [s_lo, Δ]; linarith only [hΔ_le]) (by dsimp [s_lo]; linarith only [hΔ_pos, hΔ₀_pos])).1
  have hshi_mem : s_hi ∈ Set.Ioo (0 : ℝ) 1 :=
    (hIcc_prop s_hi (by dsimp [s_hi]; linarith only [hΔ_pos, hΔ₀_pos]) (by dsimp [s_hi, Δ]; linarith only [hΔ_le])).1
  have hslo0 : 0 < s_lo := hslo_mem.1
  have hslo_lt : s_lo < 1 - 2 * δ := by dsimp [s_lo, s]; linarith only [hΔ_pos]
  have hshi_gt : 1 - 2 * δ < s_hi := by dsimp [s_hi, s]; linarith only [hΔ_pos]
  have hshi1 : s_hi < 1 := hshi_mem.2
  -- `qbar = 4 * 2^(-m * η / 2)`
  let qbar := 4 * (2 : ℝ) ^ (-(m : ℝ) * η / 2)
  have hqbar0 : 0 < qbar := by dsimp [qbar]; positivity
  have hqbar_lt : qbar < u / 2 := lt_of_lt_of_le hqbar_ev (by linarith only [hu_ge])
  have hqbar_ge : (Q * UParam m s_hi)⁻¹ ≤ qbar := by
    have hlog_hi : η / 2 ≤ r - log2 (1 + s_hi) :=
      (hIcc_prop s_hi (by dsimp [s_hi]; linarith only [hΔ_pos, hΔ₀_pos]) (by dsimp [s_hi, Δ]; linarith only [hΔ_le])).2.1
    have h1 : (Q * UParam m s_hi)⁻¹ = (1 + s_hi) ^ m / Q := by
      dsimp only [UParam]; field_simp [hQ0.ne']
    rw [h1]
    have h2 : (1 + s_hi) ^ m = (2 : ℝ) ^ ((m : ℝ) * log2 (1 + s_hi)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), log2]
      have heq : Real.log 2 * ((m : ℝ) * (Real.log (1 + s_hi) / Real.log 2)) =
          (m : ℝ) * Real.log (1 + s_hi) := by field_simp [hl.ne']
      rw [heq, mul_comm, Real.exp_mul, Real.exp_log (by linarith only [hshi_mem.1]), Real.rpow_natCast]
    have h3 : (1 + s_hi) ^ m / Q ≤ (1 + s_hi) ^ m / (2 : ℝ) ^ (r * (m : ℝ) - 2) :=
      div_le_div_of_nonneg_left (pow_nonneg (by linarith only [hshi_mem.1]) m) (by positivity) hQ_ge_rm2
    rw [h2, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)] at h3
    have hexp : (m : ℝ) * log2 (1 + s_hi) - (r * (m : ℝ) - 2) ≤ 2 + (-(m : ℝ) * η / 2) := by
      nlinarith only [hlog_hi, hmR_pos]
    have h4 : (2 : ℝ) ^ ((m : ℝ) * log2 (1 + s_hi) - (r * (m : ℝ) - 2)) ≤
        (2 : ℝ) ^ (2 + (-(m : ℝ) * η / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have h5 : (2 : ℝ) ^ (2 + (-(m : ℝ) * η / 2)) = qbar := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num [qbar]
    rw [h2]; linarith only [h3, h4, h5]
  -- Contraction `Q^γQ * (e * qbar / (u - γQ))^(u - γQ) < 1`
  have hcontract : Q ^ γQ * (Real.exp 1 * qbar / (u - γQ)) ^ (u - γQ) < 1 := by
    have huγ_pos : 0 < u - γQ := lt_of_lt_of_le hu₀_pos huγ_ge_u0
    have hratio : Real.exp 1 * qbar / (u - γQ) ≤ (2 : ℝ) ^ (-(m : ℝ) * η / 4) := by
      calc Real.exp 1 * qbar / (u - γQ)
          ≤ Real.exp 1 * qbar / u₀ :=
            div_le_div_of_nonneg_left (by positivity) hu₀_pos huγ_ge_u0
        _ ≤ (2 : ℝ) ^ (-(m : ℝ) * η / 4) := hcont_ev
    have h1 : Q ^ γQ * (Real.exp 1 * qbar / (u - γQ)) ^ (u - γQ) ≤
        Q ^ γQ * ((2 : ℝ) ^ (-(m : ℝ) * η / 4)) ^ (u - γQ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hratio huγ_pos.le) (Real.rpow_nonneg hQ0.le _)
    refine h1.trans_lt ?_
    have hQγ_eq : Q ^ γQ = (2 : ℝ) ^ ((k : ℝ) * γQ) := by
      dsimp only [Q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hbase_eq : ((2 : ℝ) ^ (-(m : ℝ) * η / 4)) ^ (u - γQ) =
        (2 : ℝ) ^ (-(m : ℝ) * (η / 4) * (u - γQ)) := by
      rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hQγ_eq, hbase_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    have hkm : (k : ℝ) < (m : ℝ) := (div_lt_one hmR_pos).mp hρ_lt1
    have hγQ0 : 0 ≤ γQ := by
      have hQ4 : (4 : ℝ) ≤ Q := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (r * (m : ℝ) - 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hrm2_ge2
          _ ≤ Q := hQ_ge_rm2
      exact inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith)))
    have hprod1 : (k : ℝ) * γQ ≤ (m : ℝ) * γQ := mul_le_mul_of_nonneg_right hkm.le hγQ0
    have hprod2 : (m : ℝ) * γQ < (m : ℝ) * (u₀ * (η / 4)) := mul_lt_mul_of_pos_left hγQ_lt_u0η hmR_pos
    have hprod3 : (m : ℝ) * (u₀ * (η / 4)) ≤ (m : ℝ) * ((u - γQ) * (η / 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huγ_ge_u0 (by positivity)) hmR_pos.le
    linarith only [hprod1, hprod2, hprod3]
  -- Rate identities
  have hku : (k : ℝ) / (m : ℝ) * u = RGV δ - ε := mul_div_cancel₀ _ hρ_pos.ne'
  have hBopt : Bdelta δ (1 - 2 * δ) = -RGV δ := Bdelta_at_opt hδ0 hδ1
  have hrate : -ε ≤ (k : ℝ) / (m : ℝ) * u + Bdelta δ (1 - 2 * δ) := by rw [hku, hBopt]; linarith only
  have hzero_rate : ε / 2 < (k : ℝ) / (m : ℝ) * u := by rw [hku]; linarith only [hε_RGV, hε0]
  -- Curvature bounds `hB_left` and `hB_hi`
  have hB_quad : ∀ s' : ℝ, 0 < s' → s' < 1 → Δ ≤ |s' - s| →
      2 * ε ≤ Bdelta δ s' - Bdelta δ s := by
    intro s' hs'0 hs'1 hdist
    have h1 := Bdelta_sub_opt_ge hδ0 hδ1 hs'0.le hs'1
    have hsq : Δ ^ 2 ≤ (s' - s) ^ 2 := by
      rw [← sq_abs (s' - s)]
      exact pow_le_pow_left₀ hΔ_pos.le hdist 2
    have hΔsq : Δ ^ 2 = (4 * l / (1 - s ^ 2)) * ε := by
      dsimp only [Δ, C_b]
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hε0.le]
    have h2 : (1 - s ^ 2) / (2 * l) * Δ ^ 2 = 2 * ε := by
      rw [hΔsq]; field_simp [hl.ne', h1s2.ne']; ring
    calc 2 * ε = (1 - s ^ 2) / (2 * l) * Δ ^ 2 := h2.symm
      _ ≤ (1 - s ^ 2) / (2 * l) * (s' - s) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ Bdelta δ s' - Bdelta δ s := h1
  have hB_left : ∀ s' : ℝ, 0 < s' → s' ≤ s_lo → 2 * ε ≤ Bdelta δ s' - Bdelta δ (1 - 2 * δ) := by
    intro s' hs'0 hs'lo
    apply hB_quad s' hs'0 (lt_trans (lt_of_le_of_lt hs'lo hslo_lt) hs1)
    rw [abs_of_nonpos (by dsimp [s_lo] at hs'lo; linarith)]
    dsimp [s_lo] at hs'lo; linarith
  have hB_hi : 2 * ε ≤ Bdelta δ s_hi - Bdelta δ (1 - 2 * δ) := by
    apply hB_quad s_hi (lt_trans hslo0 (lt_trans hslo_lt hshi_gt)) hshi1
    rw [abs_of_nonneg (by dsimp [s_hi]; linarith)]
    dsimp [s_hi]; linarith
  -- Collision bound `hcoll_mid` via Proposition 1 (`prop1_collision_tail`) + Chebyshev + Chernoff KL
  have hcoll_mid : ∀ (G : Matrix (Fin k) (Fin m) (ZMod 2)),
      Function.Injective (innerEncode G) →
      ∀ s' : ℝ, s_lo ≤ s' → s' ≤ s_hi → 2 * ε ≤ log2 (1 + EsVal G s') / (m : ℝ) := by
    intro G _ s' hs'lo hs'hi
    have hs'_Icc := hIcc_prop s'
      (by dsimp [s_lo, Δ] at hs'lo ⊢; linarith only [hs'lo, hΔ_le])
      (by dsimp [s_hi, Δ] at hs'hi ⊢; linarith only [hs'hi, hΔ_le])
    obtain ⟨⟨hs'0, hs'1⟩, hη_s', hκ_s', hdiff_s', hp2_lo_s', hp1_hi_s'⟩ := hs'_Icc
    obtain ⟨_, _, _, _, hp2_pos, hp2_lt_p1, hp1_lt_half⟩ := prop1_algebraic_ids hs'0 hs'1
    have hp1_pos : 0 < collP1 s' := lt_trans hp2_pos hp2_lt_p1
    have hp1_lt1 : collP1 s' < 1 := by linarith only [hp1_lt_half]
    have hp2_lt1 : collP2 s' < 1 := by linarith only [hp2_lt_p1, hp1_lt1]
    -- Set `L = ⌊collP1 s' * m - √m⌋₊`
    have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR_pos
    have harg_pos : 0 < collP1 s' * (m : ℝ) - Real.sqrt (m : ℝ) := by
      have h1 : 2 / Real.sqrt (m : ℝ) < collP1 s' := by linarith only [hsqrt1_ev, hdiff_s', hp2_pos]
      have h2 := (div_lt_iff₀ hsqrtm_pos).mp h1
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hmR_pos.le
      have h3 : 2 * Real.sqrt (m : ℝ) < collP1 s' * (m : ℝ) := by
        calc 2 * Real.sqrt (m : ℝ)
            < (collP1 s' * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) :=
              mul_lt_mul_of_pos_right h2 hsqrtm_pos
          _ = collP1 s' * (m : ℝ) := by rw [mul_assoc, hsq]
      linarith only [h3, hsqrtm_pos]
    let L : ℕ := ⌊collP1 s' * (m : ℝ) - Real.sqrt (m : ℝ)⌋₊
    have hL_le_arg : (L : ℝ) ≤ collP1 s' * (m : ℝ) - Real.sqrt (m : ℝ) := Nat.floor_le harg_pos.le
    have harg_lt_L1 : collP1 s' * (m : ℝ) - Real.sqrt (m : ℝ) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hLm : L ≤ m := by
      have : (L : ℝ) ≤ (m : ℝ) := by nlinarith only [hL_le_arg, hp1_lt1, hmR_pos, hsqrtm_pos]
      exact_mod_cast this
    -- Bounds on `q = L / m`: `collP1 s' - 2 / √m < q ≤ collP1 s' - 1 / √m`
    let q : ℝ := (L : ℝ) / (m : ℝ)
    have hq_le : q ≤ collP1 s' - 1 / Real.sqrt (m : ℝ) := by
      dsimp only [q]
      rw [div_le_iff₀ hmR_pos]
      have hdiv : (1 / Real.sqrt (m : ℝ)) * (m : ℝ) = Real.sqrt (m : ℝ) := by
        rw [one_div_mul_eq_div, div_eq_iff hsqrtm_pos.ne', Real.mul_self_sqrt hmR_pos.le]
      have hring : (collP1 s' - 1 / Real.sqrt (m : ℝ)) * (m : ℝ) =
        collP1 s' * (m : ℝ) - (1 / Real.sqrt (m : ℝ)) * (m : ℝ) := by ring
      linarith only [hL_le_arg, hdiv, hring]
    have hq_ge : collP1 s' - 2 / Real.sqrt (m : ℝ) < q := by
      dsimp only [q]
      rw [lt_div_iff₀ hmR_pos]
      have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hm4)
      have hdiv : (2 / Real.sqrt (m : ℝ)) * (m : ℝ) = 2 * Real.sqrt (m : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_iff hsqrtm_pos.ne']
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hmR_pos.le
        linarith only [hsq]
      have hring : (collP1 s' - 2 / Real.sqrt (m : ℝ)) * (m : ℝ) =
        collP1 s' * (m : ℝ) - (2 / Real.sqrt (m : ℝ)) * (m : ℝ) := by ring
      linarith only [harg_lt_L1, hsqrt_ge2, hdiv, hring]
    have hq_gt_p2 : collP2 s' < q := by linarith only [hq_ge, hsqrt1_ev, hdiff_s']
    have hq_lt1 : q < 1 := by
      have hpos : 0 < 1 / Real.sqrt (m : ℝ) := one_div_pos.mpr hsqrtm_pos
      linarith only [hq_le, hp1_lt1, hpos]
    -- 1. Chebyshev lower bound: `binTailGe m (collP1 s') L ≥ 3/4`
    have htail1 : (3 / 4 : ℝ) ≤ binTailGe m (collP1 s') L := by
      have hcheb := binTailGe_chebyshev_lower hp1_pos.le hp1_lt1.le hLm (by linarith only [hL_le_arg, hsqrtm_pos])
      have hdiff_ge : Real.sqrt (m : ℝ) ≤ (m : ℝ) * collP1 s' - (L : ℝ) := by linarith only [hL_le_arg]
      have hsq : (m : ℝ) ≤ ((m : ℝ) * collP1 s' - (L : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ hsqrtm_pos.le hdiff_ge 2
        rwa [Real.sq_sqrt hmR_pos.le] at this
      have hp1_prod : collP1 s' * (1 - collP1 s') ≤ 1 / 4 := by
        nlinarith only [sq_nonneg (collP1 s' - 1 / 2)]
      have hfrac : (m : ℝ) * collP1 s' * (1 - collP1 s') / ((m : ℝ) * collP1 s' - (L : ℝ)) ^ 2 ≤ 1 / 4 := by
        calc (m : ℝ) * collP1 s' * (1 - collP1 s') / ((m : ℝ) * collP1 s' - (L : ℝ)) ^ 2
            ≤ (m : ℝ) * (1 / 4) / (m : ℝ) :=
              div_le_div₀ (by positivity) (by nlinarith only [hp1_prod, hmR_pos]) hmR_pos hsq
          _ = 1 / 4 := by field_simp [hmR_pos.ne']
      linarith only [hcheb, hfrac]
    -- 2. Chernoff KL upper bound: `binTailGe m (collP2 s') L ≤ (1/16) * (1 + s')^m / Q`
    have htail2 : binTailGe m (collP2 s') L ≤ (1 / 16 : ℝ) * ((1 + s') ^ m / Q) := by
      have hchern := binTailGe_chernoff_kl hp2_pos hq_gt_p2 hq_lt1
      -- Lipschitz bound: `|binKL q (collP2 s') - binKL (collP1 s') (collP2 s')| ≤ M_KL * (2 / √m) ≤ κ₁ / 2`
      have hp2_in : a_kl ≤ collP2 s' ∧ collP2 s' ≤ 1 - a_kl := by
        constructor
        · exact (min_le_left _ _).trans hp2_lo_s'
        · have hmin : a_kl ≤ (1 - collP1 s) / 4 := min_le_right _ _
          linarith only [hmin, hp2_lt_p1, hp1_hi_s', hp1_s_lt_half]
      have hp1_in : a_kl ≤ collP1 s' ∧ collP1 s' ≤ 1 - a_kl := by
        constructor
        · exact hp2_in.1.trans hp2_lt_p1.le
        · have hmin : a_kl ≤ (1 - collP1 s) / 4 := min_le_right _ _
          linarith only [hmin, hp1_hi_s', hp1_s_lt_half]
      have hq_in : a_kl ≤ q ∧ q ≤ 1 - a_kl := by
        constructor
        · exact hp2_in.1.trans hq_gt_p2.le
        · have hpos : 0 < 1 / Real.sqrt (m : ℝ) := one_div_pos.mpr hsqrtm_pos
          exact (by linarith only [hq_le, hpos] : q ≤ collP1 s').trans hp1_in.2
      have hlip := binKL_lipschitz_left ha_kl_pos ha_kl_half hp2_in.1 hp2_in.2 hq_in.1 hq_in.2 hp1_in.1 hp1_in.2
      have hdist_q : |q - collP1 s'| ≤ 2 / Real.sqrt (m : ℝ) := by
        have hpos : 0 < 1 / Real.sqrt (m : ℝ) := one_div_pos.mpr hsqrtm_pos
        rw [abs_le]; constructor <;> linarith only [hq_ge, hq_le, hpos]
      have hKL_ge : (r - log2 (1 + s')) + κ₁ / 2 ≤ binKL q (collP2 s') := by
        have h1 : binKL (collP1 s') (collP2 s') - M_KL * (2 / Real.sqrt (m : ℝ)) ≤ binKL q (collP2 s') := by
          have hlip1 := (abs_le.mp hlip).1
          have h2 : M_KL * |q - collP1 s'| ≤ M_KL * (2 / Real.sqrt (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hdist_q hM_KL_nn
          linarith only [hlip1, h2]
        have h2 : M_KL * (2 / Real.sqrt (m : ℝ)) = 2 * M_KL / Real.sqrt (m : ℝ) := by ring
        linarith only [h1, h2, hκ_s', hsqrt2_ev]
      have hexp_le : -(m : ℝ) * binKL q (collP2 s') ≤
          -(m : ℝ) * (r - log2 (1 + s')) + (-(m : ℝ) * κ₁ / 2) := by
        nlinarith only [hKL_ge, hmR_pos]
      have hpow_le : (2 : ℝ) ^ (-(m : ℝ) * binKL q (collP2 s')) ≤
          (2 : ℝ) ^ (-(m : ℝ) * (r - log2 (1 + s'))) * (2 : ℝ) ^ (-(m : ℝ) * κ₁ / 2) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      have h1s_eq : (2 : ℝ) ^ (-(m : ℝ) * (r - log2 (1 + s'))) = (1 + s') ^ m / (2 : ℝ) ^ (r * (m : ℝ)) := by
        have h1 : -(m : ℝ) * (r - log2 (1 + s')) = (m : ℝ) * log2 (1 + s') - r * (m : ℝ) := by ring
        rw [h1, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), log2]
        have heq : Real.log 2 * ((m : ℝ) * (Real.log (1 + s') / Real.log 2)) =
            (m : ℝ) * Real.log (1 + s') := by field_simp [hl.ne']
        rw [heq, mul_comm, Real.exp_mul, Real.exp_log (by linarith only [hs'0]), Real.rpow_natCast]
      have hQ_le_4 : Q ≤ 4 * (2 : ℝ) ^ (r * (m : ℝ)) := by
        dsimp only [Q]
        rw [← Real.rpow_natCast]
        calc (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ (r * (m : ℝ) + 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le_rm2
          _ = 4 * (2 : ℝ) ^ (r * (m : ℝ)) := by
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num; ring
      have hdiv_le : (1 + s') ^ m / (2 : ℝ) ^ (r * (m : ℝ)) ≤ 4 * ((1 + s') ^ m / Q) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hQ0]
        calc (1 + s') ^ m * Q ≤ (1 + s') ^ m * (4 * (2 : ℝ) ^ (r * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hQ_le_4 (pow_nonneg (by linarith only [hs'0]) m)
          _ = 4 * (1 + s') ^ m * (2 : ℝ) ^ (r * (m : ℝ)) := by ring
      calc binTailGe m (collP2 s') L
          ≤ (2 : ℝ) ^ (-(m : ℝ) * binKL q (collP2 s')) := hchern
        _ ≤ (2 : ℝ) ^ (-(m : ℝ) * (r - log2 (1 + s'))) * (2 : ℝ) ^ (-(m : ℝ) * κ₁ / 2) := hpow_le
        _ ≤ (2 : ℝ) ^ (-(m : ℝ) * (r - log2 (1 + s'))) * (1 / 64) :=
            mul_le_mul_of_nonneg_left hκ_ev (by positivity)
        _ = ((1 + s') ^ m / (2 : ℝ) ^ (r * (m : ℝ))) * (1 / 64) := by rw [h1s_eq]
        _ ≤ (4 * ((1 + s') ^ m / Q)) * (1 / 64) := mul_le_mul_of_nonneg_right hdiv_le (by norm_num)
        _ = (1 / 16 : ℝ) * ((1 + s') ^ m / Q) := by ring
    -- 3. Combine Proposition 1: `EsVal G s' ≥ (1/2) * (1 + s')^m / Q ≥ (1/16) * ε^(1 - γ)`
    have hprop1 := prop1_collision_tail G hs'0 hs'1 hLm
    have hE_ge_half : (1 / 2 : ℝ) * ((1 + s') ^ m / Q) ≤ EsVal G s' := by
      have hsq : (9 / 16 : ℝ) ≤ (binTailGe m (collP1 s') L) ^ 2 := by nlinarith only [htail1]
      have hterm1 : (9 / 16 : ℝ) * ((1 + s') ^ m / Q) ≤
          (binTailGe m (collP1 s') L) ^ 2 * ((1 + s') ^ m / (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hsq (div_nonneg (pow_nonneg (by linarith only [hs'0]) m) hQ0.le)
      linarith only [hprop1, hterm1, htail2]
    -- `((1 + s') / (1 + s))^m ≥ 1/2`
    have hratio_m : (1 / 2 : ℝ) ≤ ((1 + s') / (1 + s)) ^ m := by
      have hbase_ge : 1 - Δ / (1 + s) ≤ (1 + s') / (1 + s) := by
        rw [sub_div' (show 1 + s ≠ 0 by linarith only [hs0])]
        apply div_le_div_of_nonneg_right _ (by linarith only [hs0])
        dsimp [s_lo] at hs'lo; linarith only [hs'lo]
      have hbase_pos : 0 < 1 - Δ / (1 + s) := by dsimp [Δ]; linarith only [hΔ_half]
      have hlog_ge : -(2 * Δ / (1 + s)) ≤ Real.log (1 - Δ / (1 + s)) := by
        set u_t := Δ / (1 + s)
        have hu_t_le : u_t ≤ 1 / 2 := hΔ_half
        have hu_t_lt1 : 0 < 1 - u_t := by linarith only [hu_t_le]
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_t_lt1)
        rw [Real.log_inv] at h1
        have h2 : (1 - u_t)⁻¹ - 1 = u_t / (1 - u_t) := by
          field_simp [hu_t_lt1.ne']; ring
        have h3 : u_t / (1 - u_t) ≤ 2 * u_t := by
          rw [div_le_iff₀ hu_t_lt1]
          have hu_t_nn : 0 ≤ u_t := div_nonneg hΔ_pos.le (by linarith only [hs0])
          nlinarith only [hu_t_le, hu_t_nn]
        have h4 : 2 * Δ / (1 + s) = 2 * u_t := by dsimp only [u_t]; ring
        rw [h4]
        linarith only [h1, h2, h3]
      have hexp_ge : -l ≤ (m : ℝ) * Real.log (1 - Δ / (1 + s)) := by
        calc -l ≤ -((((1 - γ) / η) * log2 (1 / ε)) * (2 * Δ / (1 + s))) := by
              dsimp only [Δ]; linarith only [hm_exp_le]
          _ ≤ -((m : ℝ) * (2 * Δ / (1 + s))) := by
              have h2Δ_nn : 0 ≤ 2 * Δ / (1 + s) :=
                div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΔ_pos.le) (by linarith only [hs0])
              have hle := mul_le_mul_of_nonneg_right hm_le h2Δ_nn
              dsimp only [η] at hle ⊢
              linarith only [hle]
          _ = (m : ℝ) * (-(2 * Δ / (1 + s))) := by ring
          _ ≤ (m : ℝ) * Real.log (1 - Δ / (1 + s)) := mul_le_mul_of_nonneg_left hlog_ge hmR_pos.le
      calc (1 / 2 : ℝ) = Real.exp (-l) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
        _ ≤ Real.exp ((m : ℝ) * Real.log (1 - Δ / (1 + s))) := Real.exp_le_exp.mpr hexp_ge
        _ = (1 - Δ / (1 + s)) ^ m := by
            rw [mul_comm, Real.exp_mul, Real.exp_log hbase_pos, Real.rpow_natCast]
        _ ≤ ((1 + s') / (1 + s)) ^ m := pow_le_pow_left₀ hbase_pos.le hbase_ge m
    -- `(1 + s)^m / Q ≥ (1/4) * 2^(-η * m) ≥ (1/4) * ε^(1 - γ)`
    have h1s_Q : (1 / 4 : ℝ) * ε ^ (1 - γ) ≤ (1 + s) ^ m / Q := by
      have hQ_le_4 : Q ≤ 4 * (2 : ℝ) ^ (r * (m : ℝ)) := by
        dsimp only [Q]
        rw [← Real.rpow_natCast]
        calc (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ (r * (m : ℝ) + 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le_rm2
          _ = 4 * (2 : ℝ) ^ (r * (m : ℝ)) := by
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num; ring
      have h1s_pow : (1 + s) ^ m = (2 : ℝ) ^ ((m : ℝ) * rCrit δ) := by
        rw [hrcrit_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), log2]
        have heq : Real.log 2 * ((m : ℝ) * (Real.log (1 + s) / Real.log 2)) =
            (m : ℝ) * Real.log (1 + s) := by field_simp [hl.ne']
        rw [heq, mul_comm, Real.exp_mul, Real.exp_log (by linarith only [hs0]), Real.rpow_natCast]
      have hηm_le : η * (m : ℝ) ≤ (1 - γ) * log2 (1 / ε) := by
        have hle := mul_le_mul_of_nonneg_left hm_le hη_pos.le
        have heq : η * (((1 - γ) / η) * log2 (1 / ε)) = (1 - γ) * log2 (1 / ε) := by
          field_simp [hη_pos.ne']
        linarith only [hle, heq]
      have h2_ge : ε ^ (1 - γ) ≤ (2 : ℝ) ^ (-(η * (m : ℝ))) := by
        have heps_eq : ε ^ (1 - γ) = (2 : ℝ) ^ (-((1 - γ) * log2 (1 / ε))) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hε0,
            log2, one_div, Real.log_inv]
          congr 1; field_simp [hl.ne']
        rw [heps_eq]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hηm_le])
      calc (1 / 4 : ℝ) * ε ^ (1 - γ)
          ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(η * (m : ℝ))) := mul_le_mul_of_nonneg_left h2_ge (by norm_num)
        _ = (2 : ℝ) ^ ((m : ℝ) * rCrit δ) / (4 * (2 : ℝ) ^ (r * (m : ℝ))) := by
            rw [mul_comm (4 : ℝ), ← div_div, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            have : (m : ℝ) * rCrit δ - r * (m : ℝ) = -(η * (m : ℝ)) := by dsimp [η]; ring
            rw [this]; ring
        _ = (1 + s) ^ m / (4 * (2 : ℝ) ^ (r * (m : ℝ))) := by rw [h1s_pow]
        _ ≤ (1 + s) ^ m / Q := div_le_div_of_nonneg_left (pow_nonneg (by linarith only [hs0]) m) hQ0 hQ_le_4
    have hE_ge_eps : (1 / 16 : ℝ) * ε ^ (1 - γ) ≤ EsVal G s' := by
      have hprod : (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ε ^ (1 - γ)) ≤
          ((1 + s') / (1 + s)) ^ m * ((1 + s) ^ m / Q) :=
        mul_le_mul hratio_m h1s_Q (by positivity) (by positivity)
      have heq : ((1 + s') / (1 + s)) ^ m * ((1 + s) ^ m / Q) = (1 + s') ^ m / Q := by
        rw [div_pow]; field_simp [pow_ne_zero m (show 1 + s ≠ 0 by linarith only [hs0]), hQ0.ne']
      rw [heq] at hprod
      linarith only [hE_ge_half, hprod]
    -- 4. Convert to `log2 (1 + EsVal G s') / m ≥ 2 * ε`
    have hlogE : (1 / 16 : ℝ) * ε ^ (1 - γ) / (2 * l) ≤ log2 (1 + EsVal G s') := by
      have h1 := half_le_log_one_add (by positivity : (0 : ℝ) ≤ (1 / 16 : ℝ) * ε ^ (1 - γ)) h16_le1
      have h2 := Real.log_le_log (by positivity)
        (show 1 + (1 / 16 : ℝ) * ε ^ (1 - γ) ≤ 1 + EsVal G s' by linarith only [hE_ge_eps])
      rw [log2, ← div_div]
      exact div_le_div_of_nonneg_right (h1.trans h2) hl.le
    have hnum_nn : 0 ≤ (1 / 16 : ℝ) * ε ^ (1 - γ) / (2 * l) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hε0.le _)) (mul_nonneg (by norm_num) hl.le)
    have hdiv : ((1 / 16 : ℝ) * ε ^ (1 - γ) / (2 * l)) / (((1 - γ) / η) * log2 (1 / ε)) ≤
        log2 (1 + EsVal G s') / (m : ℝ) :=
      div_le_div₀ (hnum_nn.trans hlogE) hlogE hmR_pos hm_le
    exact hcoll_eps.trans hdiv
  -- Invoke `agTower_converse_three_region`
  have hmain := agTower_converse_three_region hm1 iso tower hδ0 hδ1 hε0
    hslo0 hslo_lt hshi_gt hshi1 hu0 hu1
    (by simpa only [hQeq] using hγQ_half) hqbar0 hqbar_lt
    (by simpa only [hQeq] using hqbar_ge) (by simpa only [hQeq] using hcontract)
    hrate hzero_rate hB_left hB_hi hcoll_mid
  filter_upwards [hmain, tower.n_tendsto.eventually_gt_atTop 0] with i hi hni
  intro n K C G hInj s' hs'0 hs'1
  have hge := hi C G hInj s' hs'0 hs'1
  have hgt1 : 1 < (2 : ℝ) ^ (ε * ((n : ℝ) * (m : ℝ)) / 2) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  exact ⟨hge, lt_of_lt_of_le hgt1 hge⟩

/-- Contrapositive alphabet and blocklength lower bound of Theorem 4(b):
    if for arbitrarily large tower levels `i` some one-point AG code `C` and injective
    inner map `G` achieve `chernoffSum iso G C δ s' ≤ 1` at some `s' ∈ [0, 1)`, then
    `m > ((1 - γ) / η) * log2 (1 / ε)` and `Q > (1/4) * ε ^ (-r * (1 - γ) / η)`. -/
theorem theorem4b_alphabet_lower_bound
    {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hr_lo : rCrit δ < r) (hr_hi : r < binEnt (collP1 (1 - 2 * δ))) :
    let η := r - rCrit δ
    ∃ m₀ : ℕ, ∀ {γ : ℝ}, 0 < γ → γ < 1 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ {m k : ℕ}, m₀ ≤ m → Even k → |(k : ℝ) - r * (m : ℝ)| ≤ 2 →
          let u := (RGV δ - ε) / ((k : ℝ) / (m : ℝ))
          ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
            (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
            (∃ᶠ i in atTop,
              ∃ (C : AbstractAGCode F (tower.n i) ⌊u * (tower.n i : ℝ)⌋₊ (tower.g i))
                (G : Matrix (Fin k) (Fin m) (ZMod 2)),
                Function.Injective (innerEncode G) ∧
                ∃ s' : ℝ, 0 ≤ s' ∧ s' < 1 ∧ chernoffSum iso G C δ s' ≤ 1) →
            ((1 - γ) / η) * log2 (1 / ε) < (m : ℝ) ∧
            (1 / 4 : ℝ) * ε ^ (-r * (1 - γ) / η) < (Fintype.card F : ℝ) := by
  intro η
  obtain ⟨m₀, hm₀⟩ := theorem4b_constDelta_converse_tower.{v} hδ0 hδ1 hr_lo hr_hi
  refine ⟨m₀, fun {γ} hγ0 hγ1 => ?_⟩
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hm₀ hγ0 hγ1
  refine ⟨ε₀, hε₀_pos, fun {ε} hε0 hε_le {m k} hm_ge hk_even hk_diff F _ _ _ iso tower hfreq => ?_⟩
  have hη_pos : 0 < η := sub_pos.mpr hr_lo
  have hRGV_pos : 0 < RGV δ := RGV_pos_of_lt_half hδ0 hδ1
  have hr_pos : 0 < r := lt_trans (lt_trans hRGV_pos (sub_pos.mp (rCrit_identities hδ0 hδ1).2.1)) hr_lo
  have hm_gt : ((1 - γ) / η) * log2 (1 / ε) < (m : ℝ) := by
    by_contra hm_le
    push Not at hm_le
    have hev := hε₀ hε0 hε_le hm_ge hm_le hk_even hk_diff F iso tower
    have hcontra := hfreq.and_eventually hev
    obtain ⟨i, ⟨C, G, hInj, s', hs'0, hs'1, hle1⟩, hgt1⟩ := hcontra.exists
    linarith [(hgt1 C G hInj s' hs'0 hs'1).2]
  refine ⟨hm_gt, ?_⟩
  have hQeq : (Fintype.card F : ℝ) = (2 : ℝ) ^ k := by
    have hCard : Fintype.card F = 2 ^ k := by
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast hCard
  rw [hQeq, ← Real.rpow_natCast]
  have hk_ge : r * (m : ℝ) - 2 ≤ (k : ℝ) := by linarith [(abs_le.mp hk_diff).1]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heps_eq : (1 / 4 : ℝ) * ε ^ (-r * (1 - γ) / η) =
      (2 : ℝ) ^ (r * (((1 - γ) / η) * log2 (1 / ε)) - 2) := by
    have hpow : ε ^ (-r * (1 - γ) / η) = (2 : ℝ) ^ (r * (((1 - γ) / η) * log2 (1 / ε))) := by
      rw [Real.rpow_def_of_pos hε0, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        log2, one_div, Real.log_inv]
      congr 1; field_simp [hl.ne', hη_pos.ne']
    rw [hpow, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    norm_num; ring
  rw [heps_eq]
  have hexp_lt : r * (((1 - γ) / η) * log2 (1 / ε)) - 2 < (k : ℝ) := by
    have := mul_lt_mul_of_pos_left hm_gt hr_pos
    linarith
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``continuousOn_collParams, ``hasDerivAt_binKL_left,
      ``binKL_lipschitz_left, ``theorem4b_constDelta_converse_tower,
      ``theorem4b_alphabet_lower_bound] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
