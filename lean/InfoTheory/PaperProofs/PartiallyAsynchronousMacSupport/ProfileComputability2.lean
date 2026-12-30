import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileBound
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileComputability
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.WeakStarCompact

/-!
# Theorem 2(1, 2): Weak-* Upper Semicontinuity, General `α` Upper Bound, and Computable Sandwich

Completes Theorem 2 (`thm:profile-bound`):
1. `weakStar_binAvg_limit_le`: if `(p_k, q_k)` is any sequence of `PhaseProfile`s and
   `R_lim` satisfies `∀ J = [a, b] ⊂ (-α₀, α₀)`, `∀ ε > 0`, `∃ᶠ k, w(S) * (R_lim - ε) * (b - a) ≤ binAvg W S (p_k) (q_k) a b`,
   then `R_lim ≤ profileUpperBound W α w₁ w₂`.
2. `theorem2_upper_bound`: for ANY `α ∈ (0, 1)` (rational or irrational), `w₁, w₂ > 0`,
   `IsPartAsyncMacInfAchievable W α (w₁ * R) (w₂ * R) → R ≤ profileUpperBound W α w₁ w₂`.
3. `theorem2_upper_approx_sandwich`: the finite-dimensional bin-averaged upper bounds
   `U_t` dominate the phase-profile supremum and converge to it.
-/

open scoped BigOperators
open MeasureTheory Filter Topology
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### Weak-* Upper Semicontinuity of `binAvg` -/

private lemma pc2_intervalIntegrable_of_meas_bounded {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hbd : ∀ x, ‖f x‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  have hint : IntegrableOn f (Set.uIcc a b) volume :=
    IntegrableOn.of_bound measure_Icc_lt_top hf.aestronglyMeasurable C (ae_of_all _ hbd)
  exact hint.intervalIntegrable

private lemma pc2_tendsto_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- For a fixed coarse resolution `M₀ > 0`, if `cellAvgDist hM₀ (p k) → cellAvgDist hM₀ p*`
    and `cellAvgDist hM₀ (q k) → cellAvgDist hM₀ q*` coordinatewise, then
    `binAvg W S (cellAvgProfile hM₀ (p k)) (cellAvgProfile hM₀ (q k)) a b → binAvg W S (cellAvgProfile hM₀ p*) (cellAvgProfile hM₀ q*) a b`. -/
lemma tendsto_binAvg_cellAvg_of_weakStar [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (p : ℕ → PhaseProfile X₁) (q : ℕ → PhaseProfile X₂)
    (pstar : PhaseProfile X₁) (qstar : PhaseProfile X₂)
    (hp_lim : ∀ (x : X₁) (u : Fin M₀),
      Tendsto (fun k => (cellAvgDist hM₀ (p k) u).pmf x) atTop (𝓝 ((cellAvgDist hM₀ pstar u).pmf x)))
    (hq_lim : ∀ (x : X₂) (v : Fin M₀),
      Tendsto (fun k => (cellAvgDist hM₀ (q k) v).pmf x) atTop (𝓝 ((cellAvgDist hM₀ qstar v).pmf x)))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun k => binAvg W S (cellAvgProfile hM₀ (p k)) (cellAvgProfile hM₀ (q k)) a b) atTop
      (𝓝 (binAvg W S (cellAvgProfile hM₀ pstar) (cellAvgProfile hM₀ qstar) a b)) := by
  -- Use `macF_S_continuity_audenaert` uniformly over `(u, v) ∈ Fin M₀ × Fin M₀`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hba : b = a
  · subst hba; exact ⟨0, fun _ _ => by simp [binAvg, hε]⟩
  have hba_pos : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm (sub_ne_zero.mpr hba))
  let N_card : ℝ := ((Fintype.card X₁ * Fintype.card X₂ * Fintype.card Y : ℕ) : ℝ)
  have hcont_mod : Continuous (fun δ : ℝ => 4 * (binaryEntropy (2 * δ) + 2 * δ * log2 N_card)) :=
    continuous_const.mul ((continuous_binaryEntropy.comp (continuous_const.mul continuous_id)).add
      ((continuous_const.mul continuous_id).mul continuous_const))
  have hmod0 : 4 * (binaryEntropy (2 * 0) + 2 * 0 * log2 N_card) = 0 := by
    unfold binaryEntropy negPLogP log2; simp
  have hlim0 := hcont_mod.continuousAt (x := (0 : ℝ))
  rw [Metric.continuousAt_iff] at hlim0
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hlim0 (ε / (2 * (b - a))) (by positivity)
  let δ₀ : ℝ := min (1 / 4) (δ₁ / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have h2δ₀ : 2 * δ₀ ≤ 1 / 2 := by linarith [min_le_left (1 / 4) (δ₁ / 2)]
  have hmod_le : 4 * (binaryEntropy (2 * δ₀) + 2 * δ₀ * log2 N_card) ≤ ε / (2 * (b - a)) := by
    have hdist : dist δ₀ 0 < δ₁ := by rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀]; linarith [min_le_right (1 / 4) (δ₁ / 2)]
    have h := hδ₁_bound hdist
    rw [Real.dist_eq, hmod0, sub_zero, abs_of_nonneg (by
      have := InfoTheory.Known.binaryEntropy_nonneg (by positivity : 0 ≤ 2 * δ₀) (by linarith)
      have hN1 : (1 : ℝ) ≤ N_card := by
        dsimp [N_card]; exact_mod_cast Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) Fintype.card_pos
      have hlogN : 0 ≤ log2 N_card := div_nonneg (Real.log_nonneg hN1) (Real.log_pos (by norm_num)).le
      positivity)] at h
    exact h.le
  -- Choose `K` so that for all `k ≥ K` and all `u, v : Fin M₀`, `TV(p_k u, p* u) ≤ δ₀` and `TV(q_k v, q* v) ≤ δ₀`!
  have htv_p : ∀ u : Fin M₀, ∃ Ku : ℕ, ∀ k ≥ Ku, tvDistance (cellAvgDist hM₀ (p k) u) (cellAvgDist hM₀ pstar u) ≤ δ₀ := by
    intro u
    have hlim : Tendsto (fun k => tvDistance (cellAvgDist hM₀ (p k) u) (cellAvgDist hM₀ pstar u)) atTop (𝓝 0) := by
      unfold tvDistance
      have hsum : Tendsto (fun k => ∑ x : X₁, |(cellAvgDist hM₀ (p k) u).pmf x - (cellAvgDist hM₀ pstar u).pmf x|) atTop (𝓝 0) := by
        simpa using pc2_tendsto_finset_sum Finset.univ (fun x k => |(cellAvgDist hM₀ (p k) u).pmf x - (cellAvgDist hM₀ pstar u).pmf x|) (fun _ => 0)
          (fun x _ => by simpa [sub_self, abs_zero] using ((hp_lim x u).sub (tendsto_const_nhds (x := (cellAvgDist hM₀ pstar u).pmf x))).abs)
      simpa using hsum.const_mul (1 / 2 : ℝ)
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨Ku, hKu⟩ := hlim δ₀ hδ₀
    exact ⟨Ku, fun k hk => by
      have := hKu k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (tvDistance_nonneg _ _)] at this; exact this.le⟩
  have htv_q : ∀ v : Fin M₀, ∃ Kv : ℕ, ∀ k ≥ Kv, tvDistance (cellAvgDist hM₀ (q k) v) (cellAvgDist hM₀ qstar v) ≤ δ₀ := by
    intro v
    have hlim : Tendsto (fun k => tvDistance (cellAvgDist hM₀ (q k) v) (cellAvgDist hM₀ qstar v)) atTop (𝓝 0) := by
      unfold tvDistance
      have hsum : Tendsto (fun k => ∑ x : X₂, |(cellAvgDist hM₀ (q k) v).pmf x - (cellAvgDist hM₀ qstar v).pmf x|) atTop (𝓝 0) := by
        simpa using pc2_tendsto_finset_sum Finset.univ (fun x k => |(cellAvgDist hM₀ (q k) v).pmf x - (cellAvgDist hM₀ qstar v).pmf x|) (fun _ => 0)
          (fun x _ => by simpa [sub_self, abs_zero] using ((hq_lim x v).sub (tendsto_const_nhds (x := (cellAvgDist hM₀ qstar v).pmf x))).abs)
      simpa using hsum.const_mul (1 / 2 : ℝ)
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨Kv, hKv⟩ := hlim δ₀ hδ₀
    exact ⟨Kv, fun k hk => by
      have := hKv k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (tvDistance_nonneg _ _)] at this; exact this.le⟩
  choose Kp hKp using htv_p
  choose Kq hKq using htv_q
  refine ⟨max (Finset.univ.sup Kp) (Finset.univ.sup Kq), fun k hk => ?_⟩
  rw [Real.dist_eq]; unfold binAvg
  have hint1 := (continuous_profileIntegral W S (cellAvgProfile hM₀ (p k)) (cellAvgProfile hM₀ (q k))).intervalIntegrable (μ := volume) a b
  have hint2 := (continuous_profileIntegral W S (cellAvgProfile hM₀ pstar) (cellAvgProfile hM₀ qstar)).intervalIntegrable (μ := volume) a b
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hpt : ∀ δ : ℝ, |profileIntegral W S (cellAvgProfile hM₀ (p k)) (cellAvgProfile hM₀ (q k)) δ -
      profileIntegral W S (cellAvgProfile hM₀ pstar) (cellAvgProfile hM₀ qstar) δ| ≤ ε / (2 * (b - a)) := by
    intro δ; unfold profileIntegral
    have h1 : IntervalIntegrable (fun t => macF_S W S ((cellAvgProfile hM₀ (p k)).val t) ((cellAvgProfile hM₀ (q k)).val (t + δ))) volume 0 1 :=
      pc2_intervalIntegrable_of_meas_bounded (C := log2 (Fintype.card Y : ℝ) + 1)
        (measurable_macF_S_profile W S _ _ δ) (fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (macF_S_nonneg W S _ _)]
          linarith [macF_S_le_log2_card W S ((cellAvgProfile hM₀ (p k)).val t) ((cellAvgProfile hM₀ (q k)).val (t + δ))])
    have h2 : IntervalIntegrable (fun t => macF_S W S ((cellAvgProfile hM₀ pstar).val t) ((cellAvgProfile hM₀ qstar).val (t + δ))) volume 0 1 :=
      pc2_intervalIntegrable_of_meas_bounded (C := log2 (Fintype.card Y : ℝ) + 1)
        (measurable_macF_S_profile W S _ _ δ) (fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (macF_S_nonneg W S _ _)]
          linarith [macF_S_le_log2_card W S ((cellAvgProfile hM₀ pstar).val t) ((cellAvgProfile hM₀ qstar).val (t + δ))])
    rw [← intervalIntegral.integral_sub h1 h2]
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) ?_
    calc ∫ t in (0 : ℝ)..1, |macF_S W S ((cellAvgProfile hM₀ (p k)).val t) ((cellAvgProfile hM₀ (q k)).val (t + δ)) -
            macF_S W S ((cellAvgProfile hM₀ pstar).val t) ((cellAvgProfile hM₀ qstar).val (t + δ))|
        ≤ ∫ _t in (0 : ℝ)..1, (ε / (2 * (b - a))) := by
          refine intervalIntegral.integral_mono_on (by norm_num) (h1.sub h2).abs intervalIntegrable_const fun t _ => ?_
          have htp := hKp (stepIdx M₀ hM₀ t) k (le_trans (le_trans (Finset.le_sup (Finset.mem_univ _)) (le_max_left _ _)) hk)
          have htq := hKq (stepIdx M₀ hM₀ (t + δ)) k (le_trans (le_trans (Finset.le_sup (Finset.mem_univ _)) (le_max_right _ _)) hk)
          exact le_trans (macF_S_continuity_audenaert W S _ _ _ _ htp htq h2δ₀) hmod_le
      _ = ε / (2 * (b - a)) := by simp
  calc |∫ δ in a..b, (profileIntegral W S (cellAvgProfile hM₀ (p k)) (cellAvgProfile hM₀ (q k)) δ -
          profileIntegral W S (cellAvgProfile hM₀ pstar) (cellAvgProfile hM₀ qstar) δ)|
      ≤ ∫ δ in a..b, |profileIntegral W S (cellAvgProfile hM₀ (p k)) (cellAvgProfile hM₀ (q k)) δ -
          profileIntegral W S (cellAvgProfile hM₀ pstar) (cellAvgProfile hM₀ qstar) δ| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _δ in a..b, (ε / (2 * (b - a))) :=
        intervalIntegral.integral_mono_on hab (hint1.sub hint2).abs intervalIntegrable_const fun δ _ => hpt δ
    _ = (b - a) * (ε / (2 * (b - a))) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = ε / 2 := by field_simp [hba_pos.ne']
    _ < ε := by linarith

/-- Master weak-* upper semicontinuity lemma (used in both Theorem 2(1) general `α` and Theorem 2(2)):
    if `(p_k, q_k)` is a sequence of `PhaseProfile`s such that for every `S` and every closed interval
    `[a, b] ⊂ (-min α (1/2), min α (1/2))` with `a < b` and every `ε > 0`, eventually
    `weightSum S w₁ w₂ * (R - ε) * (b - a) ≤ binAvg W S (p k) (q k) a b`,
    then `R ≤ profileUpperBound W α w₁ w₂`. -/
theorem weakStar_binAvg_limit_le [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α w₁ w₂ R : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (p : ℕ → PhaseProfile X₁) (q : ℕ → PhaseProfile X₂)
    (hbin : ∀ (S : SubsetId) (a b : ℝ), -(min α (1 / 2)) < a → a < b → b < min α (1 / 2) →
      ∀ ε > 0, ∀ᶠ k in atTop, weightSum S w₁ w₂ * (R - ε) * (b - a) ≤ binAvg W S (p k) (q k) a b) :
    R ≤ profileUpperBound W α w₁ w₂ := by
  -- Extract a common weak-* convergent subsequence `(p (φ k), q (φ k)) → (pstar, qstar)`!
  obtain ⟨φ₁, pstar, hφ₁_mono, hφ₁_lim⟩ := exists_weakStar_subseq_phaseProfile p
  obtain ⟨φ₂, qstar, hφ₂_mono, hφ₂_lim⟩ := exists_weakStar_subseq_phaseProfile (fun k => q (φ₁ k))
  let φ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hp_lim : ∀ (x : X₁) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      Tendsto (fun k => ∫ t in a..b, ((p (φ k)).val t).pmf x) atTop (𝓝 (∫ t in a..b, (pstar.val t).pmf x)) :=
    fun x a b ha hab hb => (hφ₁_lim x a b ha hab hb).comp hφ₂_mono.tendsto_atTop
  have hq_lim : ∀ (x : X₂) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      Tendsto (fun k => ∫ t in a..b, ((q (φ k)).val t).pmf x) atTop (𝓝 (∫ t in a..b, (qstar.val t).pmf x)) :=
    hφ₂_lim
  -- Show for every `S` and every `[a, b] ⊂ (-α₀, α₀)`, `weightSum S w₁ w₂ * R * (b - a) ≤ binAvg W S pstar qstar a b`!
  set α₀ := min α (1 / 2)
  have hα₀_pos : 0 < α₀ := lt_min hα0 (by norm_num)
  have hα₀_le : α₀ ≤ 1 / 2 := min_le_right _ _
  have hstar_bin : ∀ (S : SubsetId) (a b : ℝ), -α₀ < a → a < b → b < α₀ →
      weightSum S w₁ w₂ * R * (b - a) ≤ binAvg W S pstar qstar a b := by
    intro S a b ha hab hb
    apply le_of_forall_pos_le_add; intro ε hε
    -- Choose coarse resolution `M₀` large enough that `4 * log2 |Y| / M₀ ≤ ε / 3` AND
    -- `|binAvg(cellAvg M₀ p*, cellAvg M₀ q*, a, b) - binAvg(p*, q*, a, b)| ≤ ε / 3`!
    obtain ⟨N₁, hN₁⟩ := profileIntegral_cellAvg_tendstoUniformly W S pstar qstar (ε / (3 * (b - a))) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (12 * (log2 (Fintype.card Y : ℝ) + 1) / ε)
    let M₀ := max 1 (max N₁ N₂)
    have hM₀ : 0 < M₀ := by omega
    have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
    have h4M₀ : 4 * log2 (Fintype.card Y : ℝ) / (M₀ : ℝ) ≤ ε / 3 := by
      have h1 : 12 * (log2 (Fintype.card Y : ℝ) + 1) / ε < (M₀ : ℝ) :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
      have h2 := (div_lt_iff₀ hε).mp h1
      rw [div_le_iff₀ hM₀_pos]; linarith
    have hclose_star : binAvg W S (cellAvgProfile hM₀ pstar) (cellAvgProfile hM₀ qstar) a b ≤
        binAvg W S pstar qstar a b + ε / 3 := by
      unfold binAvg
      have hint1 := (continuous_profileIntegral W S (cellAvgProfile hM₀ pstar) (cellAvgProfile hM₀ qstar)).intervalIntegrable (μ := volume) a b
      have hint2 := (continuous_profileIntegral W S pstar qstar).intervalIntegrable (μ := volume) a b
      have hsub := intervalIntegral.integral_sub hint1 hint2
      have hle : ∫ δ in a..b, (profileIntegral W S (cellAvgProfile hM₀ pstar) (cellAvgProfile hM₀ qstar) δ -
          profileIntegral W S pstar qstar δ) ≤ ε / 3 := by
        calc _ ≤ ∫ _δ in a..b, (ε / (3 * (b - a))) :=
              intervalIntegral.integral_mono_on hab.le (hint1.sub hint2) intervalIntegrable_const fun δ _ => by
                have := hN₁ M₀ hM₀ (le_trans (le_max_left _ _) (le_max_right _ _)) δ
                exact (abs_le.mp this).2
          _ = (b - a) * (ε / (3 * (b - a))) := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ = ε / 3 := by field_simp [(by linarith : b - a ≠ 0)]
      linarith
    -- Pass to the limit `k → ∞` in `binAvg(p (φ k), q (φ k), a, b) ≤ binAvg(cellAvg M₀ (p (φ k)), cellAvg M₀ (q (φ k)), a, b) + 4 log2|Y| / M₀`!
    have hcell_p : ∀ (x : X₁) (u : Fin M₀),
        Tendsto (fun k => (cellAvgDist hM₀ (p (φ k)) u).pmf x) atTop (𝓝 ((cellAvgDist hM₀ pstar u).pmf x)) := fun x u => by
      unfold cellAvgDist cellAvgVal; dsimp only
      exact (hp_lim x _ _ (by positivity) (div_le_div_of_nonneg_right (by push_cast; linarith) hM₀_pos.le)
        (div_le_one_of_le₀ (by exact_mod_cast (by omega : u.val + 1 ≤ M₀)) hM₀_pos.le)).const_mul (M₀ : ℝ)
    have hcell_q : ∀ (x : X₂) (v : Fin M₀),
        Tendsto (fun k => (cellAvgDist hM₀ (q (φ k)) v).pmf x) atTop (𝓝 ((cellAvgDist hM₀ qstar v).pmf x)) := fun x v => by
      unfold cellAvgDist cellAvgVal; dsimp only
      exact (hq_lim x _ _ (by positivity) (div_le_div_of_nonneg_right (by push_cast; linarith) hM₀_pos.le)
        (div_le_one_of_le₀ (by exact_mod_cast (by omega : v.val + 1 ≤ M₀)) hM₀_pos.le)).const_mul (M₀ : ℝ)
    have hlim_coarse := tendsto_binAvg_cellAvg_of_weakStar W S hM₀ (fun k => p (φ k)) (fun k => q (φ k)) pstar qstar
      hcell_p hcell_q hab.le
    have hwS : 0 < weightSum S w₁ w₂ := by cases S <;> dsimp [weightSum, rateSum] <;> linarith
    have hev_bin := hφ_mono.tendsto_atTop.eventually (hbin S a b ha hab hb (ε / (3 * weightSum S w₁ w₂ * (b - a))) (by positivity))
    have hle_lim : weightSum S w₁ w₂ * (R - ε / (3 * weightSum S w₁ w₂ * (b - a))) * (b - a) ≤
        binAvg W S (cellAvgProfile hM₀ pstar) (cellAvgProfile hM₀ qstar) a b + 4 * log2 (Fintype.card Y : ℝ) / (M₀ : ℝ) := by
      refine ge_of_tendsto (hlim_coarse.add tendsto_const_nhds) ?_
      filter_upwards [hev_bin] with k hk
      exact le_trans hk (square_jensen_general W S hM₀ (p (φ k)) (q (φ k)) (by linarith) hab.le (by linarith))
    have hring : weightSum S w₁ w₂ * (R - ε / (3 * weightSum S w₁ w₂ * (b - a))) * (b - a) =
        weightSum S w₁ w₂ * R * (b - a) - ε / 3 := by
      field_simp [hwS.ne', (by linarith : b - a ≠ 0)]
    linarith
  -- Shrink `[a, b]` around any `δ ∈ (-α₀, α₀)` using continuity of `profileIntegral W S pstar qstar`!
  have hstar_pt : ∀ (S : SubsetId) (δ : ℝ), |δ| ≤ α →
      R ≤ (1 / weightSum S w₁ w₂) * profileIntegral W S pstar qstar δ := by
    intro S δ hδ
    have hwS : 0 < weightSum S w₁ w₂ := by cases S <;> dsimp [weightSum, rateSum] <;> linarith
    -- First prove for `δ ∈ (-α₀, α₀)`:
    have hopen : ∀ δ' : ℝ, -α₀ < δ' → δ' < α₀ → weightSum S w₁ w₂ * R ≤ profileIntegral W S pstar qstar δ' := by
      intro δ' h1 h2
      by_contra hlt; push_neg at hlt
      have hcont := continuous_profileIntegral W S pstar qstar
      rw [Metric.continuous_iff] at hcont
      obtain ⟨r, hr, hr_bound⟩ := hcont δ' ((weightSum S w₁ w₂ * R - profileIntegral W S pstar qstar δ') / 2) (by linarith)
      let η := min (r / 2) (min ((δ' + α₀) / 2) ((α₀ - δ') / 2))
      have hη : 0 < η := lt_min (by positivity) (lt_min (by linarith) (by linarith))
      have hbin_ge := hstar_bin S (δ' - η) (δ' + η) (by linarith [min_le_left ((δ' + α₀) / 2) ((α₀ - δ') / 2), min_le_right (r / 2) (min ((δ' + α₀) / 2) ((α₀ - δ') / 2))])
        (by linarith) (by linarith [min_le_right ((δ' + α₀) / 2) ((α₀ - δ') / 2), min_le_right (r / 2) (min ((δ' + α₀) / 2) ((α₀ - δ') / 2))])
      have hbin_lt : binAvg W S pstar qstar (δ' - η) (δ' + η) < weightSum S w₁ w₂ * R * ((δ' + η) - (δ' - η)) := by
        unfold binAvg
        have hint := (continuous_profileIntegral W S pstar qstar).intervalIntegrable (μ := volume) (δ' - η) (δ' + η)
        have hupper : ∀ x ∈ Set.Icc (δ' - η) (δ' + η),
            profileIntegral W S pstar qstar x ≤ (profileIntegral W S pstar qstar δ' + weightSum S w₁ w₂ * R) / 2 := by
          intro x hx
          have hdist : dist x δ' < r := by
            rw [Real.dist_eq, abs_lt]
            have hηr : η ≤ r / 2 := min_le_left _ _
            constructor <;> linarith [hx.1, hx.2]
          have := hr_bound x hdist; rw [Real.dist_eq, abs_lt] at this; linarith
        calc ∫ x in (δ' - η)..(δ' + η), profileIntegral W S pstar qstar x
            ≤ ∫ _x in (δ' - η)..(δ' + η), ((profileIntegral W S pstar qstar δ' + weightSum S w₁ w₂ * R) / 2) :=
              intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const hupper
          _ = ((δ' + η) - (δ' - η)) * ((profileIntegral W S pstar qstar δ' + weightSum S w₁ w₂ * R) / 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ < weightSum S w₁ w₂ * R * ((δ' + η) - (δ' - η)) := by nlinarith
      linarith
    -- Extend to `|δ'| ≤ α₀` by continuity!
    have hclosed : ∀ δ' : ℝ, |δ'| ≤ α₀ → weightSum S w₁ w₂ * R ≤ profileIntegral W S pstar qstar δ' := by
      intro δ' hδ'
      have hlim : Tendsto (fun n : ℕ => profileIntegral W S pstar qstar ((1 - 1 / ((n + 2 : ℕ) : ℝ)) * δ'))
          atTop (𝓝 (profileIntegral W S pstar qstar δ')) := by
        have harg : Tendsto (fun n : ℕ => (1 - 1 / ((n + 2 : ℕ) : ℝ)) * δ') atTop (𝓝 δ') := by
          have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2))
          simpa using h1.mul_const δ'
        exact (continuous_profileIntegral W S pstar qstar).continuousAt.tendsto.comp harg
      refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
      have hpos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      have hlt1 : 1 - 1 / ((n + 2 : ℕ) : ℝ) < 1 := by linarith
      have hnn : 0 ≤ 1 - 1 / ((n + 2 : ℕ) : ℝ) := by
        have : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 2)) (by positivity)
        linarith
      have h1 : -α₀ < (1 - 1 / ((n + 2 : ℕ) : ℝ)) * δ' := by nlinarith [(abs_le.mp hδ').1, (abs_le.mp hδ').2]
      have h2 : (1 - 1 / ((n + 2 : ℕ) : ℝ)) * δ' < α₀ := by nlinarith [(abs_le.mp hδ').1, (abs_le.mp hδ').2]
      exact hopen _ h1 h2
    -- Extend from `|δ'| ≤ α₀ = min α (1/2)` to all `|δ| ≤ α` by 1-periodicity of `profileIntegral`!
    have hper : ∀ d : ℝ, profileIntegral W S pstar qstar (d + 1) = profileIntegral W S pstar qstar d := fun d => by
      unfold profileIntegral; refine intervalIntegral.integral_congr fun t _ => ?_
      rw [show t + (d + 1) = (t + d) + 1 by ring, qstar.periodic]
    have hbound_S : weightSum S w₁ w₂ * R ≤ profileIntegral W S pstar qstar δ := by
      by_cases hle : |δ| ≤ α₀
      · exact hclosed δ hle
      · -- Only possible when `α₀ = 1/2 < |δ| ≤ α < 1`, so `δ - 1` or `δ + 1` has `|·| ≤ 1/2 = α₀`!
        have hlt_abs : α₀ < |δ| := lt_of_not_ge hle
        have hα12 : α₀ = 1 / 2 := min_eq_right (by
          by_contra h; push_neg at h
          have : α₀ = α := min_eq_left h.le
          linarith)
        rcases le_or_gt 0 δ with hδ0 | hδneg
        · have h1 : |δ - 1| ≤ α₀ := by
            rw [abs_of_nonneg hδ0] at hlt_abs
            rw [hα12, abs_le]; constructor <;> linarith [(abs_le.mp hδ).2, hlt_abs, hα12, hα1]
          have := hclosed (δ - 1) h1
          rwa [← hper (δ - 1), sub_add_cancel] at this
        · have h1 : |δ + 1| ≤ α₀ := by
            rw [abs_of_neg hδneg] at hlt_abs
            rw [hα12, abs_le]; constructor <;> linarith [(abs_le.mp hδ).1, hlt_abs, hα12, hα1]
          have := hclosed (δ + 1) h1
          rwa [hper δ] at this
    have := mul_le_mul_of_nonneg_left hbound_S (by positivity : 0 ≤ 1 / weightSum S w₁ w₂)
    rwa [← mul_assoc, one_div_mul_cancel hwS.ne', one_mul] at this
  have hinf_ge : R ≤ Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum S w₁ w₂) * profileIntegral W S pstar qstar δ }) := by
    apply Finset.le_inf'; intro S _
    apply le_csInf
    · exact ⟨_, 0, by simp [hα0.le], rfl⟩
    · rintro _ ⟨δ, hδ, rfl⟩; exact hstar_pt S δ hδ
  exact le_trans hinf_ge (le_csSup (profileUpperBound_bddAbove W hα0 hw₁ hw₂) ⟨pstar, qstar, rfl⟩)

/-! ### Theorem 2(1) General `α ∈ (0, 1)` Upper Bound -/

/-- An informed achievable pair dominating a positive-weight ray bounds its ray parameter. -/
theorem theorem2_upper_bound_of_le [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α w₁ w₂ R R₁ R₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (h₁ : w₁ * R ≤ R₁) (h₂ : w₂ * R ≤ R₂)
    (hach : IsPartAsyncMacInfAchievable W α R₁ R₂) :
    R ≤ profileUpperBound W α w₁ w₂ := by
  -- For each `k : ℕ`, choose a code of blocklength `n_k ≥ k + 2` with error `≤ 1 / (k + 2)`!
  -- Represent its phase marginals as `p_k, q_k : PhaseProfile`, and apply `weakStar_binAvg_limit_le`!
  have hcode : ∀ k : ℕ, ∃ (n : ℕ) (hn : k + 2 ≤ n)
      (p : PhaseProfile X₁) (q : PhaseProfile X₂),
      ∀ (S : SubsetId) (δ : ℝ), |δ| ≤ (Nat.floor (α * (n : ℝ)) : ℝ) / (n : ℝ) →
        (1 - 1 / ((k + 2 : ℕ) : ℝ)) * (weightSum S w₁ w₂ * R - 2 / (n : ℝ)) - 1 / (n : ℝ) ≤
          profileIntegral W S p q δ := by
    intro k
    have hεk : (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
    obtain ⟨N₀, _, hN₀⟩ := hach.2.2 (1 / ((k + 2 : ℕ) : ℝ)) hεk
    let n := max (k + 2) (max N₀ (Nat.ceil (2 / (1 - α)) + 1))
    have hn_pos : 0 < n := by omega
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hd_lt : Nat.floor (α * (n : ℝ)) < n := by
      have : (Nat.floor (α * (n : ℝ)) : ℝ) < (n : ℝ) := lt_of_le_of_lt (Nat.floor_le (by positivity)) (by nlinarith)
      exact_mod_cast this
    have hd_min : min (Nat.floor (α * (n : ℝ))) (n - 1) = Nat.floor (α * (n : ℝ)) := min_eq_left (by omega)
    obtain ⟨enc₁, enc₂, hdec⟩ := hN₀ n (le_trans (le_max_left _ _) (le_max_right _ _))
    let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    have hM₁ : 0 < M₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hM₂ : 0 < M₂ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
    haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
    let p_disc : Fin n → ProbDist X₁ := phaseMarginal hM₁ enc₁
    let q_disc : Fin n → ProbDist X₂ := phaseMarginal hM₂ enc₂
    refine ⟨n, le_max_left _ _, stepPhaseProfile hn_pos p_disc, stepPhaseProfile hn_pos q_disc, fun S δ hδ => ?_⟩
    set d := min (Nat.floor (α * (n : ℝ))) (n - 1)
    have hd_lt' : d < n := by rw [hd_min]; exact hd_lt
    have hδ' : |δ| ≤ (d : ℝ) / (n : ℝ) := by rw [hd_min]; exact hδ
    have hlogM₁ : (n : ℝ) * R₁ - 1 ≤ log2 (M₁ : ℝ) := by
      by_cases hR1 : R₁ ≤ 0
      · have h0 : 0 ≤ log2 (M₁ : ℝ) := div_nonneg (Real.log_nonneg (by exact_mod_cast hM₁)) (Real.log_pos (by norm_num)).le
        nlinarith
      · push_neg at hR1
        have hfl : (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 ≤ (M₁ : ℝ) := by
          have h1 : (2 : ℝ) ^ ((n : ℝ) * R₁) - 1 ≤ (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) := by
            linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * R₁))]
          have h2 : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_right 1 _
          have h3 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
          by_cases h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) <;> linarith
        have hlog := Real.log_le_log (by positivity) hfl
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold log2; rw [le_div_iff₀ hlog2]
        have hlhs : Real.log ((2 : ℝ) ^ ((n : ℝ) * R₁) / 2) = ((n : ℝ) * R₁ - 1) * Real.log 2 := by
          rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num)]; ring
        linarith
    have hlogM₂ : (n : ℝ) * R₂ - 1 ≤ log2 (M₂ : ℝ) := by
      by_cases hR2 : R₂ ≤ 0
      · have h0 : 0 ≤ log2 (M₂ : ℝ) := div_nonneg (Real.log_nonneg (by exact_mod_cast hM₂)) (Real.log_pos (by norm_num)).le
        nlinarith
      · push_neg at hR2
        have hfl : (2 : ℝ) ^ ((n : ℝ) * R₂) / 2 ≤ (M₂ : ℝ) := by
          have h1 : (2 : ℝ) ^ ((n : ℝ) * R₂) - 1 ≤ (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)) : ℝ) := by
            linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * R₂))]
          have h2 : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)) : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast le_max_right 1 _
          have h3 : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂
          by_cases h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) <;> linarith
        have hlog := Real.log_le_log (by positivity) hfl
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold log2; rw [le_div_iff₀ hlog2]
        have hlhs : Real.log ((2 : ℝ) ^ ((n : ℝ) * R₂) / 2) = ((n : ℝ) * R₂ - 1) * Real.log 2 := by
          rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num)]; ring
        linarith
    have hdisc : ∀ s : ℤ, -(d : ℤ) ≤ s → s ≤ (d : ℤ) →
        (1 - 1 / ((k + 2 : ℕ) : ℝ)) * (weightSum S w₁ w₂ * R - 2 / (n : ℝ)) - 1 / (n : ℝ) ≤
          (1 / (n : ℝ)) * ∑ j : Fin n,
            macF_S W S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), by
              have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s) (by exact_mod_cast hn_pos : (0 : ℤ) < n)
              have hnn := Int.emod_nonneg ((j.val : ℤ) + s) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
              omega⟩) := by
      intro s hs1 hs2
      let d₁ : ℕ := if 0 ≤ s then Int.toNat s else 0
      let d₂ : ℕ := if 0 ≤ s then 0 else Int.toNat (-s)
      have hd₁ : d₁ ≤ d := by dsimp [d₁]; split_ifs <;> omega
      have hd₂ : d₂ ≤ d := by dsimp [d₂]; split_ifs <;> omega
      have hdiff_s : (d₁ : ℤ) - (d₂ : ℤ) = s := by dsimp [d₁, d₂]; split_ifs <;> omega
      have hper := lemma2_phase_converse_inf W hd_lt' hM₁ hM₂ enc₁ enc₂ d₁ d₂ hd₁ hd₂ hεk.le
        (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 2)) (by positivity))
        (fun B hB => hdec B hB d₁ d₂ hd₁ hd₂) S
      have hrew : ∑ j : Fin n, macF_S W S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), by
            have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s) (by exact_mod_cast hn_pos : (0 : ℤ) < n)
            have hnn := Int.emod_nonneg ((j.val : ℤ) + s) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
            omega⟩) =
          ∑ j : Fin n, macF_S W S (p_disc j) (q_disc ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ hn_pos⟩) := by
        refine Finset.sum_congr rfl fun j _ => congrArg (fun idx => macF_S W S (p_disc j) (q_disc idx)) ?_
        apply Fin.ext; dsimp only
        have hnn : 0 ≤ ((j.val : ℤ) + s) % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn_pos.ne')
        have hnat_eq : ((j.val + d₁ + n - d₂ : ℕ) : ℤ) = (j.val : ℤ) + s + (n : ℤ) := by omega
        have hmod_eq : (((j.val + d₁ + n - d₂) % n : ℕ) : ℤ) = ((j.val : ℤ) + s) % (n : ℤ) := by
          rw [Int.natCast_emod, hnat_eq, Int.add_emod_right]
        have htoNat : (Int.toNat (((j.val : ℤ) + s) % (n : ℤ)) : ℤ) = ((j.val : ℤ) + s) % (n : ℤ) :=
          Int.toNat_of_nonneg hnn
        omega
      rw [hrew]
      have h1e : 0 ≤ 1 - 1 / ((k + 2 : ℕ) : ℝ) := by
        have : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 2)) (by positivity)
        linarith
      have hsum_ge : (1 - 1 / ((k + 2 : ℕ) : ℝ)) * ((n : ℝ) * weightSum S w₁ w₂ * R - 2) - 1 ≤
          ∑ j : Fin n, macF_S W S (p_disc j) (q_disc ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ hn_pos⟩) := by
        apply le_trans _ hper
        apply sub_le_sub_right
        apply mul_le_mul_of_nonneg_left _ h1e
        have hlog₁ := mul_le_mul_of_nonneg_left h₁ hn_posR.le
        have hlog₂ := mul_le_mul_of_nonneg_left h₂ hn_posR.le
        cases S <;> simp only [weightSum, rateSum] <;> linarith
      have hdiv := div_le_div_of_nonneg_right hsum_ge hn_posR.le
      have hrhs : (∑ j : Fin n, macF_S W S (p_disc j) (q_disc ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ hn_pos⟩)) / (n : ℝ) =
          (1 / (n : ℝ)) * ∑ j : Fin n, macF_S W S (p_disc j) (q_disc ⟨(j.val + d₁ + n - d₂) % n, Nat.mod_lt _ hn_pos⟩) := by ring
      have hlhs : ((1 - 1 / ((k + 2 : ℕ) : ℝ)) * ((n : ℝ) * weightSum S w₁ w₂ * R - 2) - 1) / (n : ℝ) =
          (1 - 1 / ((k + 2 : ℕ) : ℝ)) * (weightSum S w₁ w₂ * R - 2 / (n : ℝ)) - 1 / (n : ℝ) := by
        field_simp [hn_posR.ne']
      linarith
    -- Affine interpolation on `[-d / n, d / n]`!
    by_cases htop : δ = (d : ℝ) / (n : ℝ)
    · rw [htop]
      have haff := stepPhaseProfile_integral_affine W S hn_pos p_disc q_disc (d : ℤ) (θ := 0) le_rfl zero_le_one
      simp only [Int.cast_natCast, add_zero, sub_zero, one_mul, zero_mul] at haff
      rw [haff]; exact hdisc (d : ℤ) (by omega) le_rfl
    · have hδ_lo : -(d : ℝ) ≤ δ * (n : ℝ) := by
        have := (abs_le.mp hδ').1; rw [← neg_div, div_le_iff₀ hn_posR] at this; linarith
      have hδ_hi : δ * (n : ℝ) < (d : ℝ) := (lt_div_iff₀ hn_posR).mp (lt_of_le_of_ne (abs_le.mp hδ').2 htop)
      let s : ℤ := Int.floor (δ * (n : ℝ))
      let θ : ℝ := δ * (n : ℝ) - (s : ℝ)
      have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le _)
      have hθ1 : θ ≤ 1 := (Int.fract_lt_one (δ * (n : ℝ))).le
      have hs1 : -(d : ℤ) ≤ s := Int.le_floor.mpr (by exact_mod_cast hδ_lo)
      have hs2 : s + 1 ≤ (d : ℤ) := by have : s < (d : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hδ_hi); omega
      have hδ_eq : δ = ((s : ℝ) + θ) / (n : ℝ) := by dsimp [θ]; field_simp [hn_posR.ne']; ring
      rw [hδ_eq, stepPhaseProfile_integral_affine W S hn_pos p_disc q_disc s hθ0 hθ1]
      have hds0 := hdisc s hs1 (by omega)
      have hds1 := hdisc (s + 1) (by omega) hs2
      have hcongr1 : (∑ j : Fin n, macF_S W S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + (s + 1)) % (n : ℤ)), by
            have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + (s + 1)) (by exact_mod_cast hn_pos : (0 : ℤ) < n)
            have hnn := Int.emod_nonneg ((j.val : ℤ) + (s + 1)) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
            omega⟩)) =
          ∑ j : Fin n, macF_S W S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + s + 1) % (n : ℤ)), by
            have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s + 1) (by exact_mod_cast hn_pos : (0 : ℤ) < n)
            have hnn := Int.emod_nonneg ((j.val : ℤ) + s + 1) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
            omega⟩) :=
        Finset.sum_congr rfl fun j _ => congrArg (fun idx => macF_S W S (p_disc j) (q_disc idx)) (by
          apply Fin.ext; dsimp only; rw [add_assoc])
      rw [hcongr1] at hds1
      nlinarith [hds0, hds1]
  choose n_seq hn_seq p_seq q_seq hprof_seq using hcode
  apply weakStar_binAvg_limit_le W hα0 hα1 hw₁ hw₂ p_seq q_seq
  intro S a b ha hab hb ε hε
  have hwS : 0 < weightSum S w₁ w₂ := by cases S <;> dsimp [weightSum, rateSum] <;> linarith
  -- For large `k`, `|δ| ≤ d_{n_k} / n_k` on `[a, b]` AND the lower bound is `≥ weightSum S w₁ w₂ * (R - ε)`!
  let margin : ℝ := α - max (|a|) (|b|)
  have hmargin : 0 < margin := by
    have h1 : |a| < min α (1 / 2) := abs_lt.mpr ⟨ha, by linarith⟩
    have h2 : |b| < min α (1 / 2) := abs_lt.mpr ⟨by linarith, hb⟩
    have h3 : max (|a|) (|b|) < α := lt_of_lt_of_le (max_lt h1 h2) (min_le_left _ _)
    dsimp [margin]; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (max (2 / margin) ((|weightSum S w₁ w₂ * R| + 4) / (weightSum S w₁ w₂ * ε)))
  filter_upwards [eventually_ge_atTop K] with k hk
  have hn_posR : (0 : ℝ) < (n_seq k : ℝ) := by exact_mod_cast (by have := hn_seq k; omega : 0 < n_seq k)
  have hnk_gt : (K : ℝ) ≤ (n_seq k : ℝ) := by exact_mod_cast le_trans hk (le_trans (Nat.le_add_right k 2) (hn_seq k))
  have hdn_ge : max (|a|) (|b|) ≤ (Nat.floor (α * (n_seq k : ℝ)) : ℝ) / (n_seq k : ℝ) := by
    rw [le_div_iff₀ hn_posR]
    have h1 : 2 / margin < (n_seq k : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hK) hnk_gt
    have h2 : 2 < (n_seq k : ℝ) * margin := (div_lt_iff₀ hmargin).mp h1
    have h3 : α * (n_seq k : ℝ) - 1 < (Nat.floor (α * (n_seq k : ℝ)) : ℝ) := by linarith [Nat.lt_floor_add_one (α * (n_seq k : ℝ))]
    dsimp [margin] at h2; nlinarith
  have hlow : weightSum S w₁ w₂ * (R - ε) ≤
      (1 - 1 / ((k + 2 : ℕ) : ℝ)) * (weightSum S w₁ w₂ * R - 2 / (n_seq k : ℝ)) - 1 / (n_seq k : ℝ) := by
    have h1 : (|weightSum S w₁ w₂ * R| + 4) / (weightSum S w₁ w₂ * ε) < ((k + 2 : ℕ) : ℝ) := by
      have hK1 : (|weightSum S w₁ w₂ * R| + 4) / (weightSum S w₁ w₂ * ε) < (K : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hK
      have : (K : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ k + 2)
      linarith
    have h2 : |weightSum S w₁ w₂ * R| + 4 < weightSum S w₁ w₂ * ε * ((k + 2 : ℕ) : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < weightSum S w₁ w₂ * ε)).mp h1; linarith
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hinv_le : 1 / (n_seq k : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hk2_pos (by exact_mod_cast hn_seq k)
    have h1e : 0 ≤ 1 - 1 / ((k + 2 : ℕ) : ℝ) := by
      have : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 2)) hk2_pos.le
      linarith
    have herr : (|weightSum S w₁ w₂ * R| + 4) / ((k + 2 : ℕ) : ℝ) ≤ weightSum S w₁ w₂ * ε := by
      rw [div_le_iff₀ hk2_pos]; linarith
    have hneg : (1 / ((k + 2 : ℕ) : ℝ)) * (weightSum S w₁ w₂ * R) ≤ |weightSum S w₁ w₂ * R| / ((k + 2 : ℕ) : ℝ) := by
      have h1' : weightSum S w₁ w₂ * R ≤ |weightSum S w₁ w₂ * R| := le_abs_self _
      have := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 1 / ((k + 2 : ℕ) : ℝ))
      linarith [show (1 / ((k + 2 : ℕ) : ℝ)) * |weightSum S w₁ w₂ * R| = |weightSum S w₁ w₂ * R| / ((k + 2 : ℕ) : ℝ) by ring]
    have h1k_nn : 0 ≤ 1 / ((k + 2 : ℕ) : ℝ) := by positivity
    have h2n : 2 / (n_seq k : ℝ) = 2 * (1 / (n_seq k : ℝ)) := by ring
    have h2k : 2 / ((k + 2 : ℕ) : ℝ) = 2 * (1 / ((k + 2 : ℕ) : ℝ)) := by ring
    have h4k : 4 / ((k + 2 : ℕ) : ℝ) = 4 * (1 / ((k + 2 : ℕ) : ℝ)) := by ring
    have h3 : (1 - 1 / ((k + 2 : ℕ) : ℝ)) * (2 / (n_seq k : ℝ)) ≤ 2 / ((k + 2 : ℕ) : ℝ) := by
      have h1' : 1 - 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 := by linarith [div_pos one_pos hk2_pos]
      have h2' : 2 / (n_seq k : ℝ) ≤ 2 / ((k + 2 : ℕ) : ℝ) := by linarith
      have hnn : 0 ≤ 2 / (n_seq k : ℝ) := by positivity
      nlinarith
    have hsplit : (|weightSum S w₁ w₂ * R| + 4) / ((k + 2 : ℕ) : ℝ) =
        |weightSum S w₁ w₂ * R| / ((k + 2 : ℕ) : ℝ) + 4 / ((k + 2 : ℕ) : ℝ) := by ring
    have hexp : (1 - 1 / ((k + 2 : ℕ) : ℝ)) * (weightSum S w₁ w₂ * R - 2 / (n_seq k : ℝ)) =
        weightSum S w₁ w₂ * R - (1 / ((k + 2 : ℕ) : ℝ)) * (weightSum S w₁ w₂ * R) -
        (1 - 1 / ((k + 2 : ℕ) : ℝ)) * (2 / (n_seq k : ℝ)) := by ring
    linarith
  unfold binAvg
  have hint := (continuous_profileIntegral W S (p_seq k) (q_seq k)).intervalIntegrable (μ := volume) a b
  calc weightSum S w₁ w₂ * (R - ε) * (b - a)
      = ∫ _δ in a..b, (weightSum S w₁ w₂ * (R - ε)) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ δ in a..b, profileIntegral W S (p_seq k) (q_seq k) δ := by
        refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hint fun δ hδ => ?_
        have hδ_abs : |δ| ≤ (Nat.floor (α * (n_seq k : ℝ)) : ℝ) / (n_seq k : ℝ) := by
          refine le_trans ?_ hdn_ge
          rw [abs_le]
          constructor
          · linarith [hδ.1, neg_le_abs a, le_max_left (|a|) (|b|)]
          · linarith [hδ.2, le_abs_self b, le_max_right (|a|) (|b|)]
        exact le_trans hlow (hprof_seq k S δ hδ_abs)

/-- Theorem 2(1) for informed achievable pairs lying on a positive-weight ray. -/
theorem theorem2_upper_bound [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α w₁ w₂ R : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hach : IsPartAsyncMacInfAchievable W α (w₁ * R) (w₂ * R)) :
    R ≤ profileUpperBound W α w₁ w₂ :=
  theorem2_upper_bound_of_le W hα0 hα1 hw₁ hw₂ le_rfl le_rfl hach

/-! ### Theorem 2(2): Convergent Finite-Dimensional Upper Approximations to `U` -/

/-- Finite-dimensional bin-averaged upper bound `U_t` (eq. (14)) at resolution `M = t^2`
    over grid bins `[j / t, (j + 1) / t] ⊆ [-α₀, α₀]`. -/
noncomputable def profileUpperApprox (W : MACChannel X₁ X₂ Y) (α w₁ w₂ : ℝ) (t : ℕ) (ht : 0 < t) : ℝ :=
  let α₀ := min α (1 / 2)
  let M := t * t
  let hM : 0 < M := Nat.mul_pos ht ht
  let bins := (Finset.Icc (-(t : ℤ)) (t : ℤ)).filter (fun j : ℤ =>
    -α₀ ≤ (j : ℝ) / (t : ℝ) ∧ ((j + 1 : ℤ) : ℝ) / (t : ℝ) ≤ α₀)
  if hne : bins.Nonempty then
    sSup { R : ℝ | ∃ (p : Fin M → ProbDist X₁) (q : Fin M → ProbDist X₂),
      R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        bins.inf' hne (fun j : ℤ =>
          (1 / weightSum S w₁ w₂) *
            ((t : ℝ) * binAvg W S (stepPhaseProfile hM p) (stepPhaseProfile hM q)
              ((j : ℝ) / (t : ℝ)) (((j + 1 : ℤ) : ℝ) / (t : ℝ)) +
             4 * log2 (Fintype.card Y : ℝ) / (t : ℝ)))) }
  else log2 (Fintype.card Y : ℝ) / min w₁ w₂

/-- Theorem 2(2) (upper-bound sandwich): for all `t` with `2 / min α (1/2) ≤ t`,
    `profileUpperBound W α w₁ w₂ ≤ profileUpperApprox W α w₁ w₂ t ht`,
    and `Tendsto (fun t => profileUpperApprox W α w₁ w₂ (t + 1) (Nat.succ_pos t)) atTop (𝓝 (profileUpperBound W α w₁ w₂))`. -/
theorem theorem2_upper_approx_sandwich [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α w₁ w₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    (∀ (t : ℕ) (ht : 0 < t), 2 / min α (1 / 2) ≤ (t : ℝ) →
      profileUpperBound W α w₁ w₂ ≤ profileUpperApprox W α w₁ w₂ t ht) ∧
    Tendsto (fun t : ℕ => profileUpperApprox W α w₁ w₂ (t + 1) (Nat.succ_pos t)) atTop
      (𝓝 (profileUpperBound W α w₁ w₂)) := by
  set α₀ := min α (1 / 2)
  have hα₀_pos : 0 < α₀ := lt_min hα0 (by norm_num)
  have hα₀_le : α₀ ≤ 1 / 2 := min_le_right _ _
  have hbins_ne : ∀ (t : ℕ) (ht : 0 < t), 2 / α₀ ≤ (t : ℝ) →
      ((Finset.Icc (-(t : ℤ)) (t : ℤ)).filter (fun j : ℤ =>
        -α₀ ≤ (j : ℝ) / (t : ℝ) ∧ ((j + 1 : ℤ) : ℝ) / (t : ℝ) ≤ α₀)).Nonempty := by
    intro t ht ht_ge
    have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [hα₀_pos.le], ?_⟩⟩
    simp only [zero_add, Int.cast_one]
    rw [div_le_iff₀ htR]
    have := (div_le_iff₀ hα₀_pos).mp ht_ge; linarith
  have hbdd_Ut : ∀ (t : ℕ) (ht : 0 < t)
      (hne : ((Finset.Icc (-(t : ℤ)) (t : ℤ)).filter (fun j : ℤ =>
        -α₀ ≤ (j : ℝ) / (t : ℝ) ∧ ((j + 1 : ℤ) : ℝ) / (t : ℝ) ≤ α₀)).Nonempty),
      BddAbove { R : ℝ | ∃ (p : Fin (t * t) → ProbDist X₁) (q : Fin (t * t) → ProbDist X₂),
        R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
          ((Finset.Icc (-(t : ℤ)) (t : ℤ)).filter (fun j : ℤ =>
            -α₀ ≤ (j : ℝ) / (t : ℝ) ∧ ((j + 1 : ℤ) : ℝ) / (t : ℝ) ≤ α₀)).inf' hne (fun j : ℤ =>
            (1 / weightSum S w₁ w₂) *
              ((t : ℝ) * binAvg W S (stepPhaseProfile (Nat.mul_pos ht ht) p) (stepPhaseProfile (Nat.mul_pos ht ht) q)
                ((j : ℝ) / (t : ℝ)) (((j + 1 : ℤ) : ℝ) / (t : ℝ)) +
               4 * log2 (Fintype.card Y : ℝ) / (t : ℝ)))) } := by
    intro t ht hne
    have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    obtain ⟨j₀, hj₀⟩ := hne
    refine ⟨(1 / w₁) * (log2 (Fintype.card Y : ℝ) + 4 * log2 (Fintype.card Y : ℝ) / (t : ℝ)), ?_⟩
    rintro _ ⟨p, q, rfl⟩
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ .s1)) ?_
    refine le_trans (Finset.inf'_le _ hj₀) ?_
    have hw : weightSum .s1 w₁ w₂ = w₁ := rfl; rw [hw]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
    unfold binAvg
    have hint := (continuous_profileIntegral W .s1 (stepPhaseProfile (Nat.mul_pos ht ht) p)
      (stepPhaseProfile (Nat.mul_pos ht ht) q)).intervalIntegrable (μ := volume) ((j₀ : ℝ) / (t : ℝ)) (((j₀ + 1 : ℤ) : ℝ) / (t : ℝ))
    have hle : ∫ δ in ((j₀ : ℝ) / (t : ℝ))..(((j₀ + 1 : ℤ) : ℝ) / (t : ℝ)),
        profileIntegral W .s1 (stepPhaseProfile (Nat.mul_pos ht ht) p) (stepPhaseProfile (Nat.mul_pos ht ht) q) δ ≤
        (1 / (t : ℝ)) * log2 (Fintype.card Y : ℝ) := by
      calc _ ≤ ∫ _δ in ((j₀ : ℝ) / (t : ℝ))..(((j₀ + 1 : ℤ) : ℝ) / (t : ℝ)), log2 (Fintype.card Y : ℝ) := by
            refine intervalIntegral.integral_mono_on (div_le_div_of_nonneg_right (by push_cast; linarith) htR.le)
              hint intervalIntegrable_const fun δ _ => ?_
            unfold profileIntegral
            have ht_int : IntervalIntegrable (fun x => macF_S W .s1 ((stepPhaseProfile (Nat.mul_pos ht ht) p).val x)
                ((stepPhaseProfile (Nat.mul_pos ht ht) q).val (x + δ))) volume 0 1 :=
              pc2_intervalIntegrable_of_meas_bounded (C := log2 (Fintype.card Y : ℝ) + 1)
                (measurable_macF_S_profile W .s1 _ _ δ) (fun x => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (macF_S_nonneg W .s1 _ _)]
                  linarith [macF_S_le_log2_card W .s1 ((stepPhaseProfile (Nat.mul_pos ht ht) p).val x)
                    ((stepPhaseProfile (Nat.mul_pos ht ht) q).val (x + δ))])
            calc _ ≤ ∫ _x in (0 : ℝ)..1, log2 (Fintype.card Y : ℝ) :=
                  intervalIntegral.integral_mono_on (by norm_num) ht_int intervalIntegrable_const fun _ _ => macF_S_le_log2_card W .s1 _ _
              _ = log2 (Fintype.card Y : ℝ) := by simp
        _ = (((j₀ + 1 : ℤ) : ℝ) / (t : ℝ) - (j₀ : ℝ) / (t : ℝ)) * log2 (Fintype.card Y : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = (1 / (t : ℝ)) * log2 (Fintype.card Y : ℝ) := by push_cast; rw [← sub_div]; ring
    have := mul_le_mul_of_nonneg_left hle htR.le
    rwa [← mul_assoc, mul_one_div_cancel htR.ne', one_mul] at this
  have hge_U : ∀ (t : ℕ) (ht : 0 < t), 2 / α₀ ≤ (t : ℝ) →
      profileUpperBound W α w₁ w₂ ≤ profileUpperApprox W α w₁ w₂ t ht := by
    intro t ht ht_ge
    have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hne := hbins_ne t ht ht_ge
    unfold profileUpperApprox; rw [dif_pos hne]
    apply csSup_le
    · let p0 : PhaseProfile X₁ := { val := fun _ => ProbDist.uniform (α := X₁), periodic := fun _ => rfl, measurable := fun _ => measurable_const }
      let q0 : PhaseProfile X₂ := { val := fun _ => ProbDist.uniform (α := X₂), periodic := fun _ => rfl, measurable := fun _ => measurable_const }
      exact ⟨_, p0, q0, rfl⟩
    · rintro R ⟨p, q, rfl⟩
      let M := t * t
      have hM : 0 < M := Nat.mul_pos ht ht
      refine le_trans ?_ (le_csSup (hbdd_Ut t ht hne) ⟨cellAvgDist hM p, cellAvgDist hM q, rfl⟩)
      apply Finset.le_inf'; intro S _
      apply Finset.le_inf'; intro j hj
      have hj_bounds := (Finset.mem_filter.mp hj).2
      have h1 : Finset.univ.inf' Finset.univ_nonempty (fun S' : SubsetId =>
          sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum S' w₁ w₂) * profileIntegral W S' p q δ }) ≤
          sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ } :=
        Finset.inf'_le _ (Finset.mem_univ S)
      have hwS : 0 < weightSum S w₁ w₂ := by cases S <;> dsimp [weightSum, rateSum] <;> linarith
      have hbdd_b : BddBelow { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ } := by
        refine ⟨0, ?_⟩; rintro _ ⟨δ, _, rfl⟩
        exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => macF_S_nonneg W S _ _)
      have hpt_ge : ∀ δ ∈ Set.Icc ((j : ℝ) / (t : ℝ)) (((j + 1 : ℤ) : ℝ) / (t : ℝ)),
          weightSum S w₁ w₂ * sInf { v : ℝ | ∃ δ' : ℝ, |δ'| ≤ α ∧ v = (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ' } ≤
          profileIntegral W S p q δ := by
        intro δ hδ
        have hδ_abs : |δ| ≤ α := by
          rw [abs_le]; constructor <;> linarith [hδ.1, hδ.2, hj_bounds.1, hj_bounds.2, min_le_left α (1 / 2)]
        have hle := csInf_le hbdd_b ⟨δ, hδ_abs, rfl⟩
        have := mul_le_mul_of_nonneg_left hle hwS.le
        rwa [← mul_assoc, mul_one_div_cancel hwS.ne', one_mul] at this
      have hbin_ge : (1 / (t : ℝ)) * (weightSum S w₁ w₂ * sInf { v : ℝ | ∃ δ' : ℝ, |δ'| ≤ α ∧
          v = (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ' }) ≤
          binAvg W S p q ((j : ℝ) / (t : ℝ)) (((j + 1 : ℤ) : ℝ) / (t : ℝ)) := by
        unfold binAvg
        have hab : (j : ℝ) / (t : ℝ) ≤ ((j + 1 : ℤ) : ℝ) / (t : ℝ) :=
          div_le_div_of_nonneg_right (by push_cast; linarith) htR.le
        have hsub : ((j + 1 : ℤ) : ℝ) / (t : ℝ) - (j : ℝ) / (t : ℝ) = 1 / (t : ℝ) := by push_cast; rw [← sub_div]; ring
        calc _ = ∫ _δ in ((j : ℝ) / (t : ℝ))..(((j + 1 : ℤ) : ℝ) / (t : ℝ)),
                (weightSum S w₁ w₂ * sInf { v : ℝ | ∃ δ' : ℝ, |δ'| ≤ α ∧ v = (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ' }) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hsub]
          _ ≤ ∫ δ in ((j : ℝ) / (t : ℝ))..(((j + 1 : ℤ) : ℝ) / (t : ℝ)), profileIntegral W S p q δ :=
              intervalIntegral.integral_mono_on hab intervalIntegrable_const
                ((continuous_profileIntegral W S p q).intervalIntegrable (μ := volume) _ _) hpt_ge
      have hsq := square_jensen_general W S hM p q
        (a := (j : ℝ) / (t : ℝ)) (b := ((j + 1 : ℤ) : ℝ) / (t : ℝ))
        (by linarith [hj_bounds.1, hα₀_le])
        (div_le_div_of_nonneg_right (by push_cast; linarith) htR.le)
        (by linarith [hj_bounds.2, hα₀_le])
      have hmul := mul_le_mul_of_nonneg_left (le_trans hbin_ge hsq) htR.le
      rw [← mul_assoc, mul_one_div_cancel htR.ne', one_mul, mul_add] at hmul
      have hM_eq : (t : ℝ) * (4 * log2 (Fintype.card Y : ℝ) / ((t * t : ℕ) : ℝ)) = 4 * log2 (Fintype.card Y : ℝ) / (t : ℝ) := by
        push_cast; field_simp [htR.ne']
      rw [hM_eq] at hmul
      have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 / weightSum S w₁ w₂)
      rw [← mul_assoc, one_div_mul_cancel hwS.ne', one_mul] at hdiv
      exact le_trans h1 hdiv
  refine ⟨hge_U, ?_⟩
  -- Prove `U_{t+1} → U`: since `U ≤ U_{t+1}` eventually, it suffices to show `∀ ε > 0, ∀ᶠ t, U_{t+1} ≤ U + ε`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Suppose for contradiction that `U_{t+1} > U + ε` for infinitely many `t`!
  by_contra hnot
  push_neg at hnot
  -- Extract a strictly increasing sequence `t_k` with `U_{t_k + 1} ≥ U + ε` and `2 / α₀ ≤ t_k + 1`!
  have hex_seq : ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ 2 / α₀ ≤ ((t + 1 : ℕ) : ℝ) ∧
      profileUpperBound W α w₁ w₂ + ε ≤ profileUpperApprox W α w₁ w₂ (t + 1) (Nat.succ_pos t) := by
    intro N
    obtain ⟨t, htN, hdist⟩ := hnot (max N (Nat.ceil (2 / α₀)))
    have ht_ge : 2 / α₀ ≤ ((t + 1 : ℕ) : ℝ) := by
      have h1 : 2 / α₀ ≤ (Nat.ceil (2 / α₀) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 / α₀) : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_right N _) htN) (Nat.le_succ t)
      linarith
    have hge := hge_U (t + 1) (Nat.succ_pos t) ht_ge
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)] at hdist
    exact ⟨t, le_trans (le_max_left _ _) htN, ht_ge, by linarith⟩
  -- Build strictly increasing `t_seq : ℕ → ℕ`
  let t_step : ℕ → ℕ := fun n => Classical.choose (hex_seq (n + 1))
  let t_seq : ℕ → ℕ := Nat.rec (t_step 0) (fun _ prev => t_step (prev + 1))
  have ht_mono : StrictMono t_seq := strictMono_nat_of_lt_succ fun k => by
    change t_seq k < t_step (t_seq k + 1)
    dsimp only [t_step]
    have := (Classical.choose_spec (hex_seq (t_seq k + 1 + 1))).1
    omega
  have ht_spec : ∀ k : ℕ, 2 / α₀ ≤ ((t_seq k + 1 : ℕ) : ℝ) ∧
      profileUpperBound W α w₁ w₂ + ε ≤ profileUpperApprox W α w₁ w₂ (t_seq k + 1) (Nat.succ_pos _) := by
    intro k; cases k with
    | zero => exact (Classical.choose_spec (hex_seq 1)).2
    | succ k => exact (Classical.choose_spec (hex_seq (t_seq k + 1 + 1))).2
  -- For each `k`, extract a step-profile witness `(p_k, q_k)` achieving `> U + ε / 2`!
  have hwit : ∀ k : ℕ, ∃ (p : PhaseProfile X₁) (q : PhaseProfile X₂),
      ∀ (S : SubsetId) (j : ℤ),
        j ∈ (Finset.Icc (-((t_seq k + 1 : ℕ) : ℤ)) ((t_seq k + 1 : ℕ) : ℤ)).filter (fun j : ℤ =>
          -α₀ ≤ (j : ℝ) / ((t_seq k + 1 : ℕ) : ℝ) ∧ ((j + 1 : ℤ) : ℝ) / ((t_seq k + 1 : ℕ) : ℝ) ≤ α₀) →
        weightSum S w₁ w₂ * (profileUpperBound W α w₁ w₂ + ε / 2) ≤
          ((t_seq k + 1 : ℕ) : ℝ) * binAvg W S p q ((j : ℝ) / ((t_seq k + 1 : ℕ) : ℝ)) (((j + 1 : ℤ) : ℝ) / ((t_seq k + 1 : ℕ) : ℝ)) +
          4 * log2 (Fintype.card Y : ℝ) / ((t_seq k + 1 : ℕ) : ℝ) := by
    intro k
    set tk := t_seq k + 1
    have htk : 0 < tk := Nat.succ_pos _
    have hne := hbins_ne tk htk (ht_spec k).1
    have hgt : profileUpperBound W α w₁ w₂ + ε / 2 < profileUpperApprox W α w₁ w₂ tk htk := by linarith [(ht_spec k).2]
    unfold profileUpperApprox at hgt; rw [dif_pos hne] at hgt
    have hne_set : { R : ℝ | ∃ (p : Fin (tk * tk) → ProbDist X₁) (q : Fin (tk * tk) → ProbDist X₂),
        R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
          ((Finset.Icc (-(tk : ℤ)) (tk : ℤ)).filter (fun j : ℤ =>
            -α₀ ≤ (j : ℝ) / (tk : ℝ) ∧ ((j + 1 : ℤ) : ℝ) / (tk : ℝ) ≤ α₀)).inf' hne (fun j : ℤ =>
            (1 / weightSum S w₁ w₂) *
              ((tk : ℝ) * binAvg W S (stepPhaseProfile (Nat.mul_pos htk htk) p) (stepPhaseProfile (Nat.mul_pos htk htk) q)
                ((j : ℝ) / (tk : ℝ)) (((j + 1 : ℤ) : ℝ) / (tk : ℝ)) +
               4 * log2 (Fintype.card Y : ℝ) / (tk : ℝ)))) }.Nonempty :=
      ⟨_, fun _ => ProbDist.uniform (α := X₁), fun _ => ProbDist.uniform (α := X₂), rfl⟩
    obtain ⟨_, ⟨p, q, rfl⟩, hR⟩ := exists_lt_of_lt_csSup hne_set hgt
    refine ⟨stepPhaseProfile (Nat.mul_pos htk htk) p, stepPhaseProfile (Nat.mul_pos htk htk) q, fun S j hj => ?_⟩
    have hle := le_trans hR.le (le_trans (Finset.inf'_le _ (Finset.mem_univ S)) (Finset.inf'_le _ hj))
    have hwS : 0 < weightSum S w₁ w₂ := by cases S <;> dsimp [weightSum, rateSum] <;> linarith
    have := mul_le_mul_of_nonneg_left hle hwS.le
    rwa [← mul_assoc, mul_one_div_cancel hwS.ne', one_mul] at this
  choose p_seq q_seq hseq using hwit
  -- Apply `weakStar_binAvg_limit_le` to `(p_seq, q_seq)` with `R = U + ε / 2` to get `U + ε / 2 ≤ U`, contradiction!
  have hcontra : profileUpperBound W α w₁ w₂ + ε / 2 ≤ profileUpperBound W α w₁ w₂ := by
    apply weakStar_binAvg_limit_le W hα0 hα1 hw₁ hw₂ p_seq q_seq
    intro S a b ha hab hb η hη
    have hwS : 0 < weightSum S w₁ w₂ := by cases S <;> dsimp [weightSum, rateSum] <;> linarith
    -- For large `k`, sum the bins `[j / tk, (j + 1) / tk] ⊆ [a, b]` (which cover `[a, b]` up to `2 / tk`)!
    obtain ⟨K, hK⟩ := exists_nat_gt (max (4 / (b - a))
      ((4 * log2 (Fintype.card Y : ℝ) + 2 * weightSum S w₁ w₂ * (|profileUpperBound W α w₁ w₂ + ε / 2| + 1)) /
        (weightSum S w₁ w₂ * η * (b - a))))
    filter_upwards [eventually_ge_atTop K] with k hk
    set tk := t_seq k + 1
    have htkR : (0 : ℝ) < (tk : ℝ) := by positivity
    have htk_ge : (K : ℝ) < (tk : ℝ) := by
      have h1 : K ≤ t_seq k := le_trans hk (ht_mono.id_le k)
      exact_mod_cast (by omega : K < tk)
    let j_lo : ℤ := Int.ceil (a * (tk : ℝ))
    let j_hi : ℤ := Int.floor (b * (tk : ℝ))
    have hj_lo_ge : a ≤ (j_lo : ℝ) / (tk : ℝ) := (le_div_iff₀ htkR).mpr (Int.le_ceil _)
    have hj_lo_le : (j_lo : ℝ) / (tk : ℝ) ≤ a + 1 / (tk : ℝ) := by
      rw [div_le_iff₀ htkR, add_mul, one_div_mul_cancel htkR.ne']; exact (Int.ceil_lt_add_one _).le
    have hj_hi_le : (j_hi : ℝ) / (tk : ℝ) ≤ b := (div_le_iff₀ htkR).mpr (Int.floor_le _)
    have hj_hi_ge : b - 1 / (tk : ℝ) ≤ (j_hi : ℝ) / (tk : ℝ) := by
      rw [le_div_iff₀ htkR, sub_mul, one_div_mul_cancel htkR.ne']; linarith [Int.lt_floor_add_one (b * (tk : ℝ))]
    have hj_le : j_lo ≤ j_hi := by
      have h1 : 4 / (b - a) < (tk : ℝ) := lt_trans (lt_of_le_of_lt (le_max_left _ _) hK) htk_ge
      have h2 : 4 < (tk : ℝ) * (b - a) := (div_lt_iff₀ (sub_pos.mpr hab)).mp h1
      have h3 : (j_lo : ℝ) / (tk : ℝ) ≤ (j_hi : ℝ) / (tk : ℝ) := by
        have h2t : 2 / (tk : ℝ) = 1 / (tk : ℝ) + 1 / (tk : ℝ) := by ring
        have : 2 / (tk : ℝ) < b - a := by rw [div_lt_iff₀ htkR]; linarith
        linarith
      have h4 : (j_lo : ℝ) ≤ (j_hi : ℝ) := (div_le_div_iff_of_pos_right htkR).mp h3
      exact_mod_cast h4
    -- Sum `binAvg` over `j ∈ Ico j_lo j_hi` (each is a valid bin in `bins`!)
    have hsum_bins : ∑ j ∈ Finset.Ico j_lo j_hi,
        binAvg W S (p_seq k) (q_seq k) ((j : ℝ) / (tk : ℝ)) (((j + 1 : ℤ) : ℝ) / (tk : ℝ)) =
        binAvg W S (p_seq k) (q_seq k) ((j_lo : ℝ) / (tk : ℝ)) ((j_hi : ℝ) / (tk : ℝ)) := by
      obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, j_hi = j_lo + (d : ℤ) := ⟨Int.toNat (j_hi - j_lo), by omega⟩
      rw [hd_eq]; clear hd_eq
      induction d with
      | zero => simp [binAvg]
      | succ d ih =>
        have hIco : Finset.Ico j_lo (j_lo + ((d + 1 : ℕ) : ℤ)) =
            insert (j_lo + (d : ℤ)) (Finset.Ico j_lo (j_lo + (d : ℤ))) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih]
        unfold binAvg
        have hcast : ((j_lo + ((d + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (tk : ℝ) = (((j_lo + (d : ℤ) + 1 : ℤ) : ℝ) / (tk : ℝ)) := by
          push_cast; ring
        rw [hcast, add_comm]
        exact intervalIntegral.integral_add_adjacent_intervals
          ((continuous_profileIntegral W S (p_seq k) (q_seq k)).intervalIntegrable (μ := volume) _ _)
          ((continuous_profileIntegral W S (p_seq k) (q_seq k)).intervalIntegrable (μ := volume) _ _)
    have hbin_sub : binAvg W S (p_seq k) (q_seq k) ((j_lo : ℝ) / (tk : ℝ)) ((j_hi : ℝ) / (tk : ℝ)) ≤
        binAvg W S (p_seq k) (q_seq k) a b := by
      unfold binAvg
      have hint := continuous_profileIntegral W S (p_seq k) (q_seq k)
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hint.intervalIntegrable (μ := volume) a ((j_lo : ℝ) / (tk : ℝ)))
        (hint.intervalIntegrable (μ := volume) ((j_lo : ℝ) / (tk : ℝ)) b)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hint.intervalIntegrable (μ := volume) ((j_lo : ℝ) / (tk : ℝ)) ((j_hi : ℝ) / (tk : ℝ)))
        (hint.intervalIntegrable (μ := volume) ((j_hi : ℝ) / (tk : ℝ)) b)
      have hnn1 : 0 ≤ ∫ δ in a..((j_lo : ℝ) / (tk : ℝ)), profileIntegral W S (p_seq k) (q_seq k) δ :=
        intervalIntegral.integral_nonneg hj_lo_ge fun δ _ => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => macF_S_nonneg W S _ _
      have hnn2 : 0 ≤ ∫ δ in ((j_hi : ℝ) / (tk : ℝ))..b, profileIntegral W S (p_seq k) (q_seq k) δ :=
        intervalIntegral.integral_nonneg hj_hi_le fun δ _ => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => macF_S_nonneg W S _ _
      linarith
    have hsum_ge : (((j_hi - j_lo : ℤ) : ℝ) / (tk : ℝ)) *
        (weightSum S w₁ w₂ * (profileUpperBound W α w₁ w₂ + ε / 2) - 4 * log2 (Fintype.card Y : ℝ) / (tk : ℝ)) ≤
        binAvg W S (p_seq k) (q_seq k) ((j_lo : ℝ) / (tk : ℝ)) ((j_hi : ℝ) / (tk : ℝ)) := by
      rw [← hsum_bins]
      have hcard : ((Finset.Ico j_lo j_hi).card : ℝ) = ((j_hi - j_lo : ℤ) : ℝ) := by
        rw [Int.card_Ico]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j_hi - j_lo)
      have hterm : ∀ j ∈ Finset.Ico j_lo j_hi,
          (1 / (tk : ℝ)) * (weightSum S w₁ w₂ * (profileUpperBound W α w₁ w₂ + ε / 2) - 4 * log2 (Fintype.card Y : ℝ) / (tk : ℝ)) ≤
          binAvg W S (p_seq k) (q_seq k) ((j : ℝ) / (tk : ℝ)) (((j + 1 : ℤ) : ℝ) / (tk : ℝ)) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hj_mem : j ∈ (Finset.Icc (-(tk : ℤ)) (tk : ℤ)).filter (fun j : ℤ =>
            -α₀ ≤ (j : ℝ) / (tk : ℝ) ∧ ((j + 1 : ℤ) : ℝ) / (tk : ℝ) ≤ α₀) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
          · have h1 : -((tk : ℤ) : ℝ) ≤ (j : ℝ) := by
              have : -1 ≤ (j : ℝ) / (tk : ℝ) := by
                have : (j_lo : ℝ) / (tk : ℝ) ≤ (j : ℝ) / (tk : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hj.1) htkR.le
                linarith
              have := (le_div_iff₀ htkR).mp this; push_cast; linarith
            exact_mod_cast h1
          · have h1 : (j : ℝ) ≤ ((tk : ℤ) : ℝ) := by
              have : (j : ℝ) / (tk : ℝ) ≤ 1 := by
                have : (j : ℝ) / (tk : ℝ) ≤ (j_hi : ℝ) / (tk : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hj.2.le) htkR.le
                linarith
              have := (div_le_iff₀ htkR).mp this; push_cast; linarith
            exact_mod_cast h1
          · exact le_trans (le_trans ha.le hj_lo_ge) (div_le_div_of_nonneg_right (by exact_mod_cast hj.1) htkR.le)
          · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ j_hi)) htkR.le) (le_trans hj_hi_le hb.le)
        have h := hseq k S j hj_mem
        have hsub : weightSum S w₁ w₂ * (profileUpperBound W α w₁ w₂ + ε / 2) - 4 * log2 (Fintype.card Y : ℝ) / (tk : ℝ) ≤
            (tk : ℝ) * binAvg W S (p_seq k) (q_seq k) ((j : ℝ) / (tk : ℝ)) (((j + 1 : ℤ) : ℝ) / (tk : ℝ)) := by linarith
        have := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 1 / (tk : ℝ))
        rwa [← mul_assoc, one_div_mul_cancel htkR.ne', one_mul] at this
      calc (((j_hi - j_lo : ℤ) : ℝ) / (tk : ℝ)) * _
          = ∑ _j ∈ Finset.Ico j_lo j_hi,
              (1 / (tk : ℝ)) * (weightSum S w₁ w₂ * (profileUpperBound W α w₁ w₂ + ε / 2) - 4 * log2 (Fintype.card Y : ℝ) / (tk : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
        _ ≤ _ := Finset.sum_le_sum hterm
    have hlen_ge : (b - a) - 2 / (tk : ℝ) ≤ ((j_hi - j_lo : ℤ) : ℝ) / (tk : ℝ) := by
      have h2t : 2 / (tk : ℝ) = 1 / (tk : ℝ) + 1 / (tk : ℝ) := by ring
      push_cast; rw [sub_div]; linarith
    have hlen_le : ((j_hi - j_lo : ℤ) : ℝ) / (tk : ℝ) ≤ b - a := by
      push_cast; rw [sub_div]; linarith
    have hK_err : (4 * log2 (Fintype.card Y : ℝ) + 2 * weightSum S w₁ w₂ * (|profileUpperBound W α w₁ w₂ + ε / 2| + 1)) / (tk : ℝ) ≤
        weightSum S w₁ w₂ * η * (b - a) := by
      have h1 : (4 * log2 (Fintype.card Y : ℝ) + 2 * weightSum S w₁ w₂ * (|profileUpperBound W α w₁ w₂ + ε / 2| + 1)) /
          (weightSum S w₁ w₂ * η * (b - a)) < (tk : ℝ) :=
        lt_trans (lt_of_le_of_lt (le_max_right _ _) hK) htk_ge
      rw [div_le_iff₀ htkR]
      have := (div_lt_iff₀ (by positivity : 0 < weightSum S w₁ w₂ * η * (b - a))).mp h1
      linarith
    have hlogY_nn : 0 ≤ log2 (Fintype.card Y : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (Real.log_pos (by norm_num)).le
    have hba1 : b - a ≤ 1 := by linarith
    have h1 : (((j_hi - j_lo : ℤ) : ℝ) / (tk : ℝ)) * (4 * log2 (Fintype.card Y : ℝ) / (tk : ℝ)) ≤
        4 * log2 (Fintype.card Y : ℝ) / (tk : ℝ) := by
      have : ((j_hi - j_lo : ℤ) : ℝ) / (tk : ℝ) ≤ 1 := le_trans hlen_le hba1
      nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hlogY_nn) htkR.le]
    have h2 : ((b - a) - ((j_hi - j_lo : ℤ) : ℝ) / (tk : ℝ)) * (weightSum S w₁ w₂ * (profileUpperBound W α w₁ w₂ + ε / 2)) ≤
        (2 / (tk : ℝ)) * (weightSum S w₁ w₂ * (|profileUpperBound W α w₁ w₂ + ε / 2| + 1)) := by
      have hd1 : 0 ≤ (b - a) - ((j_hi - j_lo : ℤ) : ℝ) / (tk : ℝ) := by linarith
      have hd2 : (b - a) - ((j_hi - j_lo : ℤ) : ℝ) / (tk : ℝ) ≤ 2 / (tk : ℝ) := by linarith
      have hval : weightSum S w₁ w₂ * (profileUpperBound W α w₁ w₂ + ε / 2) ≤
          weightSum S w₁ w₂ * (|profileUpperBound W α w₁ w₂ + ε / 2| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (profileUpperBound W α w₁ w₂ + ε / 2)]) hwS.le
      nlinarith [mul_nonneg hwS.le (by positivity : 0 ≤ |profileUpperBound W α w₁ w₂ + ε / 2| + 1)]
    have hring : (4 * log2 (Fintype.card Y : ℝ) + 2 * weightSum S w₁ w₂ * (|profileUpperBound W α w₁ w₂ + ε / 2| + 1)) / (tk : ℝ) =
        4 * log2 (Fintype.card Y : ℝ) / (tk : ℝ) +
        (2 / (tk : ℝ)) * (weightSum S w₁ w₂ * (|profileUpperBound W α w₁ w₂ + ε / 2| + 1)) := by ring
    linarith
  linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
