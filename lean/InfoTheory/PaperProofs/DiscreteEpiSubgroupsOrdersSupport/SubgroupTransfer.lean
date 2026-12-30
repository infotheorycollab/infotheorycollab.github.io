import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.HybridMonotonicity
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.TreeCarry
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.Reduction

/-!
# Theorem 3: Successive Carry Concavity and Subgroup Transfer Inequalities

This module formalizes **Theorem 3** (`thm:transfer`) of *Discrete Entropy Power Inequalities:
Subgroup Transfer, All-Order Thresholds, and Discrete Gaussian Obstructions*:

- **Dobrushin KL contraction** (`dobrushin_kl_contraction`):
  `D(μ K ‖ ν K) ≤ η_TV(K) * D(μ ‖ ν)` via the hockey-stick `E_γ`-divergence integral representation
  of KL divergence.
- **Part (a)** (`carryDiff_eq_phaseMI`, `carryDiff_antitone`, `carryDiff_le_min`):
  `d_n(W) = I(F_n; W + r J_{n+1} | F_{n+1})`, `0 ≤ d_{n+1}(W) ≤ d_n(W) ≤ τ_r(W) * min (1/2) (Cpe(T_n) / n) ≤ (π / (6 √n)) * τ_r(W)`.
- **Part (b)** (`single_shift_subgroup_transfer`):
  `δ_n ≥ b_n + H(S_{n+1} mod r) - H(S_n mod r) - τ_r(S_{n+1}) * min (1/2) (Cpe(T_n) / n)`.
- **Part (c)** (`multi_shift_subgroup_transfer`, `irwinHallDiffEntropy_diff_lt_two_div`):
  `δ_n ≥ b_n + H(S_{n+1} mod r) - H(S_n mod r) - θ_n(S_{n+1}, r) * (h(T_{n+1}) - h(T_n))`
  with `h(T_{n+1}) - h(T_n)` nonincreasing, `h(T_2) - h(T_1) = 1/2`, and `h(T_{n+1}) - h(T_n) < 2/n`.
-/

open MeasureTheory Filter Topology InfoTheory.Bridge
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

section DobrushinContraction

/-- Hockey-stick divergence `E_γ(p ‖ q) = ∑' y, max (p y - γ * q y) 0` for `γ ≥ 1`. -/
noncomputable def hockeyStick {β : Type*} (γ : ℝ) (p q : GroupPMF β) : ℝ :=
  ∑' y : β, max (p.pmf y - γ * q.pmf y) 0

/-- Hockey-stick divergence for finite `ProbDist X`. -/
noncomputable def hockeyStickFin {X : Type*} [Fintype X] (γ : ℝ) (μ ν : ProbDist X) : ℝ :=
  ∑ x : X, max (μ.pmf x - γ * ν.pmf x) 0

/-- Pushforward of `μ : ProbDist X` through a channel `K : X → GroupPMF β`. -/
noncomputable def channelPushforward {X β : Type*} [Fintype X] (μ : ProbDist X) (K : X → GroupPMF β) :
    GroupPMF β where
  pmf y := ∑ x : X, μ.pmf x * (K x).pmf y
  nonneg y := Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) ((K x).nonneg y)
  summable := summable_sum fun x _ => (K x).summable.mul_left _
  tsum_one := by
    rw [Summable.tsum_finsetSum (fun x _ => (K x).summable.mul_left _)]
    have hmul : ∀ x : X, ∑' y : β, μ.pmf x * (K x).pmf y = μ.pmf x := fun x => by
      rw [((K x).summable.hasSum.mul_left (μ.pmf x)).tsum_eq, (K x).tsum_one, mul_one]
    simp_rw [hmul]
    exact μ.sum_one

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) A volume) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) A volume := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (integrableOn_zero (μ := volume) (s := A))
  | insert a t ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) A volume) :
    ∫ x in A, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in A, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a t))
        (integrableOn_finset_sum' t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_entTerm' : Continuous entTerm := by
  have hc : Continuous (fun x : ℝ => -(max x 0 * Real.log (max x 0))) :=
    (Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg
  refine hc.congr fun x => ?_
  unfold entTerm
  by_cases hx : x ≤ 0
  · rw [if_pos hx, max_eq_right hx]; simp
  · rw [if_neg hx, max_eq_left (le_of_not_ge hx)]; ring

private lemma entTerm_le_one' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : entTerm x ≤ 1 := by
  unfold entTerm
  by_cases h0 : x ≤ 0
  · rw [if_pos h0]; exact zero_le_one
  · rw [if_neg h0]
    have hxpos : 0 < x := lt_of_not_ge h0
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
    rw [mul_sub, mul_inv_cancel₀ hxpos.ne', mul_one] at hmul
    linarith

/-- **Hockey-stick contraction = TV contraction** (5-line elementary proof):
    If `TV(K x, K x') ≤ η` for all `x, x' : X`, then for every `γ ≥ 1` and every `μ ν : ProbDist X`,
    `E_γ(μ K ‖ ν K) ≤ η * E_γ(μ ‖ ν)`. -/
lemma hockeyStick_channel_contraction {X β : Type*} [Fintype X] [Nonempty X]
    (K : X → GroupPMF β) {η : ℝ} (hη_nn : 0 ≤ η) (hη : ∀ x x' : X, tvDist (K x) (K x') ≤ η)
    {γ : ℝ} (hγ : 1 ≤ γ) (μ ν : ProbDist X) :
    hockeyStick γ (channelPushforward μ K) (channelPushforward ν K) ≤ η * hockeyStickFin γ μ ν := by
  -- For any finite subset `F : Finset β`, show `∑ y ∈ F, max ((μ K) y - γ (ν K) y) 0 ≤ η * E_γ(μ ‖ ν)`!
  have hsumm : Summable (fun y : β => max ((channelPushforward μ K).pmf y - γ * (channelPushforward ν K).pmf y) 0) :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun y => max_le (by linarith [mul_nonneg (by linarith : 0 ≤ γ) ((channelPushforward ν K).nonneg y)])
        ((channelPushforward μ K).nonneg y))
      (channelPushforward μ K).summable
  unfold hockeyStick
  refine hsumm.tsum_le_of_sum_le fun F => ?_
  -- Let `S := F.filter (fun y => γ * (ν K) y ≤ (μ K) y)`.
  classical
  let S : Finset β := F.filter fun y => γ * (channelPushforward ν K).pmf y ≤ (channelPushforward μ K).pmf y
  have hF_eq : ∑ y ∈ F, max ((channelPushforward μ K).pmf y - γ * (channelPushforward ν K).pmf y) 0 =
      ∑ y ∈ S, ((channelPushforward μ K).pmf y - γ * (channelPushforward ν K).pmf y) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  rw [hF_eq]
  -- Write `g(x) := ∑ y ∈ S, (K x).pmf y`. Notice `g x - g x' ≤ TV(K x, K x') ≤ η`!
  let g : X → ℝ := fun x => ∑ y ∈ S, (K x).pmf y
  have hg_nn : ∀ x : X, 0 ≤ g x := fun x => Finset.sum_nonneg fun y _ => (K x).nonneg y
  have hg_osc : ∀ x x' : X, g x - g x' ≤ η := by
    intro x x'
    calc g x - g x'
        = ∑ y ∈ S, ((K x).pmf y - (K x').pmf y) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ y ∈ S, max ((K x).pmf y - (K x').pmf y) 0 := Finset.sum_le_sum fun y _ => le_max_left _ _
      _ ≤ ∑' y : β, max ((K x).pmf y - (K x').pmf y) 0 :=
          (summable_pos_sub_pmf (K x) (K x')).sum_le_tsum S (fun _ _ => le_max_right _ _)
      _ = tvDist (K x) (K x') := (tvDist_eq_tsum_pos_sub (K x) (K x')).symm
      _ ≤ η := hη x x'
  obtain ⟨x₀, _, hx₀_min⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  set m := g x₀
  have hm_nn : 0 ≤ m := hg_nn x₀
  have hsum_rew : ∑ y ∈ S, ((channelPushforward μ K).pmf y - γ * (channelPushforward ν K).pmf y) =
      m * (1 - γ) + ∑ x : X, (μ.pmf x - γ * ν.pmf x) * (g x - m) := by
    have h1 : ∑ y ∈ S, ((channelPushforward μ K).pmf y - γ * (channelPushforward ν K).pmf y) =
        ∑ x : X, (μ.pmf x - γ * ν.pmf x) * g x := by
      simp only [channelPushforward, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := S)]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1]
    have h2 : ∑ x : X, (μ.pmf x - γ * ν.pmf x) * m = m * (1 - γ) := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, μ.sum_one, ν.sum_one]; ring
    have h3 : ∑ x : X, (μ.pmf x - γ * ν.pmf x) * g x =
        ∑ x : X, (μ.pmf x - γ * ν.pmf x) * m + ∑ x : X, (μ.pmf x - γ * ν.pmf x) * (g x - m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  rw [hsum_rew]
  have hm_nonpos : m * (1 - γ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm_nn (by linarith)
  have hterm : ∀ x : X, (μ.pmf x - γ * ν.pmf x) * (g x - m) ≤ η * max (μ.pmf x - γ * ν.pmf x) 0 := by
    intro x
    have hgx_nn : 0 ≤ g x - m := sub_nonneg.mpr (hx₀_min x (Finset.mem_univ x))
    have hgx_le : g x - m ≤ η := hg_osc x x₀
    calc (μ.pmf x - γ * ν.pmf x) * (g x - m)
        ≤ max (μ.pmf x - γ * ν.pmf x) 0 * (g x - m) := mul_le_mul_of_nonneg_right (le_max_left _ _) hgx_nn
      _ ≤ max (μ.pmf x - γ * ν.pmf x) 0 * η := mul_le_mul_of_nonneg_left hgx_le (le_max_right _ _)
      _ = η * max (μ.pmf x - γ * ν.pmf x) 0 := mul_comm _ _
  calc m * (1 - γ) + ∑ x : X, (μ.pmf x - γ * ν.pmf x) * (g x - m)
      ≤ 0 + ∑ x : X, η * max (μ.pmf x - γ * ν.pmf x) 0 :=
        add_le_add hm_nonpos (Finset.sum_le_sum fun x _ => hterm x)
    _ = η * hockeyStickFin γ μ ν := by rw [zero_add, ← Finset.mul_sum]; rfl

/-- Pointwise hockey-stick integral identity for KL divergence:
    For `a > 0, b > 0`:
    `a * ln(a / b) - (a - b) = ∫ γ in Set.Ioi (1 : ℝ), (1 / γ) * max (a - γ * b) 0 + ∫ t in Set.Ioi (1 : ℝ), (1 / t ^ 2) * max (b - t * a) 0`. -/
lemma kl_pointwise_hockeyStick_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (a / b) - (a - b) =
      (∫ γ in Set.Ioi (1 : ℝ), (1 / γ) * max (a - γ * b) 0) +
      (∫ t in Set.Ioi (1 : ℝ), (1 / t ^ 2) * max (b - t * a) 0) := by
  rcases le_total a b with hab | hba
  · -- Case `a ≤ b`: first integral is `0`, second integral is on `(1, b/a]`!
    have hI1 : ∫ γ in Set.Ioi (1 : ℝ), (1 / γ) * max (a - γ * b) 0 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun γ hγ => ?_
      have h1 : (1 : ℝ) < γ := hγ
      have hle : a - γ * b ≤ 0 := by nlinarith
      rw [max_eq_right hle, mul_zero]
    have hI2 : ∫ t in Set.Ioi (1 : ℝ), (1 / t ^ 2) * max (b - t * a) 0 =
        ∫ t in (1 : ℝ)..(b / a), (b / t ^ 2 - a / t) := by
      have hba1 : 1 ≤ b / a := (one_le_div ha).mpr hab
      rw [intervalIntegral.integral_of_le hba1]
      have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (b / a) ∪ Set.Ioi (b / a) :=
        (Set.Ioc_union_Ioi_eq_Ioi hba1).symm
      have hdisj : Disjoint (Set.Ioc (1 : ℝ) (b / a)) (Set.Ioi (b / a)) :=
        Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2
      have hcont : ContinuousOn (fun t : ℝ => (1 / t ^ 2) * max (b - t * a) 0) (Set.Icc 1 (b / a)) := by
        have hc1 : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Set.Icc 1 (b / a)) :=
          continuousOn_const.div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one ht.1).ne'
        have hc2 : ContinuousOn (fun t : ℝ => max (b - t * a) 0) (Set.Icc 1 (b / a)) :=
          ((continuous_const.sub (continuous_id.mul continuous_const)).max continuous_const).continuousOn
        exact hc1.mul hc2
      have hint1 : IntegrableOn (fun t : ℝ => (1 / t ^ 2) * max (b - t * a) 0) (Set.Ioc 1 (b / a)) volume :=
        hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hzero2 : ∀ t ∈ Set.Ioi (b / a), (1 / t ^ 2) * max (b - t * a) 0 = 0 := fun t ht => by
        have hgt : b / a < t := ht
        have hle : b - t * a ≤ 0 := by
          have := (div_lt_iff₀ ha).mp hgt; linarith
        rw [max_eq_right hle, mul_zero]
      have hint2 : IntegrableOn (fun t : ℝ => (1 / t ^ 2) * max (b - t * a) 0) (Set.Ioi (b / a)) volume :=
        (integrableOn_zero (μ := volume) (s := Set.Ioi (b / a))).congr_fun (fun t ht => (hzero2 t ht).symm) measurableSet_Ioi
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint1 hint2,
          setIntegral_eq_zero_of_forall_eq_zero hzero2, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hpos : 0 < t := lt_trans zero_lt_one ht.1
      have hnn : 0 ≤ b - t * a := by
        have := (le_div_iff₀ ha).mp ht.2; linarith
      rw [max_eq_left hnn]
      field_simp [hpos.ne']
    rw [hI1, zero_add, hI2]
    have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) (b / a),
        HasDerivAt (fun x : ℝ => -b / x - a * Real.log x) (b / t ^ 2 - a / t) t := by
      intro t ht
      have hba1 : 1 ≤ b / a := (one_le_div ha).mpr hab
      rw [Set.uIcc_of_le hba1] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have h1 : HasDerivAt (fun x : ℝ => -b / x) (b / t ^ 2) t := by
        have hinv := hasDerivAt_inv ht_pos.ne'
        have hmul := hinv.const_mul (-b)
        convert hmul using 1
        · funext x; rw [div_eq_mul_inv]
        · ring
      have h2 : HasDerivAt (fun x : ℝ => a * Real.log x) (a / t) t := by
        convert (Real.hasDerivAt_log ht_pos.ne').const_mul a using 1; ring
      exact h1.sub h2
    have hcont : ContinuousOn (fun t : ℝ => b / t ^ 2 - a / t) (Set.uIcc 1 (b / a)) := by
      have hba1 : 1 ≤ b / a := (one_le_div ha).mpr hab
      rw [Set.uIcc_of_le hba1]
      have hc1 : ContinuousOn (fun t : ℝ => b / t ^ 2) (Set.Icc 1 (b / a)) :=
        continuousOn_const.div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one ht.1).ne'
      have hc2 : ContinuousOn (fun t : ℝ => a / t) (Set.Icc 1 (b / a)) :=
        continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne'
      exact hc1.sub hc2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [div_one, Real.log_one, mul_zero, sub_zero]
    rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']
    have hdiv : -b / (b / a) = -a := by field_simp [ha.ne', hb.ne']
    rw [hdiv]; ring
  · -- Case `b ≤ a`: second integral is `0`, first integral is on `(1, a/b]`!
    have hI2 : ∫ t in Set.Ioi (1 : ℝ), (1 / t ^ 2) * max (b - t * a) 0 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have h1 : (1 : ℝ) < t := ht
      have hle : b - t * a ≤ 0 := by nlinarith
      rw [max_eq_right hle, mul_zero]
    have hI1 : ∫ γ in Set.Ioi (1 : ℝ), (1 / γ) * max (a - γ * b) 0 =
        ∫ γ in (1 : ℝ)..(a / b), (a / γ - b) := by
      have hab1 : 1 ≤ a / b := (one_le_div hb).mpr hba
      rw [intervalIntegral.integral_of_le hab1]
      have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (a / b) ∪ Set.Ioi (a / b) :=
        (Set.Ioc_union_Ioi_eq_Ioi hab1).symm
      have hdisj : Disjoint (Set.Ioc (1 : ℝ) (a / b)) (Set.Ioi (a / b)) :=
        Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2
      have hcont : ContinuousOn (fun γ : ℝ => (1 / γ) * max (a - γ * b) 0) (Set.Icc 1 (a / b)) := by
        have hc1 : ContinuousOn (fun γ : ℝ => 1 / γ) (Set.Icc 1 (a / b)) :=
          continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne'
        have hc2 : ContinuousOn (fun γ : ℝ => max (a - γ * b) 0) (Set.Icc 1 (a / b)) :=
          ((continuous_const.sub (continuous_id.mul continuous_const)).max continuous_const).continuousOn
        exact hc1.mul hc2
      have hint1 : IntegrableOn (fun γ : ℝ => (1 / γ) * max (a - γ * b) 0) (Set.Ioc 1 (a / b)) volume :=
        hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hzero2 : ∀ γ ∈ Set.Ioi (a / b), (1 / γ) * max (a - γ * b) 0 = 0 := fun γ hγ => by
        have hgt : a / b < γ := hγ
        have hle : a - γ * b ≤ 0 := by
          have := (div_lt_iff₀ hb).mp hgt; linarith
        rw [max_eq_right hle, mul_zero]
      have hint2 : IntegrableOn (fun γ : ℝ => (1 / γ) * max (a - γ * b) 0) (Set.Ioi (a / b)) volume :=
        (integrableOn_zero (μ := volume) (s := Set.Ioi (a / b))).congr_fun (fun γ hγ => (hzero2 γ hγ).symm) measurableSet_Ioi
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint1 hint2,
          setIntegral_eq_zero_of_forall_eq_zero hzero2, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioc fun γ hγ => ?_
      have hpos : 0 < γ := lt_trans zero_lt_one hγ.1
      have hnn : 0 ≤ a - γ * b := by
        have := (le_div_iff₀ hb).mp hγ.2; linarith
      rw [max_eq_left hnn]
      field_simp [hpos.ne']
    rw [hI2, add_zero, hI1]
    have hderiv : ∀ γ ∈ Set.uIcc (1 : ℝ) (a / b),
        HasDerivAt (fun x : ℝ => a * Real.log x - b * x) (a / γ - b) γ := by
      intro γ hγ
      have hab1 : 1 ≤ a / b := (one_le_div hb).mpr hba
      rw [Set.uIcc_of_le hab1] at hγ
      have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ.1
      have h1 : HasDerivAt (fun x : ℝ => a * Real.log x) (a / γ) γ := by
        convert (Real.hasDerivAt_log hγ_pos.ne').const_mul a using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => b * x) b γ := by simpa using (hasDerivAt_id γ).const_mul b
      exact h1.sub h2
    have hcont : ContinuousOn (fun γ : ℝ => a / γ - b) (Set.uIcc 1 (a / b)) := by
      have hab1 : 1 ≤ a / b := (one_le_div hb).mpr hba
      rw [Set.uIcc_of_le hab1]
      have hc1 : ContinuousOn (fun γ : ℝ => a / γ) (Set.Icc 1 (a / b)) :=
        continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne'
      exact hc1.sub continuousOn_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [Real.log_one, mul_zero, mul_one, zero_sub, sub_neg_eq_add]
    have hmul : b * (a / b) = a := mul_div_cancel₀ a hb.ne'
    rw [hmul]; ring

/-- Pointwise hockey-stick integral for `a = 0, b ≥ 0`:
    `b = ∫ t in Set.Ioi (1 : ℝ), (1 / t ^ 2) * max (b - t * 0) 0`. -/
lemma kl_zero_hockeyStick_eq {b : ℝ} (hb : 0 ≤ b) :
    b = (∫ γ in Set.Ioi (1 : ℝ), (1 / γ) * max (0 - γ * b) 0) +
        (∫ t in Set.Ioi (1 : ℝ), (1 / t ^ 2) * max (b - t * 0) 0) := by
  have h1 : ∫ γ in Set.Ioi (1 : ℝ), (1 / γ) * max (0 - γ * b) 0 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun γ hγ => ?_
    have hle : 0 - γ * b ≤ 0 := by nlinarith [show (1 : ℝ) < γ from hγ]
    rw [max_eq_right hle, mul_zero]
  have h2 : ∫ t in Set.Ioi (1 : ℝ), (1 / t ^ 2) * max (b - t * 0) 0 = b := by
    have hrew : ∀ t ∈ Set.Ioi (1 : ℝ), (1 / t ^ 2) * max (b - t * 0) 0 = b * (t ^ (-2 : ℝ)) := by
      intro t ht
      have htpos : 0 < t := lt_trans zero_lt_one ht
      rw [mul_zero, sub_zero, max_eq_left hb, Real.rpow_neg htpos.le, Real.rpow_two]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
    norm_num
  linarith

/-- Integrability of the two hockey-stick integrands on `(1, ∞)` for `a, b ≥ 0` with `b = 0 → a = 0`. -/
lemma kl_pointwise_hockeyStick_integrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    IntegrableOn (fun γ : ℝ => (1 / γ) * max (a - γ * b) 0) (Set.Ioi 1) volume ∧
    IntegrableOn (fun t : ℝ => (1 / t ^ 2) * max (b - t * a) 0) (Set.Ioi 1) volume := by
  constructor
  · by_cases hb0 : b = 0
    · have ha0 := hab hb0; subst ha0; subst hb0
      exact (integrableOn_zero (μ := volume) (s := Set.Ioi (1 : ℝ))).congr_fun (fun γ _ => by simp) measurableSet_Ioi
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      let M := max 1 (a / b)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) M ∪ Set.Ioi M := (Set.Ioc_union_Ioi_eq_Ioi hM1).symm
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · have hcont : ContinuousOn (fun γ : ℝ => (1 / γ) * max (a - γ * b) 0) (Set.Icc 1 M) := by
          have hc1 : ContinuousOn (fun γ : ℝ => 1 / γ) (Set.Icc 1 M) :=
            continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne'
          have hc2 : ContinuousOn (fun γ : ℝ => max (a - γ * b) 0) (Set.Icc 1 M) :=
            ((continuous_const.sub (continuous_id.mul continuous_const)).max continuous_const).continuousOn
          exact hc1.mul hc2
        exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · refine (integrableOn_zero (μ := volume) (s := Set.Ioi M)).congr_fun (fun γ hγ => ?_) measurableSet_Ioi
        have hgt : a / b < γ := lt_of_le_of_lt (le_max_right _ _) hγ
        have hle : a - γ * b ≤ 0 := by have := (div_lt_iff₀ hb_pos).mp hgt; linarith
        rw [max_eq_right hle, mul_zero]
  · have hdom : IntegrableOn (fun t : ℝ => b * t ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul b
    have hmeas : Measurable (fun t : ℝ => (1 / t ^ 2) * max (b - t * a) 0) :=
      (measurable_const.div (measurable_id.pow_const 2)).mul
        ((measurable_const.sub (measurable_id.mul measurable_const)).max measurable_const)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have hnn : 0 ≤ (1 / t ^ 2) * max (b - t * a) 0 := mul_nonneg (by positivity) (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.rpow_neg ht_pos.le, Real.rpow_two]
    have hle : max (b - t * a) 0 ≤ b := max_le (by nlinarith) hb
    calc (1 / t ^ 2) * max (b - t * a) 0 ≤ (1 / t ^ 2) * b :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = b * (t ^ 2)⁻¹ := by ring

/-- KL divergence between finite `ProbDist X` distributions. -/
noncomputable def klDivFin {X : Type*} [Fintype X] (μ ν : ProbDist X) : ℝ :=
  ∑ x : X, if μ.pmf x = 0 then 0 else μ.pmf x * Real.log (μ.pmf x / ν.pmf x)

/-- KL divergence between `GroupPMF β` distributions. -/
noncomputable def klDivGroup {β : Type*} (p q : GroupPMF β) : ℝ :=
  ∑' y : β, if p.pmf y = 0 then 0 else p.pmf y * Real.log (p.pmf y / q.pmf y)

/-- **Dobrushin KL contraction** for finite-support channels:
    If `K : X → GroupPMF β` has common finite support `F : Finset β` and `TV(K x, K x') ≤ η` for all `x, x'`,
    then `D(μ K ‖ ν K) ≤ η * D(μ ‖ ν)` whenever `μ ≪ ν`. -/
theorem dobrushin_kl_contraction_fin {X β : Type*} [Fintype X] [Nonempty X]
    (K : X → GroupPMF β) (F : Finset β) (hF : ∀ x : X, ∀ y : β, y ∉ F → (K x).pmf y = 0)
    {η : ℝ} (hη_nn : 0 ≤ η) (hη : ∀ x x' : X, tvDist (K x) (K x') ≤ η)
    (μ ν : ProbDist X) (hac : ∀ x : X, ν.pmf x = 0 → μ.pmf x = 0) :
    klDivGroup (channelPushforward μ K) (channelPushforward ν K) ≤ η * klDivFin μ ν := by
  let p := channelPushforward μ K
  let q := channelPushforward ν K
  have hp_supp : ∀ y : β, y ∉ F → p.pmf y = 0 := fun y hy =>
    Finset.sum_eq_zero fun x _ => by rw [hF x y hy, mul_zero]
  have hq_supp : ∀ y : β, y ∉ F → q.pmf y = 0 := fun y hy =>
    Finset.sum_eq_zero fun x _ => by rw [hF x y hy, mul_zero]
  have hpq_ac : ∀ y : β, q.pmf y = 0 → p.pmf y = 0 := by
    intro y hqy
    have hterms : ∀ x : X, ν.pmf x * (K x).pmf y = 0 := by
      have hsum : ∑ x : X, ν.pmf x * (K x).pmf y = 0 := hqy
      exact fun x => (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg (ν.nonneg a) ((K a).nonneg y))).mp hsum x (Finset.mem_univ x)
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases mul_eq_zero.mp (hterms x) with hν | hK
    · rw [hac x hν, zero_mul]
    · rw [hK, mul_zero]
  -- Express `klDivGroup p q` as hockey-stick integral over `(1, ∞)`.
  have hkl_pq : klDivGroup p q =
      (∫ γ in Set.Ioi (1 : ℝ), (1 / γ) * hockeyStick γ p q) +
      (∫ t in Set.Ioi (1 : ℝ), (1 / t ^ 2) * hockeyStick t q p) := by
    have htsum : klDivGroup p q = ∑ y ∈ F, if p.pmf y = 0 then 0 else p.pmf y * Real.log (p.pmf y / q.pmf y) := by
      unfold klDivGroup
      rw [tsum_eq_sum (s := F) (fun y hy => by rw [if_pos (hp_supp y hy)])]
    have hsum_p : ∑ y ∈ F, p.pmf y = 1 := by
      rw [← p.tsum_one, tsum_eq_sum (s := F) hp_supp]
    have hsum_q : ∑ y ∈ F, q.pmf y = 1 := by
      rw [← q.tsum_one, tsum_eq_sum (s := F) hq_supp]
    have hpt : ∀ y ∈ F, (if p.pmf y = 0 then 0 else p.pmf y * Real.log (p.pmf y / q.pmf y)) - (p.pmf y - q.pmf y) =
        (∫ γ in Set.Ioi (1 : ℝ), (1 / γ) * max (p.pmf y - γ * q.pmf y) 0) +
        (∫ t in Set.Ioi (1 : ℝ), (1 / t ^ 2) * max (q.pmf y - t * p.pmf y) 0) := by
      intro y _
      by_cases hp0 : p.pmf y = 0
      · rw [if_pos hp0, hp0]
        simpa using kl_zero_hockeyStick_eq (q.nonneg y)
      · rw [if_neg hp0]
        have hp_pos : 0 < p.pmf y := lt_of_le_of_ne (p.nonneg y) (Ne.symm hp0)
        have hq_pos : 0 < q.pmf y := lt_of_le_of_ne (q.nonneg y) (fun h => hp0 (hpq_ac y h.symm))
        exact kl_pointwise_hockeyStick_eq hp_pos hq_pos
    have hsum_eq : klDivGroup p q =
        (∑ y ∈ F, ∫ γ in Set.Ioi (1 : ℝ), (1 / γ) * max (p.pmf y - γ * q.pmf y) 0) +
        (∑ y ∈ F, ∫ t in Set.Ioi (1 : ℝ), (1 / t ^ 2) * max (q.pmf y - t * p.pmf y) 0) := by
      have h0 : ∑ y ∈ F, ((if p.pmf y = 0 then 0 else p.pmf y * Real.log (p.pmf y / q.pmf y)) - (p.pmf y - q.pmf y)) = klDivGroup p q := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_p, hsum_q, sub_self, sub_zero, htsum]
      rw [← h0, Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    rw [hsum_eq]
    have hint1 : ∀ y ∈ F, IntegrableOn (fun γ : ℝ => (1 / γ) * max (p.pmf y - γ * q.pmf y) 0) (Set.Ioi 1) volume :=
      fun y _ => (kl_pointwise_hockeyStick_integrable (p.nonneg y) (q.nonneg y) (hpq_ac y)).1
    have hint2 : ∀ y ∈ F, IntegrableOn (fun t : ℝ => (1 / t ^ 2) * max (q.pmf y - t * p.pmf y) 0) (Set.Ioi 1) volume :=
      fun y _ => (kl_pointwise_hockeyStick_integrable (p.nonneg y) (q.nonneg y) (hpq_ac y)).2
    rw [← setIntegral_finset_sum' F hint1, ← setIntegral_finset_sum' F hint2]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun γ _ => ?_
      rw [← Finset.mul_sum]; congr 1
      unfold hockeyStick
      rw [tsum_eq_sum (s := F) (fun y hy => by rw [hp_supp y hy, hq_supp y hy]; simp)]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [← Finset.mul_sum]; congr 1
      unfold hockeyStick
      rw [tsum_eq_sum (s := F) (fun y hy => by rw [hp_supp y hy, hq_supp y hy]; simp)]
  -- Express `klDivFin μ ν` as hockey-stick integral over `(1, ∞)`.
  have hint_μν1 : IntegrableOn (fun γ : ℝ => (1 / γ) * hockeyStickFin γ μ ν) (Set.Ioi 1) volume := by
    have hsum : IntegrableOn (fun γ : ℝ => ∑ x : X, (1 / γ) * max (μ.pmf x - γ * ν.pmf x) 0) (Set.Ioi 1) volume :=
      integrableOn_finset_sum' Finset.univ fun x _ => (kl_pointwise_hockeyStick_integrable (μ.nonneg x) (ν.nonneg x) (hac x)).1
    exact hsum.congr_fun (fun γ _ => by unfold hockeyStickFin; rw [Finset.mul_sum]) measurableSet_Ioi
  have hint_μν2 : IntegrableOn (fun t : ℝ => (1 / t ^ 2) * hockeyStickFin t ν μ) (Set.Ioi 1) volume := by
    have hsum : IntegrableOn (fun t : ℝ => ∑ x : X, (1 / t ^ 2) * max (ν.pmf x - t * μ.pmf x) 0) (Set.Ioi 1) volume :=
      integrableOn_finset_sum' Finset.univ fun x _ => (kl_pointwise_hockeyStick_integrable (μ.nonneg x) (ν.nonneg x) (hac x)).2
    exact hsum.congr_fun (fun t _ => by unfold hockeyStickFin; rw [Finset.mul_sum]) measurableSet_Ioi
  have hkl_μν : klDivFin μ ν =
      (∫ γ in Set.Ioi (1 : ℝ), (1 / γ) * hockeyStickFin γ μ ν) +
      (∫ t in Set.Ioi (1 : ℝ), (1 / t ^ 2) * hockeyStickFin t ν μ) := by
    have hpt : ∀ x : X, (if μ.pmf x = 0 then 0 else μ.pmf x * Real.log (μ.pmf x / ν.pmf x)) - (μ.pmf x - ν.pmf x) =
        (∫ γ in Set.Ioi (1 : ℝ), (1 / γ) * max (μ.pmf x - γ * ν.pmf x) 0) +
        (∫ t in Set.Ioi (1 : ℝ), (1 / t ^ 2) * max (ν.pmf x - t * μ.pmf x) 0) := by
      intro x
      by_cases hμ0 : μ.pmf x = 0
      · rw [if_pos hμ0, hμ0]
        simpa using kl_zero_hockeyStick_eq (ν.nonneg x)
      · rw [if_neg hμ0]
        have hμ_pos : 0 < μ.pmf x := lt_of_le_of_ne (μ.nonneg x) (Ne.symm hμ0)
        have hν_pos : 0 < ν.pmf x := lt_of_le_of_ne (ν.nonneg x) (fun h => hμ0 (hac x h.symm))
        exact kl_pointwise_hockeyStick_eq hμ_pos hν_pos
    have h0 : ∑ x : X, ((if μ.pmf x = 0 then 0 else μ.pmf x * Real.log (μ.pmf x / ν.pmf x)) - (μ.pmf x - ν.pmf x)) = klDivFin μ ν := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, μ.sum_one, ν.sum_one, sub_self, sub_zero]; rfl
    rw [← h0, Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib]
    rw [← setIntegral_finset_sum' Finset.univ (fun x _ => (kl_pointwise_hockeyStick_integrable (μ.nonneg x) (ν.nonneg x) (hac x)).1),
        ← setIntegral_finset_sum' Finset.univ (fun x _ => (kl_pointwise_hockeyStick_integrable (μ.nonneg x) (ν.nonneg x) (hac x)).2)]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun γ _ => by unfold hockeyStickFin; rw [Finset.mul_sum]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by unfold hockeyStickFin; rw [Finset.mul_sum]
  -- Apply `hockeyStick_channel_contraction` inside both integrals!
  have hint_pq1 : IntegrableOn (fun γ : ℝ => (1 / γ) * hockeyStick γ p q) (Set.Ioi 1) volume := by
    have hsum : IntegrableOn (fun γ : ℝ => ∑ y ∈ F, (1 / γ) * max (p.pmf y - γ * q.pmf y) 0) (Set.Ioi 1) volume :=
      integrableOn_finset_sum' F fun y _ => (kl_pointwise_hockeyStick_integrable (p.nonneg y) (q.nonneg y) (hpq_ac y)).1
    exact hsum.congr_fun (fun γ _ => by
      dsimp only; rw [← Finset.mul_sum]; congr 1; unfold hockeyStick
      rw [tsum_eq_sum (s := F) (fun y hy => by rw [hp_supp y hy, hq_supp y hy]; simp)]) measurableSet_Ioi
  have hint_pq2 : IntegrableOn (fun t : ℝ => (1 / t ^ 2) * hockeyStick t q p) (Set.Ioi 1) volume := by
    have hsum : IntegrableOn (fun t : ℝ => ∑ y ∈ F, (1 / t ^ 2) * max (q.pmf y - t * p.pmf y) 0) (Set.Ioi 1) volume :=
      integrableOn_finset_sum' F fun y _ => (kl_pointwise_hockeyStick_integrable (p.nonneg y) (q.nonneg y) (hpq_ac y)).2
    exact hsum.congr_fun (fun t _ => by
      dsimp only; rw [← Finset.mul_sum]; congr 1; unfold hockeyStick
      rw [tsum_eq_sum (s := F) (fun y hy => by rw [hp_supp y hy, hq_supp y hy]; simp)]) measurableSet_Ioi
  rw [hkl_pq, hkl_μν, mul_add, ← integral_const_mul, ← integral_const_mul]
  refine add_le_add ?_ ?_
  · refine setIntegral_mono_on hint_pq1 (hint_μν1.const_mul η) measurableSet_Ioi fun γ hγ => ?_
    have hγ1 : 1 ≤ γ := le_of_lt hγ
    have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
    calc (1 / γ) * hockeyStick γ p q
        ≤ (1 / γ) * (η * hockeyStickFin γ μ ν) :=
          mul_le_mul_of_nonneg_left (hockeyStick_channel_contraction K hη_nn hη hγ1 μ ν) (by positivity)
      _ = η * ((1 / γ) * hockeyStickFin γ μ ν) := by ring
  · refine setIntegral_mono_on hint_pq2 (hint_μν2.const_mul η) measurableSet_Ioi fun t ht => ?_
    have ht1 : 1 ≤ t := le_of_lt ht
    calc (1 / t ^ 2) * hockeyStick t q p
        ≤ (1 / t ^ 2) * (η * hockeyStickFin t ν μ) :=
          mul_le_mul_of_nonneg_left (hockeyStick_channel_contraction K hη_nn hη ht1 ν μ) (by positivity)
      _ = η * ((1 / t ^ 2) * hockeyStickFin t ν μ) := by ring

/-- Pointwise KL tangent inequality: for `a, b ≥ 0` and `A, B > 0`,
    `a * log(A / B) + (a - b * (A / B)) ≤ (if a = 0 then 0 else a * log(a / b))` (when `b = 0 → a = 0`).
    Used for joint convexity of KL divergence under integration. -/
lemma kl_pointwise_tangent_le {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0)
    (hA : 0 < A) (hB : 0 < B) :
    a * Real.log (A / B) + (a - b * (A / B)) ≤ if a = 0 then 0 else a * Real.log (a / b) := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [zero_mul, zero_sub, zero_add, ↓reduceIte, neg_nonpos]
    exact mul_nonneg hb (div_pos hA hB).le
  · rw [if_neg ha0]
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h => ha0 (hab h.symm))
    -- Equivalent to `log ((b * A) / (a * B)) ≤ (b * A) / (a * B) - 1`, which is `Real.log_le_sub_one_of_pos`!
    have hr_pos : 0 < (b * A) / (a * B) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hr_pos
    have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
    have hrew1 : a * Real.log ((b * A) / (a * B)) = a * Real.log (A / B) - a * Real.log (a / b) := by
      have hdiv : (b * A) / (a * B) = (A / B) / (a / b) := by field_simp [ha_pos.ne', hb_pos.ne', hB.ne']
      rw [hdiv, Real.log_div (div_pos hA hB).ne' (div_pos ha_pos hb_pos).ne']; ring
    have hrew2 : a * ((b * A) / (a * B) - 1) = b * (A / B) - a := by field_simp [ha_pos.ne', hB.ne']
    linarith

/-- Joint convexity of KL divergence under integration on `Set.Ioo (0 : ℝ) 1` for finite-support PMFs:
    If `P u, Q u` are supported on a common `F : Finset β`, `P u ≪ Q u` for a.e. `u ∈ (0, 1)`,
    `A y = ∫ u in (0, 1), (P u).pmf y`, `B y = ∫ u in (0, 1), (Q u).pmf y`, then
    `klDivGroup A B ≤ ∫ u in (0, 1), klDivGroup (P u) (Q u)`. -/
lemma klDivGroup_le_integral_Ioo {β : Type*} (F : Finset β)
    (P Q : ℝ → GroupPMF β) (A B : GroupPMF β)
    (hP_supp : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ y : β, y ∉ F → (P u).pmf y = 0)
    (hQ_supp : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ y : β, y ∉ F → (Q u).pmf y = 0)
    (hA_supp : ∀ y : β, y ∉ F → A.pmf y = 0)
    (hB_supp : ∀ y : β, y ∉ F → B.pmf y = 0)
    (hP_int : ∀ y ∈ F, IntegrableOn (fun u => (P u).pmf y) (Set.Ioo 0 1) volume)
    (hQ_int : ∀ y ∈ F, IntegrableOn (fun u => (Q u).pmf y) (Set.Ioo 0 1) volume)
    (hA_eq : ∀ y ∈ F, A.pmf y = ∫ u in Set.Ioo (0 : ℝ) 1, (P u).pmf y)
    (hB_eq : ∀ y ∈ F, B.pmf y = ∫ u in Set.Ioo (0 : ℝ) 1, (Q u).pmf y)
    (hac : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ F, (Q u).pmf y = 0 → (P u).pmf y = 0)
    (hkl_int : ∀ y ∈ F, IntegrableOn (fun u => if (P u).pmf y = 0 then 0 else (P u).pmf y * Real.log ((P u).pmf y / (Q u).pmf y))
      (Set.Ioo 0 1) volume) :
    klDivGroup A B ≤ ∫ u in Set.Ioo (0 : ℝ) 1, klDivGroup (P u) (Q u) := by
  have hklA : klDivGroup A B = ∑ y ∈ F, if A.pmf y = 0 then 0 else A.pmf y * Real.log (A.pmf y / B.pmf y) := by
    unfold klDivGroup; rw [tsum_eq_sum (s := F) fun y hy => by rw [if_pos (hA_supp y hy)]]
  have hklPQ : ∫ u in Set.Ioo (0 : ℝ) 1, klDivGroup (P u) (Q u) =
      ∑ y ∈ F, ∫ u in Set.Ioo (0 : ℝ) 1, if (P u).pmf y = 0 then 0 else (P u).pmf y * Real.log ((P u).pmf y / (Q u).pmf y) := by
    rw [← setIntegral_finset_sum' F hkl_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    unfold klDivGroup; rw [tsum_eq_sum (s := F) fun y hy => by rw [if_pos (hP_supp u hu y hy)]]
  rw [hklA, hklPQ]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases hA0 : A.pmf y = 0
  · rw [if_pos hA0]
    -- `A.pmf y = 0` and `(P u).pmf y ≥ 0` implies `(P u).pmf y = 0` a.e. on `(0, 1)`!
    have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), (P u).pmf y = 0 := by
      have h0 : ∫ u in Set.Ioo (0 : ℝ) 1, (P u).pmf y = 0 := (hA_eq y hy).symm.trans hA0
      exact (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun u => (P u).nonneg y) (hP_int y hy)).mp h0
    have hae_kl : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        (if (P u).pmf y = 0 then 0 else (P u).pmf y * Real.log ((P u).pmf y / (Q u).pmf y)) = 0 :=
      hae.mono fun u hu => by rw [if_pos hu]
    rw [integral_congr_ae hae_kl, integral_zero]
  · rw [if_neg hA0]
    have hA_pos : 0 < A.pmf y := lt_of_le_of_ne (A.nonneg y) (Ne.symm hA0)
    have hB_pos : 0 < B.pmf y := by
      by_contra hB0
      have hBeq : B.pmf y = 0 := le_antisymm (not_lt.mp hB0) (B.nonneg y)
      have haeQ : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), (Q u).pmf y = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun u => (Q u).nonneg y) (hQ_int y hy)).mp
          ((hB_eq y hy).symm.trans hBeq)
      have haeP : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), (P u).pmf y = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, haeQ] with u hu hqu
        exact hac u hu y hy hqu
      have hA_zero : A.pmf y = 0 := by rw [hA_eq y hy, integral_congr_ae haeP, integral_zero]
      exact hA0 hA_zero
    -- Integrate the pointwise tangent inequality!
    have htan_int : IntegrableOn (fun u => (P u).pmf y * Real.log (A.pmf y / B.pmf y) +
        ((P u).pmf y - (Q u).pmf y * (A.pmf y / B.pmf y))) (Set.Ioo 0 1) volume :=
      ((hP_int y hy).mul_const _).add ((hP_int y hy).sub ((hQ_int y hy).mul_const _))
    have htan_val : ∫ u in Set.Ioo (0 : ℝ) 1, ((P u).pmf y * Real.log (A.pmf y / B.pmf y) +
        ((P u).pmf y - (Q u).pmf y * (A.pmf y / B.pmf y))) = A.pmf y * Real.log (A.pmf y / B.pmf y) := by
      have hi1 : IntegrableOn (fun u => (P u).pmf y * Real.log (A.pmf y / B.pmf y)) (Set.Ioo 0 1) volume :=
        (hP_int y hy).mul_const _
      have hi2 : IntegrableOn (fun u => (P u).pmf y - (Q u).pmf y * (A.pmf y / B.pmf y)) (Set.Ioo 0 1) volume :=
        (hP_int y hy).sub ((hQ_int y hy).mul_const _)
      rw [integral_add hi1 hi2, integral_sub (hP_int y hy) ((hQ_int y hy).mul_const _),
          integral_mul_const, integral_mul_const, ← hA_eq y hy, ← hB_eq y hy]
      field_simp [hB_pos.ne']; ring
    rw [← htan_val]
    refine setIntegral_mono_on htan_int (hkl_int y hy) measurableSet_Ioo fun u hu => ?_
    exact kl_pointwise_tangent_le ((P u).nonneg y) ((Q u).nonneg y) (hac u hu y hy) hA_pos hB_pos

end DobrushinContraction

section CarryPhaseAndConcavity

/-- Successive carry-jitter difference `d_n(W) := A_{n+1}(W) - A_n(W)` for `n ≥ 1`. -/
noncomputable def carryDiff (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W : GroupPMF ℤ) : ℝ :=
  carryJitterOverhead (n + 1) (by omega) r W - carryJitterOverhead n hn r W

/-- Conditional law of `J_{n+1}` given `(F_{n+1} = g, F_n = f)` for `g, f ∈ (0, 1)`:
    since `J_{n+1} = J_n + 1_{f ≥ g}`, this is `carryCondDist n f` shifted by `0` if `f < g`
    and shifted by `+1` if `g ≤ f`. -/
noncomputable def carryCondGivenFG (n : ℕ) (hn : 1 ≤ n) (g f : ℝ) (hf0 : 0 < f) (hf1 : f < 1) :
    ProbDist (Fin (n + 1)) where
  pmf j :=
    if f < g then
      if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0
    else
      if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0
  nonneg j := by split_ifs <;> first | exact irwinHallPDF_nonneg _ _ | exact le_refl 0
  sum_one := by
    by_cases hfg : f < g
    · simp only [hfg, ↓reduceIte]
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last n).1 < n) := by simp
      rw [if_neg hlast, add_zero]
      have hterms : ∀ j : Fin n, (if (j.castSucc).1 < n then irwinHallPDF n (((j.castSucc).1 : ℝ) + f) else 0) =
          (carryCondDist n hn f hf0 hf1).pmf j := fun j => by
        rw [if_pos (show (j.castSucc).1 < n from j.2)]; rfl
      simp_rw [hterms]
      exact (carryCondDist n hn f hf0 hf1).sum_one
    · simp only [hfg, ↓reduceIte]
      rw [Fin.sum_univ_succ]
      have hzero : ¬ (1 ≤ (0 : Fin (n + 1)).1) := by simp
      rw [if_neg hzero, zero_add]
      have hterms : ∀ j : Fin n, (if 1 ≤ (j.succ).1 then irwinHallPDF n ((((j.succ).1 - 1 : ℕ) : ℝ) + f) else 0) =
          (carryCondDist n hn f hf0 hf1).pmf j := fun j => by
        rw [if_pos (by simp : 1 ≤ (j.succ).1)]; simp [carryCondDist]
      simp_rw [hterms]
      exact (carryCondDist n hn f hf0 hf1).sum_one

/-- Marginalizing `carryCondGivenFG n hn g f` over `f ∈ (0, 1)` recovers `carryCondDist (n + 1) _ g`:
    `∫ f in (0, 1), P(J_{n+1} = j | F_{n+1} = g, F_n = f) df = irwinHallPDF (n + 1) (j + g)`. -/
lemma carryCondGivenFG_integral_eq (n : ℕ) (hn : 1 ≤ n) (g : ℝ) (hg0 : 0 < g) (hg1 : g < 1)
    (j : Fin (n + 1)) :
    (∫ f in Set.Ioo (0 : ℝ) 1,
        if h : 0 < f ∧ f < 1 then (carryCondGivenFG n hn g f h.1 h.2).pmf j else 0) =
      irwinHallPDF (n + 1) ((j.1 : ℝ) + g) := by
  -- Express integrand on `(0, g)` and `(g, 1)` and substitute `u = g - f` / `u = 1 + g - f`!
  have hsplit : Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) g ∪ Set.Ico g 1 := by
    ext f; constructor
    · rintro ⟨h0, h1⟩; by_cases hfg : f < g
      · exact Or.inl ⟨h0, hfg⟩
      · exact Or.inr ⟨le_of_not_gt hfg, h1⟩
    · rintro (⟨h0, hfg⟩ | ⟨hgf, h1⟩)
      · exact ⟨h0, lt_trans hfg hg1⟩
      · exact ⟨lt_of_lt_of_le hg0 hgf, h1⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) g) (Set.Ico g 1) :=
    Set.disjoint_left.mpr fun f h1 h2 => not_lt_of_ge h2.1 h1.2
  have h1_eq : ∀ f ∈ Set.Ioo (0 : ℝ) g,
      (if h : 0 < f ∧ f < 1 then (carryCondGivenFG n hn g f h.1 h.2).pmf j else 0) =
        irwinHallPDF n ((j.1 : ℝ) + f) := by
    intro f hf
    rw [dif_pos ⟨hf.1, lt_trans hf.2 hg1⟩]
    unfold carryCondGivenFG; dsimp only; rw [if_pos hf.2]
    by_cases hjn : j.1 < n
    · rw [if_pos hjn]
    · rw [if_neg hjn]
      have hge : (n : ℝ) ≤ (j.1 : ℝ) + f := by
        have h1 : (n : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : n ≤ j.1)
        linarith [hf.1]
      exact (irwinHallPDF_eq_zero_of_ge n hge).symm
  have h2_eq : ∀ f ∈ Set.Ico g 1,
      (if h : 0 < f ∧ f < 1 then (carryCondGivenFG n hn g f h.1 h.2).pmf j else 0) =
        irwinHallPDF n (((j.1 : ℝ) - 1) + f) := by
    intro f hf
    rw [dif_pos ⟨lt_of_lt_of_le hg0 hf.1, hf.2⟩]
    unfold carryCondGivenFG; dsimp only; rw [if_neg (not_lt.mpr hf.1)]
    by_cases hj1 : 1 ≤ j.1
    · rw [if_pos hj1]; congr 1; rw [Nat.cast_sub hj1, Nat.cast_one]
    · rw [if_neg hj1]
      have hj0 : j.1 = 0 := by omega
      rw [hj0, Nat.cast_zero]
      exact (irwinHallPDF_eq_zero_of_lt_zero n (by linarith [hf.2])).symm
  have hint1 : IntegrableOn (fun f : ℝ => irwinHallPDF n ((j.1 : ℝ) + f)) (Set.Ioo (0 : ℝ) g) volume :=
    ((irwinHallPDF_integrable n).comp_add_left (j.1 : ℝ)).integrableOn
  have hint2 : IntegrableOn (fun f : ℝ => irwinHallPDF n (((j.1 : ℝ) - 1) + f)) (Set.Ico g 1) volume :=
    ((irwinHallPDF_integrable n).comp_add_left ((j.1 : ℝ) - 1)).integrableOn
  rw [hsplit, setIntegral_union hdisj measurableSet_Ico
      (hint1.congr_fun (fun f hf => (h1_eq f hf).symm) measurableSet_Ioo)
      (hint2.congr_fun (fun f hf => (h2_eq f hf).symm) measurableSet_Ico),
      setIntegral_congr_fun measurableSet_Ioo h1_eq,
      setIntegral_congr_fun measurableSet_Ico h2_eq]
  -- Convert both set integrals to interval integrals and combine into `∫_0^1 irwinHallPDF n (j + g - u) du`!
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hg0.le, ← intervalIntegral.integral_of_le hg1.le]
  have hsub1 : ∫ f in (0 : ℝ)..g, irwinHallPDF n ((j.1 : ℝ) + f) =
      ∫ u in (0 : ℝ)..g, irwinHallPDF n ((j.1 : ℝ) + g - u) := by
    have h := intervalIntegral.integral_comp_sub_left (f := fun t => irwinHallPDF n ((j.1 : ℝ) + t)) (a := 0) (b := g) g
    simp only [sub_self, sub_zero] at h
    convert h.symm using 1
    refine intervalIntegral.integral_congr fun u _ => by ring_nf
  have hsub2 : ∫ f in g..1, irwinHallPDF n (((j.1 : ℝ) - 1) + f) =
      ∫ u in g..1, irwinHallPDF n ((j.1 : ℝ) + g - u) := by
    have h := intervalIntegral.integral_comp_sub_left (f := fun t => irwinHallPDF n (((j.1 : ℝ) - 1) + t)) (a := g) (b := 1) (1 + g)
    have h1a : 1 + g - 1 = g := by ring
    have h1b : 1 + g - g = 1 := by ring
    rw [h1a, h1b] at h
    convert h.symm using 1
    refine intervalIntegral.integral_congr fun u _ => by ring_nf
  rw [hsub1, hsub2, intervalIntegral.integral_add_adjacent_intervals
      (((irwinHallPDF_integrable n).comp_sub_left ((j.1 : ℝ) + g)).intervalIntegrable (a := 0) (b := g))
      (((irwinHallPDF_integrable n).comp_sub_left ((j.1 : ℝ) + g)).intervalIntegrable (a := g) (b := 1))]
  cases n with
  | zero => omega
  | succ m => rfl

/-- Helper: `shiftPMF W s` has the same entropy as `W`. -/
lemma shiftPMF_entropy_eq (W : GroupPMF ℤ) (s : ℤ) : (shiftPMF W s).entropy = W.entropy := by
  unfold GroupPMF.entropy shiftPMF
  exact (Equiv.subRight s).tsum_eq (fun z => entTerm (W.pmf z))

/-- Helper: for any `μ : ProbDist (Fin k)` and finitely supported `W : GroupPMF ℤ`,
    `treeChannelMI μ (fun j => shiftPMF W (r * j)) = (channelPushforward μ (fun j => shiftPMF W (r * j))).entropy - W.entropy`. -/
lemma treeChannelMI_shiftPMF_eq_sub_entropy {k : ℕ} (μ : ProbDist (Fin k)) (r : ℕ)
    (W : GroupPMF ℤ) (hW : ∃ S : Finset ℤ, ∀ z : ℤ, z ∉ S → W.pmf z = 0) :
    treeChannelMI μ (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ))) =
      (channelPushforward μ (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))).entropy - W.entropy := by
  rcases hW with ⟨S, hS⟩
  let K : Fin k → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
  let M : GroupPMF ℤ := channelPushforward μ K
  let F : Finset ℤ := S.biUnion fun z => (Finset.univ : Finset (Fin k)).image fun j => z + (r : ℤ) * (j.1 : ℤ)
  have hK_supp : ∀ j : Fin k, ∀ y : ℤ, y ∉ F → (K j).pmf y = 0 := by
    intro j y hy
    change W.pmf (y - (r : ℤ) * (j.1 : ℤ)) = 0
    refine hS (y - (r : ℤ) * (j.1 : ℤ)) ?_
    intro hmem
    exact hy (Finset.mem_biUnion.mpr ⟨y - (r : ℤ) * (j.1 : ℤ), hmem,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, sub_add_cancel y _⟩⟩)
  have hM_supp : ∀ y : ℤ, y ∉ F → M.pmf y = 0 := fun y hy => by
    unfold M channelPushforward; dsimp only
    exact Finset.sum_eq_zero fun j _ => by rw [hK_supp j y hy, mul_zero]
  have hM_ent : M.entropy = ∑ y ∈ F, entTerm (M.pmf y) := by
    unfold GroupPMF.entropy
    rw [tsum_eq_sum (s := F) fun y hy => by rw [hM_supp y hy]; unfold entTerm; simp]
  have hK_ent : ∀ j : Fin k, (K j).entropy = ∑ y ∈ F, entTerm ((K j).pmf y) := fun j => by
    unfold GroupPMF.entropy
    rw [tsum_eq_sum (s := F) fun y hy => by rw [hK_supp j y hy]; unfold entTerm; simp]
  have hMI_fin : treeChannelMI μ K =
      ∑ j : Fin k, μ.pmf j * ∑ y ∈ F,
        if (K j).pmf y = 0 then 0 else (K j).pmf y * Real.log ((K j).pmf y / M.pmf y) := by
    unfold treeChannelMI
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [tsum_eq_sum (s := F) fun y hy => by rw [if_pos (hK_supp j y hy)]]
    rfl
  rw [hMI_fin]
  -- Split `log((K j) y / M y) = log((K j) y) - log(M y)`!
  have hsplit : ∑ j : Fin k, μ.pmf j * ∑ y ∈ F,
        (if (K j).pmf y = 0 then 0 else (K j).pmf y * Real.log ((K j).pmf y / M.pmf y)) =
      ∑ y ∈ F, entTerm (M.pmf y) - ∑ j : Fin k, μ.pmf j * ∑ y ∈ F, entTerm ((K j).pmf y) := by
    have hinner : ∀ j : Fin k, μ.pmf j * ∑ y ∈ F,
        (if (K j).pmf y = 0 then 0 else (K j).pmf y * Real.log ((K j).pmf y / M.pmf y)) =
        ∑ y ∈ F, (if (K j).pmf y = 0 then 0 else
          -(μ.pmf j * (K j).pmf y) * Real.log (M.pmf y) - μ.pmf j * entTerm ((K j).pmf y)) := by
      intro j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h0 : (K j).pmf y = 0
      · rw [if_pos h0, if_pos h0, mul_zero]
      · rw [if_neg h0, if_neg h0]
        by_cases hμ0 : μ.pmf j = 0
        · simp [hμ0]
        · have hK_pos : 0 < (K j).pmf y := lt_of_le_of_ne ((K j).nonneg y) (Ne.symm h0)
          have hμ_pos : 0 < μ.pmf j := lt_of_le_of_ne (μ.nonneg j) (Ne.symm hμ0)
          have hM_pos : 0 < M.pmf y := by
            have hle := Finset.single_le_sum (f := fun i => μ.pmf i * (K i).pmf y)
              (fun i _ => mul_nonneg (μ.nonneg i) ((K i).nonneg y)) (Finset.mem_univ j)
            exact lt_of_lt_of_le (mul_pos hμ_pos hK_pos) hle
          rw [Real.log_div hK_pos.ne' hM_pos.ne']
          unfold entTerm
          rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hK_pos))]
          ring
    simp_rw [hinner]
    have hdrop_ite : ∀ j : Fin k, ∀ y ∈ F,
        (if (K j).pmf y = 0 then 0 else
          -(μ.pmf j * (K j).pmf y) * Real.log (M.pmf y) - μ.pmf j * entTerm ((K j).pmf y)) =
        -(μ.pmf j * (K j).pmf y) * Real.log (M.pmf y) - μ.pmf j * entTerm ((K j).pmf y) := by
      intro j y _
      by_cases h0 : (K j).pmf y = 0
      · rw [if_pos h0, h0]; unfold entTerm; simp
      · rw [if_neg h0]
    have hrew : ∑ j : Fin k, ∑ y ∈ F, (if (K j).pmf y = 0 then 0 else
          -(μ.pmf j * (K j).pmf y) * Real.log (M.pmf y) - μ.pmf j * entTerm ((K j).pmf y)) =
        ∑ j : Fin k, ∑ y ∈ F, (-(μ.pmf j * (K j).pmf y) * Real.log (M.pmf y) - μ.pmf j * entTerm ((K j).pmf y)) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y hy => hdrop_ite j y hy
    rw [hrew]
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hsum_neg : ∑ j : Fin k, -(μ.pmf j * (K j).pmf y) * Real.log (M.pmf y) =
          -(M.pmf y) * Real.log (M.pmf y) := by
        simp_rw [neg_mul]
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        rfl
      rw [hsum_neg]
      unfold entTerm
      by_cases hM0 : M.pmf y ≤ 0
      · have hMeq : M.pmf y = 0 := le_antisymm hM0 (M.nonneg y)
        rw [if_pos hM0, hMeq]; simp
      · rw [if_neg hM0]
    · refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [hsplit, ← hM_ent]
  have hsum_ent : ∑ j : Fin k, μ.pmf j * ∑ y ∈ F, entTerm ((K j).pmf y) = W.entropy := by
    have h1 : ∀ j : Fin k, ∑ y ∈ F, entTerm ((K j).pmf y) = W.entropy := fun j => by
      rw [← hK_ent j]; exact shiftPMF_entropy_eq W _
    simp_rw [h1, ← Finset.sum_mul, μ.sum_one, one_mul]
  rw [hsum_ent]

/-- **Theorem 3(a) Carry-phase identity** (`eq:dn-ident`, finitely supported `W`):
    `d_n(W) = ∫ g in (0, 1), ∫ f in (0, 1), D(P_{f,g} ‖ Q_g)` where
    `P_{f,g} = Law(W + r J_{n+1} | F_n = f, F_{n+1} = g)` and `Q_g = Law(W + r J_{n+1} | F_{n+1} = g)`. -/
theorem carryDiff_eq_phaseMI_finSupp (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W : GroupPMF ℤ)
    (hW : ∃ S : Finset ℤ, ∀ z : ℤ, z ∉ S → W.pmf z = 0) :
    carryDiff n hn r W =
      ∫ g in Set.Ioo (0 : ℝ) 1, ∫ f in Set.Ioo (0 : ℝ) 1,
        if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
          klDivGroup
            (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) (fun j : Fin (n + 1) => shiftPMF W ((r : ℤ) * (j : ℤ))))
            (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2) (fun j : Fin (n + 1) => shiftPMF W ((r : ℤ) * (j : ℤ))))
        else 0 := by
  rcases hW with ⟨S, hS⟩
  have hW' : ∃ S : Finset ℤ, ∀ z : ℤ, z ∉ S → W.pmf z = 0 := ⟨S, hS⟩
  let K : Fin (n + 1) → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
  let Kn : Fin n → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
  let F : Finset ℤ := S.biUnion fun z => (Finset.univ : Finset (Fin (n + 1))).image fun j => z + (r : ℤ) * (j.1 : ℤ)
  have hK_supp : ∀ j : Fin (n + 1), ∀ y : ℤ, y ∉ F → (K j).pmf y = 0 := by
    intro j y hy
    change W.pmf (y - (r : ℤ) * (j.1 : ℤ)) = 0
    refine hS _ fun hmem => hy (Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, sub_add_cancel y _⟩⟩)
  -- Helper: `H(P_{f,g}) = H(channelPushforward (carryCondDist n f) Kn)`!
  have hP_ent_eq : ∀ g f : ℝ, (hg0 : 0 < g) → (hg1 : g < 1) → (hf0 : 0 < f) → (hf1 : f < 1) →
      (channelPushforward (carryCondGivenFG n hn g f hf0 hf1) K).entropy =
      (channelPushforward (carryCondDist n hn f hf0 hf1) Kn).entropy := by
    intro g f _ _ hf0 hf1
    by_cases hfg : f < g
    · have heq : channelPushforward (carryCondGivenFG n hn g f hf0 hf1) K =
          channelPushforward (carryCondDist n hn f hf0 hf1) Kn := by
        ext y; simp only [channelPushforward, carryCondGivenFG, hfg, ↓reduceIte]
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬ ((Fin.last n).1 < n) := by simp
        rw [if_neg hlast, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ => by rw [if_pos (show (j.castSucc).1 < n from j.2)]; rfl
      rw [heq]
    · have heq : channelPushforward (carryCondGivenFG n hn g f hf0 hf1) K =
          shiftPMF (channelPushforward (carryCondDist n hn f hf0 hf1) Kn) (r : ℤ) := by
        ext y; simp only [channelPushforward, carryCondGivenFG, shiftPMF, hfg, ↓reduceIte]
        rw [Fin.sum_univ_succ]
        have h0 : ¬ (1 ≤ (0 : Fin (n + 1)).1) := by simp
        rw [if_neg h0, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [if_pos (by simp : 1 ≤ (j.succ).1)]
        congr 1
        change W.pmf (y - (r : ℤ) * ((j.1 + 1 : ℕ) : ℤ)) = W.pmf (y - (r : ℤ) - (r : ℤ) * (j.1 : ℤ))
        congr 1; push_cast; ring
      rw [heq, shiftPMF_entropy_eq]
  -- Helper: `Q_g.pmf y = ∫ f in (0, 1), P_{f,g}.pmf y`!
  have hQ_eq_int : ∀ g : ℝ, (hg0 : 0 < g) → (hg1 : g < 1) → ∀ y : ℤ,
      (channelPushforward (carryCondDist (n + 1) (by omega) g hg0 hg1) K).pmf y =
      ∫ f in Set.Ioo (0 : ℝ) 1,
        if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0 := by
    intro g hg0 hg1 y
    have hrew : ∀ f ∈ Set.Ioo (0 : ℝ) 1,
        (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0) =
        ∑ j : Fin (n + 1), (if h : 0 < f ∧ f < 1 then (carryCondGivenFG n hn g f h.1 h.2).pmf j else 0) * (K j).pmf y := by
      intro f hf; rw [dif_pos (Set.mem_Ioo.mp hf)]; unfold channelPushforward; dsimp only
      refine Finset.sum_congr rfl fun j _ => by rw [dif_pos (Set.mem_Ioo.mp hf)]
    rw [setIntegral_congr_fun measurableSet_Ioo hrew]
    have hint_j : ∀ j : Fin (n + 1), IntegrableOn
        (fun f : ℝ => (if h : 0 < f ∧ f < 1 then (carryCondGivenFG n hn g f h.1 h.2).pmf j else 0) * (K j).pmf y)
        (Set.Ioo (0 : ℝ) 1) volume := by
      intro j
      refine (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
      · have hm_lt : Measurable (fun f : ℝ => if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0) := by
          by_cases hjn : j.1 < n
          · simp only [hjn, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)
          · simp only [hjn, ↓reduceIte]; exact measurable_const
        have hm_ge : Measurable (fun f : ℝ => if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0) := by
          by_cases hj1 : 1 ≤ j.1
          · simp only [hj1, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)
          · simp only [hj1, ↓reduceIte]; exact measurable_const
        have hm1 : Measurable (fun f : ℝ => if f < g then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0)
            else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0)) :=
          Measurable.ite measurableSet_Iio hm_lt hm_ge
        refine ((hm1.mul (measurable_const (a := (K j).pmf y))).aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
        rw [dif_pos (Set.mem_Ioo.mp hf)]; rfl
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
        rw [dif_pos (Set.mem_Ioo.mp hf), Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((carryCondGivenFG n hn g f hf.1 hf.2).nonneg j) ((K j).nonneg y))]
        have h1 : (carryCondGivenFG n hn g f hf.1 hf.2).pmf j ≤ 1 := by
          unfold carryCondGivenFG; dsimp only; split_ifs <;> first | exact irwinHallPDF_le_one _ _ | exact zero_le_one
        have h2 : (K j).pmf y ≤ 1 := by
          have := (K j).summable.le_tsum y (fun z _ => (K j).nonneg z)
          rw [(K j).tsum_one] at this; exact this
        nlinarith [(carryCondGivenFG n hn g f hf.1 hf.2).nonneg j, (K j).nonneg y]
    rw [setIntegral_finset_sum' Finset.univ (fun j _ => hint_j j)]
    unfold channelPushforward; dsimp only
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const ((K j).pmf y),
        carryCondGivenFG_integral_eq n hn g hg0 hg1 j]; rfl
  -- For fixed `g ∈ (0, 1)`, prove `H(Q_g) - ∫_0^1 H(P_{f,g}) df = ∫_0^1 klDivGroup P_{f,g} Q_g df`!
  have hinner_eq : ∀ g : ℝ, (hg0 : 0 < g) → (hg1 : g < 1) →
      (channelPushforward (carryCondDist (n + 1) (by omega) g hg0 hg1) K).entropy -
      (∫ f in Set.Ioo (0 : ℝ) 1,
        if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondDist n hn f h.1 h.2) Kn).entropy else 0) =
      ∫ f in Set.Ioo (0 : ℝ) 1,
        if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
          klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) K)
            (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2) K)
        else 0 := by
    intro g hg0 hg1
    let Qg := channelPushforward (carryCondDist (n + 1) (by omega) g hg0 hg1) K
    have hQg_supp : ∀ y : ℤ, y ∉ F → Qg.pmf y = 0 := fun y hy => by
      unfold Qg channelPushforward; dsimp only
      exact Finset.sum_eq_zero fun j _ => by rw [hK_supp j y hy, mul_zero]
    have hPf_supp : ∀ f : ℝ, ∀ hf0 : 0 < f, ∀ hf1 : f < 1, ∀ y : ℤ, y ∉ F →
        (channelPushforward (carryCondGivenFG n hn g f hf0 hf1) K).pmf y = 0 := fun f hf0 hf1 y hy => by
      unfold channelPushforward; dsimp only
      exact Finset.sum_eq_zero fun j _ => by rw [hK_supp j y hy, mul_zero]
    -- Rewrite `H(P_{f,g})` via `hP_ent_eq` and expand both `H(Q_g)` and `klDivGroup` as finite sums over `y ∈ F`!
    have hcont_ent : Continuous entTerm := continuous_entTerm'
    have hPf_meas : ∀ y ∈ F, AEMeasurable (fun f : ℝ =>
        if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      intro y _
      have hm : Measurable (fun f : ℝ => ∑ j : Fin (n + 1),
          (if f < g then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0)
           else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0)) * (K j).pmf y) :=
        Finset.measurable_sum Finset.univ fun j _ => by
          have hm_lt : Measurable (fun f : ℝ => if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0) := by
            by_cases hjn : j.1 < n
            · simp only [hjn, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)
            · simp only [hjn, ↓reduceIte]; exact measurable_const
          have hm_ge : Measurable (fun f : ℝ => if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0) := by
            by_cases hj1 : 1 ≤ j.1
            · simp only [hj1, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)
            · simp only [hj1, ↓reduceIte]; exact measurable_const
          exact (Measurable.ite measurableSet_Iio hm_lt hm_ge).mul measurable_const
      refine hm.aemeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
      rw [dif_pos (Set.mem_Ioo.mp hf)]; rfl
    have hPf_int : ∀ y ∈ F, IntegrableOn (fun f : ℝ =>
        if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0)
        (Set.Ioo (0 : ℝ) 1) volume := fun y hy =>
      (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono'
        (hPf_meas y hy).aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
          rw [dif_pos (Set.mem_Ioo.mp hf), Real.norm_eq_abs, abs_of_nonneg ((channelPushforward _ K).nonneg y)]
          have := (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K).summable.le_tsum y
            (fun z _ => (channelPushforward _ K).nonneg z)
          rw [(channelPushforward _ K).tsum_one] at this; exact this)
    have hPf_ent_int : ∀ y ∈ F, IntegrableOn (fun f : ℝ =>
        entTerm (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0))
        (Set.Ioo (0 : ℝ) 1) volume := fun y hy =>
      (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono'
        (hcont_ent.measurable.comp_aemeasurable (hPf_meas y hy)).aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
          rw [dif_pos (Set.mem_Ioo.mp hf), Real.norm_eq_abs]
          have hnn : 0 ≤ (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K).pmf y := (channelPushforward _ K).nonneg y
          have hle1 : (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K).pmf y ≤ 1 := by
            have := (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K).summable.le_tsum y
              (fun z _ => (channelPushforward _ K).nonneg z)
            rw [(channelPushforward _ K).tsum_one] at this; exact this
          rw [abs_of_nonneg (entTerm_nonneg hnn hle1)]
          exact entTerm_le_one' hnn hle1)
    -- Note: if `Qg.pmf y = 0`, then `P_{f,g}.pmf y = 0` for a.e. `f ∈ (0, 1)`!
    have hQg_zero_ae : ∀ y ∈ F, Qg.pmf y = 0 →
        ∀ᵐ f ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
          (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0) = 0 := by
      intro y hy h0
      have hint0 : ∫ f in Set.Ioo (0 : ℝ) 1,
          (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0) = 0 :=
        (hQ_eq_int g hg0 hg1 y).symm.trans h0
      exact (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun f => by
        split_ifs <;> first | exact (channelPushforward _ K).nonneg y | exact le_refl 0) (hPf_int y hy)).mp hint0
    -- Prove term-by-term for each `y ∈ F`:
    -- `entTerm (Qg.pmf y) - ∫ f, entTerm (P_{f,g}.pmf y) = ∫ f, kl_term(P_{f,g}.pmf y, Qg.pmf y)`!
    have hterm_y : ∀ y ∈ F,
        IntegrableOn (fun f : ℝ => if h : 0 < f ∧ f < 1 then
          let pv := (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y
          if pv = 0 then 0 else pv * Real.log (pv / Qg.pmf y) else 0) (Set.Ioo (0 : ℝ) 1) volume ∧
        entTerm (Qg.pmf y) - ∫ f in Set.Ioo (0 : ℝ) 1,
          entTerm (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0) =
        ∫ f in Set.Ioo (0 : ℝ) 1, if h : 0 < f ∧ f < 1 then
          let pv := (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y
          if pv = 0 then 0 else pv * Real.log (pv / Qg.pmf y) else 0 := by
      intro y hy
      by_cases hQ0 : Qg.pmf y = 0
      · have hae := hQg_zero_ae y hy hQ0
        have hae_kl : ∀ᵐ f ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
            (if h : 0 < f ∧ f < 1 then
              let pv := (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y
              if pv = 0 then 0 else pv * Real.log (pv / Qg.pmf y) else 0) = 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with f hf hpf
          rw [dif_pos (Set.mem_Ioo.mp hf)] at hpf ⊢; dsimp only; rw [if_pos hpf]
        have hae_ent : ∀ᵐ f ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
            entTerm (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0) = 0 :=
          hae.mono fun f hf => by rw [hf]; unfold entTerm; simp
        refine ⟨(integrableOn_zero (μ := volume) (s := Set.Ioo (0 : ℝ) 1)).congr (hae_kl.mono fun _ h => h.symm), ?_⟩
        rw [integral_congr_ae hae_ent, integral_congr_ae hae_kl, hQ0]
        unfold entTerm; simp
      · have hQ_pos : 0 < Qg.pmf y := lt_of_le_of_ne (Qg.nonneg y) (Ne.symm hQ0)
        have hae_rew : ∀ᵐ f ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
            (if h : 0 < f ∧ f < 1 then
              let pv := (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y
              if pv = 0 then 0 else pv * Real.log (pv / Qg.pmf y) else 0) =
            -((if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0) * Real.log (Qg.pmf y)) -
            entTerm (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
          rw [dif_pos (Set.mem_Ioo.mp hf), dif_pos (Set.mem_Ioo.mp hf)]
          dsimp only
          set pv := (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K).pmf y
          by_cases hp0 : pv = 0
          · rw [if_pos hp0, hp0]; unfold entTerm; simp
          · rw [if_neg hp0]
            have hp_pos : 0 < pv := lt_of_le_of_ne ((channelPushforward _ K).nonneg y) (Ne.symm hp0)
            rw [Real.log_div hp_pos.ne' hQ_pos.ne']
            unfold entTerm; rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hp_pos))]; ring
        have hint_neg : IntegrableOn (fun f : ℝ =>
            -((if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0) * Real.log (Qg.pmf y)))
            (Set.Ioo (0 : ℝ) 1) volume := ((hPf_int y hy).mul_const (Real.log (Qg.pmf y))).neg
        have hint_rhs : IntegrableOn (fun f : ℝ =>
            -((if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0) * Real.log (Qg.pmf y)) -
            entTerm (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0))
            (Set.Ioo (0 : ℝ) 1) volume :=
          hint_neg.sub (hPf_ent_int y hy)
        refine ⟨hint_rhs.congr (hae_rew.mono fun _ h => h.symm), ?_⟩
        rw [integral_congr_ae hae_rew, integral_sub hint_neg (hPf_ent_int y hy),
            integral_neg, integral_mul_const, ← hQ_eq_int g hg0 hg1 y]
        unfold entTerm; rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hQ_pos))]; ring
    -- Sum `hterm_y` over `y ∈ F`!
    have hQg_ent : Qg.entropy = ∑ y ∈ F, entTerm (Qg.pmf y) := by
      unfold GroupPMF.entropy; rw [tsum_eq_sum (s := F) fun y hy => by rw [hQg_supp y hy]; unfold entTerm; simp]
    have hPf_int_sum : (∫ f in Set.Ioo (0 : ℝ) 1,
        if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondDist n hn f h.1 h.2) Kn).entropy else 0) =
        ∑ y ∈ F, ∫ f in Set.Ioo (0 : ℝ) 1,
          entTerm (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y else 0) := by
      rw [← setIntegral_finset_sum' F hPf_ent_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun f hf => ?_
      rw [dif_pos (Set.mem_Ioo.mp hf), ← hP_ent_eq g f hg0 hg1 hf.1 hf.2]
      unfold GroupPMF.entropy
      rw [tsum_eq_sum (s := F) fun y hy => by rw [hPf_supp f hf.1 hf.2 y hy]; unfold entTerm; simp]
      refine Finset.sum_congr rfl fun y _ => by rw [dif_pos (Set.mem_Ioo.mp hf)]
    have hkl_int_sum : (∫ f in Set.Ioo (0 : ℝ) 1,
        if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
          klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) K)
            (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2) K)
        else 0) =
        ∑ y ∈ F, ∫ f in Set.Ioo (0 : ℝ) 1, if h : 0 < f ∧ f < 1 then
          let pv := (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y
          if pv = 0 then 0 else pv * Real.log (pv / Qg.pmf y) else 0 := by
      rw [← setIntegral_finset_sum' F fun y hy => (hterm_y y hy).1]
      refine setIntegral_congr_fun measurableSet_Ioo fun f hf => ?_
      rw [dif_pos ⟨⟨hg0, hg1⟩, Set.mem_Ioo.mp hf⟩]
      unfold klDivGroup
      rw [tsum_eq_sum (s := F) fun y hy => by rw [if_pos (hPf_supp f hf.1 hf.2 y hy)]]
      refine Finset.sum_congr rfl fun y _ => by rw [dif_pos (Set.mem_Ioo.mp hf)]
    rw [hQg_ent, hPf_int_sum, hkl_int_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y hy => (hterm_y y hy).2
  -- Shared integrability of `g ↦ H(Q_g)` on `(0, 1)`!
  have hint_Q : IntegrableOn (fun g : ℝ => if h : 0 < g ∧ g < 1 then
      (channelPushforward (carryCondDist (n + 1) (by omega) g h.1 h.2) K).entropy else 0) (Set.Ioo (0 : ℝ) 1) volume := by
    have hm : Measurable (fun g : ℝ => ∑ y ∈ F, entTerm (∑ j : Fin (n + 1), irwinHallPDF (n + 1) ((j.1 : ℝ) + g) * (K j).pmf y)) :=
      Finset.measurable_sum F fun y _ => continuous_entTerm'.measurable.comp
        (Finset.measurable_sum Finset.univ fun j _ => ((irwinHallPDF_measurable (n + 1)).comp (measurable_const.add measurable_id)).mul measurable_const)
    refine (integrableOn_const (μ := volume) (C := (F.card : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
    · refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with g hg
      rw [dif_pos (Set.mem_Ioo.mp hg)]; unfold GroupPMF.entropy
      rw [tsum_eq_sum (s := F) fun y hy => by
        have : (channelPushforward (carryCondDist (n + 1) (by omega) g hg.1 hg.2) K).pmf y = 0 := by
          unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hK_supp j y hy, mul_zero]
        rw [this]; unfold entTerm; simp]
      rfl
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with g hg
      rw [dif_pos (Set.mem_Ioo.mp hg), Real.norm_eq_abs]
      have hsum_eq : (channelPushforward (carryCondDist (n + 1) (by omega) g hg.1 hg.2) K).entropy =
          ∑ y ∈ F, entTerm ((channelPushforward (carryCondDist (n + 1) (by omega) g hg.1 hg.2) K).pmf y) := by
        unfold GroupPMF.entropy
        rw [tsum_eq_sum (s := F) fun y hy => by
          have : (channelPushforward (carryCondDist (n + 1) (by omega) g hg.1 hg.2) K).pmf y = 0 := by
            unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hK_supp j y hy, mul_zero]
          rw [this]; unfold entTerm; simp]
      rw [hsum_eq, abs_of_nonneg (Finset.sum_nonneg fun y _ => entTerm_nonneg ((channelPushforward _ K).nonneg y) (by
        have := (channelPushforward (carryCondDist (n + 1) (by omega) g hg.1 hg.2) K).summable.le_tsum y
          (fun z _ => (channelPushforward _ K).nonneg z)
        rw [(channelPushforward _ K).tsum_one] at this; exact this))]
      calc ∑ y ∈ F, entTerm ((channelPushforward (carryCondDist (n + 1) (by omega) g hg.1 hg.2) K).pmf y)
          ≤ ∑ _y ∈ F, (1 : ℝ) := Finset.sum_le_sum fun y _ => entTerm_le_one' ((channelPushforward _ K).nonneg y) (by
            have := (channelPushforward (carryCondDist (n + 1) (by omega) g hg.1 hg.2) K).summable.le_tsum y
              (fun z _ => (channelPushforward _ K).nonneg z)
            rw [(channelPushforward _ K).tsum_one] at this; exact this)
        _ = (F.card : ℝ) := by simp
  -- Finally integrate `hinner_eq` over `g ∈ (0, 1)`!
  unfold carryDiff carryJitterOverhead
  have h1 : (∫ g in Set.Ioo (0 : ℝ) 1, if h : 0 < g ∧ g < 1 then
        treeChannelMI (carryCondDist (n + 1) (by omega) g h.1 h.2) K else 0) =
      (∫ g in Set.Ioo (0 : ℝ) 1, if h : 0 < g ∧ g < 1 then
        (channelPushforward (carryCondDist (n + 1) (by omega) g h.1 h.2) K).entropy else 0) - W.entropy := by
    have hrew : ∀ g ∈ Set.Ioo (0 : ℝ) 1,
        (if h : 0 < g ∧ g < 1 then treeChannelMI (carryCondDist (n + 1) (by omega) g h.1 h.2) K else 0) =
        (if h : 0 < g ∧ g < 1 then (channelPushforward (carryCondDist (n + 1) (by omega) g h.1 h.2) K).entropy else 0) - W.entropy :=
      fun g hg => by rw [dif_pos (Set.mem_Ioo.mp hg), dif_pos (Set.mem_Ioo.mp hg), treeChannelMI_shiftPMF_eq_sub_entropy _ r W hW']
    rw [setIntegral_congr_fun measurableSet_Ioo hrew,
        integral_sub hint_Q (integrableOn_const (μ := volume) (hs := measure_Ioo_lt_top.ne)),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
    norm_num
  have h2 : (∫ f in Set.Ioo (0 : ℝ) 1, if h : 0 < f ∧ f < 1 then
        treeChannelMI (carryCondDist n hn f h.1 h.2) Kn else 0) =
      (∫ f in Set.Ioo (0 : ℝ) 1, if h : 0 < f ∧ f < 1 then
        (channelPushforward (carryCondDist n hn f h.1 h.2) Kn).entropy else 0) - W.entropy := by
    have hrew : ∀ f ∈ Set.Ioo (0 : ℝ) 1,
        (if h : 0 < f ∧ f < 1 then treeChannelMI (carryCondDist n hn f h.1 h.2) Kn else 0) =
        (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondDist n hn f h.1 h.2) Kn).entropy else 0) - W.entropy :=
      fun f hf => by rw [dif_pos (Set.mem_Ioo.mp hf), dif_pos (Set.mem_Ioo.mp hf), treeChannelMI_shiftPMF_eq_sub_entropy _ r W hW']
    have hint_P : IntegrableOn (fun f : ℝ => if h : 0 < f ∧ f < 1 then
        (channelPushforward (carryCondDist n hn f h.1 h.2) Kn).entropy else 0) (Set.Ioo (0 : ℝ) 1) volume := by
      have hKn_supp : ∀ j : Fin n, ∀ y : ℤ, y ∉ F → (Kn j).pmf y = 0 := fun j y hy =>
        hK_supp j.castSucc y hy
      have hm : Measurable (fun f : ℝ => ∑ y ∈ F, entTerm (∑ j : Fin n, irwinHallPDF n ((j.1 : ℝ) + f) * (Kn j).pmf y)) :=
        Finset.measurable_sum F fun y _ => continuous_entTerm'.measurable.comp
          (Finset.measurable_sum Finset.univ fun j _ => ((irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)).mul measurable_const)
      refine (integrableOn_const (μ := volume) (C := (F.card : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
      · refine hm.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
        rw [dif_pos (Set.mem_Ioo.mp hf)]; unfold GroupPMF.entropy
        rw [tsum_eq_sum (s := F) fun y hy => by
          have : (channelPushforward (carryCondDist n hn f hf.1 hf.2) Kn).pmf y = 0 := by
            unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hKn_supp j y hy, mul_zero]
          rw [this]; unfold entTerm; simp]
        rfl
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
        rw [dif_pos (Set.mem_Ioo.mp hf), Real.norm_eq_abs]
        have hsum_eq : (channelPushforward (carryCondDist n hn f hf.1 hf.2) Kn).entropy =
            ∑ y ∈ F, entTerm ((channelPushforward (carryCondDist n hn f hf.1 hf.2) Kn).pmf y) := by
          unfold GroupPMF.entropy
          rw [tsum_eq_sum (s := F) fun y hy => by
            have : (channelPushforward (carryCondDist n hn f hf.1 hf.2) Kn).pmf y = 0 := by
              unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hKn_supp j y hy, mul_zero]
            rw [this]; unfold entTerm; simp]
        rw [hsum_eq, abs_of_nonneg (Finset.sum_nonneg fun y _ => entTerm_nonneg ((channelPushforward _ Kn).nonneg y) (by
          have := (channelPushforward (carryCondDist n hn f hf.1 hf.2) Kn).summable.le_tsum y
            (fun z _ => (channelPushforward _ Kn).nonneg z)
          rw [(channelPushforward _ Kn).tsum_one] at this; exact this))]
        calc ∑ y ∈ F, entTerm ((channelPushforward (carryCondDist n hn f hf.1 hf.2) Kn).pmf y)
            ≤ ∑ _y ∈ F, (1 : ℝ) := Finset.sum_le_sum fun y _ => entTerm_le_one' ((channelPushforward _ Kn).nonneg y) (by
              have := (channelPushforward (carryCondDist n hn f hf.1 hf.2) Kn).summable.le_tsum y
                (fun z _ => (channelPushforward _ Kn).nonneg z)
              rw [(channelPushforward _ Kn).tsum_one] at this; exact this)
          _ = (F.card : ℝ) := by simp
    rw [setIntegral_congr_fun measurableSet_Ioo hrew,
        integral_sub hint_P (integrableOn_const (μ := volume) (hs := measure_Ioo_lt_top.ne)),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
    norm_num
  rw [h1, h2]
  have hsub_const : ((∫ g in Set.Ioo (0 : ℝ) 1, if h : 0 < g ∧ g < 1 then
        (channelPushforward (carryCondDist (n + 1) (by omega) g h.1 h.2) K).entropy else 0) - W.entropy) -
      ((∫ f in Set.Ioo (0 : ℝ) 1, if h : 0 < f ∧ f < 1 then
        (channelPushforward (carryCondDist n hn f h.1 h.2) Kn).entropy else 0) - W.entropy) =
      ∫ g in Set.Ioo (0 : ℝ) 1,
        ((if h : 0 < g ∧ g < 1 then (channelPushforward (carryCondDist (n + 1) (by omega) g h.1 h.2) K).entropy else 0) -
         (∫ f in Set.Ioo (0 : ℝ) 1, if h : 0 < f ∧ f < 1 then
            (channelPushforward (carryCondDist n hn f h.1 h.2) Kn).entropy else 0)) := by
    rw [integral_sub hint_Q (integrableOn_const (μ := volume) (hs := measure_Ioo_lt_top.ne)),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
    norm_num
  rw [hsub_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun g hg => ?_
  rw [dif_pos (Set.mem_Ioo.mp hg)]
  exact hinner_eq g hg.1 hg.2

/-- Nonnegativity of finite-support `klDivGroup p q` (Gibbs inequality). -/
lemma klDivGroup_nonneg_finSupp {β : Type*} (F : Finset β) (p q : GroupPMF β)
    (hp_supp : ∀ y : β, y ∉ F → p.pmf y = 0)
    (hq_supp : ∀ y : β, y ∉ F → q.pmf y = 0)
    (hac : ∀ y ∈ F, q.pmf y = 0 → p.pmf y = 0) :
    0 ≤ klDivGroup p q := by
  have htsum : klDivGroup p q = ∑ y ∈ F, if p.pmf y = 0 then 0 else p.pmf y * Real.log (p.pmf y / q.pmf y) := by
    unfold klDivGroup; rw [tsum_eq_sum (s := F) fun y hy => by rw [if_pos (hp_supp y hy)]]
  have hsum_p : ∑ y ∈ F, p.pmf y = 1 := by rw [← p.tsum_one, tsum_eq_sum (s := F) hp_supp]
  have hsum_q : ∑ y ∈ F, q.pmf y = 1 := by rw [← q.tsum_one, tsum_eq_sum (s := F) hq_supp]
  rw [htsum]
  have hge : ∑ y ∈ F, (p.pmf y - q.pmf y) ≤ ∑ y ∈ F, if p.pmf y = 0 then 0 else p.pmf y * Real.log (p.pmf y / q.pmf y) := by
    refine Finset.sum_le_sum fun y hy => ?_
    by_cases hp0 : p.pmf y = 0
    · rw [if_pos hp0, hp0, zero_sub]; linarith [q.nonneg y]
    · rw [if_neg hp0]
      have hp_pos : 0 < p.pmf y := lt_of_le_of_ne (p.nonneg y) (Ne.symm hp0)
      have hq_pos : 0 < q.pmf y := lt_of_le_of_ne (q.nonneg y) (fun h => hp0 (hac y hy h.symm))
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      rw [Real.log_div hq_pos.ne' hp_pos.ne'] at hmul
      rw [Real.log_div hp_pos.ne' hq_pos.ne']
      have hdiv : p.pmf y * (q.pmf y / p.pmf y - 1) = q.pmf y - p.pmf y := by field_simp [hp_pos.ne']
      linarith
  rw [Finset.sum_sub_distrib, hsum_p, hsum_q, sub_self] at hge
  exact hge

private lemma channelPushforward_carryCond_ac {n : ℕ} (hn : 1 ≤ n)
    {g f : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hf0 : 0 < f) (hf1 : f < 1)
    (K : Fin (n + 1) → GroupPMF ℤ) (y : ℤ)
    (hq0 : (channelPushforward (carryCondDist (n + 1) (by omega) g hg0 hg1) K).pmf y = 0) :
    (channelPushforward (carryCondGivenFG n hn g f hf0 hf1) K).pmf y = 0 := by
  have hq_sum : ∑ i : Fin (n + 1), (carryCondDist (n + 1) (by omega) g hg0 hg1).pmf i * (K i).pmf y = 0 := hq0
  have hq_terms : ∀ j : Fin (n + 1), (carryCondDist (n + 1) (by omega) g hg0 hg1).pmf j * (K j).pmf y = 0 :=
    fun j => (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg ((carryCondDist (n + 1) (by omega) g hg0 hg1).nonneg i) ((K i).nonneg y)).mp hq_sum j (Finset.mem_univ j)
  unfold channelPushforward; dsimp only
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj_pos : 0 < (carryCondDist (n + 1) (by omega) g hg0 hg1).pmf j := by
    change 0 < irwinHallPDF (n + 1) ((j.1 : ℝ) + g)
    exact irwinHallPDF_pos_on_Ioo (n + 1) (by omega) ((j.1 : ℝ) + g)
      (by linarith [show (0 : ℝ) ≤ (j.1 : ℝ) from Nat.cast_nonneg j.1, hg0])
      (by have hjle : (j.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.2)
          push_cast; linarith [hg1])
  rw [(mul_eq_zero.mp (hq_terms j)).resolve_left hj_pos.ne', mul_zero]

/-- **Theorem 3(a), nonnegativity**: `0 ≤ d_n(W)` for finitely supported `W`. -/
theorem carryDiff_nonneg_finSupp (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W : GroupPMF ℤ)
    (hW : ∃ S : Finset ℤ, ∀ z : ℤ, z ∉ S → W.pmf z = 0) :
    0 ≤ carryDiff n hn r W := by
  rw [carryDiff_eq_phaseMI_finSupp n hn r W hW]
  rcases hW with ⟨S, hS⟩
  let K : Fin (n + 1) → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
  let F : Finset ℤ := S.biUnion fun z => (Finset.univ : Finset (Fin (n + 1))).image fun j => z + (r : ℤ) * (j.1 : ℤ)
  have hK_supp : ∀ j : Fin (n + 1), ∀ y : ℤ, y ∉ F → (K j).pmf y = 0 := by
    intro j y hy
    change W.pmf (y - (r : ℤ) * (j.1 : ℤ)) = 0
    refine hS _ fun hmem => hy (Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, sub_add_cancel y _⟩⟩)
  refine setIntegral_nonneg measurableSet_Ioo fun g hg => ?_
  refine setIntegral_nonneg measurableSet_Ioo fun f hf => ?_
  rw [dif_pos ⟨Set.mem_Ioo.mp hg, Set.mem_Ioo.mp hf⟩]
  exact klDivGroup_nonneg_finSupp F _ _
    (fun y hy => by unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hK_supp j y hy, mul_zero])
    (fun y hy => by unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hK_supp j y hy, mul_zero])
    (fun y _ hq0 => channelPushforward_carryCond_ac hn hg.1 hg.2 hf.1 hf.2 K y hq0)

/-- **Multi-shift TV modulus** `θ_n(W, r) = max_{1 ≤ ℓ ≤ n} τ_{ℓ r}(W)`. -/
noncomputable def multiShiftTV (n : ℕ) (W : GroupPMF ℤ) (r : ℕ) : ℝ :=
  if h : 1 ≤ n then
    (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, h⟩⟩ fun ℓ => shiftTV W (ℓ * r)
  else 0

lemma multiShiftTV_nonneg (n : ℕ) (W : GroupPMF ℤ) (r : ℕ) : 0 ≤ multiShiftTV n W r := by
  unfold multiShiftTV
  split_ifs with h
  · have h0 : 0 ≤ shiftTV W (1 * r) := by
      rw [← tvDist_shift_eq_shiftTV]; unfold tvDist
      exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)
    exact le_trans h0 (Finset.le_sup' (fun ℓ : ℕ => shiftTV W (ℓ * r)) (Finset.mem_Icc.mpr ⟨le_refl 1, h⟩))
  · exact le_refl 0

lemma tvDist_shiftPMF_le_multiShiftTV {n : ℕ} (hn : 1 ≤ n) (W : GroupPMF ℤ) (r : ℕ)
    (j j' : Fin (n + 1)) :
    tvDist (shiftPMF W ((r : ℤ) * (j : ℤ))) (shiftPMF W ((r : ℤ) * (j' : ℤ))) ≤ multiShiftTV n W r := by
  by_cases hjj : j = j'
  · subst hjj; rw [show tvDist (shiftPMF W ((r : ℤ) * (j : ℤ))) (shiftPMF W ((r : ℤ) * (j : ℤ))) = 0 by
      unfold tvDist; simp]
    exact multiShiftTV_nonneg n W r
  · wlog hlt : j.1 < j'.1 generalizing j j'
    · have hgt : j'.1 < j.1 := by
        have hne : j.1 ≠ j'.1 := fun h => hjj (Fin.ext h); omega
      have hsymm : tvDist (shiftPMF W ((r : ℤ) * (j : ℤ))) (shiftPMF W ((r : ℤ) * (j' : ℤ))) =
          tvDist (shiftPMF W ((r : ℤ) * (j' : ℤ))) (shiftPMF W ((r : ℤ) * (j : ℤ))) := by
        unfold tvDist; congr 1; refine tsum_congr fun z => abs_sub_comm _ _
      rw [hsymm]; exact this j' j (Ne.symm hjj) hgt
    let ℓ : ℕ := j'.1 - j.1
    have hℓ_mem : ℓ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have htv_eq : tvDist (shiftPMF W ((r : ℤ) * (j : ℤ))) (shiftPMF W ((r : ℤ) * (j' : ℤ))) =
        shiftTV W (ℓ * r) := by
      rw [← tvDist_shift_eq_shiftTV W (ℓ * r)]
      unfold tvDist shiftPMF; congr 1
      let s : ℤ := (r : ℤ) * (j.1 : ℤ)
      rw [← (Equiv.addRight s).tsum_eq]
      refine tsum_congr fun z => ?_
      change |W.pmf (z + s - (r : ℤ) * (j.1 : ℤ)) - W.pmf (z + s - (r : ℤ) * (j'.1 : ℤ))| =
        |W.pmf z - W.pmf (z - ((ℓ * r : ℕ) : ℤ))|
      have h1 : z + s - (r : ℤ) * (j.1 : ℤ) = z := by dsimp only [s]; ring
      have h2 : z + s - (r : ℤ) * (j'.1 : ℤ) = z - ((ℓ * r : ℕ) : ℤ) := by
        have hℓz : (ℓ : ℤ) = (j'.1 : ℤ) - (j.1 : ℤ) := by omega
        dsimp only [s]; push_cast; rw [hℓz]; ring
      rw [h1, h2]
    rw [htv_eq]; unfold multiShiftTV; rw [dif_pos hn]
    exact Finset.le_sup' (fun k : ℕ => shiftTV W (k * r)) hℓ_mem

/-- Differential entropy `h(T_k) = ∫_ℝ entTerm (irwinHallPDF k x) dx` of the Irwin–Hall sum `T_k`. -/
noncomputable def irwinHallDiffEntropy (k : ℕ) : ℝ :=
  ∫ x : ℝ, entTerm (irwinHallPDF k x)

/-- Dirac-mass PMF at `0 : ℤ`. -/
noncomputable def diracZeroPMF : GroupPMF ℤ where
  pmf z := if z = 0 then 1 else 0
  nonneg z := by split_ifs <;> norm_num
  summable := summable_of_ne_finset_zero (s := {0}) fun z hz => by
    simp only [Finset.mem_singleton] at hz; simp [hz]
  tsum_one := by rw [tsum_eq_single (0 : ℤ) (fun z hz => by simp [hz])]; simp

/-- `A_k(diracZeroPMF)` at `r = 1` equals `irwinHallDiffEntropy k` (`h(T_k)`). -/
lemma carryJitterOverhead_diracZero_eq (k : ℕ) (hk : 1 ≤ k) :
    carryJitterOverhead k hk 1 diracZeroPMF = irwinHallDiffEntropy k := by
  have hdirac_ent : diracZeroPMF.entropy = 0 := by
    unfold GroupPMF.entropy diracZeroPMF
    rw [tsum_eq_single (0 : ℤ) (fun z hz => by simp [hz]; unfold entTerm; simp)]
    simp [entTerm]
  have hdirac_supp : ∃ S : Finset ℤ, ∀ z : ℤ, z ∉ S → diracZeroPMF.pmf z = 0 :=
    ⟨{0}, fun z hz => by simp only [Finset.mem_singleton] at hz; simp [diracZeroPMF, hz]⟩
  unfold carryJitterOverhead
  have hrew : ∀ f ∈ Set.Ioo (0 : ℝ) 1,
      (if h : 0 < f ∧ f < 1 then treeChannelMI (carryCondDist k hk f h.1 h.2)
          (fun j : Fin k => shiftPMF diracZeroPMF (((1 : ℕ) : ℤ) * (j : ℤ))) else 0) =
      ∑ j : Fin k, entTerm (irwinHallPDF k ((j.1 : ℝ) + f)) := by
    intro f hf
    rw [dif_pos (Set.mem_Ioo.mp hf), treeChannelMI_shiftPMF_eq_sub_entropy _ 1 diracZeroPMF hdirac_supp,
        hdirac_ent, sub_zero]
    unfold GroupPMF.entropy
    let F : Finset ℤ := (Finset.univ : Finset (Fin k)).image fun j => (j.1 : ℤ)
    rw [tsum_eq_sum (s := F) fun z hz => ?_]
    · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by exact_mod_cast h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      unfold channelPushforward shiftPMF diracZeroPMF; dsimp only
      rw [Finset.sum_eq_single j]
      · simp [carryCondDist]
      · intro i _ hij
        have hne : (j.1 : ℤ) - (i.1 : ℤ) ≠ 0 := by
          intro h; apply hij; exact Fin.ext (by omega)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    · have h0 : (channelPushforward (carryCondDist k hk f hf.1 hf.2)
          (fun j : Fin k => shiftPMF diracZeroPMF (((1 : ℕ) : ℤ) * (j : ℤ)))).pmf z = 0 := by
        unfold channelPushforward shiftPMF diracZeroPMF; dsimp only
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : z - (j.1 : ℤ) ≠ 0 := by
          intro h; exact hz (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by omega⟩)
        simp [hne]
      rw [h0]; unfold entTerm; simp
  rw [setIntegral_congr_fun measurableSet_Ioo hrew]
  have hint_j : ∀ j : Fin k, IntegrableOn (fun f : ℝ => entTerm (irwinHallPDF k ((j.1 : ℝ) + f))) (Set.Ioo (0 : ℝ) 1) volume := fun j =>
    (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono'
      (continuous_entTerm'.measurable.comp ((irwinHallPDF_measurable k).comp (measurable_const.add measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun f => by
        rw [Real.norm_eq_abs, abs_of_nonneg (entTerm_nonneg (irwinHallPDF_nonneg _ _) (irwinHallPDF_le_one _ _))]
        exact entTerm_le_one' (irwinHallPDF_nonneg _ _) (irwinHallPDF_le_one _ _))
  rw [setIntegral_finset_sum' Finset.univ (fun j _ => hint_j j)]
  -- Sum `∫_{j}^{j+1} entTerm (irwinHallPDF k x) dx` over `j = 0, ..., k - 1` = `∫_ℝ entTerm (irwinHallPDF k x) dx`!
  have hshift_j : ∀ j : Fin k, ∫ f in Set.Ioo (0 : ℝ) 1, entTerm (irwinHallPDF k ((j.1 : ℝ) + f)) =
      ∫ x in ((j.1 : ℝ))..(((j.1 + 1 : ℕ) : ℝ)), entTerm (irwinHallPDF k x) := fun j => by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h := intervalIntegral.integral_comp_add_left (f := fun x => entTerm (irwinHallPDF k x)) (a := (0 : ℝ)) (b := 1) (j.1 : ℝ)
    simpa [Nat.cast_add, Nat.cast_one] using h
  simp_rw [hshift_j]
  have hint_all : Integrable (fun x : ℝ => entTerm (irwinHallPDF k x)) volume := by
    refine ((integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Icc (0 : ℝ) (k : ℝ))
      (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
      (continuous_entTerm'.measurable.comp (irwinHallPDF_measurable k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (entTerm_nonneg (irwinHallPDF_nonneg _ _) (irwinHallPDF_le_one _ _))]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) (k : ℝ)
    · rw [Set.indicator_of_mem hx]; exact entTerm_le_one' (irwinHallPDF_nonneg _ _) (irwinHallPDF_le_one _ _)
    · rw [Set.indicator_of_notMem hx]
      have h0 : irwinHallPDF k x = 0 := by
        by_cases hlt : x < 0
        · exact irwinHallPDF_eq_zero_of_lt_zero k hlt
        · exact irwinHallPDF_eq_zero_of_ge k (by by_contra hle; exact hx ⟨not_lt.mp hlt, le_of_not_ge hle⟩)
      rw [h0]; unfold entTerm; simp
  have hsum_adj : ∀ m : ℕ, ∑ j ∈ Finset.range m, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), entTerm (irwinHallPDF k x) =
      ∫ x in (0 : ℝ)..(m : ℝ), entTerm (irwinHallPDF k x) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih,
          intervalIntegral.integral_add_adjacent_intervals
            (hint_all.intervalIntegrable (a := (0 : ℝ)) (b := (m : ℝ)))
            (hint_all.intervalIntegrable (a := (m : ℝ)) (b := ((m + 1 : ℕ) : ℝ)))]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), entTerm (irwinHallPDF k x)) k,
      hsum_adj k, intervalIntegral.integral_of_le (Nat.cast_nonneg k)]
  unfold irwinHallDiffEntropy
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) (k : ℝ)
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    by_cases hk1 : k = 1 ∧ x = 0
    · rcases hk1 with ⟨rfl, rfl⟩; dsimp only; unfold irwinHallPDF entTerm; simp
    · have h0' : irwinHallPDF k x = 0 := by
        by_cases hlt : x < 0
        · exact irwinHallPDF_eq_zero_of_lt_zero k hlt
        · by_cases hx0 : x = 0
          · have hkne1 : k ≠ 1 := fun h => hk1 ⟨h, hx0⟩
            subst hx0
            have hk2 : 2 ≤ k := by omega
            have hk' : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
            rcases hk' with ⟨m, rfl⟩
            unfold irwinHallPDF
            rw [intervalIntegral.integral_of_le (by norm_num)]
            exact setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
              irwinHallPDF_eq_zero_of_lt_zero (m + 1) (by linarith [hu.1])
          · exact irwinHallPDF_eq_zero_of_ge k (by
              have hxpos : 0 < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx0)
              by_contra hle; exact hx ⟨hxpos, le_of_not_ge hle⟩)
      dsimp only; rw [h0']; unfold entTerm; simp

set_option maxHeartbeats 400000 in
/-- Helper: outer integrability of `g ↦ ∫ f in (0, 1), klDivGroup P_{f,g} Q_g` on `(0, 1)`. -/
private lemma carryDiff_outer_integrable {n : ℕ} (hn : 1 ≤ n) (r' : ℕ) (W' : GroupPMF ℤ)
    (S' : Finset ℤ) (hS' : ∀ z : ℤ, z ∉ S' → W'.pmf z = 0) :
    IntegrableOn (fun g : ℝ => ∫ f in Set.Ioo (0 : ℝ) 1,
      if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
        klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) (fun j : Fin (n + 1) => shiftPMF W' ((r' : ℤ) * (j : ℤ))))
          (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2) (fun j : Fin (n + 1) => shiftPMF W' ((r' : ℤ) * (j : ℤ))))
      else 0) (Set.Ioo (0 : ℝ) 1) volume := by
  let K' : Fin (n + 1) → GroupPMF ℤ := fun j => shiftPMF W' ((r' : ℤ) * (j : ℤ))
  let F' : Finset ℤ := S'.biUnion fun z => (Finset.univ : Finset (Fin (n + 1))).image fun j => z + (r' : ℤ) * (j.1 : ℤ)
  have hK'_supp : ∀ j : Fin (n + 1), ∀ y : ℤ, y ∉ F' → (K' j).pmf y = 0 := by
    intro j y hy
    change W'.pmf (y - (r' : ℤ) * (j.1 : ℤ)) = 0
    refine hS' _ fun hmem => hy (Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, sub_add_cancel y _⟩⟩)
  have hm_prod : Measurable (fun p : ℝ × ℝ =>
      if h : (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1) then
        klDivGroup (channelPushforward (carryCondGivenFG n hn p.1 p.2 h.2.1 h.2.2) K')
          (channelPushforward (carryCondDist (n + 1) (by omega) p.1 h.1.1 h.1.2) K')
      else 0) := by
    have hrew : (fun p : ℝ × ℝ =>
        if h : (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1) then
          klDivGroup (channelPushforward (carryCondGivenFG n hn p.1 p.2 h.2.1 h.2.2) K')
            (channelPushforward (carryCondDist (n + 1) (by omega) p.1 h.1.1 h.1.2) K')
        else 0) =
      fun p => if p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 then
        ∑ y ∈ F',
          let pv := ∑ j : Fin (n + 1), (if p.2 < p.1 then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + p.2) else 0)
            else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + p.2) else 0)) * (K' j).pmf y
          let qv := ∑ j : Fin (n + 1), irwinHallPDF (n + 1) ((j.1 : ℝ) + p.1) * (K' j).pmf y
          if pv = 0 then 0 else pv * Real.log (pv / qv) else 0 := by
      funext p; by_cases hp : p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1
      · rw [if_pos hp, dif_pos ⟨Set.mem_Ioo.mp hp.1, Set.mem_Ioo.mp hp.2⟩]
        unfold klDivGroup
        rw [tsum_eq_sum (s := F') fun y hy => by
          have h0 : (channelPushforward (carryCondGivenFG n hn p.1 p.2 hp.2.1 hp.2.2) K').pmf y = 0 := by
            unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hK'_supp j y hy, mul_zero]
          rw [if_pos h0]]
        rfl
      · rw [if_neg hp, dif_neg (by intro h; exact hp ⟨h.1, h.2⟩)]
    rw [hrew]
    refine Measurable.ite ((measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_Ioo.preimage measurable_snd)) ?_ measurable_const
    refine Finset.measurable_sum F' fun y _ => ?_
    have hm_pv : Measurable (fun p : ℝ × ℝ => ∑ j : Fin (n + 1),
        (if p.2 < p.1 then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + p.2) else 0)
         else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + p.2) else 0)) * (K' j).pmf y) :=
      Finset.measurable_sum Finset.univ fun j _ => by
        have hm_lt : Measurable (fun p : ℝ × ℝ => if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + p.2) else 0) := by
          by_cases hjn : j.1 < n
          · simp only [hjn, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_snd)
          · simp only [hjn, ↓reduceIte]; exact measurable_const
        have hm_ge : Measurable (fun p : ℝ × ℝ => if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + p.2) else 0) := by
          by_cases hj1 : 1 ≤ j.1
          · simp only [hj1, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_snd)
          · simp only [hj1, ↓reduceIte]; exact measurable_const
        exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hm_lt hm_ge).mul measurable_const
    have hm_qv : Measurable (fun p : ℝ × ℝ => ∑ j : Fin (n + 1), irwinHallPDF (n + 1) ((j.1 : ℝ) + p.1) * (K' j).pmf y) :=
      Finset.measurable_sum Finset.univ fun j _ =>
        ((irwinHallPDF_measurable (n + 1)).comp (measurable_const.add measurable_fst)).mul measurable_const
    exact Measurable.ite (hm_pv (measurableSet_singleton 0)) measurable_const
      (hm_pv.mul (Real.measurable_log.comp (hm_pv.div hm_qv)))
  have hbd : ∀ g ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ (∫ f in Set.Ioo (0 : ℝ) 1, if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
        klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) K')
          (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2) K') else 0) ∧
      (∫ f in Set.Ioo (0 : ℝ) 1, if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
        klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) K')
          (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2) K') else 0) ≤ (F'.card : ℝ) := by
    intro g hg
    let Qg' := channelPushforward (carryCondDist (n + 1) (by omega) g hg.1 hg.2) K'
    constructor
    · refine setIntegral_nonneg measurableSet_Ioo fun f hf => ?_
      rw [dif_pos ⟨Set.mem_Ioo.mp hg, Set.mem_Ioo.mp hf⟩]
      exact klDivGroup_nonneg_finSupp F' _ _
        (fun y hy => by unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hK'_supp j y hy, mul_zero])
        (fun y hy => by unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hK'_supp j y hy, mul_zero])
        (fun y _ hq0 => channelPushforward_carryCond_ac hn hg.1 hg.2 hf.1 hf.2 K' y hq0)
    · by_cases hlint : IntegrableOn (fun f : ℝ => if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
          klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) K') Qg' else 0) (Set.Ioo (0 : ℝ) 1) volume
      · have hle_pt : ∀ f ∈ Set.Ioo (0 : ℝ) 1,
            (if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
              klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) K') Qg' else 0) ≤
            ∑ y ∈ F', (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K').pmf y else 0) *
              (if Qg'.pmf y = 0 then 0 else -Real.log (Qg'.pmf y)) := by
          intro f hf
          rw [dif_pos ⟨Set.mem_Ioo.mp hg, Set.mem_Ioo.mp hf⟩]
          unfold klDivGroup
          rw [tsum_eq_sum (s := F') fun y hy => by
            have h0 : (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K').pmf y = 0 := by
              unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hK'_supp j y hy, mul_zero]
            rw [if_pos h0]]
          refine Finset.sum_le_sum fun y _ => ?_
          rw [dif_pos (Set.mem_Ioo.mp hf)]
          let pv := (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K').pmf y
          change (if pv = 0 then 0 else pv * Real.log (pv / Qg'.pmf y)) ≤ pv * (if Qg'.pmf y = 0 then 0 else -Real.log (Qg'.pmf y))
          by_cases hp0 : pv = 0
          · rw [if_pos hp0, hp0, zero_mul]
          · rw [if_neg hp0]
            have hp_pos : 0 < pv := lt_of_le_of_ne ((channelPushforward _ K').nonneg y) (Ne.symm hp0)
            have hp_le1 : pv ≤ 1 := by
              have := (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K').summable.le_tsum y
                (fun z _ => (channelPushforward _ K').nonneg z)
              rw [(channelPushforward _ K').tsum_one] at this; exact this
            have hq_pos : 0 < Qg'.pmf y := lt_of_le_of_ne (Qg'.nonneg y)
              (fun h => hp0 (channelPushforward_carryCond_ac hn hg.1 hg.2 hf.1 hf.2 K' y h.symm))
            rw [if_neg hq_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne', mul_sub]
            have hlog_np : pv * Real.log pv ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp_pos.le (Real.log_nonpos hp_pos.le hp_le1)
            linarith
        have hPf_int' : ∀ y ∈ F', IntegrableOn (fun f : ℝ =>
            (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K').pmf y else 0) *
              (if Qg'.pmf y = 0 then 0 else -Real.log (Qg'.pmf y))) (Set.Ioo (0 : ℝ) 1) volume := fun y _ => by
          refine ((integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_).mul_const _
          · have hm : Measurable (fun f : ℝ => ∑ j : Fin (n + 1),
                (if f < g then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0)
                 else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0)) * (K' j).pmf y) :=
              Finset.measurable_sum Finset.univ fun j _ => by
                have hm_lt : Measurable (fun f : ℝ => if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0) := by
                  by_cases hjn : j.1 < n
                  · simp only [hjn, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)
                  · simp only [hjn, ↓reduceIte]; exact measurable_const
                have hm_ge : Measurable (fun f : ℝ => if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0) := by
                  by_cases hj1 : 1 ≤ j.1
                  · simp only [hj1, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)
                  · simp only [hj1, ↓reduceIte]; exact measurable_const
                exact (Measurable.ite measurableSet_Iio hm_lt hm_ge).mul measurable_const
            exact hm.aestronglyMeasurable.congr (by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf; rw [dif_pos (Set.mem_Ioo.mp hf)]; rfl)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
            rw [dif_pos (Set.mem_Ioo.mp hf), Real.norm_eq_abs, abs_of_nonneg ((channelPushforward _ K').nonneg y)]
            have := (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K').summable.le_tsum y
              (fun z _ => (channelPushforward _ K').nonneg z)
            rw [(channelPushforward _ K').tsum_one] at this; exact this
        have hPf_avg : ∀ y ∈ F', ∫ f in Set.Ioo (0 : ℝ) 1,
            (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K').pmf y else 0) = Qg'.pmf y := by
          intro y _
          have hrew : ∀ f ∈ Set.Ioo (0 : ℝ) 1,
              (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K').pmf y else 0) =
              ∑ j : Fin (n + 1), (if h : 0 < f ∧ f < 1 then (carryCondGivenFG n hn g f h.1 h.2).pmf j else 0) * (K' j).pmf y := fun f hf => by
            rw [dif_pos (Set.mem_Ioo.mp hf)]; unfold channelPushforward; dsimp only
            refine Finset.sum_congr rfl fun j _ => by rw [dif_pos (Set.mem_Ioo.mp hf)]
          rw [setIntegral_congr_fun measurableSet_Ioo hrew]
          have hj_int : ∀ j : Fin (n + 1), IntegrableOn (fun f : ℝ =>
              (if h : 0 < f ∧ f < 1 then (carryCondGivenFG n hn g f h.1 h.2).pmf j else 0) * (K' j).pmf y) (Set.Ioo (0 : ℝ) 1) volume := fun j =>
            (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono' (by
              have hm_lt : Measurable (fun f : ℝ => if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0) := by
                by_cases hjn : j.1 < n
                · simp only [hjn, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)
                · simp only [hjn, ↓reduceIte]; exact measurable_const
              have hm_ge : Measurable (fun f : ℝ => if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0) := by
                by_cases hj1 : 1 ≤ j.1
                · simp only [hj1, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)
                · simp only [hj1, ↓reduceIte]; exact measurable_const
              exact ((Measurable.ite measurableSet_Iio hm_lt hm_ge).mul measurable_const).aestronglyMeasurable.congr (by
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf; rw [dif_pos (Set.mem_Ioo.mp hf)]; rfl)) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
              rw [dif_pos (Set.mem_Ioo.mp hf), Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((carryCondGivenFG _ _ _ _ _ _).nonneg j) ((K' j).nonneg y))]
              have h1 : (carryCondGivenFG n hn g f hf.1 hf.2).pmf j ≤ 1 := by
                unfold carryCondGivenFG; dsimp only; split_ifs <;> first | exact irwinHallPDF_le_one _ _ | exact zero_le_one
              have h2 : (K' j).pmf y ≤ 1 := by
                have := (K' j).summable.le_tsum y (fun z _ => (K' j).nonneg z); rw [(K' j).tsum_one] at this; exact this
              nlinarith [(carryCondGivenFG n hn g f hf.1 hf.2).nonneg j, (K' j).nonneg y])
          rw [setIntegral_finset_sum' Finset.univ (fun j _ => hj_int j)]
          unfold Qg' channelPushforward; dsimp only
          refine Finset.sum_congr rfl fun j _ => by
            rw [integral_mul_const ((K' j).pmf y),
                carryCondGivenFG_integral_eq n hn g hg.1 hg.2 j]; rfl
        calc ∫ f in Set.Ioo (0 : ℝ) 1, (if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
              klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) K') Qg' else 0)
            ≤ ∫ f in Set.Ioo (0 : ℝ) 1, ∑ y ∈ F', (if h : 0 < f ∧ f < 1 then (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K').pmf y else 0) *
                (if Qg'.pmf y = 0 then 0 else -Real.log (Qg'.pmf y)) :=
              setIntegral_mono_on hlint (integrableOn_finset_sum' F' hPf_int') measurableSet_Ioo hle_pt
          _ = ∑ y ∈ F', entTerm (Qg'.pmf y) := by
              rw [setIntegral_finset_sum' F' hPf_int']
              refine Finset.sum_congr rfl fun y hy => ?_
              rw [integral_mul_const (if Qg'.pmf y = 0 then 0 else -Real.log (Qg'.pmf y)), hPf_avg y hy]
              unfold entTerm
              by_cases hq0 : Qg'.pmf y = 0
              · rw [if_pos hq0, hq0]; simp
              · have hq_pos : 0 < Qg'.pmf y := lt_of_le_of_ne (Qg'.nonneg y) (Ne.symm hq0)
                rw [if_neg hq0, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hq_pos))]; ring
          _ ≤ ∑ _y ∈ F', (1 : ℝ) := Finset.sum_le_sum fun y _ => entTerm_le_one' (Qg'.nonneg y) (by
              have := Qg'.summable.le_tsum y (fun z _ => Qg'.nonneg z); rw [Qg'.tsum_one] at this; exact this)
          _ = (F'.card : ℝ) := by simp
      · rw [integral_undef hlint]; exact Nat.cast_nonneg _
  refine (integrableOn_const (μ := volume) (C := (F'.card : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono'
    (hm_prod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with g hg
  rw [Real.norm_eq_abs, abs_of_nonneg (hbd g hg).1]
  exact (hbd g hg).2

/-- **Theorem 3(c), Dobrushin contraction on carry difference** (`d_n(W) ≤ θ_n(W, r) * (h(T_{n+1}) - h(T_n))`):
    For finitely supported `W : GroupPMF ℤ`, `n ≥ 1`, and `r : ℕ`. -/
theorem carryDiff_le_multiShiftTV_mul_irwinHallDiff (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W : GroupPMF ℤ)
    (hW : ∃ S : Finset ℤ, ∀ z : ℤ, z ∉ S → W.pmf z = 0) :
    carryDiff n hn r W ≤ multiShiftTV n W r * (irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n) := by
  have hdirac_supp : ∃ S : Finset ℤ, ∀ z : ℤ, z ∉ S → diracZeroPMF.pmf z = 0 :=
    ⟨{0}, fun z hz => by simp only [Finset.mem_singleton] at hz; simp [diracZeroPMF, hz]⟩
  have hih_eq : irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n = carryDiff n hn 1 diracZeroPMF := by
    unfold carryDiff
    rw [carryJitterOverhead_diracZero_eq (n + 1) (by omega), carryJitterOverhead_diracZero_eq n hn]
  rw [hih_eq, carryDiff_eq_phaseMI_finSupp n hn r W hW, carryDiff_eq_phaseMI_finSupp n hn 1 diracZeroPMF hdirac_supp]
  rcases hW with ⟨S, hS⟩
  let K : Fin (n + 1) → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
  let F : Finset ℤ := S.biUnion fun z => (Finset.univ : Finset (Fin (n + 1))).image fun j => z + (r : ℤ) * (j.1 : ℤ)
  have hK_supp : ∀ j : Fin (n + 1), ∀ y : ℤ, y ∉ F → (K j).pmf y = 0 := by
    intro j y hy
    change W.pmf (y - (r : ℤ) * (j.1 : ℤ)) = 0
    refine hS _ fun hmem => hy (Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, sub_add_cancel y _⟩⟩)
  have hkl_dirac : ∀ (μ ν : ProbDist (Fin (n + 1))),
      klDivGroup
        (channelPushforward μ (fun j : Fin (n + 1) => shiftPMF diracZeroPMF (((1 : ℕ) : ℤ) * (j : ℤ))))
        (channelPushforward ν (fun j : Fin (n + 1) => shiftPMF diracZeroPMF (((1 : ℕ) : ℤ) * (j : ℤ)))) =
      klDivFin μ ν := by
    intro μ ν
    let Kd : Fin (n + 1) → GroupPMF ℤ := fun j => shiftPMF diracZeroPMF (((1 : ℕ) : ℤ) * (j : ℤ))
    let Fd : Finset ℤ := (Finset.univ : Finset (Fin (n + 1))).image fun j => (j.1 : ℤ)
    have hpush : ∀ (π : ProbDist (Fin (n + 1))) (j : Fin (n + 1)),
        (channelPushforward π Kd).pmf (j.1 : ℤ) = π.pmf j := fun π j => by
      unfold channelPushforward Kd shiftPMF diracZeroPMF; dsimp only
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hne : (j.1 : ℤ) - (i.1 : ℤ) ≠ 0 := fun h => hij (Fin.ext (by omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hsupp : ∀ (π : ProbDist (Fin (n + 1))) (z : ℤ), z ∉ Fd → (channelPushforward π Kd).pmf z = 0 := by
      intro π z hz
      unfold channelPushforward Kd shiftPMF diracZeroPMF; dsimp only
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : z - (j.1 : ℤ) ≠ 0 := fun h => hz (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by omega⟩)
      simp [hne]
    unfold klDivGroup klDivFin
    rw [tsum_eq_sum (s := Fd) fun z hz => by rw [if_pos (hsupp μ z hz)]]
    rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by exact_mod_cast h))]
    refine Finset.sum_congr rfl fun j _ => by rw [hpush μ j, hpush ν j]
  have hpt : ∀ (g : ℝ) (hg : g ∈ Set.Ioo (0 : ℝ) 1) (f : ℝ) (hf : f ∈ Set.Ioo (0 : ℝ) 1),
      klDivGroup
        (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K)
        (channelPushforward (carryCondDist (n + 1) (by omega) g hg.1 hg.2) K) ≤
      multiShiftTV n W r * klDivFin (carryCondGivenFG n hn g f hf.1 hf.2)
        (carryCondDist (n + 1) (by omega) g hg.1 hg.2) := by
    intro g hg f hf
    refine dobrushin_kl_contraction_fin K F hK_supp (multiShiftTV_nonneg n W r)
      (tvDist_shiftPMF_le_multiShiftTV hn W r) _ _ fun j hj0 => ?_
    exfalso
    have hj_pos : 0 < (carryCondDist (n + 1) (by omega) g hg.1 hg.2).pmf j := by
      change 0 < irwinHallPDF (n + 1) ((j.1 : ℝ) + g)
      exact irwinHallPDF_pos_on_Ioo (n + 1) (by omega) ((j.1 : ℝ) + g)
        (by linarith [show (0 : ℝ) ≤ (j.1 : ℝ) from Nat.cast_nonneg j.1, hg.1])
        (by have hjle : (j.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.2)
            push_cast; linarith [hg.2])
    exact hj_pos.ne' hj0
  have hinner_int_W : ∀ g ∈ Set.Ioo (0 : ℝ) 1,
      IntegrableOn (fun f : ℝ =>
        if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
          klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) K)
            (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2) K)
        else 0) (Set.Ioo (0 : ℝ) 1) volume := by
    intro g hg
    let Qg := channelPushforward (carryCondDist (n + 1) (by omega) g hg.1 hg.2) K
    have hm_y : ∀ y ∈ F, Measurable (fun f : ℝ =>
        if h : 0 < f ∧ f < 1 then
          let pv := (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y
          if pv = 0 then 0 else pv * Real.log (pv / Qg.pmf y)
        else 0) := by
      intro y _
      have hm_p : Measurable (fun f : ℝ => ∑ j : Fin (n + 1),
          (if f < g then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0)
           else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0)) * (K j).pmf y) :=
        Finset.measurable_sum Finset.univ fun j _ => by
          have hm_lt : Measurable (fun f : ℝ => if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0) := by
            by_cases hjn : j.1 < n
            · simp only [hjn, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)
            · simp only [hjn, ↓reduceIte]; exact measurable_const
          have hm_ge : Measurable (fun f : ℝ => if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0) := by
            by_cases hj1 : 1 ≤ j.1
            · simp only [hj1, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)
            · simp only [hj1, ↓reduceIte]; exact measurable_const
          exact (Measurable.ite measurableSet_Iio hm_lt hm_ge).mul measurable_const
      have hm_term : Measurable (fun pv : ℝ => if pv = 0 then 0 else pv * Real.log (pv / Qg.pmf y)) :=
        Measurable.ite (measurableSet_singleton 0) measurable_const
          (measurable_id.mul (Real.measurable_log.comp (measurable_id.div_const _)))
      have hrew_fn : (fun f : ℝ => if h : 0 < f ∧ f < 1 then
          let pv := (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y
          if pv = 0 then 0 else pv * Real.log (pv / Qg.pmf y) else 0) =
        fun f => if f ∈ Set.Ioo (0 : ℝ) 1 then
          (fun pv : ℝ => if pv = 0 then 0 else pv * Real.log (pv / Qg.pmf y))
            (∑ j : Fin (n + 1), (if f < g then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0)
             else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0)) * (K j).pmf y) else 0 := by
        funext f; by_cases hf : f ∈ Set.Ioo (0 : ℝ) 1
        · rw [if_pos hf, dif_pos (Set.mem_Ioo.mp hf)]; rfl
        · rw [if_neg hf, dif_neg (by intro h; exact hf h)]
      rw [hrew_fn]
      exact Measurable.ite measurableSet_Ioo (hm_term.comp hm_p) measurable_const
    have hint_y : ∀ y ∈ F, IntegrableOn (fun f : ℝ =>
        if h : 0 < f ∧ f < 1 then
          let pv := (channelPushforward (carryCondGivenFG n hn g f h.1 h.2) K).pmf y
          if pv = 0 then 0 else pv * Real.log (pv / Qg.pmf y) else 0) (Set.Ioo (0 : ℝ) 1) volume := by
      intro y hy
      refine (integrableOn_const (μ := volume) (C := 1 + |Real.log (Qg.pmf y)|) (s := Set.Ioo (0 : ℝ) 1)
        (hs := measure_Ioo_lt_top.ne)).mono' (hm_y y hy).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
      rw [dif_pos (Set.mem_Ioo.mp hf)]; dsimp only
      set pv := (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K).pmf y
      by_cases hp0 : pv = 0
      · rw [if_pos hp0, Real.norm_eq_abs, abs_zero]; positivity
      · rw [if_neg hp0, Real.norm_eq_abs]
        have hp_pos : 0 < pv := lt_of_le_of_ne ((channelPushforward _ K).nonneg y) (Ne.symm hp0)
        have hp_le1 : pv ≤ 1 := by
          have := (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K).summable.le_tsum y
            (fun z _ => (channelPushforward _ K).nonneg z)
          rw [(channelPushforward _ K).tsum_one] at this; exact this
        have hq_pos : 0 < Qg.pmf y := lt_of_le_of_ne (Qg.nonneg y)
          (fun h => hp0 (channelPushforward_carryCond_ac hn hg.1 hg.2 hf.1 hf.2 K y h.symm))
        rw [Real.log_div hp_pos.ne' hq_pos.ne', mul_sub]
        have h1 : |pv * Real.log pv| ≤ 1 := by
          have hnn : 0 ≤ -(pv * Real.log pv) := by
            have := entTerm_nonneg hp_pos.le hp_le1; unfold entTerm at this
            rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hp_pos))] at this; linarith
          have hle := entTerm_le_one' hp_pos.le hp_le1; unfold entTerm at hle
          rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hp_pos))] at hle
          rw [abs_of_nonpos (by linarith)]; linarith
        have h2 : |pv * Real.log (Qg.pmf y)| ≤ |Real.log (Qg.pmf y)| := by
          rw [abs_mul, abs_of_pos hp_pos]; nlinarith [abs_nonneg (Real.log (Qg.pmf y))]
        calc |pv * Real.log pv - pv * Real.log (Qg.pmf y)|
            ≤ |pv * Real.log pv| + |pv * Real.log (Qg.pmf y)| := abs_sub _ _
          _ ≤ 1 + |Real.log (Qg.pmf y)| := add_le_add h1 h2
    refine (integrableOn_finset_sum' F hint_y).congr_fun (fun f hf => ?_) measurableSet_Ioo
    rw [dif_pos ⟨Set.mem_Ioo.mp hg, Set.mem_Ioo.mp hf⟩]
    unfold klDivGroup
    rw [tsum_eq_sum (s := F) fun y hy => by
      have h0 : (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) K).pmf y = 0 := by
        unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hK_supp j y hy, mul_zero]
      rw [if_pos h0]]
    refine Finset.sum_congr rfl fun y _ => by rw [dif_pos (Set.mem_Ioo.mp hf)]
  have hinner_int_D : ∀ g ∈ Set.Ioo (0 : ℝ) 1,
      IntegrableOn (fun f : ℝ =>
        if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
          klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) (fun j : Fin (n + 1) => shiftPMF diracZeroPMF (((1 : ℕ) : ℤ) * (j : ℤ))))
            (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2) (fun j : Fin (n + 1) => shiftPMF diracZeroPMF (((1 : ℕ) : ℤ) * (j : ℤ))))
        else 0) (Set.Ioo (0 : ℝ) 1) volume := by
    intro g hg
    let Kd : Fin (n + 1) → GroupPMF ℤ := fun j => shiftPMF diracZeroPMF (((1 : ℕ) : ℤ) * (j : ℤ))
    have hrew : ∀ f ∈ Set.Ioo (0 : ℝ) 1,
        (if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
          klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) Kd)
            (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2) Kd) else 0) =
        ∑ j : Fin (n + 1), if h : 0 < f ∧ f < 1 then
          let pv := (carryCondGivenFG n hn g f h.1 h.2).pmf j
          if pv = 0 then 0 else pv * Real.log (pv / (carryCondDist (n + 1) (by omega) g hg.1 hg.2).pmf j) else 0 := by
      intro f hf; rw [dif_pos ⟨Set.mem_Ioo.mp hg, Set.mem_Ioo.mp hf⟩, hkl_dirac]
      unfold klDivFin; refine Finset.sum_congr rfl fun j _ => by rw [dif_pos (Set.mem_Ioo.mp hf)]
    refine (integrableOn_finset_sum' Finset.univ fun j _ => ?_).congr_fun (fun f hf => (hrew f hf).symm) measurableSet_Ioo
    let qj := (carryCondDist (n + 1) (by omega) g hg.1 hg.2).pmf j
    have hqj_pos : 0 < qj := by
      change 0 < irwinHallPDF (n + 1) ((j.1 : ℝ) + g)
      exact irwinHallPDF_pos_on_Ioo (n + 1) (by omega) ((j.1 : ℝ) + g)
        (by linarith [show (0 : ℝ) ≤ (j.1 : ℝ) from Nat.cast_nonneg j.1, hg.1])
        (by have hjle : (j.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp j.2)
            push_cast; linarith [hg.2])
    have hm_j : Measurable (fun f : ℝ => if h : 0 < f ∧ f < 1 then
        let pv := (carryCondGivenFG n hn g f h.1 h.2).pmf j
        if pv = 0 then 0 else pv * Real.log (pv / qj) else 0) := by
      have hm_lt : Measurable (fun f : ℝ => if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0) := by
        by_cases hjn : j.1 < n
        · simp only [hjn, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)
        · simp only [hjn, ↓reduceIte]; exact measurable_const
      have hm_ge : Measurable (fun f : ℝ => if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0) := by
        by_cases hj1 : 1 ≤ j.1
        · simp only [hj1, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)
        · simp only [hj1, ↓reduceIte]; exact measurable_const
      have hm_p : Measurable (fun f : ℝ => if f < g then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0)
          else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0)) :=
        Measurable.ite measurableSet_Iio hm_lt hm_ge
      have hm_term : Measurable (fun pv : ℝ => if pv = 0 then 0 else pv * Real.log (pv / qj)) :=
        Measurable.ite (measurableSet_singleton 0) measurable_const
          (measurable_id.mul (Real.measurable_log.comp (measurable_id.div_const _)))
      have hrew_fn : (fun f : ℝ => if h : 0 < f ∧ f < 1 then
          let pv := (carryCondGivenFG n hn g f h.1 h.2).pmf j
          if pv = 0 then 0 else pv * Real.log (pv / qj) else 0) =
        fun f => if f ∈ Set.Ioo (0 : ℝ) 1 then (fun pv : ℝ => if pv = 0 then 0 else pv * Real.log (pv / qj))
          (if f < g then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + f) else 0)
           else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f) else 0)) else 0 := by
        funext f; by_cases hf : f ∈ Set.Ioo (0 : ℝ) 1
        · rw [if_pos hf, dif_pos (Set.mem_Ioo.mp hf)]; rfl
        · rw [if_neg hf, dif_neg (by intro h; exact hf h)]
      rw [hrew_fn]; exact Measurable.ite measurableSet_Ioo (hm_term.comp hm_p) measurable_const
    refine (integrableOn_const (μ := volume) (C := 1 + |Real.log qj|) (s := Set.Ioo (0 : ℝ) 1)
      (hs := measure_Ioo_lt_top.ne)).mono' hm_j.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
    rw [dif_pos (Set.mem_Ioo.mp hf)]; dsimp only
    set pv := (carryCondGivenFG n hn g f hf.1 hf.2).pmf j
    by_cases hp0 : pv = 0
    · rw [if_pos hp0, Real.norm_eq_abs, abs_zero]; positivity
    · rw [if_neg hp0, Real.norm_eq_abs]
      have hp_pos : 0 < pv := lt_of_le_of_ne ((carryCondGivenFG n hn g f hf.1 hf.2).nonneg j) (Ne.symm hp0)
      have hp_le1 : pv ≤ 1 := by
        unfold pv carryCondGivenFG; dsimp only; split_ifs <;> first | exact irwinHallPDF_le_one _ _ | exact zero_le_one
      rw [Real.log_div hp_pos.ne' hqj_pos.ne', mul_sub]
      have h1 : |pv * Real.log pv| ≤ 1 := by
        have hnn : 0 ≤ -(pv * Real.log pv) := by
          have := entTerm_nonneg hp_pos.le hp_le1; unfold entTerm at this
          rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hp_pos))] at this; linarith
        have hle := entTerm_le_one' hp_pos.le hp_le1; unfold entTerm at hle
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hp_pos))] at hle
        rw [abs_of_nonpos (by linarith)]; linarith
      have h2 : |pv * Real.log qj| ≤ |Real.log qj| := by
        rw [abs_mul, abs_of_pos hp_pos]; nlinarith [abs_nonneg (Real.log qj)]
      calc |pv * Real.log pv - pv * Real.log qj|
          ≤ |pv * Real.log pv| + |pv * Real.log qj| := abs_sub _ _
        _ ≤ 1 + |Real.log qj| := add_le_add h1 h2
  have houter_le : ∀ g ∈ Set.Ioo (0 : ℝ) 1,
      (∫ f in Set.Ioo (0 : ℝ) 1, if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
        klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) K)
          (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2) K) else 0) ≤
      multiShiftTV n W r * (∫ f in Set.Ioo (0 : ℝ) 1, if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
        klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) (fun j : Fin (n + 1) => shiftPMF diracZeroPMF (((1 : ℕ) : ℤ) * (j : ℤ))))
          (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2) (fun j : Fin (n + 1) => shiftPMF diracZeroPMF (((1 : ℕ) : ℤ) * (j : ℤ)))) else 0) := by
    intro g hg
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hinner_int_W g hg) ((hinner_int_D g hg).const_mul _) measurableSet_Ioo fun f hf => ?_
    rw [dif_pos ⟨Set.mem_Ioo.mp hg, Set.mem_Ioo.mp hf⟩, dif_pos ⟨Set.mem_Ioo.mp hg, Set.mem_Ioo.mp hf⟩, hkl_dirac]
    exact hpt g hg f hf
  rw [← integral_const_mul]
  refine setIntegral_mono_on (carryDiff_outer_integrable hn r W S hS)
    ((carryDiff_outer_integrable hn 1 diracZeroPMF {0} (fun z hz => by
      simp only [Finset.mem_singleton] at hz; simp [diracZeroPMF, hz])).const_mul _) measurableSet_Ioo houter_le

/-- Circular shift `x ↦ (x - u) mod 1` on `(0, 1)`. -/
noncomputable def rotMod1 (u x : ℝ) : ℝ :=
  if u < x then x - u else 1 + x - u

lemma rotMod1_mem_Ioo {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hx0 : 0 < x) (hx1 : x < 1) (hne : x ≠ u) :
    0 < rotMod1 u x ∧ rotMod1 u x < 1 := by
  unfold rotMod1; split_ifs with h
  · exact ⟨by linarith, by linarith⟩
  · have hlt : x < u := lt_of_le_of_ne (not_lt.mp h) hne
    exact ⟨by linarith, by linarith⟩

/-- For any `u ∈ (0, 1)`, `rotMod1 u` preserves the integral of any function on `(0, 1)`. -/
lemma setIntegral_rotMod1 {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume) :
    ∫ x in Set.Ioo (0 : ℝ) 1, f (rotMod1 u x) = ∫ y in Set.Ioo (0 : ℝ) 1, f y := by
  have hsplit1 : Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) u ∪ Set.Ico u 1 := by
    ext x; constructor
    · rintro ⟨h0, h1⟩; by_cases h : x < u
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨le_of_not_gt h, h1⟩
    · rintro (⟨h0, h⟩ | ⟨h, h1⟩)
      · exact ⟨h0, lt_trans h hu1⟩
      · exact ⟨lt_of_lt_of_le hu0 h, h1⟩
  have hsplit2 : Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 - u) ∪ Set.Ico (1 - u) 1 := by
    ext x; constructor
    · rintro ⟨h0, h1⟩; by_cases h : x < 1 - u
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨le_of_not_gt h, h1⟩
    · rintro (⟨h0, h⟩ | ⟨h, h1⟩)
      · exact ⟨h0, by linarith⟩
      · exact ⟨by linarith, h1⟩
  have hdisj1 : Disjoint (Set.Ioo (0 : ℝ) u) (Set.Ico u 1) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h2.1 h1.2
  have hdisj2 : Disjoint (Set.Ioo (0 : ℝ) (1 - u)) (Set.Ico (1 - u) 1) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h2.1 h1.2
  -- Shift `Ioo 0 u` by `+(1 - u)` to `Ioo (1 - u) 1`, and `Ioo u 1` by `-u` to `Ioo 0 (1 - u)`!
  have hint_a : IntegrableOn (fun x => f (1 + x - u)) (Set.Ioo (0 : ℝ) u) volume := by
    have h1 : IntegrableOn f (Set.Ioo (1 - u) 1) volume := hf.mono_set (fun y hy => ⟨by linarith [hy.1], hy.2⟩)
    have hcomp := ((measurePreserving_add_right volume (1 - u)).integrableOn_comp_preimage
      (MeasurableEquiv.addRight (1 - u)).measurableEmbedding).mpr h1
    have hpre : (fun x : ℝ => x + (1 - u)) ⁻¹' Set.Ioo (1 - u) 1 = Set.Ioo (0 : ℝ) u := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun x _ => by dsimp only [Function.comp_apply]; congr 1; ring) measurableSet_Ioo
  have hint_b : IntegrableOn (fun x => f (x - u)) (Set.Ioo u 1) volume := by
    have h1 : IntegrableOn f (Set.Ioo (0 : ℝ) (1 - u)) volume := hf.mono_set (fun y hy => ⟨hy.1, by linarith [hy.2]⟩)
    have hcomp := ((measurePreserving_sub_right volume u).integrableOn_comp_preimage
      (MeasurableEquiv.subRight u).measurableEmbedding).mpr h1
    have hpre : (fun x : ℝ => x - u) ⁻¹' Set.Ioo (0 : ℝ) (1 - u) = Set.Ioo u 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre] at hcomp
    exact hcomp
  have hI1 : IntegrableOn (fun x => f (rotMod1 u x)) (Set.Ioo (0 : ℝ) u) volume :=
    hint_a.congr_fun (fun x hx => by unfold rotMod1; rw [if_neg (not_lt.mpr hx.2.le)]) measurableSet_Ioo
  have hI2 : IntegrableOn (fun x => f (rotMod1 u x)) (Set.Ico u 1) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    exact hint_b.congr_fun (fun x hx => by unfold rotMod1; rw [if_pos hx.1]) measurableSet_Ioo
  rw [hsplit1, setIntegral_union hdisj1 measurableSet_Ico hI1 hI2]
  have hval1 : ∫ x in Set.Ioo (0 : ℝ) u, f (rotMod1 u x) = ∫ y in Set.Ico (1 - u) 1, f y := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx => by unfold rotMod1; rw [if_neg (not_lt.mpr hx.2.le)]),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu0.le]
    have h := intervalIntegral.integral_comp_add_right (f := f) (a := (0 : ℝ)) (b := u) (1 - u)
    have hrew : (fun x : ℝ => f (1 + x - u)) = fun x => f (x + (1 - u)) := funext fun x => by ring_nf
    rw [hrew, h, zero_add, show u + (1 - u) = 1 by ring,
        intervalIntegral.integral_of_le (by linarith : 1 - u ≤ 1),
        Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
  have hval2 : ∫ x in Set.Ico u 1, f (rotMod1 u x) = ∫ y in Set.Ioo (0 : ℝ) (1 - u), f y := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm,
        setIntegral_congr_fun measurableSet_Ioo (fun x hx => by unfold rotMod1; rw [if_pos hx.1]),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu1.le]
    have h := intervalIntegral.integral_comp_sub_right (f := f) (a := u) (b := 1) u
    rw [h, sub_self, intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 1 - u),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hval1, hval2, add_comm, ← setIntegral_union hdisj2 measurableSet_Ico
      (hf.mono_set fun y hy => ⟨hy.1, by linarith [hy.2]⟩)
      (hf.mono_set fun y hy => ⟨by linarith [hy.1], hy.2⟩), ← hsplit2, ← hsplit1]

/-- `klDivGroup` is invariant under simultaneous shift of both distributions. -/
lemma klDivGroup_shiftPMF (p q : GroupPMF ℤ) (s : ℤ) :
    klDivGroup (shiftPMF p s) (shiftPMF q s) = klDivGroup p q := by
  unfold klDivGroup shiftPMF
  exact (Equiv.subRight s).tsum_eq (fun z => if p.pmf z = 0 then 0 else p.pmf z * Real.log (p.pmf z / q.pmf z))

/-- **Six-case carry-phase recursion**:
    For `n ≥ 1`, `g, f ∈ (0, 1)`, and any `W : GroupPMF ℤ`, `r : ℕ`, `y : ℤ`,
    the pushforward `P^{(n+1)}_{f,g}` (resp. `Q^{(n+1)}_g`) at `y` is the average over `u ∈ (0, 1)`
    of `shiftPMF P^{(n)}_{rotMod1 u f, rotMod1 u g} (r * Kshift u g)` (resp. `shiftPMF Q^{(n)}_{rotMod1 u g} (r * Kshift u g)`). -/
private lemma carryCond_succ_eq_integral_rotMod1 (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W : GroupPMF ℤ)
    (g f : ℝ) (hg0 : 0 < g) (hg1 : g < 1) (hf0 : 0 < f) (hf1 : f < 1) (y : ℤ) :
    (channelPushforward (carryCondGivenFG (n + 1) (by omega) g f hf0 hf1)
        (fun j : Fin (n + 2) => shiftPMF W ((r : ℤ) * (j : ℤ)))).pmf y =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        if h : (0 < u ∧ u < 1) ∧ g ≠ u ∧ f ≠ u then
          let g' := rotMod1 u g
          let f' := rotMod1 u f
          let hg' := rotMod1_mem_Ioo h.1.1 h.1.2 hg0 hg1 h.2.1
          let hf' := rotMod1_mem_Ioo h.1.1 h.1.2 hf0 hf1 h.2.2
          (shiftPMF (channelPushforward (carryCondGivenFG n hn g' f' hf'.1 hf'.2)
            (fun j : Fin (n + 1) => shiftPMF W ((r : ℤ) * (j : ℤ)))) (if u < g then 0 else (r : ℤ))).pmf y
        else 0 := by
  let Kn2 : Fin (n + 2) → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
  let Kn1 : Fin (n + 1) → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
  -- Pointwise identity for every `u ∈ (0, 1)` with `u ≠ g` and `u ≠ f`:
  -- the RHS integrand equals `∑ j : Fin (n + 2), irwinHallPDF n (...) * (Kn2 j).pmf y`!
  have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, g ≠ u → f ≠ u →
      (if h : (0 < u ∧ u < 1) ∧ g ≠ u ∧ f ≠ u then
          let g' := rotMod1 u g
          let f' := rotMod1 u f
          let hg' := rotMod1_mem_Ioo h.1.1 h.1.2 hg0 hg1 h.2.1
          let hf' := rotMod1_mem_Ioo h.1.1 h.1.2 hf0 hf1 h.2.2
          (shiftPMF (channelPushforward (carryCondGivenFG n hn g' f' hf'.1 hf'.2) Kn1)
            (if u < g then 0 else (r : ℤ))).pmf y
        else 0) =
      ∑ j : Fin (n + 2),
        (if f < g then (if j.1 < n + 1 then irwinHallPDF n ((j.1 : ℝ) + f - u) else 0)
         else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f - u) else 0)) * (Kn2 j).pmf y := by
    intro u hu hgu hfu
    rw [dif_pos ⟨Set.mem_Ioo.mp hu, hgu, hfu⟩]
    dsimp only [shiftPMF, channelPushforward, carryCondGivenFG, rotMod1]
    by_cases hfg : f < g
    · simp only [hfg, ↓reduceIte]
      by_cases huf : u < f
      · -- Case 1: `u < f < g`, so `u < g`, `f' = f - u < g - u = g'`, `Kshift = 0`.
        have hug : u < g := lt_trans huf hfg
        have hf'g' : f - u < g - u := by linarith
        simp only [hug, huf, hf'g', ↓reduceIte, sub_zero]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hlast1 : ¬ ((Fin.last (n + 1)).1 < n + 1) := by simp
        have hlast2 : ¬ ((Fin.last n).1 < n) := by simp
        rw [if_neg hlast1, if_neg hlast2, zero_mul, zero_mul, add_zero, add_zero]
        rw [Fin.sum_univ_castSucc]
        have htop : irwinHallPDF n (((Fin.last n).castSucc.1 : ℝ) + f - u) = 0 :=
          irwinHallPDF_eq_zero_of_ge n (by simp; linarith)
        rw [if_pos (by simp : (Fin.last n).castSucc.1 < n + 1), htop, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [if_pos (show (j.castSucc).1 < n from j.2), if_pos (show (j.castSucc.castSucc).1 < n + 1 by simp)]
        congr 1; simp [add_sub_assoc]
      · by_cases hug : u < g
        · -- Case 2: `f < u < g`, so `f' = 1 + f - u > g - u = g'`, `Kshift = 0`.
          have hfu' : f < u := lt_of_le_of_ne (not_lt.mp huf) hfu
          have hnot : ¬ (1 + f - u < g - u) := by linarith
          simp only [hug, huf, hnot, ↓reduceIte, sub_zero]
          conv_lhs => rw [Fin.sum_univ_succ]
          conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          have hlast1 : ¬ ((Fin.last (n + 1)).1 < n + 1) := by simp
          have hzero1 : ¬ (1 ≤ (0 : Fin (n + 1)).1) := by simp
          have hbot : irwinHallPDF n (((0 : Fin (n + 1)).castSucc.1 : ℝ) + f - u) = 0 :=
            irwinHallPDF_eq_zero_of_lt_zero n (by simp; linarith)
          rw [if_neg hlast1, zero_mul, add_zero, if_neg hzero1, zero_mul, zero_add]
          rw [if_pos (by simp : (0 : Fin (n + 1)).castSucc.1 < n + 1), hbot, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [if_pos (by simp : 1 ≤ j.succ.1), if_pos (by simp : j.succ.castSucc.1 < n + 1)]
          congr 1; simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          congr 1; ring
        · -- Case 3: `f < g < u`, so `f' = 1 + f - u < 1 + g - u = g'`, `Kshift = r`.
          have hgu' : g < u := lt_of_le_of_ne (not_lt.mp hug) hgu
          have hf'g' : 1 + f - u < 1 + g - u := by linarith
          simp only [hug, huf, hf'g', ↓reduceIte]
          conv_lhs => rw [Fin.sum_univ_castSucc]
          conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          have hlast1 : ¬ ((Fin.last (n + 1)).1 < n + 1) := by simp
          have hlast2 : ¬ ((Fin.last n).1 < n) := by simp
          have hbot : irwinHallPDF n (((0 : Fin (n + 1)).castSucc.1 : ℝ) + f - u) = 0 :=
            irwinHallPDF_eq_zero_of_lt_zero n (by simp; linarith)
          rw [if_neg hlast1, if_neg hlast2, zero_mul, zero_mul, add_zero, add_zero]
          rw [if_pos (by simp : (0 : Fin (n + 1)).castSucc.1 < n + 1), hbot, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [if_pos (show (j.castSucc).1 < n from j.2), if_pos (by simp : j.succ.castSucc.1 < n + 1)]
          congr 1
          · simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; congr 1; ring
          · change W.pmf (y - (r : ℤ) - (r : ℤ) * (j.1 : ℤ)) = W.pmf (y - (r : ℤ) * ((j.1 + 1 : ℕ) : ℤ))
            congr 1; push_cast; ring
    · -- `g ≤ f`:
      simp only [hfg, ↓reduceIte]
      have hgf : g ≤ f := not_lt.mp hfg
      by_cases hug : u < g
      · -- Case 4: `u < g ≤ f`, so `u < f`, `g' = g - u ≤ f - u = f'`, `Kshift = 0`.
        have huf : u < f := lt_of_lt_of_le hug hgf
        have hnot : ¬ (f - u < g - u) := by linarith
        simp only [hug, huf, hnot, ↓reduceIte, sub_zero]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hzero1 : ¬ (1 ≤ (0 : Fin (n + 1)).1) := by simp
        have hzero2 : ¬ (1 ≤ (0 : Fin (n + 2)).1) := by simp
        rw [if_neg hzero1, if_neg hzero2, zero_mul, zero_mul, zero_add, zero_add]
        rw [Fin.sum_univ_castSucc]
        have htop : irwinHallPDF n ((((Fin.last n).succ.1 - 1 : ℕ) : ℝ) + f - u) = 0 :=
          irwinHallPDF_eq_zero_of_ge n (by simp; linarith)
        rw [if_pos (by simp : 1 ≤ (Fin.last n).succ.1), htop, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [if_pos (by simp : 1 ≤ j.succ.1), if_pos (by simp : 1 ≤ j.castSucc.succ.1)]
        congr 1
        · simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]; congr 1; ring
      · by_cases huf : u < f
        · -- Case 5: `g < u < f`, so `f' = f - u < 1 + g - u = g'`, `Kshift = r`.
          have hgu' : g < u := lt_of_le_of_ne (not_lt.mp hug) hgu
          have hf'g' : f - u < 1 + g - u := by linarith
          simp only [hug, huf, hf'g', ↓reduceIte]
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          have hlast : ¬ ((Fin.last n).1 < n) := by simp
          have hzero : ¬ (1 ≤ (0 : Fin (n + 2)).1) := by simp
          rw [if_neg hlast, zero_mul, add_zero, if_neg hzero, zero_mul, zero_add]
          rw [Fin.sum_univ_castSucc]
          have htop : irwinHallPDF n ((((Fin.last n).succ.1 - 1 : ℕ) : ℝ) + f - u) = 0 :=
            irwinHallPDF_eq_zero_of_ge n (by simp; linarith)
          rw [if_pos (by simp : 1 ≤ (Fin.last n).succ.1), htop, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [if_pos (show (j.castSucc).1 < n from j.2), if_pos (by simp : 1 ≤ j.castSucc.succ.1)]
          congr 1
          · simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]; congr 1; ring
          · change W.pmf (y - (r : ℤ) - (r : ℤ) * (j.1 : ℤ)) = W.pmf (y - (r : ℤ) * ((j.1 + 1 : ℕ) : ℤ))
            congr 1; push_cast; ring
        · -- Case 6: `g ≤ f < u`, so `g' = 1 + g - u ≤ 1 + f - u = f'`, `Kshift = r`.
          have hfu' : f < u := lt_of_le_of_ne (not_lt.mp huf) hfu
          have hnot : ¬ (1 + f - u < 1 + g - u) := by linarith
          simp only [hug, huf, hnot, ↓reduceIte]
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
          have hzero1 : ¬ (1 ≤ (0 : Fin (n + 1)).1) := by simp
          have hzero2 : ¬ (1 ≤ (0 : Fin (n + 2)).1) := by simp
          have hbot : irwinHallPDF n ((((0 : Fin (n + 1)).succ.1 - 1 : ℕ) : ℝ) + f - u) = 0 :=
            irwinHallPDF_eq_zero_of_lt_zero n (by simp; linarith)
          rw [if_neg hzero1, if_neg hzero2, zero_mul, zero_mul, zero_add, zero_add]
          rw [if_pos (by simp : 1 ≤ (0 : Fin (n + 1)).succ.1), hbot, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [if_pos (by simp : 1 ≤ j.succ.1), if_pos (by simp : 1 ≤ j.succ.succ.1)]
          congr 1
          · simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; congr 1; ring
          · change W.pmf (y - (r : ℤ) - (r : ℤ) * ((j.1 + 1 : ℕ) : ℤ)) = W.pmf (y - (r : ℤ) * ((j.1 + 2 : ℕ) : ℤ))
            congr 1; push_cast; ring
  -- Now integrate `hpt` over `u ∈ (0, 1)` (ignoring the null set `{g, f}`)!
  have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (if h : (0 < u ∧ u < 1) ∧ g ≠ u ∧ f ≠ u then
          let g' := rotMod1 u g
          let f' := rotMod1 u f
          let hg' := rotMod1_mem_Ioo h.1.1 h.1.2 hg0 hg1 h.2.1
          let hf' := rotMod1_mem_Ioo h.1.1 h.1.2 hf0 hf1 h.2.2
          (shiftPMF (channelPushforward (carryCondGivenFG n hn g' f' hf'.1 hf'.2) Kn1)
            (if u < g then 0 else (r : ℤ))).pmf y
        else 0) =
      ∑ j : Fin (n + 2),
        (if f < g then (if j.1 < n + 1 then irwinHallPDF n ((j.1 : ℝ) + f - u) else 0)
         else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f - u) else 0)) * (Kn2 j).pmf y := by
    have hneg : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), g ≠ u := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := g))] with u hu _ hgu
      exact hu hgu.symm
    have hnef : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), f ≠ u := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := f))] with u hu _ hfu
      exact hu hfu.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hneg, hnef] with u hu hgu hfu
    exact hpt u hu hgu hfu
  rw [integral_congr_ae hae]
  have hint_j : ∀ j : Fin (n + 2), IntegrableOn (fun u : ℝ =>
      (if f < g then (if j.1 < n + 1 then irwinHallPDF n ((j.1 : ℝ) + f - u) else 0)
       else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + f - u) else 0)) * (Kn2 j).pmf y)
      (Set.Ioo (0 : ℝ) 1) volume := fun j => by
    by_cases hfg : f < g
    · simp only [hfg, ↓reduceIte]
      by_cases hj : j.1 < n + 1
      · simp only [hj, ↓reduceIte]; exact ((irwinHallPDF_integrable n).comp_sub_left ((j.1 : ℝ) + f)).integrableOn.mul_const _
      · simp only [hj, ↓reduceIte, zero_mul]; exact integrableOn_zero
    · simp only [hfg, ↓reduceIte]
      by_cases hj : 1 ≤ j.1
      · simp only [hj, ↓reduceIte]; exact ((irwinHallPDF_integrable n).comp_sub_left (((j.1 - 1 : ℕ) : ℝ) + f)).integrableOn.mul_const _
      · simp only [hj, ↓reduceIte, zero_mul]; exact integrableOn_zero
  rw [setIntegral_finset_sum' Finset.univ (fun j _ => hint_j j)]
  unfold channelPushforward carryCondGivenFG; dsimp only
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const ((Kn2 j).pmf y)]
  congr 1
  by_cases hfg : f < g
  · simp only [hfg, ↓reduceIte]
    by_cases hj : j.1 < n + 1
    · simp only [hj, ↓reduceIte]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      cases n with | zero => omega | succ m => rfl
    · simp only [hj, ↓reduceIte, integral_zero]
  · simp only [hfg, ↓reduceIte]
    by_cases hj : 1 ≤ j.1
    · simp only [hj, ↓reduceIte]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      cases n with | zero => omega | succ m => rfl
    · simp only [hj, ↓reduceIte, integral_zero]

/-- Marginal counterpart of `carryCond_succ_eq_integral_rotMod1`:
    `Q^{(n+1)}_g.pmf y = ∫ u in (0, 1), (shiftPMF Q^{(n)}_{rotMod1 u g} (r * Kshift u g)).pmf y`. -/
private lemma carryCondDist_succ_eq_integral_rotMod1 (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W : GroupPMF ℤ)
    (g : ℝ) (hg0 : 0 < g) (hg1 : g < 1) (y : ℤ) :
    (channelPushforward (carryCondDist (n + 2) (by omega) g hg0 hg1)
        (fun j : Fin (n + 2) => shiftPMF W ((r : ℤ) * (j : ℤ)))).pmf y =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        if h : (0 < u ∧ u < 1) ∧ g ≠ u then
          let g' := rotMod1 u g
          let hg' := rotMod1_mem_Ioo h.1.1 h.1.2 hg0 hg1 h.2
          (shiftPMF (channelPushforward (carryCondDist (n + 1) (by omega) g' hg'.1 hg'.2)
            (fun j : Fin (n + 1) => shiftPMF W ((r : ℤ) * (j : ℤ)))) (if u < g then 0 else (r : ℤ))).pmf y
        else 0 := by
  let Kn2 : Fin (n + 2) → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
  let Kn1 : Fin (n + 1) → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
  have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, g ≠ u →
      (if h : (0 < u ∧ u < 1) ∧ g ≠ u then
          let g' := rotMod1 u g
          let hg' := rotMod1_mem_Ioo h.1.1 h.1.2 hg0 hg1 h.2
          (shiftPMF (channelPushforward (carryCondDist (n + 1) (by omega) g' hg'.1 hg'.2) Kn1)
            (if u < g then 0 else (r : ℤ))).pmf y
        else 0) =
      ∑ j : Fin (n + 2), irwinHallPDF (n + 1) ((j.1 : ℝ) + g - u) * (Kn2 j).pmf y := by
    intro u hu hgu
    rw [dif_pos ⟨Set.mem_Ioo.mp hu, hgu⟩]
    dsimp only [shiftPMF, channelPushforward, carryCondDist, rotMod1]
    by_cases hug : u < g
    · simp only [hug, ↓reduceIte, sub_zero]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have htop : irwinHallPDF (n + 1) (((Fin.last (n + 1)).1 : ℝ) + g - u) = 0 :=
        irwinHallPDF_eq_zero_of_ge (n + 1) (by simp; linarith)
      rw [htop, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; simp [add_sub_assoc]
    · simp only [hug, ↓reduceIte]
      have hgu' : g < u := lt_of_le_of_ne (not_lt.mp hug) hgu
      conv_rhs => rw [Fin.sum_univ_succ]
      have hbot : irwinHallPDF (n + 1) (((0 : Fin (n + 2)).1 : ℝ) + g - u) = 0 :=
        irwinHallPDF_eq_zero_of_lt_zero (n + 1) (by simp; linarith)
      rw [hbot, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      · simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; congr 1; ring
      · change W.pmf (y - (r : ℤ) - (r : ℤ) * (j.1 : ℤ)) = W.pmf (y - (r : ℤ) * ((j.1 + 1 : ℕ) : ℤ))
        congr 1; push_cast; ring
  have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (if h : (0 < u ∧ u < 1) ∧ g ≠ u then
          let g' := rotMod1 u g
          let hg' := rotMod1_mem_Ioo h.1.1 h.1.2 hg0 hg1 h.2
          (shiftPMF (channelPushforward (carryCondDist (n + 1) (by omega) g' hg'.1 hg'.2) Kn1)
            (if u < g then 0 else (r : ℤ))).pmf y
        else 0) =
      ∑ j : Fin (n + 2), irwinHallPDF (n + 1) ((j.1 : ℝ) + g - u) * (Kn2 j).pmf y := by
    have hneg : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), g ≠ u := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := g))] with u hu _ hgu
      exact hu hgu.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hneg] with u hu hgu
    exact hpt u hu hgu
  have hint_j : ∀ j : Fin (n + 2), IntegrableOn (fun u : ℝ => irwinHallPDF (n + 1) ((j.1 : ℝ) + g - u) * (Kn2 j).pmf y)
      (Set.Ioo (0 : ℝ) 1) volume := fun j =>
    ((irwinHallPDF_integrable (n + 1)).comp_sub_left ((j.1 : ℝ) + g)).integrableOn.mul_const _
  rw [integral_congr_ae hae, setIntegral_finset_sum' Finset.univ (fun j _ => hint_j j)]
  unfold channelPushforward carryCondDist; dsimp only
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const ((Kn2 j).pmf y)]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rfl

/-- **Theorem 3(a), concavity (`d_{n+1}(W) ≤ d_n(W)`)** for finitely supported `W : GroupPMF ℤ`. -/
theorem carryDiff_antitone_finSupp (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W : GroupPMF ℤ)
    (hW : ∃ S : Finset ℤ, ∀ z : ℤ, z ∉ S → W.pmf z = 0) :
    carryDiff (n + 1) (by omega) r W ≤ carryDiff n hn r W := by
  rw [carryDiff_eq_phaseMI_finSupp (n + 1) (by omega) r W hW,
      carryDiff_eq_phaseMI_finSupp n hn r W hW]
  rcases hW with ⟨S, hS⟩
  let Kn2 : Fin (n + 2) → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
  let Kn1 : Fin (n + 1) → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
  let F : Finset ℤ := S.biUnion fun z => (Finset.univ : Finset (Fin (n + 2))).image fun j => z + (r : ℤ) * (j.1 : ℤ)
  have hKn2_supp : ∀ j : Fin (n + 2), ∀ y : ℤ, y ∉ F → (Kn2 j).pmf y = 0 := by
    intro j y hy
    change W.pmf (y - (r : ℤ) * (j.1 : ℤ)) = 0
    refine hS _ fun hmem => hy (Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, sub_add_cancel y _⟩⟩)
  have hKn1_shift_supp : ∀ (j : Fin (n + 1)) (s : ℕ) (hs : s ≤ 1) (y : ℤ), y ∉ F →
      (shiftPMF (Kn1 j) ((s : ℤ) * (r : ℤ))).pmf y = 0 := by
    intro j s hs y hy
    let j' : Fin (n + 2) := ⟨j.1 + s, by omega⟩
    have heq : (shiftPMF (Kn1 j) ((s : ℤ) * (r : ℤ))).pmf y = (Kn2 j').pmf y := by
      change W.pmf (y - (s : ℤ) * (r : ℤ) - (r : ℤ) * (j.1 : ℤ)) = W.pmf (y - (r : ℤ) * ((j.1 + s : ℕ) : ℤ))
      congr 1; push_cast; ring
    rw [heq]; exact hKn2_supp j' y hy
  -- Define `Φ(g, f) := klDivGroup P^{(n)}_{f,g} Q^{(n)}_g` on `(0, 1)^2` (0 outside).
  let Φ : ℝ → ℝ → ℝ := fun g f =>
    if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
      klDivGroup (channelPushforward (carryCondGivenFG n hn g f h.2.1 h.2.2) Kn1)
        (channelPushforward (carryCondDist (n + 1) (by omega) g h.1.1 h.1.2) Kn1)
    else 0
  have hKn1_supp : ∀ j : Fin (n + 1), ∀ y : ℤ, y ∉ F → (Kn1 j).pmf y = 0 := fun j y hy => by
    have := hKn1_shift_supp j 0 (by omega) y hy
    simp only [Nat.cast_zero, zero_mul] at this
    simpa [shiftPMF] using this
  have hΦ_nonneg : ∀ g f : ℝ, 0 ≤ Φ g f := by
    intro g f; unfold Φ; split_ifs with h
    · exact klDivGroup_nonneg_finSupp F _ _
        (fun y hy => by unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hKn1_supp j y hy, mul_zero])
        (fun y hy => by unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hKn1_supp j y hy, mul_zero])
        (fun y _ hq0 => channelPushforward_carryCond_ac hn h.1.1 h.1.2 h.2.1 h.2.2 Kn1 y hq0)
    · exact le_refl 0
  -- Pointwise KL convexity: for every `g, f ∈ (0, 1)`,
  -- `klDivGroup P^{(n+1)}_{f,g} Q^{(n+1)}_g ≤ ∫ u in (0, 1), Φ (rotMod1 u g) (rotMod1 u f)`!
  -- To avoid repeating integrability of `u ↦ kl_term`, we work with `ENNReal.ofReal` + Tonelli (`lintegral_lintegral_swap`)!
  have hpt_kl : ∀ (g : ℝ) (hg : g ∈ Set.Ioo (0 : ℝ) 1) (f : ℝ) (hf : f ∈ Set.Ioo (0 : ℝ) 1),
      ENNReal.ofReal (klDivGroup
        (channelPushforward (carryCondGivenFG (n + 1) (by omega) g f hf.1 hf.2) Kn2)
        (channelPushforward (carryCondDist (n + 2) (by omega) g hg.1 hg.2) Kn2)) ≤
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Φ (rotMod1 u g) (rotMod1 u f)) := by
    intro g hg f hf
    let A := channelPushforward (carryCondGivenFG (n + 1) (by omega) g f hf.1 hf.2) Kn2
    let B := channelPushforward (carryCondDist (n + 2) (by omega) g hg.1 hg.2) Kn2
    let P : ℝ → GroupPMF ℤ := fun u =>
      if h : (0 < u ∧ u < 1) ∧ g ≠ u ∧ f ≠ u then
        let g' := rotMod1 u g; let f' := rotMod1 u f
        let hf' := rotMod1_mem_Ioo h.1.1 h.1.2 hf.1 hf.2 h.2.2
        shiftPMF (channelPushforward (carryCondGivenFG n hn g' f' hf'.1 hf'.2) Kn1) (if u < g then 0 else (r : ℤ))
      else diracZeroPMF
    let Q : ℝ → GroupPMF ℤ := fun u =>
      if h : (0 < u ∧ u < 1) ∧ g ≠ u then
        let g' := rotMod1 u g
        let hg' := rotMod1_mem_Ioo h.1.1 h.1.2 hg.1 hg.2 h.2
        shiftPMF (channelPushforward (carryCondDist (n + 1) (by omega) g' hg'.1 hg'.2) Kn1) (if u < g then 0 else (r : ℤ))
      else diracZeroPMF
    -- For a.e. `u ∈ (0, 1)`, `klDivGroup (P u) (Q u) = Φ (rotMod1 u g) (rotMod1 u f)`!
    -- Apply pointwise tangent inequality at each `y ∈ F`, integrate in `ℝ`, and take `ENNReal.ofReal`!
    -- Even simpler: if `∫⁻ u, ofReal (Φ (rotMod1 u g) (rotMod1 u f)) = ⊤`, the bound is trivial!
    by_cases htop : (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Φ (rotMod1 u g) (rotMod1 u f))) = ⊤
    · rw [htop]; exact le_top
    · -- Otherwise, `u ↦ Φ (rotMod1 u g) (rotMod1 u f)` is `IntegrableOn` on `(0, 1)`!
      -- Wait: for each `y ∈ F`, `a_y(u) := (P u).pmf y` and `b_y(u) := (Q u).pmf y` are bounded in `[0, 1]` and integrable on `(0, 1)`!
      -- And `kl_pointwise_tangent_le` gives `a_y(u) log(A y / B y) + (a_y(u) - b_y(u) A y / B y) ≤ kl_term(a_y(u), b_y(u))`!
      -- Summing over `y ∈ F`: `∑_{y ∈ F, A y > 0} (a_y(u) log(A y / B y) + a_y(u) - b_y(u) A y / B y) ≤ klDivGroup (P u) (Q u)`!
      -- The LHS is a FINITE sum of bounded measurable functions of `u`, hence `IntegrableOn`, and its integral over `u ∈ (0, 1)` is `klDivGroup A B`!
      have hA_supp : ∀ y : ℤ, y ∉ F → A.pmf y = 0 := fun y hy => by
        unfold A channelPushforward; dsimp only
        exact Finset.sum_eq_zero fun j _ => by rw [hKn2_supp j y hy, mul_zero]
      have hP_supp : ∀ u ∈ Set.Ioo (0 : ℝ) 1, g ≠ u → f ≠ u → ∀ y : ℤ, y ∉ F → (P u).pmf y = 0 := by
        intro u hu hgu hfu y hy
        unfold P; rw [dif_pos ⟨Set.mem_Ioo.mp hu, hgu, hfu⟩]
        unfold shiftPMF channelPushforward; dsimp only
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hug : u < g
        · simp only [hug, ↓reduceIte, sub_zero]
          have := hKn1_shift_supp j 0 (by omega) y hy; simp only [Nat.cast_zero, zero_mul] at this
          have h0 : (Kn1 j).pmf y = 0 := by simpa [shiftPMF] using this
          rw [h0, mul_zero]
        · simp only [hug, ↓reduceIte]
          have := hKn1_shift_supp j 1 (by omega) y hy; simp only [Nat.cast_one, one_mul] at this
          have h0 : (Kn1 j).pmf (y - (r : ℤ)) = 0 := by simpa [shiftPMF] using this
          rw [h0, mul_zero]
      have hP_int : ∀ y ∈ F, IntegrableOn (fun u => if h : (0 < u ∧ u < 1) ∧ g ≠ u ∧ f ≠ u then (P u).pmf y else 0)
          (Set.Ioo (0 : ℝ) 1) volume := by
        intro y _
        have hrot_g : Measurable (fun u : ℝ => rotMod1 u g) :=
          Measurable.ite (measurableSet_lt measurable_id measurable_const) (measurable_const.sub measurable_id)
            ((measurable_const.add measurable_const).sub measurable_id)
        have hrot_f : Measurable (fun u : ℝ => rotMod1 u f) :=
          Measurable.ite (measurableSet_lt measurable_id measurable_const) (measurable_const.sub measurable_id)
            ((measurable_const.add measurable_const).sub measurable_id)
        have hm_P : Measurable (fun u : ℝ => ∑ j : Fin (n + 1),
            (if rotMod1 u f < rotMod1 u g then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + rotMod1 u f) else 0)
             else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + rotMod1 u f) else 0)) *
            (if u < g then (Kn1 j).pmf y else (Kn1 j).pmf (y - (r : ℤ)))) :=
          Finset.measurable_sum Finset.univ fun j _ => by
            have hm_lt : Measurable (fun u : ℝ => if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + rotMod1 u f) else 0) := by
              by_cases hjn : j.1 < n
              · simp only [hjn, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add hrot_f)
              · simp only [hjn, ↓reduceIte]; exact measurable_const
            have hm_ge : Measurable (fun u : ℝ => if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + rotMod1 u f) else 0) := by
              by_cases hj1 : 1 ≤ j.1
              · simp only [hj1, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add hrot_f)
              · simp only [hj1, ↓reduceIte]; exact measurable_const
            exact (Measurable.ite (measurableSet_lt hrot_f hrot_g) hm_lt hm_ge).mul
              (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
        refine (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
        · refine hm_P.aestronglyMeasurable.congr ?_
          have hneg : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), g ≠ u := by
            rw [ae_restrict_iff' measurableSet_Ioo]
            filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := g))] with u hu _ hgu; exact hu hgu.symm
          have hnef : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), f ≠ u := by
            rw [ae_restrict_iff' measurableSet_Ioo]
            filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := f))] with u hu _ hfu; exact hu hfu.symm
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hneg, hnef] with u hu hgu hfu
          rw [dif_pos ⟨Set.mem_Ioo.mp hu, hgu, hfu⟩]
          unfold P; rw [dif_pos ⟨Set.mem_Ioo.mp hu, hgu, hfu⟩]
          unfold shiftPMF channelPushforward carryCondGivenFG; dsimp only
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          split_ifs with h
          · rw [Real.norm_eq_abs, abs_of_nonneg ((P u).nonneg y)]
            have := (P u).summable.le_tsum y (fun z _ => (P u).nonneg z); rw [(P u).tsum_one] at this; exact this
          · simp
      have hQ_int : ∀ y ∈ F, IntegrableOn (fun u => if h : (0 < u ∧ u < 1) ∧ g ≠ u then (Q u).pmf y else 0)
          (Set.Ioo (0 : ℝ) 1) volume := by
        intro y _
        have hrot_g : Measurable (fun u : ℝ => rotMod1 u g) :=
          Measurable.ite (measurableSet_lt measurable_id measurable_const) (measurable_const.sub measurable_id)
            ((measurable_const.add measurable_const).sub measurable_id)
        have hm_Q : Measurable (fun u : ℝ => ∑ j : Fin (n + 1), irwinHallPDF (n + 1) ((j.1 : ℝ) + rotMod1 u g) *
            (if u < g then (Kn1 j).pmf y else (Kn1 j).pmf (y - (r : ℤ)))) :=
          Finset.measurable_sum Finset.univ fun j _ =>
            ((irwinHallPDF_measurable (n + 1)).comp (measurable_const.add hrot_g)).mul
              (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
        refine (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
        · refine hm_Q.aestronglyMeasurable.congr ?_
          have hneg : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), g ≠ u := by
            rw [ae_restrict_iff' measurableSet_Ioo]
            filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := g))] with u hu _ hgu; exact hu hgu.symm
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hneg] with u hu hgu
          rw [dif_pos ⟨Set.mem_Ioo.mp hu, hgu⟩]
          unfold Q; rw [dif_pos ⟨Set.mem_Ioo.mp hu, hgu⟩]
          unfold shiftPMF channelPushforward carryCondDist; dsimp only
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          split_ifs with h
          · rw [Real.norm_eq_abs, abs_of_nonneg ((Q u).nonneg y)]
            have := (Q u).summable.le_tsum y (fun z _ => (Q u).nonneg z); rw [(Q u).tsum_one] at this; exact this
          · simp
      -- Define the tangent lower bound `T(u) := ∑ y ∈ F, if A.pmf y = 0 then 0 else a_y(u) * log(A y / B y) + (a_y(u) - b_y(u) * (A y / B y))`!
      let a_fn : ℤ → ℝ → ℝ := fun y u => if h : (0 < u ∧ u < 1) ∧ g ≠ u ∧ f ≠ u then (P u).pmf y else 0
      let b_fn : ℤ → ℝ → ℝ := fun y u => if h : (0 < u ∧ u < 1) ∧ g ≠ u then (Q u).pmf y else 0
      let T_fn : ℝ → ℝ := fun u => ∑ y ∈ F, if A.pmf y = 0 then 0 else
        a_fn y u * Real.log (A.pmf y / B.pmf y) + (a_fn y u - b_fn y u * (A.pmf y / B.pmf y))
      have hT_int : IntegrableOn T_fn (Set.Ioo (0 : ℝ) 1) volume := by
        refine integrableOn_finset_sum' F fun y hy => ?_
        by_cases hA0 : A.pmf y = 0
        · simp only [hA0, ↓reduceIte]; exact integrableOn_zero
        · simp only [hA0, ↓reduceIte]
          exact ((hP_int y hy).mul_const _).add ((hP_int y hy).sub ((hQ_int y hy).mul_const _))
      have hT_integral : ∫ u in Set.Ioo (0 : ℝ) 1, T_fn u = klDivGroup A B := by
        rw [setIntegral_finset_sum' F fun y hy => by
          by_cases hA0 : A.pmf y = 0
          · simp only [hA0, ↓reduceIte]; exact integrableOn_zero
          · simp only [hA0, ↓reduceIte]
            exact ((hP_int y hy).mul_const _).add ((hP_int y hy).sub ((hQ_int y hy).mul_const _))]
        unfold klDivGroup
        rw [tsum_eq_sum (s := F) fun y hy => by rw [if_pos (hA_supp y hy)]]
        refine Finset.sum_congr rfl fun y hy => ?_
        by_cases hA0 : A.pmf y = 0
        · simp only [hA0, ↓reduceIte, integral_zero]
        · simp only [hA0, ↓reduceIte]
          have hB_pos : 0 < B.pmf y := lt_of_le_of_ne (B.nonneg y)
            (fun h => hA0 (channelPushforward_carryCond_ac (by omega : 1 ≤ n + 1) hg.1 hg.2 hf.1 hf.2 Kn2 y h.symm))
          have hA_eq : A.pmf y = ∫ u in Set.Ioo (0 : ℝ) 1, a_fn y u := by
            have h := carryCond_succ_eq_integral_rotMod1 n hn r W g f hg.1 hg.2 hf.1 hf.2 y
            rw [h]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
            dsimp only [a_fn, P, Kn1]; split_ifs with h1 <;> rfl
          have hB_eq : B.pmf y = ∫ u in Set.Ioo (0 : ℝ) 1, b_fn y u := by
            have h := carryCondDist_succ_eq_integral_rotMod1 n hn r W g hg.1 hg.2 y
            rw [h]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
            dsimp only [b_fn, Q, Kn1]; split_ifs with h1 <;> rfl
          have hi1 : IntegrableOn (fun u => a_fn y u * Real.log (A.pmf y / B.pmf y)) (Set.Ioo (0 : ℝ) 1) volume :=
            (hP_int y hy).mul_const _
          have hi2 : IntegrableOn (fun u => a_fn y u - b_fn y u * (A.pmf y / B.pmf y)) (Set.Ioo (0 : ℝ) 1) volume :=
            (hP_int y hy).sub ((hQ_int y hy).mul_const _)
          rw [integral_add hi1 hi2, integral_sub (hP_int y hy) ((hQ_int y hy).mul_const _),
              integral_mul_const (Real.log (A.pmf y / B.pmf y)), integral_mul_const (A.pmf y / B.pmf y),
              ← hA_eq, ← hB_eq]
          field_simp [hB_pos.ne']; ring
      -- For every `y ∈ F` with `A.pmf y = 0`, `a_fn y u = 0` for a.e. `u ∈ (0, 1)`!
      have hA_zero_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ y ∈ F, A.pmf y = 0 → a_fn y u = 0 := by
        refine (ae_ball_iff F.countable_toSet).mpr fun y hy => ?_
        by_cases hA0 : A.pmf y = 0
        · have hint0 : ∫ u in Set.Ioo (0 : ℝ) 1, a_fn y u = 0 := by
            have h := carryCond_succ_eq_integral_rotMod1 n hn r W g f hg.1 hg.2 hf.1 hf.2 y
            have heq : ∫ u in Set.Ioo (0 : ℝ) 1, a_fn y u = A.pmf y := by
              rw [h]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
              dsimp only [a_fn, P, Kn1]; split_ifs with h1 <;> rfl
            exact heq.trans hA0
          have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun u => by
            show 0 ≤ a_fn y u
            unfold a_fn; split_ifs <;> first | exact (P u).nonneg y | exact le_refl 0) (hP_int y hy)).mp hint0
          exact hae0.mono fun u hu _ => hu
        · exact Filter.Eventually.of_forall fun u h => absurd h hA0
      -- For a.e. `u ∈ (0, 1)`, `T_fn u ≤ Φ (rotMod1 u g) (rotMod1 u f)`!
      have hT_le_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), T_fn u ≤ Φ (rotMod1 u g) (rotMod1 u f) := by
        have hneg : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), g ≠ u := by
          rw [ae_restrict_iff' measurableSet_Ioo]
          filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := g))] with u hu _ hgu; exact hu hgu.symm
        have hnef : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), f ≠ u := by
          rw [ae_restrict_iff' measurableSet_Ioo]
          filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := f))] with u hu _ hfu; exact hu hfu.symm
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hneg, hnef, hA_zero_ae] with u hu hgu hfu hAz
        have hg' := rotMod1_mem_Ioo hu.1 hu.2 hg.1 hg.2 hgu
        have hf' := rotMod1_mem_Ioo hu.1 hu.2 hf.1 hf.2 hfu
        have hΦ_eq : Φ (rotMod1 u g) (rotMod1 u f) = klDivGroup (P u) (Q u) := by
          unfold Φ P Q
          rw [dif_pos ⟨hg', hf'⟩, dif_pos ⟨Set.mem_Ioo.mp hu, hgu, hfu⟩, dif_pos ⟨Set.mem_Ioo.mp hu, hgu⟩,
              klDivGroup_shiftPMF]
        rw [hΦ_eq]
        unfold klDivGroup
        rw [tsum_eq_sum (s := F) fun y hy => by rw [if_pos (hP_supp u hu hgu hfu y hy)]]
        refine Finset.sum_le_sum fun y hy => ?_
        have hPQ_ac : (Q u).pmf y = 0 → (P u).pmf y = 0 := by
          unfold P Q
          rw [dif_pos ⟨Set.mem_Ioo.mp hu, hgu⟩, dif_pos ⟨Set.mem_Ioo.mp hu, hgu, hfu⟩]
          unfold shiftPMF; dsimp only
          exact channelPushforward_carryCond_ac hn hg'.1 hg'.2 hf'.1 hf'.2 Kn1 (y - if u < g then 0 else (r : ℤ))
        have ha_eq : a_fn y u = (P u).pmf y := dif_pos ⟨Set.mem_Ioo.mp hu, hgu, hfu⟩
        have hb_eq : b_fn y u = (Q u).pmf y := dif_pos ⟨Set.mem_Ioo.mp hu, hgu⟩
        by_cases hA0 : A.pmf y = 0
        · rw [if_pos hA0]
          have hp0 : (P u).pmf y = 0 := by rw [← ha_eq]; exact hAz y hy hA0
          rw [if_pos hp0]
        · rw [if_neg hA0]
          have hA_pos : 0 < A.pmf y := lt_of_le_of_ne (A.nonneg y) (Ne.symm hA0)
          have hB_pos : 0 < B.pmf y := lt_of_le_of_ne (B.nonneg y)
            (fun h => hA0 (channelPushforward_carryCond_ac (by omega : 1 ≤ n + 1) hg.1 hg.2 hf.1 hf.2 Kn2 y h.symm))
          rw [ha_eq, hb_eq]
          exact kl_pointwise_tangent_le ((P u).nonneg y) ((Q u).nonneg y) hPQ_ac hA_pos hB_pos
      -- Measurability of `(g, f) ↦ Φ g f`!
      have hΦ_meas2 : Measurable (fun p : ℝ × ℝ => Φ p.1 p.2) := by
        have hrew : (fun p : ℝ × ℝ => Φ p.1 p.2) = fun p =>
            if p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 then
              ∑ y ∈ F,
                let pv := ∑ j : Fin (n + 1), (if p.2 < p.1 then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + p.2) else 0)
                  else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + p.2) else 0)) * (Kn1 j).pmf y
                let qv := ∑ j : Fin (n + 1), irwinHallPDF (n + 1) ((j.1 : ℝ) + p.1) * (Kn1 j).pmf y
                if pv = 0 then 0 else pv * Real.log (pv / qv)
            else 0 := by
          funext p; by_cases hp : p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1
          · rw [if_pos hp]; unfold Φ; rw [dif_pos ⟨Set.mem_Ioo.mp hp.1, Set.mem_Ioo.mp hp.2⟩]
            unfold klDivGroup
            rw [tsum_eq_sum (s := F) fun y hy => by
              have h0 : (channelPushforward (carryCondGivenFG n hn p.1 p.2 hp.2.1 hp.2.2) Kn1).pmf y = 0 := by
                unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by
                  have := hKn1_shift_supp j 0 (by omega) y hy; simp only [Nat.cast_zero, zero_mul] at this
                  have h' : (Kn1 j).pmf y = 0 := by simpa [shiftPMF] using this
                  rw [h', mul_zero]
              rw [if_pos h0]]
            rfl
          · rw [if_neg hp]; unfold Φ; rw [dif_neg (by intro h; exact hp ⟨h.1, h.2⟩)]
        rw [hrew]
        refine Measurable.ite ((measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_Ioo.preimage measurable_snd)) ?_ measurable_const
        refine Finset.measurable_sum F fun y _ => ?_
        have hm_pv : Measurable (fun p : ℝ × ℝ => ∑ j : Fin (n + 1),
            (if p.2 < p.1 then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + p.2) else 0)
             else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + p.2) else 0)) * (Kn1 j).pmf y) :=
          Finset.measurable_sum Finset.univ fun j _ => by
            have hm_lt : Measurable (fun p : ℝ × ℝ => if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + p.2) else 0) := by
              by_cases hjn : j.1 < n
              · simp only [hjn, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_snd)
              · simp only [hjn, ↓reduceIte]; exact measurable_const
            have hm_ge : Measurable (fun p : ℝ × ℝ => if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + p.2) else 0) := by
              by_cases hj1 : 1 ≤ j.1
              · simp only [hj1, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_snd)
              · simp only [hj1, ↓reduceIte]; exact measurable_const
            exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hm_lt hm_ge).mul measurable_const
        have hm_qv : Measurable (fun p : ℝ × ℝ => ∑ j : Fin (n + 1), irwinHallPDF (n + 1) ((j.1 : ℝ) + p.1) * (Kn1 j).pmf y) :=
          Finset.measurable_sum Finset.univ fun j _ =>
            ((irwinHallPDF_measurable (n + 1)).comp (measurable_const.add measurable_fst)).mul measurable_const
        exact Measurable.ite (hm_pv (measurableSet_singleton 0)) measurable_const
          (hm_pv.mul (Real.measurable_log.comp (hm_pv.div hm_qv)))
      have hrot_g : Measurable (fun u : ℝ => rotMod1 u g) :=
        Measurable.ite (measurableSet_lt measurable_id measurable_const) (measurable_const.sub measurable_id)
          ((measurable_const.add measurable_const).sub measurable_id)
      have hrot_f : Measurable (fun u : ℝ => rotMod1 u f) :=
        Measurable.ite (measurableSet_lt measurable_id measurable_const) (measurable_const.sub measurable_id)
          ((measurable_const.add measurable_const).sub measurable_id)
      have hΦ_meas : Measurable (fun u : ℝ => Φ (rotMod1 u g) (rotMod1 u f)) :=
        hΦ_meas2.comp (hrot_g.prodMk hrot_f)
      have hΦ_int : IntegrableOn (fun u : ℝ => Φ (rotMod1 u g) (rotMod1 u f)) (Set.Ioo (0 : ℝ) 1) volume := by
        refine ⟨hΦ_meas.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun u => hΦ_nonneg _ _)]
        exact lt_top_iff_ne_top.mpr htop
      have hle_R : klDivGroup A B ≤ ∫ u in Set.Ioo (0 : ℝ) 1, Φ (rotMod1 u g) (rotMod1 u f) := by
        rw [← hT_integral]
        exact integral_mono_ae hT_int hΦ_int hT_le_ae
      calc ENNReal.ofReal (klDivGroup A B)
          ≤ ENNReal.ofReal (∫ u in Set.Ioo (0 : ℝ) 1, Φ (rotMod1 u g) (rotMod1 u f)) := ENNReal.ofReal_le_ofReal hle_R
        _ = ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Φ (rotMod1 u g) (rotMod1 u f)) :=
            ofReal_integral_eq_lintegral_ofReal hΦ_int (Filter.Eventually.of_forall fun u => hΦ_nonneg _ _)
  -- Now integrate `hpt_kl` over `(g, f) ∈ (0, 1)^2` via Tonelli + `rotMod1` measure preservation!
  let μI : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hrot_mp : ∀ u ∈ Set.Ioo (0 : ℝ) 1, MeasurePreserving (rotMod1 u) μI μI := by
    intro u hu
    have hm_rot : Measurable (rotMod1 u) :=
      Measurable.ite measurableSet_Ioi (measurable_id.sub measurable_const)
        ((measurable_const.add measurable_id).sub measurable_const)
    refine ⟨hm_rot, ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hm_rot hs]
    -- `μI (rotMod1 u ⁻¹' s) = ∫ x in Ioo 0 1, s.indicator 1 (rotMod1 u x) = ∫ y in Ioo 0 1, s.indicator 1 y = μI s`!
    have h1 : (μI (rotMod1 u ⁻¹' s)).toReal = (μI s).toReal := by
      have hfin1 : μI (rotMod1 u ⁻¹' s) ≠ ⊤ := ne_top_of_le_ne_top (by simp [μI, Real.volume_Ioo]) (measure_mono (Set.subset_univ _))
      have hfin2 : μI s ≠ ⊤ := ne_top_of_le_ne_top (by simp [μI, Real.volume_Ioo]) (measure_mono (Set.subset_univ _))
      have hint_s : IntegrableOn (s.indicator (fun _ : ℝ => (1 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume :=
        (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).indicator hs
      have hsr := setIntegral_rotMod1 hu.1 hu.2 (s.indicator (fun _ : ℝ => (1 : ℝ))) hint_s
      have hpre_eq : (fun x : ℝ => s.indicator (fun _ : ℝ => (1 : ℝ)) (rotMod1 u x)) =
          (rotMod1 u ⁻¹' s).indicator (fun _ : ℝ => (1 : ℝ)) := by
        funext x; by_cases hx : rotMod1 u x ∈ s <;> simp [Set.indicator, hx]
      rw [hpre_eq, integral_indicator (hm_rot hs), integral_indicator hs,
          Measure.restrict_restrict (hm_rot hs), Measure.restrict_restrict hs] at hsr
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hsr
      have hL : (volume (rotMod1 u ⁻¹' s ∩ Set.Ioo 0 1)).toReal = (μI (rotMod1 u ⁻¹' s)).toReal := by
        rw [Measure.restrict_apply (hm_rot hs)]
      have hR : (volume (s ∩ Set.Ioo 0 1)).toReal = (μI s).toReal := by
        rw [Measure.restrict_apply hs]
      linarith
    have hfin1 : μI (rotMod1 u ⁻¹' s) ≠ ⊤ := ne_top_of_le_ne_top (by simp [μI, Real.volume_Ioo]) (measure_mono (Set.subset_univ _))
    have hfin2 : μI s ≠ ⊤ := ne_top_of_le_ne_top (by simp [μI, Real.volume_Ioo]) (measure_mono (Set.subset_univ _))
    exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp h1
  -- Convert both sides to `ENNReal.ofReal` and apply Tonelli!
  have hΦ_meas2 : Measurable (fun p : ℝ × ℝ => Φ p.1 p.2) := by
    have hrew : (fun p : ℝ × ℝ => Φ p.1 p.2) = fun p =>
        if p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 then
          ∑ y ∈ F,
            let pv := ∑ j : Fin (n + 1), (if p.2 < p.1 then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + p.2) else 0)
              else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + p.2) else 0)) * (Kn1 j).pmf y
            let qv := ∑ j : Fin (n + 1), irwinHallPDF (n + 1) ((j.1 : ℝ) + p.1) * (Kn1 j).pmf y
            if pv = 0 then 0 else pv * Real.log (pv / qv)
        else 0 := by
      funext p; by_cases hp : p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1
      · rw [if_pos hp]; unfold Φ; rw [dif_pos ⟨Set.mem_Ioo.mp hp.1, Set.mem_Ioo.mp hp.2⟩]
        unfold klDivGroup
        rw [tsum_eq_sum (s := F) fun y hy => by
          have h0 : (channelPushforward (carryCondGivenFG n hn p.1 p.2 hp.2.1 hp.2.2) Kn1).pmf y = 0 := by
            unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by
              have := hKn1_shift_supp j 0 (by omega) y hy; simp only [Nat.cast_zero, zero_mul] at this
              have h' : (Kn1 j).pmf y = 0 := by simpa [shiftPMF] using this
              rw [h', mul_zero]
          rw [if_pos h0]]
        rfl
      · rw [if_neg hp]; unfold Φ; rw [dif_neg (by intro h; exact hp ⟨h.1, h.2⟩)]
    rw [hrew]
    refine Measurable.ite ((measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_Ioo.preimage measurable_snd)) ?_ measurable_const
    refine Finset.measurable_sum F fun y _ => ?_
    have hm_pv : Measurable (fun p : ℝ × ℝ => ∑ j : Fin (n + 1),
        (if p.2 < p.1 then (if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + p.2) else 0)
         else (if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + p.2) else 0)) * (Kn1 j).pmf y) :=
      Finset.measurable_sum Finset.univ fun j _ => by
        have hm_lt : Measurable (fun p : ℝ × ℝ => if j.1 < n then irwinHallPDF n ((j.1 : ℝ) + p.2) else 0) := by
          by_cases hjn : j.1 < n
          · simp only [hjn, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_snd)
          · simp only [hjn, ↓reduceIte]; exact measurable_const
        have hm_ge : Measurable (fun p : ℝ × ℝ => if 1 ≤ j.1 then irwinHallPDF n (((j.1 - 1 : ℕ) : ℝ) + p.2) else 0) := by
          by_cases hj1 : 1 ≤ j.1
          · simp only [hj1, ↓reduceIte]; exact (irwinHallPDF_measurable n).comp (measurable_const.add measurable_snd)
          · simp only [hj1, ↓reduceIte]; exact measurable_const
        exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hm_lt hm_ge).mul measurable_const
    have hm_qv : Measurable (fun p : ℝ × ℝ => ∑ j : Fin (n + 1), irwinHallPDF (n + 1) ((j.1 : ℝ) + p.1) * (Kn1 j).pmf y) :=
      Finset.measurable_sum Finset.univ fun j _ =>
        ((irwinHallPDF_measurable (n + 1)).comp (measurable_const.add measurable_fst)).mul measurable_const
    exact Measurable.ite (hm_pv (measurableSet_singleton 0)) measurable_const
      (hm_pv.mul (Real.measurable_log.comp (hm_pv.div hm_qv)))
  have hrot_meas2 : Measurable (fun p : ℝ × ℝ => rotMod1 p.1 p.2) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (measurable_snd.sub measurable_fst)
      ((measurable_const.add measurable_snd).sub measurable_fst)
  -- Check `ENNReal.ofReal LHS ≤ ENNReal.ofReal RHS`:
  have hLHS_nn : 0 ≤ ∫ g in Set.Ioo (0 : ℝ) 1, ∫ f in Set.Ioo (0 : ℝ) 1,
      if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
        klDivGroup (channelPushforward (carryCondGivenFG (n + 1) (by omega) g f h.2.1 h.2.2) Kn2)
          (channelPushforward (carryCondDist (n + 2) (by omega) g h.1.1 h.1.2) Kn2) else 0 := by
    rw [← carryDiff_eq_phaseMI_finSupp (n + 1) (by omega) r W ⟨S, hS⟩]
    exact carryDiff_nonneg_finSupp (n + 1) (by omega) r W ⟨S, hS⟩
  have hRHS_nn : 0 ≤ ∫ g in Set.Ioo (0 : ℝ) 1, ∫ f in Set.Ioo (0 : ℝ) 1, Φ g f := by
    rw [← carryDiff_eq_phaseMI_finSupp n hn r W ⟨S, hS⟩]
    exact carryDiff_nonneg_finSupp n hn r W ⟨S, hS⟩
  refine (ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp ?_
  have hLHS_lint : ENNReal.ofReal (∫ g in Set.Ioo (0 : ℝ) 1, ∫ f in Set.Ioo (0 : ℝ) 1,
      if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
        klDivGroup (channelPushforward (carryCondGivenFG (n + 1) (by omega) g f h.2.1 h.2.2) Kn2)
          (channelPushforward (carryCondDist (n + 2) (by omega) g h.1.1 h.1.2) Kn2) else 0) ≤
      ∫⁻ g, (∫⁻ f, (∫⁻ u, ENNReal.ofReal (Φ (rotMod1 u g) (rotMod1 u f)) ∂μI) ∂μI) ∂μI := by
    rw [ofReal_integral_eq_lintegral_ofReal (carryDiff_outer_integrable (by omega : 1 ≤ n + 1) r W S hS)
      (Filter.Eventually.of_forall fun g => setIntegral_nonneg measurableSet_Ioo fun f hf => by
        by_cases hg : 0 < g ∧ g < 1
        · rw [dif_pos ⟨hg, Set.mem_Ioo.mp hf⟩]
          exact klDivGroup_nonneg_finSupp F _ _
            (fun y hy => by unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hKn2_supp j y hy, mul_zero])
            (fun y hy => by unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hKn2_supp j y hy, mul_zero])
            (fun y _ hq0 => channelPushforward_carryCond_ac (by omega : 1 ≤ n + 1) hg.1 hg.2 hf.1 hf.2 Kn2 y hq0)
        · rw [dif_neg (by intro h; exact hg h.1)])]
    refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun g hg => ?_)
    have hinner_le : ENNReal.ofReal (∫ f in Set.Ioo (0 : ℝ) 1,
        if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
          klDivGroup (channelPushforward (carryCondGivenFG (n + 1) (by omega) g f h.2.1 h.2.2) Kn2)
            (channelPushforward (carryCondDist (n + 2) (by omega) g h.1.1 h.1.2) Kn2) else 0) ≤
        ∫⁻ f, ENNReal.ofReal (if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
          klDivGroup (channelPushforward (carryCondGivenFG (n + 1) (by omega) g f h.2.1 h.2.2) Kn2)
            (channelPushforward (carryCondDist (n + 2) (by omega) g h.1.1 h.1.2) Kn2) else 0) ∂μI := by
      by_cases hint : IntegrableOn (fun f : ℝ => if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
          klDivGroup (channelPushforward (carryCondGivenFG (n + 1) (by omega) g f h.2.1 h.2.2) Kn2)
            (channelPushforward (carryCondDist (n + 2) (by omega) g h.1.1 h.1.2) Kn2) else 0) (Set.Ioo (0 : ℝ) 1) volume
      · rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun f => by
          dsimp only
          by_cases hf : 0 < f ∧ f < 1
          · rw [dif_pos ⟨Set.mem_Ioo.mp hg, hf⟩]
            exact klDivGroup_nonneg_finSupp F _ _
              (fun y hy => by unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hKn2_supp j y hy, mul_zero])
              (fun y hy => by unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by rw [hKn2_supp j y hy, mul_zero])
              (fun y _ hq0 => channelPushforward_carryCond_ac (by omega : 1 ≤ n + 1) hg.1 hg.2 hf.1 hf.2 Kn2 y hq0)
          · rw [dif_neg (by intro h; exact hf h.2)]; exact le_refl 0)]
      · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le
    refine le_trans hinner_le (setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun f hf => ?_))
    rw [dif_pos ⟨Set.mem_Ioo.mp hg, Set.mem_Ioo.mp hf⟩]
    exact hpt_kl g hg f hf
  -- Swap `u` to the outside by Tonelli (`lintegral_lintegral_swap`) and apply `hrot_mp`!
  have hswap1 : (∫⁻ g, (∫⁻ f, (∫⁻ u, ENNReal.ofReal (Φ (rotMod1 u g) (rotMod1 u f)) ∂μI) ∂μI) ∂μI) =
      ∫⁻ g, (∫⁻ u, (∫⁻ f, ENNReal.ofReal (Φ (rotMod1 u g) (rotMod1 u f)) ∂μI) ∂μI) ∂μI := by
    refine lintegral_congr fun g => ?_
    exact lintegral_lintegral_swap (hΦ_meas2.comp ((hrot_meas2.comp (measurable_snd.prodMk measurable_const)).prodMk
      (hrot_meas2.comp (measurable_snd.prodMk measurable_fst)))).ennreal_ofReal.aemeasurable
  have hswap2 : (∫⁻ g, (∫⁻ u, (∫⁻ f, ENNReal.ofReal (Φ (rotMod1 u g) (rotMod1 u f)) ∂μI) ∂μI) ∂μI) =
      ∫⁻ u, (∫⁻ g, (∫⁻ f, ENNReal.ofReal (Φ (rotMod1 u g) (rotMod1 u f)) ∂μI) ∂μI) ∂μI := by
    have hm_gu : Measurable (fun p : ℝ × ℝ => ∫⁻ f, ENNReal.ofReal (Φ (rotMod1 p.2 p.1) (rotMod1 p.2 f)) ∂μI) := by
      have hm3 : Measurable (fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (Φ (rotMod1 q.1.2 q.1.1) (rotMod1 q.1.2 q.2))) :=
        (hΦ_meas2.comp ((hrot_meas2.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).prodMk
          (hrot_meas2.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).ennreal_ofReal
      exact hm3.lintegral_prod_right'
    exact lintegral_lintegral_swap hm_gu.aemeasurable
  have hrot_eval : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ g, (∫⁻ f, ENNReal.ofReal (Φ (rotMod1 u g) (rotMod1 u f)) ∂μI) ∂μI) =
      ∫⁻ g, (∫⁻ f, ENNReal.ofReal (Φ g f) ∂μI) ∂μI := by
    intro u hu
    have hinner : ∀ g : ℝ, (∫⁻ f, ENNReal.ofReal (Φ (rotMod1 u g) (rotMod1 u f)) ∂μI) =
        ∫⁻ f, ENNReal.ofReal (Φ (rotMod1 u g) f) ∂μI := fun g =>
      (hrot_mp u hu).lintegral_comp (hΦ_meas2.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    simp_rw [hinner]
    have hm_g : Measurable (fun g : ℝ => ∫⁻ f, ENNReal.ofReal (Φ g f) ∂μI) :=
      hΦ_meas2.ennreal_ofReal.lintegral_prod_right'
    exact (hrot_mp u hu).lintegral_comp hm_g
  have hRHS_lint : (∫⁻ g, (∫⁻ f, ENNReal.ofReal (Φ g f) ∂μI) ∂μI) =
      ENNReal.ofReal (∫ g in Set.Ioo (0 : ℝ) 1, ∫ f in Set.Ioo (0 : ℝ) 1, Φ g f) := by
    rw [ofReal_integral_eq_lintegral_ofReal (carryDiff_outer_integrable hn r W S hS)
      (Filter.Eventually.of_forall fun g => setIntegral_nonneg measurableSet_Ioo fun f _ => hΦ_nonneg g f)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun g hg => ?_
    -- For every `g ∈ (0, 1)`, `f ↦ Φ g f` is `IntegrableOn` (by the exact same bound as `hinner_int_W`!).
    -- Wait: we only need `∫⁻ f, ofReal (Φ g f) = ofReal (∫ f, Φ g f)` for a.e. `g ∈ (0, 1)` — actually `Φ g f` is integrable for every `g ∈ (0, 1)`!
    -- Even simpler: since `∫⁻ g, (∫⁻ f, ofReal (Φ g f))` is finite? Wait: we only need `≤`!
    -- For ANY `g ∈ (0, 1)` where `f ↦ Φ g f` is integrable, `ofReal (∫ f, Φ g f) = ∫⁻ f, ofReal (Φ g f)`!
    -- And `carryDiff_outer_integrable` ALREADY proved `∫ f, Φ g f ≤ F.card`, wait: we just need `IntegrableOn (Φ g) (Ioo 0 1)`!
    -- Let's prove `IntegrableOn (Φ g) (Ioo 0 1)` directly using `1 + |log (Qg y)|`:
    let Qg := channelPushforward (carryCondDist (n + 1) (by omega) g hg.1 hg.2) Kn1
    have hΦ_g_int : IntegrableOn (fun f => Φ g f) (Set.Ioo (0 : ℝ) 1) volume := by
      have hm_g : Measurable (fun f => Φ g f) := hΦ_meas2.comp (measurable_const.prodMk measurable_id)
      let Cg : ℝ := ∑ y ∈ F, (1 + |Real.log (Qg.pmf y)|)
      refine (integrableOn_const (μ := volume) (C := Cg) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono'
        hm_g.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nonneg g f)]
      unfold Φ; rw [dif_pos ⟨Set.mem_Ioo.mp hg, Set.mem_Ioo.mp hf⟩]
      unfold klDivGroup
      rw [tsum_eq_sum (s := F) fun y hy => by
        have h0 : (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) Kn1).pmf y = 0 := by
          unfold channelPushforward; dsimp only; exact Finset.sum_eq_zero fun j _ => by
            have := hKn1_shift_supp j 0 (by omega) y hy; simp only [Nat.cast_zero, zero_mul] at this
            have h' : (Kn1 j).pmf y = 0 := by simpa [shiftPMF] using this
            rw [h', mul_zero]
        rw [if_pos h0]]
      refine Finset.sum_le_sum fun y _ => ?_
      let pv := (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) Kn1).pmf y
      change (if pv = 0 then 0 else pv * Real.log (pv / Qg.pmf y)) ≤ 1 + |Real.log (Qg.pmf y)|
      by_cases hp0 : pv = 0
      · rw [if_pos hp0]; positivity
      · rw [if_neg hp0]
        have hp_pos : 0 < pv := lt_of_le_of_ne ((channelPushforward _ Kn1).nonneg y) (Ne.symm hp0)
        have hp_le1 : pv ≤ 1 := by
          have := (channelPushforward (carryCondGivenFG n hn g f hf.1 hf.2) Kn1).summable.le_tsum y
            (fun z _ => (channelPushforward _ Kn1).nonneg z)
          rw [(channelPushforward _ Kn1).tsum_one] at this; exact this
        have hq_pos : 0 < Qg.pmf y := lt_of_le_of_ne (Qg.nonneg y)
          (fun h => hp0 (channelPushforward_carryCond_ac hn hg.1 hg.2 hf.1 hf.2 Kn1 y h.symm))
        rw [Real.log_div hp_pos.ne' hq_pos.ne', mul_sub]
        have hlog_np : pv * Real.log pv ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp_pos.le (Real.log_nonpos hp_pos.le hp_le1)
        have h2 : -(pv * Real.log (Qg.pmf y)) ≤ |Real.log (Qg.pmf y)| := by
          calc -(pv * Real.log (Qg.pmf y)) ≤ |-(pv * Real.log (Qg.pmf y))| := le_abs_self _
            _ = pv * |Real.log (Qg.pmf y)| := by rw [abs_neg, abs_mul, abs_of_pos hp_pos]
            _ ≤ 1 * |Real.log (Qg.pmf y)| := mul_le_mul_of_nonneg_right hp_le1 (abs_nonneg _)
            _ = |Real.log (Qg.pmf y)| := one_mul _
        linarith
    exact (ofReal_integral_eq_lintegral_ofReal hΦ_g_int (Filter.Eventually.of_forall fun f => hΦ_nonneg g f)).symm
  calc ENNReal.ofReal (∫ g in Set.Ioo (0 : ℝ) 1, ∫ f in Set.Ioo (0 : ℝ) 1,
        if h : (0 < g ∧ g < 1) ∧ (0 < f ∧ f < 1) then
          klDivGroup (channelPushforward (carryCondGivenFG (n + 1) (by omega) g f h.2.1 h.2.2) Kn2)
            (channelPushforward (carryCondDist (n + 2) (by omega) g h.1.1 h.1.2) Kn2) else 0)
      ≤ ∫⁻ g, (∫⁻ f, (∫⁻ u, ENNReal.ofReal (Φ (rotMod1 u g) (rotMod1 u f)) ∂μI) ∂μI) ∂μI := hLHS_lint
    _ = ∫⁻ u, (∫⁻ g, (∫⁻ f, ENNReal.ofReal (Φ (rotMod1 u g) (rotMod1 u f)) ∂μI) ∂μI) ∂μI := by rw [hswap1, hswap2]
    _ = ∫⁻ _u, (∫⁻ g, (∫⁻ f, ENNReal.ofReal (Φ g f) ∂μI) ∂μI) ∂μI :=
        setLIntegral_congr_fun measurableSet_Ioo fun u hu => hrot_eval u hu
    _ = ∫⁻ g, (∫⁻ f, ENNReal.ofReal (Φ g f) ∂μI) ∂μI := by
        rw [lintegral_const]; simp [μI, Real.volume_Ioo]
    _ = ENNReal.ofReal (∫ g in Set.Ioo (0 : ℝ) 1, ∫ f in Set.Ioo (0 : ℝ) 1, Φ g f) := hRHS_lint

/-- `A_1(W) = 0` because `J_1 = 0` almost surely (channel has a single input state). -/
lemma carryJitterOverhead_one (r : ℕ) (W : GroupPMF ℤ) :
    carryJitterOverhead 1 (le_refl 1) r W = 0 := by
  unfold carryJitterOverhead
  refine setIntegral_eq_zero_of_forall_eq_zero fun f hf => ?_
  rw [dif_pos (Set.mem_Ioo.mp hf)]
  unfold treeChannelMI
  rw [Fin.sum_univ_one]
  have hpmf0 : (carryCondDist 1 (le_refl 1) f hf.1 hf.2).pmf 0 = 1 := by
    have h := (carryCondDist 1 (le_refl 1) f hf.1 hf.2).sum_one
    rwa [Fin.sum_univ_one] at h
  rw [hpmf0, one_mul]
  have htsum0 : (fun y : ℤ =>
      if (shiftPMF W ((r : ℤ) * ((0 : Fin 1) : ℤ))).pmf y = 0 then 0
      else (shiftPMF W ((r : ℤ) * ((0 : Fin 1) : ℤ))).pmf y *
        Real.log ((shiftPMF W ((r : ℤ) * ((0 : Fin 1) : ℤ))).pmf y /
          ∑ i : Fin 1, (carryCondDist 1 (le_refl 1) f hf.1 hf.2).pmf i *
            (shiftPMF W ((r : ℤ) * (i : ℤ))).pmf y)) = fun _ => 0 := by
    funext y; simp only [Fin.sum_univ_one, hpmf0, one_mul]
    by_cases h0 : (shiftPMF W ((r : ℤ) * ((0 : Fin 1) : ℤ))).pmf y = 0
    · rw [if_pos h0]
    · rw [if_neg h0, div_self h0, Real.log_one, mul_zero]
  rw [htsum0, tsum_zero]

/-- **Theorem 3(a), upper bounds (`eq:dn-concave`)** for finitely supported `W : GroupPMF ℤ`:
    `d_n(W) ≤ τ_r(W) * min (1/2) (Cpe(T_n) / n) ≤ (π / (6 √n)) * τ_r(W)`. -/
theorem carryDiff_le_min_finSupp (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W : GroupPMF ℤ)
    (hW : ∃ S : Finset ℤ, ∀ z : ℤ, z ∉ S → W.pmf z = 0) :
    carryDiff n hn r W ≤ shiftTV W r * min (1 / 2 : ℝ) (cpe (irwinHallCDF n) / (n : ℝ)) ∧
    shiftTV W r * min (1 / 2 : ℝ) (cpe (irwinHallCDF n) / (n : ℝ)) ≤
      (Real.pi / (6 * Real.sqrt n)) * shiftTV W r := by
  have hanti : ∀ (j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k), carryDiff k (by omega) r W ≤ carryDiff j (by omega) r W := by
    intro j k hj hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_refl _
    | succ m hm ih => exact le_trans (carryDiff_antitone_finSupp m (by omega) r W hW) ih
  have htv_nn : 0 ≤ shiftTV W r := by
    rw [← tvDist_shift_eq_shiftTV]; unfold tvDist
    exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Bound 1: `d_n(W) ≤ d_1(W) = A_2(W) ≤ τ_r(W) * Cpe(T_1) = (1/2) * τ_r(W)`!
  have hbd1 : carryDiff n hn r W ≤ shiftTV W r * (1 / 2 : ℝ) := by
    calc carryDiff n hn r W
        ≤ carryDiff 1 (le_refl 1) r W := hanti 1 n (le_refl 1) hn
      _ = carryJitterOverhead 2 (by omega) r W := by unfold carryDiff; rw [carryJitterOverhead_one]; ring
      _ ≤ shiftTV W r * cpe (irwinHallCDF 1) := carryJitterOverhead_le_cpe (by omega) r W
      _ = shiftTV W r * (1 / 2 : ℝ) := by rw [cpe_irwinHall_one]
  -- Bound 2: `n * d_n(W) ≤ ∑_{j=1}^n d_j(W) = A_{n+1}(W) ≤ τ_r(W) * Cpe(T_n)`!
  have hbd2 : carryDiff n hn r W ≤ shiftTV W r * (cpe (irwinHallCDF n) / (n : ℝ)) := by
    have htel : ∀ m : ℕ, 1 ≤ m →
        ∑ j ∈ Finset.range m, carryDiff (j + 1) (by omega) r W = carryJitterOverhead (m + 1) (by omega) r W := by
      intro m hm; induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          simp only [Finset.sum_range_one, zero_add]; unfold carryDiff
          rw [carryJitterOverhead_one]; ring
        | succ m' =>
          rw [Finset.sum_range_succ, ih (by omega)]; unfold carryDiff; ring
    have hsum_ge : (n : ℝ) * carryDiff n hn r W ≤ carryJitterOverhead (n + 1) (by omega) r W := by
      rw [← htel n hn]
      calc (n : ℝ) * carryDiff n hn r W
          = ∑ _j ∈ Finset.range n, carryDiff n hn r W := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range n, carryDiff (j + 1) (by omega) r W :=
            Finset.sum_le_sum fun j hj => hanti (j + 1) n (by omega) (by rw [Finset.mem_range] at hj; omega)
    have hAk := carryJitterOverhead_le_cpe (k := n + 1) (by omega) r W
    simp only [Nat.add_sub_cancel] at hAk
    have hle : (n : ℝ) * carryDiff n hn r W ≤ shiftTV W r * cpe (irwinHallCDF n) := le_trans hsum_ge hAk
    calc carryDiff n hn r W = ((n : ℝ) * carryDiff n hn r W) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ (shiftTV W r * cpe (irwinHallCDF n)) / (n : ℝ) := div_le_div_of_nonneg_right hle hn_pos.le
      _ = shiftTV W r * (cpe (irwinHallCDF n) / (n : ℝ)) := by ring
  constructor
  · rw [mul_min_of_nonneg _ _ htv_nn]; exact le_min hbd1 hbd2
  · have hcpe := cpe_irwinHall_le hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hdiv : cpe (irwinHallCDF n) / (n : ℝ) ≤ Real.pi / (6 * Real.sqrt n) := by
      calc cpe (irwinHallCDF n) / (n : ℝ)
          ≤ ((Real.pi / 6) * Real.sqrt n) / (n : ℝ) := div_le_div_of_nonneg_right hcpe hn_pos.le
        _ = Real.pi / (6 * Real.sqrt n) := by
            field_simp [hn_pos.ne', hsqrt_pos.ne']
            rw [Real.sq_sqrt hn_pos.le]
    calc shiftTV W r * min (1 / 2 : ℝ) (cpe (irwinHallCDF n) / (n : ℝ))
        ≤ shiftTV W r * (cpe (irwinHallCDF n) / (n : ℝ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) htv_nn
      _ ≤ shiftTV W r * (Real.pi / (6 * Real.sqrt n)) := mul_le_mul_of_nonneg_left hdiv htv_nn
      _ = (Real.pi / (6 * Real.sqrt n)) * shiftTV W r := mul_comm _ _

/-- **Theorem 3(c), monotonicity of `h(T_{n+1}) - h(T_n)`**:
    `h(T_{n+2}) - h(T_{n+1}) ≤ h(T_{n+1}) - h(T_n)` for all `n ≥ 1`. -/
theorem irwinHallDiffEntropy_diff_antitone (n : ℕ) (hn : 1 ≤ n) :
    irwinHallDiffEntropy (n + 2) - irwinHallDiffEntropy (n + 1) ≤
      irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n := by
  have hdirac_supp : ∃ S : Finset ℤ, ∀ z : ℤ, z ∉ S → diracZeroPMF.pmf z = 0 :=
    ⟨{0}, fun z hz => by simp only [Finset.mem_singleton] at hz; simp [diracZeroPMF, hz]⟩
  have h := carryDiff_antitone_finSupp n hn 1 diracZeroPMF hdirac_supp
  unfold carryDiff at h
  rwa [carryJitterOverhead_diracZero_eq (n + 2) (by omega),
       carryJitterOverhead_diracZero_eq (n + 1) (by omega),
       carryJitterOverhead_diracZero_eq n hn] at h

end CarryPhaseAndConcavity

section IrwinHallEntropyBounds

/-- `h(T_1) = 0`, since `T_1 ~ Unif(0, 1)` has density `1` on `[0, 1)` and `0` elsewhere. -/
lemma irwinHallDiffEntropy_one : irwinHallDiffEntropy 1 = 0 := by
  unfold irwinHallDiffEntropy
  have h0 : ∀ x : ℝ, entTerm (irwinHallPDF 1 x) = 0 := fun x => by
    unfold irwinHallPDF
    split_ifs <;> simp [entTerm]
  simp [h0]

/-- Explicit formula for `irwinHallPDF 2`: `x` on `(0, 1)` and `2 - x` on `[1, 2)`. -/
private lemma irwinHallPDF_two_Ioo_left {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    irwinHallPDF 2 x = x := by
  have h := irwinHallPDF_succ_eq_sub_cdf (k := 1) (le_refl 1) x
  have h1 : irwinHallCDF 1 x = x := by
    unfold irwinHallCDF
    have hsplit : Set.Iic x = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) x := by
      ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases h0 : t ≤ 0; exact Or.inl h0; exact Or.inr ⟨lt_of_not_ge h0, ht⟩
      · rintro (h0 | ⟨_, ht⟩) <;> linarith
    rw [hsplit, setIntegral_union (Set.disjoint_left.mpr fun t h1 h2 => by linarith [Set.mem_Iic.mp h1, h2.1])
        measurableSet_Ioc (irwinHallPDF_integrable 1).integrableOn (irwinHallPDF_integrable 1).integrableOn]
    have hA : ∫ t in Set.Iic (0 : ℝ), irwinHallPDF 1 t = 0 := by
      rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => irwinHallPDF_eq_zero_of_lt_zero 1 ht
    have hB : ∫ t in Set.Ioc (0 : ℝ) x, irwinHallPDF 1 t = x := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          setIntegral_congr_fun measurableSet_Ioo fun t ht => by
            unfold irwinHallPDF; rw [if_pos ⟨ht.1.le, lt_trans ht.2 hx1⟩]]
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hx0.le]
    linarith
  have h2 : irwinHallCDF 1 (x - 1) = 0 := by
    unfold irwinHallCDF
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    exact irwinHallPDF_eq_zero_of_lt_zero 1 (by linarith [Set.mem_Iic.mp ht])
  linarith

private lemma irwinHallPDF_two_Ioo_right {x : ℝ} (hx1 : 1 < x) (hx2 : x < 2) :
    irwinHallPDF 2 x = 2 - x := by
  have h := irwinHallPDF_succ_eq_sub_cdf (k := 1) (le_refl 1) x
  have h1 : irwinHallCDF 1 x = 1 := by
    unfold irwinHallCDF
    have hsplit : Set.Iic x = Set.Iic (0 : ℝ) ∪ Set.Ioo (0 : ℝ) 1 ∪ Set.Icc (1 : ℝ) x := by
      ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioo, Set.mem_Icc]
      constructor
      · intro ht
        by_cases h0 : t ≤ 0
        · exact Or.inl (Or.inl h0)
        · by_cases h1' : t < 1
          · exact Or.inl (Or.inr ⟨lt_of_not_ge h0, h1'⟩)
          · exact Or.inr ⟨le_of_not_gt h1', ht⟩
      · rintro ((h0 | ⟨_, h1'⟩) | ⟨_, ht⟩) <;> linarith
    rw [hsplit, setIntegral_union (Set.disjoint_left.mpr fun t ht1 ht2 => by
          rcases ht1 with h0 | ⟨_, h1'⟩
          · linarith [Set.mem_Iic.mp h0, ht2.1]
          · linarith [ht2.1]) measurableSet_Icc
          (irwinHallPDF_integrable 1).integrableOn (irwinHallPDF_integrable 1).integrableOn,
        setIntegral_union (Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [Set.mem_Iic.mp ht1, ht2.1])
          measurableSet_Ioo (irwinHallPDF_integrable 1).integrableOn (irwinHallPDF_integrable 1).integrableOn]
    have hA : ∫ t in Set.Iic (0 : ℝ), irwinHallPDF 1 t = 0 := by
      rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => irwinHallPDF_eq_zero_of_lt_zero 1 ht
    have hC : ∫ t in Set.Icc (1 : ℝ) x, irwinHallPDF 1 t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht => irwinHallPDF_eq_zero_of_ge 1 (by norm_num; exact ht.1)
    have hB : ∫ t in Set.Ioo (0 : ℝ) 1, irwinHallPDF 1 t = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun t ht => by unfold irwinHallPDF; rw [if_pos ⟨ht.1.le, ht.2⟩]]
      simp [Real.volume_Ioo]
    linarith
  have h2 : irwinHallCDF 1 (x - 1) = x - 1 := by
    unfold irwinHallCDF
    have hsplit : Set.Iic (x - 1) = Set.Iic (0 : ℝ) ∪ Set.Ioc (0 : ℝ) (x - 1) := by
      ext t; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases h0 : t ≤ 0; exact Or.inl h0; exact Or.inr ⟨lt_of_not_ge h0, ht⟩
      · rintro (h0 | ⟨_, ht⟩) <;> linarith
    rw [hsplit, setIntegral_union (Set.disjoint_left.mpr fun t h1 h2 => by linarith [Set.mem_Iic.mp h1, h2.1])
        measurableSet_Ioc (irwinHallPDF_integrable 1).integrableOn (irwinHallPDF_integrable 1).integrableOn]
    have hA : ∫ t in Set.Iic (0 : ℝ), irwinHallPDF 1 t = 0 := by
      rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => irwinHallPDF_eq_zero_of_lt_zero 1 ht
    have hB : ∫ t in Set.Ioc (0 : ℝ) (x - 1), irwinHallPDF 1 t = x - 1 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          setIntegral_congr_fun measurableSet_Ioo fun t ht => by
            unfold irwinHallPDF; rw [if_pos ⟨ht.1.le, by linarith [ht.2]⟩]]
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ x - 1)]
    linarith
  linarith

/-- `h(T_2) = 1 / 2`, since `T_2` has the symmetric triangular density on `(0, 2)`. -/
lemma irwinHallDiffEntropy_two : irwinHallDiffEntropy 2 = 1 / 2 := by
  unfold irwinHallDiffEntropy
  have hI01_raw : ∫ x in (0 : ℝ)..1, -(x * Real.log x) = 1 / 4 := by
    let F : ℝ → ℝ := fun x => x ^ 2 / 4 - (x ^ 2 / 2) * Real.log x
    have hcont : ContinuousOn (fun x : ℝ => -(x * Real.log x)) (Set.Icc 0 1) :=
      (Real.continuous_mul_log.neg).continuousOn
    have hInt : IntervalIntegrable (fun x : ℝ => -(x * Real.log x)) volume 0 1 :=
      hcont.intervalIntegrable_of_Icc zero_le_one
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (-(x * Real.log x)) x := fun x hx => by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (2 * x / 4) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 4
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (2 * x / 2) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      have h3 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.1.ne'
      have h23 := h2.fun_mul h3
      convert h1.sub h23 using 1
      field_simp [hx.1.ne']; ring
    have hF_0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ 2 / 4) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun x : ℝ => x ^ 2 / 4) := (continuous_pow 2).div_const 4
        have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using ht
      have h2 : Tendsto (fun x : ℝ => (x / 2) * (x * Real.log x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have ha : Tendsto (fun x : ℝ => x / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : Continuous (fun x : ℝ => x / 2) := continuous_id.div_const 2
          have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using ht
        have hb : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have ht := (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using ht
        simpa using ha.mul hb
      have hrew : F = fun x => x ^ 2 / 4 - (x / 2) * (x * Real.log x) := funext fun x => by dsimp only [F]; ring
      rw [hrew]
      simpa using h1.sub h2
    have hF_1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (1 / 4 : ℝ)) := by
      have hcont1 : ContinuousAt F 1 := by
        have hc1 : Continuous (fun x : ℝ => x ^ 2 / 4) := (continuous_pow 2).div_const 4
        have hc2 : Continuous (fun x : ℝ => x ^ 2 / 2) := (continuous_pow 2).div_const 2
        exact hc1.continuousAt.sub (hc2.continuousAt.mul (Real.continuousAt_log one_ne_zero))
      have hval : F 1 = 1 / 4 := by simp [F]
      rw [← hval]
      exact hcont1.tendsto.mono_left nhdsWithin_le_nhds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hInt hF_0 hF_1
    linarith
  have hI01 : ∫ x in Set.Ioo (0 : ℝ) 1, entTerm (irwinHallPDF 2 x) = 1 / 4 := by
    have hcongr : ∀ x ∈ Set.Ioo (0 : ℝ) 1, entTerm (irwinHallPDF 2 x) = -(x * Real.log x) := fun x hx => by
      rw [irwinHallPDF_two_Ioo_left hx.1 hx.2]; unfold entTerm; rw [if_neg (not_le.mpr hx.1)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hI01_raw]
  have hI12 : ∫ x in Set.Ioo (1 : ℝ) 2, entTerm (irwinHallPDF 2 x) = 1 / 4 := by
    have hcongr : ∀ x ∈ Set.Ioo (1 : ℝ) 2, entTerm (irwinHallPDF 2 x) = -((2 - x) * Real.log (2 - x)) := fun x hx => by
      rw [irwinHallPDF_two_Ioo_right hx.1 hx.2]; unfold entTerm; rw [if_neg (not_le.mpr (by linarith [hx.2] : 0 < 2 - x))]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => -(u * Real.log u)) (2 : ℝ) (a := (1 : ℝ)) (b := 2)
    simp only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num] at hsub
    rw [hsub, hI01_raw]
  -- Combine `Ioo 0 1` and `Ioo 1 2`:
  have hsupp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 2 → entTerm (irwinHallPDF 2 x) = 0 := fun x hx => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · rw [irwinHallPDF_eq_zero_of_lt_zero 2 hlt]; simp [entTerm]
    · rw [irwinHallPDF_eq_zero_of_ge 2 (by norm_num; exact hgt.le)]; simp [entTerm]
  have hint_all : Integrable (fun x : ℝ => entTerm (irwinHallPDF 2 x)) volume := by
    have hm : Measurable (fun x : ℝ => entTerm (irwinHallPDF 2 x)) :=
      continuous_entTerm'.measurable.comp (irwinHallPDF_measurable 2)
    have hbd : ∀ x : ℝ, ‖entTerm (irwinHallPDF 2 x)‖ ≤ (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x := fun x => by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (entTerm_nonneg (irwinHallPDF_nonneg 2 x) (irwinHallPDF_le_one 2 x))]
        exact entTerm_le_one' (irwinHallPDF_nonneg 2 x) (irwinHallPDF_le_one 2 x)
      · rw [Set.indicator_of_notMem hx, hsupp x hx, norm_zero]
    exact ((integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Icc (0 : ℝ) 2) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hsplit : (volume.restrict (Set.Icc (0 : ℝ) 2)) = volume.restrict (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) 2) := by
    refine Measure.restrict_congr_set ?_
    have h1 : (Set.Ioo (0 : ℝ) 2 : Set ℝ) =ᵐ[volume] Set.Icc (0 : ℝ) 2 := Ioo_ae_eq_Icc
    have h2 : (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) 2 : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 2 := by
      have hdiff : Set.Ioo (0 : ℝ) 2 \ (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) 2) = {1} := by
        ext x; simp only [Set.mem_diff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨h0, h2⟩, hnot⟩
          push_neg at hnot
          by_cases h1 : x ≤ 1
          · linarith [hnot.1 h0]
          · linarith [hnot.2 (lt_of_not_ge h1)]
        · rintro rfl; refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
          push_neg; exact ⟨fun _ => le_refl (1 : ℝ), fun h => absurd h (lt_irrefl 1)⟩
      have hsub : Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioo (0 : ℝ) 2 := by
        rintro x (⟨h0, h1⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by rw [Set.diff_eq_empty.mpr hsub, measure_empty], ?_⟩
      rw [hdiff, Real.volume_singleton]
    exact (h2.trans h1).symm
  rw [hsplit, setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1])
      measurableSet_Ioo hint_all.integrableOn hint_all.integrableOn, hI01, hI12]
  norm_num

/-- **Theorem 3(c), base value**: `h(T_2) - h(T_1) = 1 / 2`. -/
theorem irwinHallDiffEntropy_diff_one :
    irwinHallDiffEntropy 2 - irwinHallDiffEntropy 1 = 1 / 2 := by
  rw [irwinHallDiffEntropy_two, irwinHallDiffEntropy_one, sub_zero]

set_option maxHeartbeats 400000 in
/-- **Gaussian max-entropy upper bound for Irwin–Hall**:
    `h(T_k) ≤ (1 / 2) * log (2 * π * e * (k / 12))` for all `k ≥ 1`. -/
lemma irwinHallDiffEntropy_le_gaussian (k : ℕ) (hk : 1 ≤ k) :
    irwinHallDiffEntropy k ≤ (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ((k : ℝ) / 12)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let μk : ℝ := (k : ℝ) / 2
  -- Centered Irwin–Hall density on `Fin 1 → ℝ`: `f(x) = irwinHallPDF k (x 0 + k / 2)`!
  have hf_def : ∃ f : Density 1, ∀ x : Fin 1 → ℝ, f.pdf x = irwinHallPDF k (x 0 + μk) := by
    refine ⟨{
      pdf := fun x => irwinHallPDF k (x 0 + μk)
      nonneg := fun x => irwinHallPDF_nonneg k _
      integrable := (integrable_fin1_iff (fun t : ℝ => irwinHallPDF k (t + μk))).mpr
        ((irwinHallPDF_integrable k).comp_add_right μk)
      integral_one := by
        rw [integral_fin1_eq (fun t : ℝ => irwinHallPDF k (t + μk)),
            MeasureTheory.integral_add_right_eq_self (fun t => irwinHallPDF k t) μk]
        exact irwinHallPDF_integral_one k hk
    }, fun _ => rfl⟩
  rcases hf_def with ⟨f, hf_pdf⟩
  have hf_ent : HasFiniteDiffEntropy f := by
    unfold HasFiniteDiffEntropy
    have h1 : Integrable (fun t : ℝ => entTerm (irwinHallPDF k (t + μk))) volume := by
      have h0 : Integrable (fun t : ℝ => entTerm (irwinHallPDF k t)) volume := by
        have hm : Measurable (fun t : ℝ => entTerm (irwinHallPDF k t)) :=
          continuous_entTerm'.measurable.comp (irwinHallPDF_measurable k)
        have hbd : ∀ t : ℝ, ‖entTerm (irwinHallPDF k t)‖ ≤ (Set.Icc (0 : ℝ) (k : ℝ)).indicator (fun _ => (1 : ℝ)) t := fun t => by
          by_cases ht : t ∈ Set.Icc (0 : ℝ) (k : ℝ)
          · rw [Set.indicator_of_mem ht, Real.norm_eq_abs,
                abs_of_nonneg (entTerm_nonneg (irwinHallPDF_nonneg k t) (irwinHallPDF_le_one k t))]
            exact entTerm_le_one' (irwinHallPDF_nonneg k t) (irwinHallPDF_le_one k t)
          · rw [Set.indicator_of_notMem ht]
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
            rcases ht with hlt | hgt
            · rw [irwinHallPDF_eq_zero_of_lt_zero k hlt]; simp [entTerm]
            · rw [irwinHallPDF_eq_zero_of_ge k hgt.le]; simp [entTerm]
        exact ((integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Icc (0 : ℝ) (k : ℝ))
          (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
          hm.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
      exact h0.comp_add_right μk
    have hcomp := (integrable_fin1_iff (fun t : ℝ => entTerm (irwinHallPDF k (t + μk)))).mpr h1
    refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [← hf_pdf x]; rfl
  have hf_m2 : HasFiniteSecondMoment f := by
    unfold HasFiniteSecondMoment
    have h1 : Integrable (fun t : ℝ => t ^ 2 * irwinHallPDF k (t + μk)) volume := by
      have h0 : Integrable (fun s : ℝ => (s - μk) ^ 2 * irwinHallPDF k s) volume := by
        have hsupp : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) (k : ℝ) → (s - μk) ^ 2 * irwinHallPDF k s = 0 := fun s hs => by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
          rcases hs with hlt | hgt
          · rw [irwinHallPDF_eq_zero_of_lt_zero k hlt, mul_zero]
          · rw [irwinHallPDF_eq_zero_of_ge k hgt.le, mul_zero]
        have hm : Measurable (fun s : ℝ => (s - μk) ^ 2 * irwinHallPDF k s) :=
          ((continuous_id.sub continuous_const).pow 2).measurable.mul (irwinHallPDF_measurable k)
        have hbd : ∀ s : ℝ, ‖(s - μk) ^ 2 * irwinHallPDF k s‖ ≤
            (Set.Icc (0 : ℝ) (k : ℝ)).indicator (fun _ => ((k : ℝ) ^ 2)) s := fun s => by
          by_cases hs : s ∈ Set.Icc (0 : ℝ) (k : ℝ)
          · rw [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (irwinHallPDF_nonneg k s))]
            calc (s - μk) ^ 2 * irwinHallPDF k s ≤ (s - μk) ^ 2 * 1 :=
                  mul_le_mul_of_nonneg_left (irwinHallPDF_le_one k s) (sq_nonneg _)
              _ = (s - μk) ^ 2 := mul_one _
              _ ≤ (k : ℝ) ^ 2 := by dsimp only [μk]; nlinarith [hs.1, hs.2]
          · rw [Set.indicator_of_notMem hs, hsupp s hs, norm_zero]
        exact ((integrableOn_const (μ := volume) (C := (k : ℝ) ^ 2) (s := Set.Icc (0 : ℝ) (k : ℝ))
          (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
          hm.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
      have hcomp := h0.comp_add_right μk
      refine hcomp.congr (Filter.Eventually.of_forall fun t => ?_); dsimp only; ring_nf
    have hcomp := (integrable_fin1_iff (fun t : ℝ => t ^ 2 * irwinHallPDF k (t + μk))).mpr h1
    refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_); dsimp only; rw [Fin.sum_univ_one, ← hf_pdf x]
  have hvar : ∫ x : Fin 1 → ℝ, (x 0) ^ 2 * f.pdf x ≤ (k : ℝ) / 12 := by
    have hrew1 : (fun x : Fin 1 → ℝ => (x 0) ^ 2 * f.pdf x) = fun x => (x 0) ^ 2 * irwinHallPDF k (x 0 + μk) :=
      funext fun x => by rw [hf_pdf x]
    rw [hrew1, integral_fin1_eq (fun t : ℝ => t ^ 2 * irwinHallPDF k (t + μk))]
    have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume) (fun s : ℝ => (s - μk) ^ 2 * irwinHallPDF k s) μk
    have hrew : (fun t : ℝ => t ^ 2 * irwinHallPDF k (t + μk)) = fun t => ((t + μk) - μk) ^ 2 * irwinHallPDF k (t + μk) :=
      funext fun t => by ring_nf
    rw [hrew, hshift, (irwinHall_mean_and_var k hk).2]
  have hdiff_eq : diffEntropy f = irwinHallDiffEntropy k := by
    unfold diffEntropy irwinHallDiffEntropy
    have hrew1 : (fun x : Fin 1 → ℝ => if f.pdf x ≤ 0 then 0 else -f.pdf x * Real.log (f.pdf x)) =
        fun x => entTerm (irwinHallPDF k (x 0 + μk)) := funext fun x => by rw [hf_pdf x]; rfl
    rw [hrew1, integral_fin1_eq (fun t : ℝ => entTerm (irwinHallPDF k (t + μk))),
        MeasureTheory.integral_add_right_eq_self (μ := volume) (fun t => entTerm (irwinHallPDF k t)) μk]
  rw [← hdiff_eq]
  exact diffEntropy_le_gaussian f hf_ent hf_m2 (v := (k : ℝ) / 12) (div_pos hk_pos (by norm_num)) hvar

end IrwinHallEntropyBounds

section CellHybridAndTransfer

/-- `HybridLaw.mixedEntropy` equals `∑ c, ∫ y, entTerm (V.jointPdf y c)` for any regular hybrid law. -/
private lemma hybridLaw_mixedEntropy_eq_sum_integral_jointPdf
    {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (V : HybridLaw Γ) (hReg : V.IsRegular) :
    V.mixedEntropy = ∑ c : Γ, ∫ y : ℝ, entTerm (V.jointPdf y c) := by
  unfold HybridLaw.mixedEntropy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : 0 < V.disc.pmf c
  · have hpi := V.disc.pmf c
    have hf_int : Integrable (fun y : ℝ => (V.cond c).pdf (fun _ => y)) volume :=
      (integrable_fin1_iff (fun t => (V.cond c).pdf (fun _ => t))).mp (by
        have hrew : (fun x : Fin 1 → ℝ => (V.cond c).pdf (fun _ => x 0)) = (V.cond c).pdf := by
          funext x; congr 1; funext i; fin_cases i; rfl
        rw [hrew]; exact (V.cond c).integrable)
    have hf_one : ∫ y : ℝ, (V.cond c).pdf (fun _ => y) = 1 := by
      rw [← integral_fin1_eq (fun t => (V.cond c).pdf (fun _ => t))]
      have hrew : (fun x : Fin 1 → ℝ => (V.cond c).pdf (fun _ => x 0)) = (V.cond c).pdf := by
        funext x; congr 1; funext i; fin_cases i; rfl
      rw [hrew]; exact (V.cond c).integral_one
    have hdiff_eq : diffEntropy (V.cond c) = ∫ y : ℝ, entTerm ((V.cond c).pdf (fun _ => y)) := by
      unfold diffEntropy
      have hrew : (fun x : Fin 1 → ℝ => if (V.cond c).pdf x ≤ 0 then 0 else -(V.cond c).pdf x * Real.log ((V.cond c).pdf x)) =
          fun x => entTerm ((V.cond c).pdf (fun _ => x 0)) := by
        funext x
        have hx : (fun _ : Fin 1 => x 0) = x := by funext i; fin_cases i; rfl
        rw [hx]; rfl
      rw [hrew, integral_fin1_eq (fun t => entTerm ((V.cond c).pdf (fun _ => t)))]
    have hent_int : Integrable (fun y : ℝ => entTerm ((V.cond c).pdf (fun _ => y))) volume := by
      have h := (hReg c hc).2
      unfold HasFiniteDiffEntropy at h
      have hrew : (fun x : Fin 1 → ℝ => entTerm ((V.cond c).pdf (fun _ => x 0))) =
          fun x => if (V.cond c).pdf x ≤ 0 then 0 else -(V.cond c).pdf x * Real.log ((V.cond c).pdf x) := by
        funext x
        have hx : (fun _ : Fin 1 => x 0) = x := by funext i; fin_cases i; rfl
        rw [hx]; rfl
      exact (integrable_fin1_iff (fun t => entTerm ((V.cond c).pdf (fun _ => t)))).mp (hrew ▸ h)
    have hpt : (fun y : ℝ => entTerm (V.jointPdf y c)) =
        fun y => entTerm (V.disc.pmf c) * (V.cond c).pdf (fun _ => y) +
          V.disc.pmf c * entTerm ((V.cond c).pdf (fun _ => y)) := by
      funext y; unfold HybridLaw.jointPdf entTerm
      by_cases hf0 : (V.cond c).pdf (fun _ => y) ≤ 0
      · have heq0 : (V.cond c).pdf (fun _ => y) = 0 := le_antisymm hf0 ((V.cond c).nonneg _)
        simp [heq0]
      · have hf_pos : 0 < (V.cond c).pdf (fun _ => y) := lt_of_not_ge hf0
        have hmul_pos : 0 < V.disc.pmf c * (V.cond c).pdf (fun _ => y) := mul_pos hc hf_pos
        rw [if_neg (not_le.mpr hmul_pos), if_neg (not_le.mpr hc), if_neg hf0, Real.log_mul hc.ne' hf_pos.ne']; ring
    rw [hpt, integral_add (hf_int.const_mul _) (hent_int.const_mul _),
        integral_const_mul, integral_const_mul, hf_one, mul_one, hdiff_eq]
  · have h0 : V.disc.pmf c = 0 := le_antisymm (not_lt.mp hc) (V.disc.nonneg c)
    simp [HybridLaw.jointPdf, h0, entTerm]

/-- Finite-support bound for `p.convPow k`: if `p` is supported on `S`, then `p.convPow k` is
    supported on a finite set `S_k` (namely `Icc (-k * M) (k * M)`). -/
private lemma convPow_finSupp_of_finSupp (p : GroupPMF ℤ) (S : Finset ℤ)
    (hS : ∀ z : ℤ, z ∉ S → p.pmf z = 0) :
    ∀ k : ℕ, ∃ T : Finset ℤ, ∀ z : ℤ, z ∉ T → (p.convPow k).pmf z = 0 := by
  intro k
  induction k with
  | zero =>
    refine ⟨{0}, fun z hz => ?_⟩
    simp only [Finset.mem_singleton] at hz
    simp [GroupPMF.convPow, GroupPMF.dirac, hz]
  | succ m ih =>
    rcases ih with ⟨T, hT⟩
    refine ⟨T.biUnion fun a => S.image fun b => a + b, fun z hz => ?_⟩
    rw [GroupPMF.convPow, GroupPMF.conv_pmf_eq]
    rw [show (fun a : ℤ => (p.convPow m).pmf a * p.pmf (z - a)) = fun _ => 0 from funext fun a => by
      by_cases ha : a ∈ T
      · by_cases hb : z - a ∈ S
        · exfalso; apply hz
          rw [Finset.mem_biUnion]
          exact ⟨a, ha, Finset.mem_image.mpr ⟨z - a, hb, by ring⟩⟩
        · rw [hS (z - a) hb, mul_zero]
      · rw [hT a ha, zero_mul], tsum_zero]

private lemma integrable_sum_shift_irwinHall1 {r : ℕ} [NeZero r] (p : GroupPMF ℤ) (c : ZMod r) (T : Finset ℤ) :
    Integrable (fun t : ℝ => ∑ z ∈ T,
      if (z : ZMod r) = c then p.pmf z * irwinHallPDF 1 (t - (z : ℝ) / (r : ℝ)) else 0) volume := by
  induction T using Finset.induction with
  | empty => simpa using (integrable_zero ℝ ℝ volume)
  | insert a s ha ih =>
    have hrew : (fun t : ℝ => ∑ z ∈ insert a s,
        if (z : ZMod r) = c then p.pmf z * irwinHallPDF 1 (t - (z : ℝ) / (r : ℝ)) else 0) =
        fun t => (if (a : ZMod r) = c then p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) else 0) +
          ∑ z ∈ s, if (z : ZMod r) = c then p.pmf z * irwinHallPDF 1 (t - (z : ℝ) / (r : ℝ)) else 0 :=
      funext fun t => Finset.sum_insert ha
    rw [hrew]
    have h1 : Integrable (fun t : ℝ => if (a : ZMod r) = c then p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) else 0) volume := by
      by_cases hca : (a : ZMod r) = c
      · have hrew' : (fun t : ℝ => if (a : ZMod r) = c then p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) else 0) =
            fun t => p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) := funext fun _ => if_pos hca
        rw [hrew']; exact ((irwinHallPDF_integrable 1).comp_sub_right _).const_mul _
      · have hrew' : (fun t : ℝ => if (a : ZMod r) = c then p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) else 0) =
            fun _ => 0 := funext fun _ => if_neg hca
        rw [hrew']; exact integrable_zero ℝ ℝ volume
    exact h1.add ih

private lemma integral_sum_shift_irwinHall1 {r : ℕ} [NeZero r] (p : GroupPMF ℤ) (c : ZMod r) (T : Finset ℤ) :
    ∫ t : ℝ, (∑ z ∈ T, if (z : ZMod r) = c then p.pmf z * irwinHallPDF 1 (t - (z : ℝ) / (r : ℝ)) else 0) =
      ∑ z ∈ T, if (z : ZMod r) = c then p.pmf z else 0 := by
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun t : ℝ => ∑ z ∈ insert a s,
        if (z : ZMod r) = c then p.pmf z * irwinHallPDF 1 (t - (z : ℝ) / (r : ℝ)) else 0) =
        fun t => (if (a : ZMod r) = c then p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) else 0) +
          ∑ z ∈ s, if (z : ZMod r) = c then p.pmf z * irwinHallPDF 1 (t - (z : ℝ) / (r : ℝ)) else 0 :=
      funext fun t => Finset.sum_insert ha
    have ha_int : Integrable (fun t : ℝ => if (a : ZMod r) = c then p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) else 0) volume := by
      by_cases hca : (a : ZMod r) = c
      · have h1 : (fun t : ℝ => if (a : ZMod r) = c then p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) else 0) =
            fun t => p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) := funext fun _ => if_pos hca
        rw [h1]; exact ((irwinHallPDF_integrable 1).comp_sub_right _).const_mul _
      · have h1 : (fun t : ℝ => if (a : ZMod r) = c then p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) else 0) =
            fun _ => 0 := funext fun _ => if_neg hca
        rw [h1]; exact integrable_zero ℝ ℝ volume
    rw [hrew, integral_add ha_int (integrable_sum_shift_irwinHall1 p c s), Finset.sum_insert ha, ih]
    congr 1
    by_cases hca : (a : ZMod r) = c
    · rw [if_pos hca]
      have h1 : (fun t : ℝ => if (a : ZMod r) = c then p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) else 0) =
          fun t => p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) := funext fun _ => if_pos hca
      rw [h1, integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun t => irwinHallPDF 1 t),
          irwinHallPDF_integral_one 1 (le_refl 1), mul_one]
    · rw [if_neg hca]
      have h1 : (fun t : ℝ => if (a : ZMod r) = c then p.pmf a * irwinHallPDF 1 (t - (a : ℝ) / (r : ℝ)) else 0) =
          fun _ => 0 := funext fun _ => if_neg hca
      rw [h1, integral_zero]

/-- The cell-hybrid law `V = (X_1 / r + U_1, X_1 mod r)` on `ℝ × ZMod r` for a finitely supported
    `p : GroupPMF ℤ` and `r ≥ 1`. -/
noncomputable def cellHybridLaw (p : GroupPMF ℤ) (S : Finset ℤ) (hS : ∀ z : ℤ, z ∉ S → p.pmf z = 0)
    (r : ℕ) (hr : 1 ≤ r) :
    letI : NeZero r := ⟨by omega⟩
    HybridLaw (ZMod r) :=
  letI : NeZero r := ⟨by omega⟩
  let q := p.map (Int.cast : ℤ → ZMod r)
  let D : ProbDist (ZMod r) := {
    pmf := q.pmf
    nonneg := q.nonneg
    sum_one := by have h := q.tsum_one; rwa [tsum_fintype] at h
  }
  {
    disc := D
    cond := fun c =>
      if hc : 0 < D.pmf c then
        {
          pdf := fun x =>
            (∑ z ∈ S, if (z : ZMod r) = c then p.pmf z * irwinHallPDF 1 (x 0 - (z : ℝ) / (r : ℝ)) else 0) / D.pmf c
          nonneg := fun x => div_nonneg (Finset.sum_nonneg fun z _ => by
            split_ifs
            · exact mul_nonneg (p.nonneg z) (irwinHallPDF_nonneg 1 _)
            · exact le_refl 0) hc.le
          integrable := (integrable_fin1_iff (fun t : ℝ =>
            (∑ z ∈ S, if (z : ZMod r) = c then p.pmf z * irwinHallPDF 1 (t - (z : ℝ) / (r : ℝ)) else 0) / D.pmf c)).mpr
            ((integrable_sum_shift_irwinHall1 p c S).div_const (D.pmf c))
          integral_one := by
            rw [integral_fin1_eq (fun t : ℝ =>
              (∑ z ∈ S, if (z : ZMod r) = c then p.pmf z * irwinHallPDF 1 (t - (z : ℝ) / (r : ℝ)) else 0) / D.pmf c),
              integral_div, integral_sum_shift_irwinHall1 p c S]
            have hnum : (∑ z ∈ S, if (z : ZMod r) = c then p.pmf z else 0) = D.pmf c := by
              change ∑ z ∈ S, (if (z : ZMod r) = c then p.pmf z else 0) = (p.map (Int.cast : ℤ → ZMod r)).pmf c
              unfold GroupPMF.map; dsimp only
              rw [tsum_eq_sum (s := S) fun z hz => by split_ifs <;> simp [hS z hz]]
              exact Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
            rw [hnum, div_self hc.ne']
        }
      else gaussianDensity1D 1 zero_lt_one
  }

/-- Convolution of `irwinHallPDF k` with `irwinHallPDF 1` is `irwinHallPDF (k + 1)` for `k ≥ 1`. -/
private lemma irwinHallPDF_conv_one (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    ∫ t : ℝ, irwinHallPDF k (x - t) * irwinHallPDF 1 t = irwinHallPDF (k + 1) x := by
  have hsupp : ∀ t : ℝ, t ∉ Set.Ico (0 : ℝ) 1 → irwinHallPDF k (x - t) * irwinHallPDF 1 t = 0 := fun t ht => by
    have h1 : irwinHallPDF 1 t = 0 := by unfold irwinHallPDF; exact if_neg (by simpa [Set.mem_Ico] using ht)
    rw [h1, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      Measure.restrict_congr_set Ioo_ae_eq_Ico.symm,
      setIntegral_congr_fun measurableSet_Ioo fun t ht => by
        have h1 : irwinHallPDF 1 t = 1 := by unfold irwinHallPDF; exact if_pos ⟨ht.1.le, ht.2⟩
        rw [h1, mul_one],
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  cases k with
  | zero => omega
  | succ k' => rfl

private lemma map_intCast_pmf_eq_sum {r : ℕ} [NeZero r] (W : GroupPMF ℤ) (T : Finset ℤ)
    (hT : ∀ z : ℤ, z ∉ T → W.pmf z = 0) (c : ZMod r) :
    (W.map (Int.cast : ℤ → ZMod r)).pmf c = ∑ z ∈ T, if (z : ZMod r) = c then W.pmf z else 0 := by
  unfold GroupPMF.map; dsimp only
  rw [tsum_eq_sum (s := T) fun z hz => by split_ifs <;> simp [hT z hz]]
  exact Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl

/-- Exact discrete marginal of `(cellHybridLaw p S hS r hr).convPow k` for `k ≥ 1`. -/
private lemma cellHybridLaw_convPow_disc (p : GroupPMF ℤ) (S : Finset ℤ)
    (hS : ∀ z : ℤ, z ∉ S → p.pmf z = 0) (r : ℕ) (hr : 1 ≤ r) :
    letI : NeZero r := ⟨by omega⟩
    let V := cellHybridLaw p S hS r hr
    ∀ (k : ℕ), 1 ≤ k →
      ∀ c : ZMod r, (V.convPow k).disc.pmf c = ((p.convPow k).map (Int.cast : ℤ → ZMod r)).pmf c := by
  letI : NeZero r := ⟨by omega⟩
  intro V k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro c
    change (p.map (Int.cast : ℤ → ZMod r)).pmf c = ((p.convPow 1).map (Int.cast : ℤ → ZMod r)).pmf c
    rw [convPow_one]
  | succ m hm ih =>
    intro c
    have hV_succ : V.convPow (m + 1) = (V.convPow m).conv V := by cases m with | zero => omega | succ m' => rfl
    rcases convPow_finSupp_of_finSupp p S hS m with ⟨Tm, hTm⟩
    rcases convPow_finSupp_of_finSupp p S hS (m + 1) with ⟨Tm1, hTm1⟩
    rw [hV_succ]
    change ∑ c₁ : ZMod r, (V.convPow m).disc.pmf c₁ * V.disc.pmf (c - c₁) = _
    simp_rw [ih]
    change ∑ c₁ : ZMod r, ((p.convPow m).map (Int.cast : ℤ → ZMod r)).pmf c₁ *
        (p.map (Int.cast : ℤ → ZMod r)).pmf (c - c₁) =
      (((p.convPow m).conv p).map (Int.cast : ℤ → ZMod r)).pmf c
    simp_rw [map_intCast_pmf_eq_sum (p.convPow m) Tm hTm, map_intCast_pmf_eq_sum p S hS,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ a ∈ Tm, ∑ c₁ : ZMod r, ∑ b ∈ S,
        (if (a : ZMod r) = c₁ then (p.convPow m).pmf a else 0) * (if (b : ZMod r) = c - c₁ then p.pmf b else 0) =
        ∑ b ∈ S, if ((a + b : ℤ) : ZMod r) = c then (p.convPow m).pmf a * p.pmf b else 0 := fun a _ => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (a : ZMod r)]
      · rw [if_pos rfl]
        by_cases hab : ((a + b : ℤ) : ZMod r) = c
        · have hb : (b : ZMod r) = c - (a : ZMod r) := by push_cast at hab; exact eq_sub_of_add_eq' hab
          rw [if_pos hb, if_pos hab]
        · have hb : (b : ZMod r) ≠ c - (a : ZMod r) := fun h => hab (by push_cast; rw [h]; ring)
          rw [if_neg hb, if_neg hab, mul_zero]
      · intro c₁ _ hc₁; rw [if_neg (Ne.symm hc₁), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl hstep]
    symm
    let Ttot := Tm1 ∪ Tm.biUnion fun a => S.image fun b => a + b
    have hTtot : ∀ z : ℤ, z ∉ Ttot → ((p.convPow m).conv p).pmf z = 0 := fun z hz =>
      hTm1 z (fun h => hz (Finset.mem_union_left _ h))
    rw [map_intCast_pmf_eq_sum ((p.convPow m).conv p) Ttot hTtot]
    have hconv_eq : ∀ z ∈ Ttot, (if (z : ZMod r) = c then ((p.convPow m).conv p).pmf z else 0) =
        ∑ a ∈ Tm, ∑ b ∈ S, if a + b = z ∧ ((a + b : ℤ) : ZMod r) = c then (p.convPow m).pmf a * p.pmf b else 0 := fun z _ => by
      rw [GroupPMF.conv_pmf_eq, tsum_eq_sum (s := Tm) fun a ha => by rw [hTm a ha, zero_mul]]
      by_cases hzc : (z : ZMod r) = c
      · rw [if_pos hzc]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hza : z - a ∈ S
        · rw [Finset.sum_eq_single (z - a)]
          · have h1 : a + (z - a) = z := by ring
            have h2 : ((a + (z - a) : ℤ) : ZMod r) = c := by rw [h1]; exact hzc
            rw [if_pos ⟨h1, h2⟩]
          · intro b _ hb; rw [if_neg (fun h => hb (by linarith [h.1]))]
          · intro h; exact absurd hza h
        · rw [hS (z - a) hza, mul_zero]
          symm; exact Finset.sum_eq_zero fun b hb => if_neg (fun h => hza (by convert hb using 1; linarith [h.1]))
      · rw [if_neg hzc]; symm
        exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
          if_neg (fun h => hzc (by rw [← h.1]; exact h.2))
    rw [Finset.sum_congr rfl hconv_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.sum_eq_single (a + b)]
    · by_cases hab : ((a + b : ℤ) : ZMod r) = c
      · rw [if_pos ⟨rfl, hab⟩, if_pos hab]
      · rw [if_neg (fun h => hab h.2), if_neg hab]
    · intro z _ hz; rw [if_neg (fun h => hz h.1.symm)]
    · intro h; exfalso; apply h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩)

private lemma integrable_and_integral_finset_sum {ι : Type*} [DecidableEq ι] (T : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ T, Integrable (g i) volume) :
    Integrable (fun x => ∑ i ∈ T, g i x) volume ∧
    ∫ x, (∑ i ∈ T, g i x) = ∑ i ∈ T, ∫ x, g i x := by
  induction T using Finset.induction with
  | empty => exact ⟨by simpa using (integrable_zero ℝ ℝ volume), by simp⟩
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, g i x) = fun x => g a x + ∑ i ∈ s, g i x :=
      funext fun x => Finset.sum_insert ha
    have ih' := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [hrew]
    exact ⟨(hg a (Finset.mem_insert_self a s)).add ih'.1,
      by rw [integral_add (hg a (Finset.mem_insert_self a s)) ih'.1, Finset.sum_insert ha, ih'.2]⟩

set_option maxHeartbeats 600000 in
/-- Exact joint hybrid density of `(cellHybridLaw p S hS r hr).convPow k` for `k ≥ 1`. -/
private lemma cellHybridLaw_convPow_formula (p : GroupPMF ℤ) (S : Finset ℤ)
    (hS : ∀ z : ℤ, z ∉ S → p.pmf z = 0) (r : ℕ) (hr : 1 ≤ r) :
    letI : NeZero r := ⟨by omega⟩
    let V := cellHybridLaw p S hS r hr
    ∀ (k : ℕ), 1 ≤ k →
      (∀ c : ZMod r, (V.convPow k).disc.pmf c = ((p.convPow k).map (Int.cast : ℤ → ZMod r)).pmf c) ∧
      (∀ (y : ℝ) (c : ZMod r), (V.convPow k).jointPdf y c =
        ∑' z : ℤ, if (z : ZMod r) = c then (p.convPow k).pmf z * irwinHallPDF k (y - (z : ℝ) / (r : ℝ)) else 0) := by
  letI : NeZero r := ⟨by omega⟩
  intro V k hk
  refine ⟨cellHybridLaw_convPow_disc p S hS r hr k hk, ?_⟩
  induction k, hk using Nat.le_induction with
  | base =>
    intro y c
    rw [convPow_one]
    change V.jointPdf y c = _
    unfold HybridLaw.jointPdf V cellHybridLaw
    dsimp only
    split_ifs with hc
    · rw [mul_div_cancel₀ _ hc.ne']
      rw [tsum_eq_sum (s := S) fun z hz => by split_ifs <;> simp [hS z hz]]
    · have h0 : (p.map (Int.cast : ℤ → ZMod r)).pmf c = 0 :=
        le_antisymm (not_lt.mp hc) ((p.map (Int.cast : ℤ → ZMod r)).nonneg c)
      rw [h0, zero_mul]
      symm
      rw [show (fun z : ℤ => if (z : ZMod r) = c then p.pmf z * irwinHallPDF 1 (y - (z : ℝ) / (r : ℝ)) else 0) = fun _ => 0 from
        funext fun z => by
          by_cases hzc : (z : ZMod r) = c
          · rw [if_pos hzc]
            have hpz0 : p.pmf z = 0 := by
              have hle : p.pmf z ≤ (p.map (Int.cast : ℤ → ZMod r)).pmf c := by
                rw [map_intCast_pmf_eq_sum p S hS]
                by_cases hzS : z ∈ S
                · have := Finset.single_le_sum (f := fun w : ℤ => if (w : ZMod r) = c then p.pmf w else 0)
                    (fun w _ => by split_ifs; exact p.nonneg w; exact le_refl 0) hzS
                  simpa [hzc] using this
                · rw [hS z hzS]; exact Finset.sum_nonneg fun w _ => by split_ifs; exact p.nonneg w; exact le_refl 0
              exact le_antisymm (h0 ▸ hle) (p.nonneg z)
            rw [hpz0, zero_mul]
          · rw [if_neg hzc], tsum_zero]
  | succ m hm ih_pdf =>
    intro y c
    have hV_succ : V.convPow (m + 1) = (V.convPow m).conv V := by cases m with | zero => omega | succ m' => rfl
    rcases convPow_finSupp_of_finSupp p S hS m with ⟨Tm, hTm⟩
    rw [hV_succ, HybridLaw.jointPdf_conv]
    have hterm : ∀ c₁ : ZMod r, (V.convPow m).disc.pmf c₁ * V.disc.pmf (c - c₁) *
        (convDensity ((V.convPow m).cond c₁) (V.cond (c - c₁))).pdf (fun _ => y) =
        ∫ x : ℝ, (V.convPow m).jointPdf x c₁ * V.jointPdf (y - x) (c - c₁) := fun c₁ => by
      rw [convDensity_pdf_eq, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      unfold HybridLaw.jointPdf; ring
    simp_rw [hterm]
    have hV1_pdf : ∀ (u : ℝ) (c₂ : ZMod r), V.jointPdf u c₂ =
        ∑ b ∈ S, if (b : ZMod r) = c₂ then p.pmf b * irwinHallPDF 1 (u - (b : ℝ) / (r : ℝ)) else 0 := fun u c₂ => by
      unfold HybridLaw.jointPdf V cellHybridLaw; dsimp only
      split_ifs with hc₂
      · rw [mul_div_cancel₀ _ hc₂.ne']
      · have h0 : (p.map (Int.cast : ℤ → ZMod r)).pmf c₂ = 0 :=
          le_antisymm (not_lt.mp hc₂) ((p.map (Int.cast : ℤ → ZMod r)).nonneg c₂)
        rw [h0, zero_mul]; symm
        refine Finset.sum_eq_zero fun b hb => ?_
        by_cases hbc : (b : ZMod r) = c₂
        · rw [if_pos hbc]
          have hpb0 : p.pmf b = 0 := by
            have hle : p.pmf b ≤ (p.map (Int.cast : ℤ → ZMod r)).pmf c₂ := by
              rw [map_intCast_pmf_eq_sum p S hS]
              have := Finset.single_le_sum (f := fun w : ℤ => if (w : ZMod r) = c₂ then p.pmf w else 0)
                (fun w _ => by split_ifs; exact p.nonneg w; exact le_refl 0) hb
              simpa [hbc] using this
            exact le_antisymm (h0 ▸ hle) (p.nonneg b)
          rw [hpb0, zero_mul]
        · rw [if_neg hbc]
    have hVm_pdf : ∀ (x : ℝ) (c₁ : ZMod r), (V.convPow m).jointPdf x c₁ =
        ∑ a ∈ Tm, if (a : ZMod r) = c₁ then (p.convPow m).pmf a * irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) else 0 := fun x c₁ => by
      rw [ih_pdf x c₁, tsum_eq_sum (s := Tm) fun a ha => by split_ifs <;> simp [hTm a ha]]
    have hpair_int : ∀ (a b : ℤ),
        Integrable (fun x : ℝ => irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) *
          irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ))) volume := fun a b => by
      have hm_f : Measurable (fun x : ℝ => irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) *
          irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ))) :=
        ((irwinHallPDF_measurable m).comp (measurable_id.sub measurable_const)).mul
          ((irwinHallPDF_measurable 1).comp ((measurable_const.sub measurable_id).sub measurable_const))
      refine ((irwinHallPDF_integrable m).comp_sub_right ((a : ℝ) / (r : ℝ))).mono' hm_f.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (irwinHallPDF_nonneg m _) (irwinHallPDF_nonneg 1 _))]
      calc irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) * irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ))
          ≤ irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (irwinHallPDF_le_one 1 _) (irwinHallPDF_nonneg m _)
        _ = irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) := mul_one _
    have hpair_eval : ∀ (a b : ℤ),
        ∫ x : ℝ, irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) * irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ)) =
          irwinHallPDF (m + 1) (y - ((a + b : ℤ) : ℝ) / (r : ℝ)) := fun a b => by
      have hchg := MeasureTheory.integral_sub_left_eq_self
        (fun t : ℝ => irwinHallPDF m ((y - ((a + b : ℤ) : ℝ) / (r : ℝ)) - t) * irwinHallPDF 1 t)
        volume (y - (b : ℝ) / (r : ℝ))
      have hrew : (fun x : ℝ => irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) * irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ))) =
          fun x => irwinHallPDF m ((y - ((a + b : ℤ) : ℝ) / (r : ℝ)) - ((y - (b : ℝ) / (r : ℝ)) - x)) *
            irwinHallPDF 1 ((y - (b : ℝ) / (r : ℝ)) - x) := by
        funext x; congr 1
        · congr 1; push_cast; ring
        · congr 1; ring
      rw [hrew, hchg, irwinHallPDF_conv_one m hm]
    have hstep_c : ∀ c₁ : ZMod r,
        (∫ x : ℝ, (V.convPow m).jointPdf x c₁ * V.jointPdf (y - x) (c - c₁)) =
        ∑ a ∈ Tm, ∑ b ∈ S,
          if (a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁ then
            ((p.convPow m).pmf a * p.pmf b) * irwinHallPDF (m + 1) (y - ((a + b : ℤ) : ℝ) / (r : ℝ))
          else 0 := fun c₁ => by
      have hexp : (fun x : ℝ => (V.convPow m).jointPdf x c₁ * V.jointPdf (y - x) (c - c₁)) =
          fun x => ∑ a ∈ Tm, ∑ b ∈ S,
            if (a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁ then
              ((p.convPow m).pmf a * p.pmf b) * (irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) * irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ)))
            else 0 := by
        funext x; rw [hVm_pdf x c₁, hV1_pdf (y - x) (c - c₁), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases ha : (a : ZMod r) = c₁ <;> by_cases hb : (b : ZMod r) = c - c₁
        · rw [if_pos ha, if_pos hb, if_pos ⟨ha, hb⟩]; ring
        · rw [if_pos ha, if_neg hb, if_neg (show ¬((a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁) from fun h => hb h.2), mul_zero]
        · rw [if_neg ha, if_neg (show ¬((a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁) from fun h => ha h.1), zero_mul]
        · rw [if_neg ha, if_neg (show ¬((a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁) from fun h => ha h.1), zero_mul]
      have hint_ab : ∀ a ∈ Tm, ∀ b ∈ S, Integrable (fun x : ℝ =>
          if (a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁ then
            ((p.convPow m).pmf a * p.pmf b) * (irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) * irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ)))
          else 0) volume := fun a _ b _ => by
        by_cases hcond : (a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁
        · have h1 : (fun x : ℝ => if (a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁ then
              ((p.convPow m).pmf a * p.pmf b) * (irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) * irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ)))
            else 0) = fun x => ((p.convPow m).pmf a * p.pmf b) * (irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) * irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ))) :=
            funext fun _ => if_pos hcond
          rw [h1]; exact (hpair_int a b).const_mul _
        · have h1 : (fun x : ℝ => if (a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁ then
              ((p.convPow m).pmf a * p.pmf b) * (irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) * irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ)))
            else 0) = fun _ => 0 := funext fun _ => if_neg hcond
          rw [h1]; exact integrable_zero ℝ ℝ volume
      rw [hexp, (integrable_and_integral_finset_sum Tm _ fun a ha => (integrable_and_integral_finset_sum S _ fun b hb => hint_ab a ha b hb).1).2]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(integrable_and_integral_finset_sum S _ fun b hb => hint_ab a ha b hb).2]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hcond : (a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁
      · rw [if_pos hcond]
        have h1 : (fun x : ℝ => if (a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁ then
            ((p.convPow m).pmf a * p.pmf b) * (irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) * irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ)))
          else 0) = fun x => ((p.convPow m).pmf a * p.pmf b) * (irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) * irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ))) :=
          funext fun _ => if_pos hcond
        rw [h1, integral_const_mul, hpair_eval a b]
      · rw [if_neg hcond]
        have h1 : (fun x : ℝ => if (a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁ then
            ((p.convPow m).pmf a * p.pmf b) * (irwinHallPDF m (x - (a : ℝ) / (r : ℝ)) * irwinHallPDF 1 (y - x - (b : ℝ) / (r : ℝ)))
          else 0) = fun _ => 0 := funext fun _ => if_neg hcond
        rw [h1, integral_zero]
    simp_rw [hstep_c]
    rw [Finset.sum_comm]
    have hcollapse : ∀ a ∈ Tm, ∑ c₁ : ZMod r, ∑ b ∈ S,
        (if (a : ZMod r) = c₁ ∧ (b : ZMod r) = c - c₁ then
          ((p.convPow m).pmf a * p.pmf b) * irwinHallPDF (m + 1) (y - ((a + b : ℤ) : ℝ) / (r : ℝ))
        else 0) =
        ∑ b ∈ S, if ((a + b : ℤ) : ZMod r) = c then
          ((p.convPow m).pmf a * p.pmf b) * irwinHallPDF (m + 1) (y - ((a + b : ℤ) : ℝ) / (r : ℝ))
        else 0 := fun a _ => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (a : ZMod r)]
      · by_cases hab : ((a + b : ℤ) : ZMod r) = c
        · have hb : (b : ZMod r) = c - (a : ZMod r) := by push_cast at hab; exact eq_sub_of_add_eq' hab
          rw [if_pos ⟨rfl, hb⟩, if_pos hab]
        · have hb : (b : ZMod r) ≠ c - (a : ZMod r) := fun h => hab (by push_cast; rw [h]; ring)
          rw [if_neg (fun h => hb h.2), if_neg hab]
      · intro c₁ _ hc₁; rw [if_neg (fun h => hc₁ h.1.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl hcollapse]
    symm
    rcases convPow_finSupp_of_finSupp p S hS (m + 1) with ⟨Tm1, hTm1⟩
    let Ttot := Tm1 ∪ Tm.biUnion fun a => S.image fun b => a + b
    rw [tsum_eq_sum (s := Ttot) fun z hz => by
      split_ifs
      · rw [hTm1 z (fun h => hz (Finset.mem_union_left _ h)), zero_mul]
      · rfl]
    have hconv_eq : ∀ z ∈ Ttot,
        (if (z : ZMod r) = c then (p.convPow (m + 1)).pmf z * irwinHallPDF (m + 1) (y - (z : ℝ) / (r : ℝ)) else 0) =
        ∑ a ∈ Tm, ∑ b ∈ S, if a + b = z ∧ ((a + b : ℤ) : ZMod r) = c then
          ((p.convPow m).pmf a * p.pmf b) * irwinHallPDF (m + 1) (y - ((a + b : ℤ) : ℝ) / (r : ℝ)) else 0 := fun z _ => by
      rw [GroupPMF.convPow, GroupPMF.conv_pmf_eq, tsum_eq_sum (s := Tm) fun a ha => by rw [hTm a ha, zero_mul]]
      by_cases hzc : (z : ZMod r) = c
      · rw [if_pos hzc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hza : z - a ∈ S
        · rw [Finset.sum_eq_single (z - a)]
          · have h1 : a + (z - a) = z := by ring
            have h2 : ((a + (z - a) : ℤ) : ZMod r) = c := by rw [h1]; exact hzc
            rw [if_pos ⟨h1, h2⟩, h1]
          · intro b _ hb; rw [if_neg (fun h => hb (by linarith [h.1]))]
          · intro h; exact absurd hza h
        · rw [hS (z - a) hza, mul_zero, zero_mul]
          symm; exact Finset.sum_eq_zero fun b hb => if_neg (fun h => hza (by convert hb using 1; linarith [h.1]))
      · rw [if_neg hzc]; symm
        exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
          if_neg (fun h => hzc (by rw [← h.1]; exact h.2))
    rw [Finset.sum_congr rfl hconv_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.sum_eq_single (a + b)]
    · by_cases hab : ((a + b : ℤ) : ZMod r) = c
      · rw [if_pos ⟨rfl, hab⟩, if_pos hab]
      · rw [if_neg (fun h => hab h.2), if_neg hab]
    · intro z _ hz; rw [if_neg (fun h => hz h.1.symm)]
    · intro h; exfalso; apply h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩)

/-- Every convolution power of `cellHybridLaw p S hS r hr` is regular (`HasFiniteSecondMoment` and
    `HasFiniteDiffEntropy` on every active label). -/
private lemma cellHybridLaw_convPow_isRegular (p : GroupPMF ℤ) (S : Finset ℤ)
    (hS : ∀ z : ℤ, z ∉ S → p.pmf z = 0) (r : ℕ) (hr : 1 ≤ r) :
    letI : NeZero r := ⟨by omega⟩
    ∀ k : ℕ, 1 ≤ k → ((cellHybridLaw p S hS r hr).convPow k).IsRegular := by
  letI : NeZero r := ⟨by omega⟩
  intro k hk c hc
  let V := cellHybridLaw p S hS r hr
  have hform := cellHybridLaw_convPow_formula p S hS r hr k hk
  rcases convPow_finSupp_of_finSupp p S hS k with ⟨Tk, hTk⟩
  -- For active `c`, `((V.convPow k).cond c).pdf (fun _ => y) = (V.convPow k).jointPdf y c / (V.convPow k).disc.pmf c`,
  -- which is bounded by `1 / π_c` and supported on a bounded interval `[-M, M]`!
  let π := (V.convPow k).disc.pmf c
  have hπ_pos : 0 < π := hc
  have hpdf_eq : ∀ y : ℝ, ((V.convPow k).cond c).pdf (fun _ => y) =
      (∑ z ∈ Tk, if (z : ZMod r) = c then (p.convPow k).pmf z * irwinHallPDF k (y - (z : ℝ) / (r : ℝ)) else 0) / π := fun y => by
    have hjp : (V.convPow k).jointPdf y c = π * ((V.convPow k).cond c).pdf (fun _ => y) := rfl
    rw [hform.2 y c, tsum_eq_sum (s := Tk) fun z hz => by split_ifs <;> simp [hTk z hz]] at hjp
    exact (eq_div_iff hπ_pos.ne').mpr (by linarith)
  -- Pick `M : ℝ` such that `∀ z ∈ Tk, |z| / r + k ≤ M`:
  let M : ℝ := (∑ z ∈ Tk, |(z : ℝ)|) / (r : ℝ) + (k : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hsupp : ∀ y : ℝ, y ∉ Set.Icc (-M) M → ((V.convPow k).cond c).pdf (fun _ => y) = 0 := fun y hy => by
    rw [hpdf_eq y]
    refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun z hz => ?_))
    split_ifs
    · have hz_le : |(z : ℝ)| / (r : ℝ) ≤ (∑ w ∈ Tk, |(w : ℝ)|) / (r : ℝ) :=
        div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun w : ℤ => |(w : ℝ)|) (fun _ _ => abs_nonneg _) hz) (Nat.cast_nonneg r)
      have hz_abs : -(M - (k : ℝ) - 1) ≤ (z : ℝ) / (r : ℝ) ∧ (z : ℝ) / (r : ℝ) ≤ M - (k : ℝ) - 1 := by
        have h1 : |(z : ℝ) / (r : ℝ)| ≤ M - (k : ℝ) - 1 := by
          rw [abs_div, Nat.abs_cast]; dsimp only [M]; linarith
        exact abs_le.mp h1
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with hlt | hgt
      · rw [irwinHallPDF_eq_zero_of_lt_zero k (by linarith), mul_zero]
      · rw [irwinHallPDF_eq_zero_of_ge k (by linarith), mul_zero]
    · rfl
  have hle_bd : ∀ y : ℝ, ((V.convPow k).cond c).pdf (fun _ => y) ≤ 1 / π := fun y => by
    rw [hpdf_eq y]
    refine div_le_div_of_nonneg_right ?_ hπ_pos.le
    calc ∑ z ∈ Tk, (if (z : ZMod r) = c then (p.convPow k).pmf z * irwinHallPDF k (y - (z : ℝ) / (r : ℝ)) else 0)
        ≤ ∑ z ∈ Tk, (p.convPow k).pmf z := Finset.sum_le_sum fun z _ => by
          split_ifs
          · exact mul_le_of_le_one_right ((p.convPow k).nonneg z) (irwinHallPDF_le_one k _)
          · exact (p.convPow k).nonneg z
      _ ≤ 1 := by
          rw [← (p.convPow k).tsum_one]
          exact (p.convPow k).summable.sum_le_tsum Tk (fun z _ => (p.convPow k).nonneg z)
  have hmeas_f : Measurable (fun y : ℝ => ((V.convPow k).cond c).pdf (fun _ => y)) := by
    have hrew : (fun y : ℝ => ((V.convPow k).cond c).pdf (fun _ => y)) = fun y =>
        (∑ z ∈ Tk, if (z : ZMod r) = c then (p.convPow k).pmf z * irwinHallPDF k (y - (z : ℝ) / (r : ℝ)) else 0) / π :=
      funext hpdf_eq
    rw [hrew]
    refine (Finset.measurable_sum Tk fun z _ => ?_).div_const π
    split_ifs
    · exact measurable_const.mul ((irwinHallPDF_measurable k).comp (measurable_id.sub measurable_const))
    · exact measurable_const
  constructor
  · -- `HasFiniteSecondMoment`:
    unfold HasFiniteSecondMoment
    have h1 : Integrable (fun y : ℝ => y ^ 2 * ((V.convPow k).cond c).pdf (fun _ => y)) volume := by
      have hm : Measurable (fun y : ℝ => y ^ 2 * ((V.convPow k).cond c).pdf (fun _ => y)) :=
        (continuous_pow 2).measurable.mul hmeas_f
      have hbd : ∀ y : ℝ, ‖y ^ 2 * ((V.convPow k).cond c).pdf (fun _ => y)‖ ≤
          (Set.Icc (-M) M).indicator (fun _ => M ^ 2 * (1 / π)) y := fun y => by
        by_cases hy : y ∈ Set.Icc (-M) M
        · rw [Set.indicator_of_mem hy, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (sq_nonneg y) (((V.convPow k).cond c).nonneg _))]
          exact mul_le_mul (by nlinarith [hy.1, hy.2]) (hle_bd y) (((V.convPow k).cond c).nonneg _) (sq_nonneg M)
        · rw [Set.indicator_of_notMem hy, hsupp y hy, mul_zero, norm_zero]
      exact ((integrableOn_const (μ := volume) (C := M ^ 2 * (1 / π)) (s := Set.Icc (-M) M)
        (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
        hm.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
    have hcomp := (integrable_fin1_iff (fun t : ℝ => t ^ 2 * ((V.convPow k).cond c).pdf (fun _ => t))).mpr h1
    refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hx : (fun _ : Fin 1 => x 0) = x := by funext i; fin_cases i; rfl
    rw [Fin.sum_univ_one, hx]
  · -- `HasFiniteDiffEntropy`:
    unfold HasFiniteDiffEntropy
    have h1 : Integrable (fun y : ℝ => if ((V.convPow k).cond c).pdf (fun _ => y) ≤ 0 then 0
        else -((V.convPow k).cond c).pdf (fun _ => y) * Real.log (((V.convPow k).cond c).pdf (fun _ => y))) volume := by
      have hm : Measurable (fun y : ℝ => if ((V.convPow k).cond c).pdf (fun _ => y) ≤ 0 then 0
          else -((V.convPow k).cond c).pdf (fun _ => y) * Real.log (((V.convPow k).cond c).pdf (fun _ => y))) :=
        Measurable.ite (hmeas_f measurableSet_Iic) measurable_const (hmeas_f.neg.mul (Real.measurable_log.comp hmeas_f))
      let C : ℝ := 1 + (1 / π) * |Real.log (1 / π)|
      have hbd : ∀ y : ℝ, ‖if ((V.convPow k).cond c).pdf (fun _ => y) ≤ 0 then 0
          else -((V.convPow k).cond c).pdf (fun _ => y) * Real.log (((V.convPow k).cond c).pdf (fun _ => y))‖ ≤
          (Set.Icc (-M) M).indicator (fun _ => C) y := fun y => by
        by_cases hy : y ∈ Set.Icc (-M) M
        · rw [Set.indicator_of_mem hy]
          let v := ((V.convPow k).cond c).pdf (fun _ => y)
          change ‖if v ≤ 0 then 0 else -v * Real.log v‖ ≤ C
          by_cases hv : v ≤ 0
          · rw [if_pos hv, norm_zero]; dsimp only [C]; positivity
          · rw [if_neg hv, Real.norm_eq_abs, neg_mul, abs_neg]
            have hv_pos : 0 < v := lt_of_not_ge hv
            have hv_le : v ≤ 1 / π := hle_bd y
            by_cases hv1 : v ≤ 1
            · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hv_pos.le (Real.log_nonpos hv_pos.le hv1))]
              have hle1 : -(v * Real.log v) ≤ 1 := by
                have := entTerm_le_one' hv_pos.le hv1; unfold entTerm at this; rw [if_neg hv] at this; linarith
              dsimp only [C]; linarith [mul_nonneg (div_nonneg zero_le_one hπ_pos.le) (abs_nonneg (Real.log (1 / π)))]
            · have hv_gt1 : 1 < v := lt_of_not_ge hv1
              rw [abs_of_nonneg (mul_nonneg hv_pos.le (Real.log_nonneg hv_gt1.le))]
              have hlog_le : Real.log v ≤ |Real.log (1 / π)| :=
                le_trans (Real.log_le_log hv_pos hv_le) (le_abs_self _)
              have hmul : v * Real.log v ≤ (1 / π) * |Real.log (1 / π)| :=
                mul_le_mul hv_le hlog_le (Real.log_nonneg hv_gt1.le) (div_nonneg zero_le_one hπ_pos.le)
              dsimp only [C]; linarith
        · rw [Set.indicator_of_notMem hy, hsupp y hy, if_pos (le_refl 0), norm_zero]
      exact ((integrableOn_const (μ := volume) (C := C) (s := Set.Icc (-M) M)
        (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).mono'
        hm.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
    have hcomp := (integrable_fin1_iff (fun t : ℝ => if ((V.convPow k).cond c).pdf (fun _ => t) ≤ 0 then 0
        else -((V.convPow k).cond c).pdf (fun _ => t) * Real.log (((V.convPow k).cond c).pdf (fun _ => t)))).mpr h1
    refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hx : (fun _ : Fin 1 => x 0) = x := by funext i; fin_cases i; rfl
    rw [hx]

private lemma setIntegral_finset_biUnion' {ι : Type*} [DecidableEq ι] (I : Finset ι) (s : ι → Set ℝ)
    (hs : ∀ i ∈ I, MeasurableSet (s i))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (s i) (s j))
    (f : ℝ → ℝ) (hf : ∀ i ∈ I, IntegrableOn f (s i) volume) :
    ∫ y in ⋃ i ∈ I, s i, f y = ∑ i ∈ I, ∫ y in s i, f y := by
  induction I using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have hun : (⋃ i ∈ insert a t, s i) = s a ∪ ⋃ i ∈ t, s i := by
      ext y; simp [Finset.mem_insert]
    have hdj : Disjoint (s a) (⋃ i ∈ t, s i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi => hdisj a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hm_t : MeasurableSet (⋃ i ∈ t, s i) :=
      Finset.measurableSet_biUnion t fun i hi => hs i (Finset.mem_insert_of_mem hi)
    have hint_t : IntegrableOn f (⋃ i ∈ t, s i) volume :=
      integrableOn_finset_iUnion.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hun, setIntegral_union hdj hm_t (hf a (Finset.mem_insert_self a t)) hint_t,
        Finset.sum_insert ha, ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
          (fun i hi j hj => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
          (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

set_option maxHeartbeats 600000 in
/-- **Cell-hybrid entropy identity**:
    For finitely supported `p : GroupPMF ℤ`, `r ≥ 1`, and `k ≥ 1`, the cell-hybrid law `V` satisfies:
    1. `(V.convPow k).discEntropy = ((p.convPow k).map (Int.cast : ℤ → ZMod r)).entropy`,
    2. `(V.convPow k).mixedEntropy = (p.convPow k).entropy + carryJitterOverhead k hk r (p.convPow k)`. -/
theorem cell_identity (p : GroupPMF ℤ) (S : Finset ℤ) (hS : ∀ z : ℤ, z ∉ S → p.pmf z = 0)
    (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    letI : NeZero r := ⟨by omega⟩
    let V := cellHybridLaw p S hS r hr
    (V.convPow k).discEntropy = ((p.convPow k).map (Int.cast : ℤ → ZMod r)).entropy ∧
    (V.convPow k).mixedEntropy = (p.convPow k).entropy + carryJitterOverhead k hk r (p.convPow k) := by
  letI : NeZero r := ⟨by omega⟩
  intro V
  have hform := cellHybridLaw_convPow_formula p S hS r hr k hk
  have hReg := cellHybridLaw_convPow_isRegular p S hS r hr k hk
  constructor
  · unfold HybridLaw.discEntropy GroupPMF.entropy
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun c _ => by rw [hform.1 c]
  · -- Mixed entropy identity via `hybridLaw_mixedEntropy_eq_sum_integral_jointPdf` + unit-interval decomposition!
    rw [hybridLaw_mixedEntropy_eq_sum_integral_jointPdf (V.convPow k) hReg]
    let W := p.convPow k
    rcases convPow_finSupp_of_finSupp p S hS k with ⟨Tk, hTk⟩
    -- Choose `M : ℕ` large enough that `∀ z ∈ Tk, |z| ≤ r * M`:
    let M : ℕ := (∑ z ∈ Tk, z.natAbs) + k + 2
    let I_M : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
    -- For each `c : ZMod r`, translate `y ↦ y + c.val / r`, decompose into `[m, m+1)` for `m ∈ I_M`:
    have hcell_c : ∀ c : ZMod r,
        (∫ y : ℝ, entTerm ((V.convPow k).jointPdf y c)) =
        ∫ f in Set.Ioo (0 : ℝ) 1,
          if hf : 0 < f ∧ f < 1 then
            ∑ m ∈ I_M, entTerm ((channelPushforward (carryCondDist k hk f hf.1 hf.2)
              (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))).pmf ((r : ℤ) * m + (c.val : ℤ)))
          else 0 := by
      intro c
      rw [← MeasureTheory.integral_add_right_eq_self (fun y => entTerm ((V.convPow k).jointPdf y c)) ((c.val : ℝ) / (r : ℝ))]
      -- Key pointwise identity for `m ∈ ℤ`, `f ∈ (0, 1)`:
      have hpt_mf : ∀ (m : ℤ) (f : ℝ) (hf0 : 0 < f) (hf1 : f < 1),
          (V.convPow k).jointPdf ((m : ℝ) + f + (c.val : ℝ) / (r : ℝ)) c =
            (channelPushforward (carryCondDist k hk f hf0 hf1)
              (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))).pmf ((r : ℤ) * m + (c.val : ℤ)) := by
        intro m f hf0 hf1
        rw [hform.2]
        unfold channelPushforward carryCondDist shiftPMF; dsimp only
        -- On LHS, `z` contributes iff `(z : ZMod r) = c` AND `0 ≤ m + f + (c.val - z)/r < k`.
        -- Writing `z = r * m + c.val - r * j`, `(m + f + (c.val - z)/r) = j + f`!
        let zOf : Fin k → ℤ := fun j => (r : ℤ) * m + (c.val : ℤ) - (r : ℤ) * (j : ℤ)
        have hzOf_inj : Function.Injective zOf := fun j₁ j₂ h => by
          have hr_ne : (r : ℤ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          have h1 : (r : ℤ) * (j₁ : ℤ) = (r : ℤ) * (j₂ : ℤ) := by dsimp only [zOf] at h; linarith
          have h2 : (j₁ : ℤ) = (j₂ : ℤ) := mul_left_cancel₀ hr_ne h1
          exact Fin.ext (by exact_mod_cast h2)
        have hsupp_z : ∀ z : ℤ, z ∉ Finset.univ.image zOf →
            (if (z : ZMod r) = c then W.pmf z * irwinHallPDF k ((m : ℝ) + f + (c.val : ℝ) / (r : ℝ) - (z : ℝ) / (r : ℝ)) else 0) = 0 := by
          intro z hz
          by_cases hzc : (z : ZMod r) = c
          · rw [if_pos hzc]
            -- Since `(z : ZMod r) = c = (c.val : ZMod r)`, `r ∣ (z - c.val)` in `ℤ`, so `z = r * q + c.val`!
            have hdvd : (r : ℤ) ∣ (z - (c.val : ℤ)) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; rw [hzc, ZMod.natCast_zmod_val, sub_self]
            rcases hdvd with ⟨q, hq⟩
            have hz_eq : z = (r : ℤ) * q + (c.val : ℤ) := by linarith
            have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
            have harg : (m : ℝ) + f + (c.val : ℝ) / (r : ℝ) - (z : ℝ) / (r : ℝ) = ((m - q : ℤ) : ℝ) + f := by
              rw [hz_eq]; push_cast; field_simp [hr_ne]; ring
            rw [harg]
            by_cases hmq0 : m - q < 0
            · have hlt : ((m - q : ℤ) : ℝ) + f < 0 := by
                have : ((m - q : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : m - q ≤ -1)
                linarith
              rw [irwinHallPDF_eq_zero_of_lt_zero k hlt, mul_zero]
            · by_cases hmqk : (k : ℤ) ≤ m - q
              · have hge : (k : ℝ) ≤ ((m - q : ℤ) : ℝ) + f := by
                  have : (k : ℝ) ≤ ((m - q : ℤ) : ℝ) := by exact_mod_cast hmqk
                  linarith
                rw [irwinHallPDF_eq_zero_of_ge k hge, mul_zero]
              · exfalso; apply hz
                rw [Finset.mem_image]
                refine ⟨⟨(m - q).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
                dsimp only [zOf]
                have hnat : ((m - q).toNat : ℤ) = m - q := Int.toNat_of_nonneg (by omega)
                rw [hnat]; linarith
          · rw [if_neg hzc]
        rw [tsum_eq_sum (s := Finset.univ.image zOf) hsupp_z, Finset.sum_image (fun _ _ _ _ h => hzOf_inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hzc : ((zOf j : ℤ) : ZMod r) = c := by
          dsimp only [zOf]; push_cast
          simp [ZMod.natCast_self, ZMod.natCast_zmod_val]
        rw [if_pos hzc]
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        have harg : (m : ℝ) + f + (c.val : ℝ) / (r : ℝ) - (zOf j : ℝ) / (r : ℝ) = (j.1 : ℝ) + f := by
          dsimp only [zOf]; push_cast; field_simp [hr_ne]; ring
        rw [harg, mul_comm]
      -- Support of `y ↦ entTerm ((V.convPow k).jointPdf (y + c.val / r) c)` lies in `[-M, M + 1]`:
      have hsupp_y : ∀ y : ℝ, y ∉ Set.Ico (-(M : ℝ)) ((M : ℝ) + 1) →
          entTerm ((V.convPow k).jointPdf (y + (c.val : ℝ) / (r : ℝ)) c) = 0 := fun y hy => by
        have hjp0 : (V.convPow k).jointPdf (y + (c.val : ℝ) / (r : ℝ)) c = 0 := by
          rw [hform.2, tsum_eq_sum (s := Tk) fun z hz => by split_ifs <;> simp [hTk z hz]]
          refine Finset.sum_eq_zero fun z hz => ?_
          split_ifs
          · have hz_le : |(z : ℝ)| ≤ (∑ w ∈ Tk, (w.natAbs : ℝ)) := by
              have h1 : |(z : ℝ)| = (z.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
              rw [h1]
              exact Finset.single_le_sum (f := fun w : ℤ => (w.natAbs : ℝ)) (fun _ _ => Nat.cast_nonneg _) hz
            have hcr : (0 : ℝ) ≤ (c.val : ℝ) / (r : ℝ) ∧ (c.val : ℝ) / (r : ℝ) < 1 := by
              refine ⟨by positivity, ?_⟩
              have hc_lt : c.val < r := ZMod.val_lt c
              have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
              exact (div_lt_one hr_pos).mpr (by exact_mod_cast hc_lt)
            have hzr_abs : |(z : ℝ) / (r : ℝ)| ≤ (∑ w ∈ Tk, (w.natAbs : ℝ)) := by
              rw [abs_div, Nat.abs_cast]
              have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
              exact le_trans (div_le_self (abs_nonneg _) hr1) hz_le
            have hzr := abs_le.mp hzr_abs
            have hM_cast : (M : ℝ) = (∑ w ∈ Tk, (w.natAbs : ℝ)) + (k : ℝ) + 2 := by
              dsimp only [M]; push_cast; rfl
            rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hy
            rcases hy with hlt | hgt
            · rw [irwinHallPDF_eq_zero_of_lt_zero k (by linarith), mul_zero]
            · rw [irwinHallPDF_eq_zero_of_ge k (by linarith), mul_zero]
          · rfl
        rw [hjp0]; simp [entTerm]
      -- Integrability of `y ↦ entTerm ((V.convPow k).jointPdf (y + c.val / r) c)`:
      have hint_y : Integrable (fun y : ℝ => entTerm ((V.convPow k).jointPdf (y + (c.val : ℝ) / (r : ℝ)) c)) volume := by
        have hm_jp : Measurable (fun y : ℝ => (V.convPow k).jointPdf (y + (c.val : ℝ) / (r : ℝ)) c) := by
          have hrew : (fun y : ℝ => (V.convPow k).jointPdf (y + (c.val : ℝ) / (r : ℝ)) c) = fun y =>
              ∑ z ∈ Tk, if (z : ZMod r) = c then W.pmf z * irwinHallPDF k (y + (c.val : ℝ) / (r : ℝ) - (z : ℝ) / (r : ℝ)) else 0 := by
            funext y; rw [hform.2, tsum_eq_sum (s := Tk) fun z hz => by split_ifs <;> simp [hTk z hz]]
          rw [hrew]
          refine Finset.measurable_sum Tk fun z _ => ?_
          split_ifs
          · exact measurable_const.mul ((irwinHallPDF_measurable k).comp ((measurable_id.add measurable_const).sub measurable_const))
          · exact measurable_const
        have hle1 : ∀ y : ℝ, (V.convPow k).jointPdf (y + (c.val : ℝ) / (r : ℝ)) c ≤ 1 := fun y => by
          rw [hform.2, tsum_eq_sum (s := Tk) fun z hz => by split_ifs <;> simp [hTk z hz]]
          calc ∑ z ∈ Tk, (if (z : ZMod r) = c then W.pmf z * irwinHallPDF k _ else 0)
              ≤ ∑ z ∈ Tk, W.pmf z := Finset.sum_le_sum fun z _ => by
                split_ifs
                · exact mul_le_of_le_one_right (W.nonneg z) (irwinHallPDF_le_one k _)
                · exact W.nonneg z
            _ ≤ 1 := by rw [← W.tsum_one]; exact W.summable.sum_le_tsum Tk (fun z _ => W.nonneg z)
        have hnn : ∀ y : ℝ, 0 ≤ (V.convPow k).jointPdf (y + (c.val : ℝ) / (r : ℝ)) c := fun y =>
          mul_nonneg ((V.convPow k).disc.nonneg c) (((V.convPow k).cond c).nonneg _)
        have hbd : ∀ y : ℝ, ‖entTerm ((V.convPow k).jointPdf (y + (c.val : ℝ) / (r : ℝ)) c)‖ ≤
            (Set.Ico (-(M : ℝ)) ((M : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) y := fun y => by
          by_cases hy : y ∈ Set.Ico (-(M : ℝ)) ((M : ℝ) + 1)
          · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (entTerm_nonneg (hnn y) (hle1 y))]
            exact entTerm_le_one' (hnn y) (hle1 y)
          · rw [Set.indicator_of_notMem hy, hsupp_y y hy, norm_zero]
        exact ((integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ico (-(M : ℝ)) ((M : ℝ) + 1))
          (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico).mono'
          (continuous_entTerm'.measurable.comp hm_jp).aestronglyMeasurable (Filter.Eventually.of_forall hbd)
      -- Decompose `Ico (-M) (M + 1) = ⋃ m ∈ I_M, Ico (m : ℝ) ((m : ℝ) + 1)`:
      have hunion : Set.Ico (-(M : ℝ)) ((M : ℝ) + 1) = ⋃ m ∈ I_M, Set.Ico (m : ℝ) ((m : ℝ) + 1) := by
        ext y; simp only [Set.mem_Ico, Set.mem_iUnion, I_M, Finset.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⌊y⌋, ⟨?_, ?_⟩, Int.floor_le y, Int.lt_floor_add_one y⟩
          · exact Int.le_floor.mpr (by exact_mod_cast h1)
          · have hlt : ⌊y⌋ < (M : ℤ) + 1 := Int.floor_lt.mpr (by exact_mod_cast h2)
            omega
        · rintro ⟨m, ⟨hm1, hm2⟩, hy1, hy2⟩
          have hm1' : -(M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hm2' : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm2
          exact ⟨by linarith, by linarith⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_y, hunion,
          setIntegral_finset_biUnion' I_M (fun m => Set.Ico (m : ℝ) ((m : ℝ) + 1)) (fun _ _ => measurableSet_Ico)
            (fun m₁ _ m₂ _ hne => Set.disjoint_left.mpr fun y h1 h2 => by
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (by omega : m₁ + 1 ≤ m₂)
                linarith [h1.2, h2.1]
              · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast (by omega : m₂ + 1 ≤ m₁)
                linarith [h2.2, h1.1])
            _ (fun _ _ => hint_y.integrableOn)]
      have hterm_m : ∀ m ∈ I_M,
          (∫ y in Set.Ico (m : ℝ) ((m : ℝ) + 1), entTerm ((V.convPow k).jointPdf (y + (c.val : ℝ) / (r : ℝ)) c)) =
          ∫ f in Set.Ioo (0 : ℝ) 1,
            if hf : 0 < f ∧ f < 1 then
              entTerm ((channelPushforward (carryCondDist k hk f hf.1 hf.2)
                (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))).pmf ((r : ℤ) * m + (c.val : ℤ)))
            else 0 := fun m _ => by
        rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)]
        have hshift := intervalIntegral.integral_comp_add_left
          (fun y : ℝ => entTerm ((V.convPow k).jointPdf (y + (c.val : ℝ) / (r : ℝ)) c)) (m : ℝ) (a := (0 : ℝ)) (b := 1)
        simp only [add_zero] at hshift
        rw [← hshift, intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun f hf => ?_
        rw [dif_pos (Set.mem_Ioo.mp hf), hpt_mf m f hf.1 hf.2]
      rw [Finset.sum_congr rfl hterm_m]
      -- Swap `∑ m ∈ I_M` and `∫ f in Ioo 0 1`:
      have hint_m : ∀ m ∈ I_M, IntegrableOn (fun f : ℝ =>
          if hf : 0 < f ∧ f < 1 then
            entTerm ((channelPushforward (carryCondDist k hk f hf.1 hf.2)
              (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))).pmf ((r : ℤ) * m + (c.val : ℤ)))
          else 0) (Set.Ioo (0 : ℝ) 1) volume := fun m _ => by
        have hcomp : IntegrableOn (fun f : ℝ => entTerm ((V.convPow k).jointPdf ((m : ℝ) + f + (c.val : ℝ) / (r : ℝ)) c))
            (Set.Ioo (0 : ℝ) 1) volume := by
          have h1 : Integrable (fun f : ℝ => entTerm ((V.convPow k).jointPdf ((m : ℝ) + f + (c.val : ℝ) / (r : ℝ)) c)) volume := by
            have h := hint_y.comp_add_left (m : ℝ)
            refine h.congr (Filter.Eventually.of_forall fun f => ?_); rfl
          exact h1.integrableOn
        exact hcomp.congr_fun (fun f hf => by
          rw [dif_pos (Set.mem_Ioo.mp hf), ← hpt_mf m f hf.1 hf.2]) measurableSet_Ioo
      rw [← setIntegral_finset_sum' I_M hint_m]
      refine setIntegral_congr_fun measurableSet_Ioo fun f hf => ?_
      rw [dif_pos (Set.mem_Ioo.mp hf)]
      exact Finset.sum_congr rfl fun m _ => by rw [dif_pos (Set.mem_Ioo.mp hf)]
    rw [Finset.sum_congr rfl fun c _ => hcell_c c]
    -- Swap `∑ c : ZMod r` and `∫ f in Ioo 0 1`:
    have hint_c : ∀ c ∈ (Finset.univ : Finset (ZMod r)), IntegrableOn (fun f : ℝ =>
        if hf : 0 < f ∧ f < 1 then
          ∑ m ∈ I_M, entTerm ((channelPushforward (carryCondDist k hk f hf.1 hf.2)
            (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))).pmf ((r : ℤ) * m + (c.val : ℤ)))
        else 0) (Set.Ioo (0 : ℝ) 1) volume := fun c _ => by
      have hm_c : IntegrableOn (fun f : ℝ => ∑ m ∈ I_M,
          if hf : 0 < f ∧ f < 1 then
            entTerm ((channelPushforward (carryCondDist k hk f hf.1 hf.2)
              (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))).pmf ((r : ℤ) * m + (c.val : ℤ)))
          else 0) (Set.Ioo (0 : ℝ) 1) volume := by
        refine integrableOn_finset_sum' I_M fun m _ => ?_
        have hfn_int : IntegrableOn (fun f : ℝ =>
            entTerm (∑ j : Fin k, irwinHallPDF k ((j.1 : ℝ) + f) * W.pmf ((r : ℤ) * m + (c.val : ℤ) - (r : ℤ) * (j : ℤ))))
            (Set.Ioo (0 : ℝ) 1) volume := by
          have hm_fn : Measurable (fun f : ℝ =>
              entTerm (∑ j : Fin k, irwinHallPDF k ((j.1 : ℝ) + f) * W.pmf ((r : ℤ) * m + (c.val : ℤ) - (r : ℤ) * (j : ℤ)))) :=
            continuous_entTerm'.measurable.comp (Finset.measurable_sum Finset.univ fun j _ =>
              ((irwinHallPDF_measurable k).comp (measurable_const.add measurable_id)).mul measurable_const)
          refine (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono'
            hm_fn.aestronglyMeasurable (Filter.Eventually.of_forall fun f => ?_)
          have hnn : 0 ≤ ∑ j : Fin k, irwinHallPDF k ((j.1 : ℝ) + f) * W.pmf ((r : ℤ) * m + (c.val : ℤ) - (r : ℤ) * (j : ℤ)) :=
            Finset.sum_nonneg fun j _ => mul_nonneg (irwinHallPDF_nonneg k _) (W.nonneg _)
          have hle1 : ∑ j : Fin k, irwinHallPDF k ((j.1 : ℝ) + f) * W.pmf ((r : ℤ) * m + (c.val : ℤ) - (r : ℤ) * (j : ℤ)) ≤ 1 := by
            calc ∑ j : Fin k, irwinHallPDF k ((j.1 : ℝ) + f) * W.pmf ((r : ℤ) * m + (c.val : ℤ) - (r : ℤ) * (j : ℤ))
                ≤ ∑ j : Fin k, W.pmf ((r : ℤ) * m + (c.val : ℤ) - (r : ℤ) * (j : ℤ)) :=
                  Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (W.nonneg _) (irwinHallPDF_le_one k _)
              _ ≤ 1 := by
                  have hinj : Function.Injective (fun j : Fin k => (r : ℤ) * m + (c.val : ℤ) - (r : ℤ) * (j : ℤ)) := fun j₁ j₂ h => by
                    have hr_ne : (r : ℤ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
                    have h1 : (r : ℤ) * (j₁ : ℤ) = (r : ℤ) * (j₂ : ℤ) := by linarith
                    exact Fin.ext (by exact_mod_cast mul_left_cancel₀ hr_ne h1)
                  rw [← Finset.sum_image (f := W.pmf) (fun _ _ _ _ h => hinj h), ← W.tsum_one]
                  exact W.summable.sum_le_tsum _ (fun z _ => W.nonneg z)
          rw [Real.norm_eq_abs, abs_of_nonneg (entTerm_nonneg hnn hle1)]
          exact entTerm_le_one' hnn hle1
        exact hfn_int.congr_fun (fun f hf => by
          rw [dif_pos (Set.mem_Ioo.mp hf)]; rfl) measurableSet_Ioo
      exact hm_c.congr_fun (fun f hf => by
        dsimp only
        rw [dif_pos (Set.mem_Ioo.mp hf)]
        exact Finset.sum_congr rfl fun m _ => dif_pos (Set.mem_Ioo.mp hf)) measurableSet_Ioo
    rw [← setIntegral_finset_sum' Finset.univ hint_c]
    -- Inside `∫ f in Ioo 0 1`, `∑ c : ZMod r, ∑ m ∈ I_M, entTerm (Q_f (r*m + c.val)) = W.entropy + treeChannelMI ...`!
    have hinner : ∀ (f : ℝ) (hf : f ∈ Set.Ioo (0 : ℝ) 1),
        (∑ c : ZMod r, if hf' : 0 < f ∧ f < 1 then
            ∑ m ∈ I_M, entTerm ((channelPushforward (carryCondDist k hk f hf'.1 hf'.2)
              (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))).pmf ((r : ℤ) * m + (c.val : ℤ)))
          else 0) =
        W.entropy + treeChannelMI (carryCondDist k hk f hf.1 hf.2) (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ))) := by
      intro f hf
      have hQ_ent : (∑ c : ZMod r, ∑ m ∈ I_M, entTerm ((channelPushforward (carryCondDist k hk f hf.1 hf.2)
          (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))).pmf ((r : ℤ) * m + (c.val : ℤ)))) =
          (channelPushforward (carryCondDist k hk f hf.1 hf.2)
            (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))).entropy := by
        let Q := channelPushforward (carryCondDist k hk f hf.1 hf.2) (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))
        let e : ZMod r × ℤ → ℤ := fun p => (r : ℤ) * p.2 + (p.1.val : ℤ)
        have he_inj : Function.Injective e := fun ⟨c₁, m₁⟩ ⟨c₂, m₂⟩ h => by
          dsimp only [e] at h
          have hmod : c₁ = c₂ := by
            have h1 := congrArg (Int.cast : ℤ → ZMod r) h
            simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add,
              ZMod.natCast_zmod_val] at h1
            exact h1
          subst hmod
          have hr_ne : (r : ℤ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          have hm : m₁ = m₂ := mul_left_cancel₀ hr_ne (by linarith)
          subst hm; rfl
        have hsupp_Q : ∀ z : ℤ, z ∉ (Finset.univ ×ˢ I_M).image e → entTerm (Q.pmf z) = 0 := fun z hz => by
          have hQ0 : Q.pmf z = 0 := by
            unfold Q channelPushforward shiftPMF; dsimp only
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hzm : z - (r : ℤ) * (j : ℤ) ∈ Tk
            · exfalso; apply hz
              rw [Finset.mem_image]
              let c₀ : ZMod r := (z : ZMod r)
              let m₀ : ℤ := (z - (c₀.val : ℤ)) / (r : ℤ)
              have hdvd : (r : ℤ) ∣ (z - (c₀.val : ℤ)) := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [c₀, ZMod.natCast_zmod_val]
              have hz_eq : (r : ℤ) * m₀ + (c₀.val : ℤ) = z := by
                have := Int.mul_ediv_cancel' hdvd; dsimp only [m₀]; linarith
              have hm₀_mem : m₀ ∈ I_M := by
                simp only [I_M, Finset.mem_Icc]
                have hzn : (z - (r : ℤ) * (j : ℤ)).natAbs ≤ ∑ w ∈ Tk, w.natAbs :=
                  Finset.single_le_sum (f := fun w : ℤ => w.natAbs) (fun _ _ => Nat.zero_le _) hzm
                have hc_lt : (c₀.val : ℤ) < (r : ℤ) := by exact_mod_cast ZMod.val_lt c₀
                have hj_lt : (j : ℤ) < (k : ℤ) := by exact_mod_cast j.2
                have hr_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast (by omega : 0 < r)
                have habs_z : -(∑ w ∈ Tk, (w.natAbs : ℤ)) ≤ z - (r : ℤ) * (j : ℤ) ∧
                    z - (r : ℤ) * (j : ℤ) ≤ ∑ w ∈ Tk, (w.natAbs : ℤ) := by
                  have h1 : |z - (r : ℤ) * (j : ℤ)| ≤ ∑ w ∈ Tk, (w.natAbs : ℤ) := by
                    rw [Int.abs_eq_natAbs]; exact_mod_cast hzn
                  exact abs_le.mp h1
                have hM_eq : (M : ℤ) = (∑ w ∈ Tk, (w.natAbs : ℤ)) + (k : ℤ) + 2 := by
                  dsimp only [M]; push_cast; rfl
                constructor <;> nlinarith
              exact ⟨(c₀, m₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hm₀_mem⟩, hz_eq⟩
            · rw [hTk _ hzm, mul_zero]
          rw [hQ0]; simp [entTerm]
        unfold GroupPMF.entropy
        rw [tsum_eq_sum (s := (Finset.univ ×ˢ I_M).image e) hsupp_Q,
            Finset.sum_image (fun _ _ _ _ h => he_inj h), Finset.sum_product]
      rw [Finset.sum_congr rfl fun c _ => dif_pos (Set.mem_Ioo.mp hf), hQ_ent]
      have hmi := treeChannelMI_shiftPMF_eq_sub_entropy (carryCondDist k hk f hf.1 hf.2) r W ⟨Tk, hTk⟩
      linarith
    have hrew : (∫ f in Set.Ioo (0 : ℝ) 1, ∑ c : ZMod r, if hf : 0 < f ∧ f < 1 then
          ∑ m ∈ I_M, entTerm ((channelPushforward (carryCondDist k hk f hf.1 hf.2)
            (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))).pmf ((r : ℤ) * m + (c.val : ℤ)))
        else 0) =
        ∫ f in Set.Ioo (0 : ℝ) 1, (W.entropy +
          if hf : 0 < f ∧ f < 1 then
            treeChannelMI (carryCondDist k hk f hf.1 hf.2) (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))
          else 0) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun f hf => ?_
      rw [dif_pos (Set.mem_Ioo.mp hf)]
      exact hinner f hf
    rw [hrew]
    have hint_mi : IntegrableOn (fun f : ℝ => if hf : 0 < f ∧ f < 1 then
        treeChannelMI (carryCondDist k hk f hf.1 hf.2) (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))
      else 0) (Set.Ioo (0 : ℝ) 1) volume := by
      have hsum_int : IntegrableOn (fun f : ℝ => ∑ c : ZMod r, if hf : 0 < f ∧ f < 1 then
          ∑ m ∈ I_M, entTerm ((channelPushforward (carryCondDist k hk f hf.1 hf.2)
            (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))).pmf ((r : ℤ) * m + (c.val : ℤ)))
        else 0) (Set.Ioo (0 : ℝ) 1) volume := integrableOn_finset_sum' Finset.univ hint_c
      have hsub := hsum_int.sub (integrableOn_const (μ := volume) (C := W.entropy) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne))
      exact hsub.congr_fun (fun f hf => by
        dsimp only [Pi.sub_apply]
        rw [dif_pos (Set.mem_Ioo.mp hf), hinner f hf]; ring) measurableSet_Ioo
    rw [integral_add (integrableOn_const (μ := volume) (C := W.entropy) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)) hint_mi,
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
    rfl

/-- Lower bound `h(T_m) ≥ (1 / 2) * log m` for all `m ≥ 1`, obtained by applying
    `hybrid_entropy_monotonicity` to `cellHybridLaw diracZeroPMF` with `r = 1`. -/
lemma irwinHallDiffEntropy_ge_half_log (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * Real.log (m : ℝ) ≤ irwinHallDiffEntropy m := by
  have hdirac_supp : ∀ z : ℤ, z ∉ ({0} : Finset ℤ) → diracZeroPMF.pmf z = 0 := fun z hz => by
    simp only [Finset.mem_singleton] at hz; simp [diracZeroPMF, hz]
  have hpow : ∀ k : ℕ, diracZeroPMF.convPow k = diracZeroPMF := by
    intro k; induction k with
    | zero => ext z; simp [GroupPMF.convPow, GroupPMF.dirac, diracZeroPMF]
    | succ k ih =>
      rw [GroupPMF.convPow, ih]; ext z
      rw [GroupPMF.conv_pmf_eq, tsum_eq_single (0 : ℤ) (fun a ha => by simp [diracZeroPMF, ha])]
      simp [diracZeroPMF]
  have hent0 : diracZeroPMF.entropy = 0 := by
    unfold GroupPMF.entropy
    rw [tsum_eq_single (0 : ℤ) (fun z hz => by simp [diracZeroPMF, hz, entTerm])]
    simp [diracZeroPMF, entTerm]
  have hstep : ∀ k : ℕ, 1 ≤ k →
      bSeq k ≤ irwinHallDiffEntropy (k + 1) - irwinHallDiffEntropy k := by
    intro k hk
    let V := cellHybridLaw diracZeroPMF {0} hdirac_supp 1 (le_refl 1)
    have hmono := (hybrid_entropy_monotonicity V
      (cellHybridLaw_convPow_isRegular diracZeroPMF {0} hdirac_supp 1 (le_refl 1)) hk).2
    have h1 := (cell_identity diracZeroPMF {0} hdirac_supp 1 (le_refl 1) (k + 1) (by omega)).2
    have h2 := (cell_identity diracZeroPMF {0} hdirac_supp 1 (le_refl 1) k hk).2
    rw [hpow (k + 1), hent0, zero_add, carryJitterOverhead_diracZero_eq (k + 1) (by omega)] at h1
    rw [hpow k, hent0, zero_add, carryJitterOverhead_diracZero_eq k hk] at h2
    linarith
  induction m, hm using Nat.le_induction with
  | base => simp [irwinHallDiffEntropy_one]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hlog : (1 / 2 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (1 / 2 : ℝ) * Real.log (k : ℝ) = bSeq k := by
      unfold bSeq; rw [← mul_sub, ← Real.log_div hk1_pos.ne' hk_pos.ne']; push_cast; rfl
    linarith [hstep k hk]

/-- **Theorem 3(c), quantitative bound**: `h(T_{n+1}) - h(T_n) < 2 / n` for all `n ≥ 1`. -/
theorem irwinHallDiffEntropy_diff_lt_two_div (n : ℕ) (hn : 1 ≤ n) :
    irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n < 2 / (n : ℝ) := by
  by_cases hn1 : n = 1
  · subst hn1; rw [irwinHallDiffEntropy_diff_one]; norm_num
  · have hn2 : 2 ≤ n := by omega
    have hanti : ∀ (j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k),
        irwinHallDiffEntropy (k + 1) - irwinHallDiffEntropy k ≤
        irwinHallDiffEntropy (j + 1) - irwinHallDiffEntropy j := by
      intro j k hj hjk
      induction k, hjk using Nat.le_induction with
      | base => exact le_refl _
      | succ m hm ih => exact le_trans (irwinHallDiffEntropy_diff_antitone m (by omega)) ih
    let m : ℕ := n / 2
    have hm1 : 1 ≤ m := by omega
    have hm_le : m ≤ n := by omega
    have hn_le_3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
    have hnm_ge : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - m) := by omega
      have : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    -- Telescope `∑_{j=0}^{n-m-1} (h(T_{m+j+1}) - h(T_{m+j})) = h(T_n) - h(T_m)`:
    have htel : ∀ d : ℕ, ∑ j ∈ Finset.range d, (irwinHallDiffEntropy (m + j + 1) - irwinHallDiffEntropy (m + j)) =
        irwinHallDiffEntropy (m + d) - irwinHallDiffEntropy m := by
      intro d; induction d with
      | zero => simp
      | succ d ih => rw [Finset.sum_range_succ, ih]; ring_nf
    have hsum_ge : ((n - m : ℕ) : ℝ) * (irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n) ≤
        irwinHallDiffEntropy n - irwinHallDiffEntropy m := by
      have h1 := htel (n - m)
      have hmd : m + (n - m) = n := by omega
      rw [hmd] at h1
      rw [← h1]
      calc ((n - m : ℕ) : ℝ) * (irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n)
          = ∑ _j ∈ Finset.range (n - m), (irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (n - m), (irwinHallDiffEntropy (m + j + 1) - irwinHallDiffEntropy (m + j)) :=
            Finset.sum_le_sum fun j hj => hanti (m + j) n (by omega) (by rw [Finset.mem_range] at hj; omega)
    have hdiff_lt_one : irwinHallDiffEntropy n - irwinHallDiffEntropy m < 1 := by
      have hup := irwinHallDiffEntropy_le_gaussian n hn
      have hlo := irwinHallDiffEntropy_ge_half_log m hm1
      have hlog_sub : (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ((n : ℝ) / 12)) - (1 / 2 : ℝ) * Real.log (m : ℝ) =
          (1 / 2 : ℝ) * Real.log (Real.pi * Real.exp 1 * (n : ℝ) / (6 * (m : ℝ))) := by
        rw [← mul_sub, ← Real.log_div (by positivity) hm_pos.ne']
        congr 2; field_simp [hm_pos.ne']; ring
      have harg_le : Real.pi * Real.exp 1 * (n : ℝ) / (6 * (m : ℝ)) ≤ Real.pi * Real.exp 1 / 2 := by
        have h1 : Real.pi * Real.exp 1 * (n : ℝ) ≤ Real.pi * Real.exp 1 * (3 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hn_le_3m (by positivity)
        calc Real.pi * Real.exp 1 * (n : ℝ) / (6 * (m : ℝ))
            ≤ Real.pi * Real.exp 1 * (3 * (m : ℝ)) / (6 * (m : ℝ)) := div_le_div_of_nonneg_right h1 (by positivity)
          _ = Real.pi * Real.exp 1 / 2 := by field_simp [hm_pos.ne']; ring
      have harg_lt : Real.pi * Real.exp 1 / 2 < Real.exp 2 := by
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        have hlo_q : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        have hlo2 : (5 / 4 : ℝ) ^ 8 ≤ Real.exp 2 := by
          have h1 : (5 / 4 : ℝ) ^ 8 ≤ (Real.exp (1 / 4)) ^ 8 :=
            pow_le_pow_left₀ (by norm_num) hlo_q 8
          rwa [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (1 / 4 : ℝ) = 2 by norm_num] at h1
        have hhi_t : Real.exp (1 / 3) ≤ 3 / 2 := by
          have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
          rw [Real.exp_neg] at h1
          have hpos : 0 < Real.exp (1 / 3) := Real.exp_pos _
          have h2 : (2 / 3 : ℝ) * Real.exp (1 / 3) ≤ 1 := by
            calc (2 / 3 : ℝ) * Real.exp (1 / 3) ≤ (Real.exp (1 / 3))⁻¹ * Real.exp (1 / 3) :=
                  mul_le_mul_of_nonneg_right h1 hpos.le
              _ = 1 := inv_mul_cancel₀ hpos.ne'
          linarith
        have hhi1 : Real.exp 1 ≤ (3 / 2 : ℝ) ^ 3 := by
          have h1 : (Real.exp (1 / 3)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hhi_t 3
          rwa [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num] at h1
        have hnum : (3.15 : ℝ) * (3 / 2 : ℝ) ^ 3 / 2 < (5 / 4 : ℝ) ^ 8 := by norm_num
        nlinarith [Real.pi_pos, Real.exp_pos 1]
      have hlog_lt : Real.log (Real.pi * Real.exp 1 * (n : ℝ) / (6 * (m : ℝ))) < 2 := by
        calc Real.log (Real.pi * Real.exp 1 * (n : ℝ) / (6 * (m : ℝ)))
            ≤ Real.log (Real.pi * Real.exp 1 / 2) := Real.log_le_log (by positivity) harg_le
          _ < Real.log (Real.exp 2) := Real.log_lt_log (by positivity) harg_lt
          _ = 2 := Real.log_exp 2
      linarith
    have hlt1 : irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n < 1 / ((n - m : ℕ) : ℝ) := by
      have : ((n - m : ℕ) : ℝ) * (irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n) < 1 :=
        lt_of_le_of_lt hsum_ge hdiff_lt_one
      exact (lt_div_iff₀ hnm_pos).mpr (by linarith)
    have hle2 : 1 / ((n - m : ℕ) : ℝ) ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ hnm_pos hn_pos]; linarith
    exact lt_of_lt_of_le hlt1 hle2

/-- **Data processing for carry-jitter overhead under convolution**:
    For finitely supported `W, X : GroupPMF ℤ`, `r : ℕ`, and `n ≥ 1`,
    `A_n(W * X) ≤ A_n(W)`. -/
lemma carryJitterOverhead_conv_le (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W X : GroupPMF ℤ)
    (hW : ∃ SW : Finset ℤ, ∀ z : ℤ, z ∉ SW → W.pmf z = 0)
    (hX : ∃ SX : Finset ℤ, ∀ z : ℤ, z ∉ SX → X.pmf z = 0) :
    carryJitterOverhead n hn r (W.conv X) ≤ carryJitterOverhead n hn r W := by
  rcases hW with ⟨SW, hSW⟩
  rcases hX with ⟨SX, hSX⟩
  let SWX := SW.biUnion fun a => SX.image fun b => a + b
  have hSWX : ∀ z : ℤ, z ∉ SWX → (W.conv X).pmf z = 0 := fun z hz => by
    rw [GroupPMF.conv_pmf_eq]
    rw [show (fun a : ℤ => W.pmf a * X.pmf (z - a)) = fun _ => 0 from funext fun a => by
      by_cases ha : a ∈ SW
      · by_cases hb : z - a ∈ SX
        · exfalso; apply hz; exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨z - a, hb, by ring⟩⟩
        · rw [hSX _ hb, mul_zero]
      · rw [hSW a ha, zero_mul], tsum_zero]
  let FW : Finset ℤ := SW.biUnion fun z => Finset.univ.image fun j : Fin n => z + (r : ℤ) * (j : ℤ)
  let FWX : Finset ℤ := SWX.biUnion fun z => Finset.univ.image fun j : Fin n => z + (r : ℤ) * (j : ℤ)
  -- Pointwise for every `f ∈ (0, 1)`, `treeChannelMI P (fun j => shiftPMF (W.conv X) (r*j)) ≤ treeChannelMI P (fun j => shiftPMF W (r*j))`!
  have hpt : ∀ (f : ℝ) (hf0 : 0 < f) (hf1 : f < 1),
      treeChannelMI (carryCondDist n hn f hf0 hf1) (fun j : Fin n => shiftPMF (W.conv X) ((r : ℤ) * (j : ℤ))) ≤
      treeChannelMI (carryCondDist n hn f hf0 hf1) (fun j : Fin n => shiftPMF W ((r : ℤ) * (j : ℤ))) := by
    intro f hf0 hf1
    let P := carryCondDist n hn f hf0 hf1
    let K : Fin n → GroupPMF ℤ := fun j => shiftPMF W ((r : ℤ) * (j : ℤ))
    let KX : Fin n → GroupPMF ℤ := fun j => shiftPMF (W.conv X) ((r : ℤ) * (j : ℤ))
    let M := channelPushforward P K
    let MX := channelPushforward P KX
    -- Notice `KX j = (K j).conv X` and `MX = M.conv X`!
    have hKX_eq : ∀ (j : Fin n) (y : ℤ), (KX j).pmf y = ∑ x ∈ SX, X.pmf x * (shiftPMF (K j) x).pmf y := fun j y => by
      dsimp only [KX, K, shiftPMF]
      rw [GroupPMF.conv_pmf_eq, tsum_eq_sum (s := SX.image fun x => y - (r : ℤ) * (j : ℤ) - x) fun a ha => by
        by_cases hxa : y - (r : ℤ) * (j : ℤ) - a ∈ SX
        · exfalso; apply ha; exact Finset.mem_image.mpr ⟨y - (r : ℤ) * (j : ℤ) - a, hxa, by ring⟩
        · rw [hSX _ hxa, mul_zero]]
      rw [Finset.sum_image (fun x₁ _ x₂ _ h => by linarith)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : y - (r : ℤ) * (j : ℤ) - (y - (r : ℤ) * (j : ℤ) - x) = x := by ring
      rw [h1, mul_comm]; congr 2; ring
    have hMX_eq : ∀ y : ℤ, MX.pmf y = ∑ x ∈ SX, X.pmf x * (shiftPMF M x).pmf y := fun y => by
      unfold MX M channelPushforward; dsimp only
      simp_rw [hKX_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold shiftPMF; dsimp only [channelPushforward]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    -- Rewrite both `treeChannelMI` as `∑ j, P.pmf j * klDivGroup (KX j) MX` (resp. `K j`, `M`)!
    have hmi_eq : ∀ (L : Fin n → GroupPMF ℤ),
        treeChannelMI P L = ∑ j : Fin n, P.pmf j * klDivGroup (L j) (channelPushforward P L) := fun L => rfl
    rw [hmi_eq KX, hmi_eq K]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg j)
    -- Show `klDivGroup (KX j) MX ≤ klDivGroup (K j) M` via `kl_pointwise_tangent_le`!
    have hKXj_supp : ∀ y : ℤ, y ∉ FWX → (KX j).pmf y = 0 := fun y hy => by
      dsimp only [KX, shiftPMF]
      exact hSWX _ fun h => hy (Finset.mem_biUnion.mpr ⟨_, h, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by ring⟩⟩)
    have hKj_supp : ∀ x ∈ SX, ∀ y : ℤ, y ∉ FWX → (shiftPMF (K j) x).pmf y = 0 := fun x hx y hy => by
      dsimp only [K, shiftPMF]
      refine hSW _ fun h => hy ?_
      have h1 : y - (r : ℤ) * (j : ℤ) ∈ SWX :=
        Finset.mem_biUnion.mpr ⟨y - x - (r : ℤ) * (j : ℤ), h, Finset.mem_image.mpr ⟨x, hx, by ring⟩⟩
      exact Finset.mem_biUnion.mpr ⟨_, h1, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by ring⟩⟩
    have hX_sum : ∑ x ∈ SX, X.pmf x = 1 := by
      rw [← X.tsum_one, tsum_eq_sum (s := SX) fun x hx => hSX x hx]
    have hPj_pos : 0 < P.pmf j := irwinHallPDF_pos_on_Ioo n hn ((j.1 : ℝ) + f) (by positivity) (by
      have hj : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
      linarith)
    have hac_x : ∀ (x : ℤ) (y : ℤ), (shiftPMF M x).pmf y = 0 → (shiftPMF (K j) x).pmf y = 0 := fun x y h0 => by
      unfold shiftPMF M channelPushforward at h0; dsimp only at h0
      have hle := Finset.single_le_sum (f := fun i : Fin n => P.pmf i * (K i).pmf (y - x))
        (fun i _ => mul_nonneg (P.nonneg i) ((K i).nonneg _)) (Finset.mem_univ j)
      have hmul0 : P.pmf j * (K j).pmf (y - x) = 0 := le_antisymm (h0 ▸ hle) (mul_nonneg (P.nonneg j) ((K j).nonneg _))
      exact (mul_eq_zero.mp hmul0).resolve_left hPj_pos.ne'
    have hac_X : ∀ y : ℤ, MX.pmf y = 0 → (KX j).pmf y = 0 := fun y h0 => by
      unfold MX channelPushforward at h0; dsimp only at h0
      have hle := Finset.single_le_sum (f := fun i : Fin n => P.pmf i * (KX i).pmf y)
        (fun i _ => mul_nonneg (P.nonneg i) ((KX i).nonneg _)) (Finset.mem_univ j)
      have hmul0 : P.pmf j * (KX j).pmf y = 0 := le_antisymm (h0 ▸ hle) (mul_nonneg (P.nonneg j) ((KX j).nonneg _))
      exact (mul_eq_zero.mp hmul0).resolve_left hPj_pos.ne'
    calc klDivGroup (KX j) MX
        = ∑ y ∈ FWX, (if (KX j).pmf y = 0 then 0 else (KX j).pmf y * Real.log ((KX j).pmf y / MX.pmf y)) := by
          unfold klDivGroup; rw [tsum_eq_sum (s := FWX) fun y hy => by rw [if_pos (hKXj_supp y hy)]]
      _ ≤ ∑ y ∈ FWX, ∑ x ∈ SX, X.pmf x *
            (if (shiftPMF (K j) x).pmf y = 0 then 0
             else (shiftPMF (K j) x).pmf y * Real.log ((shiftPMF (K j) x).pmf y / (shiftPMF M x).pmf y)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hA0 : (KX j).pmf y = 0
          · rw [if_pos hA0]
            have hax0 : ∀ x ∈ SX, X.pmf x * (shiftPMF (K j) x).pmf y = 0 := fun x hx => by
              have hle := Finset.single_le_sum (f := fun x' => X.pmf x' * (shiftPMF (K j) x').pmf y)
                (fun x' _ => mul_nonneg (X.nonneg x') ((shiftPMF (K j) x').nonneg y)) hx
              rw [← hKX_eq j y, hA0] at hle
              exact le_antisymm hle (mul_nonneg (X.nonneg x) ((shiftPMF (K j) x).nonneg y))
            have hsum0 : ∑ x ∈ SX, X.pmf x * (if (shiftPMF (K j) x).pmf y = 0 then 0
                else (shiftPMF (K j) x).pmf y * Real.log ((shiftPMF (K j) x).pmf y / (shiftPMF M x).pmf y)) = 0 :=
              Finset.sum_eq_zero fun x hx => by
                rcases mul_eq_zero.mp (hax0 x hx) with h1 | h2
                · rw [h1, zero_mul]
                · rw [if_pos h2, mul_zero]
            linarith
          · rw [if_neg hA0]
            have hA_pos : 0 < (KX j).pmf y := lt_of_le_of_ne ((KX j).nonneg y) (Ne.symm hA0)
            have hB_pos : 0 < MX.pmf y := lt_of_le_of_ne (MX.nonneg y) (fun h => hA0 (hac_X y h.symm))
            have htan : (KX j).pmf y * Real.log ((KX j).pmf y / MX.pmf y) =
                ∑ x ∈ SX, X.pmf x * ((shiftPMF (K j) x).pmf y * Real.log ((KX j).pmf y / MX.pmf y) +
                  ((shiftPMF (K j) x).pmf y - (shiftPMF M x).pmf y * ((KX j).pmf y / MX.pmf y))) := by
              have hrew : ∀ x ∈ SX, X.pmf x * ((shiftPMF (K j) x).pmf y * Real.log ((KX j).pmf y / MX.pmf y) +
                  ((shiftPMF (K j) x).pmf y - (shiftPMF M x).pmf y * ((KX j).pmf y / MX.pmf y))) =
                  (X.pmf x * (shiftPMF (K j) x).pmf y) * Real.log ((KX j).pmf y / MX.pmf y) +
                  (X.pmf x * (shiftPMF (K j) x).pmf y) - (X.pmf x * (shiftPMF M x).pmf y) * ((KX j).pmf y / MX.pmf y) :=
                fun x _ => by ring
              rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                  ← Finset.sum_mul, ← Finset.sum_mul, ← hKX_eq j y, ← hMX_eq y]
              field_simp [hB_pos.ne']; ring
            rw [htan]
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (X.nonneg x)
            exact kl_pointwise_tangent_le ((shiftPMF (K j) x).nonneg y) ((shiftPMF M x).nonneg y) (hac_x x y) hA_pos hB_pos
      _ = ∑ x ∈ SX, X.pmf x * klDivGroup (shiftPMF (K j) x) (shiftPMF M x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.mul_sum]; congr 1
          unfold klDivGroup; rw [tsum_eq_sum (s := FWX) fun y hy => by rw [if_pos (hKj_supp x hx y hy)]]
      _ = ∑ x ∈ SX, X.pmf x * klDivGroup (K j) M :=
          Finset.sum_congr rfl fun x _ => by rw [klDivGroup_shiftPMF]
      _ = klDivGroup (K j) M := by rw [← Finset.sum_mul, hX_sum, one_mul]
  -- Integrate `hpt` over `f ∈ (0, 1)`!
  unfold carryJitterOverhead
  have hint_gen : ∀ (U : GroupPMF ℤ), (∃ SU : Finset ℤ, ∀ z ∉ SU, U.pmf z = 0) →
      IntegrableOn (fun f : ℝ => if hf : 0 < f ∧ f < 1 then
        treeChannelMI (carryCondDist n hn f hf.1 hf.2) (fun j : Fin n => shiftPMF U ((r : ℤ) * (j : ℤ))) else 0)
        (Set.Ioo (0 : ℝ) 1) volume := fun U ⟨SU, hSU⟩ => by
    let FU : Finset ℤ := SU.biUnion fun z => Finset.univ.image fun j : Fin n => z + (r : ℤ) * (j : ℤ)
    have hrew : ∀ f ∈ Set.Ioo (0 : ℝ) 1,
        (if hf : 0 < f ∧ f < 1 then
          treeChannelMI (carryCondDist n hn f hf.1 hf.2) (fun j : Fin n => shiftPMF U ((r : ℤ) * (j : ℤ))) else 0) =
        (∑ y ∈ FU, entTerm (∑ j : Fin n, irwinHallPDF n ((j.1 : ℝ) + f) * U.pmf (y - (r : ℤ) * (j : ℤ)))) - U.entropy := fun f hf => by
      rw [dif_pos (Set.mem_Ioo.mp hf),
          treeChannelMI_shiftPMF_eq_sub_entropy (carryCondDist n hn f hf.1 hf.2) r U ⟨SU, hSU⟩]
      congr 1; unfold GroupPMF.entropy
      rw [tsum_eq_sum (s := FU) fun y hy => by
        have h0 : (channelPushforward (carryCondDist n hn f hf.1 hf.2) (fun j : Fin n => shiftPMF U ((r : ℤ) * (j : ℤ)))).pmf y = 0 := by
          unfold channelPushforward shiftPMF; dsimp only
          exact Finset.sum_eq_zero fun j _ => by
            rw [hSU _ fun h => hy (Finset.mem_biUnion.mpr ⟨_, h, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by ring⟩⟩), mul_zero]
        rw [h0]; simp [entTerm]]
      rfl
    have hint_rhs : IntegrableOn (fun f : ℝ =>
        (∑ y ∈ FU, entTerm (∑ j : Fin n, irwinHallPDF n ((j.1 : ℝ) + f) * U.pmf (y - (r : ℤ) * (j : ℤ)))) - U.entropy)
        (Set.Ioo (0 : ℝ) 1) volume := by
      refine IntegrableOn.sub (integrableOn_finset_sum' FU fun y _ => ?_)
        (integrableOn_const (μ := volume) (C := U.entropy) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne))
      have hm_y : Measurable (fun f : ℝ => entTerm (∑ j : Fin n, irwinHallPDF n ((j.1 : ℝ) + f) * U.pmf (y - (r : ℤ) * (j : ℤ)))) :=
        continuous_entTerm'.measurable.comp (Finset.measurable_sum Finset.univ fun j _ =>
          ((irwinHallPDF_measurable n).comp (measurable_const.add measurable_id)).mul measurable_const)
      refine (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 1) (hs := measure_Ioo_lt_top.ne)).mono'
        hm_y.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with f hf
      have hnn : 0 ≤ ∑ j : Fin n, irwinHallPDF n ((j.1 : ℝ) + f) * U.pmf (y - (r : ℤ) * (j : ℤ)) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (irwinHallPDF_nonneg n _) (U.nonneg _)
      have hle1 : ∑ j : Fin n, irwinHallPDF n ((j.1 : ℝ) + f) * U.pmf (y - (r : ℤ) * (j : ℤ)) ≤ 1 := by
        calc ∑ j : Fin n, irwinHallPDF n ((j.1 : ℝ) + f) * U.pmf (y - (r : ℤ) * (j : ℤ))
            ≤ ∑ j : Fin n, irwinHallPDF n ((j.1 : ℝ) + f) * 1 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
                have h := U.summable.le_tsum (y - (r : ℤ) * (j : ℤ)) (fun z _ => U.nonneg z)
                rwa [U.tsum_one] at h) (irwinHallPDF_nonneg n _)
          _ = ∑ j : Fin n, irwinHallPDF n ((j.1 : ℝ) + f) := by simp
          _ = 1 := (carryCondDist n hn f hf.1 hf.2).sum_one
      rw [Real.norm_eq_abs, abs_of_nonneg (entTerm_nonneg hnn hle1)]
      exact entTerm_le_one' hnn hle1
    exact hint_rhs.congr_fun (fun f hf => (hrew f hf).symm) measurableSet_Ioo
  refine setIntegral_mono_on (hint_gen (W.conv X) ⟨SWX, hSWX⟩) (hint_gen W ⟨SW, hSW⟩) measurableSet_Ioo fun f hf => ?_
  rw [dif_pos (Set.mem_Ioo.mp hf), dif_pos (Set.mem_Ioo.mp hf)]
  exact hpt f hf.1 hf.2

/-- **Theorem 3(b) (`eq:single-shift-transfer`)** for finitely supported `p : GroupPMF ℤ`:
    `δ_n ≥ b_n + H(S_{n+1} mod r) - H(S_n mod r) - τ_r(S_{n+1}) * min (1/2) (Cpe(T_n) / n)`. -/
theorem single_shift_subgroup_transfer_finSupp (p : GroupPMF ℤ)
    (hp : ∃ S : Finset ℤ, ∀ z : ℤ, z ∉ S → p.pmf z = 0)
    (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (hr : 1 ≤ r) :
    letI : NeZero r := ⟨by omega⟩
    bSeq n + (((p.convPow (n + 1)).map (Int.cast : ℤ → ZMod r)).entropy -
      ((p.convPow n).map (Int.cast : ℤ → ZMod r)).entropy) -
      shiftTV (p.convPow (n + 1)) r * min (1 / 2 : ℝ) (cpe (irwinHallCDF n) / (n : ℝ)) ≤
      (p.convPow (n + 1)).entropy - (p.convPow n).entropy := by
  letI : NeZero r := ⟨by omega⟩
  rcases hp with ⟨S, hS⟩
  let V := cellHybridLaw p S hS r hr
  have hmono := (hybrid_entropy_monotonicity V (cellHybridLaw_convPow_isRegular p S hS r hr) hn).1
  have h1 := cell_identity p S hS r hr (n + 1) (by omega)
  have h2 := cell_identity p S hS r hr n hn
  have hdp : carryJitterOverhead n hn r (p.convPow (n + 1)) ≤ carryJitterOverhead n hn r (p.convPow n) := by
    rw [GroupPMF.convPow]
    exact carryJitterOverhead_conv_le n hn r (p.convPow n) p (convPow_finSupp_of_finSupp p S hS n) ⟨S, hS⟩
  have hdn := (carryDiff_le_min_finSupp n hn r (p.convPow (n + 1)) (convPow_finSupp_of_finSupp p S hS (n + 1))).1
  unfold carryDiff at hdn
  rw [h1.1, h1.2, h2.1, h2.2] at hmono
  linarith

/-- **Theorem 3(c) (`eq:multi-shift-transfer`)** for finitely supported `p : GroupPMF ℤ`:
    `δ_n ≥ b_n + H(S_{n+1} mod r) - H(S_n mod r) - θ_n(S_{n+1}, r) * (h(T_{n+1}) - h(T_n))`. -/
theorem multi_shift_subgroup_transfer_finSupp (p : GroupPMF ℤ)
    (hp : ∃ S : Finset ℤ, ∀ z : ℤ, z ∉ S → p.pmf z = 0)
    (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (hr : 1 ≤ r) :
    letI : NeZero r := ⟨by omega⟩
    bSeq n + (((p.convPow (n + 1)).map (Int.cast : ℤ → ZMod r)).entropy -
      ((p.convPow n).map (Int.cast : ℤ → ZMod r)).entropy) -
      multiShiftTV n (p.convPow (n + 1)) r * (irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n) ≤
      (p.convPow (n + 1)).entropy - (p.convPow n).entropy := by
  letI : NeZero r := ⟨by omega⟩
  rcases hp with ⟨S, hS⟩
  let V := cellHybridLaw p S hS r hr
  have hmono := (hybrid_entropy_monotonicity V (cellHybridLaw_convPow_isRegular p S hS r hr) hn).1
  have h1 := cell_identity p S hS r hr (n + 1) (by omega)
  have h2 := cell_identity p S hS r hr n hn
  have hdp : carryJitterOverhead n hn r (p.convPow (n + 1)) ≤ carryJitterOverhead n hn r (p.convPow n) := by
    rw [GroupPMF.convPow]
    exact carryJitterOverhead_conv_le n hn r (p.convPow n) p (convPow_finSupp_of_finSupp p S hS n) ⟨S, hS⟩
  have hdn := carryDiff_le_multiShiftTV_mul_irwinHallDiff n hn r (p.convPow (n + 1))
    (convPow_finSupp_of_finSupp p S hS (n + 1))
  unfold carryDiff at hdn
  rw [h1.1, h1.2, h2.1, h2.2] at hmono
  linarith

/-- `convFin` of `k` copies of `q` equals `q.convPow k`. -/
private lemma convFin_const_eq_convPow {G : Type*} [AddCommGroup G] [DecidableEq G]
    (q : GroupPMF G) : ∀ k : ℕ, convFin (fun _ : Fin k => q) = q.convPow k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [convFin, GroupPMF.convPow, ih]

/-- Triangle-inequality continuity of `shiftTV`: `|shiftTV Q₁ s - shiftTV Q₂ s| ≤ 2 * tvDist Q₁ Q₂`. -/
private lemma abs_shiftTV_sub_le_two_tvDist (Q₁ Q₂ : GroupPMF ℤ) (s : ℤ) :
    |shiftTV Q₁ s - shiftTV Q₂ s| ≤ 2 * tvDist Q₁ Q₂ := by
  have htri : ∀ A B : GroupPMF ℤ, shiftTV A s ≤ shiftTV B s + 2 * tvDist A B := by
    intro A B
    rw [← tvDist_shift_eq_shiftTV, ← tvDist_shift_eq_shiftTV]
    unfold tvDist shiftPMF
    have hpt : ∀ z : ℤ, |A.pmf (z - s) - A.pmf z| ≤
        |A.pmf (z - s) - B.pmf (z - s)| + (|B.pmf (z - s) - B.pmf z| + |B.pmf z - A.pmf z|) := fun z => by
      have h1 : A.pmf (z - s) - A.pmf z =
          (A.pmf (z - s) - B.pmf (z - s)) + ((B.pmf (z - s) - B.pmf z) + (B.pmf z - A.pmf z)) := by ring
      rw [h1]
      linarith [abs_add_le (A.pmf (z - s) - B.pmf (z - s)) ((B.pmf (z - s) - B.pmf z) + (B.pmf z - A.pmf z)),
        abs_add_le (B.pmf (z - s) - B.pmf z) (B.pmf z - A.pmf z)]
    have hs_ab : Summable (fun z : ℤ => |A.pmf z - B.pmf z|) :=
      (A.summable.add B.summable).of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun z => le_trans (abs_sub _ _) (by rw [abs_of_nonneg (A.nonneg z), abs_of_nonneg (B.nonneg z)]))
    have hs1 : Summable (fun z : ℤ => |A.pmf (z - s) - B.pmf (z - s)|) :=
      show Summable ((fun z : ℤ => |A.pmf z - B.pmf z|) ∘ Equiv.subRight s) from
        (Equiv.subRight s).summable_iff.mpr hs_ab
    have hsB_shift : Summable (fun z : ℤ => B.pmf (z - s)) :=
      show Summable (B.pmf ∘ Equiv.subRight s) from (Equiv.subRight s).summable_iff.mpr B.summable
    have hs2 : Summable (fun z : ℤ => |B.pmf (z - s) - B.pmf z|) :=
      (hsB_shift.add B.summable).of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun z => le_trans (abs_sub _ _) (by rw [abs_of_nonneg (B.nonneg _), abs_of_nonneg (B.nonneg z)]))
    have hs3 : Summable (fun z : ℤ => |B.pmf z - A.pmf z|) :=
      (B.summable.add A.summable).of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun z => le_trans (abs_sub _ _) (by rw [abs_of_nonneg (B.nonneg z), abs_of_nonneg (A.nonneg z)]))
    have hsL : Summable (fun z : ℤ => |A.pmf (z - s) - A.pmf z|) :=
      (hs1.add (hs2.add hs3)).of_nonneg_of_le (fun _ => abs_nonneg _) hpt
    have hle := Summable.tsum_le_tsum hpt hsL (hs1.add (hs2.add hs3))
    rw [hs1.tsum_add (hs2.add hs3), hs2.tsum_add hs3] at hle
    have hshift_eq : ∑' z : ℤ, |A.pmf (z - s) - B.pmf (z - s)| = ∑' z : ℤ, |A.pmf z - B.pmf z| :=
      (Equiv.subRight s).tsum_eq (fun z => |A.pmf z - B.pmf z|)
    have hsym : ∑' z : ℤ, |B.pmf z - A.pmf z| = ∑' z : ℤ, |A.pmf z - B.pmf z| := by
      congr 1; funext z; exact abs_sub_comm _ _
    have hsymA : ∑' z : ℤ, |A.pmf z - A.pmf (z - s)| = ∑' z : ℤ, |A.pmf (z - s) - A.pmf z| :=
      tsum_congr fun z => abs_sub_comm _ _
    have hsymB : ∑' z : ℤ, |B.pmf z - B.pmf (z - s)| = ∑' z : ℤ, |B.pmf (z - s) - B.pmf z| :=
      tsum_congr fun z => abs_sub_comm _ _
    rw [hshift_eq, hsym] at hle
    dsimp only; rw [hsymA, hsymB]; linarith
  have hsym_tv : tvDist Q₂ Q₁ = tvDist Q₁ Q₂ := by
    unfold tvDist; congr 1; congr 1; funext z; exact abs_sub_comm _ _
  exact abs_le.mpr ⟨by linarith [htri Q₂ Q₁], by linarith [htri Q₁ Q₂]⟩

/-- Convergence of `Q_N.map Int.cast` entropy when `tvDist Q_N Q → 0`. -/
private lemma tendsto_map_zmod_entropy_of_tvDist {r : ℕ} [NeZero r]
    (Q_N : ℕ → GroupPMF ℤ) (Q : GroupPMF ℤ)
    (htv : Tendsto (fun N => tvDist (Q_N N) Q) atTop (𝓝 0)) :
    Tendsto (fun N => ((Q_N N).map (Int.cast : ℤ → ZMod r)).entropy)
      atTop (𝓝 (Q.map (Int.cast : ℤ → ZMod r)).entropy) := by
  have hpt : ∀ c : ZMod r, Tendsto (fun N => ((Q_N N).map (Int.cast : ℤ → ZMod r)).pmf c)
      atTop (𝓝 ((Q.map (Int.cast : ℤ → ZMod r)).pmf c)) := by
    intro c
    have hbd : ∀ N : ℕ, |((Q_N N).map (Int.cast : ℤ → ZMod r)).pmf c - (Q.map (Int.cast : ℤ → ZMod r)).pmf c| ≤
        2 * tvDist (Q_N N) Q := by
      intro N
      classical
      have hmap1 : ((Q_N N).map (Int.cast : ℤ → ZMod r)).pmf c =
          ∑' z : ℤ, if (z : ZMod r) = c then (Q_N N).pmf z else 0 := by
        unfold GroupPMF.map; dsimp only; exact tsum_congr fun z => by split_ifs <;> rfl
      have hmap2 : (Q.map (Int.cast : ℤ → ZMod r)).pmf c =
          ∑' z : ℤ, if (z : ZMod r) = c then Q.pmf z else 0 := by
        unfold GroupPMF.map; dsimp only; exact tsum_congr fun z => by split_ifs <;> rfl
      rw [hmap1, hmap2]
      unfold tvDist
      have hs1 : Summable (fun z : ℤ => if (z : ZMod r) = c then (Q_N N).pmf z else 0) :=
        (Q_N N).summable.of_nonneg_of_le (fun z => by split_ifs; exact (Q_N N).nonneg z; exact le_refl 0)
          (fun z => by split_ifs; exact le_refl _; exact (Q_N N).nonneg z)
      have hs2 : Summable (fun z : ℤ => if (z : ZMod r) = c then Q.pmf z else 0) :=
        Q.summable.of_nonneg_of_le (fun z => by split_ifs; exact Q.nonneg z; exact le_refl 0)
          (fun z => by split_ifs; exact le_refl _; exact Q.nonneg z)
      have hs_abs : Summable (fun z : ℤ => |(Q_N N).pmf z - Q.pmf z|) :=
        ((Q_N N).summable.add Q.summable).of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun z => le_trans (abs_sub _ _) (by rw [abs_of_nonneg ((Q_N N).nonneg z), abs_of_nonneg (Q.nonneg z)]))
      rw [← hs1.tsum_sub hs2]
      have hle_tsum : |∑' z : ℤ, ((if (z : ZMod r) = c then (Q_N N).pmf z else 0) -
          (if (z : ZMod r) = c then Q.pmf z else 0))| ≤ ∑' z : ℤ, |(Q_N N).pmf z - Q.pmf z| := by
        have h1 : ∀ z : ℤ, |(if (z : ZMod r) = c then (Q_N N).pmf z else 0) -
            (if (z : ZMod r) = c then Q.pmf z else 0)| ≤ |(Q_N N).pmf z - Q.pmf z| := fun z => by
          by_cases hzc : (z : ZMod r) = c <;> simp [hzc]
        have hs_sub_abs : Summable (fun z : ℤ => |(if (z : ZMod r) = c then (Q_N N).pmf z else 0) -
            (if (z : ZMod r) = c then Q.pmf z else 0)|) :=
          hs_abs.of_nonneg_of_le (fun _ => abs_nonneg _) h1
        have hnorm := norm_tsum_le_tsum_norm (f := fun z : ℤ =>
            (if (z : ZMod r) = c then (Q_N N).pmf z else 0) - (if (z : ZMod r) = c then Q.pmf z else 0))
            (by simpa [Real.norm_eq_abs] using hs_sub_abs)
        simp only [Real.norm_eq_abs] at hnorm
        exact le_trans hnorm (Summable.tsum_le_tsum h1 hs_sub_abs hs_abs)
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h2 : Tendsto (fun N => 2 * tvDist (Q_N N) Q) atTop (𝓝 0) := by simpa using htv.const_mul 2
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp h2 ε hε)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) (by unfold tvDist; exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)))] at hlt
    exact lt_of_le_of_lt (hbd N) hlt
  unfold GroupPMF.entropy
  simp_rw [tsum_fintype]
  have hsum_tend : ∀ (T : Finset (ZMod r)),
      Tendsto (fun N => ∑ c ∈ T, entTerm (((Q_N N).map (Int.cast : ℤ → ZMod r)).pmf c))
        atTop (𝓝 (∑ c ∈ T, entTerm ((Q.map (Int.cast : ℤ → ZMod r)).pmf c))) := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_entTerm'.continuousAt.tendsto).comp (hpt a)).add ih
  exact hsum_tend Finset.univ

/-- **Theorem 3(b) (`eq:single-shift-transfer`)** for every finite-entropy `p : GroupPMF ℤ`,
    `n ≥ 1`, and `r ≥ 1`:
    `δ_n ≥ b_n + H(S_{n+1} mod r) - H(S_n mod r) - τ_r(S_{n+1}) * min (1/2) (Cpe(T_n) / n)`. -/
theorem single_shift_subgroup_transfer (p : GroupPMF ℤ) (hp : p.HasFiniteEntropy)
    (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (hr : 1 ≤ r) :
    letI : NeZero r := ⟨by omega⟩
    bSeq n + (((p.convPow (n + 1)).map (Int.cast : ℤ → ZMod r)).entropy -
      ((p.convPow n).map (Int.cast : ℤ → ZMod r)).entropy) -
      shiftTV (p.convPow (n + 1)) r * min (1 / 2 : ℝ) (cpe (irwinHallCDF n) / (n : ℝ)) ≤
      (p.convPow (n + 1)).entropy - (p.convPow n).entropy := by
  letI : NeZero r := ⟨by omega⟩
  have hex : ∃ z₀ : ℤ, 0 < p.pmf z₀ := by
    by_contra h
    push Not at h
    have h0 : p.pmf = fun _ => 0 := funext fun z => le_antisymm (h z) (p.nonneg z)
    have := p.tsum_one; rw [h0, tsum_zero] at this; norm_num at this
  rcases hex with ⟨z₀, hz₀⟩
  let E : ℕ → Finset ℤ := fun N => Finset.Icc (-((z₀.natAbs + N : ℕ) : ℤ)) ((z₀.natAbs + N : ℕ) : ℤ)
  have hmono : ∀ N : ℕ, E N ⊆ E (N + 1) := fun N z hz => by
    simp only [E, Finset.mem_Icc] at hz ⊢; push_cast at hz ⊢; omega
  have hcover : ∀ z : ℤ, z ∈ p.support → ∃ N : ℕ, z ∈ E N := fun z _ =>
    ⟨z.natAbs, by
      simp only [E, Finset.mem_Icc]; push_cast
      constructor <;> linarith [neg_abs_le z, le_abs_self z, abs_nonneg z₀]⟩
  have hpos : ∀ N : ℕ, 0 < ∑ z ∈ E N, p.pmf z := fun N =>
    lt_of_lt_of_le hz₀ (Finset.single_le_sum (fun z _ => p.nonneg z)
      (by
        simp only [E, Finset.mem_Icc]; push_cast
        constructor <;> linarith [neg_abs_le z₀, le_abs_self z₀, Int.natCast_nonneg N]))
  let pN : ℕ → GroupPMF ℤ := fun N => condPMF p (E N) (hpos N)
  have hpN_supp : ∀ N : ℕ, ∃ S : Finset ℤ, ∀ z ∉ S, (pN N).pmf z = 0 := fun N =>
    ⟨E N, fun z hz => by unfold pN condPMF; dsimp only; rw [if_neg hz]⟩
  have htn := countable_truncation_tendsto (fun _ : Fin n => p) (fun _ => hp)
    (fun _ => E) (fun _ => hmono) (fun _ => hcover) (fun _ => hpos)
  have htn1 := countable_truncation_tendsto (fun _ : Fin (n + 1) => p) (fun _ => hp)
    (fun _ => E) (fun _ => hmono) (fun _ => hcover) (fun _ => hpos)
  simp_rw [convFin_const_eq_convPow] at htn htn1
  have hmod_n := tendsto_map_zmod_entropy_of_tvDist (r := r) (fun N => (pN N).convPow n) (p.convPow n) htn.2
  have hmod_n1 := tendsto_map_zmod_entropy_of_tvDist (r := r) (fun N => (pN N).convPow (n + 1)) (p.convPow (n + 1)) htn1.2
  have hshift_tend : Tendsto (fun N => shiftTV ((pN N).convPow (n + 1)) r) atTop (𝓝 (shiftTV (p.convPow (n + 1)) r)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h2 : Tendsto (fun N => 2 * tvDist ((pN N).convPow (n + 1)) (p.convPow (n + 1))) atTop (𝓝 0) := by
      simpa [pN, tvDist, GroupPMF.tvDist] using htn1.2.const_mul 2
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h2 ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) (by unfold tvDist; exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)))] at hlt
    exact lt_of_le_of_lt (abs_shiftTV_sub_le_two_tvDist _ _ _) hlt
  have hLHS : Tendsto (fun N => bSeq n + ((((pN N).convPow (n + 1)).map (Int.cast : ℤ → ZMod r)).entropy -
      (((pN N).convPow n).map (Int.cast : ℤ → ZMod r)).entropy) -
      shiftTV ((pN N).convPow (n + 1)) r * min (1 / 2 : ℝ) (cpe (irwinHallCDF n) / (n : ℝ)))
      atTop (𝓝 (bSeq n + (((p.convPow (n + 1)).map (Int.cast : ℤ → ZMod r)).entropy -
      ((p.convPow n).map (Int.cast : ℤ → ZMod r)).entropy) -
      shiftTV (p.convPow (n + 1)) r * min (1 / 2 : ℝ) (cpe (irwinHallCDF n) / (n : ℝ)))) :=
    (tendsto_const_nhds.add (hmod_n1.sub hmod_n)).sub (hshift_tend.mul tendsto_const_nhds)
  have hRHS : Tendsto (fun N => ((pN N).convPow (n + 1)).entropy - ((pN N).convPow n).entropy)
      atTop (𝓝 ((p.convPow (n + 1)).entropy - (p.convPow n).entropy)) := htn1.1.sub htn.1
  exact le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun N =>
    single_shift_subgroup_transfer_finSupp (pN N) (hpN_supp N) n hn r hr)

/-- **Theorem 3(c) (`eq:multi-shift-transfer`)** for every finite-entropy `p : GroupPMF ℤ`,
    `n ≥ 1`, and `r ≥ 1`:
    `δ_n ≥ b_n + H(S_{n+1} mod r) - H(S_n mod r) - θ_n(S_{n+1}, r) * (h(T_{n+1}) - h(T_n))`. -/
theorem multi_shift_subgroup_transfer (p : GroupPMF ℤ) (hp : p.HasFiniteEntropy)
    (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (hr : 1 ≤ r) :
    letI : NeZero r := ⟨by omega⟩
    bSeq n + (((p.convPow (n + 1)).map (Int.cast : ℤ → ZMod r)).entropy -
      ((p.convPow n).map (Int.cast : ℤ → ZMod r)).entropy) -
      multiShiftTV n (p.convPow (n + 1)) r * (irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n) ≤
      (p.convPow (n + 1)).entropy - (p.convPow n).entropy := by
  letI : NeZero r := ⟨by omega⟩
  have hex : ∃ z₀ : ℤ, 0 < p.pmf z₀ := by
    by_contra h
    push Not at h
    have h0 : p.pmf = fun _ => 0 := funext fun z => le_antisymm (h z) (p.nonneg z)
    have := p.tsum_one; rw [h0, tsum_zero] at this; norm_num at this
  rcases hex with ⟨z₀, hz₀⟩
  let E : ℕ → Finset ℤ := fun N => Finset.Icc (-((z₀.natAbs + N : ℕ) : ℤ)) ((z₀.natAbs + N : ℕ) : ℤ)
  have hmono : ∀ N : ℕ, E N ⊆ E (N + 1) := fun N z hz => by
    simp only [E, Finset.mem_Icc] at hz ⊢; push_cast at hz ⊢; omega
  have hcover : ∀ z : ℤ, z ∈ p.support → ∃ N : ℕ, z ∈ E N := fun z _ =>
    ⟨z.natAbs, by
      simp only [E, Finset.mem_Icc]; push_cast
      constructor <;> linarith [neg_abs_le z, le_abs_self z, abs_nonneg z₀]⟩
  have hpos : ∀ N : ℕ, 0 < ∑ z ∈ E N, p.pmf z := fun N =>
    lt_of_lt_of_le hz₀ (Finset.single_le_sum (fun z _ => p.nonneg z)
      (by
        simp only [E, Finset.mem_Icc]; push_cast
        constructor <;> linarith [neg_abs_le z₀, le_abs_self z₀, Int.natCast_nonneg N]))
  let pN : ℕ → GroupPMF ℤ := fun N => condPMF p (E N) (hpos N)
  have hpN_supp : ∀ N : ℕ, ∃ S : Finset ℤ, ∀ z ∉ S, (pN N).pmf z = 0 := fun N =>
    ⟨E N, fun z hz => by unfold pN condPMF; dsimp only; rw [if_neg hz]⟩
  have htn := countable_truncation_tendsto (fun _ : Fin n => p) (fun _ => hp)
    (fun _ => E) (fun _ => hmono) (fun _ => hcover) (fun _ => hpos)
  have htn1 := countable_truncation_tendsto (fun _ : Fin (n + 1) => p) (fun _ => hp)
    (fun _ => E) (fun _ => hmono) (fun _ => hcover) (fun _ => hpos)
  simp_rw [convFin_const_eq_convPow] at htn htn1
  have hmod_n := tendsto_map_zmod_entropy_of_tvDist (r := r) (fun N => (pN N).convPow n) (p.convPow n) htn.2
  have hmod_n1 := tendsto_map_zmod_entropy_of_tvDist (r := r) (fun N => (pN N).convPow (n + 1)) (p.convPow (n + 1)) htn1.2
  have htheta_tend : Tendsto (fun N => multiShiftTV n ((pN N).convPow (n + 1)) r)
      atTop (𝓝 (multiShiftTV n (p.convPow (n + 1)) r)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h2 : Tendsto (fun N => 2 * tvDist ((pN N).convPow (n + 1)) (p.convPow (n + 1))) atTop (𝓝 0) := by
      simpa [pN, tvDist, GroupPMF.tvDist] using htn1.2.const_mul 2
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h2 ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) (by unfold tvDist; exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)))] at hlt
    have habs_th : |multiShiftTV n ((pN N).convPow (n + 1)) r - multiShiftTV n (p.convPow (n + 1)) r| ≤
        2 * tvDist ((pN N).convPow (n + 1)) (p.convPow (n + 1)) := by
      unfold multiShiftTV
      rw [dif_pos hn, dif_pos hn]
      have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hle : (Finset.Icc 1 n).sup' hne
            (fun ℓ : ℕ => shiftTV (p.convPow (n + 1)) ((ℓ : ℤ) * (r : ℤ))) ≤
            (Finset.Icc 1 n).sup' hne
            (fun ℓ : ℕ => shiftTV ((pN N).convPow (n + 1)) ((ℓ : ℤ) * (r : ℤ))) +
            2 * tvDist ((pN N).convPow (n + 1)) (p.convPow (n + 1)) := by
          refine Finset.sup'_le hne _ fun ℓ hℓ => ?_
          have h1 := (abs_le.mp (abs_shiftTV_sub_le_two_tvDist ((pN N).convPow (n + 1)) (p.convPow (n + 1)) ((ℓ : ℤ) * (r : ℤ)))).1
          have h2 := Finset.le_sup' (f := fun ℓ : ℕ => shiftTV ((pN N).convPow (n + 1)) ((ℓ : ℤ) * (r : ℤ))) hℓ
          linarith
        linarith
      · have hle : (Finset.Icc 1 n).sup' hne
            (fun ℓ : ℕ => shiftTV ((pN N).convPow (n + 1)) ((ℓ : ℤ) * (r : ℤ))) ≤
            (Finset.Icc 1 n).sup' hne
            (fun ℓ : ℕ => shiftTV (p.convPow (n + 1)) ((ℓ : ℤ) * (r : ℤ))) +
            2 * tvDist ((pN N).convPow (n + 1)) (p.convPow (n + 1)) := by
          refine Finset.sup'_le hne _ fun ℓ hℓ => ?_
          have h1 := (abs_le.mp (abs_shiftTV_sub_le_two_tvDist ((pN N).convPow (n + 1)) (p.convPow (n + 1)) ((ℓ : ℤ) * (r : ℤ)))).2
          have h2 := Finset.le_sup' (f := fun ℓ : ℕ => shiftTV (p.convPow (n + 1)) ((ℓ : ℤ) * (r : ℤ))) hℓ
          linarith
        linarith
    exact lt_of_le_of_lt habs_th hlt
  have hLHS : Tendsto (fun N => bSeq n + ((((pN N).convPow (n + 1)).map (Int.cast : ℤ → ZMod r)).entropy -
      (((pN N).convPow n).map (Int.cast : ℤ → ZMod r)).entropy) -
      multiShiftTV n ((pN N).convPow (n + 1)) r * (irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n))
      atTop (𝓝 (bSeq n + (((p.convPow (n + 1)).map (Int.cast : ℤ → ZMod r)).entropy -
      ((p.convPow n).map (Int.cast : ℤ → ZMod r)).entropy) -
      multiShiftTV n (p.convPow (n + 1)) r * (irwinHallDiffEntropy (n + 1) - irwinHallDiffEntropy n))) :=
    (tendsto_const_nhds.add (hmod_n1.sub hmod_n)).sub (htheta_tend.mul tendsto_const_nhds)
  have hRHS : Tendsto (fun N => ((pN N).convPow (n + 1)).entropy - ((pN N).convPow n).entropy)
      atTop (𝓝 ((p.convPow (n + 1)).entropy - (p.convPow n).entropy)) := htn1.1.sub htn.1
  exact le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun N =>
    multi_shift_subgroup_transfer_finSupp (pN N) (hpN_supp N) n hn r hr)

end CellHybridAndTransfer

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
