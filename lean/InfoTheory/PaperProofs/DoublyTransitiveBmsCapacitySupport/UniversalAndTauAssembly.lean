import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.BiasedTalagrandAndTau
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.OneSidedIsoperimetry
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.MasterBoundAndTribes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorems 1(1b, 3, 4) and 3(1): ODE Amplification, Universal Block-MAP Threshold,
# Universal Minimum-Distance Constant, and `τ`-Distance Upgrade

Assembles:
- `transitive_ode_amplification` (Theorem 1(1b)): `θ(p) ≤ m^{-(e^{(1-δ)Γ(p, p₀)} - 1)}`.
- `universal_block_map_threshold` (Theorem 1(3a, b, c)): universal BEC/BMS block-MAP decay and
  zero-prefactor weight-enumerator collapse below `ε_blk(R)`.
- `universal_min_dist_bound` (Theorem 1(4)): `liminf d(C_m) / ln n_m ≥ α_dist(R)` and dual.
- `tau_distance_upgrade` (Theorem 3(1)): stretched-exponential BEC/BMS block-MAP decay and
  weight-enumerator collapse below `ε_blk(R, τ)` for polynomial-distance doubly transitive families.
-/

namespace InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity

open scoped BigOperators Classical
open Finset Filter Topology

/-! ## 1. Analytic Helpers for `tanh(u/2) / u`, `Gamma`, and `boolMean` -/

private noncomputable def tanhDiv (u : ℝ) : ℝ :=
  if u = 0 then (1 / 2 : ℝ) else Real.tanh (u / 2) / u

private lemma continuous_tanhDiv : Continuous tanhDiv := by
  rw [continuous_iff_continuousAt]; intro u
  by_cases hu : u = 0
  · subst hu
    have hd : HasDerivAt (fun x : ℝ => Real.tanh (x / 2)) (1 / 2) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).div_const 2
      have h2 : HasDerivAt Real.tanh 1 0 := by
        have hsc : HasDerivAt (fun x => Real.sinh x / Real.cosh x)
            ((Real.cosh 0 * Real.cosh 0 - Real.sinh 0 * Real.sinh 0) / Real.cosh 0 ^ 2) 0 :=
          (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne'
        have hfn : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
        rw [hfn]; simpa [Real.cosh_zero, Real.sinh_zero] using hsc
      have hcomp : HasDerivAt (Real.tanh ∘ fun x : ℝ => x / 2) (1 * (1 / 2)) 0 :=
        HasDerivAt.comp (0 : ℝ) (by simpa using h2 : HasDerivAt Real.tanh 1 ((0 : ℝ) / 2)) h1
      simpa [Function.comp_def] using hcomp
    have hlim := hd.tendsto_slope_zero
    rw [ContinuousAt, show tanhDiv 0 = 1 / 2 by simp [tanhDiv]]
    rw [Metric.tendsto_nhds_nhds]; intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    obtain ⟨δ, hδ, hlim'⟩ := hlim ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simpa [tanhDiv] using hε
    · unfold tanhDiv; rw [if_neg hx0]
      have := hlim' hx0 hx
      simpa [slope_def_field, Real.tanh_zero, div_eq_inv_mul] using this
  · have hcont_at : ContinuousAt (fun x : ℝ => Real.tanh (x / 2) / x) u := by
      have ht : Continuous (fun x : ℝ => Real.tanh (x / 2)) := by
        have : (fun x : ℝ => Real.tanh (x / 2)) = fun x => Real.sinh (x / 2) / Real.cosh (x / 2) :=
          funext fun x => Real.tanh_eq_sinh_div_cosh (x / 2)
        rw [this]
        exact (Real.continuous_sinh.comp (continuous_id.div_const 2)).div
          (Real.continuous_cosh.comp (continuous_id.div_const 2))
          (fun x => (Real.cosh_pos _).ne')
      exact ht.continuousAt.div continuousAt_id hu
    refine hcont_at.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hu] with x hx
    simp [tanhDiv, hx]

private lemma integral_tanhDiv_eq (c d : ℝ) :
    ∫ u in c..d, tanhDiv u = ∫ u in c..d, Real.tanh (u / 2) / u := by
  apply intervalIntegral.integral_congr_ae
  have hne0 : ∀ᵐ u ∂MeasureTheory.volume, u ≠ (0 : ℝ) := by rw [MeasureTheory.ae_iff]; simp
  filter_upwards [hne0] with u hu _
  simp [tanhDiv, hu]

private lemma tanh_log_ratio {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Real.tanh (Real.log ((1 - s) / s) / 2) = 1 - 2 * s := by
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp1 : Real.exp (Real.log ((1 - s) / s) / 2) = Real.sqrt ((1 - s) / s) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos h1ms hs0)]; ring_nf
  have hexp2 : Real.exp (-(Real.log ((1 - s) / s) / 2)) = (Real.sqrt ((1 - s) / s))⁻¹ := by
    rw [Real.exp_neg, hexp1]
  rw [hexp1, hexp2]
  set r := Real.sqrt ((1 - s) / s)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos h1ms hs0)
  have hr_sq : r ^ 2 = (1 - s) / s := Real.sq_sqrt (div_pos h1ms hs0).le
  have hrat : (r - r⁻¹) / 2 / ((r + r⁻¹) / 2) = (r ^ 2 - 1) / (r ^ 2 + 1) := by
    field_simp [hr_pos.ne']
  rw [hrat, hr_sq]
  field_simp [hs0.ne']; ring

private lemma hasDerivAt_Gamma_right {p s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun t => Gamma p t) (1 / (s * (1 - s) * C_LS s)) s := by
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  let ufun : ℝ → ℝ := fun t => Real.log ((1 - t) / t)
  have hu_deriv : HasDerivAt ufun (-1 / (s * (1 - s))) s := by
    have hdiv : HasDerivAt (fun t : ℝ => (1 - t) / t) (-1 / s ^ 2) s := by
      have hnum : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
        simpa only [zero_sub] using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
      convert hnum.div (hasDerivAt_id' s) hs0.ne' using 1
      field_simp [hs0.ne']; ring
    convert hdiv.log (div_pos h1ms hs0).ne' using 1
    field_simp [hs0.ne', h1ms.ne']
  have hint_deriv : HasDerivAt (fun z => -∫ v in ufun p..z, tanhDiv v) (-tanhDiv (ufun s)) (ufun s) :=
    (intervalIntegral.integral_hasDerivAt_right (continuous_tanhDiv.intervalIntegrable _ _)
      (continuous_tanhDiv.stronglyMeasurableAtFilter _ _) continuous_tanhDiv.continuousAt).neg
  have hcomp : HasDerivAt (fun t => -∫ v in ufun p..ufun t, tanhDiv v)
      (-tanhDiv (ufun s) * (-1 / (s * (1 - s)))) s :=
    hint_deriv.comp s hu_deriv
  have hG_eq : (fun t => -∫ v in ufun p..ufun t, tanhDiv v) = fun t => Gamma p t := by
    funext t; rw [← intervalIntegral.integral_symm, integral_tanhDiv_eq]; rfl
  rw [hG_eq] at hcomp
  have hval : -tanhDiv (ufun s) * (-1 / (s * (1 - s))) = 1 / (s * (1 - s) * C_LS s) := by
    by_cases hhalf : s = 1 / 2
    · subst hhalf
      have hu0 : ufun (1 / 2) = 0 := by dsimp [ufun]; norm_num
      rw [hu0]; simp [tanhDiv, C_LS]; norm_num
    · have hu_ne : ufun s ≠ 0 := by
        dsimp [ufun]; intro h0
        have h1 : (1 - s) / s = 1 := by
          have := congr_arg Real.exp h0
          rwa [Real.exp_log (div_pos h1ms hs0), Real.exp_zero] at this
        have : 1 - s = s := (div_eq_one_iff_eq hs0.ne').mp h1
        exact hhalf (by linarith)
      simp only [tanhDiv, if_neg hu_ne, ufun, tanh_log_ratio hs0 hs1, C_LS, if_neg hhalf]
      have h12s : 1 - 2 * s ≠ 0 := fun h0 => hhalf (by linarith)
      field_simp [hs0.ne', h1ms.ne', h12s, hu_ne]
  rwa [hval] at hcomp

private lemma continuousAt_Gamma_pair {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    ContinuousAt (fun p : ℝ × ℝ => Gamma p.1 p.2) (a, b) := by
  have hF : Continuous (fun z : ℝ => ∫ v in (0 : ℝ)..z, tanhDiv v) :=
    intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
      (fun x y => continuous_tanhDiv.intervalIntegrable (μ := MeasureTheory.volume) x y) 0
  have hG_eq : (fun p : ℝ × ℝ => Gamma p.1 p.2) =
      fun p => (∫ v in (0 : ℝ)..Real.log ((1 - p.1) / p.1), tanhDiv v) -
               (∫ v in (0 : ℝ)..Real.log ((1 - p.2) / p.2), tanhDiv v) := by
    funext p; unfold Gamma
    rw [← integral_tanhDiv_eq]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (continuous_tanhDiv.intervalIntegrable (μ := MeasureTheory.volume) (Real.log ((1 - p.2) / p.2)) 0)
      (continuous_tanhDiv.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.log ((1 - p.1) / p.1)))
    rw [← h1, intervalIntegral.integral_symm (0 : ℝ) (Real.log ((1 - p.2) / p.2))]
    ring
  rw [hG_eq]
  have hu1 : ContinuousAt (fun p : ℝ × ℝ => Real.log ((1 - p.1) / p.1)) (a, b) :=
    ((continuousAt_const.sub continuousAt_fst).div continuousAt_fst ha0.ne').log
      (div_pos (sub_pos.mpr ha1) ha0).ne'
  have hu2 : ContinuousAt (fun p : ℝ × ℝ => Real.log ((1 - p.2) / p.2)) (a, b) :=
    ((continuousAt_const.sub continuousAt_snd).div continuousAt_snd hb0.ne').log
      (div_pos (sub_pos.mpr hb1) hb0).ne'
  exact (hF.continuousAt.comp hu1).sub (hF.continuousAt.comp hu2)

lemma Gamma_pos {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) : 0 < Gamma a b := by
  have hmono : StrictMonoOn (fun t => Gamma a t) (Set.Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    · exact fun s hs => (hasDerivAt_Gamma_right (lt_of_lt_of_le ha0 hs.1) (lt_of_le_of_lt hs.2 hb1)).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := lt_trans ha0 hs.1
      have hs1 : s < 1 := lt_trans hs.2 hb1
      rw [(hasDerivAt_Gamma_right hs0 hs1).deriv]
      exact div_pos one_pos (mul_pos (mul_pos hs0 (sub_pos.mpr hs1)) (C_LS_pos hs0 hs1))
  have h0 : Gamma a a = 0 := by unfold Gamma; simp
  rw [← h0]
  exact hmono (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab

lemma boolMean_pos_of_nonconst {m : ℕ} {f : (Fin m → Bool) → Bool}
    (h0 : f (fun _ => false) = false) (h1 : f (fun _ => true) = true)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < boolMean f p ∧ boolMean f p < 1 := by
  have hbp_pos : ∀ x : Fin m → Bool, 0 < bernoulliProb p x := fun x =>
    Finset.prod_pos fun i _ => by cases x i <;> simp [hp0, sub_pos.mpr hp1]
  have hsum1 : ∑ x : Fin m → Bool, bernoulliProb p x = 1 := by
    have h := muExpect_const (m := m) p (1 : ℝ)
    simpa [muExpect] using h
  constructor
  · unfold boolMean muExpect
    calc (0 : ℝ) < bernoulliProb p (fun _ => true) * boolToReal (f (fun _ => true)) := by
          rw [h1]; simp [boolToReal, hbp_pos]
      _ ≤ ∑ x : Fin m → Bool, bernoulliProb p x * boolToReal (f x) :=
          Finset.single_le_sum (fun x _ => mul_nonneg (hbp_pos x).le (by cases f x <;> simp [boolToReal]))
            (Finset.mem_univ _)
  · unfold boolMean muExpect
    have hlt : ∑ x : Fin m → Bool, bernoulliProb p x * boolToReal (f x) <
        ∑ x : Fin m → Bool, bernoulliProb p x := by
      apply Finset.sum_lt_sum
      · intro x _
        have hle1 : boolToReal (f x) ≤ 1 := by cases f x <;> simp [boolToReal]
        nlinarith [hbp_pos x]
      · refine ⟨fun _ => false, Finset.mem_univ _, ?_⟩
        rw [h0]; simp [boolToReal, hbp_pos]
    linarith [hlt, hsum1]

lemma influence_eq_of_transitive {m : ℕ} {f : (Fin m → Bool) → Bool}
    (hf_tr : IsTransitiveBool f) (p : ℝ) (i k : Fin m) :
    influence f i p = influence f k p := by
  obtain ⟨G, hG_tr, hG_inv⟩ := hf_tr
  obtain ⟨π, hπG, hπik⟩ := hG_tr i k
  have hπ := hG_inv π hπG
  unfold influence muExpect
  refine Finset.sum_bij (fun x _ => fun r => x (π.symm r)) (fun _ _ => Finset.mem_univ _)
    (fun x _ y _ hxy => by funext r; have := congr_fun hxy (π r); simpa using this)
    (fun y _ => ⟨fun r => y (π r), Finset.mem_univ _, by funext r; simp⟩) ?_
  intro x _
  congr 1
  · unfold bernoulliProb
    exact (Equiv.prod_comp π.symm (fun r => if x r then p else 1 - p)).symm
  · dsimp only
    have hT : f (setCoord (fun r => x (π.symm r)) k true) = f (setCoord x i true) := by
      rw [← hπ (setCoord x i true)]
      congr 1; funext r
      by_cases hr : r = k
      · subst hr; simp [setCoord, ← hπik]
      · have hne : π.symm r ≠ i := fun h => hr (by rw [← hπik, ← h, Equiv.apply_symm_apply])
        simp [setCoord, hr, hne]
    have hF : f (setCoord (fun r => x (π.symm r)) k false) = f (setCoord x i false) := by
      rw [← hπ (setCoord x i false)]
      congr 1; funext r
      by_cases hr : r = k
      · subst hr; simp [setCoord, ← hπik]
      · have hne : π.symm r ≠ i := fun h => hr (by rw [← hπik, ← h, Equiv.apply_symm_apply])
        simp [setCoord, hr, hne]
    rw [hT, hF]

/-- For a non-constant monotone transitive function on `m ≥ 2` coordinates, every coordinate
influence satisfies `0 < I_j(p) < 1` on `(0, 1)`. -/
lemma influence_pos_lt_one_of_transitive {m : ℕ} (hm : 2 ≤ m) {f : (Fin m → Bool) → Bool}
    (hf_mon : MonotoneBool f) (hf_tr : IsTransitiveBool f)
    (h0 : f (fun _ => false) = false) (h1 : f (fun _ => true) = true)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (j : Fin m) :
    0 < influence f j p ∧ influence f j p < 1 := by
  have hbp_pos : ∀ x : Fin m → Bool, 0 < bernoulliProb p x := fun x =>
    Finset.prod_pos fun i _ => by cases x i <;> simp [hp0, sub_pos.mpr hp1]
  have hI_eq := influence_eq_of_transitive hf_tr p
  have hsum_pos : 0 < ∑ i : Fin m, influence f i p := by
    have hex : ∃ (i : Fin m) (x : Fin m → Bool), discreteDeriv f i x = 1 := by
      let v : ℕ → (Fin m → Bool) := fun k r => decide (r.1 < k)
      have hv0 : f (v 0) = false := by
        have : v 0 = fun _ => false := funext fun r => by simp [v]
        rw [this, h0]
      have hvm : f (v m) = true := by
        have : v m = fun _ => true := funext fun r => decide_eq_true r.2
        rw [this, h1]
      have hex_step : ∃ k < m, f (v k) = false ∧ f (v (k + 1)) = true := by
        by_contra hall; push Not at hall
        have hfalse : ∀ k ≤ m, f (v k) = false := by
          intro k hk
          induction k with
          | zero => exact hv0
          | succ k ih => exact Bool.eq_false_iff.mpr (hall k (by omega) (ih (by omega)))
        exact Bool.false_ne_true ((hfalse m le_rfl).symm.trans hvm)
      obtain ⟨k, hkm, hfk, hfk1⟩ := hex_step
      refine ⟨⟨k, hkm⟩, v k, ?_⟩
      unfold discreteDeriv
      have hsetF : setCoord (v k) ⟨k, hkm⟩ false = v k := by
        funext r; by_cases hr : r = ⟨k, hkm⟩
        · subst hr; simp [setCoord, v]
        · simp [setCoord, hr]
      have hsetT : setCoord (v k) ⟨k, hkm⟩ true = v (k + 1) := by
        funext r; by_cases hr : r = ⟨k, hkm⟩
        · subst hr; simp [setCoord, v]
        · dsimp only [setCoord, v]
          rw [Function.update_of_ne hr]
          have hrne : r.1 ≠ k := fun h => hr (Fin.ext h)
          exact decide_eq_decide.mpr (by omega)
      rw [hsetT, hsetF, hfk1, hfk]; simp [boolToReal]
    obtain ⟨i, x, hix⟩ := hex
    have hi_pos : 0 < influence f i p := by
      have hne_x : f (setCoord x i true) ≠ f (setCoord x i false) := by
        unfold discreteDeriv at hix
        intro heq; rw [heq, sub_self] at hix; norm_num at hix
      unfold influence muExpect
      have hnn_term : ∀ y : Fin m → Bool,
          0 ≤ bernoulliProb p y * (if f (setCoord y i true) ≠ f (setCoord y i false) then (1 : ℝ) else 0) :=
        fun y => mul_nonneg (hbp_pos y).le (by split_ifs <;> norm_num)
      calc (0 : ℝ) < bernoulliProb p x * (if f (setCoord x i true) ≠ f (setCoord x i false) then (1 : ℝ) else 0) := by
            rw [if_pos hne_x, mul_one]; exact hbp_pos x
        _ ≤ ∑ y : Fin m → Bool,
              bernoulliProb p y * (if f (setCoord y i true) ≠ f (setCoord y i false) then (1 : ℝ) else 0) :=
            Finset.single_le_sum (fun y _ => hnn_term y) (Finset.mem_univ x)
    calc (0 : ℝ) < influence f i p := hi_pos
      _ ≤ ∑ k : Fin m, influence f k p :=
          Finset.single_le_sum (f := fun k => influence f k p)
            (fun k _ => by rw [hI_eq k i]; exact hi_pos.le) (Finset.mem_univ i)
  have hI_pos : 0 < influence f j p := by
    have hsum : ∑ i : Fin m, influence f i p = (m : ℝ) * influence f j p := by
      rw [Finset.sum_congr rfl fun i _ => hI_eq i j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    rw [hsum] at hsum_pos
    exact pos_of_mul_pos_right hsum_pos (by positivity)
  have hI_lt1 : influence f j p < 1 := by
    by_contra hge; push Not at hge
    have hsum1 : ∑ x : Fin m → Bool, bernoulliProb p x = 1 := by
      simpa [muExpect] using muExpect_const (m := m) p (1 : ℝ)
    have hall1 : ∀ x : Fin m → Bool, f (setCoord x j true) ≠ f (setCoord x j false) := by
      intro x
      by_contra heq
      have hsum_lt : influence f j p < 1 := by
        unfold influence muExpect
        calc ∑ y : Fin m → Bool, bernoulliProb p y * (if f (setCoord y j true) ≠ f (setCoord y j false) then (1 : ℝ) else 0)
            < ∑ y : Fin m → Bool, bernoulliProb p y :=
              Finset.sum_lt_sum (fun y _ => by split_ifs <;> nlinarith [hbp_pos y])
                ⟨x, Finset.mem_univ x, by simp [heq, hbp_pos x]⟩
          _ = 1 := hsum1
      linarith
    let k : Fin m := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hkj : k ≠ j := by
      dsimp [k]; split_ifs with h
      · intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
      · intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
    let ek : Fin m → Bool := fun r => decide (r = k)
    have hfk_false : f ek = false := by
      have h1' := hall1 ek
      have hsetF : setCoord ek j false = ek := by
        funext r; by_cases hr : r = j
        · subst hr; simp [setCoord, ek, hkj.symm]
        · simp [setCoord, hr]
      rw [hsetF] at h1'
      have hle : f ek = true → f (setCoord ek j true) = true :=
        hf_mon ek (setCoord ek j true) (fun r hr => by by_cases hri : r = j; subst hri; simp [setCoord]; simpa [setCoord, hri] using hr)
      cases hfek : f ek
      · rfl
      · exfalso; exact h1' ((hle hfek).trans hfek.symm)
    have hfj_true : f (fun r => decide (r = j)) = true := by
      have h1' := hall1 (fun _ => false)
      have hsetT : setCoord (fun _ => false) j true = fun r => decide (r = j) := by
        funext r; by_cases hr : r = j <;> simp [setCoord, hr]
      have hsetF : setCoord (fun _ => false) j false = fun _ => false := by
        funext r; by_cases hr : r = j <;> simp [setCoord, hr]
      rw [hsetT, hsetF, h0] at h1'
      exact Bool.eq_true_of_not_eq_false h1'
    obtain ⟨G, hG_tr, hG_inv⟩ := hf_tr
    obtain ⟨π, hπG, hπjk⟩ := hG_tr j k
    have hact : (fun r => (fun s => decide (s = j)) (π.symm r)) = ek := by
      funext r; simp only [ek, decide_eq_decide]
      rw [← hπjk]; exact Equiv.symm_apply_eq π
    have heq := hG_inv π hπG (fun s => decide (s = j))
    rw [hact, hfk_false, hfj_true] at heq
    exact Bool.false_ne_true heq
  exact ⟨hI_pos, hI_lt1⟩

/-! ## 2. Theorem 1(1b): Transitive Log-Odds ODE Amplification -/

/-- **Theorem 1(1b)** (`thm:universal`, Part 1): Transitive log-odds ODE amplification. -/
theorem transitive_ode_amplification (hHC : TwoPointHypercontractivity)
    {p p₀ δ : ℝ} (hp0 : 0 < p) (hpp₀ : p < p₀) (hp₀1 : p₀ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ}, m₀ ≤ m →
      ∀ {f : (Fin m → Bool) → Bool},
        MonotoneBool f → IsTransitiveBool f →
        f (fun _ => false) = false → f (fun _ => true) = true →
        boolMean f p₀ ≤ 1 / 2 →
        boolMean f p ≤ (m : ℝ) ^ (-(Real.exp ((1 - δ) * Gamma p p₀) - 1)) := by
  set c_min := min (p * (1 - p)) (p₀ * (1 - p₀))
  have hc_min_pos : 0 < c_min := lt_min (mul_pos hp0 (sub_pos.mpr (lt_trans hpp₀ hp₀1)))
    (mul_pos (lt_trans hp0 hpp₀) (sub_pos.mpr hp₀1))
  set M := 1 / (2 * c_min)
  have hM_pos : 0 < M := by positivity
  have hlim_ratio : Tendsto (fun m : ℕ => M * Real.log (m : ℝ) / (m : ℝ) ^ δ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ δ) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hδ0).tendsto_div_nhds_zero
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul M
    simpa [mul_div_assoc] using h2
  have hlim_pow : Tendsto (fun m : ℕ => δ * (m : ℝ) ^ δ) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hδ0
      ((tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop)
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (hlim_ratio.eventually (ge_mem_nhds zero_lt_one))
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp (hlim_pow.eventually (Filter.eventually_ge_atTop M))
  refine ⟨max 2 (max m₁ m₂), le_max_left _ _, ?_⟩
  intro m hm f hf_mon hf_tr hf0 hf1 hθp₀
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_δ_pos : 0 < (m : ℝ) ^ δ := Real.rpow_pos_of_pos hm_pos δ
  have hM_ln : M * Real.log (m : ℝ) ≤ (m : ℝ) ^ δ := by
    have h := hm₁ m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
    rwa [div_le_one hm_δ_pos] at h
  have hM_δ : M ≤ δ * (m : ℝ) ^ δ :=
    hm₂ m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
  let θ : ℝ → ℝ := fun s => boolMean f s
  let y : ℝ → ℝ := fun s => Real.log ((1 - θ s) / θ s)
  let H : ℝ → ℝ := fun s => Real.log (Real.log (m : ℝ) + y s)
  have hθ_deriv : ∀ s : ℝ, HasDerivAt θ (∑ j : Fin m, influence f j s) s :=
    fun s => hasDerivAt_boolMean_russo hf_mon s
  have hθ_bounds : ∀ s ∈ Set.Icc p p₀, 0 < θ s ∧ θ s < 1 := fun s hs =>
    boolMean_pos_of_nonconst hf0 hf1 (lt_of_lt_of_le hp0 hs.1) (lt_of_le_of_lt hs.2 hp₀1)
  have hθ_mono : ∀ s ∈ Set.Icc p p₀, θ s ≤ 1 / 2 := by
    intro s hs
    have hle : θ s ≤ θ p₀ := by
      by_cases hsp : s = p₀
      · subst hsp; exact le_rfl
      · have hlt : s < p₀ := lt_of_le_of_ne hs.2 hsp
        have hmono : MonotoneOn θ (Set.Icc s p₀) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc s p₀)
          · exact fun t _ => (hθ_deriv t).continuousAt.continuousWithinAt
          · exact fun t _ => (hθ_deriv t).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            rw [(hθ_deriv t).deriv]
            have ht0 : 0 < t := lt_of_lt_of_le hp0 (le_trans hs.1 ht.1.le)
            have ht1 : t < 1 := lt_trans ht.2 hp₀1
            exact Finset.sum_nonneg fun j _ =>
              (influence_pos_lt_one_of_transitive hm2 hf_mon hf_tr hf0 hf1 ht0 ht1 j).1.le
        exact hmono (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt.le
    exact le_trans hle hθp₀
  have hy_nn : ∀ s ∈ Set.Icc p p₀, 0 ≤ y s := fun s hs => by
    have h1 := hθ_bounds s hs
    have h2 := hθ_mono s hs
    exact Real.log_nonneg ((one_le_div h1.1).mpr (by linarith))
  have hlnm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  let g : ℝ → ℝ := fun s => 1 / (s * (1 - s) * C_LS s)
  have hdiff_ineq : ∀ s ∈ Set.Icc p p₀,
      ∃ dH : ℝ, HasDerivAt H dH s ∧ dH ≤ -((1 - δ) * g s) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hp0 hs.1
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 hp₀1
    have hθb := hθ_bounds s hs
    have hθ0 : 0 < θ s := hθb.1
    have hθ1 : θ s < 1 := hθb.2
    have h1mθ : 0 < 1 - θ s := sub_pos.mpr hθ1
    have hy0 : 0 ≤ y s := hy_nn s hs
    have hdenom_pos : 0 < Real.log (m : ℝ) + y s := by linarith
    set θ' := ∑ j : Fin m, influence f j s
    have hθ'_pos : 0 < θ' := Finset.sum_pos
      (fun j _ => (influence_pos_lt_one_of_transitive hm2 hf_mon hf_tr hf0 hf1 hs0 hs1 j).1)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hy_deriv : HasDerivAt y (-θ' / (θ s * (1 - θ s))) s := by
      have hnum : HasDerivAt (fun t => 1 - θ t) (-θ') s := by
        simpa only [zero_sub] using (hasDerivAt_const s (1 : ℝ)).fun_sub (hθ_deriv s)
      have hq := hnum.div (hθ_deriv s) hθ0.ne'
      have hlog := hq.log (div_pos h1mθ hθ0).ne'
      convert hlog using 1
      simp only [Pi.div_apply]
      field_simp [hθ0.ne', h1mθ.ne']; ring
    have hH_deriv : HasDerivAt H ((-θ' / (θ s * (1 - θ s))) / (Real.log (m : ℝ) + y s)) s := by
      have hadd : HasDerivAt (fun t => Real.log (m : ℝ) + y t) (-θ' / (θ s * (1 - θ s))) s := by
        simpa using (hasDerivAt_const s (Real.log (m : ℝ))).fun_add hy_deriv
      exact hadd.log hdenom_pos.ne'
    refine ⟨(-θ' / (θ s * (1 - θ s))) / (Real.log (m : ℝ) + y s), hH_deriv, ?_⟩
    set neg_y' := θ' / (θ s * (1 - θ s))
    have hneg_y'_pos : 0 < neg_y' := div_pos hθ'_pos (mul_pos hθ0 h1mθ)
    have hgs_le_M : g s ≤ M := by
      dsimp [g, M]
      have hC2 : 2 ≤ C_LS s := two_le_C_LS hs0 hs1
      have hquad : c_min ≤ s * (1 - s) := by
        have hlin : (p₀ - p) * (s * (1 - s)) =
            (p₀ - s) * (p * (1 - p)) + (s - p) * (p₀ * (1 - p₀)) + (p₀ - p) * (s - p) * (p₀ - s) := by ring
        have hmin1 : c_min ≤ p * (1 - p) := min_le_left _ _
        have hmin2 : c_min ≤ p₀ * (1 - p₀) := min_le_right _ _
        have hge : (p₀ - p) * c_min ≤ (p₀ - p) * (s * (1 - s)) := by
          rw [hlin]
          have h1 : (p₀ - s) * c_min ≤ (p₀ - s) * (p * (1 - p)) :=
            mul_le_mul_of_nonneg_left hmin1 (sub_nonneg.mpr hs.2)
          have h2 : (s - p) * c_min ≤ (s - p) * (p₀ * (1 - p₀)) :=
            mul_le_mul_of_nonneg_left hmin2 (sub_nonneg.mpr hs.1)
          have h3 : 0 ≤ (p₀ - p) * (s - p) * (p₀ - s) :=
            mul_nonneg (mul_nonneg (sub_pos.mpr hpp₀).le (sub_nonneg.mpr hs.1)) (sub_nonneg.mpr hs.2)
          linarith
        exact le_of_mul_le_mul_left hge (sub_pos.mpr hpp₀)
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_pos hs0 (sub_pos.mpr hs1)]
    have hmain : (1 - δ) * g s * (Real.log (m : ℝ) + y s) ≤ neg_y' := by
      by_cases hcase : neg_y' ≤ (m : ℝ) ^ δ * Real.exp (δ * y s)
      · have hI_all := fun j : Fin m =>
          influence_pos_lt_one_of_transitive hm2 hf_mon hf_tr hf0 hf1 hs0 hs1 j
        have htal := biased_talagrand_explicit hHC hs0 hs1 hf_mon hI_all
        have hI_eq_j : ∀ j : Fin m, influence f j s = θ' / (m : ℝ) := fun j => by
          have hsum : θ' = (m : ℝ) * influence f j s := by
            dsimp [θ']
            rw [Finset.sum_congr rfl fun i _ => influence_eq_of_transitive hf_tr s i j,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hsum, mul_div_cancel_left₀ _ hm_pos.ne']
        have hvar_eq : muVar s (fun x => boolToReal (f x)) = θ s * (1 - θ s) := by
          unfold muVar muExpect
          have hsum1 : ∑ x : Fin m → Bool, bernoulliProb s x = 1 := by
            simpa [muExpect] using muExpect_const (m := m) s (1 : ℝ)
          have hsq : ∑ x : Fin m → Bool, bernoulliProb s x * boolToReal (f x) ^ 2 = θ s := by
            unfold θ boolMean muExpect
            refine Finset.sum_congr rfl fun x _ => ?_
            cases hfx : f x <;> simp [hfx, boolToReal]
          have hexp : ∑ x : Fin m → Bool, bernoulliProb s x * (boolToReal (f x) - θ s) ^ 2 =
              (∑ x : Fin m → Bool, bernoulliProb s x * boolToReal (f x) ^ 2) -
              2 * θ s * (∑ x : Fin m → Bool, bernoulliProb s x * boolToReal (f x)) +
              θ s ^ 2 * (∑ x : Fin m → Bool, bernoulliProb s x) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          change ∑ x : Fin m → Bool, bernoulliProb s x * (boolToReal (f x) - θ s) ^ 2 = θ s * (1 - θ s)
          rw [hexp, hsq, hsum1]
          change θ s - 2 * θ s * θ s + θ s ^ 2 * 1 = θ s * (1 - θ s)
          ring
        rw [hvar_eq] at htal
        set I := θ' / (m : ℝ)
        have hI0 : 0 < I := div_pos hθ'_pos hm_pos
        have hI1 : I < 1 := by
          have := (hI_all ⟨0, by omega⟩).2; rwa [hI_eq_j ⟨0, by omega⟩] at this
        have hlogI_pos : 0 < Real.log (1 / I) := Real.log_pos ((one_lt_div hI0).mpr hI1)
        have hsum_tal : ∑ j : Fin m, influence f j s / Real.log (1 / influence f j s) =
            θ' / Real.log (1 / I) := by
          simp_rw [hI_eq_j]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [I]; field_simp [hm_pos.ne']
        rw [hsum_tal] at htal
        have hg_log : g s * Real.log (1 / I) ≤ neg_y' := by
          have hCpos : 0 < s * (1 - s) * C_LS s := mul_pos (mul_pos hs0 (sub_pos.mpr hs1)) (C_LS_pos hs0 hs1)
          have hprod_le : θ s * (1 - θ s) * Real.log (1 / I) ≤ s * (1 - s) * C_LS s * θ' := by
            have h1 := mul_le_mul_of_nonneg_right htal hlogI_pos.le
            have h2 : s * (1 - s) * C_LS s * (θ' / Real.log (1 / I)) * Real.log (1 / I) =
                s * (1 - s) * C_LS s * θ' := by field_simp [hlogI_pos.ne']
            linarith
          dsimp [g, neg_y']
          rw [one_div_mul_eq_div, div_le_div_iff₀ hCpos (mul_pos hθ0 h1mθ)]
          linarith
        have hθprod_le : θ s * (1 - θ s) ≤ Real.exp (-y s) := by
          have hexp : Real.exp (-y s) = θ s / (1 - θ s) := by
            dsimp [y]; rw [Real.exp_neg, Real.exp_log (div_pos h1mθ hθ0), inv_div]
          rw [hexp, le_div_iff₀ h1mθ]
          have hsq1 : (1 - θ s) * (1 - θ s) ≤ 1 := by nlinarith
          nlinarith
        have h1divI : (m : ℝ) * Real.exp (y s) / neg_y' ≤ 1 / I := by
          have h3 : Real.exp (y s) * (θ s * (1 - θ s)) ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hθprod_le (Real.exp_pos (y s)).le
            rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
          dsimp [I, neg_y']
          rw [one_div_div, div_le_div_iff₀ (div_pos hθ'_pos (mul_pos hθ0 h1mθ)) hθ'_pos]
          have h4 : (m : ℝ) * (θ' / (θ s * (1 - θ s))) = (m : ℝ) * θ' / (θ s * (1 - θ s)) := by ring
          rw [h4, le_div_iff₀ (mul_pos hθ0 h1mθ)]
          nlinarith [mul_pos hm_pos hθ'_pos]
        have hlog_ge : (1 - δ) * (Real.log (m : ℝ) + y s) ≤ Real.log (1 / I) := by
          have h1 : Real.log ((m : ℝ) * Real.exp (y s) / neg_y') ≤ Real.log (1 / I) :=
            Real.log_le_log (by positivity) h1divI
          rw [Real.log_div (by positivity) hneg_y'_pos.ne',
              Real.log_mul hm_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
          have hlog_ny : Real.log neg_y' ≤ δ * (Real.log (m : ℝ) + y s) := by
            have h2 := Real.log_le_log hneg_y'_pos hcase
            rw [Real.log_mul hm_δ_pos.ne' (Real.exp_pos _).ne',
                Real.log_rpow hm_pos, Real.log_exp] at h2
            linarith
          linarith
        have hgs_pos : 0 < g s := div_pos one_pos (mul_pos (mul_pos hs0 (sub_pos.mpr hs1)) (C_LS_pos hs0 hs1))
        calc (1 - δ) * g s * (Real.log (m : ℝ) + y s)
            = g s * ((1 - δ) * (Real.log (m : ℝ) + y s)) := by ring
          _ ≤ g s * Real.log (1 / I) := mul_le_mul_of_nonneg_left hlog_ge hgs_pos.le
          _ ≤ neg_y' := hg_log
      · push Not at hcase
        have hexp_ge : 1 + δ * y s ≤ Real.exp (δ * y s) := by linarith [Real.add_one_le_exp (δ * y s)]
        have h1 : M * (Real.log (m : ℝ) + y s) ≤ (m : ℝ) ^ δ * (1 + δ * y s) := by
          nlinarith [hM_ln, hM_δ, hy0]
        have h2 : (m : ℝ) ^ δ * (1 + δ * y s) ≤ (m : ℝ) ^ δ * Real.exp (δ * y s) :=
          mul_le_mul_of_nonneg_left hexp_ge hm_δ_pos.le
        have h3 : (1 - δ) * g s * (Real.log (m : ℝ) + y s) ≤ M * (Real.log (m : ℝ) + y s) := by
          have hgs_nn : 0 ≤ g s := (div_pos one_pos (mul_pos (mul_pos hs0 (sub_pos.mpr hs1)) (C_LS_pos hs0 hs1))).le
          have h1mδ : (1 - δ) * g s ≤ M := by nlinarith [hgs_le_M, hgs_nn, hδ0]
          exact mul_le_mul_of_nonneg_right h1mδ hdenom_pos.le
        linarith
    have : (-θ' / (θ s * (1 - θ s))) / (Real.log (m : ℝ) + y s) = -neg_y' / (Real.log (m : ℝ) + y s) := by
      dsimp [neg_y']; ring
    rw [this, neg_div, neg_le_neg_iff]
    exact (le_div_iff₀ hdenom_pos).mpr hmain
  let G : ℝ → ℝ := fun s => H s + (1 - δ) * Gamma p s
  have hG_anti : AntitoneOn G (Set.Icc p p₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc p p₀)
    · intro s hs
      obtain ⟨dH, hdH, _⟩ := hdiff_ineq s hs
      exact (hdH.fun_add ((hasDerivAt_Gamma_right (lt_of_lt_of_le hp0 hs.1) (lt_of_le_of_lt hs.2 hp₀1)).const_mul (1 - δ))).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨dH, hdH, _⟩ := hdiff_ineq s (Set.Ioo_subset_Icc_self hs)
      exact (hdH.fun_add ((hasDerivAt_Gamma_right (lt_trans hp0 hs.1) (lt_trans hs.2 hp₀1)).const_mul (1 - δ))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨dH, hdH, hdH_le⟩ := hdiff_ineq s (Set.Ioo_subset_Icc_self hs)
      have hG' := hdH.fun_add ((hasDerivAt_Gamma_right (p := p) (lt_trans hp0 hs.1) (lt_trans hs.2 hp₀1)).const_mul (1 - δ))
      rw [hG'.deriv]; linarith
  have hGp : G p₀ ≤ G p := hG_anti (Set.left_mem_Icc.mpr hpp₀.le) (Set.right_mem_Icc.mpr hpp₀.le) hpp₀.le
  have hGamma_pp : Gamma p p = 0 := by unfold Gamma; simp
  have hH_ge : H p₀ + (1 - δ) * Gamma p p₀ ≤ H p := by
    dsimp [G] at hGp; rw [hGamma_pp, mul_zero, add_zero] at hGp; exact hGp
  have hlnm_y0 : Real.log (m : ℝ) ≤ Real.log (m : ℝ) + y p₀ := by linarith [hy_nn p₀ (Set.right_mem_Icc.mpr hpp₀.le)]
  have hexp_H : (Real.log (m : ℝ) + y p₀) * Real.exp ((1 - δ) * Gamma p p₀) ≤ Real.log (m : ℝ) + y p := by
    have h1 := Real.exp_le_exp.mpr hH_ge
    rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by linarith [hy_nn p (Set.left_mem_Icc.mpr hpp₀.le)])] at h1
    exact h1
  have hyp_ge : (Real.exp ((1 - δ) * Gamma p p₀) - 1) * Real.log (m : ℝ) ≤ y p := by
    have h2 : Real.log (m : ℝ) * Real.exp ((1 - δ) * Gamma p p₀) ≤ Real.log (m : ℝ) + y p := by
      calc Real.log (m : ℝ) * Real.exp ((1 - δ) * Gamma p p₀)
          ≤ (Real.log (m : ℝ) + y p₀) * Real.exp ((1 - δ) * Gamma p p₀) :=
            mul_le_mul_of_nonneg_right hlnm_y0 (Real.exp_pos _).le
        _ ≤ Real.log (m : ℝ) + y p := hexp_H
    linarith
  have hθp_le : θ p ≤ Real.exp (-y p) := by
    have hθb := hθ_bounds p (Set.left_mem_Icc.mpr hpp₀.le)
    have hexp : Real.exp (-y p) = θ p / (1 - θ p) := by
      dsimp [y]; rw [Real.exp_neg, Real.exp_log (div_pos (sub_pos.mpr hθb.2) hθb.1), inv_div]
    rw [hexp, le_div_iff₀ (sub_pos.mpr hθb.2)]
    nlinarith [hθb.1, hθb.2]
  calc θ p ≤ Real.exp (-y p) := hθp_le
    _ ≤ Real.exp (-((Real.exp ((1 - δ) * Gamma p p₀) - 1) * Real.log (m : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg hyp_ge)
    _ = (m : ℝ) ^ (-(Real.exp ((1 - δ) * Gamma p p₀) - 1)) := by
        rw [Real.rpow_def_of_pos hm_pos]; congr 1; ring

/-! ## 3. Punctured Bit-EXIT Function of a Doubly Transitive Code -/

/-- Punctured coordinate-`0` bit-EXIT Boolean function on `n - 1` coordinates. -/
noncomputable def punctBitExitEvent {n : ℕ} (C : BinaryLinearCode n) (hn : 1 ≤ n)
    (x : Fin (n - 1) → Bool) : Bool :=
  bitExitEvent C ⟨0, hn⟩ (fun j : Fin n => if h : j.1 = 0 then false else x ⟨j.1 - 1, by have := j.2; omega⟩)

lemma punctBitExitEvent_monotone {n : ℕ} (C : BinaryLinearCode n) (hn : 1 ≤ n) :
    MonotoneBool (punctBitExitEvent C hn) := by
  intro x y hxy hx
  unfold punctBitExitEvent bitExitEvent at hx ⊢
  simp only [decide_eq_true_eq] at hx ⊢
  obtain ⟨c, hc, hc0, hsupp⟩ := hx
  refine ⟨c, hc, hc0, fun j hj hEj => hsupp j hj ?_⟩
  have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
  simp only [hj0, ↓reduceDIte] at hEj ⊢
  cases h : x ⟨j.1 - 1, by have := j.2; omega⟩
  · rfl
  · exact absurd (hxy _ h) (by simp [hEj])

lemma punctBitExitEvent_transitive {n : ℕ} (C : BinaryLinearCode n) (hn : 2 ≤ n)
    (hDT : IsDoublyTransitiveCode C) :
    IsTransitiveBool (punctBitExitEvent C (by omega)) := by
  -- Use the full automorphism group of `punctBitExitEvent`!
  let G : Subgroup (Equiv.Perm (Fin (n - 1))) :=
    { carrier := { σ | ∀ x : Fin (n - 1) → Bool,
        punctBitExitEvent C (by omega) (fun r => x (σ.symm r)) = punctBitExitEvent C (by omega) x }
      mul_mem' := fun {a b} ha hb x => by
        have h1 := ha (fun r => x (b.symm r))
        have h2 := hb x
        exact h1.trans h2
      one_mem' := fun x => rfl
      inv_mem' := fun {a} ha x => by
        have h := ha (fun r => x (a r))
        simpa [Equiv.Perm.inv_def] using h.symm }
  refine ⟨G, ?_, fun π hπ => hπ⟩
  intro i k
  let i' : Fin n := ⟨i.1 + 1, by omega⟩
  let k' : Fin n := ⟨k.1 + 1, by omega⟩
  have hi'0 : i' ≠ ⟨0, by omega⟩ := by intro h; have := congr_arg Fin.val h; dsimp [i'] at this; omega
  have hk'0 : k' ≠ ⟨0, by omega⟩ := by intro h; have := congr_arg Fin.val h; dsimp [k'] at this; omega
  obtain ⟨π, hπ, hπ0, hπik⟩ := hDT ⟨0, by omega⟩ i' ⟨0, by omega⟩ k' hi'0.symm hk'0.symm
  have hπ_ne0 : ∀ r : Fin (n - 1), (π ⟨r.1 + 1, by omega⟩).1 ≠ 0 := by
    intro r h0
    have h1 : π ⟨r.1 + 1, by omega⟩ = π ⟨0, by omega⟩ := by rw [hπ0]; exact Fin.ext h0
    have h2 := congr_arg Fin.val (π.injective h1); dsimp at h2; omega
  have hπs_ne0 : ∀ r : Fin (n - 1), (π.symm ⟨r.1 + 1, by omega⟩).1 ≠ 0 := by
    intro r h0
    have h1 : π.symm ⟨r.1 + 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext h0
    have h2 : (⟨r.1 + 1, by omega⟩ : Fin n) = π ⟨0, by omega⟩ := by rw [← h1, Equiv.apply_symm_apply]
    rw [hπ0] at h2; have := congr_arg Fin.val h2; dsimp at this; omega
  let σ : Equiv.Perm (Fin (n - 1)) :=
    { toFun := fun r => ⟨(π ⟨r.1 + 1, by omega⟩).1 - 1, by have := (π ⟨r.1 + 1, by omega⟩).2; omega⟩
      invFun := fun r => ⟨(π.symm ⟨r.1 + 1, by omega⟩).1 - 1, by have := (π.symm ⟨r.1 + 1, by omega⟩).2; omega⟩
      left_inv := fun r => by
        apply Fin.ext; dsimp only
        have h1 := hπ_ne0 r
        have hlt := (π ⟨r.1 + 1, by omega⟩).2
        have h2 : (⟨(π ⟨r.1 + 1, by omega⟩).1 - 1 + 1, by omega⟩ : Fin n) = π ⟨r.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h2, Equiv.symm_apply_apply]; simp only [Fin.val_mk]; omega
      right_inv := fun r => by
        apply Fin.ext; dsimp only
        have h1 := hπs_ne0 r
        have hlt := (π.symm ⟨r.1 + 1, by omega⟩).2
        have h2 : (⟨(π.symm ⟨r.1 + 1, by omega⟩).1 - 1 + 1, by omega⟩ : Fin n) = π.symm ⟨r.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h2, Equiv.apply_symm_apply]; simp only [Fin.val_mk]; omega }
  refine ⟨σ, ?_, ?_⟩
  · intro x
    unfold punctBitExitEvent bitExitEvent
    rw [decide_eq_decide]
    constructor
    · rintro ⟨c, hc, hc0, hsupp⟩
      refine ⟨permAct π⁻¹ c, (AutCode C).inv_mem hπ c hc, ?_, ?_⟩
      · unfold permAct; simp [Equiv.Perm.inv_def, hπ0, hc0]
      · intro j hj hEj
        unfold permAct; simp only [Equiv.Perm.inv_def, Equiv.symm_symm]
        have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        have hπj_ne0 : π j ≠ ⟨0, by omega⟩ := fun h => hj (π.injective (h.trans hπ0.symm))
        apply hsupp (π j) hπj_ne0
        have hπj0 : (π j).1 ≠ 0 := fun h => hπj_ne0 (Fin.ext h)
        have hπj_lt := (π j).2
        have hj_lt := j.2
        simp only [hπj0, ↓reduceDIte]
        have hσ_eq : σ.symm ⟨(π j).1 - 1, by omega⟩ = ⟨j.1 - 1, by omega⟩ := by
          apply Fin.ext
          change (π.symm ⟨(π j).1 - 1 + 1, by omega⟩).1 - 1 = j.1 - 1
          have h1 : (⟨(π j).1 - 1 + 1, by omega⟩ : Fin n) = π j := Fin.ext (by dsimp; omega)
          rw [h1, Equiv.symm_apply_apply]
        rw [hσ_eq]; simpa [hj0] using hEj
    · rintro ⟨c, hc, hc0, hsupp⟩
      refine ⟨permAct π c, hπ c hc, ?_, ?_⟩
      · unfold permAct
        have hπs0 : π.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          conv_lhs => rw [← hπ0]
          exact Equiv.symm_apply_apply π _
        rw [hπs0]; exact hc0
      · intro j hj hEj
        unfold permAct
        have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        have hπsj_ne0 : π.symm j ≠ ⟨0, by omega⟩ := by
          intro h; apply hj; rw [← Equiv.apply_symm_apply π j, h, hπ0]
        apply hsupp (π.symm j) hπsj_ne0
        have hπsj0 : (π.symm j).1 ≠ 0 := fun h => hπsj_ne0 (Fin.ext h)
        have hπsj_lt := (π.symm j).2
        have hj_lt := j.2
        simp only [hπsj0, ↓reduceDIte]
        have hσ_eq : (⟨(π.symm j).1 - 1, by omega⟩ : Fin (n - 1)) = σ.symm ⟨j.1 - 1, by omega⟩ := by
          apply Fin.ext
          change (π.symm j).1 - 1 = (π.symm ⟨j.1 - 1 + 1, by omega⟩).1 - 1
          have h1 : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          rw [h1]
        rw [hσ_eq]; simpa [hj0] using hEj
  · apply Fin.ext
    change (π ⟨i.1 + 1, by omega⟩).1 - 1 = k.1
    change (π i').1 - 1 = k.1
    rw [hπik]; simp [k']

lemma boolMean_punctBitExitEvent {n : ℕ} (C : BinaryLinearCode n) (hn : 1 ≤ n) (p : ℝ) :
    boolMean (punctBitExitEvent C hn) p = bitExit C ⟨0, hn⟩ p := by
  unfold bitExit boolMean muExpect
  rw [sum_pair_bitFlip ⟨0, hn⟩]
  refine Finset.sum_bij
    (fun (x : Fin (n - 1) → Bool) _ =>
      fun j : Fin n => if h : j.1 = 0 then true else x ⟨j.1 - 1, by have := j.2; omega⟩)
    ?_ ?_ ?_ ?_
  · intro x _; simp
  · intro x _ y _ hxy
    funext r
    have h := congr_fun hxy ⟨r.1 + 1, by omega⟩
    simpa using h
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
    refine ⟨fun r => E ⟨r.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
    funext j
    by_cases hj : j.1 = 0
    · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
      simp [hj, hj0, hE]
    · simp only [hj, ↓reduceDIte]
      have hj_lt := j.2
      congr 1; apply Fin.ext; dsimp; omega
  · intro x _
    set E : Fin n → Bool := fun j => if h : j.1 = 0 then true else x ⟨j.1 - 1, by have := j.2; omega⟩
    have hE0 : E ⟨0, hn⟩ = true := by simp [E]
    have hbx0 : bitFlip E ⟨0, hn⟩ ⟨0, hn⟩ = false := by simp [bitFlip, hE0]
    have hbit_eq1 : bitExitEvent C ⟨0, hn⟩ E = punctBitExitEvent C hn x := by
      unfold punctBitExitEvent bitExitEvent
      rw [decide_eq_decide]
      constructor <;> rintro ⟨c, hc, hc0, hsupp⟩ <;> refine ⟨c, hc, hc0, fun j hj hEj => hsupp j hj ?_⟩
      · have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simpa [E, hj0] using hEj
      · have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simpa [E, hj0] using hEj
    have hbit_eq2 : bitExitEvent C ⟨0, hn⟩ (bitFlip E ⟨0, hn⟩) = punctBitExitEvent C hn x := by
      rw [← hbit_eq1]
      unfold bitExitEvent; rw [decide_eq_decide]
      constructor <;> rintro ⟨c, hc, hc0, hsupp⟩ <;> refine ⟨c, hc, hc0, fun j hj hEj => hsupp j hj ?_⟩
      · simpa [bitFlip, hj] using hEj
      · simpa [bitFlip, hj] using hEj
    have hprod_rest : ∏ j ∈ Finset.univ.erase ⟨0, hn⟩, (if E j then p else 1 - p) =
        bernoulliProb p x := by
      unfold bernoulliProb
      refine Finset.prod_bij (fun (j : Fin n) hj => (⟨j.1 - 1, by have := j.2; have hne : j.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h); omega⟩ : Fin (n - 1)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a ha b hb hab
        have ha0 : a.1 ≠ 0 := fun h => Finset.ne_of_mem_erase ha (Fin.ext h)
        have hb0 : b.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hb (Fin.ext h)
        have := congr_arg Fin.val hab; dsimp at this
        exact Fin.ext (by omega)
      · intro r _
        refine ⟨⟨r.1 + 1, by have := r.2; omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by apply Fin.ext; simp⟩
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro j hj
        have hj0 : j.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        simp [E, hj0]
    have hprod_flip : ∏ j ∈ Finset.univ.erase ⟨0, hn⟩, (if bitFlip E ⟨0, hn⟩ j then p else 1 - p) =
        bernoulliProb p x := by
      rw [← hprod_rest]
      apply Finset.prod_congr rfl; intro j hj; simp [bitFlip, Finset.ne_of_mem_erase hj]
    have hbp1 : bernoulliProb p E = p * bernoulliProb p x := by
      conv_lhs => unfold bernoulliProb
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩), hE0, if_pos rfl, hprod_rest]
    have hbp2 : bernoulliProb p (bitFlip E ⟨0, hn⟩) = (1 - p) * bernoulliProb p x := by
      conv_lhs => unfold bernoulliProb
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩), hbx0, if_neg (by decide), hprod_flip]
    dsimp only
    rw [hbit_eq1, hbit_eq2, hbp1, hbp2]; ring

lemma punctBitExitEvent_nonconst {n : ℕ} (C : BinaryLinearCode n) (hn : 1 ≤ n)
    (hT : IsTransitivePerm (AutCode C)) (hC0 : 0 < codeDim C) (hCn : codeDim C < n) :
    punctBitExitEvent C hn (fun _ => false) = false ∧
    punctBitExitEvent C hn (fun _ => true) = true := by
  constructor
  · rw [Bool.eq_false_iff]; intro ht
    unfold punctBitExitEvent bitExitEvent at ht
    rw [decide_eq_true_eq] at ht
    obtain ⟨c, hc, hc0, hsupp⟩ := ht
    have hce0 : c = fun j : Fin n => if j = ⟨0, hn⟩ then 1 else 0 := by
      funext j
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; simpa using hc0
      · have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        simp only [hj, ↓reduceIte]
        exact hsupp j hj (by simp [hj0])
    have he_mem : ∀ i : Fin n, (fun j : Fin n => if j = i then (1 : ZMod 2) else 0) ∈ C := by
      intro i
      obtain ⟨π, hπ, hπ0i⟩ := hT ⟨0, hn⟩ i
      have hpc : permAct π c = fun j : Fin n => if j = i then 1 else 0 := by
        funext j; unfold permAct; rw [hce0, ← hπ0i]
        by_cases hj : π.symm j = ⟨0, hn⟩
        · have hj' : j = π ⟨0, hn⟩ := by rw [← hj, Equiv.apply_symm_apply]
          dsimp only; rw [if_pos hj, if_pos hj']
        · have hj' : j ≠ π ⟨0, hn⟩ := fun h => hj (by rw [h, Equiv.symm_apply_apply])
          dsimp only; rw [if_neg hj, if_neg hj']
      rw [← hpc]; exact hπ c hc
    have htop : C = ⊤ := by
      rw [Submodule.eq_top_iff']; intro v
      have hv : v = ∑ i : Fin n, v i • (fun j : Fin n => if j = i then (1 : ZMod 2) else 0) := by
        funext j; simp
      rw [hv]
      exact Submodule.sum_mem C fun i _ => Submodule.smul_mem C (v i) (he_mem i)
    have hdim : codeDim C = n := by
      unfold codeDim; rw [htop, finrank_top, Module.finrank_pi]; simp
    omega
  · unfold punctBitExitEvent bitExitEvent
    rw [decide_eq_true_eq]
    have hne_bot : C ≠ ⊥ := by intro h; unfold codeDim at hC0; rw [h, finrank_bot] at hC0; omega
    obtain ⟨c, hc, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hex : ∃ i : Fin n, c i = 1 := by
      by_contra hall; push Not at hall
      apply hc_ne; funext i
      have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h01 (c i) with h0 | h1
      · exact h0
      · exact absurd h1 (hall i)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨π, hπ, hπi0⟩ := hT i ⟨0, hn⟩
    refine ⟨permAct π c, hπ c hc, ?_, ?_⟩
    · unfold permAct; rw [← hπi0, Equiv.symm_apply_apply]; exact hi
    · intro j hj hEj
      have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj0] at hEj

/-! ## 4. Theorem 1(3): Universal Block-MAP Threshold and Weight-Enumerator Collapse -/

/-- Dual-complement amplification for `θ(p₀) ≥ 1/2`. -/
lemma transitive_ode_amplification_upper (hHC : TwoPointHypercontractivity)
    {p₀ p δ : ℝ} (hp₀0 : 0 < p₀) (hp₀p : p₀ < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ}, m₀ ≤ m →
      ∀ {f : (Fin m → Bool) → Bool},
        MonotoneBool f → IsTransitiveBool f →
        f (fun _ => false) = false → f (fun _ => true) = true →
        1 / 2 ≤ boolMean f p₀ →
        1 - boolMean f p ≤ (m : ℝ) ^ (-(Real.exp ((1 - δ) * Gamma (1 - p) (1 - p₀)) - 1)) := by
  obtain ⟨m₀, hm₀, hamp⟩ := transitive_ode_amplification hHC
    (sub_pos.mpr hp1) (by linarith : 1 - p < 1 - p₀) (by linarith : 1 - p₀ < 1) hδ0 hδ1
  refine ⟨m₀, hm₀, fun {m} hm f hf_mon hf_tr hf0 hf1 hθ => ?_⟩
  let fstar : (Fin m → Bool) → Bool := fun x => !(f (fun i => !(x i)))
  have hfs_mon : MonotoneBool fstar := by
    intro x y hxy hx
    dsimp [fstar] at hx ⊢
    rw [Bool.not_eq_true'] at hx ⊢
    cases hfy : f (fun i => !(y i))
    · rfl
    · exfalso
      have hle : ∀ i, !(y i) = true → !(x i) = true := by
        intro i hi
        rw [Bool.not_eq_true'] at hi ⊢
        cases hxi : x i
        · rfl
        · exact absurd (hxy i hxi) (of_decide_eq_false hi)
      exact Bool.false_ne_true (hx.symm.trans (hf_mon _ _ hle hfy))
  have hfs_tr : IsTransitiveBool fstar := by
    obtain ⟨G, hG_tr, hG_inv⟩ := hf_tr
    refine ⟨G, hG_tr, fun π hπ x => ?_⟩
    dsimp [fstar]; rw [← hG_inv π hπ (fun k => !(x k))]
  have hfs0 : fstar (fun _ => false) = false := by simp [fstar, hf1]
  have hfs1 : fstar (fun _ => true) = true := by simp [fstar, hf0]
  have hmean_star : ∀ q : ℝ, boolMean fstar (1 - q) = 1 - boolMean f q := by
    intro q
    unfold boolMean muExpect
    have hsum1 : ∑ x : Fin m → Bool, bernoulliProb q x = 1 := by
      simpa [muExpect] using muExpect_const (m := m) q (1 : ℝ)
    conv_rhs => rw [← hsum1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_bij (fun (x : Fin m → Bool) _ => fun i => !(x i))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by funext i; have := congr_fun h i; simpa using this)
      (fun y _ => ⟨fun i => !(y i), Finset.mem_univ _, by funext i; simp⟩) ?_
    intro x _
    have hbp : bernoulliProb (1 - q) x = bernoulliProb q (fun i => !(x i)) := by
      unfold bernoulliProb
      apply Finset.prod_congr rfl; intro i _; cases hxi : x i <;> simp [hxi]
    rw [hbp]; dsimp [fstar]
    cases hfx : f (fun i => !(x i)) <;> simp [hfx, boolToReal]
  have hθstar : boolMean fstar (1 - p₀) ≤ 1 / 2 := by rw [hmean_star]; linarith
  have hres := hamp hm hfs_mon hfs_tr hfs0 hfs1 hθstar
  rwa [hmean_star] at hres

/-- Existence of the sharp bit-EXIT threshold `p_{1/2} → 1 - R`. -/
lemma eventually_bitExit_le_half (hHC : TwoPointHypercontractivity)
    {n : ℕ → ℕ} (C : ∀ m, BinaryLinearCode (n m))
    (hDT : ∀ m, IsDoublyTransitiveCode (C m))
    (hn : Tendsto n atTop atTop)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hRate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R))
    {p₀ : ℝ} (hp₀0 : 0 < p₀) (hp₀R : p₀ < 1 - R) :
    ∀ᶠ m in atTop, ∃ (h1 : 1 ≤ n m), bitExit (C m) ⟨0, h1⟩ p₀ ≤ 1 / 2 := by
  set q := (p₀ + (1 - R)) / 2
  have hp₀q : p₀ < q := by dsimp [q]; linarith
  have hqR : q < 1 - R := by dsimp [q]; linarith
  have hq1 : q < 1 := by linarith
  obtain ⟨m₀, hm₀, hamp⟩ := transitive_ode_amplification_upper hHC hp₀0 hp₀q hq1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hG_pos : 0 < Gamma (1 - q) (1 - p₀) := Gamma_pos (sub_pos.mpr hq1) (by linarith) (by linarith)
  have hexp_pos : 0 < Real.exp ((1 - 1 / 2) * Gamma (1 - q) (1 - p₀)) - 1 := by
    have : (1 : ℝ) < Real.exp ((1 - 1 / 2) * Gamma (1 - q) (1 - p₀)) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  set δ₁ := (1 - R - q) / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith
  have hev_n : ∀ᶠ m in atTop, m₀ + 2 ≤ n m := hn.eventually (Filter.eventually_ge_atTop (m₀ + 2))
  have hev_rate : ∀ᶠ m in atTop, 0 < codeRate (C m) ∧ codeRate (C m) < R + δ₁ :=
    hRate.eventually (Ioo_mem_nhds hR0 (by linarith : R < R + δ₁))
  have hev_small : ∀ᶠ m in atTop,
      ((n m - 1 : ℕ) : ℝ) ^ (-(Real.exp ((1 - 1 / 2) * Gamma (1 - q) (1 - p₀)) - 1)) < δ₁ := by
    have hlim : Tendsto (fun k : ℕ => (k : ℝ) ^ (-(Real.exp ((1 - 1 / 2) * Gamma (1 - q) (1 - p₀)) - 1)))
        atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
    have hnm1 : Tendsto (fun m => n m - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => by
        obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hn (b + 1)
        exact ⟨M, fun m hm => by have := hM m hm; omega⟩
    exact (hlim.comp hnm1).eventually (gt_mem_nhds hδ₁_pos)
  filter_upwards [hev_n, hev_rate, hev_small] with m hnm ⟨hr0, hr_hi⟩ hsmall
  have h1 : 1 ≤ n m := by omega
  refine ⟨h1, ?_⟩
  by_contra hgt; push Not at hgt
  have hT : IsTransitivePerm (AutCode (C m)) := by
    intro a b
    by_cases hab : a = b
    · subst hab; exact ⟨1, (AutCode (C m)).one_mem, rfl⟩
    · obtain ⟨π, hπ, h1', _⟩ := hDT m a b b a hab (Ne.symm hab)
      exact ⟨π, hπ, h1'⟩
  have hC0 : 0 < codeDim (C m) := by
    unfold codeRate at hr0
    have hcd : (0 : ℝ) < (codeDim (C m) : ℝ) := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < n m)).mp hr0
    exact_mod_cast hcd
  have hCn : codeDim (C m) < n m := by
    have hr1 : codeRate (C m) < 1 := by dsimp [δ₁, q] at hr_hi ⊢; linarith
    unfold codeRate at hr1
    have hcd : (codeDim (C m) : ℝ) < (n m : ℝ) := (div_lt_one (by positivity : (0 : ℝ) < n m)).mp hr1
    exact_mod_cast hcd
  have hnc := punctBitExitEvent_nonconst (C m) h1 hT hC0 hCn
  have hbound := hamp (by omega : m₀ ≤ n m - 1)
    (punctBitExitEvent_monotone (C m) h1) (punctBitExitEvent_transitive (C m) (by omega) (hDT m))
    hnc.1 hnc.2 (by rw [boolMean_punctBitExitEvent]; linarith)
  rw [boolMean_punctBitExitEvent] at hbound
  have hq_ge : 1 - δ₁ < bitExit (C m) ⟨0, h1⟩ q := by linarith
  have harea := exit_area_theorem_one (C m)
  have hsum_exit : ∀ u : ℝ, (∑ i : Fin (n m), bitExit (C m) i u) =
      (n m : ℝ) * bitExit (C m) ⟨0, h1⟩ u := fun u => by
    rw [Finset.sum_congr rfl fun i _ => bitExit_eq_of_transitive hT i ⟨0, h1⟩ u,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hsum_exit] at harea
  rw [intervalIntegral.integral_const_mul] at harea
  have hrate_eq : codeRate (C m) = ∫ u in (0 : ℝ)..1, bitExit (C m) ⟨0, h1⟩ u := by
    unfold codeRate; rw [← harea, mul_div_cancel_left₀ _ (by positivity : (n m : ℝ) ≠ 0)]
  have hbe_eq : (fun u : ℝ => bitExit (C m) ⟨0, h1⟩ u) = boolMean (punctBitExitEvent (C m) h1) :=
    funext fun u => (boolMean_punctBitExitEvent (C m) h1 u).symm
  have hbe_deriv : ∀ u : ℝ, HasDerivAt (fun t => bitExit (C m) ⟨0, h1⟩ t)
      (∑ j : Fin (n m - 1), influence (punctBitExitEvent (C m) h1) j u) u := fun u => by
    rw [hbe_eq]; exact hasDerivAt_boolMean_russo (punctBitExitEvent_monotone (C m) h1) u
  have hcont_be : Continuous (fun u : ℝ => bitExit (C m) ⟨0, h1⟩ u) :=
    continuous_iff_continuousAt.mpr fun u => (hbe_deriv u).continuousAt
  have hmono_be : MonotoneOn (fun u : ℝ => bitExit (C m) ⟨0, h1⟩ u) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont_be.continuousOn
      (fun u _ => (hbe_deriv u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [interior_Icc] at hu
    rw [(hbe_deriv u).deriv]
    exact Finset.sum_nonneg fun j _ =>
      (influence_pos_lt_one_of_transitive (by omega) (punctBitExitEvent_monotone (C m) h1)
        (punctBitExitEvent_transitive (C m) (by omega) (hDT m)) hnc.1 hnc.2 hu.1 hu.2 j).1.le
  have hnn_be : ∀ u ∈ Set.Icc (0 : ℝ) q, 0 ≤ bitExit (C m) ⟨0, h1⟩ u := fun u hu => by
    unfold bitExit boolMean muExpect
    exact Finset.sum_nonneg fun E _ => mul_nonneg
      (Finset.prod_nonneg fun j _ => by cases hEj : E j <;> simp [hEj]; linarith [hu.2]; exact hu.1)
      (by cases hbe : bitExitEvent (C m) ⟨0, h1⟩ E <;> simp [hbe, boolToReal])
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont_be.intervalIntegrable (μ := MeasureTheory.volume) 0 q)
    (hcont_be.intervalIntegrable (μ := MeasureTheory.volume) q 1)
  have hint1_nn : 0 ≤ ∫ u in (0 : ℝ)..q, bitExit (C m) ⟨0, h1⟩ u :=
    intervalIntegral.integral_nonneg (by linarith) hnn_be
  have hint2_ge : (1 - q) * (1 - δ₁) ≤ ∫ u in q..1, bitExit (C m) ⟨0, h1⟩ u := by
    have hconst : (1 - q) * (1 - δ₁) = ∫ _u in q..1, (1 - δ₁) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    apply intervalIntegral.integral_mono_on hq1.le (intervalIntegrable_const)
      (hcont_be.intervalIntegrable q 1)
    intro u hu
    exact le_trans hq_ge.le (hmono_be ⟨by linarith, hq1.le⟩ ⟨by linarith [hu.1], hu.2⟩ hu.1)
  have hrate_ge : (1 - q) * (1 - δ₁) ≤ codeRate (C m) := by linarith [hrate_eq, hsplit]
  have hcontra : R + δ₁ < (1 - q) * (1 - δ₁) := by
    have h1q : 1 - q = R + 2 * δ₁ := by dsimp [δ₁, q]; ring
    have hq_pos : 0 < q := by linarith
    have h1r : 1 - R - 2 * δ₁ = q := by dsimp [δ₁, q]; ring
    nlinarith
  linarith

/-- Monotonicity of `bC C` on `[0, 1]`. -/
private lemma bC_mono {n : ℕ} (C : BinaryLinearCode n) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) : bC C a ≤ bC C b := by
  have hcont_b : Continuous (bC C) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bC C t).continuousAt
  have hmono : MonotoneOn (bC C) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont_b.continuousOn
      (fun t _ => (hasDerivAt_bC C t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_bC C t).deriv]
    exact Finset.sum_nonneg fun i _ => by
      unfold bitExit boolMean muExpect
      exact Finset.sum_nonneg fun E _ => mul_nonneg
        (Finset.prod_nonneg fun j _ => by cases hEj : E j <;> simp [hEj]; linarith [ht.2]; exact ht.1.le)
        (by cases hbe : bitExitEvent C i E <;> simp [hbe, boolToReal])
  exact hmono ⟨ha0, le_trans hab hb1⟩ ⟨le_trans ha0 hab, hb1⟩ hab

/-- **Theorem 1(3)** (`thm:universal`, Part 3): Universal distance-free block-MAP threshold and
zero-prefactor weight-enumerator collapse for any sequence of doubly transitive binary linear codes. -/
theorem universal_block_map_threshold (hHC : TwoPointHypercontractivity)
    {n : ℕ → ℕ} (C : ∀ m, BinaryLinearCode (n m))
    (hDT : ∀ m, IsDoublyTransitiveCode (C m))
    (hn : Tendsto n atTop atTop)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hRate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R))
    {ε η : ℝ} (hε0 : 0 < ε) (hεR : ε < 1 - R)
    (hη0 : 0 < η) (hη : η < Real.exp (Gamma ε (1 - R)) - 2) :
    (∃ A > 0, ∀ᶠ m in atTop, bC (C m) ε ≤ A * (n m : ℝ) ^ (-η)) ∧
    (∃ A > 0, ∀ᶠ m in atTop, blockMapError (C m) (becChannel ε hε0.le (by linarith)) ≤ A * (n m : ℝ) ^ (-η)) ∧
    (∀ (W : BmsChannel), bmsAffinity W ≤ ε →
      ∃ A > 0, ∀ᶠ m in atTop, blockMapError (C m) W ≤ A * (n m : ℝ) ^ (-η)) ∧
    (∀ z : ℝ, 0 < z → z < 2 ^ ε - 1 →
      ∃ A > 0, ∀ᶠ m in atTop,
        (∑ c ∈ (Finset.univ.filter fun c : Fin (n m) → ZMod 2 => c ∈ C m ∧ c ≠ 0),
          z ^ wt c) ≤ A * (n m : ℝ) ^ (-η)) := by
  have hGamma_cont : ContinuousAt (fun t => Gamma ε t) (1 - R) :=
    (continuousAt_Gamma_pair hε0 (by linarith) (by linarith) (by linarith)).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hcont_exp : ContinuousAt (fun t => Real.exp (Gamma ε t) - 2) (1 - R) :=
    (Real.continuous_exp.continuousAt.comp hGamma_cont).sub continuousAt_const
  obtain ⟨r, hr0, hrball⟩ := Metric.continuousAt_iff.mp hcont_exp
    ((Real.exp (Gamma ε (1 - R)) - 2 - η) / 2) (by linarith)
  set p₀ := max ((ε + (1 - R)) / 2) (1 - R - r / 2)
  have hεp₀ : ε < p₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hp₀R : p₀ < 1 - R := max_lt (by linarith) (by linarith)
  have hp₀_close : dist p₀ (1 - R) < r := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have hle : 1 - R - r / 2 ≤ p₀ := le_max_right _ _
    linarith
  have hGp₀_gt : η < Real.exp (Gamma ε p₀) - 2 := by
    have h := hrball hp₀_close; rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
  have hGp₀_pos : 0 < Gamma ε p₀ := Gamma_pos hε0 hεp₀ (by linarith)
  have hlog_lt : Real.log (η + 2) < Gamma ε p₀ := by
    rw [Real.log_lt_iff_lt_exp (by linarith)]; linarith
  set δ := min (1 / 2) ((Gamma ε p₀ - Real.log (η + 2)) / (2 * Gamma ε p₀))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hexp_ge : η + 2 ≤ Real.exp ((1 - δ) * Gamma ε p₀) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]
    have h1 : δ * Gamma ε p₀ ≤ (Gamma ε p₀ - Real.log (η + 2)) / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right _ _ : δ ≤ _) hGp₀_pos.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hGp₀_pos.ne'] at this
    linarith
  obtain ⟨m₀, hm₀, hamp⟩ := transitive_ode_amplification hHC hε0 hεp₀ (by linarith) hδ0 hδ1
  have hev_half := eventually_bitExit_le_half hHC C hDT hn hR0 hR1 hRate (lt_trans hε0 hεp₀) hp₀R
  have hev_n : ∀ᶠ m in atTop, m₀ + 2 ≤ n m := hn.eventually (Filter.eventually_ge_atTop (m₀ + 2))
  have hev_rate : ∀ᶠ m in atTop, 0 < codeRate (C m) ∧ codeRate (C m) < 1 :=
    hRate.eventually (Ioo_mem_nhds hR0 hR1)
  have hcore : ∃ A > 0, ∀ᶠ m in atTop, bC (C m) ε ≤ A * (n m : ℝ) ^ (-η) := by
    refine ⟨(2 : ℝ) ^ (η + 1), by positivity, ?_⟩
    filter_upwards [hev_half, hev_n, hev_rate] with m ⟨h1, hhalf⟩ hnm ⟨hr0, hr1⟩
    have hT : IsTransitivePerm (AutCode (C m)) := by
      intro a b
      by_cases hab : a = b
      · subst hab; exact ⟨1, (AutCode (C m)).one_mem, rfl⟩
      · obtain ⟨π, hπ, h1', _⟩ := hDT m a b b a hab (Ne.symm hab)
        exact ⟨π, hπ, h1'⟩
    have hC0 : 0 < codeDim (C m) := by
      unfold codeRate at hr0
      have hcd : (0 : ℝ) < (codeDim (C m) : ℝ) := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < n m)).mp hr0
      exact_mod_cast hcd
    have hCn : codeDim (C m) < n m := by
      unfold codeRate at hr1
      have hcd : (codeDim (C m) : ℝ) < (n m : ℝ) := (div_lt_one (by positivity : (0 : ℝ) < n m)).mp hr1
      exact_mod_cast hcd
    have hnc := punctBitExitEvent_nonconst (C m) h1 hT hC0 hCn
    have hbit_bound := hamp (by omega : m₀ ≤ n m - 1)
      (punctBitExitEvent_monotone (C m) h1) (punctBitExitEvent_transitive (C m) (by omega) (hDT m))
      hnc.1 hnc.2 (by rw [boolMean_punctBitExitEvent]; exact hhalf)
    rw [boolMean_punctBitExitEvent] at hbit_bound
    have harea := exit_area_theorem (C m) ε
    have hsum_exit : ∀ u : ℝ, (∑ i : Fin (n m), bitExit (C m) i u) =
        (n m : ℝ) * bitExit (C m) ⟨0, h1⟩ u := fun u => by
      rw [Finset.sum_congr rfl fun i _ => bitExit_eq_of_transitive hT i ⟨0, h1⟩ u,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hsum_exit] at harea
    rw [intervalIntegral.integral_const_mul] at harea
    have hbe_eq : (fun u : ℝ => bitExit (C m) ⟨0, h1⟩ u) = boolMean (punctBitExitEvent (C m) h1) :=
      funext fun u => (boolMean_punctBitExitEvent (C m) h1 u).symm
    have hbe_deriv : ∀ u : ℝ, HasDerivAt (fun t => bitExit (C m) ⟨0, h1⟩ t)
        (∑ j : Fin (n m - 1), influence (punctBitExitEvent (C m) h1) j u) u := fun u => by
      rw [hbe_eq]; exact hasDerivAt_boolMean_russo (punctBitExitEvent_monotone (C m) h1) u
    have hcont_be : Continuous (fun u : ℝ => bitExit (C m) ⟨0, h1⟩ u) :=
      continuous_iff_continuousAt.mpr fun u => (hbe_deriv u).continuousAt
    have hmono_be : MonotoneOn (fun u : ℝ => bitExit (C m) ⟨0, h1⟩ u) (Set.Icc 0 ε) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ε) hcont_be.continuousOn
        (fun u _ => (hbe_deriv u).differentiableAt.differentiableWithinAt)
      intro u hu
      rw [interior_Icc] at hu
      rw [(hbe_deriv u).deriv]
      exact Finset.sum_nonneg fun j _ =>
        (influence_pos_lt_one_of_transitive (by omega) (punctBitExitEvent_monotone (C m) h1)
          (punctBitExitEvent_transitive (C m) (by omega) (hDT m)) hnc.1 hnc.2 hu.1 (lt_trans hu.2 (by linarith)) j).1.le
    have hint_le : ∫ u in (0 : ℝ)..ε, bitExit (C m) ⟨0, h1⟩ u ≤ ε * bitExit (C m) ⟨0, h1⟩ ε := by
      have hconst : ε * bitExit (C m) ⟨0, h1⟩ ε = ∫ _u in (0 : ℝ)..ε, bitExit (C m) ⟨0, h1⟩ ε := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [hconst]
      exact intervalIntegral.integral_mono_on hε0.le (hcont_be.intervalIntegrable 0 ε)
        intervalIntegrable_const
        fun u hu => hmono_be hu (Set.right_mem_Icc.mpr hε0.le) hu.2
    have hnm1_ge : (n m : ℝ) / 2 ≤ ((n m - 1 : ℕ) : ℝ) := by
      have h1' : (n m : ℝ) ≤ 2 * ((n m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n m ≤ 2 * (n m - 1))
      linarith
    have hnm1_ge1 : (1 : ℝ) ≤ ((n m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n m - 1)
    have hpow_le : ((n m - 1 : ℕ) : ℝ) ^ (-(Real.exp ((1 - δ) * Gamma ε p₀) - 1)) ≤
        ((n m - 1 : ℕ) : ℝ) ^ (-(η + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hnm1_ge1 (by linarith)
    have hpow_n : ((n m - 1 : ℕ) : ℝ) ^ (-(η + 1)) ≤ ((n m : ℝ) / 2) ^ (-(η + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hnm1_ge (by linarith)
    have hpow_split : ((n m : ℝ) / 2) ^ (-(η + 1)) = (2 : ℝ) ^ (η + 1) * (n m : ℝ) ^ (-(η + 1)) := by
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
    have hmul_n : (n m : ℝ) * (n m : ℝ) ^ (-(η + 1)) = (n m : ℝ) ^ (-η) := by
      calc (n m : ℝ) * (n m : ℝ) ^ (-(η + 1))
          = (n m : ℝ) ^ (1 : ℝ) * (n m : ℝ) ^ (-(η + 1)) := by rw [Real.rpow_one]
        _ = (n m : ℝ) ^ ((1 : ℝ) + (-(η + 1))) := (Real.rpow_add (by positivity) _ _).symm
        _ = (n m : ℝ) ^ (-η) := by congr 1; ring
    have hbe_nn : 0 ≤ bitExit (C m) ⟨0, h1⟩ ε := by
      unfold bitExit boolMean muExpect
      exact Finset.sum_nonneg fun E _ => mul_nonneg
        (Finset.prod_nonneg fun j _ => by cases hEj : E j <;> simp [hEj]; linarith; linarith)
        (by cases hbe : bitExitEvent (C m) ⟨0, h1⟩ E <;> simp [hbe, boolToReal])
    calc bC (C m) ε = (n m : ℝ) * ∫ u in (0 : ℝ)..ε, bitExit (C m) ⟨0, h1⟩ u := harea.symm
      _ ≤ (n m : ℝ) * (ε * bitExit (C m) ⟨0, h1⟩ ε) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ (n m : ℝ) * bitExit (C m) ⟨0, h1⟩ ε := by
          have : ε * bitExit (C m) ⟨0, h1⟩ ε ≤ bitExit (C m) ⟨0, h1⟩ ε := by nlinarith
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ (n m : ℝ) * ((2 : ℝ) ^ (η + 1) * (n m : ℝ) ^ (-(η + 1))) :=
          mul_le_mul_of_nonneg_left (le_trans hbit_bound (le_trans hpow_le (hpow_split ▸ hpow_n))) (by positivity)
      _ = (2 : ℝ) ^ (η + 1) * (n m : ℝ) ^ (-η) := by
          rw [← mul_assoc, mul_comm (n m : ℝ), mul_assoc, hmul_n]
  refine ⟨hcore, ?_, ?_, ?_⟩
  · obtain ⟨A, hA, hev⟩ := hcore
    refine ⟨A, hA, ?_⟩
    filter_upwards [hev] with m hm
    have hmb := master_block_map_bound (C m) (becChannel ε hε0.le (by linarith))
    have h2 := hmb.2
    rw [bmsAffinity_bec ε hε0.le (by linarith)] at h2
    exact le_trans hmb.1 (le_trans h2 hm)
  · intro W hW
    obtain ⟨A, hA, hev⟩ := hcore
    refine ⟨A, hA, ?_⟩
    filter_upwards [hev] with m hm
    have hmb := master_block_map_bound (C m) W
    have ha0 : 0 ≤ bmsAffinity W := Finset.sum_nonneg fun y _ =>
      mul_nonneg (W.prob_nonneg y) (Real.logb_nonneg (by norm_num) (by
        have hz : 0 ≤ bmsZ W y := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
        linarith))
    exact le_trans hmb.1 (le_trans hmb.2 (le_trans (bC_mono (C m) ha0 hW (by linarith)) hm))
  · intro z hz0 hz_lt
    have hz1 : z ≤ 1 := by
      have h2ε : (2 : ℝ) ^ ε < 2 := by
        calc (2 : ℝ) ^ ε < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      linarith
    have hlog_lt : Real.logb 2 (1 + z) ≤ ε := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]; linarith
    obtain ⟨A, hA, hev⟩ := hcore
    have hlim_small : ∀ᶠ m in atTop, A * (n m : ℝ) ^ (-η) ≤ 1 := by
      have hlim : Tendsto (fun m => A * (n m : ℝ) ^ (-η)) atTop (𝓝 0) := by
        have h1 := ((tendsto_rpow_neg_atTop hη0).comp tendsto_natCast_atTop_atTop).comp hn
        simpa using h1.const_mul A
      exact hlim.eventually (ge_mem_nhds zero_lt_one)
    refine ⟨2 * A, by positivity, ?_⟩
    filter_upwards [hev, hlim_small] with m hm hm1
    have hF_le_bC : logWeightEnum (C m) (fun _ => z) ≤ bC (C m) ε := by
      have h1 := logWeightEnum_le_expect_erasedDim (C m) (fun _ => z) (fun _ => ⟨hz0.le, hz1⟩)
      have h2 : (∑ E : Fin (n m) → Bool,
          (∏ i : Fin (n m), if E i then Real.logb 2 (1 + z) else 1 - Real.logb 2 (1 + z)) *
            (erasedDim (C m) E : ℝ)) = bC (C m) (Real.logb 2 (1 + z)) := rfl
      rw [h2] at h1
      have hlog_nn : 0 ≤ Real.logb 2 (1 + z) := Real.logb_nonneg (by norm_num) (by linarith)
      exact le_trans h1 (bC_mono (C m) hlog_nn hlog_lt (by linarith))
    have hF_le1 : logWeightEnum (C m) (fun _ => z) ≤ 1 := le_trans hF_le_bC (le_trans hm hm1)
    have hsum_sub : ∑ c : C m, (∏ i : Fin (n m), if c.1 i = 0 then (1 : ℝ) else z) =
        1 + ∑ c ∈ (Finset.univ.filter fun c : Fin (n m) → ZMod 2 => c ∈ C m ∧ c ≠ 0), z ^ wt c := by
      have hbij : ∑ c : C m, (∏ i : Fin (n m), if c.1 i = 0 then (1 : ℝ) else z) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (n m) → ZMod 2 => c ∈ C m), z ^ wt c := by
        refine Finset.sum_bij (fun c _ => c.1)
          (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun c hc => ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩) ?_
        intro c _
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        rfl
      rw [hbij]
      have hsplit : Finset.univ.filter (fun c : Fin (n m) → ZMod 2 => c ∈ C m) =
          insert (0 : Fin (n m) → ZMod 2)
            (Finset.univ.filter fun c : Fin (n m) → ZMod 2 => c ∈ C m ∧ c ≠ 0) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hc; by_cases h0 : c = 0; exact Or.inl h0; exact Or.inr ⟨hc, h0⟩
        · rintro (rfl | ⟨hc, _⟩); exact (C m).zero_mem; exact hc
      rw [hsplit, Finset.sum_insert (by simp)]
      have hwt0 : wt (0 : Fin (n m) → ZMod 2) = 0 := by simp [wt, supp]
      rw [hwt0, pow_zero]
    have hsum_pos : 0 < ∑ c : C m, (∏ i : Fin (n m), if c.1 i = 0 then (1 : ℝ) else z) := by
      rw [hsum_sub]; linarith [Finset.sum_nonneg (s := Finset.univ.filter fun c : Fin (n m) → ZMod 2 => c ∈ C m ∧ c ≠ 0)
        (f := fun c => z ^ wt c) fun c _ => pow_nonneg hz0.le _]
    have hsum_eq : 1 + ∑ c ∈ (Finset.univ.filter fun c : Fin (n m) → ZMod 2 => c ∈ C m ∧ c ≠ 0),
        z ^ wt c = (2 : ℝ) ^ logWeightEnum (C m) (fun _ => z) := by
      unfold logWeightEnum; rw [Real.rpow_logb (by norm_num) (by norm_num) hsum_pos, hsum_sub]
    have h2u : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (2 : ℝ) ^ u - 1 ≤ 2 * u := by
      intro u hu0 hu1
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
        (sub_nonneg.mpr hu1) hu0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      linarith
    have hF_nn : 0 ≤ logWeightEnum (C m) (fun _ => z) := by
      unfold logWeightEnum; apply Real.logb_nonneg (by norm_num)
      rw [hsum_sub]; linarith [Finset.sum_nonneg (s := Finset.univ.filter fun c : Fin (n m) → ZMod 2 => c ∈ C m ∧ c ≠ 0)
        (f := fun c => z ^ wt c) fun c _ => pow_nonneg hz0.le _]
    linarith [hsum_eq, h2u _ hF_nn hF_le1, hF_le_bC, hm]

/-! ## 5. Theorem 3(1): `τ`-Distance Upgrade (Stretched-Exponential Decay) -/

/-- **Theorem 3(1)** (`thm:tau_upgrade`, Part 1): Stretched-exponential BEC/BMS block-MAP decay
for polynomial-distance doubly transitive families (`d(C_m) ≥ n_m^{τ - o(1)}`). -/
theorem tau_distance_upgrade (hHC : TwoPointHypercontractivity)
    {n : ℕ → ℕ} (C : ∀ m, BinaryLinearCode (n m))
    (hDT : ∀ m, IsDoublyTransitiveCode (C m))
    (hn : Tendsto n atTop atTop)
    {R τ : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hRate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R))
    (hDist : ∀ δ' > 0, ∀ᶠ m in atTop, (n m : ℝ) ^ (τ - δ') ≤ (minDist (C m) : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hεR : ε < 1 - R)
    (hGamma_gt : 2 - τ < Real.exp (Gamma ε (1 - R))) :
    ∃ c > 0, ∀ᶠ m in atTop,
      thetaBlk (C m) ε ≤ Real.exp (-c * Real.sqrt (minDist (C m))) ∧
      bC (C m) ε ≤ (n m : ℝ) * Real.exp (-c * Real.sqrt (minDist (C m))) ∧
      (∀ (W : BmsChannel), bmsAffinity W ≤ ε →
        blockMapError (C m) W ≤ (n m : ℝ) * Real.exp (-c * Real.sqrt (minDist (C m)))) := by
  have hGamma_cont_pair : ContinuousAt (fun p : ℝ × ℝ => Real.exp (Gamma p.1 p.2)) (ε, 1 - R) :=
    Real.continuous_exp.continuousAt.comp (continuousAt_Gamma_pair hε0 (by linarith) (by linarith) (by linarith))
  obtain ⟨r, hr0, hrball⟩ := Metric.continuousAt_iff.mp hGamma_cont_pair
    ((Real.exp (Gamma ε (1 - R)) - (2 - τ)) / 2) (by linarith)
  set Δ := min ((1 - R - ε) / 4) (r / 4)
  have hΔ0 : 0 < Δ := lt_min (by linarith) (by linarith)
  set ε₁ := ε + Δ
  set p₀ := 1 - R - Δ
  have hεε₁ : ε < ε₁ := by linarith
  have hε₁p₀ : ε₁ < p₀ := by have : Δ ≤ (1 - R - ε) / 4 := min_le_left _ _; linarith
  have hp₀R : p₀ < 1 - R := by linarith
  have hpair_dist : dist (ε₁, p₀) (ε, 1 - R) < r := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |ε₁ - ε| = Δ := by rw [show ε₁ - ε = Δ by ring, abs_of_pos hΔ0]
    have h2 : |p₀ - (1 - R)| = Δ := by rw [show p₀ - (1 - R) = -Δ by ring, abs_neg, abs_of_pos hΔ0]
    rw [h1, h2, max_self]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hG_gt : 2 - τ < Real.exp (Gamma ε₁ p₀) := by
    have h := hrball hpair_dist; rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
  have hG_pos : 0 < Gamma ε₁ p₀ := Gamma_pos (by linarith) hε₁p₀ (by linarith)
  set gap := Real.exp (Gamma ε₁ p₀) - (2 - τ)
  have hgap_pos : 0 < gap := by linarith
  have hlog_lt : Real.log (2 - τ + gap / 2) < Gamma ε₁ p₀ := by
    rw [Real.log_lt_iff_lt_exp (by linarith)]; linarith
  set δ₁ := min (1 / 2) ((Gamma ε₁ p₀ - Real.log (2 - τ + gap / 2)) / (2 * Gamma ε₁ p₀))
  have hδ₁0 : 0 < δ₁ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hδ₁1 : δ₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hexp_ge : 2 - τ + gap / 2 ≤ Real.exp ((1 - δ₁) * Gamma ε₁ p₀) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]
    have h1 : δ₁ * Gamma ε₁ p₀ ≤ (Gamma ε₁ p₀ - Real.log (2 - τ + gap / 2)) / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right _ _ : δ₁ ≤ _) hG_pos.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hG_pos.ne'] at this
    linarith
  set δ' := min (τ / 2) (gap / 4)
  have hδ'0 : 0 < δ' := lt_min (by linarith) (by linarith)
  obtain ⟨m₀, hm₀, hamp⟩ := transitive_ode_amplification hHC (by linarith) hε₁p₀ (by linarith) hδ₁0 hδ₁1
  have hev_half := eventually_bitExit_le_half hHC C hDT hn hR0 hR1 hRate (by linarith) hp₀R
  have hev_dist := hDist δ' hδ'0
  have hev_n : ∀ᶠ m in atTop, m₀ + 2 ≤ n m := hn.eventually (Filter.eventually_ge_atTop (m₀ + 2))
  have hev_rate : ∀ᶠ m in atTop, 0 < codeRate (C m) ∧ codeRate (C m) < 1 :=
    hRate.eventually (Ioo_mem_nhds hR0 hR1)
  have hev_n_big : ∀ᶠ m in atTop,
      (2 : ℝ) ^ (Real.exp ((1 - δ₁) * Gamma ε₁ p₀) - 1) * (n m : ℝ) ^ (-(gap / 4)) ≤ 1 / 2 := by
    have hlim : Tendsto (fun m => (2 : ℝ) ^ (Real.exp ((1 - δ₁) * Gamma ε₁ p₀) - 1) * (n m : ℝ) ^ (-(gap / 4)))
        atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_neg_atTop (by positivity : 0 < gap / 4)).comp tendsto_natCast_atTop_atTop).comp hn
      simpa using h1.const_mul _
    exact hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  -- `Phi ε ε₁ = ∫ s in ε..ε₁, (1/s) * √((1+s)/(1-s)) > 0`!
  have hε₁_lt1 : ε₁ < 1 := by linarith
  have hPhi_pos : 0 < Phi ε ε₁ := by
    unfold Phi
    have hcont : ContinuousOn (fun s : ℝ => (1 / s) * Real.sqrt ((1 + s) / (1 - s))) (Set.Icc ε ε₁) := by
      apply ContinuousOn.mul (continuousOn_const.div continuousOn_id fun s (hs : s ∈ Set.Icc ε ε₁) => (lt_of_lt_of_le hε0 hs.1).ne')
      exact Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
          fun s (hs : s ∈ Set.Icc ε ε₁) => (sub_pos.mpr (lt_of_le_of_lt hs.2 hε₁_lt1)).ne')
    have hlb : (ε₁ - ε) * (1 / ε₁) ≤ ∫ s in ε..ε₁, (1 / s) * Real.sqrt ((1 + s) / (1 - s)) := by
      have hconst : (ε₁ - ε) * (1 / ε₁) = ∫ _s in ε..ε₁, (1 / ε₁) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      apply intervalIntegral.integral_mono_on hεε₁.le intervalIntegrable_const
        (hcont.intervalIntegrable_of_Icc hεε₁.le)
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
      have h1ms : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_lt hs.2 hε₁_lt1)
      have hsqrt_ge : 1 ≤ Real.sqrt ((1 + s) / (1 - s)) := by
        rw [Real.le_sqrt (by norm_num) (div_pos (by linarith) h1ms).le, one_pow, one_le_div h1ms]
        linarith
      have hinv_ge : 1 / ε₁ ≤ 1 / s := one_div_le_one_div_of_le hs0 hs.2
      calc 1 / ε₁ = (1 / ε₁) * 1 := (mul_one _).symm
        _ ≤ (1 / s) * Real.sqrt ((1 + s) / (1 - s)) :=
            mul_le_mul hinv_ge hsqrt_ge (by norm_num) (by positivity)
    have hpos_lb : 0 < (ε₁ - ε) * (1 / ε₁) := mul_pos (sub_pos.mpr hεε₁) (div_pos one_pos (by linarith))
    linarith
  refine ⟨Phi ε ε₁, hPhi_pos, ?_⟩
  filter_upwards [hev_half, hev_dist, hev_n, hev_rate, hev_n_big] with m ⟨h1, hhalf⟩ hdist hnm ⟨hr0, hr1⟩ hnbig
  have hT : IsTransitivePerm (AutCode (C m)) := by
    intro a b
    by_cases hab : a = b
    · subst hab; exact ⟨1, (AutCode (C m)).one_mem, rfl⟩
    · obtain ⟨π, hπ, h1', _⟩ := hDT m a b b a hab (Ne.symm hab)
      exact ⟨π, hπ, h1'⟩
  have hC0 : 0 < codeDim (C m) := by
    unfold codeRate at hr0
    have hcd : (0 : ℝ) < (codeDim (C m) : ℝ) := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < n m)).mp hr0
    exact_mod_cast hcd
  have hCn : codeDim (C m) < n m := by
    unfold codeRate at hr1
    have hcd : (codeDim (C m) : ℝ) < (n m : ℝ) := (div_lt_one (by positivity : (0 : ℝ) < n m)).mp hr1
    exact_mod_cast hcd
  have hnc := punctBitExitEvent_nonconst (C m) h1 hT hC0 hCn
  have hd_pos_real : (1 : ℝ) ≤ (minDist (C m) : ℝ) := by
    have hnm_ge1 : (1 : ℝ) ≤ (n m : ℝ) := by exact_mod_cast (by omega : 1 ≤ n m)
    have hτ_pos : 0 ≤ τ - δ' := by have : δ' ≤ τ / 2 := min_le_left _ _; linarith
    exact le_trans (Real.one_le_rpow hnm_ge1 hτ_pos) hdist
  have hd1 : 1 ≤ minDist (C m) := by exact_mod_cast hd_pos_real
  have hanchor := thetaBlk_le_ambiguous_anchor h1 (C m) hT hd1 (ε₁ := ε₁) (by linarith) (by linarith)
  have hbit_bound := hamp (by omega : m₀ ≤ n m - 1)
    (punctBitExitEvent_monotone (C m) h1) (punctBitExitEvent_transitive (C m) (by omega) (hDT m))
    hnc.1 hnc.2 (by rw [boolMean_punctBitExitEvent]; exact hhalf)
  rw [boolMean_punctBitExitEvent] at hbit_bound
  set E := Real.exp ((1 - δ₁) * Gamma ε₁ p₀) - 1
  have hE_pos : 0 < E := by dsimp [E]; linarith
  have hnm1_ge : (n m : ℝ) / 2 ≤ ((n m - 1 : ℕ) : ℝ) := by
    have h' : (n m : ℝ) ≤ 2 * ((n m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n m ≤ 2 * (n m - 1))
    linarith
  have hpow_n : ((n m - 1 : ℕ) : ℝ) ^ (-E) ≤ (2 : ℝ) ^ E * (n m : ℝ) ^ (-E) := by
    calc ((n m - 1 : ℕ) : ℝ) ^ (-E)
        ≤ ((n m : ℝ) / 2) ^ (-E) := Real.rpow_le_rpow_of_nonpos (by positivity) hnm1_ge (by linarith)
      _ = (2 : ℝ) ^ E * (n m : ℝ) ^ (-E) := by
          rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
  have hθ_half : thetaBlk (C m) ε₁ ≤ 1 / 2 := by
    have hbe_nn : 0 ≤ bitExit (C m) ⟨0, h1⟩ ε₁ := by
      unfold bitExit boolMean muExpect
      exact Finset.sum_nonneg fun E' _ => mul_nonneg
        (Finset.prod_nonneg fun j _ => by cases hEj : E' j <;> simp [hEj]; linarith; linarith)
        (by cases hbe : bitExitEvent (C m) ⟨0, h1⟩ E' <;> simp [hbe, boolToReal])
    have hrat_le : (n m : ℝ) * ε₁ / (minDist (C m) : ℝ) ≤ (n m : ℝ) ^ (1 - (τ - δ')) := by
      have h1' : (n m : ℝ) * ε₁ / (minDist (C m) : ℝ) ≤ (n m : ℝ) / (n m : ℝ) ^ (τ - δ') := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hε₁_le1 : ε₁ ≤ 1 := by linarith
        calc (n m : ℝ) * ε₁ * (n m : ℝ) ^ (τ - δ')
            ≤ (n m : ℝ) * 1 * (n m : ℝ) ^ (τ - δ') :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε₁_le1 (by positivity)) (by positivity)
          _ = (n m : ℝ) * (n m : ℝ) ^ (τ - δ') := by ring
          _ ≤ (n m : ℝ) * (minDist (C m) : ℝ) := mul_le_mul_of_nonneg_left hdist (by positivity)
      calc (n m : ℝ) * ε₁ / (minDist (C m) : ℝ)
          ≤ (n m : ℝ) / (n m : ℝ) ^ (τ - δ') := h1'
        _ = (n m : ℝ) ^ (1 : ℝ) / (n m : ℝ) ^ (τ - δ') := by rw [Real.rpow_one]
        _ = (n m : ℝ) ^ (1 - (τ - δ')) := (Real.rpow_sub (by positivity) _ _).symm
    have hexp_le : 1 - (τ - δ') + (-E) ≤ -(gap / 4) := by
      have hδ'_le : δ' ≤ gap / 4 := min_le_right _ _
      dsimp [E]; linarith
    have hnm_ge1 : (1 : ℝ) ≤ (n m : ℝ) := by exact_mod_cast (by omega : 1 ≤ n m)
    calc thetaBlk (C m) ε₁
        ≤ ((n m : ℝ) * ε₁ / (minDist (C m) : ℝ)) * bitExit (C m) ⟨0, h1⟩ ε₁ := hanchor
      _ ≤ (n m : ℝ) ^ (1 - (τ - δ')) * ((2 : ℝ) ^ E * (n m : ℝ) ^ (-E)) :=
          mul_le_mul hrat_le (le_trans hbit_bound hpow_n) hbe_nn (by positivity)
      _ = (2 : ℝ) ^ E * (n m : ℝ) ^ (1 - (τ - δ') + (-E)) := by
          rw [mul_comm ((2 : ℝ) ^ E), ← mul_assoc, ← Real.rpow_add (by positivity)]; ring
      _ ≤ (2 : ℝ) ^ E * (n m : ℝ) ^ (-(gap / 4)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnm_ge1 hexp_le) (by positivity)
      _ ≤ 1 / 2 := hnbig
  have hdec := stretched_exp_bec_decay (C m) hε0 hεε₁ (by linarith) hθ_half
  have hθ_exp : thetaBlk (C m) ε ≤ Real.exp (-Phi ε ε₁ * Real.sqrt (minDist (C m))) := by
    have h := hdec.2.1
    rwa [show -Real.sqrt (minDist (C m)) * Phi ε ε₁ = -Phi ε ε₁ * Real.sqrt (minDist (C m)) by ring] at h
  have hbC_exp : bC (C m) ε ≤ (n m : ℝ) * Real.exp (-Phi ε ε₁ * Real.sqrt (minDist (C m))) := by
    have h := hdec.2.2
    rwa [show -Real.sqrt (minDist (C m)) * Phi ε ε₁ = -Phi ε ε₁ * Real.sqrt (minDist (C m)) by ring] at h
  refine ⟨hθ_exp, hbC_exp, ?_⟩
  intro W hW
  have hmb := master_block_map_bound (C m) W
  have ha0 : 0 ≤ bmsAffinity W := Finset.sum_nonneg fun y _ =>
    mul_nonneg (W.prob_nonneg y) (Real.logb_nonneg (by norm_num) (by
      have hz : 0 ≤ bmsZ W y := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      linarith))
  exact le_trans hmb.1 (le_trans hmb.2 (le_trans (bC_mono (C m) ha0 hW (by linarith)) hbC_exp))

/-! ## 6. Theorem 1(4): Universal Minimum-Distance Constant `α_dist(R)` -/

/-- Classical integral asymptotic `∫_0^X (tanh(u/2) / u) du - ln X → γ + ln(2 / π)` as `X → ∞`. -/
def TanhIntegralAsymptotic (γ : ℝ) : Prop :=
  Tendsto (fun X : ℝ => (∫ u in (0 : ℝ)..X, Real.tanh (u / 2) / u) - Real.log X)
    atTop (𝓝 (γ + Real.log (2 / Real.pi)))

/-- **Theorem 1(4)** (`thm:universal`, Part 4): Universal logarithmic minimum-distance lower bound
`liminf_{m → ∞} d(C_m) / ln n_m ≥ α_dist(R)` (and `α_dist(1 - R)` for `{C_m⊥}`). -/
theorem universal_min_dist_bound (hHC : TwoPointHypercontractivity)
    {γ : ℝ} (hTanh : TanhIntegralAsymptotic γ)
    {n : ℕ → ℕ} (C : ∀ m, BinaryLinearCode (n m))
    (hDT : ∀ m, IsDoublyTransitiveCode (C m))
    (hn : Tendsto n atTop atTop)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hRate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R)) :
    (∀ ε > 0, ∀ᶠ m in atTop,
      alphaDist R γ - ε ≤ (minDist (C m) : ℝ) / Real.log (n m : ℝ)) ∧
    (∀ ε > 0, ∀ᶠ m in atTop,
      alphaDist (1 - R) γ - ε ≤ (minDist (dualCode (C m)) : ℝ) / Real.log (n m : ℝ)) := by
  have hprimal : ∀ (C' : ∀ m, BinaryLinearCode (n m)),
      (∀ m, IsDoublyTransitiveCode (C' m)) →
      ∀ {R' : ℝ}, 0 < R' → R' < 1 →
      Tendsto (fun m => codeRate (C' m)) atTop (𝓝 R') →
      ∀ ε > 0, ∀ᶠ m in atTop,
        alphaDist R' γ - ε ≤ (minDist (C' m) : ℝ) / Real.log (n m : ℝ) := by
    intro C' hDT' R' hR'0 hR'1 hRate' ε hε
    have hα_cont : ContinuousAt (fun t : ℝ => alphaDist t γ) R' := by
      have hF : Continuous (fun z : ℝ => ∫ v in z..(0 : ℝ), tanhDiv v) := by
        have hc := intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
          (fun a b => continuous_tanhDiv.intervalIntegrable a b) (0 : ℝ)
        have heq : (fun z : ℝ => ∫ v in z..(0 : ℝ), tanhDiv v) = fun z => -(∫ v in (0 : ℝ)..z, tanhDiv v) := by
          funext z; rw [intervalIntegral.integral_symm]
        rw [heq]; exact hc.neg
      have hfun : (fun t : ℝ => alphaDist t γ) =
          fun t => (2 * Real.exp γ / Real.pi) * Real.exp (∫ u in Real.log (t / (1 - t))..(0 : ℝ), tanhDiv u) := by
        funext t; unfold alphaDist; rw [integral_tanhDiv_eq]
      rw [hfun]
      have hu : ContinuousAt (fun t : ℝ => Real.log (t / (1 - t))) R' :=
        (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
          (show 1 - R' ≠ 0 from (sub_pos.mpr hR'1).ne')).log
          (show R' / (1 - R') ≠ 0 from (div_pos hR'0 (sub_pos.mpr hR'1)).ne')
      exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (hF.continuousAt.comp hu))
    obtain ⟨r₁, hr₁0, hr₁ball⟩ := Metric.continuousAt_iff.mp hα_cont (ε / 4) (by linarith)
    set p₀ := max ((1 - R') / 2) (1 - R' - r₁ / 2)
    have hp₀0 : 0 < p₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hp₀R : p₀ < 1 - R' := max_lt (by linarith) (by linarith)
    have hp₀1 : p₀ < 1 := by linarith
    have hαp₀ : alphaDist R' γ - ε / 4 < alphaDist (1 - p₀) γ := by
      have hdist : dist (1 - p₀) R' < r₁ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : 1 - R' - r₁ / 2 ≤ p₀ := le_max_right _ _
        linarith
      have h := hr₁ball hdist; rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
    have hlim_p : Tendsto (fun p : ℝ => (Real.exp (Gamma p p₀) - 1) / Real.log (1 / p))
        (𝓝[>] 0) (𝓝 (alphaDist (1 - p₀) γ)) := by
      have h1mp : Tendsto (fun p : ℝ => 1 - p) (𝓝[>] 0) (𝓝 1) := by
        have hc : ContinuousAt (fun p : ℝ => 1 - p) 0 := continuousAt_const.sub continuousAt_id
        have ht : Tendsto (fun p : ℝ => 1 - p) (𝓝[>] 0) (𝓝 (1 - 0)) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using ht
      have hX_top : Tendsto (fun p : ℝ => Real.log ((1 - p) / p)) (𝓝[>] 0) atTop := by
        have hdiv : Tendsto (fun p : ℝ => (1 - p) / p) (𝓝[>] 0) atTop := by
          simpa [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1)
            h1mp tendsto_inv_nhdsGT_zero
        exact Real.tendsto_log_atTop.comp hdiv
      have hTanh_p := hTanh.comp hX_top
      have hlog1p_top : Tendsto (fun p : ℝ => Real.log (1 / p)) (𝓝[>] 0) atTop := by
        have hinv : Tendsto (fun p : ℝ => 1 / p) (𝓝[>] 0) atTop := by
          simpa [one_div] using tendsto_inv_nhdsGT_zero
        exact Real.tendsto_log_atTop.comp hinv
      have hratio : Tendsto (fun p : ℝ => Real.log ((1 - p) / p) / Real.log (1 / p)) (𝓝[>] 0) (𝓝 1) := by
        have hev : ∀ᶠ p : ℝ in 𝓝[>] 0,
            Real.log ((1 - p) / p) / Real.log (1 / p) = 1 + Real.log (1 - p) / Real.log (1 / p) := by
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
          have hlogp : Real.log (1 / p) ≠ 0 := (Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))).ne'
          have hsplit : Real.log ((1 - p) / p) = Real.log (1 - p) + Real.log (1 / p) := by
            rw [← Real.log_mul (by linarith [hp.2]) (div_pos one_pos hp.1).ne']; congr 1; ring
          rw [hsplit, add_div, div_self hlogp, add_comm]
        rw [tendsto_congr' hev]
        have hlog1mp : Tendsto (fun p : ℝ => Real.log (1 - p)) (𝓝[>] 0) (𝓝 0) := by
          have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1mp
          simpa [Function.comp_def] using h
        simpa using tendsto_const_nhds.add (hlog1mp.div_atTop hlog1p_top)
      have h1divlog : Tendsto (fun p : ℝ => 1 / Real.log (1 / p)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog1p_top
      have hev_eq : ∀ᶠ p : ℝ in 𝓝[>] 0,
          (Real.exp (Gamma p p₀) - 1) / Real.log (1 / p) =
          Real.exp (∫ u in Real.log ((1 - p₀) / (1 - (1 - p₀)))..(0 : ℝ), Real.tanh (u / 2) / u) *
            Real.exp ((∫ u in (0 : ℝ)..Real.log ((1 - p) / p), Real.tanh (u / 2) / u) -
              Real.log (Real.log ((1 - p) / p))) *
            (Real.log ((1 - p) / p) / Real.log (1 / p)) - 1 / Real.log (1 / p) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with p hp
        have hXpos : 0 < Real.log ((1 - p) / p) :=
          Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
        have hG_split : Gamma p p₀ =
            (∫ u in Real.log ((1 - p₀) / (1 - (1 - p₀)))..(0 : ℝ), Real.tanh (u / 2) / u) +
            (∫ u in (0 : ℝ)..Real.log ((1 - p) / p), Real.tanh (u / 2) / u) := by
          have hsub : 1 - (1 - p₀) = p₀ := by ring
          rw [hsub]; unfold Gamma
          rw [← integral_tanhDiv_eq, ← integral_tanhDiv_eq, ← integral_tanhDiv_eq,
              intervalIntegral.integral_add_adjacent_intervals
                (continuous_tanhDiv.intervalIntegrable _ _) (continuous_tanhDiv.intervalIntegrable _ _)]
        rw [sub_div, hG_split, Real.exp_add]
        have hX_exp : Real.exp (∫ u in (0 : ℝ)..Real.log ((1 - p) / p), Real.tanh (u / 2) / u) =
            Real.exp ((∫ u in (0 : ℝ)..Real.log ((1 - p) / p), Real.tanh (u / 2) / u) -
              Real.log (Real.log ((1 - p) / p))) * Real.log ((1 - p) / p) := by
          rw [Real.exp_sub, Real.exp_log hXpos, div_mul_cancel₀ _ hXpos.ne']
        rw [hX_exp]; ring
      rw [tendsto_congr' hev_eq]
      have hlim_prod := ((tendsto_const_nhds (x := Real.exp (∫ u in Real.log ((1 - p₀) / (1 - (1 - p₀)))..(0 : ℝ), Real.tanh (u / 2) / u)).mul
        (Real.continuous_exp.continuousAt.tendsto.comp hTanh_p)).mul hratio).sub h1divlog
      have hlim_eq : Real.exp (∫ u in Real.log ((1 - p₀) / (1 - (1 - p₀)))..(0 : ℝ), Real.tanh (u / 2) / u) *
          Real.exp (γ + Real.log (2 / Real.pi)) * 1 - 0 = alphaDist (1 - p₀) γ := by
        unfold alphaDist
        rw [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < 2 / Real.pi)]
        ring
      rw [hlim_eq] at hlim_prod
      simpa [Function.comp_def] using hlim_prod
    obtain ⟨p, hp_gt, hp_in⟩ := ((hlim_p.eventually (lt_mem_nhds (by linarith : alphaDist R' γ - ε / 2 < alphaDist (1 - p₀) γ))).and
      (Ioo_mem_nhdsGT (lt_min hp₀0 (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    have hp0 : 0 < p := hp_in.1
    have hpp₀ : p < p₀ := lt_of_lt_of_le hp_in.2 (min_le_left _ _)
    have hp_half : p < 1 / 2 := lt_of_lt_of_le hp_in.2 (min_le_right _ _)
    have hlog1p_pos : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp0).mpr (by linarith))
    have hcont_δ : ContinuousAt (fun d : ℝ => (Real.exp ((1 - d) * Gamma p p₀) - 1) / Real.log (1 / p)) 0 :=
      ((Real.continuous_exp.continuousAt.comp ((continuousAt_const.sub continuousAt_id).mul continuousAt_const)).sub
        continuousAt_const).div_const _
    have hval0 : (Real.exp ((1 - 0) * Gamma p p₀) - 1) / Real.log (1 / p) =
        (Real.exp (Gamma p p₀) - 1) / Real.log (1 / p) := by simp
    obtain ⟨δ, hδ_gt, hδ_in⟩ := ((hcont_δ.tendsto.mono_left nhdsWithin_le_nhds |>.eventually
      (lt_mem_nhds (by rw [hval0]; linarith : alphaDist R' γ - 3 * ε / 4 < _))).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
    obtain ⟨m₀, hm₀, hamp⟩ := transitive_ode_amplification hHC hp0 hpp₀ hp₀1 hδ_in.1 hδ_in.2
    have hev_half := eventually_bitExit_le_half hHC C' hDT' hn hR'0 hR'1 hRate' hp₀0 hp₀R
    have hev_n : ∀ᶠ m in atTop, m₀ + 2 ≤ n m := hn.eventually (Filter.eventually_ge_atTop (m₀ + 2))
    have hev_rate : ∀ᶠ m in atTop, 0 < codeRate (C' m) ∧ codeRate (C' m) < 1 :=
      hRate'.eventually (Ioo_mem_nhds hR'0 hR'1)
    set c₀ := (Real.exp ((1 - δ) * Gamma p p₀) - 1) / Real.log (1 / p)
    have hc₀_pos : 0 < c₀ := by
      dsimp [c₀]
      have hG : 0 < Gamma p p₀ := Gamma_pos hp0 hpp₀ hp₀1
      have h1 : (1 : ℝ) < Real.exp ((1 - δ) * Gamma p p₀) :=
        Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hδ_in.2) hG)
      exact div_pos (by linarith) hlog1p_pos
    have hev_log_ratio : ∀ᶠ m in atTop, alphaDist R' γ - ε ≤ c₀ * (Real.log ((n m - 1 : ℕ) : ℝ) / Real.log (n m : ℝ)) := by
      have hlim_lr : Tendsto (fun m => Real.log ((n m - 1 : ℕ) : ℝ) / Real.log (n m : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ => Real.log ((k - 1 : ℕ) : ℝ) / Real.log (k : ℝ)) atTop (𝓝 1) := by
          have hev : ∀ᶠ k : ℕ in atTop,
              Real.log ((k - 1 : ℕ) : ℝ) / Real.log (k : ℝ) =
              1 + Real.log (1 - 1 / (k : ℝ)) / Real.log (k : ℝ) := by
            filter_upwards [Filter.eventually_ge_atTop 2] with k hk
            have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
            have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
            have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) * (1 - 1 / (k : ℝ)) := by
              rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; field_simp [hk_pos.ne']
            rw [hsub, Real.log_mul hk_pos.ne' (by
              have : (1 : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast (by omega : 1 < k))
              linarith), add_div, div_self hlogk]
          rw [tendsto_congr' hev]
          have hnum : Tendsto (fun k : ℕ => Real.log (1 - 1 / (k : ℝ))) atTop (𝓝 0) := by
            have hinv : Tendsto (fun k : ℕ => 1 - 1 / (k : ℝ)) atTop (𝓝 1) := by
              have h0 : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
              simpa using tendsto_const_nhds.sub h0
            have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hinv
            simpa [Function.comp_def] using h
          have hden : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
            Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
          simpa using tendsto_const_nhds.add (hnum.div_atTop hden)
        exact h1.comp hn
      have hlim_c := hlim_lr.const_mul c₀
      rw [mul_one] at hlim_c
      exact hlim_c.eventually (le_mem_nhds (by linarith))
    filter_upwards [hev_half, hev_n, hev_rate, hev_log_ratio] with m ⟨h1, hhalf⟩ hnm ⟨hr0, hr1⟩ hlr
    have hT : IsTransitivePerm (AutCode (C' m)) := by
      intro a b
      by_cases hab : a = b
      · subst hab; exact ⟨1, (AutCode (C' m)).one_mem, rfl⟩
      · obtain ⟨π, hπ, h1', _⟩ := hDT' m a b b a hab (Ne.symm hab)
        exact ⟨π, hπ, h1'⟩
    have hC0 : 0 < codeDim (C' m) := by
      unfold codeRate at hr0
      have hcd : (0 : ℝ) < (codeDim (C' m) : ℝ) := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < n m)).mp hr0
      exact_mod_cast hcd
    have hCn : codeDim (C' m) < n m := by
      unfold codeRate at hr1
      have hcd : (codeDim (C' m) : ℝ) < (n m : ℝ) := (div_lt_one (by positivity : (0 : ℝ) < n m)).mp hr1
      exact_mod_cast hcd
    have hnc := punctBitExitEvent_nonconst (C' m) h1 hT hC0 hCn
    have hbit_bound := hamp (by omega : m₀ ≤ n m - 1)
      (punctBitExitEvent_monotone (C' m) h1) (punctBitExitEvent_transitive (C' m) (by omega) (hDT' m))
      hnc.1 hnc.2 (by rw [boolMean_punctBitExitEvent]; exact hhalf)
    rw [boolMean_punctBitExitEvent] at hbit_bound
    have hwitness : p ^ (minDist (C' m) - 1) ≤ bitExit (C' m) ⟨0, h1⟩ p := by
      have hne_bot : C' m ≠ ⊥ := by intro h; unfold codeDim at hC0; rw [h, finrank_bot] at hC0; omega
      have hS_ne : { d : ℕ | ∃ c ∈ C' m, c ≠ 0 ∧ wt c = d }.Nonempty := by
        obtain ⟨c, hc, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        exact ⟨wt c, c, hc, hc_ne, rfl⟩
      obtain ⟨c₀, hc₀_mem, hc₀_ne, hc₀_wt⟩ := Nat.sInf_mem hS_ne
      have hex_i : ∃ i : Fin (n m), c₀ i = 1 := by
        by_contra hall; push Not at hall
        apply hc₀_ne; funext i
        have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases h01 (c₀ i) with h0 | h1'; exact h0; exact absurd h1' (hall i)
      obtain ⟨i₀, hi₀⟩ := hex_i
      obtain ⟨π, hπ, hπi⟩ := hT i₀ ⟨0, h1⟩
      let c := permAct π c₀
      have hc_mem : c ∈ C' m := hπ c₀ hc₀_mem
      have hc0 : c ⟨0, h1⟩ = 1 := by unfold c permAct; rw [← hπi, Equiv.symm_apply_apply]; exact hi₀
      have hc_wt : wt c = minDist (C' m) := by
        unfold minDist; rw [← hc₀_wt]; unfold wt supp c
        refine Finset.card_bij (fun i _ => π.symm i) ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
        · intro a _ b _ h; exact π.symm.injective h
        · intro j hj; rw [Finset.mem_filter] at hj
          refine ⟨π j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          unfold permAct; simpa using hj.2
      set S := (supp c).erase ⟨0, h1⟩
      have hS_card : S.card = minDist (C' m) - 1 := by
        have h0_mem : ⟨0, h1⟩ ∈ supp c := by simp [supp, hc0]
        rw [Finset.card_erase_of_mem h0_mem, ← hc_wt]; rfl
      have hp_S : p ^ S.card = ∑ E ∈ Finset.univ.filter (fun E : Fin (n m) → Bool => ∀ j ∈ S, E j = true),
          bernoulliProb p E := by
        have hfact : ∑ E : Fin (n m) → Bool,
            (∏ j : Fin (n m), if j ∈ S then (if E j then p else 0) else (if E j then p else 1 - p)) =
            ∏ j : Fin (n m), ∑ b : Bool, if j ∈ S then (if b then p else 0) else (if b then p else 1 - p) := by
          rw [← Fintype.prod_sum (fun (j : Fin (n m)) (b : Bool) =>
            if j ∈ S then (if b then p else 0) else (if b then p else 1 - p))]
        have hrhs : (∏ j : Fin (n m), ∑ b : Bool,
            if j ∈ S then (if b then p else 0) else (if b then p else 1 - p)) = p ^ S.card := by
          have hterm : ∀ j : Fin (n m),
              (∑ b : Bool, if j ∈ S then (if b then p else 0) else (if b then p else 1 - p)) =
              if j ∈ S then p else 1 := fun j => by
            by_cases hj : j ∈ S <;> simp [hj]
          simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          have hfilt_S : Finset.univ.filter (fun j : Fin (n m) => j ∈ S) = S := by ext j; simp
          rw [hfilt_S]
        rw [← hrhs, ← hfact]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun E : Fin (n m) → Bool => ∀ j ∈ S, E j = true)]
        have hzero : ∑ E ∈ Finset.univ.filter (fun E : Fin (n m) → Bool => ¬∀ j ∈ S, E j = true),
            (∏ j : Fin (n m), if j ∈ S then (if E j then p else 0) else (if E j then p else 1 - p)) = 0 := by
          apply Finset.sum_eq_zero; intro E hE
          rw [Finset.mem_filter] at hE; push Not at hE
          obtain ⟨j, hjS, hjF⟩ := hE.2
          have hjF' : E j = false := Bool.eq_false_iff.mpr hjF
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjS, hjF'])
        rw [hzero, add_zero]
        apply Finset.sum_congr rfl; intro E hE
        rw [Finset.mem_filter] at hE
        unfold bernoulliProb
        apply Finset.prod_congr rfl; intro j _
        by_cases hj : j ∈ S
        · simp [hj, hE.2 j hj]
        · simp [hj]
      rw [← hS_card, hp_S]
      unfold bitExit boolMean muExpect
      calc ∑ E ∈ Finset.univ.filter (fun E : Fin (n m) → Bool => ∀ j ∈ S, E j = true), bernoulliProb p E
          = ∑ E ∈ Finset.univ.filter (fun E : Fin (n m) → Bool => ∀ j ∈ S, E j = true),
              bernoulliProb p E * boolToReal (bitExitEvent (C' m) ⟨0, h1⟩ E) := by
            apply Finset.sum_congr rfl; intro E hE
            rw [Finset.mem_filter] at hE
            have hbe : bitExitEvent (C' m) ⟨0, h1⟩ E = true := by
              unfold bitExitEvent; rw [decide_eq_true_eq]
              refine ⟨c, hc_mem, hc0, fun j hj hEj => ?_⟩
              by_contra hcj
              have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩⟩
              exact Bool.false_ne_true (hEj.symm.trans (hE.2 j hjS))
            rw [hbe]; simp [boolToReal]
        _ ≤ ∑ E : Fin (n m) → Bool, bernoulliProb p E * boolToReal (bitExitEvent (C' m) ⟨0, h1⟩ E) :=
            Finset.sum_le_univ_sum_of_nonneg fun E => mul_nonneg
              (Finset.prod_nonneg fun j _ => by cases E j <;> simp [hp0.le, show p ≤ 1 by linarith])
              (by cases bitExitEvent (C' m) ⟨0, h1⟩ E <;> simp [boolToReal])
    have hcomb : p ^ (minDist (C' m) - 1) ≤
        ((n m - 1 : ℕ) : ℝ) ^ (-(Real.exp ((1 - δ) * Gamma p p₀) - 1)) :=
      le_trans hwitness hbit_bound
    have hlog_le := Real.log_le_log (pow_pos hp0 _) hcomb
    have hnm1_pos : (0 : ℝ) < ((n m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n m - 1)
    rw [Real.log_pow, Real.log_rpow hnm1_pos] at hlog_le
    have hlogp : Real.log p = -Real.log (1 / p) := by rw [one_div, Real.log_inv, neg_neg]
    rw [hlogp] at hlog_le
    have hd_ge : c₀ * Real.log ((n m - 1 : ℕ) : ℝ) ≤ (minDist (C' m) : ℝ) := by
      have h1' : (Real.exp ((1 - δ) * Gamma p p₀) - 1) * Real.log ((n m - 1 : ℕ) : ℝ) ≤
          ((minDist (C' m) - 1 : ℕ) : ℝ) * Real.log (1 / p) := by linarith
      have h2' : c₀ * Real.log ((n m - 1 : ℕ) : ℝ) ≤ ((minDist (C' m) - 1 : ℕ) : ℝ) := by
        dsimp [c₀]; rw [div_mul_eq_mul_div, div_le_iff₀ hlog1p_pos]; linarith
      have h3' : ((minDist (C' m) - 1 : ℕ) : ℝ) ≤ (minDist (C' m) : ℝ) := by
        exact_mod_cast Nat.sub_le (minDist (C' m)) 1
      linarith
    have hlogn_pos : 0 < Real.log (n m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n m))
    calc alphaDist R' γ - ε
        ≤ c₀ * (Real.log ((n m - 1 : ℕ) : ℝ) / Real.log (n m : ℝ)) := hlr
      _ = (c₀ * Real.log ((n m - 1 : ℕ) : ℝ)) / Real.log (n m : ℝ) := by ring
      _ ≤ (minDist (C' m) : ℝ) / Real.log (n m : ℝ) :=
          div_le_div_of_nonneg_right hd_ge hlogn_pos.le
  refine ⟨hprimal C hDT hR0 hR1 hRate, ?_⟩
  have hDT_dual : ∀ m, IsDoublyTransitiveCode (dualCode (C m)) := by
    intro m i₁ j₁ i₂ j₂ h1 h2
    obtain ⟨π, hπ, hπ1, hπ2⟩ := hDT m i₁ j₁ i₂ j₂ h1 h2
    refine ⟨π, ?_, hπ1, hπ2⟩
    intro u hu v hv
    have hv' : permAct π⁻¹ v ∈ C m := (AutCode (C m)).inv_mem hπ v hv
    have hdot := hu (permAct π⁻¹ v) hv'
    unfold dotF2 permAct at hdot ⊢
    rw [← Equiv.sum_comp π (fun i => u (π.symm i) * v i)]
    simpa [Equiv.Perm.inv_def] using hdot
  have hRate_dual : Tendsto (fun m => codeRate (dualCode (C m))) atTop (𝓝 (1 - R)) := by
    have hev : ∀ᶠ m in atTop, codeRate (dualCode (C m)) = 1 - codeRate (C m) := by
      filter_upwards [hn.eventually (Filter.eventually_ge_atTop 1)] with m hm
      unfold codeRate
      have hsum : (codeDim (C m) : ℝ) + (codeDim (dualCode (C m)) : ℝ) = (n m : ℝ) := by
        exact_mod_cast codeDim_add_dualCode (C m)
      have hn0 : (n m : ℝ) ≠ 0 := by positivity
      field_simp [hn0]; linarith
    rw [tendsto_congr' hev]
    exact tendsto_const_nhds.sub hRate
  exact hprimal (fun m => dualCode (C m)) hDT_dual (sub_pos.mpr hR1) (by linarith) hRate_dual

end InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity
