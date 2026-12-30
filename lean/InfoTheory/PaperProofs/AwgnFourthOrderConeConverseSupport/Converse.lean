import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CitedInputs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapAsymptotics
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Calibration
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapBijection
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ConeDeriv
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ExcessErrorIdentity
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.LocalLimit
import Mathlib.Topology.Sequences

/-!
# Converse Relative to Shannon's Cone Bound (Theorem 2)

Formalizes Section V-C of `paper/awgn-fourth-order-cone-converse/main.tex`:
- `HasEqualPowerCodeAvg_of_Max`: any maximal-error code has average ML error `≤ ε`.
- `cone_bound_avg`, `M_eq_cone_bound`: Shannon's cone bound `ln M_eq ≤ j_n`.
- `M_eq_max_le_M_eq`: `M_eq_max ≤ M_eq`.
- `j_n_tendsto_atTop`: `j_n → +∞`.
- `theorem2_converse_eventually`, `theorem2_converse`:
  for every uncovered-fraction profile `η` at `c_star P`,
  `limsup (ln M_eq - j_n) ≤ -Δ[η]`.
- `theorem2_converse_max_eventually`, `theorem2_converse_max`:
  the same upper bound for maximal-error codes `M_eq_max`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

/-! ### 1. Basic Code-Size Inequalities and Shannon's Cone Bound -/

/-- Any equal-power maximal-error code has ML average error `≤ ε`. -/
lemma HasEqualPowerCodeAvg_of_Max (sph : SphericalDisintegrationInput) {P ε : ℝ} {n M : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (h : HasEqualPowerCodeMax P ε n M) :
    HasEqualPowerCodeAvg P ε n M := by
  obtain ⟨hM, u, w, hu, hw_nn, hw_sum, hw_err, hw_int, hsup_int⟩ := h
  refine ⟨hM, u, hu, ?_⟩
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  -- For each θ, ∑_i w_i(θ) ψ_n(⟨u_i, θ⟩) ≤ ψ_n(max_j ⟨u_j, θ⟩)
  have hpt : ∀ θ : Fin n → ℝ,
      ∑ i : Fin M, w i θ * psi_n P n (innerProd (u i) θ) ≤
        psi_n P n (Finset.sup' Finset.univ Finset.univ_nonempty (fun j => innerProd (u j) θ)) := by
    intro θ
    set Smax := Finset.sup' Finset.univ Finset.univ_nonempty (fun j => innerProd (u j) θ)
    have h1 : ∑ i : Fin M, w i θ * psi_n P n (innerProd (u i) θ) ≤
        ∑ i : Fin M, w i θ * psi_n P n Smax := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hle : innerProd (u i) θ ≤ Smax :=
        Finset.le_sup' (f := fun j => innerProd (u j) θ) (Finset.mem_univ i)
      exact mul_le_mul_of_nonneg_left ((psi_n_strictMono hP (by omega)).monotone hle) (hw_nn i θ)
    calc
      ∑ i : Fin M, w i θ * psi_n P n (innerProd (u i) θ)
        ≤ ∑ i : Fin M, w i θ * psi_n P n Smax := h1
      _ = (∑ i : Fin M, w i θ) * psi_n P n Smax := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * psi_n P n Smax :=
          mul_le_mul_of_nonneg_right (hw_sum θ) (psi_n_pos (by omega) _)
      _ = psi_n P n Smax := one_mul _
  have h_int_sum : ∑ i : Fin M, ∫ θ, w i θ * psi_n P n (innerProd (u i) θ) ∂(unifSphere n) =
      ∫ θ, (∑ i : Fin M, w i θ * psi_n P n (innerProd (u i) θ)) ∂(unifSphere n) := by
    have haux : ∀ s : Finset (Fin M),
        ∑ i ∈ s, ∫ θ, w i θ * psi_n P n (innerProd (u i) θ) ∂(unifSphere n) =
          ∫ θ, (∑ i ∈ s, w i θ * psi_n P n (innerProd (u i) θ)) ∂(unifSphere n) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        have hs_int : Integrable (fun θ => ∑ i ∈ s, w i θ * psi_n P n (innerProd (u i) θ)) (unifSphere n) := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simpa using integrable_zero (Fin n → ℝ) ℝ (unifSphere n)
          | @insert b t hb iht =>
            simp_rw [Finset.sum_insert hb]
            exact (hw_int b).add iht
        rw [← integral_add (hw_int a) hs_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
        dsimp only; rw [Finset.sum_insert ha]
    exact haux Finset.univ
  have h_sum_int : Integrable (fun θ => ∑ i : Fin M, w i θ * psi_n P n (innerProd (u i) θ)) (unifSphere n) := by
    have haux : ∀ s : Finset (Fin M),
        Integrable (fun θ => ∑ i ∈ s, w i θ * psi_n P n (innerProd (u i) θ)) (unifSphere n) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using integrable_zero (Fin n → ℝ) ℝ (unifSphere n)
      | @insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hw_int b).add iht
    exact haux Finset.univ
  have h_int_le : ∑ i : Fin M, ∫ θ, w i θ * psi_n P n (innerProd (u i) θ) ∂(unifSphere n) ≤
      ∫ θ, psi_n P n (Finset.sup' Finset.univ Finset.univ_nonempty (fun j => innerProd (u j) θ))
        ∂(unifSphere n) := by
    rw [h_int_sum]
    exact MeasureTheory.integral_mono h_sum_int hsup_int hpt
  have h_sum_err : (M : ℝ) * (1 - ε) ≤
      ∑ i : Fin M, ∫ θ, w i θ * psi_n P n (innerProd (u i) θ) ∂(unifSphere n) := by
    have h1 : ∑ _i : Fin M, (1 - ε) ≤
        ∑ i : Fin M, ∫ θ, w i θ * psi_n P n (innerProd (u i) θ) ∂(unifSphere n) :=
      Finset.sum_le_sum fun i _ => by linarith [hw_err i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  unfold epsML
  have h2 : 1 - ε ≤ (1 / (M : ℝ)) *
      ∫ θ, psi_n P n (Finset.sup' Finset.univ Finset.univ_nonempty (fun j => innerProd (u j) θ))
        ∂(unifSphere n) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hM']
    linarith
  linarith

/-- Shannon's cone bound: any equal-power code with average error `≤ ε` satisfies `ln M ≤ j_n`. -/
lemma cone_bound_avg (sph : SphericalDisintegrationInput) {P ε : ℝ} {n M : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hε : ε ∈ Ioo (0 : ℝ) 1) (h : HasEqualPowerCodeAvg P ε n M) :
    Real.log (M : ℝ) ≤ j_n P ε n := by
  obtain ⟨hM, u, hu, herr⟩ := h
  have h_id := (lemma2_excess_error_identity sph hP hn hM hu).2
  have hFn_le : F_n P n (Real.log (M : ℝ)) ≤ F_n P n (j_n P ε n) := by
    rw [(F_n_j_n sph (P := P) hn hε.1 hε.2).2]
    linarith
  have hj_pos : 0 < j_n P ε n := (F_n_j_n sph (P := P) hn hε.1 hε.2).1
  by_cases hM1 : M = 1
  · subst hM1; simp [le_of_lt hj_pos]
  · have hM2 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
    have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM2
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hFn_le (F_n_strictMonoOn sph (P := P) hn hj_pos hlog_pos hgt)

/-- A size-1 equal-power code has average error `0 ≤ ε`. -/
lemma hasEqualPowerCodeAvg_one (sph : SphericalDisintegrationInput) {P ε : ℝ} {n : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hε : 0 ≤ ε) :
    HasEqualPowerCodeAvg P ε n 1 := by
  have : IsProbabilityMeasure (unifSphere n) := sph.unifSphere_prob n (by omega)
  let e1 : Fin n → ℝ := fun j => if j.val = 0 then 1 else 0
  have he1 : OnUnitSphere e1 := by
    unfold OnUnitSphere sqNorm e1
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj0]
    · intro h; exact absurd h0 h
  refine ⟨Nat.one_pos, fun _ => e1, fun _ => he1, ?_⟩
  -- For M = 1, epsML = 1 - ∫ ψ_n(⟨e1, θ⟩) dσ_n = 1 - ∫_{-1}^1 ψ_n(s) f_n(s) ds = 1 - ∫_{-1}^1 f_S(s) ds = 0
  have heps0 : epsML P n 1 Nat.one_pos (fun _ => e1) = 0 := by
    have h_id := (lemma2_excess_error_identity sph hP hn Nat.one_pos (fun _ => he1)).1
    have hD0 : ∀ t ∈ Icc (0 : ℝ) (1 : ℝ), D_code (fun _ : Fin 1 => e1) t = 0 := by
      intro t ht
      unfold D_code A_code coveredArea
      have heq : {θ : Fin n → ℝ | ∃ _ : Fin 1, c_code n 1 t ≤ innerProd e1 θ} =
          {θ : Fin n → ℝ | c_code n 1 t ≤ innerProd e1 θ} := by
        ext θ; simp
      rw [heq, sph.cap_measure hn e1 he1, min_eq_left ht.2]
      have hv : v_n n (c_code n 1 t) = t := by
        unfold c_code
        simp only [Nat.cast_one, div_one]
        by_cases h0 : t = 0
        · subst h0; unfold v_n_inv; simp [v_n_eq_zero_of_one_le le_rfl]
        · by_cases h1 : t = 1
          · subst h1; unfold v_n_inv; norm_num; exact v_n_neg_one sph hn
          · exact (v_n_v_n_inv sph hn ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩).2
      rw [hv, sub_self]
    have hint0 : ∫ t in Icc (0 : ℝ) (1 : ℝ), D_code (fun _ : Fin 1 => e1) t
        ∂(negG_stieltjes sph hP hn Nat.one_pos).measure = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hD0
    simp only [Nat.cast_one, Real.log_one, F_n, le_refl, ↓reduceIte, sub_zero] at h_id
    rw [h_id, hint0, mul_zero]
  rw [heps0]; exact hε

/-- `{M | HasEqualPowerCodeAvg P ε n M}` is nonempty and bounded above, so `M_eq` attains it
and satisfies `1 ≤ M_eq` and `ln M_eq ≤ j_n`. -/
lemma M_eq_spec (sph : SphericalDisintegrationInput) {P ε : ℝ} {n : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    1 ≤ M_eq P ε n ∧ HasEqualPowerCodeAvg P ε n (M_eq P ε n) ∧
    Real.log (M_eq P ε n : ℝ) ≤ j_n P ε n := by
  have hne : {M : ℕ | HasEqualPowerCodeAvg P ε n M}.Nonempty :=
    ⟨1, hasEqualPowerCodeAvg_one sph hP hn (le_of_lt hε.1)⟩
  have hbdd : BddAbove {M : ℕ | HasEqualPowerCodeAvg P ε n M} := by
    refine ⟨Nat.ceil (Real.exp (j_n P ε n)), fun M hM => ?_⟩
    have hlog := cone_bound_avg sph hP hn hε hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM.1
    have hle : (M : ℝ) ≤ Real.exp (j_n P ε n) := by
      rw [← Real.exp_log hM_pos]; exact Real.exp_le_exp.mpr hlog
    exact_mod_cast (hle.trans (Nat.le_ceil _))
  have hmem : HasEqualPowerCodeAvg P ε n (M_eq P ε n) := Nat.sSup_mem hne hbdd
  refine ⟨hmem.1, hmem, cone_bound_avg sph hP hn hε hmem⟩

/-- `M_eq_max ≤ M_eq` for `P > 0`, `ε ∈ (0, 1)`, `n ≥ 4`. -/
lemma M_eq_max_le_M_eq (sph : SphericalDisintegrationInput) {P ε : ℝ} {n : ℕ}
    (hP : 0 < P) (hn : 4 ≤ n) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    M_eq_max P ε n ≤ M_eq P ε n := by
  unfold M_eq_max M_eq
  by_cases hne : {M : ℕ | HasEqualPowerCodeMax P ε n M}.Nonempty
  · have hbdd : BddAbove {M : ℕ | HasEqualPowerCodeAvg P ε n M} := by
      refine ⟨Nat.ceil (Real.exp (j_n P ε n)), fun M hM => ?_⟩
      have hlog := cone_bound_avg sph hP hn hε hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM.1
      have hle : (M : ℝ) ≤ Real.exp (j_n P ε n) := by
        rw [← Real.exp_log hM_pos]; exact Real.exp_le_exp.mpr hlog
      exact_mod_cast (hle.trans (Nat.le_ceil _))
    exact csSup_le_csSup hbdd hne fun M hM => HasEqualPowerCodeAvg_of_Max sph hP hn hM
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- `j_n P ε n → +∞` as `n → ∞`. -/
lemma j_n_tendsto_atTop (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (j_n P ε) atTop atTop := by
  have hc_pos : 0 < c_star P := c_star_pos hP
  have hc_lt : c_star P < 1 := c_star_lt_one hP
  have hq := q_n_tendsto hF sph hP hε
  have hv_zero : Tendsto (fun n : ℕ => v_n n (c_star P / 2)) atTop (𝓝 0) :=
    tendsto_v_n_zero (by linarith) (by linarith)
  have hexp_zero : Tendsto (fun n : ℕ => Real.exp (-(j_n P ε n))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv_zero
      (Filter.Eventually.of_forall fun n => le_of_lt (Real.exp_pos _)) ?_
    filter_upwards [eventually_ge_atTop 4, hq.eventually (Ici_mem_nhds (by linarith : c_star P / 2 < c_star P))] with n hn hq_ge
    have hj_pos : 0 < j_n P ε n := (F_n_j_n sph (P := P) hn hε.1 hε.2).1
    rw [← v_n_r_n sph hn hj_pos]
    exact v_n_antitone hn hq_ge
  rw [Filter.tendsto_atTop]
  intro B
  have hev := hexp_zero.eventually (Iio_mem_nhds (Real.exp_pos (-B)))
  filter_upwards [hev] with n hn
  have h1 : -(j_n P ε n) < -B := Real.exp_lt_exp.mp hn
  linarith

/-! ### 2. Integrability of `D(t) / t²` for any Uncovered-Fraction Profile -/

/-- Excess uncovered fraction `D_η(t) = [η(t) - (1 - t)_+]_+`. -/
def D_prof (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  max (η t - max (1 - t) 0) 0

lemma D_prof_nonneg (η : ℝ → ℝ) (t : ℝ) : 0 ≤ D_prof η t := le_max_right _ _

lemma D_prof_continuousOn {c : ℝ} {η : ℝ → ℝ} (hη : IsUncoveredProfile c η) :
    ContinuousOn (D_prof η) (Ioi 0) := by
  unfold D_prof
  exact ((hη.1.sub ((continuousOn_const.sub continuousOn_id).sup continuousOn_const)).sup continuousOn_const)

lemma integrableOn_D_prof_div_sq (sph : SphericalDisintegrationInput) {c : ℝ} {η : ℝ → ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hη : IsUncoveredProfile c η) :
    IntegrableOn (fun t : ℝ => D_prof η t / t ^ 2) (Ioi 0) volume := by
  have hle_exp : ∀ t > 0, η t ≤ Real.exp (-t) := (proposition2_part_b sph hc.1 hc.2 hη).1
  have hcont : ContinuousOn (fun t : ℝ => D_prof η t / t ^ 2) (Ioi 0) :=
    (D_prof_continuousOn hη).div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (ne_of_gt ht.out)
  -- Split Ioi 0 = Ioc 0 1 ∪ Ioi 1
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  constructor
  · -- On (0, 1], 0 ≤ D_prof η t / t² ≤ 1/2 since e^{-t} - (1 - t) ≤ t²/2
    have hdom : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) volume :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi |>.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnn : 0 ≤ D_prof η t / t ^ 2 := div_nonneg (D_prof_nonneg η t) (sq_nonneg t)
    rw [Real.norm_of_nonneg hnn]
    have hle1 : D_prof η t ≤ t ^ 2 := by
      unfold D_prof
      refine max_le ?_ (sq_nonneg t)
      rw [max_eq_left (by linarith [ht.2])]
      have hexp : Real.exp (-t) ≤ 1 - t + t ^ 2 := by
        -- e^{-t} ≤ 1 / (1 + t) ≤ 1 - t + t² for t > 0
        have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
        have h2 : Real.exp (-t) ≤ (1 + t)⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ (by linarith [ht.1]) h1
        have h3 : (1 + t)⁻¹ ≤ 1 - t + t ^ 2 := by
          rw [inv_eq_one_div, div_le_iff₀ (by linarith [ht.1])]
          nlinarith [ht.1]
        linarith
      linarith [hle_exp t ht.1]
    exact (div_le_one (sq_pos_of_pos ht.1)).mpr hle1
  · -- On (1, ∞), 0 ≤ D_prof η t / t² ≤ 1 / t²
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi |>.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht.out
    have hnn : 0 ≤ D_prof η t / t ^ 2 := div_nonneg (D_prof_nonneg η t) (sq_nonneg t)
    rw [Real.norm_of_nonneg hnn]
    have hD_le1 : D_prof η t ≤ 1 := by
      unfold D_prof
      refine max_le ?_ zero_le_one
      have h1 := (hη.2.1 t ht0).2
      have h2 : 0 ≤ max (1 - t) 0 := le_max_right _ _
      linarith
    rw [Real.rpow_neg (le_of_lt ht0), ← one_div, show (t : ℝ) ^ (2 : ℝ) = t ^ 2 by norm_cast]
    exact div_le_div_of_nonneg_right hD_le1 (sq_nonneg t)

/-! ### 3. Theorem 2: Converse Relative to Shannon's Cone Bound -/

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (eventually form)**:
For `P > 0`, `ε ∈ (0, 1)`, and any uncovered-fraction profile `η` at `c_star P`,
for every `δ > 0`, eventually `ln M_eq(n, ε, P) - j_n(P, ε) ≤ -Δ[η] + δ`. -/
theorem theorem2_converse_eventually (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {η : ℝ → ℝ} (hη : IsUncoveredProfile (c_star P) η) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop, Real.log (M_eq P ε n : ℝ) - j_n P ε n ≤ -Delta_func η + δ := by
  intro δ hδ
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hc_mem : c_star P ∈ Ioo (0 : ℝ) 1 := ⟨c_star_pos hP, c_star_lt_one hP⟩
  have hkappa_pos : 0 < kappa P ε := by
    unfold kappa; exact div_pos (phi_pos _) (Real.sqrt_pos.mpr (V_awgn_pos hP))
  -- Extract a strictly increasing sequence ψ : ℕ → ℕ with ψ k ≥ 4 and ln M_eq(ψ k) - j_n(ψ k) > -Δ[η] + δ
  have h_extract : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, 4 ≤ ψ k ∧
      -Delta_func η + δ < Real.log (M_eq P ε (ψ k) : ℝ) - j_n P ε (ψ k) := by
    have hfreq : ∀ N : ℕ, ∃ n ≥ N, 4 ≤ n ∧ -Delta_func η + δ < Real.log (M_eq P ε n : ℝ) - j_n P ε n := by
      intro N
      obtain ⟨n, hn, hbad⟩ := Filter.frequently_atTop.mp hnot (max N 4)
      push Not at hbad
      exact ⟨n, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn, hbad⟩
    choose f hf_ge hf4 hf_gt using hfreq
    let ψ : ℕ → ℕ := Nat.rec (f 4) (fun _ prev => f (prev + 1))
    have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_succ_le (hf_ge (ψ k + 1))
    refine ⟨ψ, hψ_strict, fun k => ?_⟩
    cases k with
    | zero => exact ⟨hf4 4, hf_gt 4⟩
    | succ k => exact ⟨hf4 (ψ k + 1), hf_gt (ψ k + 1)⟩
  obtain ⟨ψ, hψ_strict, hψ_prop⟩ := h_extract
  -- Along ψ k, ℓ_k := ln M_eq(ψ k) - j_n(ψ k) ∈ [-Δ[η] + δ, 0] (compact!)
  have h_in_Icc : ∀ k, Real.log (M_eq P ε (ψ k) : ℝ) - j_n P ε (ψ k) ∈ Icc (-Delta_func η + δ) 0 := by
    intro k
    refine ⟨le_of_lt (hψ_prop k).2, ?_⟩
    have hcone := (M_eq_spec sph hP (hψ_prop k).1 hε).2.2
    linarith
  obtain ⟨ℓ, hℓ_mem, χ, hχ_strict, hℓ_lim⟩ := isCompact_Icc.tendsto_subseq h_in_Icc
  let φ : ℕ → ℕ := ψ ∘ χ
  have hφ_strict : StrictMono φ := hψ_strict.comp hχ_strict
  have hφ_atTop : Tendsto φ atTop atTop := hφ_strict.tendsto_atTop
  have hφ4 : ∀ k, 4 ≤ φ k := fun k => (hψ_prop (χ k)).1
  have hℓ_gt : -Delta_func η < ℓ := by linarith [hℓ_mem.1]
  have hℓ_le0 : ℓ ≤ 0 := hℓ_mem.2
  -- Choose 0 < α < β such that ∫_{Ioc α β} D_prof η t / t² > -ℓ
  have h_int_D := integrableOn_D_prof_div_sq sph hc_mem hη
  have h_exists_ab : ∃ α β : ℝ, 0 < α ∧ α < β ∧ -ℓ < ∫ t in Ioc α β, D_prof η t / t ^ 2 := by
    have h_tendsto_delta : Tendsto (fun m : ℕ =>
        ∫ t in Ioc (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2), D_prof η t / t ^ 2)
        atTop (𝓝 (Delta_func η)) := by
      unfold Delta_func
      have h_ind : Tendsto (fun m : ℕ =>
          ∫ t in Ioi (0 : ℝ), (Ioc (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2)).indicator
            (fun s => D_prof η s / s ^ 2) t)
          atTop (𝓝 (∫ t in Ioi (0 : ℝ), D_prof η t / t ^ 2)) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t => D_prof η t / t ^ 2)
          ?_ h_int_D ?_ ?_
        · intro m
          exact (h_int_D.aestronglyMeasurable.indicator measurableSet_Ioc)
        · intro m
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have hnn : 0 ≤ D_prof η t / t ^ 2 := div_nonneg (D_prof_nonneg η t) (sq_nonneg t)
          by_cases hmem : t ∈ Ioc (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2)
          · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hnn]
          · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hnn
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          obtain ⟨m₁, hm₁⟩ := exists_nat_gt (1 / t)
          obtain ⟨m₂, hm₂⟩ := exists_nat_gt t
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (max m₁ m₂)] with m hm
          have hm1 : (m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hm
          have hm2 : (m₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hm
          have hlo : 1 / ((m : ℝ) + 2) < t := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : 1 / t < (m : ℝ) + 2 := by linarith
            have h2 := (div_lt_iff₀ ht.out).mp h1
            linarith
          have hhi : t ≤ (m : ℝ) + 2 := by linarith
          rw [Set.indicator_of_mem (show t ∈ Ioc (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2) from ⟨hlo, hhi⟩)]
      refine h_ind.congr fun m => ?_
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (show Ioc (1 / ((m : ℝ) + 2)) ((m : ℝ) + 2) ⊆ Ioi 0 from
          fun t ht => lt_trans (by positivity) ht.1)]
    obtain ⟨m, hm⟩ := (h_tendsto_delta.eventually (Ioi_mem_nhds (by linarith : -ℓ < Delta_func η))).exists
    refine ⟨1 / ((m : ℝ) + 2), (m : ℝ) + 2, by positivity, ?_, hm⟩
    have h1 : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  obtain ⟨α, β, hα_pos, hαβ, h_int_gt⟩ := h_exists_ab
  -- Gap γ_gap = ∫_{Ioc α β} D/t² + ℓ > 0
  set γ_gap : ℝ := (∫ t in Ioc α β, D_prof η t / t ^ 2) + ℓ
  have hγ_pos : 0 < γ_gap := by linarith
  -- Choose δ₁ > 0 small enough that 3 * δ₁ * (1/α - 1/β) < γ_gap / 2
  have hinv_pos : 0 < 1 / α - 1 / β := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hα_pos hαβ
  set δ₁ : ℝ := γ_gap / (8 * (1 / α - 1 / β))
  have hδ₁_pos : 0 < δ₁ := by positivity
  -- Uniform continuity of D_prof η on [α, β]
  have hD_ucont : UniformContinuousOn (D_prof η) (Icc α β) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((D_prof_continuousOn hη).mono (fun t ht => lt_of_lt_of_le hα_pos ht.1))
  obtain ⟨ρ, hρ_pos, hρ_ucont⟩ := Metric.uniformContinuousOn_iff.mp hD_ucont (δ₁ / 2) (by linarith)
  -- Choose N ≥ 1 large enough that step h = (β - α) / N < min ρ (δ₁ / 2)
  obtain ⟨N_raw, hN_raw⟩ := exists_nat_gt ((β - α) / min ρ (δ₁ / 2))
  set N : ℕ := max N_raw 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set hstep : ℝ := (β - α) / (N : ℝ)
  have hh_pos : 0 < hstep := by positivity
  have hh_lt_min : hstep < min ρ (δ₁ / 2) := by
    dsimp only [hstep]
    rw [div_lt_iff₀ hN_pos]
    have hmin_pos : 0 < min ρ (δ₁ / 2) := lt_min hρ_pos (by linarith)
    have h1 := (div_lt_iff₀ hmin_pos).mp hN_raw
    have h2 : (N_raw : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N_raw 1
    nlinarith [h1, h2, hmin_pos]
  have hh_lt_ρ : hstep < ρ := lt_of_lt_of_le hh_lt_min (min_le_left _ _)
  have hh_lt_δ : hstep < δ₁ / 2 := lt_of_lt_of_le hh_lt_min (min_le_right _ _)
  -- Partition points t_j = α + j * hstep for j : Fin (N + 1)
  let pt : Fin (N + 1) → ℝ := fun j => α + (j : ℝ) * hstep
  have hpt_mem : ∀ j : Fin (N + 1), pt j ∈ Icc α β := fun j => by
    dsimp only [pt]; constructor
    · have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j.val; nlinarith
    · have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have : (N : ℝ) * hstep = β - α := by dsimp only [hstep]; field_simp [hN_pos.ne']
      nlinarith
  have hpt_pos : ∀ j : Fin (N + 1), 0 < pt j := fun j => lt_of_lt_of_le hα_pos (hpt_mem j).1
  -- Extract optimal codes u_k of size M_k = M_eq P ε (φ k)
  let Mseq : ℕ → ℕ := fun k => M_eq P ε (φ k)
  have hM_spec : ∀ k, 1 ≤ Mseq k ∧ HasEqualPowerCodeAvg P ε (φ k) (Mseq k) ∧
      Real.log (Mseq k : ℝ) ≤ j_n P ε (φ k) :=
    fun k => M_eq_spec sph hP (hφ4 k) hε
  choose hM_pos u_seq hu_sphere hu_err using fun k => (hM_spec k).2.1
  -- Mseq k → ∞ since ln (Mseq k) = j_n(φ k) + ℓ_k → +∞
  have hM_tendsto : Tendsto (fun k : ℕ => (Mseq k : ℝ)) atTop atTop := by
    have hlog_atTop : Tendsto (fun k : ℕ => Real.log (Mseq k : ℝ)) atTop atTop := by
      have hj_sub : Tendsto (fun k : ℕ => j_n P ε (φ k)) atTop atTop :=
        (j_n_tendsto_atTop hF sph hP hε).comp hφ_atTop
      have hsum := hj_sub.atTop_add hℓ_lim
      refine hsum.congr fun k => by dsimp only [Function.comp_apply, Mseq, φ]; ring
    refine (Real.tendsto_exp_atTop.comp hlog_atTop).congr fun k => ?_
    exact Real.exp_log (by exact_mod_cast hM_pos k)
  -- Constant β_seq n := |ℓ| + |ln α| + |ln β| + 2 for Lemma 3(b)
  set B_const : ℝ := |ℓ| + |Real.log α| + |Real.log β| + 2
  have hB_nn : 0 ≤ B_const := by positivity
  have hB_lim : Tendsto (fun n : ℕ => B_const / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ⟨h_in_Ioo, h_thresh⟩ := lemma3_part_b_threshold hF sph hP hε (fun _ => hB_nn) hB_lim
  have h_dens := lemma3_part_b_density hF sph hP hε (fun _ => hB_nn) hB_lim
  -- Step A: For each fixed t ∈ [α, β], liminf_{k → ∞} D_code (u_seq k) t ≥ D_prof η t
  have h_pointwise_D : ∀ t ∈ Icc α β, ∀ᶠ k : ℕ in atTop, D_prof η t - δ₁ / 2 ≤ D_code (u_seq k) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hα_pos ht.1
    -- Extend the subsequence (Mseq k, u_seq k, c_code (φ k) (Mseq k) t) to all n : ℕ
    classical
    let e1 : ∀ n, Fin n → ℝ := fun n j => if j.val = 0 then 1 else 0
    have he1 : ∀ n ≥ 4, OnUnitSphere (e1 n) := by
      intro n hn
      unfold OnUnitSphere sqNorm e1
      have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj; have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [hj0]
      · intro h; exact absurd h0 h
    let m_ext : ℕ → ℕ := fun n =>
      if h : ∃ k, φ k = n then Mseq (Classical.choose h)
      else max 1 (Nat.ceil (t / v_n n (c_star P)))
    let x_ext : ∀ n, Fin (m_ext n) → Fin n → ℝ := fun n =>
      if h : ∃ k, φ k = n then
        have heq : m_ext n = Mseq (Classical.choose h) := by dsimp only [m_ext]; simp [h]
        have hneq : φ (Classical.choose h) = n := Classical.choose_spec h
        fun i => hneq ▸ u_seq (Classical.choose h) (heq ▸ i)
      else fun _ => e1 n
    let c_ext : ℕ → ℝ := fun n =>
      if h : ∃ k, φ k = n then c_code (φ (Classical.choose h)) (Mseq (Classical.choose h)) t
      else c_star P
    -- Note that at n = φ k, Classical.choose h = k by injectivity of φ
    have hchoose_eq : ∀ k, (h : ∃ j, φ j = φ k) → Classical.choose h = k :=
      fun k h => hφ_strict.injective (Classical.choose_spec h)
    -- Bound |ℓ_k - ln t| ≤ B_const eventually
    have h_b_le : ∀ᶠ k : ℕ in atTop,
        |Real.log (Mseq k : ℝ) - j_n P ε (φ k) - Real.log t| ≤ B_const ∧ t < (Mseq k : ℝ) := by
      have h1 := hℓ_lim.eventually (Metric.closedBall_mem_nhds ℓ one_pos)
      have h2 := hM_tendsto.eventually (Filter.eventually_gt_atTop t)
      filter_upwards [h1, h2] with k hk1 hk2
      refine ⟨?_, hk2⟩
      rw [Real.dist_eq] at hk1
      change |Real.log (Mseq k : ℝ) - j_n P ε (φ k) - ℓ| ≤ 1 at hk1
      have hlogt : |Real.log t| ≤ |Real.log α| + |Real.log β| := by
        have hlo : Real.log α ≤ Real.log t := Real.log_le_log hα_pos ht.1
        have hhi : Real.log t ≤ Real.log β := Real.log_le_log ht_pos ht.2
        rw [abs_le]; constructor <;>
          linarith [neg_abs_le (Real.log α), le_abs_self (Real.log β),
            abs_nonneg (Real.log α), abs_nonneg (Real.log β)]
      have hdiff : Real.log (Mseq k : ℝ) - j_n P ε (φ k) - Real.log t =
          (Real.log (Mseq k : ℝ) - j_n P ε (φ k) - ℓ) + ℓ - Real.log t := by ring
      rw [hdiff]
      calc
        |(Real.log (Mseq k : ℝ) - j_n P ε (φ k) - ℓ) + ℓ - Real.log t|
          ≤ |(Real.log (Mseq k : ℝ) - j_n P ε (φ k) - ℓ) + ℓ| + |Real.log t| := abs_sub _ _
        _ ≤ |Real.log (Mseq k : ℝ) - j_n P ε (φ k) - ℓ| + |ℓ| + |Real.log t| := by
              gcongr; exact abs_add_le _ _
        _ ≤ 1 + |ℓ| + (|Real.log α| + |Real.log β|) := by linarith
        _ ≤ B_const := by dsimp only [B_const]; linarith
    -- Check c_ext → c_star P
    have hc_ext_lim : Tendsto c_ext atTop (𝓝 (c_star P)) := by
      rw [Metric.tendsto_atTop]
      intro ε' hε'
      have hq_ev := (q_n_tendsto hF sph hP hε).eventually (Metric.ball_mem_nhds (c_star P) (by linarith : 0 < ε' / 2))
      have hth_ev := h_thresh (ε' / 2) (by linarith)
      have h_sub_ev : ∀ᶠ k : ℕ in atTop,
          |c_code (φ k) (Mseq k) t - c_star P| < ε' := by
        filter_upwards [h_b_le, hφ_atTop.eventually hq_ev, hφ_atTop.eventually hth_ev,
            hφ_atTop.eventually h_in_Ioo, hφ_atTop.eventually (eventually_ge_atTop 4)] with k ⟨hb, htM⟩ hqk hthk ⟨hj_pos, _⟩ hn4
        set b := Real.log (Mseq k : ℝ) - j_n P ε (φ k) - Real.log t
        have hjb_eq : j_n P ε (φ k) + b = Real.log (Mseq k : ℝ) - Real.log t := by dsimp only [b]; ring
        have hjb_pos : 0 < Real.log (Mseq k : ℝ) - Real.log t := by
          rw [← Real.log_div (by exact_mod_cast (hM_pos k).ne') ht_pos.ne']
          exact Real.log_pos ((one_lt_div ht_pos).mpr htM)
        have hc_eq_rn : c_code (φ k) (Mseq k) t = r_n (φ k) (j_n P ε (φ k) + b) := by
          rw [hjb_eq]; unfold c_code r_n
          rw [neg_sub, Real.exp_sub, Real.exp_log ht_pos, Real.exp_log (by exact_mod_cast hM_pos k)]
        rw [hc_eq_rn]
        have h1 := hthk b hb
        have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((φ k : ℕ) : ℝ) := by
          rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ φ k)
        have h2 : |r_n (φ k) (j_n P ε (φ k) + b) - q_n P ε (φ k)| ≤ ε' / 2 := by
          have : 1 * |r_n (φ k) (j_n P ε (φ k) + b) - q_n P ε (φ k)| ≤
              Real.sqrt ((φ k : ℕ) : ℝ) * |r_n (φ k) (j_n P ε (φ k) + b) - q_n P ε (φ k)| :=
            mul_le_mul_of_nonneg_right hsq_ge1 (abs_nonneg _)
          linarith
        rw [Real.dist_eq] at hqk
        calc
          |r_n (φ k) (j_n P ε (φ k) + b) - c_star P|
            ≤ |r_n (φ k) (j_n P ε (φ k) + b) - q_n P ε (φ k)| + |q_n P ε (φ k) - c_star P| := abs_sub_le _ _ _
          _ < ε' / 2 + ε' / 2 := add_lt_add_of_le_of_lt h2 hqk
          _ = ε' := by ring
      rw [Filter.eventually_atTop] at h_sub_ev
      obtain ⟨K, hK⟩ := h_sub_ev
      refine ⟨φ K, fun n hn => ?_⟩
      dsimp only [c_ext]
      split_ifs with h
      · set k := Classical.choose h
        have hfk : φ k = n := Classical.choose_spec h
        have hkK : K ≤ k := by
          by_contra hlt; push Not at hlt
          have := hφ_strict hlt; omega
        rw [Real.dist_eq]
        exact hK k hkK
      · simp [hε']
    -- Check m_ext n * v_n n (c_ext n) → t
    have hmv_lim : Tendsto (fun n : ℕ => (m_ext n : ℝ) * v_n n (c_ext n)) atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε' hε'
      have hv0 := tendsto_v_n_zero hc_mem.1 hc_mem.2
      have hv_small : ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ v_n n (c_star P) < min ε' t := by
        filter_upwards [eventually_ge_atTop 4, hv0.eventually (Iio_mem_nhds (lt_min hε' ht_pos))] with n hn hlt
        exact ⟨hn, hlt⟩
      rw [Filter.eventually_atTop] at hv_small h_b_le
      obtain ⟨N₁, hN₁⟩ := hv_small
      obtain ⟨K₁, hK₁⟩ := h_b_le
      refine ⟨max N₁ (φ K₁), fun n hn => ?_⟩
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hn4 : 4 ≤ n := (hN₁ n hn1).1
      dsimp only [m_ext, c_ext]
      split_ifs with h
      · set k := Classical.choose h
        have hfk : φ k = n := Classical.choose_spec h
        have hkK : K₁ ≤ k := by
          by_contra hlt; push Not at hlt
          have := hφ_strict hlt
          have : φ K₁ ≤ n := le_trans (le_max_right _ _) hn
          omega
        have htM : t < (Mseq k : ℝ) := (hK₁ k hkK).2
        have hM_gt0 : (0 : ℝ) < (Mseq k : ℝ) := by exact_mod_cast hM_pos k
        have htm : t / (Mseq k : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht_pos hM_gt0, (div_lt_one hM_gt0).mpr htM⟩
        have hv_eq : v_n n (c_code (φ k) (Mseq k) t) = t / (Mseq k : ℝ) := by
          rw [← hfk]; exact (v_n_v_n_inv sph (hφ4 k) htm).2
        rw [hv_eq, mul_div_cancel₀ _ hM_gt0.ne', dist_self]
        exact hε'
      · have hv_pos : 0 < v_n n (c_star P) := by
          have := v_n_strictAntiOn hn4 (Ioo_subset_Icc_self ⟨by linarith [hc_mem.1], hc_mem.2⟩)
            (right_mem_Icc.mpr (by norm_num)) hc_mem.2
          rwa [v_n_eq_zero_of_one_le le_rfl] at this
        have hv_lt : v_n n (c_star P) < min ε' t := (hN₁ n hn1).2
        have h_ceil_ge1 : 1 ≤ Nat.ceil (t / v_n n (c_star P)) := by
          have : (1 : ℝ) < t / v_n n (c_star P) :=
            (one_lt_div hv_pos).mpr (lt_of_lt_of_le hv_lt (min_le_right _ _))
          exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
        rw [Nat.max_eq_right h_ceil_ge1]
        have hle1 : t / v_n n (c_star P) ≤ (Nat.ceil (t / v_n n (c_star P)) : ℝ) := Nat.le_ceil _
        have hlt2 : (Nat.ceil (t / v_n n (c_star P)) : ℝ) < t / v_n n (c_star P) + 1 :=
          Nat.ceil_lt_add_one (le_of_lt (div_pos ht_pos hv_pos))
        have h1 : t ≤ (Nat.ceil (t / v_n n (c_star P)) : ℝ) * v_n n (c_star P) :=
          (div_le_iff₀ hv_pos).mp hle1
        have h2 : (Nat.ceil (t / v_n n (c_star P)) : ℝ) * v_n n (c_star P) < t + v_n n (c_star P) := by
          have := mul_lt_mul_of_pos_right hlt2 hv_pos
          rw [add_mul, div_mul_cancel₀ _ hv_pos.ne', one_mul] at this
          exact this
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
    -- Apply IsUncoveredProfile to (m_ext, x_ext, c_ext)
    -- Wait: c_ext n ∈ (0, 1) holds for all large n (not necessarily all n ≥ 4); clamp c_ext into (0, 1) for small n!
    let c_ext' : ℕ → ℝ := fun n => if c_ext n ∈ Ioo (0 : ℝ) 1 then c_ext n else c_star P
    have hc_ext'_mem : ∀ n ≥ 4, c_ext' n ∈ Ioo (0 : ℝ) 1 := fun n _ => by
      dsimp only [c_ext']; split_ifs with h <;> assumption
    have hc_ext'_ev : c_ext' =ᶠ[atTop] c_ext := by
      filter_upwards [hc_ext_lim.eventually (Ioo_mem_nhds hc_mem.1 hc_mem.2)] with n hn
      have hn' : c_ext n ∈ Ioo (0 : ℝ) 1 := hn
      dsimp only [c_ext']; simp only [hn', ↓reduceIte]
    have hc_ext'_lim : Tendsto c_ext' atTop (𝓝 (c_star P)) := hc_ext_lim.congr' hc_ext'_ev.symm
    have hmv'_lim : Tendsto (fun n : ℕ => (m_ext n : ℝ) * v_n n (c_ext' n)) atTop (𝓝 t) :=
      hmv_lim.congr' (hc_ext'_ev.symm.mono fun n hn => by rw [hn])
    have hm_ge1 : ∀ n ≥ 4, 1 ≤ m_ext n := fun n _ => by
      dsimp only [m_ext]; split_ifs with h
      · exact hM_pos (Classical.choose h)
      · exact le_max_left _ _
    have hx_unit : ∀ n ≥ 4, ∀ i : Fin (m_ext n), OnUnitSphere (x_ext n i) := by
      intro n hn i
      dsimp only [x_ext]
      split_ifs with h
      · have hneq : φ (Classical.choose h) = n := Classical.choose_spec h
        have haux : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (v : Fin n₁ → ℝ), OnUnitSphere v → OnUnitSphere (he ▸ v) := by
          intro n₁ n₂ he v hv; subst he; exact hv
        exact haux hneq _ (hu_sphere (Classical.choose h) _)
      · exact he1 n hn
    have hliminf := hη.2.2 t ht_pos m_ext x_ext c_ext' hm_ge1 hx_unit hc_ext'_mem hc_ext'_lim hmv'_lim
    -- From η t ≤ liminf u_n, we get ∀ᶠ n, η t - δ₁ / 2 ≤ uncoveredFrac (x_ext n) (c_ext' n)
    have h_ev_uncov : ∀ᶠ n : ℕ in atTop, η t - δ₁ / 2 ≤ uncoveredFrac (x_ext n) (c_ext' n) := by
      have hlt : η t - δ₁ / 2 < liminf (fun n => uncoveredFrac (x_ext n) (c_ext' n)) atTop := by linarith
      have h_bdd : IsBoundedUnder (· ≥ ·) atTop (fun n => uncoveredFrac (x_ext n) (c_ext' n)) := by
        refine ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n => ?_)⟩
        unfold uncoveredFrac; exact ENNReal.toReal_nonneg
      exact (Filter.eventually_lt_of_lt_liminf hlt h_bdd).mono fun _ h => le_of_lt h
    -- Restrict to n = φ k where c_ext' (φ k) = c_code (φ k) (Mseq k) t
    filter_upwards [hφ_atTop.eventually h_ev_uncov, hφ_atTop.eventually hc_ext'_ev, h_b_le] with k hunc hce ⟨_, htM⟩
    have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩
    have hch : Classical.choose hex = k := hchoose_eq k hex
    have hce_val : c_ext' (φ k) = c_code (φ k) (Mseq k) t := by
      rw [hce]; dsimp only [c_ext]; simp only [hex, ↓reduceDIte, hch]
    have hunc_eq : uncoveredFrac (x_ext (φ k)) (c_ext' (φ k)) =
        uncoveredFrac (u_seq k) (c_code (φ k) (Mseq k) t) := by
      rw [hce_val]
      have haux_uncov : ∀ (k' : ℕ) (hfk : φ k' = φ k) (m' : ℕ) (hm' : m' = Mseq k'),
          k' = k →
          uncoveredFrac (fun i : Fin m' => hfk ▸ u_seq k' (hm' ▸ i)) (c_code (φ k) (Mseq k) t) =
            uncoveredFrac (u_seq k) (c_code (φ k) (Mseq k) t) := by
        intro k' hfk m' hm' hkk
        subst hkk; subst hm'; rfl
      have hxm : x_ext (φ k) =
          (fun i : Fin (m_ext (φ k)) =>
            (Classical.choose_spec hex) ▸
              u_seq (Classical.choose hex) ((by dsimp only [m_ext]; simp only [hex, ↓reduceDIte] : m_ext (φ k) = Mseq (Classical.choose hex)) ▸ i)) := by
        dsimp only [x_ext]; simp only [hex, ↓reduceDIte]
      rw [hxm]
      exact haux_uncov (Classical.choose hex) (Classical.choose_spec hex) (m_ext (φ k))
        (by dsimp only [m_ext]; simp only [hex, ↓reduceDIte]) hch
    rw [hunc_eq] at hunc
    -- Relate uncoveredFrac to D_code: A_code = 1 - uncoveredFrac, so min t 1 - A_code = uncoveredFrac - (1 - t)_+
    have hA_eq : A_code (u_seq k) t = 1 - uncoveredFrac (u_seq k) (c_code (φ k) (Mseq k) t) := by
      have : IsProbabilityMeasure (unifSphere (φ k)) := sph.unifSphere_prob (φ k) (by have := hφ4 k; omega)
      unfold A_code coveredArea uncoveredFrac
      have hcompl : {θ : Fin (φ k) → ℝ | ∀ i : Fin (Mseq k), innerProd (u_seq k i) θ < c_code (φ k) (Mseq k) t} =
          {θ : Fin (φ k) → ℝ | ∃ i : Fin (Mseq k), c_code (φ k) (Mseq k) t ≤ innerProd (u_seq k i) θ}ᶜ := by
        ext θ; simp [not_exists, not_le]
      have hmeas : MeasurableSet {θ : Fin (φ k) → ℝ | ∃ i : Fin (Mseq k), c_code (φ k) (Mseq k) t ≤ innerProd (u_seq k i) θ} := by
        have heq : {θ : Fin (φ k) → ℝ | ∃ i : Fin (Mseq k), c_code (φ k) (Mseq k) t ≤ innerProd (u_seq k i) θ} =
            ⋃ i : Fin (Mseq k), {θ | c_code (φ k) (Mseq k) t ≤ innerProd (u_seq k i) θ} := by ext θ; simp
        rw [heq]; refine MeasurableSet.iUnion fun i => ?_
        exact (isClosed_le continuous_const (by unfold innerProd; fun_prop)).measurableSet
      rw [hcompl, probReal_compl_eq_one_sub hmeas]; ring
    have hD_eq : D_code (u_seq k) t =
        uncoveredFrac (u_seq k) (c_code (φ k) (Mseq k) t) - max (1 - t) 0 := by
      unfold D_code; rw [hA_eq]
      rcases le_total t 1 with h1 | h1
      · rw [min_eq_left h1, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h1, max_eq_right (by linarith)]; ring
    have hD_nn : 0 ≤ D_code (u_seq k) t :=
      (D_code_bounds sph (hφ4 k) (hM_pos k) (hu_sphere k) ⟨le_of_lt ht_pos, le_of_lt htM⟩).1
    unfold D_prof
    rcases le_total (η t - max (1 - t) 0) 0 with hle0 | hge0
    · rw [max_eq_right hle0]; linarith [hD_nn, hδ₁_pos]
    · rw [max_eq_left hge0]; linarith [hD_eq, hunc]
  -- Step B: Uniform lower bound on D_code (u_seq k) across all grid points, hence on [α, β]
  have h_grid_D : ∀ᶠ k : ℕ in atTop, ∀ j : Fin (N + 1), D_prof η (pt j) - δ₁ / 2 ≤ D_code (u_seq k) (pt j) :=
    Filter.eventually_all.mpr fun j => h_pointwise_D (pt j) (hpt_mem j)
  -- Step C: Measure convergence for ν_k on each subinterval (pt j, pt (j+1)]
  have h_g_lim : ∀ j : Fin (N + 1),
      Tendsto (fun k : ℕ => Real.sqrt ((φ k : ℕ) : ℝ) * (g_code P (φ k) (Mseq k) (pt j) / (Mseq k : ℝ)))
        atTop (𝓝 (kappa P ε / pt j)) := by
    intro j
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    have h_dens_ev := h_dens (ε' * pt j) (mul_pos hε' (hpt_pos j))
    have h_b_ev : ∀ᶠ k : ℕ in atTop,
        |Real.log (Mseq k : ℝ) - j_n P ε (φ k) - Real.log (pt j)| ≤ B_const ∧ pt j < (Mseq k : ℝ) := by
      have h1 := hℓ_lim.eventually (Metric.closedBall_mem_nhds ℓ one_pos)
      have h2 := hM_tendsto.eventually (Filter.eventually_gt_atTop (pt j))
      filter_upwards [h1, h2] with k hk1 hk2
      refine ⟨?_, hk2⟩
      rw [Real.dist_eq] at hk1
      change |Real.log (Mseq k : ℝ) - j_n P ε (φ k) - ℓ| ≤ 1 at hk1
      have hlogt : |Real.log (pt j)| ≤ |Real.log α| + |Real.log β| := by
        have hlo : Real.log α ≤ Real.log (pt j) := Real.log_le_log hα_pos (hpt_mem j).1
        have hhi : Real.log (pt j) ≤ Real.log β := Real.log_le_log (hpt_pos j) (hpt_mem j).2
        rw [abs_le]; constructor <;>
          linarith [neg_abs_le (Real.log α), le_abs_self (Real.log β),
            abs_nonneg (Real.log α), abs_nonneg (Real.log β)]
      have hdiff : Real.log (Mseq k : ℝ) - j_n P ε (φ k) - Real.log (pt j) =
          (Real.log (Mseq k : ℝ) - j_n P ε (φ k) - ℓ) + ℓ - Real.log (pt j) := by ring
      rw [hdiff]
      calc
        |(Real.log (Mseq k : ℝ) - j_n P ε (φ k) - ℓ) + ℓ - Real.log (pt j)|
          ≤ |(Real.log (Mseq k : ℝ) - j_n P ε (φ k) - ℓ) + ℓ| + |Real.log (pt j)| := abs_sub _ _
        _ ≤ |Real.log (Mseq k : ℝ) - j_n P ε (φ k) - ℓ| + |ℓ| + |Real.log (pt j)| := by
              gcongr; exact abs_add_le _ _
        _ ≤ 1 + |ℓ| + (|Real.log α| + |Real.log β|) := by linarith
        _ ≤ B_const := by dsimp only [B_const]; linarith
    have hev : ∀ᶠ k : ℕ in atTop,
        |Real.sqrt ((φ k : ℕ) : ℝ) * (g_code P (φ k) (Mseq k) (pt j) / (Mseq k : ℝ)) -
          kappa P ε / pt j| ≤ ε' / 2 := by
      have h_dens_ev2 := h_dens (ε' * pt j / 2) (by positivity)
      filter_upwards [h_b_ev, hφ_atTop.eventually h_dens_ev2] with k ⟨hb, htM⟩ hdk
      have hEq11 := lemma2_g_div_M_eq_deriv sph hP (hφ4 k) (hM_pos k) (hpt_pos j) htM
      rw [hEq11]
      set b := Real.log (Mseq k : ℝ) - j_n P ε (φ k) - Real.log (pt j)
      have hjb : j_n P ε (φ k) + b = Real.log (Mseq k : ℝ) - Real.log (pt j) := by dsimp only [b]; ring
      rw [← hjb, show Real.sqrt ((φ k : ℕ) : ℝ) * (deriv (F_n P (φ k)) (j_n P ε (φ k) + b) / pt j) =
          (Real.sqrt ((φ k : ℕ) : ℝ) * deriv (F_n P (φ k)) (j_n P ε (φ k) + b)) / pt j by ring,
        ← sub_div, abs_div, abs_of_pos (hpt_pos j), div_le_iff₀ (hpt_pos j)]
      have := hdk b hb
      linarith
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hK k hk) (by linarith)
  -- Step D: Upper bound √(φ k) * (epsML - F_n(ln M_k)) → -kappa P ε * ℓ
  have h_upper_lim : ∀ᶠ k : ℕ in atTop,
      Real.sqrt ((φ k : ℕ) : ℝ) * (epsML P (φ k) (Mseq k) (hM_pos k) (u_seq k) -
        F_n P (φ k) (Real.log (Mseq k : ℝ))) ≤
      kappa P ε * (-ℓ + γ_gap / 4) := by
    have h_dens_ev := h_dens (kappa P ε * (γ_gap / 8) / (|ℓ| + 1)) (by positivity)
    have hℓ_ev := hℓ_lim.eventually (Metric.ball_mem_nhds ℓ (lt_min one_pos (by positivity) : 0 < min 1 (γ_gap / 8)))
    filter_upwards [hℓ_ev, hφ_atTop.eventually h_dens_ev, hφ_atTop.eventually h_in_Ioo] with k hℓk hdk ⟨hj_pos, _⟩
    set ℓk := Real.log (Mseq k : ℝ) - j_n P ε (φ k)
    have hℓk_le0 : ℓk ≤ 0 := by linarith [(hM_spec k).2.2]
    have hℓk_bd : |ℓk| ≤ B_const := by
      rw [Real.dist_eq] at hℓk
      change |ℓk - ℓ| < min 1 (γ_gap / 8) at hℓk
      have h1 : |ℓk - ℓ| < 1 := lt_of_lt_of_le hℓk (min_le_left _ _)
      have h2 := abs_sub_abs_le_abs_sub ℓk ℓ
      dsimp only [B_const]; linarith [abs_nonneg (Real.log α), abs_nonneg (Real.log β)]
    have hlog_eq : Real.log (Mseq k : ℝ) = j_n P ε (φ k) + ℓk := by dsimp only [ℓk]; ring
    have hFj : F_n P (φ k) (j_n P ε (φ k)) = ε := (F_n_j_n sph (P := P) (hφ4 k) hε.1 hε.2).2
    have h1 : epsML P (φ k) (Mseq k) (hM_pos k) (u_seq k) - F_n P (φ k) (Real.log (Mseq k : ℝ)) ≤
        F_n P (φ k) (j_n P ε (φ k)) - F_n P (φ k) (j_n P ε (φ k) + ℓk) := by
      rw [hFj, hlog_eq]; linarith [hu_err k]
    -- Apply MVT on [j_n + ℓk, j_n]
    have hmvt : ∃ b : ℝ, |b| ≤ B_const ∧
        F_n P (φ k) (j_n P ε (φ k)) - F_n P (φ k) (j_n P ε (φ k) + ℓk) =
          (-ℓk) * deriv (F_n P (φ k)) (j_n P ε (φ k) + b) := by
      rcases eq_or_lt_of_le hℓk_le0 with h0 | hlt
      · refine ⟨0, by simp [hB_nn], by rw [h0]; simp⟩
      · have hpos_l : 0 < j_n P ε (φ k) + ℓk := by linarith [(abs_le.mp hℓk_bd).1]
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (F_n P (φ k)) (deriv (F_n P (φ k)))
          (by linarith : j_n P ε (φ k) + ℓk < j_n P ε (φ k))
          (fun x hx => (hasDerivAt_F_n sph (P := P) (hφ4 k) (lt_of_lt_of_le hpos_l hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => (hasDerivAt_F_n sph (P := P) (hφ4 k) (lt_trans hpos_l hx.1)).differentiableAt.hasDerivAt)
        refine ⟨ξ - j_n P ε (φ k), ?_, ?_⟩
        · rw [abs_le]; constructor <;> linarith [hξ_mem.1, hξ_mem.2, (abs_le.mp hℓk_bd).1, hB_nn]
        · rw [show j_n P ε (φ k) + (ξ - j_n P ε (φ k)) = ξ by ring]
          have hsub : j_n P ε (φ k) - (j_n P ε (φ k) + ℓk) = -ℓk := by ring
          rw [hsub] at hξ_eq
          have := (eq_div_iff (by linarith : -ℓk ≠ 0)).mp hξ_eq
          linarith
    obtain ⟨b, hb, hFn_eq⟩ := hmvt
    have hdk_b := hdk b hb
    have hder_le : Real.sqrt ((φ k : ℕ) : ℝ) * deriv (F_n P (φ k)) (j_n P ε (φ k) + b) ≤
        kappa P ε + kappa P ε * (γ_gap / 8) / (|ℓ| + 1) := by
      linarith [(abs_le.mp hdk_b).2]
    have hneg_ℓk_le : -ℓk ≤ -ℓ + γ_gap / 8 := by
      rw [Real.dist_eq] at hℓk
      change |ℓk - ℓ| < min 1 (γ_gap / 8) at hℓk
      have := (abs_lt.mp (lt_of_lt_of_le hℓk (min_le_right _ _))).1
      linarith
    have hneg_ℓk_bd : -ℓk ≤ |ℓ| + 1 := by
      rw [Real.dist_eq] at hℓk
      change |ℓk - ℓ| < min 1 (γ_gap / 8) at hℓk
      have := (abs_lt.mp (lt_of_lt_of_le hℓk (min_le_left _ _))).1
      linarith [neg_abs_le ℓ]
    calc
      Real.sqrt ((φ k : ℕ) : ℝ) * (epsML P (φ k) (Mseq k) (hM_pos k) (u_seq k) -
          F_n P (φ k) (Real.log (Mseq k : ℝ)))
        ≤ Real.sqrt ((φ k : ℕ) : ℝ) * (F_n P (φ k) (j_n P ε (φ k)) - F_n P (φ k) (j_n P ε (φ k) + ℓk)) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = (-ℓk) * (Real.sqrt ((φ k : ℕ) : ℝ) * deriv (F_n P (φ k)) (j_n P ε (φ k) + b)) := by
            rw [hFn_eq]; ring
      _ ≤ (-ℓk) * (kappa P ε + kappa P ε * (γ_gap / 8) / (|ℓ| + 1)) :=
            mul_le_mul_of_nonneg_left hder_le (by linarith)
      _ = (-ℓk) * kappa P ε + (-ℓk) * (kappa P ε * (γ_gap / 8) / (|ℓ| + 1)) := by ring
      _ ≤ (-ℓ + γ_gap / 8) * kappa P ε + (|ℓ| + 1) * (kappa P ε * (γ_gap / 8) / (|ℓ| + 1)) := by
            gcongr
      _ = kappa P ε * (-ℓ + γ_gap / 4) := by
            have hne : |ℓ| + 1 ≠ 0 := by positivity
            field_simp [hne]; ring
  -- Step E: Combine lower bound (Step A/B/C) and upper bound (Step D) to reach a contradiction!
  -- Riemann sum lower bound: ∑_{j : Fin N} (D_prof η (pt j) - 2 δ₁) * (1/pt j - 1/pt (j+1)) > -ℓ + γ_gap / 2
  have h_riemann : -ℓ + γ_gap / 2 <
      ∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) * (1 / pt j.castSucc - 1 / pt j.succ) := by
    -- On each Ioc (pt j.castSucc) (pt j.succ), D_prof η t / t² ≤ (D_prof η (pt j.castSucc) + δ₁ / 2) / t²
    have h_int_split : ∫ t in Ioc α β, D_prof η t / t ^ 2 =
        ∑ j : Fin N, ∫ t in Ioc (pt j.castSucc) (pt j.succ), D_prof η t / t ^ 2 := by
      have h_aux : ∀ m : ℕ, m ≤ N →
          ∫ t in Ioc α (α + (m : ℝ) * hstep), D_prof η t / t ^ 2 =
            ∑ j : Fin m, ∫ t in Ioc (α + (j : ℝ) * hstep) (α + ((j : ℝ) + 1) * hstep),
              D_prof η t / t ^ 2 := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← ih (Nat.le_of_succ_le hm)]
          have h1 : α ≤ α + (m : ℝ) * hstep := by
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
          have h2 : α + (m : ℝ) * hstep ≤ α + ((m + 1 : ℕ) : ℝ) * hstep := by
            push_cast; nlinarith
          have hsplit : Ioc α (α + ((m + 1 : ℕ) : ℝ) * hstep) =
              Ioc α (α + (m : ℝ) * hstep) ∪ Ioc (α + (m : ℝ) * hstep) (α + ((m + 1 : ℕ) : ℝ) * hstep) :=
            (Set.Ioc_union_Ioc_eq_Ioc h1 h2).symm
          rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (h_int_D.mono_set (fun t ht => lt_trans hα_pos ht.1))
            (h_int_D.mono_set (fun t ht => lt_trans hα_pos (lt_of_le_of_lt h1 ht.1)))]
          push_cast; rfl
      have hN_eq : α + (N : ℝ) * hstep = β := by dsimp only [hstep]; field_simp [hN_pos.ne']; ring
      rw [← hN_eq, h_aux N le_rfl]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [pt]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; rfl
    have h_piece : ∀ j : Fin N,
        ∫ t in Ioc (pt j.castSucc) (pt j.succ), D_prof η t / t ^ 2 ≤
          (D_prof η (pt j.castSucc) + δ₁ / 2) * (1 / pt j.castSucc - 1 / pt j.succ) := by
      intro j
      have h_inv_int : ∫ t in Ioc (pt j.castSucc) (pt j.succ), (1 : ℝ) / t ^ 2 =
          1 / pt j.castSucc - 1 / pt j.succ := by
        have hle : pt j.castSucc ≤ pt j.succ := by
          dsimp only [pt]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; nlinarith
        rw [← intervalIntegral.integral_of_le hle]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => -(1 / t)) (f' := fun t : ℝ => 1 / t ^ 2)
          (a := pt j.castSucc) (b := pt j.succ)
          (fun t ht => by
            rw [uIcc_of_le hle] at ht
            have ht0 : 0 < t := lt_of_lt_of_le (hpt_pos j.castSucc) ht.1
            have h1 := ((hasDerivAt_id' t).inv ht0.ne').neg
            convert h1 using 1
            · ext s; simp [one_div]
            · field_simp [ht0.ne'])
          (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le hle]
            exact continuousOn_const.div (continuousOn_pow 2) fun t ht =>
              pow_ne_zero 2 (lt_of_lt_of_le (hpt_pos j.castSucc) ht.1).ne'))
        rw [hftc]; ring
      rw [← h_inv_int, ← integral_const_mul]
      refine setIntegral_mono_on (h_int_D.mono_set (fun t ht => lt_trans (hpt_pos j.castSucc) ht.1))
        ((ContinuousOn.integrableOn_Icc (continuousOn_const.div (continuousOn_pow 2) fun t ht =>
          pow_ne_zero 2 (lt_of_lt_of_le (hpt_pos j.castSucc) ht.1).ne')).mono_set Ioc_subset_Icc_self |>.const_mul _)
        measurableSet_Ioc fun t ht => ?_
      have ht_mem : t ∈ Icc α β := ⟨le_trans (hpt_mem j.castSucc).1 (le_of_lt ht.1),
        le_trans ht.2 (hpt_mem j.succ).2⟩
      have hdist : dist t (pt j.castSucc) < ρ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        have hsub : pt j.succ - pt j.castSucc = hstep := by
          dsimp only [pt]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; ring
        linarith [ht.2, hh_lt_ρ]
      have hclose := hρ_ucont t ht_mem (pt j.castSucc) (hpt_mem j.castSucc) hdist
      rw [Real.dist_eq] at hclose
      have hle : D_prof η t ≤ D_prof η (pt j.castSucc) + δ₁ / 2 := by linarith [(abs_lt.mp hclose).2]
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hle (sq_nonneg t)
    have h_sum_inv : ∑ j : Fin N, (1 / pt j.castSucc - 1 / pt j.succ) = 1 / α - 1 / β := by
      have htel : ∀ m : ℕ, m ≤ N →
          ∑ j : Fin m, (1 / (α + (j : ℝ) * hstep) - 1 / (α + ((j : ℝ) + 1) * hstep)) =
            1 / α - 1 / (α + (m : ℝ) * hstep) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (Nat.le_of_succ_le hm)]
          push_cast; ring
      have hN_eq : α + (N : ℝ) * hstep = β := by dsimp only [hstep]; field_simp [hN_pos.ne']; ring
      have h := htel N le_rfl
      rw [hN_eq] at h
      convert h using 2
      dsimp only [pt]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; rfl
    have h1 : ∫ t in Ioc α β, D_prof η t / t ^ 2 ≤
        (∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) * (1 / pt j.castSucc - 1 / pt j.succ)) +
        (5 / 2 : ℝ) * δ₁ * (1 / α - 1 / β) := by
      rw [h_int_split]
      calc
        ∑ j : Fin N, ∫ t in Ioc (pt j.castSucc) (pt j.succ), D_prof η t / t ^ 2
          ≤ ∑ j : Fin N, (D_prof η (pt j.castSucc) + δ₁ / 2) * (1 / pt j.castSucc - 1 / pt j.succ) :=
              Finset.sum_le_sum fun j _ => h_piece j
        _ = (∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) * (1 / pt j.castSucc - 1 / pt j.succ)) +
            (5 / 2 : ℝ) * δ₁ * (∑ j : Fin N, (1 / pt j.castSucc - 1 / pt j.succ)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) * (1 / pt j.castSucc - 1 / pt j.succ)) +
            (5 / 2 : ℝ) * δ₁ * (1 / α - 1 / β) := by rw [h_sum_inv]
    have h2 : (5 / 2 : ℝ) * δ₁ * (1 / α - 1 / β) = 5 / 16 * γ_gap := by
      dsimp only [δ₁]
      have h8ne : 8 * (1 / α - 1 / β) ≠ 0 := mul_ne_zero (by norm_num) hinv_pos.ne'
      rw [mul_div_assoc', div_mul_eq_mul_div,
        show (5 / 2 : ℝ) * γ_gap * (1 / α - 1 / β) = (5 / 16 * γ_gap) * (8 * (1 / α - 1 / β)) by ring,
        mul_div_cancel_right₀ _ h8ne]
    linarith [h1, h2]
  -- Now show that for large k, √(φ k) * (epsML - F_n(ln M_k)) > kappa P ε * (-ℓ + γ_gap / 3)
  have h_lower_lim : ∀ᶠ k : ℕ in atTop,
      kappa P ε * (-ℓ + γ_gap / 3) <
        Real.sqrt ((φ k : ℕ) : ℝ) * (epsML P (φ k) (Mseq k) (hM_pos k) (u_seq k) -
          F_n P (φ k) (Real.log (Mseq k : ℝ))) := by
    -- Convergence of the weighted Riemann sum ∑_j (D(pt j) - 2 δ₁) * ν_k((pt j, pt (j+1)])
    have h_sum_lim : Tendsto (fun k : ℕ =>
        ∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) *
          (Real.sqrt ((φ k : ℕ) : ℝ) * (g_code P (φ k) (Mseq k) (pt j.castSucc) / (Mseq k : ℝ)) -
            Real.sqrt ((φ k : ℕ) : ℝ) * (g_code P (φ k) (Mseq k) (pt j.succ) / (Mseq k : ℝ))))
        atTop (𝓝 (kappa P ε * ∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) *
          (1 / pt j.castSucc - 1 / pt j.succ))) := by
      have h1 : Tendsto (fun k : ℕ =>
          ∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) *
            (Real.sqrt ((φ k : ℕ) : ℝ) * (g_code P (φ k) (Mseq k) (pt j.castSucc) / (Mseq k : ℝ)) -
              Real.sqrt ((φ k : ℕ) : ℝ) * (g_code P (φ k) (Mseq k) (pt j.succ) / (Mseq k : ℝ))))
          atTop (𝓝 (∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) *
            (kappa P ε / pt j.castSucc - kappa P ε / pt j.succ))) := by
        have haux : ∀ s : Finset (Fin N),
            Tendsto (fun k : ℕ =>
              ∑ j ∈ s, (D_prof η (pt j.castSucc) - 2 * δ₁) *
                (Real.sqrt ((φ k : ℕ) : ℝ) * (g_code P (φ k) (Mseq k) (pt j.castSucc) / (Mseq k : ℝ)) -
                  Real.sqrt ((φ k : ℕ) : ℝ) * (g_code P (φ k) (Mseq k) (pt j.succ) / (Mseq k : ℝ))))
              atTop (𝓝 (∑ j ∈ s, (D_prof η (pt j.castSucc) - 2 * δ₁) *
                (kappa P ε / pt j.castSucc - kappa P ε / pt j.succ))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using tendsto_const_nhds
          | @insert a t ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (((h_g_lim a.castSucc).sub (h_g_lim a.succ)).const_mul _).add ih
        exact haux Finset.univ
      convert h1 using 1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h_ev_sum := h_sum_lim.eventually (Ioi_mem_nhds (mul_lt_mul_of_pos_left
      (by linarith : -ℓ + γ_gap / 3 < ∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) *
        (1 / pt j.castSucc - 1 / pt j.succ)) hkappa_pos))
    have hM_gt_β := hM_tendsto.eventually (Filter.eventually_gt_atTop β)
    filter_upwards [h_grid_D, h_ev_sum, hM_gt_β] with k hgrid hsum hβ_lt_M
    have h_id := (lemma2_excess_error_identity sph hP (hφ4 k) (hM_pos k) (hu_sphere k)).1
    rw [h_id]
    set μk := (negG_stieltjes sph hP (hφ4 k) (hM_pos k)).measure
    -- Bound ∫_{Icc 0 M} D_code ≥ ∫_{Ioc α β} D_code ≥ ∑_j (D(pt j) - 2 δ₁) * μk.real (Ioc (pt j) (pt (j+1)))
    have hD_int_Icc : IntegrableOn (D_code (u_seq k)) (Icc 0 (Mseq k : ℝ)) μk := by
      have : IsFiniteMeasure (μk.restrict (Icc 0 (Mseq k : ℝ))) := by
        constructor; rw [Measure.restrict_apply_univ]
        have hM' : (0 : ℝ) < (Mseq k : ℝ) := by exact_mod_cast hM_pos k
        have hsplit : Icc (0 : ℝ) (Mseq k : ℝ) = {0} ∪ Ioc 0 (Mseq k : ℝ) := by
          ext x; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
          constructor
          · intro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hlt, h2⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨le_rfl, le_of_lt hM'⟩
            · exact ⟨le_of_lt h1, h2⟩
        rw [hsplit]
        calc μk ({0} ∪ Ioc 0 (Mseq k : ℝ)) ≤ μk {0} + μk (Ioc 0 (Mseq k : ℝ)) := measure_union_le _ _
          _ = 0 + ENNReal.ofReal _ := by rw [negG_measure_singleton, StieltjesFunction.measure_Ioc]
          _ < ⊤ := by simp
      exact (D_code_continuousOn sph (hφ4 k) (hM_pos k) (hu_sphere k)).integrableOn_compact isCompact_Icc
    have h_ge_Ioc : ∫ t in Ioc α β, D_code (u_seq k) t ∂μk ≤
        ∫ t in Icc 0 (Mseq k : ℝ), D_code (u_seq k) t ∂μk := by
      refine setIntegral_mono_set hD_int_Icc ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (D_code_bounds sph (hφ4 k) (hM_pos k) (hu_sphere k) ht).1
      · exact Eventually.of_forall fun t ht => ⟨le_of_lt (lt_trans hα_pos ht.1), le_trans ht.2 (le_of_lt hβ_lt_M)⟩
    -- Split ∫_{Ioc α β} into ∑_j ∫_{Ioc (pt j) (pt (j+1))}
    have h_split_μ : ∫ t in Ioc α β, D_code (u_seq k) t ∂μk =
        ∑ j : Fin N, ∫ t in Ioc (pt j.castSucc) (pt j.succ), D_code (u_seq k) t ∂μk := by
      have h_aux : ∀ m : ℕ, m ≤ N →
          ∫ t in Ioc α (α + (m : ℝ) * hstep), D_code (u_seq k) t ∂μk =
            ∑ j : Fin m, ∫ t in Ioc (α + (j : ℝ) * hstep) (α + ((j : ℝ) + 1) * hstep),
              D_code (u_seq k) t ∂μk := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← ih (Nat.le_of_succ_le hm)]
          have h1 : α ≤ α + (m : ℝ) * hstep := by
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
          have h2 : α + (m : ℝ) * hstep ≤ α + ((m + 1 : ℕ) : ℝ) * hstep := by push_cast; nlinarith
          have h3 : α + ((m + 1 : ℕ) : ℝ) * hstep ≤ β := by
            have hmN : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
            have : (N : ℝ) * hstep = β - α := by dsimp only [hstep]; field_simp [hN_pos.ne']
            nlinarith
          have hsplit : Ioc α (α + ((m + 1 : ℕ) : ℝ) * hstep) =
              Ioc α (α + (m : ℝ) * hstep) ∪ Ioc (α + (m : ℝ) * hstep) (α + ((m + 1 : ℕ) : ℝ) * hstep) :=
            (Set.Ioc_union_Ioc_eq_Ioc h1 h2).symm
          rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hD_int_Icc.mono_set fun t ht => ⟨le_of_lt (lt_trans hα_pos ht.1), by linarith [ht.2, hβ_lt_M]⟩)
            (hD_int_Icc.mono_set fun t ht => ⟨le_of_lt (lt_of_lt_of_le hα_pos (le_trans h1 (le_of_lt ht.1))), by linarith [ht.2, hβ_lt_M]⟩)]
          push_cast; rfl
      have hN_eq : α + (N : ℝ) * hstep = β := by dsimp only [hstep]; field_simp [hN_pos.ne']; ring
      rw [← hN_eq, h_aux N le_rfl]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [pt]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; rfl
    -- Lower bound each subinterval using 1-Lipschitzness of D_code
    have h_piece_μ : ∀ j : Fin N,
        (D_prof η (pt j.castSucc) - 2 * δ₁) *
            (g_code P (φ k) (Mseq k) (pt j.castSucc) - g_code P (φ k) (Mseq k) (pt j.succ)) ≤
          ∫ t in Ioc (pt j.castSucc) (pt j.succ), D_code (u_seq k) t ∂μk := by
      intro j
      have hle_j : pt j.castSucc ≤ pt j.succ := by
        dsimp only [pt]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; nlinarith
      have hsub_Icc : Ioc (pt j.castSucc) (pt j.succ) ⊆ Icc 0 (Mseq k : ℝ) :=
        fun t ht => ⟨le_of_lt (lt_trans (hpt_pos j.castSucc) ht.1),
          le_trans ht.2 (le_trans (hpt_mem j.succ).2 (le_of_lt hβ_lt_M))⟩
      have hμ_val : μk.real (Ioc (pt j.castSucc) (pt j.succ)) =
          g_code P (φ k) (Mseq k) (pt j.castSucc) - g_code P (φ k) (Mseq k) (pt j.succ) :=
        negG_measure_Ioc sph hP (hφ4 k) (hM_pos k)
          ⟨le_of_lt (hpt_pos j.castSucc), le_trans (hpt_mem j.castSucc).2 (le_of_lt hβ_lt_M)⟩
          ⟨le_of_lt (hpt_pos j.succ), le_trans (hpt_mem j.succ).2 (le_of_lt hβ_lt_M)⟩ hle_j
      have hconst_int : ∫ _t in Ioc (pt j.castSucc) (pt j.succ), (D_prof η (pt j.castSucc) - 2 * δ₁) ∂μk =
          (D_prof η (pt j.castSucc) - 2 * δ₁) *
            (g_code P (φ k) (Mseq k) (pt j.castSucc) - g_code P (φ k) (Mseq k) (pt j.succ)) := by
        rw [setIntegral_const, smul_eq_mul, hμ_val, mul_comm]
      rw [← hconst_int]
      have hfin : μk (Ioc (pt j.castSucc) (pt j.succ)) < ⊤ := by
        rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_lt_top
      refine setIntegral_mono_on (integrableOn_const hfin.ne) (hD_int_Icc.mono_set hsub_Icc)
        measurableSet_Ioc fun t ht => ?_
      have hlip := D_code_lipschitz sph (hφ4 k) (hM_pos k) (hu_sphere k)
        ⟨le_of_lt (hpt_pos j.castSucc), le_trans (hpt_mem j.castSucc).2 (le_of_lt hβ_lt_M)⟩
        (hsub_Icc ht)
      have hsub_t : |t - pt j.castSucc| ≤ hstep := by
        rw [abs_of_pos (sub_pos.mpr ht.1)]
        have : pt j.succ - pt j.castSucc = hstep := by
          dsimp only [pt]; simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; ring
        linarith [ht.2]
      have h1 := hgrid j.castSucc
      linarith [(abs_le.mp (hlip.trans hsub_t)).1, hh_lt_δ]
    have h_total_ge :
        ∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) *
            (g_code P (φ k) (Mseq k) (pt j.castSucc) - g_code P (φ k) (Mseq k) (pt j.succ)) ≤
          ∫ t in Icc 0 (Mseq k : ℝ), D_code (u_seq k) t ∂μk := by
      refine le_trans ?_ h_ge_Ioc
      rw [h_split_μ]
      exact Finset.sum_le_sum fun j _ => h_piece_μ j
    have h_scaled :
        ∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) *
            (Real.sqrt ((φ k : ℕ) : ℝ) * (g_code P (φ k) (Mseq k) (pt j.castSucc) / (Mseq k : ℝ)) -
              Real.sqrt ((φ k : ℕ) : ℝ) * (g_code P (φ k) (Mseq k) (pt j.succ) / (Mseq k : ℝ))) ≤
          Real.sqrt ((φ k : ℕ) : ℝ) * ((1 / (Mseq k : ℝ)) * ∫ t in Icc 0 (Mseq k : ℝ), D_code (u_seq k) t ∂μk) := by
      have hfactor :
          ∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) *
              (Real.sqrt ((φ k : ℕ) : ℝ) * (g_code P (φ k) (Mseq k) (pt j.castSucc) / (Mseq k : ℝ)) -
                Real.sqrt ((φ k : ℕ) : ℝ) * (g_code P (φ k) (Mseq k) (pt j.succ) / (Mseq k : ℝ))) =
          Real.sqrt ((φ k : ℕ) : ℝ) * ((1 / (Mseq k : ℝ)) *
            ∑ j : Fin N, (D_prof η (pt j.castSucc) - 2 * δ₁) *
              (g_code P (φ k) (Mseq k) (pt j.castSucc) - g_code P (φ k) (Mseq k) (pt j.succ))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_total_ge (by positivity)) (Real.sqrt_nonneg _)
    exact lt_of_lt_of_le hsum h_scaled
  -- Contradiction from h_lower_lim and h_upper_lim!
  obtain ⟨k, hlo, hhi⟩ := (h_lower_lim.and h_upper_lim).exists
  have : kappa P ε * (-ℓ + γ_gap / 3) < kappa P ε * (-ℓ + γ_gap / 4) := lt_of_lt_of_le hlo hhi
  nlinarith [hkappa_pos, hγ_pos]

/-- Helper: `∀ δ > 0, ∀ᶠ n, f n ≤ L + δ` implies `limsup (f n : EReal) ≤ (L : EReal)`. -/
lemma ereal_limsup_le_of_eventually {f : ℕ → ℝ} {L : ℝ}
    (h : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, f n ≤ L + δ) :
    Filter.limsup (fun n : ℕ => ((f n : ℝ) : EReal)) atTop ≤ ((L : ℝ) : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  cases b with
  | bot => exact absurd hb (not_lt_of_ge bot_le)
  | top => exact le_top
  | coe r =>
    have hr : L < r := EReal.coe_lt_coe_iff.mp hb
    have hδ : 0 < r - L := sub_pos.mpr hr
    have hev := h (r - L) hδ
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with n hn
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- **Theorem 2 (`EReal` limsup form)**:
`limsup_{n→∞} (ln M_eq(n, ε, P) - j_n(P, ε)) ≤ -Δ[η]`. -/
theorem theorem2_converse (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {η : ℝ → ℝ} (hη : IsUncoveredProfile (c_star P) η) :
    Filter.limsup (fun n : ℕ => ((Real.log (M_eq P ε n : ℝ) - j_n P ε n : ℝ) : EReal)) atTop ≤
      ((-Delta_func η : ℝ) : EReal) :=
  ereal_limsup_le_of_eventually (theorem2_converse_eventually hF sph hP hε hη)

/-- **Theorem 2 (maximal-error, eventually form)**:
For maximal-error equal-power codes, for every `δ > 0`, eventually
`ln M_eq_max(n, ε, P) - j_n(P, ε) ≤ -Δ[η] + δ`. -/
theorem theorem2_converse_max_eventually (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {η : ℝ → ℝ} (hη : IsUncoveredProfile (c_star P) η) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop, Real.log (M_eq_max P ε n : ℝ) - j_n P ε n ≤ -Delta_func η + δ := by
  intro δ hδ
  filter_upwards [eventually_ge_atTop 4, theorem2_converse_eventually hF sph hP hε hη δ hδ] with n hn havg
  have hle_nat := M_eq_max_le_M_eq sph hP hn hε
  have hM_ge1 := (M_eq_spec sph hP hn hε).1
  have hlog_le : Real.log (M_eq_max P ε n : ℝ) ≤ Real.log (M_eq P ε n : ℝ) := by
    by_cases h0 : M_eq_max P ε n = 0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast hM_ge1)
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast hle_nat)
  linarith

/-- **Theorem 2 (maximal-error, `EReal` limsup form)**:
`limsup_{n→∞} (ln M_eq_max(n, ε, P) - j_n(P, ε)) ≤ -Δ[η]`. -/
theorem theorem2_converse_max (hF : FellerEdgeworthInput) (sph : SphericalDisintegrationInput)
    {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {η : ℝ → ℝ} (hη : IsUncoveredProfile (c_star P) η) :
    Filter.limsup (fun n : ℕ => ((Real.log (M_eq_max P ε n : ℝ) - j_n P ε n : ℝ) : EReal)) atTop ≤
      ((-Delta_func η : ℝ) : EReal) :=
  ereal_limsup_le_of_eventually (theorem2_converse_max_eventually hF sph hP hε hη)

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
