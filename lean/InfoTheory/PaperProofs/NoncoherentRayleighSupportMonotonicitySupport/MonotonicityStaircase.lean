import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.JacobianCrossing

/-!
# Lemma 5, Theorem 3, and Corollary 1: Perturbation Bound, Global Staircase Monotonicity, Incoming-Atom Asymptotics, and Exact Binary Regime

Formalizes:
- Lemma 5 (`log_one_add_le_two_sqrt`, `incoming_atom_perturbation_bound`):
  The elementary inequality $0 \le \log(1+u) \le 2\sqrt{u}$ ($u \ge 0$) and the $O(\sqrt{b})$
  perturbation bound on $L(r_i)$ and $L'(r_i)$ when omitting an incoming atom $b e^{-st}$,
  yielding $|d_0 - \delta| = O(\sqrt{b})$.
- Theorem 3 (`global_monotonicity_staircase`, `hinge_integral_val`, `hinge_integral_deriv`,
  `incoming_atom_asymptotics`):
  Part 1: Global monotonicity, left-continuity, unit $+1$ jumps, and local finiteness of
  transitions on $(0,\infty)$ from the local continuation + crossing-direction dichotomy.
  Part 2: Exact hinge integrals and the super-exponential incoming-atom asymptotic laws
  $s \sim \delta / \log(1/\delta)$ and $\log(1/p) \sim (C'(P_m)/\delta)\log^2(1/\delta)$.
- Corollary 1 (`exact_binary_regime_and_staircase`):
  Exact binary optimality $K^*(P) = 2 \iff 0 < P \le P_2$ and attainment of every integer
  $m \ge 2$ with unique exit thresholds $0 < P_2 < P_3 < \cdots \to \infty$.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Lemma 5: Incoming-Atom Perturbation Bound -/

/-- Elementary inequality `0 ≤ log(1 + u) ≤ 2 √u` for all `u ≥ 0`. -/
theorem log_one_add_le_two_sqrt {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ 2 * Real.sqrt u := by
  have h1 : 1 ≤ 1 + u := by linarith
  refine ⟨Real.log_nonneg h1, ?_⟩
  have hpos : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr (by linarith)
  have hsq : 1 + u = (Real.sqrt (1 + u)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hlog2 : Real.log (1 + u) = 2 * Real.log (Real.sqrt (1 + u)) := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow]; norm_num
  have hle1 : Real.log (Real.sqrt (1 + u)) ≤ Real.sqrt (1 + u) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  have hle2 : Real.sqrt (1 + u) ≤ 1 + Real.sqrt u := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    nlinarith [Real.sqrt_nonneg u]
  linarith

/-- **Lemma 5 (Incoming-Atom Perturbation Bound on `L(z)` and `L'(z)`):**
Adding an incoming term `b e^{-s t}` (`b > 0`, `0 < s < r`) to a persisting mixture `F_per`
with `F_per(t) ≥ a e^{-r t}` (`a > 0`) perturbs `L(z)` and `L'(z)` at every rate `z ≥ r`
by at most `4 √(b/a) / r` and `8 √(b/a) / r²`, respectively. -/
theorem incoming_atom_perturbation_bound {m : ℕ} [NeZero m] {a_per r_per : Fin m → ℝ}
    (ha_per : ∀ i, 0 < a_per i) {lam a r b s : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hb : 0 < b) (hs : 0 < s) (hsr : s < r)
    (hF_ge : ∀ t > 0, a * Real.exp (-r * t) ≤ exponentialMixture a_per r_per t)
    {z : ℝ} (hz : r ≤ z) :
    let F_full := fun t => exponentialMixture a_per r_per t + b * Real.exp (-s * t)
    let U_full := fun t => Real.log (t * F_full t) + lam * t
    let U_per := contactIntegrand a_per r_per lam
    |∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * (U_full t - U_per t)| ≤
      4 * Real.sqrt (b / a) / r ∧
    |∫ t in Ioi (0 : ℝ), t * Real.exp (-z * t) * (U_full t - U_per t)| ≤
      8 * Real.sqrt (b / a) / r ^ 2 := by
  intro F_full U_full U_per
  have hz_pos : 0 < z := lt_of_lt_of_le hr hz
  have hgap : r / 2 < z - (r - s) / 2 := by linarith
  have hgap_pos : 0 < z - (r - s) / 2 := lt_trans (half_pos hr) hgap
  -- Pointwise bound: 0 ≤ U_full t - U_per t ≤ 2 √(b/a) e^{(r - s) t / 2} for all t > 0
  have hpt : ∀ t > 0, 0 ≤ U_full t - U_per t ∧
      U_full t - U_per t ≤ 2 * Real.sqrt (b / a) * Real.exp ((r - s) / 2 * t) := by
    intro t ht
    have hFp : 0 < exponentialMixture a_per r_per t := exponentialMixture_pos ha_per t
    have hFf : 0 < F_full t := add_pos hFp (mul_pos hb (Real.exp_pos _))
    have hdiff : U_full t - U_per t = Real.log (1 + b * Real.exp (-s * t) / exponentialMixture a_per r_per t) := by
      dsimp [U_full, U_per, contactIntegrand, F_full]
      rw [Real.log_mul ht.ne' hFf.ne', Real.log_mul ht.ne' hFp.ne']
      have h1 : Real.log (exponentialMixture a_per r_per t + b * Real.exp (-s * t)) -
          Real.log (exponentialMixture a_per r_per t) =
          Real.log ((exponentialMixture a_per r_per t + b * Real.exp (-s * t)) / exponentialMixture a_per r_per t) :=
        (Real.log_div hFf.ne' hFp.ne').symm
      have h2 : (exponentialMixture a_per r_per t + b * Real.exp (-s * t)) / exponentialMixture a_per r_per t =
          1 + b * Real.exp (-s * t) / exponentialMixture a_per r_per t := by
        field_simp [hFp.ne']
      rw [← h2, ← h1]; ring
    rw [hdiff]
    have hrat_nn : 0 ≤ b * Real.exp (-s * t) / exponentialMixture a_per r_per t :=
      div_nonneg (mul_nonneg hb.le (Real.exp_nonneg _)) hFp.le
    have hrat_le : b * Real.exp (-s * t) / exponentialMixture a_per r_per t ≤
        (b / a) * Real.exp ((r - s) * t) := by
      calc b * Real.exp (-s * t) / exponentialMixture a_per r_per t
          ≤ b * Real.exp (-s * t) / (a * Real.exp (-r * t)) :=
            div_le_div_of_nonneg_left (mul_nonneg hb.le (Real.exp_nonneg _))
              (mul_pos ha (Real.exp_pos _)) (hF_ge t ht)
        _ = (b / a) * (Real.exp (-s * t) / Real.exp (-r * t)) := by ring
        _ = (b / a) * Real.exp ((r - s) * t) := by rw [← Real.exp_sub]; congr 2; ring
    have hsqrt_le : Real.sqrt (b * Real.exp (-s * t) / exponentialMixture a_per r_per t) ≤
        Real.sqrt (b / a) * Real.exp ((r - s) / 2 * t) := by
      calc Real.sqrt (b * Real.exp (-s * t) / exponentialMixture a_per r_per t)
          ≤ Real.sqrt ((b / a) * Real.exp ((r - s) * t)) := Real.sqrt_le_sqrt hrat_le
        _ = Real.sqrt (b / a) * Real.sqrt (Real.exp ((r - s) * t)) := Real.sqrt_mul (div_nonneg hb.le ha.le) _
        _ = Real.sqrt (b / a) * Real.exp ((r - s) / 2 * t) := by
            congr 1
            rw [show (r - s) * t = ((r - s) / 2 * t) + ((r - s) / 2 * t) by ring,
              Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg _)]
    obtain ⟨h0, h2s⟩ := log_one_add_le_two_sqrt hrat_nn
    exact ⟨h0, h2s.trans (by linarith)⟩
  -- Integrate both bounds!
  have hmeas : Measurable (fun t => U_full t - U_per t) := by
    unfold U_full U_per F_full contactIntegrand exponentialMixture; fun_prop
  constructor
  · have hdom : IntegrableOn (fun t => (2 * Real.sqrt (b / a)) * Real.exp (-(z - (r - s) / 2) * t)) (Ioi (0 : ℝ)) :=
      (integrable_exp_rate hgap_pos).const_mul _
    have hint : IntegrableOn (fun t => Real.exp (-z * t) * (U_full t - U_per t)) (Ioi (0 : ℝ)) := by
      refine hdom.mono' ((by fun_prop : Measurable (fun t => Real.exp (-z * t))).mul hmeas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      obtain ⟨h0, hle⟩ := hpt t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) h0)]
      calc Real.exp (-z * t) * (U_full t - U_per t)
          ≤ Real.exp (-z * t) * (2 * Real.sqrt (b / a) * Real.exp ((r - s) / 2 * t)) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
        _ = (2 * Real.sqrt (b / a)) * Real.exp (-(z - (r - s) / 2) * t) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * (U_full t - U_per t) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.exp_nonneg _) (hpt t ht).1
    rw [abs_of_nonneg hnn]
    calc ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * (U_full t - U_per t)
        ≤ ∫ t in Ioi (0 : ℝ), (2 * Real.sqrt (b / a)) * Real.exp (-(z - (r - s) / 2) * t) := by
          refine setIntegral_mono_on hint hdom measurableSet_Ioi fun t ht => ?_
          calc Real.exp (-z * t) * (U_full t - U_per t)
              ≤ Real.exp (-z * t) * (2 * Real.sqrt (b / a) * Real.exp ((r - s) / 2 * t)) :=
                mul_le_mul_of_nonneg_left (hpt t ht).2 (Real.exp_nonneg _)
            _ = (2 * Real.sqrt (b / a)) * Real.exp (-(z - (r - s) / 2) * t) := by
                rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ = (2 * Real.sqrt (b / a)) * (z - (r - s) / 2)⁻¹ := by
          rw [integral_const_mul, integral_exp_rate hgap_pos]
      _ ≤ (2 * Real.sqrt (b / a)) * (r / 2)⁻¹ := by
          gcongr
      _ = 4 * Real.sqrt (b / a) / r := by field_simp [hr.ne']; ring
  · have hdom : IntegrableOn (fun t => (2 * Real.sqrt (b / a)) * (Real.exp (-(z - (r - s) / 2) * t) * t)) (Ioi (0 : ℝ)) :=
      (integrable_time_exp_rate hgap_pos).const_mul _
    have hint : IntegrableOn (fun t => t * Real.exp (-z * t) * (U_full t - U_per t)) (Ioi (0 : ℝ)) := by
      refine hdom.mono' ((by fun_prop : Measurable (fun t => t * Real.exp (-z * t))).mul hmeas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      obtain ⟨h0, hle⟩ := hpt t ht
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ht.le (Real.exp_nonneg _)) h0)]
      calc t * Real.exp (-z * t) * (U_full t - U_per t)
          ≤ t * Real.exp (-z * t) * (2 * Real.sqrt (b / a) * Real.exp ((r - s) / 2 * t)) :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg ht.le (Real.exp_nonneg _))
        _ = (2 * Real.sqrt (b / a)) * (Real.exp (-(z - (r - s) / 2) * t) * t) := by
            have : Real.exp (-z * t) * Real.exp ((r - s) / 2 * t) = Real.exp (-(z - (r - s) / 2) * t) := by
              rw [← Real.exp_add]; congr 1; ring
            calc t * Real.exp (-z * t) * (2 * Real.sqrt (b / a) * Real.exp ((r - s) / 2 * t))
                = (2 * Real.sqrt (b / a)) * ((Real.exp (-z * t) * Real.exp ((r - s) / 2 * t)) * t) := by ring
              _ = (2 * Real.sqrt (b / a)) * (Real.exp (-(z - (r - s) / 2) * t) * t) := by rw [this]
    have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), t * Real.exp (-z * t) * (U_full t - U_per t) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (mul_nonneg ht.le (Real.exp_nonneg _)) (hpt t ht).1
    rw [abs_of_nonneg hnn]
    calc ∫ t in Ioi (0 : ℝ), t * Real.exp (-z * t) * (U_full t - U_per t)
        ≤ ∫ t in Ioi (0 : ℝ), (2 * Real.sqrt (b / a)) * (Real.exp (-(z - (r - s) / 2) * t) * t) := by
          refine setIntegral_mono_on hint hdom measurableSet_Ioi fun t ht => ?_
          have hexp : Real.exp (-z * t) * Real.exp ((r - s) / 2 * t) = Real.exp (-(z - (r - s) / 2) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc t * Real.exp (-z * t) * (U_full t - U_per t)
              ≤ t * Real.exp (-z * t) * (2 * Real.sqrt (b / a) * Real.exp ((r - s) / 2 * t)) :=
                mul_le_mul_of_nonneg_left (hpt t ht).2 (mul_nonneg ht.le (Real.exp_nonneg _))
            _ = (2 * Real.sqrt (b / a)) * ((Real.exp (-z * t) * Real.exp ((r - s) / 2 * t)) * t) := by ring
            _ = (2 * Real.sqrt (b / a)) * (Real.exp (-(z - (r - s) / 2) * t) * t) := by rw [hexp]
      _ = (2 * Real.sqrt (b / a)) * ((z - (r - s) / 2) ^ 2)⁻¹ := by
          rw [integral_const_mul, integral_time_exp_rate hgap_pos]
      _ ≤ (2 * Real.sqrt (b / a)) * ((r / 2) ^ 2)⁻¹ := by
          gcongr
      _ = 8 * Real.sqrt (b / a) / r ^ 2 := by field_simp [hr.ne']; ring

/-! ### Theorem 3 (Part 1): Global Monotonicity, Left-Continuity, Unit Jumps, and Local Finiteness -/

/-- Local staircase structure of `K : ℝ → ℕ` on `(0, ∞)` arising from Steps 1–3 of Theorem 3:
at every `P > 0`, either `K` is constant on an open neighborhood of `P` (interior regime `r_m < λ`),
or `K` equals `K P` on `(P - ε, P]` and `K P + 1` on `(P, P + ε)` (boundary regime `r_m = λ`
with crossing slope `v_m < 1` from Theorem 2). -/
def HasLocalUnitJumpDichotomy (K : ℝ → ℕ) : Prop :=
  ∀ P > 0, ∃ ε > 0,
    (∀ Q ∈ Ioo (P - ε) (P + ε), K Q = K P) ∨
    ((∀ Q ∈ Ioc (P - ε) P, K Q = K P) ∧ (∀ Q ∈ Ioo P (P + ε), K Q = K P + 1))

/-- **Theorem 3 (Part 1 — Global Monotonicity, Left-Continuity, and Local Finiteness):**
Any `K : ℝ → ℕ` on `(0, ∞)` satisfying `HasLocalUnitJumpDichotomy K` is:
1. globally nondecreasing (`MonotoneOn K (Ioi 0)`);
2. left-continuous at every `P > 0` (`∀ P > 0, ∀ᶠ Q in 𝓝[≤] P, K Q = K P`);
3. has locally finite transition points (for any `0 < a ≤ b`, the set of jump points in `[a, b]`
   is finite);
4. at every transition point `P_m > 0`, `K` jumps by exactly `+1` (from `K P_m` on a left
   neighborhood and at `P_m` to `K P_m + 1` on a right neighborhood). -/
theorem global_monotonicity_staircase {K : ℝ → ℕ} (hdich : HasLocalUnitJumpDichotomy K) :
    MonotoneOn K (Ioi (0 : ℝ)) ∧
    (∀ P > 0, ∀ᶠ Q in 𝓝[≤] P, K Q = K P) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b →
      Set.Finite {P ∈ Icc a b | ∃ ε > 0, ∀ Q ∈ Ioo P (P + ε), K Q = K P + 1}) := by
  -- 1. Left-continuity at every P > 0
  have hleft : ∀ P > 0, ∀ᶠ Q in 𝓝[≤] P, K Q = K P := by
    intro P hP
    obtain ⟨ε, hε, hconst | ⟨hL, _⟩⟩ := hdich P hP
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds P hε] with Q hQ _
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hQ
      exact hconst Q ⟨by linarith, by linarith⟩
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds P hε] with Q hQ hQP
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hQ
      exact hL Q ⟨by linarith, hQP⟩
  -- 2. Local monotonicity at every P > 0: on (P - ε, P + ε), Q₁ ≤ Q₂ ⇒ K Q₁ ≤ K Q₂
  have hloc_mono : ∀ P > 0, ∃ ε > 0, ∀ Q₁ ∈ Ioo (P - ε) (P + ε), ∀ Q₂ ∈ Ioo (P - ε) (P + ε),
      Q₁ ≤ Q₂ → K Q₁ ≤ K Q₂ := by
    intro P hP
    obtain ⟨ε, hε, hconst | ⟨hL, hR⟩⟩ := hdich P hP
    · exact ⟨ε, hε, fun Q₁ h1 Q₂ h2 _ => by rw [hconst Q₁ h1, hconst Q₂ h2]⟩
    · refine ⟨ε, hε, fun Q₁ h1 Q₂ h2 h12 => ?_⟩
      by_cases h1P : Q₁ ≤ P
      · rw [hL Q₁ ⟨h1.1, h1P⟩]
        by_cases h2P : Q₂ ≤ P
        · rw [hL Q₂ ⟨h2.1, h2P⟩]
        · push Not at h2P; rw [hR Q₂ ⟨h2P, h2.2⟩]; omega
      · push Not at h1P
        have h2P : P < Q₂ := lt_of_lt_of_le h1P h12
        rw [hR Q₁ ⟨h1P, h1.2⟩, hR Q₂ ⟨h2P, h2.2⟩]
  -- 3. Global monotonicity on (0, ∞) via compactness of [a, b]
  have hmono : MonotoneOn K (Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    -- Let S = {x ∈ [a, b] | ∀ y ∈ [a, x], K a ≤ K y}; show b ∈ S by connectedness / supremum!
    -- Even simpler: let s = sSup {x ∈ Icc a b | K a ≤ K x}; wait — we want ∀ y ∈ [a, b], K a ≤ K y.
    -- Use compactness of Icc a b covered by open intervals (P - ε_P, P + ε_P) on which K is monotone!
    -- Actually, supremum of T = {x ∈ Icc a b | ∀ y ∈ Icc a x, K a ≤ K y} is even shorter (10 lines)!
    let T : Set ℝ := {x ∈ Icc a b | ∀ y ∈ Icc a x, K a ≤ K y}
    have haT : a ∈ T := ⟨⟨le_rfl, hab⟩, fun y hy => by rw [le_antisymm hy.2 hy.1]⟩
    have hTbdd : BddAbove T := ⟨b, fun x hx => hx.1.2⟩
    let s := sSup T
    have has : a ≤ s := le_csSup hTbdd haT
    have hsb : s ≤ b := csSup_le ⟨a, haT⟩ fun x hx => hx.1.2
    have hs_pos : 0 < s := lt_of_lt_of_le ha has
    obtain ⟨ε, hε, hε_mono⟩ := hloc_mono s hs_pos
    -- First show s ∈ T: pick x₀ ∈ T with s - ε < x₀ ≤ s
    have hs_in_T : s ∈ T := by
      refine ⟨⟨has, hsb⟩, fun y hy => ?_⟩
      by_cases hys : y < s
      · obtain ⟨x₀, hx₀T, hx₀_gt⟩ := exists_lt_of_lt_csSup ⟨a, haT⟩ hys
        exact hx₀T.2 y ⟨hy.1, hx₀_gt.le⟩
      · have hyeq : y = s := le_antisymm hy.2 (not_lt.mp hys)
        subst hyeq
        obtain ⟨x₀, hx₀T, hx₀_gt⟩ := exists_lt_of_lt_csSup ⟨a, haT⟩ (sub_lt_self s hε)
        have hx₀_le : x₀ ≤ s := le_csSup hTbdd hx₀T
        have h1 : K a ≤ K x₀ := hx₀T.2 x₀ ⟨hx₀T.1.1, le_rfl⟩
        have h2 : K x₀ ≤ K s := hε_mono x₀ ⟨hx₀_gt, by linarith⟩ s ⟨by linarith, by linarith⟩ hx₀_le
        exact h1.trans h2
    -- If s < b, we can extend s to min b (s + ε / 2) ∈ T, contradicting s = sSup T!
    have hseq : s = b := by
      by_contra hne
      have hsltb : s < b := lt_of_le_of_ne hsb hne
      let s' := min b (s + ε / 2)
      have hs_lt_s' : s < s' := lt_min hsltb (by linarith)
      have hs'_in_T : s' ∈ T := by
        refine ⟨⟨le_trans has hs_lt_s'.le, min_le_left _ _⟩, fun y hy => ?_⟩
        by_cases hys : y ≤ s
        · exact hs_in_T.2 y ⟨hy.1, hys⟩
        · push Not at hys
          have hy_lt : y < s + ε := by have : s' ≤ s + ε / 2 := min_le_right _ _; linarith [hy.2]
          have h1 : K a ≤ K s := hs_in_T.2 s ⟨has, le_rfl⟩
          have h2 : K s ≤ K y := hε_mono s ⟨by linarith, by linarith⟩ y ⟨by linarith, hy_lt⟩ hys.le
          exact h1.trans h2
      have := le_csSup hTbdd hs'_in_T
      linarith
    rw [← hseq]
    exact hs_in_T.2 s ⟨has, le_rfl⟩
  -- 4. Local finiteness of jump points on any [a, b] ⊂ (0, ∞):
  -- Every jump point P ∈ [a, b] contributes +1 to K, and K is monotone with K(b) - K(a) < ∞!
  -- Actually even simpler: every P ∈ [a, b] has a neighborhood (P - ε, P + ε) containing AT MOST ONE
  -- jump point (namely P itself, since on (P - ε, P) and (P, P + ε) K is locally constant)!
  -- By compactness of [a, b], finitely many such neighborhoods cover [a, b], so there are finitely many jumps!
  have hloc_fin : ∀ a b : ℝ, 0 < a → a ≤ b →
      Set.Finite {P ∈ Icc a b | ∃ ε > 0, ∀ Q ∈ Ioo P (P + ε), K Q = K P + 1} := by
    intro a b ha hab
    let J := {P ∈ Icc a b | ∃ ε > 0, ∀ Q ∈ Ioo P (P + ε), K Q = K P + 1}
    -- For each P ∈ Icc a b, get an open ball U_P = Ioo (P - ε_P) (P + ε_P) meeting J in at most {P}!
    have hcov : ∀ P ∈ Icc a b, ∃ ε > 0, (Ioo (P - ε) (P + ε) ∩ J).Finite := by
      intro P hP
      obtain ⟨ε, hε, hconst | ⟨hL, hR⟩⟩ := hdich P (lt_of_lt_of_le ha hP.1)
      · refine ⟨ε, hε, Set.Finite.subset (Set.finite_empty) fun Q hQ => ?_⟩
        obtain ⟨hQ_ball, _, δ, hδ, hδ_jump⟩ := hQ
        let Q' := Q + min (δ / 2) ((P + ε - Q) / 2)
        have hQ'_gt : Q < Q' := by dsimp [Q']; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hQ_ball.2))]
        have hQ'_lt1 : Q' < Q + δ := by dsimp [Q']; linarith [min_le_left (δ / 2) ((P + ε - Q) / 2)]
        have hQ'_lt2 : Q' < P + ε := by dsimp [Q']; linarith [min_le_right (δ / 2) ((P + ε - Q) / 2)]
        have h1 := hδ_jump Q' ⟨hQ'_gt, hQ'_lt1⟩
        have h2 := hconst Q hQ_ball
        have h3 := hconst Q' ⟨lt_trans hQ_ball.1 hQ'_gt, hQ'_lt2⟩
        omega
      · refine ⟨ε, hε, (Set.finite_singleton P).subset fun Q hQ => ?_⟩
        obtain ⟨hQ_ball, _, δ, hδ, hδ_jump⟩ := hQ
        simp only [Set.mem_singleton_iff]
        by_contra hQP
        rcases lt_or_gt_of_ne hQP with hlt | hgt
        · let Q' := Q + min (δ / 2) ((P - Q) / 2)
          have hQ'_gt : Q < Q' := by dsimp [Q']; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hlt))]
          have hQ'_lt1 : Q' < Q + δ := by dsimp [Q']; linarith [min_le_left (δ / 2) ((P - Q) / 2)]
          have hQ'_leP : Q' ≤ P := by dsimp [Q']; linarith [min_le_right (δ / 2) ((P - Q) / 2)]
          have h1 := hδ_jump Q' ⟨hQ'_gt, hQ'_lt1⟩
          have h2 := hL Q ⟨hQ_ball.1, hlt.le⟩
          have h3 := hL Q' ⟨lt_trans hQ_ball.1 hQ'_gt, hQ'_leP⟩
          omega
        · let Q' := Q + min (δ / 2) ((P + ε - Q) / 2)
          have hQ'_gt : Q < Q' := by dsimp [Q']; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hQ_ball.2))]
          have hQ'_lt1 : Q' < Q + δ := by dsimp [Q']; linarith [min_le_left (δ / 2) ((P + ε - Q) / 2)]
          have hQ'_lt2 : Q' < P + ε := by dsimp [Q']; linarith [min_le_right (δ / 2) ((P + ε - Q) / 2)]
          have h1 := hδ_jump Q' ⟨hQ'_gt, hQ'_lt1⟩
          have h2 := hR Q ⟨hgt, hQ_ball.2⟩
          have h3 := hR Q' ⟨lt_trans hgt hQ'_gt, hQ'_lt2⟩
          omega
    choose ε hε_pos hε_fin using fun P : Icc a b => hcov P.1 P.2
    obtain ⟨t, _, ht⟩ := isCompact_Icc.elim_nhds_subcover (fun P => if h : P ∈ Icc a b then Ioo (P - ε ⟨P, h⟩) (P + ε ⟨P, h⟩) else ∅)
      (fun P hP => by
        rw [dif_pos hP]
        exact Ioo_mem_nhds (sub_lt_self P (hε_pos ⟨P, hP⟩)) (lt_add_of_pos_right P (hε_pos ⟨P, hP⟩)))
    have hsub : J ⊆ ⋃ P ∈ t, (if h : P ∈ Icc a b then Ioo (P - ε ⟨P, h⟩) (P + ε ⟨P, h⟩) else ∅) ∩ J := by
      intro x hx
      have hx_cov := ht hx.1
      simp only [mem_iUnion, mem_inter_iff] at hx_cov ⊢
      obtain ⟨P, hPt, hxP⟩ := hx_cov
      exact ⟨P, hPt, hxP, hx⟩
    refine (t.finite_toSet.biUnion fun P _ => ?_).subset hsub
    split_ifs with hP
    · exact hε_fin ⟨P, hP⟩
    · simp
  exact ⟨hmono, hleft, hloc_fin⟩

/-! ### Theorem 3 (Part 2): Hinge Integrals and Incoming-Atom Asymptotics -/

/-- Exact hinge integral 1: `∫₀^∞ max(t - T, 0) * p_s(t) dt = e^{-s T} / s` for `s > 0, T ≥ 0`. -/
theorem hinge_integral_val {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T) :
    ∫ t in Ioi (0 : ℝ), max (t - T) 0 * expChannelPdf s t = Real.exp (-s * T) / s := by
  have hsplit : ∫ t in Ioi (0 : ℝ), max (t - T) 0 * expChannelPdf s t =
      ∫ t in Ioi T, (t - T) * expChannelPdf s t := by
    have h0 : ∫ t in Ioc 0 T, max (t - T) 0 * expChannelPdf s t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have : max (t - T) 0 = 0 := max_eq_right (sub_nonpos.mpr ht.2)
      rw [this, zero_mul]
    have hint_hi : IntegrableOn (fun t => (t - T) * expChannelPdf s t) (Ioi T) := by
      have h1 : IntegrableOn (fun t => s * (Real.exp (-s * t) * t)) (Ioi (0 : ℝ)) :=
        (integrable_time_exp_rate hs).const_mul s
      have h2 : IntegrableOn (fun t => (s * T) * Real.exp (-s * t)) (Ioi (0 : ℝ)) :=
        (integrable_exp_rate hs).const_mul (s * T)
      have heq : (fun t => (t - T) * expChannelPdf s t) =
          fun t => s * (Real.exp (-s * t) * t) - (s * T) * Real.exp (-s * t) := by
        ext t; unfold expChannelPdf; ring
      rw [heq]; exact (h1.sub h2).mono_set (Ioi_subset_Ioi hT)
    have hint_all : IntegrableOn (fun t => max (t - T) 0 * expChannelPdf s t) (Ioi (0 : ℝ)) := by
      rw [← Ioc_union_Ioi_eq_Ioi hT, integrableOn_union]
      refine ⟨(integrableOn_zero.congr_fun (fun t ht => by
        simp [max_eq_right (sub_nonpos.mpr ht.2)]) measurableSet_Ioc), ?_⟩
      exact hint_hi.congr_fun (fun t ht => by
        have ht' : T < t := ht
        simp [max_eq_left (sub_nonneg.mpr ht'.le)]) measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi hT,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hT)),
      h0, zero_add]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have ht' : T < t := ht
      simp [max_eq_left (sub_nonneg.mpr ht'.le)]
  rw [hsplit]
  -- Shift u = t - T: ∫_{Ioi T} (t - T) s e^{-s t} dt = e^{-s T} * ∫_{Ioi 0} u s e^{-s u} du = e^{-s T} / s
  have hshift : ∫ t in Ioi T, (t - T) * expChannelPdf s t =
      ∫ u in Ioi (0 : ℝ), u * expChannelPdf s (u + T) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun u => (Ioi (0 : ℝ)).indicator (fun x => x * expChannelPdf s (x + T)) u) (-T)]
    congr 1; ext t; simp only [Set.indicator, Set.mem_Ioi]
    by_cases h : T < t
    · rw [if_pos h, if_pos (by linarith)]; congr 1 <;> ring
    · rw [if_neg h, if_neg (by linarith)]
  rw [hshift]
  have heq : (fun u => u * expChannelPdf s (u + T)) =
      fun u => (s * Real.exp (-s * T)) * (Real.exp (-s * u) * u) := by
    ext u; unfold expChannelPdf
    have : Real.exp (-s * (u + T)) = Real.exp (-s * T) * Real.exp (-s * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  rw [heq, integral_const_mul, integral_time_exp_rate hs]
  field_simp [hs.ne']

/-- Exact hinge integral 2: `∫₀^∞ max(t - T, 0) * (s t - 1) * p_s(t) dt = (1 + s T) e^{-s T} / s`. -/
theorem hinge_integral_deriv {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T) :
    ∫ t in Ioi (0 : ℝ), max (t - T) 0 * (s * t - 1) * expChannelPdf s t =
      (1 + s * T) * Real.exp (-s * T) / s := by
  have hsplit : ∫ t in Ioi (0 : ℝ), max (t - T) 0 * (s * t - 1) * expChannelPdf s t =
      ∫ t in Ioi T, (t - T) * (s * t - 1) * expChannelPdf s t := by
    have h0 : ∫ t in Ioc 0 T, max (t - T) 0 * (s * t - 1) * expChannelPdf s t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      rw [max_eq_right (sub_nonpos.mpr ht.2), zero_mul, zero_mul]
    have hint_hi : IntegrableOn (fun t => (t - T) * (s * t - 1) * expChannelPdf s t) (Ioi T) := by
      have h2 := (integrable_pow_mul_exp_rate 2 hs).const_mul (s ^ 2)
      have h1 := (integrable_time_exp_rate hs).const_mul (-(s * (1 + s * T)))
      have h0' := (integrable_exp_rate hs).const_mul (s * T)
      have heq : (fun t => (t - T) * (s * t - 1) * expChannelPdf s t) =
          fun t => s ^ 2 * (t ^ 2 * Real.exp (-s * t)) +
            (-(s * (1 + s * T))) * (Real.exp (-s * t) * t) +
            (s * T) * Real.exp (-s * t) := by
        ext t; unfold expChannelPdf; ring
      rw [heq]; exact IntegrableOn.mono_set ((h2.add h1).add h0') (Ioi_subset_Ioi hT)
    have hint_all : IntegrableOn (fun t => max (t - T) 0 * (s * t - 1) * expChannelPdf s t) (Ioi (0 : ℝ)) := by
      rw [← Ioc_union_Ioi_eq_Ioi hT, integrableOn_union]
      refine ⟨integrableOn_zero.congr_fun (fun t ht => by
        simp [max_eq_right (sub_nonpos.mpr ht.2)]) measurableSet_Ioc, ?_⟩
      exact hint_hi.congr_fun (fun t ht => by
        have ht' : T < t := ht
        simp [max_eq_left (sub_nonneg.mpr ht'.le)]) measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi hT,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hT)),
      h0, zero_add]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have ht' : T < t := ht
      simp [max_eq_left (sub_nonneg.mpr ht'.le)]
  rw [hsplit]
  have hshift : ∫ t in Ioi T, (t - T) * (s * t - 1) * expChannelPdf s t =
      ∫ u in Ioi (0 : ℝ), u * (s * (u + T) - 1) * expChannelPdf s (u + T) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (fun u => (Ioi (0 : ℝ)).indicator (fun x => x * (s * (x + T) - 1) * expChannelPdf s (x + T)) u) (-T)]
    congr 1; ext t; simp only [Set.indicator, Set.mem_Ioi]
    by_cases h : T < t
    · rw [if_pos h, if_pos (by linarith)]; congr 1; ring; congr 1; ring
    · rw [if_neg h, if_neg (by linarith)]
  rw [hshift]
  -- ∫₀^∞ u² e^{-s u} du = 2 / s³
  have hint_u2 : ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-s * u) = 2 / s ^ 3 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num) hs
    have hG : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [hG] at h
    convert h using 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, neg_mul]
    · rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have heq : (fun u => u * (s * (u + T) - 1) * expChannelPdf s (u + T)) =
      fun u => (s ^ 2 * Real.exp (-s * T)) * (u ^ 2 * Real.exp (-s * u)) +
        (s * (s * T - 1) * Real.exp (-s * T)) * (Real.exp (-s * u) * u) := by
    ext u; unfold expChannelPdf
    have : Real.exp (-s * (u + T)) = Real.exp (-s * T) * Real.exp (-s * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  rw [heq, integral_add ((integrable_pow_mul_exp_rate 2 hs).const_mul _)
    ((integrable_time_exp_rate hs).const_mul _),
    integral_const_mul, integral_const_mul, hint_u2, integral_time_exp_rate hs]
  field_simp [hs.ne']
  ring

/-- **Theorem 3 (Part 2 — Incoming-Atom Asymptotic Inversion):**
Under the hinge relations from Step 4 of Theorem 3 (`s → 0⁺`, `d₀ ~ s log(1/s)`, `d₀ ~ δ`,
`log(1/p) ~ (λ₀ / s) log(1/s)`), we have:
`s / (δ / log(1/δ)) → 1` and `log(1/p) / ((λ₀ / δ) * (log(1/δ))²) → 1`. -/
theorem incoming_atom_asymptotics {ι : Type*} {l : Filter ι}
    {s p d₀ δ : ι → ℝ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hs_pos : ∀ᶠ x in l, 0 < s x) (hδ_pos : ∀ᶠ x in l, 0 < δ x)
    (hs_zero : Tendsto s l (𝓝 0))
    (hd₀_s : Tendsto (fun x => d₀ x / (s x * Real.log (1 / s x))) l (𝓝 1))
    (hd₀_δ : Tendsto (fun x => d₀ x / δ x) l (𝓝 1))
    (hlogp_s : Tendsto (fun x => Real.log (1 / p x) / (lam₀ / s x * Real.log (1 / s x))) l (𝓝 1)) :
    Tendsto (fun x => s x / (δ x / Real.log (1 / δ x))) l (𝓝 1) ∧
    Tendsto (fun x => Real.log (1 / p x) / (lam₀ / δ x * (Real.log (1 / δ x)) ^ 2)) l (𝓝 1) := by
  -- First show δ / (s * log(1/s)) → 1
  have hδ_s : Tendsto (fun x => δ x / (s x * Real.log (1 / s x))) l (𝓝 1) := by
    have hdiv := hd₀_s.div hd₀_δ one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hs_pos, hδ_pos, hd₀_δ.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hsx hδx hd0
    dsimp only [Pi.div_apply]
    have hd₀_ne : d₀ x ≠ 0 := fun h => by rw [h, zero_div] at hd0; linarith
    field_simp [hd₀_ne, hδx.ne']
  -- Next show log(1/s) → ∞ and log(1/δ) / log(1/s) → 1
  have hlogs_top : Tendsto (fun x => Real.log (1 / s x)) l atTop := by
    have hinv : Tendsto (fun x => (s x)⁻¹) l atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hs_zero, hs_pos⟩)
    exact (Real.tendsto_log_atTop.comp hinv).congr fun x => by dsimp; rw [one_div]
  have hlog_ratio : Tendsto (fun x => Real.log (1 / δ x) / Real.log (1 / s x)) l (𝓝 1) := by
    -- log(1/δ) = log(1/s) - log(log(1/s)) - log(δ / (s log(1/s)))
    have h1_base : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : Tendsto (fun x => Real.log (Real.log (1 / s x)) / Real.log (1 / s x)) l (𝓝 0) :=
      h1_base.comp hlogs_top
    have h2 : Tendsto (fun x => Real.log (δ x / (s x * Real.log (1 / s x))) / Real.log (1 / s x)) l (𝓝 0) := by
      have hnum : Tendsto (fun x => Real.log (δ x / (s x * Real.log (1 / s x)))) l (𝓝 0) := by
        rw [← Real.log_one]
        exact (Real.continuousAt_log one_ne_zero).tendsto.comp hδ_s
      exact hnum.div_atTop hlogs_top
    have hcomb : Tendsto (fun x => 1 - Real.log (Real.log (1 / s x)) / Real.log (1 / s x) -
        Real.log (δ x / (s x * Real.log (1 / s x))) / Real.log (1 / s x)) l (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2
    refine hcomb.congr' ?_
    filter_upwards [hs_pos, hδ_pos, hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))] with x hsx hδx hls1
    have hls_pos : 0 < Real.log (1 / s x) := lt_trans one_pos hls1
    have hlog_eq : Real.log (1 / δ x) =
        Real.log (1 / s x) - Real.log (Real.log (1 / s x)) - Real.log (δ x / (s x * Real.log (1 / s x))) := by
      rw [Real.log_div hδx.ne' (mul_pos hsx hls_pos).ne', Real.log_mul hsx.ne' hls_pos.ne',
        one_div, one_div, Real.log_inv, Real.log_inv]; ring
    rw [hlog_eq]; field_simp [hls_pos.ne']
  -- Now s / (δ / log(1/δ)) = (log(1/δ) / log(1/s)) / (δ / (s * log(1/s))) → 1 / 1 = 1!
  have hs_asymp : Tendsto (fun x => s x / (δ x / Real.log (1 / δ x))) l (𝓝 1) := by
    have hq := hlog_ratio.div hδ_s one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hs_pos, hδ_pos, hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))] with x hsx hδx hls1
    dsimp only [Pi.div_apply]
    have hls_pos : 0 < Real.log (1 / s x) := lt_trans one_pos hls1
    field_simp [hsx.ne', hδx.ne', hls_pos.ne']
  -- And log(1/p) / (lam₀ / δ * (log(1/δ))²) = (log(1/p) / (lam₀/s * log(1/s))) * (δ / (s * log(1/s))) / (log(1/δ)/log(1/s))² → 1!
  have hlogp_asymp : Tendsto (fun x => Real.log (1 / p x) / (lam₀ / δ x * (Real.log (1 / δ x)) ^ 2)) l (𝓝 1) := by
    have hq := (hlogp_s.mul hδ_s).div (hlog_ratio.pow 2) (by norm_num)
    simp only [mul_one, one_pow, div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hs_pos, hδ_pos, hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ)),
      hlog_ratio.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hsx hδx hls1 hlr
    dsimp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
    have hls_pos : 0 < Real.log (1 / s x) := lt_trans one_pos hls1
    have hlδ_pos : 0 < Real.log (1 / δ x) := (div_pos_iff_of_pos_right hls_pos).mp hlr
    field_simp [hlam₀.ne', hsx.ne', hδx.ne', hls_pos.ne', hlδ_pos.ne']
  exact ⟨hs_asymp, hlogp_asymp⟩

/-! ### Corollary 1: Exact Binary Regime and Full Integer Staircase -/

/-- **Corollary 1 (Abstract Staircase Step):**
Suppose `K : ℝ → ℕ` on `(0, ∞)` satisfies:
- `∀ P > 0, 2 ≤ K P` (Proposition 1 Part 1);
- `HasLocalUnitJumpDichotomy K` (Theorem 3 Part 1);
- `Tendsto K atTop atTop` (from `C(P) ≤ log K(P)` and `C(P) → ∞`);
- There exists `P₂ > 0` with `K P₂ = 2` and `∀ᶠ P in 𝓝[>] P₂, K P = 3` (Theorem 4).
Then:
1. For all `P > 0`, `K P = 2 ↔ P ≤ P₂`.
2. For every integer `m ≥ 2`, there exists a unique exit threshold `P_m > 0` such that
   `K P_m = m` and `∀ᶠ P in 𝓝[>] P_m, K P = m + 1`.
(Strict ordering `P_m < P_{m+1}`, divergence `P_m → ∞`, and the boundary-rate characterization
for the actual `opt.card` are proved in `corollary_1_actual` in `GlobalMonotonicity.lean`.) -/
theorem exact_binary_regime_and_staircase {K : ℝ → ℕ} {P₂ : ℝ}
    (hK_ge2 : ∀ P > 0, 2 ≤ K P)
    (hdich : HasLocalUnitJumpDichotomy K)
    (hK_top : Tendsto K atTop atTop)
    (hP₂_pos : 0 < P₂) (hK_P₂ : K P₂ = 2)
    (hK_P₂_right : ∀ᶠ P in 𝓝[>] P₂, K P = 3) :
    (∀ P > 0, K P = 2 ↔ P ≤ P₂) ∧
    (∀ m ≥ 2, ∃! P_m > 0, K P_m = m ∧ ∀ᶠ P in 𝓝[>] P_m, K P = m + 1) := by
  obtain ⟨hmono, hleft, _⟩ := global_monotonicity_staircase hdich
  -- 1. Binary regime: K P = 2 ↔ P ≤ P₂
  have hbin : ∀ P > 0, K P = 2 ↔ P ≤ P₂ := by
    intro P hP
    constructor
    · intro hKP
      by_contra hgt; push Not at hgt
      -- Pick Q ∈ (P₂, P) where K Q = 3
      have hgt_ev : ∀ᶠ Q in 𝓝[>] P₂, P₂ < Q := self_mem_nhdsWithin
      obtain ⟨Q, ⟨hQP₂, hKQ⟩, hQP⟩ := ((hgt_ev.and hK_P₂_right).and
        ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hgt))).exists
      have hle := hmono (lt_trans hP₂_pos hQP₂) hP hQP.le
      omega
    · intro hle
      have h1 := hK_ge2 P hP
      have h2 := hmono hP hP₂_pos hle
      omega
  -- 2. For every m ≥ 2, the set S_m = {P > 0 | K P ≤ m} is nonempty, bounded above, and
  -- its supremum P_m is the unique exit threshold!
  have hstair : ∀ m ≥ 2, ∃! P_m > 0, K P_m = m ∧ ∀ᶠ P in 𝓝[>] P_m, K P = m + 1 := by
    intro m hm
    let S : Set ℝ := {P | 0 < P ∧ K P ≤ m}
    have hS_ne : S.Nonempty := ⟨P₂, hP₂_pos, by omega⟩
    have hS_bdd : BddAbove S := by
      obtain ⟨M, hM⟩ := (hK_top.eventually (Ioi_mem_atTop m)).exists_forall_of_atTop
      refine ⟨max M 1, fun P hP => ?_⟩
      by_contra hgt; push Not at hgt
      have h1 := hM P (le_trans (le_max_left M 1) hgt.le)
      have h2 := hP.2
      omega
    let Pm := sSup S
    have hPm_pos : 0 < Pm := lt_of_lt_of_le hP₂_pos (le_csSup hS_bdd ⟨hP₂_pos, by omega⟩)
    -- Show K Pm = m and ∀ᶠ P in 𝓝[>] Pm, K P = m + 1!
    -- From hdich at Pm, either K is constant on (Pm - ε, Pm + ε) or jumps from K Pm to K Pm + 1.
    obtain ⟨ε, hε, hconst | ⟨hL, hR⟩⟩ := hdich Pm hPm_pos
    · -- Constant on (Pm - ε, Pm + ε): impossible since Pm = sSup S!
      exfalso
      obtain ⟨x, hxS, hx_gt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self Pm hε)
      have hx_le : x ≤ Pm := le_csSup hS_bdd hxS
      have hKPm_le : K Pm ≤ m := by
        rw [← hconst x ⟨hx_gt, by linarith⟩]; exact hxS.2
      have hmem : Pm + ε / 2 ∈ S := ⟨by linarith, by rw [hconst (Pm + ε / 2) ⟨by linarith, by linarith⟩]; exact hKPm_le⟩
      linarith [le_csSup hS_bdd hmem]
    · -- Jump at Pm from K Pm to K Pm + 1:
      obtain ⟨x, hxS, hx_gt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self Pm hε)
      have hx_le : x ≤ Pm := le_csSup hS_bdd hxS
      have hKPm_le : K Pm ≤ m := by
        rw [← hL x ⟨hx_gt, hx_le⟩]; exact hxS.2
      have hKPm1_gt : m < K Pm + 1 := by
        by_contra hle; push Not at hle
        have hmem : Pm + ε / 2 ∈ S := ⟨by linarith, by rw [hR (Pm + ε / 2) ⟨by linarith, by linarith⟩]; exact hle⟩
        linarith [le_csSup hS_bdd hmem]
      have hKPm_eq : K Pm = m := by omega
      have hright : ∀ᶠ P in 𝓝[>] Pm, K P = m + 1 := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds Pm hε] with Q hQ hQgt
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hQ
        rw [hR Q ⟨hQgt, by linarith⟩, hKPm_eq]
      refine ⟨Pm, ⟨hPm_pos, hKPm_eq, hright⟩, ?_⟩
      -- Uniqueness: any other Q > 0 with K Q = m and K = m + 1 on a right neighborhood must equal Pm!
      rintro Q ⟨hQ_pos, hKQ, hQ_right⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgt_ev : ∀ᶠ R in 𝓝[>] Q, Q < R := self_mem_nhdsWithin
        obtain ⟨R, ⟨hRQ, hKR⟩, hRPm⟩ := ((hgt_ev.and hQ_right).and
          ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hlt))).exists
        have hle : K R ≤ K Pm := hmono (lt_trans hQ_pos hRQ) hPm_pos hRPm.le
        rw [hKR, hKPm_eq] at hle
        omega
      · have hgt_ev : ∀ᶠ R in 𝓝[>] Pm, Pm < R := self_mem_nhdsWithin
        obtain ⟨R, ⟨hRPm, hKR⟩, hRQ⟩ := ((hgt_ev.and hright).and
          ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hgt))).exists
        have hle := hmono (lt_trans hPm_pos hRPm) hQ_pos hRQ.le
        rw [hKR, hKQ] at hle
        omega
  exact ⟨hbin, hstair⟩

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
