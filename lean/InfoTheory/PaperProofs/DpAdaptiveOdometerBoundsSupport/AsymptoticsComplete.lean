import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.Asymptotics
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.Converses

/-!
# Section IV (Completion of Theorem 4): Two-Sided Ratio Bound and Theorem 4(c) from `(D1)` Validity

Closes Handover items 4 and 1:
- **Item 4 — Theorem 4(a) lower half (unconditional)**:
  - `deltaGauss_le_cgf`: `δ_Gauss(U; v) ≤ c(λ) exp(λ ((λ+1)/2 * v - U))` for all `v > 0, λ > 0, U : ℝ`.
  - `opt_gauss_le_UbarHS`: `OPT_Gauss δ_g v ≤ Ū^{HS,μ}_{δ_g}(v)` for every `DiscreteMixture μ`.
  - `asymptotic_opt_ratio_two_sided`: both `1 ≤ Ū / OPT_Gauss` and `Ū / OPT_Gauss ≤ 1 + C * (log log(1/δ_g) / (η log(1/δ_g)))`.
  - `d2_dominates_opt_pure`: every pure-DP `(D2)` odometer dominates `OPT_{δ_g}(s)` on finite-report schedules.
- **Item 1 — Theorem 4(c) from `(D1)` validity**:
  - `RRClassicalCLT`: classical CLT for sums of i.i.d. `RR(ε)` privacy losses, stated purely as
    CDF convergence `P[L_{⌊v/ε²⌋} > x] → Φ(-(x - v/2)/√v)` (independent of any odometer `U`).
  - `smallStepLiminf`: `g_{δ_g}(v) := liminf_{ε → 0⁺} U((ε, 0)^{⌊v/ε²⌋}) ∈ ENNReal`.
  - `d1_smallStepLiminf_tail_bound`: derives the single-time Gaussian tail bound
    `Φ(-(g_{δ_g}(v) - v/2)/√v) ≤ δ_g` directly from `D1ValidPure δ_g U` + `RRClassicalCLT`.
  - `asymptotic_d1_d2_separation_from_d1`: Theorem 4(c) eq. (11) directly for every `(D1)`-valid
    odometer family `U`, including the `g = ∞` case cleanly in `ENNReal`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open MeasureTheory Set Filter
open scoped BigOperators Classical

/-! ## Item 4: Theorem 4(a) Lower Half (`1 ≤ UbarHS / OPT_Gauss`, Unconditional) -/

/-- For every pure-DP `(D2)` odometer `U` and pure schedule `s` with `U s ≠ ⊤`,
`OPT_{δ_g}(s) ≤ (U s).toReal`. -/
theorem d2_dominates_opt_pure {δ_g : ℝ} {U : Odometer} (hD2 : D2ValidPure δ_g U)
    {s : Schedule} (hs : s.IsPure) (hfin : U s ≠ ⊤) :
    OPT δ_g s ≤ (U s).toReal := by
  unfold OPT
  apply csInf_le ⟨0, by rintro _ ⟨h0, _⟩; exact h0⟩
  refine ⟨ENNReal.toReal_nonneg, fun A hNA S hS => ?_⟩
  -- Restrict `A` to a pure adversary `A'` that agrees with `A` on length `< s.length` and is null afterwards
  let A' : AdaptiveAdversary :=
    { param := fun h => if hh : h.length < s.length then A.param h else Param.zero
      p := fun h => if h.length < s.length then A.p h else nullDist
      q := fun h => if h.length < s.length then A.q h else nullDist
      isDP := fun h => by
        by_cases hh : h.length < s.length
        · simp only [hh, ↓reduceDIte, ↓reduceIte]; exact A.isDP h
        · simp only [hh, ↓reduceDIte, ↓reduceIte]; exact null_isDP 0 0 le_rfl le_rfl }
  have hA'_pure : A'.IsPure := by
    intro h
    by_cases hh : h.length < s.length
    · simp only [A', hh, ↓reduceDIte]
      rw [(hNA h hh).1]
      exact hs _ (List.getElem_mem hh)
    · simp only [A', hh, ↓reduceDIte]; rfl
  have hagree : ∀ k ≤ s.length,
      histSupp A' k = histSupp A k ∧
      (∀ h : List ℕ, h.length ≤ k → transP A' h = transP A h ∧ transQ A' h = transQ A h ∧ sched A' h = sched A h) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨rfl, fun h hl => ?_⟩
      cases h with
      | nil => exact ⟨rfl, rfl, rfl⟩
      | cons _ _ => simp at hl
    | succ k ih =>
      intro hk
      have ⟨hsupp, hval⟩ := ih (by omega)
      refine ⟨?_, ?_⟩
      · unfold histSupp
        rw [hsupp]
        apply Finset.biUnion_congr rfl
        intro h hh
        have hl : h.length = k := mem_histSupp_length hh
        have hlt : h.length < s.length := by omega
        simp [A', hlt]
      · intro h hl
        cases h with
        | nil => exact ⟨rfl, rfl, rfl⟩
        | cons y h' =>
          have hl' : h'.length ≤ k := by simp at hl; omega
          have hlt : h'.length < s.length := by omega
          have ⟨hp, hq, hsc⟩ := hval h' hl'
          exact ⟨by simp only [transP]; rw [hp]; simp [A', hlt],
                 by simp only [transQ]; rw [hq]; simp [A', hlt],
                 by simp only [sched]; rw [hsc]; simp [A', hlt]⟩
  have hstopped : stoppedLeaves A' (fun _ => false) s.length = histSupp A s.length := by
    have hfalse : ∀ T, stoppedLeaves A' (fun _ => false) T = histSupp A' T := by
      intro T; induction T with
      | zero => rfl
      | succ T ih => simp [stoppedLeaves, histSupp, ih]
    rw [hfalse, (hagree s.length le_rfl).1]
  have hsched_eq : ∀ h : List ℕ, h.length ≤ s.length → sched A h = s.take h.length := by
    intro h
    induction h with
    | nil => intro _; simp [sched]
    | cons y h ih =>
      intro hlen
      have hlt : h.length < s.length := by simp at hlen; omega
      have h1 := ih (le_of_lt hlt)
      have h2 := (hNA h hlt).1
      simp only [sched, h1, h2, List.length_cons]
      exact (List.take_succ_eq_append_getElem hlt).symm
  have hd2 := hD2 A' hA'_pure (fun _ => false) s.length S (by rwa [hstopped]) (fun h hh => by
    have hl : h.length = s.length := mem_histSupp_length (hS hh)
    have hsc : sched A' h = s := by
      rw [((hagree s.length le_rfl).2 h (le_of_eq hl)).2.2, hsched_eq h (le_of_eq hl), hl, List.take_length]
    rwa [hsc])
  have hPeq : ∑ h ∈ S, transP A' h = ∑ h ∈ S, transP A h := by
    apply Finset.sum_congr rfl; intro h hh
    exact ((hagree s.length le_rfl).2 h (le_of_eq (mem_histSupp_length (hS hh)))).1
  have hQeq : ∑ h ∈ S, Real.exp (U (sched A' h)).toReal * transQ A' h =
      Real.exp (U s).toReal * ∑ h ∈ S, transQ A h := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h hh
    have hl : h.length = s.length := mem_histSupp_length (hS hh)
    have ⟨_, hq, hsc⟩ := (hagree s.length le_rfl).2 h (le_of_eq hl)
    have hsc' : sched A h = s := by rw [hsched_eq h (le_of_eq hl), hl, List.take_length]
    rw [hq, hsc, hsc']
  linarith

/-- **Unconditional Gaussian CGF conversion bound:**
for all `v > 0`, `λ > 0`, and `U : ℝ`,
`δ_Gauss(U; v) ≤ c(λ) * exp(λ * ((λ + 1) / 2 * v - U))`. -/
lemma deltaGauss_le_cgf {v lam : ℝ} (hv : 0 < v) (hlam : 0 < lam) (U : ℝ) :
    deltaGauss U v ≤ cHS lam * Real.exp (lam * ((lam + 1) / 2 * v - U)) := by
  set z : ℝ := (U - v / 2) / Real.sqrt v
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hzv : z * Real.sqrt v = U - v / 2 := div_mul_cancel₀ _ (ne_of_gt hsqv)
  set a : ℝ := z - lam * Real.sqrt v
  -- Pointwise bound on the integrand of `deltaGaussPosInt z v`:
  -- `(1 - e^{-√v t}) e^{-z t - t²/2} ≤ c(λ) * exp(a²/2) * exp(-(t + a)²/2)`.
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2) ≤
        cHS lam * Real.exp (a ^ 2 / 2) * Real.exp (-(t + a) ^ 2 / 2) := by
    intro t ht
    have hconv := hs_conversion_ineq hlam 0 (Real.sqrt v * t)
    have h1m_nn : 0 ≤ 1 - Real.exp (-Real.sqrt v * t) := by
      have : Real.exp (-Real.sqrt v * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hsqv, ht.out])
      linarith
    have h1m_le : 1 - Real.exp (-Real.sqrt v * t) ≤ cHS lam * Real.exp (lam * (Real.sqrt v * t)) := by
      have h1 : 1 - Real.exp (-Real.sqrt v * t) ≤ max (1 - Real.exp (0 - Real.sqrt v * t)) 0 := by
        rw [zero_sub, ← neg_mul]; exact le_max_left _ _
      rw [sub_zero] at hconv
      exact le_trans h1 hconv
    have hmul := mul_le_mul_of_nonneg_right h1m_le (Real.exp_nonneg (-z * t - t ^ 2 / 2))
    have hexp_eq : cHS lam * Real.exp (lam * (Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2) =
        cHS lam * Real.exp (a ^ 2 / 2) * Real.exp (-(t + a) ^ 2 / 2) := by
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; simp only [a]; ring
    linarith
  -- Integrability of both sides on `Ioi 0`:
  have hint_gauss_shift : Integrable (fun t : ℝ => Real.exp (-(t + a) ^ 2 / 2)) volume := by
    have h0 : Integrable (fun y : ℝ => Real.exp (-y ^ 2 / 2)) volume := by
      have hg := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
      convert hg using 1; funext y; congr 1; ring
    exact h0.comp_add_right a
  have hint_rhs : IntegrableOn (fun t : ℝ => cHS lam * Real.exp (a ^ 2 / 2) * Real.exp (-(t + a) ^ 2 / 2))
      (Ioi 0) volume := (hint_gauss_shift.const_mul _).integrableOn
  have hint_lhs : IntegrableOn (fun t : ℝ => (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2))
      (Ioi 0) volume := by
    have hcont : Continuous (fun t : ℝ => (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2)) :=
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub ((continuous_pow 2).div_const 2)))
    refine hint_rhs.mono' hcont.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht => ?_
    have hnn : 0 ≤ (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2) := by
      have : Real.exp (-Real.sqrt v * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hsqv, ht.out])
      exact mul_nonneg (by linarith) (Real.exp_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    exact hpt t ht
  have hint_le : ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2) ≤
      cHS lam * Real.exp (a ^ 2 / 2) * Real.sqrt (2 * Real.pi) := by
    calc ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2)
        ≤ ∫ t in Ioi (0 : ℝ), cHS lam * Real.exp (a ^ 2 / 2) * Real.exp (-(t + a) ^ 2 / 2) :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hpt
      _ = cHS lam * Real.exp (a ^ 2 / 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-(t + a) ^ 2 / 2) :=
          integral_const_mul _ _
      _ ≤ cHS lam * Real.exp (a ^ 2 / 2) * ∫ t : ℝ, Real.exp (-(t + a) ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt (cHS_pos hlam)) (Real.exp_nonneg _))
          exact setIntegral_le_integral hint_gauss_shift (Eventually.of_forall (fun _ => Real.exp_nonneg _))
      _ = cHS lam * Real.exp (a ^ 2 / 2) * Real.sqrt (2 * Real.pi) := by
          congr 1
          rw [integral_add_right_eq_self (fun y : ℝ => Real.exp (-y ^ 2 / 2)) a]
          have hg := integral_gaussian (1 / 2 : ℝ)
          have heq : (fun y : ℝ => Real.exp (-y ^ 2 / 2)) = fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
            funext y; congr 1; ring
          rw [heq, hg]; congr 1; ring
  unfold deltaGauss deltaGaussPosInt
  have hfac_nn : 0 ≤ Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by positivity
  calc (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
        ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-Real.sqrt v * t)) * Real.exp (-z * t - t ^ 2 / 2)
      ≤ (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
        (cHS lam * Real.exp (a ^ 2 / 2) * Real.sqrt (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le hfac_nn
    _ = cHS lam * Real.exp (-z ^ 2 / 2 + a ^ 2 / 2) := by
        have hsq2pi : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        rw [Real.exp_add]; field_simp [hsq2pi]
    _ = cHS lam * Real.exp (lam * ((lam + 1) / 2 * v - U)) := by
        congr 2
        have hv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt (le_of_lt hv)
        have h1 : -z ^ 2 / 2 + a ^ 2 / 2 = -lam * (z * Real.sqrt v) + lam ^ 2 * Real.sqrt v ^ 2 / 2 := by
          simp only [a]; ring
        rw [h1, hzv, hv_sq]; ring

/-- **Theorem 4(a) lower bound (unconditional):** for every `DiscreteMixture μ` with positive
weights, every `δ_g > 0`, and every `v > 0`, `OPT_Gauss δ_g v ≤ UbarHS μ δ_g v`. -/
theorem opt_gauss_le_UbarHS (μ : DiscreteMixture) (hpos : ∀ k, 0 < μ.w k)
    {δ_g v : ℝ} (hδ0 : 0 < δ_g) (hv : 0 < v) :
    OPT_Gauss δ_g v ≤ UbarHS μ δ_g v := by
  unfold UbarHS
  apply le_ciInf
  intro k
  set Uk : ℝ := max 0 ((μ.lam k + 1) / 2 * v + (1 / μ.lam k) * Real.log (cHS (μ.lam k) / (μ.w k * δ_g)))
  unfold OPT_Gauss
  apply csInf_le ⟨0, by rintro _ ⟨h0, _⟩; exact h0⟩
  refine ⟨le_max_left _ _, ?_⟩
  have hlam : 0 < μ.lam k := μ.lam_pos k
  have hwk : 0 < μ.w k := hpos k
  have hwk_le1 : μ.w k ≤ 1 := by
    have h1 : μ.w k ≤ ∑' j, μ.w j := μ.w_summable.le_tsum k (fun j _ => μ.w_nonneg j)
    exact le_trans h1 μ.w_sum_le_one
  have hUk_ge : (μ.lam k + 1) / 2 * v + (1 / μ.lam k) * Real.log (cHS (μ.lam k) / (μ.w k * δ_g)) ≤ Uk :=
    le_max_right _ _
  have hexp_le : μ.lam k * ((μ.lam k + 1) / 2 * v - Uk) ≤ -Real.log (cHS (μ.lam k) / (μ.w k * δ_g)) := by
    have h1 := mul_le_mul_of_nonneg_left hUk_ge (le_of_lt hlam)
    have h2 : μ.lam k * ((μ.lam k + 1) / 2 * v + (1 / μ.lam k) * Real.log (cHS (μ.lam k) / (μ.w k * δ_g))) =
        μ.lam k * ((μ.lam k + 1) / 2 * v) + Real.log (cHS (μ.lam k) / (μ.w k * δ_g)) := by
      field_simp [ne_of_gt hlam]
    linarith
  calc deltaGauss Uk v
      ≤ cHS (μ.lam k) * Real.exp (μ.lam k * ((μ.lam k + 1) / 2 * v - Uk)) :=
        deltaGauss_le_cgf hv hlam Uk
    _ ≤ cHS (μ.lam k) * Real.exp (-Real.log (cHS (μ.lam k) / (μ.w k * δ_g))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (le_of_lt (cHS_pos hlam))
    _ = μ.w k * δ_g := by
        rw [Real.exp_neg, Real.exp_log (div_pos (cHS_pos hlam) (mul_pos hwk hδ0)), inv_div]
        field_simp [ne_of_gt (cHS_pos hlam)]
    _ ≤ 1 * δ_g := mul_le_mul_of_nonneg_right hwk_le1 (le_of_lt hδ0)
    _ = δ_g := one_mul δ_g

/-- **Theorem 4(a) (Two-sided, eq. (10)):**
For every `α > 0` and `η ∈ (0, 1)`, there exist `C > 0` and `δ₀ ∈ (0, 1)` such that for all
`δ_g ∈ (0, δ₀)` and all `v ≥ δ_g^{2(1-η)}`, `0 < OPT_Gauss δ_g v` and
`1 ≤ Ū^{HS,μ}_{δ_g}(v) / OPT_Gauss δ_g v ≤ 1 + C * (log log(1/δ_g) / (η * log(1/δ_g)))`. -/
theorem asymptotic_opt_ratio_two_sided {α η : ℝ} (hα : 0 < α) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C > 0, ∃ δ₀ ∈ Ioo (0 : ℝ) 1,
      ∀ δ_g ∈ Ioo (0 : ℝ) δ₀, ∀ v : ℝ, δ_g ^ (2 * (1 - η)) ≤ v →
        0 < OPT_Gauss δ_g v ∧
        1 ≤ UbarHS (logGridMixture α hα δ_g) δ_g v / OPT_Gauss δ_g v ∧
        UbarHS (logGridMixture α hα δ_g) δ_g v / OPT_Gauss δ_g v ≤
          1 + C * (Real.log (Real.log (1 / δ_g)) / (η * Real.log (1 / δ_g))) := by
  obtain ⟨C, hC, δ₀, hδ₀, hmain⟩ := asymptotic_opt_ratio hα hη0 hη1
  refine ⟨C, hC, δ₀, hδ₀, fun δ_g hδ v hv => ?_⟩
  have ⟨hOPT_pos, hub⟩ := hmain δ_g hδ v hv
  have hv_pos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hδ.1 _) hv
  have hlb_val : OPT_Gauss δ_g v ≤ UbarHS (logGridMixture α hα δ_g) δ_g v :=
    opt_gauss_le_UbarHS (logGridMixture α hα δ_g) (logGridMixture_w_pos hα δ_g) hδ.1 hv_pos
  exact ⟨hOPT_pos, (one_le_div hOPT_pos).mpr hlb_val, hub⟩

/-! ## Item 1: Theorem 4(c) Directly From `(D1)` Validity + Classical CLT -/

/-- **Classical CLT for sums of i.i.d. `RR(ε)` privacy losses** (published theorem hypothesis,
completely independent of any odometer `U` or target `δ_g`):
for every `v > 0` and every `x : ℝ`, as `ε → 0⁺` with `T(ε) = ⌊v / ε²⌋`,
`P[L_{T(ε)} > x] → Φ(-(x - v / 2) / √v)`. -/
def RRClassicalCLT : Prop :=
  ∀ (v : ℝ), 0 < v → ∀ (x : ℝ),
    Tendsto (fun ε : ℝ =>
      if hε : 0 < ε then
        let T := Nat.floor (v / ε ^ 2)
        let R := rrInfAdv ε (le_of_lt hε)
        ∑ h ∈ (histSupp R T).filter (fun h => privLoss R h > (x : EReal)), transP R h
      else 0)
      (nhdsWithin 0 (Ioi 0))
      (nhds (stdNormalCDF (-(x - v / 2) / Real.sqrt v)))

/-- Small-step liminf `g(v) := liminf_{ε → 0⁺} U((ε, 0)^{⌊v / ε²⌋}) ∈ ENNReal` of an odometer `U`. -/
noncomputable def smallStepLiminf (U : Odometer) (v : ℝ) : ENNReal :=
  Filter.liminf
    (fun ε : ℝ =>
      if hε : 0 < ε then
        U (List.replicate (Nat.floor (v / ε ^ 2)) (Param.pure ε (le_of_lt hε)))
      else ⊤)
    (nhdsWithin 0 (Ioi 0))

/-- **Single-time Gaussian tail bound from `(D1)` validity + classical CLT:**
for every `δ_g ∈ (0, 1)`, every `D1ValidPure δ_g U`, and every `v > 0`, if
`smallStepLiminf U v ≠ ⊤`, then `Φ(-((smallStepLiminf U v).toReal - v / 2) / √v) ≤ δ_g`. -/
theorem d1_smallStepLiminf_tail_bound (hCLT : RRClassicalCLT)
    {δ_g v : ℝ} (hδ0 : 0 < δ_g) (hv : 0 < v) {U : Odometer} (hD1 : D1ValidPure δ_g U)
    (hfin : smallStepLiminf U v ≠ ⊤) :
    stdNormalCDF (-((smallStepLiminf U v).toReal - v / 2) / Real.sqrt v) ≤ δ_g := by
  set g : ℝ := (smallStepLiminf U v).toReal
  have hg_nn : 0 ≤ g := ENNReal.toReal_nonneg
  -- Step 1: For every `u > g`, `stdNormalCDF (-(u - v / 2) / √v) ≤ δ_g`.
  have hle_gt : ∀ u > g, stdNormalCDF (-(u - v / 2) / Real.sqrt v) ≤ δ_g := by
    intro u hu
    have hu_pos : 0 < u := lt_of_le_of_lt hg_nn hu
    have hlt_enn : smallStepLiminf U v < ENNReal.ofReal u := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hu_pos).mpr hu
    have hfreq : ∃ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        (if hε : 0 < ε then
          U (List.replicate (Nat.floor (v / ε ^ 2)) (Param.pure ε (le_of_lt hε)))
        else ⊤) < ENNReal.ofReal u :=
      Filter.frequently_lt_of_liminf_lt (f := nhdsWithin (0 : ℝ) (Ioi 0))
        (by isBoundedDefault) hlt_enn
    -- Also eventually `ε ∈ Ioo 0 (√v)` so `0 < ε` and `1 ≤ ⌊v / ε²⌋`.
    have hev_small : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < ε ∧ ε < Real.sqrt v := by
      have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < ε := self_mem_nhdsWithin
      have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε < Real.sqrt v :=
        nhdsWithin_le_nhds (Iio_mem_nhds (Real.sqrt_pos.mpr hv))
      exact h1.and h2
    have hfreq_bound : ∃ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        (if hε : 0 < ε then
          let T := Nat.floor (v / ε ^ 2)
          let R := rrInfAdv ε (le_of_lt hε)
          ∑ h ∈ (histSupp R T).filter (fun h => privLoss R h > (u : EReal)), transP R h
        else 0) ≤ δ_g := by
      refine (hfreq.and_eventually hev_small).mono ?_
      intro ε ⟨hU_lt, hε_pos, hε_lt_sqv⟩
      simp only [hε_pos, ↓reduceDIte] at hU_lt ⊢
      set T := Nat.floor (v / ε ^ 2)
      set R := rrInfAdv ε (le_of_lt hε_pos)
      have hT1 : 1 ≤ T := by
        apply Nat.le_floor
        rw [Nat.cast_one, one_le_div (sq_pos_of_pos hε_pos)]
        have hsq := pow_le_pow_left₀ (le_of_lt hε_pos) (le_of_lt hε_lt_sqv) 2
        rwa [Real.sq_sqrt (le_of_lt hv)] at hsq
      have hsub : (histSupp R T).filter (fun h => privLoss R h > (u : EReal)) ⊆
          (histSupp R T).filter (fun h =>
            ∃ t ∈ Finset.Icc 1 T, privLoss R (h.drop (T - t)) > (U (sched R (h.drop (T - t))) : EReal)) := by
        intro h hh
        simp only [Finset.mem_filter] at hh ⊢
        refine ⟨hh.1, T, Finset.mem_Icc.mpr ⟨hT1, le_rfl⟩, ?_⟩
        simp only [Nat.sub_self, List.drop_zero]
        have hlen : h.length = T := mem_histSupp_length hh.1
        rw [rrInfAdv_sched, hlen]
        have hU_ereal : (U (List.replicate T (Param.pure ε (le_of_lt hε_pos))) : EReal) ≤ (u : EReal) := by
          have h1 : (U (List.replicate T (Param.pure ε (le_of_lt hε_pos))) : EReal) ≤
              ((ENNReal.ofReal u : ENNReal) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_of_lt hU_lt)
          rwa [EReal.coe_ennreal_ofReal, max_eq_left (le_of_lt hu_pos)] at h1
        exact lt_of_le_of_lt hU_ereal hh.2
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => transP_nonneg R h))
        (hD1 R (rrInfAdv_isPure (le_of_lt hε_pos)) T)
    exact le_of_tendsto_of_frequently (hCLT v hv u) hfreq_bound
  -- Step 2: Let `u ↓ g` using continuity of `stdNormalCDF`.
  have htend : Tendsto (fun n : ℕ => g + 1 / ((n : ℝ) + 1)) atTop (nhds g) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := tendsto_const_nhds (x := g).add h0
    simpa [add_zero] using h1
  have hcont : Continuous (fun u : ℝ => stdNormalCDF (-(u - v / 2) / Real.sqrt v)) :=
    stdNormalCDF_continuous.comp (((continuous_id.sub continuous_const).neg).div_const _)
  exact le_of_tendsto (hcont.continuousAt.tendsto.comp htend)
    (Eventually.of_forall fun n => hle_gt (g + 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))

/-- **Theorem 4(c) (eq. (11), directly from `(D1)` validity):**
Assuming `RRClassicalCLT`, for every `α' ∈ (0, 1)`, every `ε > 0`, and every family of
valid pure-DP `(D1)` odometers `U : ℝ → Odometer`, there exists `δ₀ ∈ (0, 1)` such that
for all `δ_g ∈ (0, δ₀)`, `0 < OPT_Gauss δ_g (δ_g^{2α'})` and
`ENNReal.ofReal (1 / √(1 - α') - ε) ≤ smallStepLiminf (U δ_g) (δ_g^{2α'}) / ENNReal.ofReal (OPT_Gauss δ_g (δ_g^{2α'}))`.
In particular, whenever `smallStepLiminf (U δ_g) (δ_g^{2α'}) ≠ ⊤`, its real value satisfies
`1 / √(1 - α') - ε ≤ (smallStepLiminf (U δ_g) (δ_g^{2α'})).toReal / OPT_Gauss δ_g (δ_g^{2α'})`. -/
theorem asymptotic_d1_d2_separation_from_d1 (hCLT : RRClassicalCLT)
    {α' ε : ℝ} (hα'0 : 0 < α') (hα'1 : α' < 1) (hε : 0 < ε)
    (U : ℝ → Odometer) (hD1 : ∀ δ_g ∈ Ioo (0 : ℝ) 1, D1ValidPure δ_g (U δ_g)) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ δ_g ∈ Ioo (0 : ℝ) δ₀,
      0 < OPT_Gauss δ_g (δ_g ^ (2 * α')) ∧
      ENNReal.ofReal (1 / Real.sqrt (1 - α') - ε) ≤
        smallStepLiminf (U δ_g) (δ_g ^ (2 * α')) / ENNReal.ofReal (OPT_Gauss δ_g (δ_g ^ (2 * α'))) := by
  -- Define a real-valued `g` equal to `(smallStepLiminf (U δ_g) v).toReal` when finite,
  -- and large enough to satisfy the Gaussian tail bound when `smallStepLiminf = ⊤`.
  -- Actually, even simpler: when `smallStepLiminf = ⊤`, the `ENNReal` quotient is `⊤`!
  -- And we can construct a real function `g_aux` agreeing with `smallStepLiminf.toReal` when finite
  -- and equal to `v / 2 + √(2 * log(1 / δ_g) * v) + 1` when `⊤` (which trivially satisfies `stdNormalCDF ≤ δ_g`)!
  let g_aux : ℝ → ℝ → ℝ := fun δ_g v =>
    if smallStepLiminf (U δ_g) v = ⊤ then
      v / 2 + max 1 (Real.sqrt (2 * Real.log (1 / δ_g))) * Real.sqrt v
    else
      (smallStepLiminf (U δ_g) v).toReal
  have hg_tail : ∀ δ_g ∈ Ioo (0 : ℝ) 1, ∀ v > 0,
      stdNormalCDF (-(g_aux δ_g v - v / 2) / Real.sqrt v) ≤ δ_g := by
    intro δ_g hδ v hv
    simp only [g_aux]
    split_ifs with htop
    · set z : ℝ := max 1 (Real.sqrt (2 * Real.log (1 / δ_g)))
      have hz_ge1 : 1 ≤ z := le_max_left _ _
      have hsqv : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv)
      have harg : -(v / 2 + z * Real.sqrt v - v / 2) / Real.sqrt v = -z := by
        field_simp [hsqv]; ring
      rw [harg]
      have hub := stdNormalCDF_tail_upper (lt_of_lt_of_le zero_lt_one hz_ge1)
      have hL_nn : 0 ≤ Real.log (1 / δ_g) :=
        Real.log_nonneg ((one_le_div hδ.1).mpr (le_of_lt hδ.2))
      have hz2 : 2 * Real.log (1 / δ_g) ≤ z ^ 2 := by
        have h1 : Real.sqrt (2 * Real.log (1 / δ_g)) ≤ z := le_max_right _ _
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by linarith)] at h2
      have hexp : Real.exp (-z ^ 2 / 2) ≤ δ_g := by
        have h1 : -z ^ 2 / 2 ≤ Real.log δ_g := by
          have : Real.log (1 / δ_g) = -Real.log δ_g := by simp [one_div, Real.log_inv]
          linarith
        calc Real.exp (-z ^ 2 / 2) ≤ Real.exp (Real.log δ_g) := Real.exp_le_exp.mpr h1
          _ = δ_g := Real.exp_log hδ.1
      have hsq2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Real.pi_gt_three]
      calc stdNormalCDF (-z)
          ≤ (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * (1 / z) := hub
        _ = Real.exp (-z ^ 2 / 2) / (z * Real.sqrt (2 * Real.pi)) := by ring
        _ ≤ Real.exp (-z ^ 2 / 2) / 1 := div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one (by nlinarith)
        _ = Real.exp (-z ^ 2 / 2) := div_one _
        _ ≤ δ_g := hexp
    · exact d1_smallStepLiminf_tail_bound hCLT hδ.1 hv (hD1 δ_g hδ) htop
  obtain ⟨δ₀, hδ₀, hsep⟩ := asymptotic_d1_d2_separation hα'0 hα'1 hε g_aux hg_tail
  refine ⟨δ₀, hδ₀, fun δ_g hδ => ?_⟩
  have ⟨hOPT_pos, hrat⟩ := hsep δ_g hδ
  refine ⟨hOPT_pos, ?_⟩
  by_cases htop : smallStepLiminf (U δ_g) (δ_g ^ (2 * α')) = ⊤
  · rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]; exact le_top
  · simp only [g_aux, htop, ↓reduceIte] at hrat
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_div_of_pos hOPT_pos]
    exact ENNReal.ofReal_le_ofReal hrat

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
