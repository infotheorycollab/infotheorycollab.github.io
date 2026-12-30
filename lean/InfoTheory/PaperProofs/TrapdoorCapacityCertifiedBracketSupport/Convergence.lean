import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.MeanErgodic

/-!
# Uniqueness of the Optimal Output Process (Theorem 1(c))

Combining `thm_convergence_b` (Krein–Milman existence of an extremal optimal process `P₀`),
`extremePoint_isOutputMeanErgodic` (output mean ergodicity of `P₀`), and `thm_div_bound`
(`D(V_N ‖ U_N) ≤ 10`), this module proves the uniqueness of the optimal output law `U`:
every stationary capacity-achieving process `P` has the exact same finite-dimensional output
distributions `P.outDist m` (`m ≥ 1`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Set Filter Topology

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Binary Data Processing of KL Divergence -/

/-- Log-sum inequality for a subset `A : Finset α`:
if `V ≪ U`, letting `v = ∑ a ∈ A, V.pmf a` and `u = ∑ a ∈ A, U.pmf a`,
then `v * log2 (v / u) ≤ klDivergence V U + 1 / Real.log 2` (whenever `0 < v` and `0 < u`). -/
lemma klDivergence_event_lower {α : Type*} [Fintype α] [DecidableEq α]
    (V U : ProbDist α) (hAbs : AbsCont V U) (A : Finset α)
    (hv_pos : 0 < ∑ a ∈ A, V.pmf a) :
    let v := ∑ a ∈ A, V.pmf a
    let u := ∑ a ∈ A, U.pmf a
    0 < u ∧ v * log2 (v / u) ≤ klDivergence V U + 1 / Real.log 2 := by
  intro v u
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu_pos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := le_antisymm (not_lt.mp h0) (Finset.sum_nonneg fun a _ => U.nonneg a)
    have hall : ∀ a ∈ A, U.pmf a = 0 := by
      intro a ha
      have hle := Finset.single_le_sum (fun b _ => U.nonneg b) ha
      linarith [U.nonneg a]
    have hv0 : v = 0 := Finset.sum_eq_zero fun a ha => hAbs a (hall a ha)
    linarith
  refine ⟨hu_pos, ?_⟩
  -- For every `a ∈ A`, `V.pmf a * log (V.pmf a / U.pmf a) ≥ V.pmf a * log (v / u) + (V.pmf a - (v / u) * U.pmf a)`
  -- (by `log x ≥ 1 - 1/x` applied to `x = (V.pmf a / U.pmf a) / (v / u)`!), and for `a ∉ A`,
  -- `V.pmf a * log (V.pmf a / U.pmf a) ≥ V.pmf a - U.pmf a`!
  have hA : ∑ a ∈ A, (if V.pmf a ≤ 0 then 0 else V.pmf a * log2 (V.pmf a / U.pmf a)) ≥
      v * log2 (v / u) := by
    have hpt : ∀ a ∈ A,
        (if V.pmf a ≤ 0 then 0 else V.pmf a * log2 (V.pmf a / U.pmf a)) ≥
          V.pmf a * log2 (v / u) + (V.pmf a - (v / u) * U.pmf a) / Real.log 2 := by
      intro a _
      by_cases hVa : V.pmf a ≤ 0
      · rw [if_pos hVa]
        have hV0 : V.pmf a = 0 := le_antisymm hVa (V.nonneg a)
        rw [hV0, zero_mul, zero_add, zero_sub]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by positivity) (U.nonneg a))) (le_of_lt hlog2_pos)
      · rw [if_neg hVa]
        have hVp : 0 < V.pmf a := lt_of_not_ge hVa
        have hUp : 0 < U.pmf a := lt_of_le_of_ne (U.nonneg a) (fun h => ne_of_gt hVp (hAbs a h.symm))
        -- Apply `Real.log_le_sub_one_of_pos` to `t = (v * U.pmf a) / (u * V.pmf a) > 0`:
        -- `log (v * U.pmf a / (u * V.pmf a)) ≤ (v * U.pmf a) / (u * V.pmf a) - 1`,
        -- so `V.pmf a * log ((V.pmf a / U.pmf a) / (v / u)) ≥ V.pmf a - (v / u) * U.pmf a`!
        have ht_pos : 0 < (v * U.pmf a) / (u * V.pmf a) := by positivity
        have hlog := Real.log_le_sub_one_of_pos ht_pos
        have hlog_eq : Real.log ((v * U.pmf a) / (u * V.pmf a)) =
            Real.log (v / u) - Real.log (V.pmf a / U.pmf a) := by
          rw [Real.log_div (by positivity) (by positivity), Real.log_mul (ne_of_gt hv_pos) (ne_of_gt hUp),
            Real.log_mul (ne_of_gt hu_pos) (ne_of_gt hVp), Real.log_div (ne_of_gt hv_pos) (ne_of_gt hu_pos),
            Real.log_div (ne_of_gt hVp) (ne_of_gt hUp)]
          ring
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hVp)
        have hcancel : V.pmf a * (v * U.pmf a / (u * V.pmf a) - 1) = (v / u) * U.pmf a - V.pmf a := by
          field_simp [ne_of_gt hVp, ne_of_gt hu_pos]
        rw [hcancel] at hmul
        have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hlog2_pos)
        unfold log2
        have hL : V.pmf a * (Real.log (v / u) - Real.log (V.pmf a / U.pmf a)) / Real.log 2 =
            V.pmf a * (Real.log (v / u) / Real.log 2) - V.pmf a * (Real.log (V.pmf a / U.pmf a) / Real.log 2) := by ring
        have hR : ((v / u) * U.pmf a - V.pmf a) / Real.log 2 = -((V.pmf a - (v / u) * U.pmf a) / Real.log 2) := by ring
        rw [hL, hR] at hdiv
        linarith
    calc ∑ a ∈ A, (if V.pmf a ≤ 0 then 0 else V.pmf a * log2 (V.pmf a / U.pmf a))
        ≥ ∑ a ∈ A, (V.pmf a * log2 (v / u) + (V.pmf a - (v / u) * U.pmf a) / Real.log 2) :=
          Finset.sum_le_sum hpt
      _ = v * log2 (v / u) + (v - (v / u) * u) / Real.log 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = v * log2 (v / u) := by
          have : v - v / u * u = 0 := by field_simp [ne_of_gt hu_pos]; ring
          rw [this, zero_div, add_zero]
  have hAc : ∑ a ∈ Aᶜ, (if V.pmf a ≤ 0 then 0 else V.pmf a * log2 (V.pmf a / U.pmf a)) ≥
      -(1 / Real.log 2) := by
    have hpt : ∀ a ∈ Aᶜ,
        (if V.pmf a ≤ 0 then 0 else V.pmf a * log2 (V.pmf a / U.pmf a)) ≥ (V.pmf a - U.pmf a) / Real.log 2 := by
      intro a _
      by_cases hVa : V.pmf a ≤ 0
      · rw [if_pos hVa]
        have hV0 : V.pmf a = 0 := le_antisymm hVa (V.nonneg a)
        rw [hV0, zero_sub]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (U.nonneg a)) (le_of_lt hlog2_pos)
      · rw [if_neg hVa]
        have hVp : 0 < V.pmf a := lt_of_not_ge hVa
        have hUp : 0 < U.pmf a := lt_of_le_of_ne (U.nonneg a) (fun h => ne_of_gt hVp (hAbs a h.symm))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hUp hVp)
        rw [Real.log_div (ne_of_gt hUp) (ne_of_gt hVp)] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hVp)
        have hcancel : V.pmf a * (U.pmf a / V.pmf a - 1) = U.pmf a - V.pmf a := by field_simp [ne_of_gt hVp]
        rw [hcancel] at hmul
        have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hlog2_pos)
        unfold log2; rw [Real.log_div (ne_of_gt hVp) (ne_of_gt hUp)]
        have hL : V.pmf a * (Real.log (U.pmf a) - Real.log (V.pmf a)) / Real.log 2 =
            -(V.pmf a * ((Real.log (V.pmf a) - Real.log (U.pmf a)) / Real.log 2)) := by ring
        have hR : (U.pmf a - V.pmf a) / Real.log 2 = -((V.pmf a - U.pmf a) / Real.log 2) := by ring
        rw [hL, hR] at hdiv
        linarith
    have hUle : ∑ a ∈ Aᶜ, U.pmf a ≤ 1 := by
      calc ∑ a ∈ Aᶜ, U.pmf a ≤ ∑ a : α, U.pmf a :=
            Finset.sum_le_univ_sum_of_nonneg fun a => U.nonneg a
        _ = 1 := U.sum_one
    have hVnn : 0 ≤ ∑ a ∈ Aᶜ, V.pmf a := Finset.sum_nonneg fun a _ => V.nonneg a
    calc ∑ a ∈ Aᶜ, (if V.pmf a ≤ 0 then 0 else V.pmf a * log2 (V.pmf a / U.pmf a))
        ≥ ∑ a ∈ Aᶜ, (V.pmf a - U.pmf a) / Real.log 2 := Finset.sum_le_sum hpt
      _ = ((∑ a ∈ Aᶜ, V.pmf a) - (∑ a ∈ Aᶜ, U.pmf a)) / Real.log 2 := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib]
      _ ≥ (-1) / Real.log 2 := div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2_pos)
      _ = -(1 / Real.log 2) := by ring
  unfold klDivergence
  rw [← Finset.sum_add_sum_compl A]
  linarith

/-! ### 2. Initial-Ball Coupling for Empirical Frequencies -/

/-- Changing only the initial ball distribution from `ν₁` to `ν₂` (with the same input marginal
`ν₁.snd = ν₂.snd`) changes `E_{Q_nu ν}[empFreq m w T Y]` by at most `4 / T`. -/
lemma empFreq_initBall_diff_le {m T : ℕ} (hT : 1 ≤ T) (w : Fin m → Bool)
    (ν₁ ν₂ : ProbDist (Bool × (Fin (T + m) → Bool))) (hsnd : ν₁.snd = ν₂.snd) :
    |(∑ y : Fin (T + m) → Bool, (Q_nu ν₁).pmf y * empFreq m w T y) -
      (∑ y : Fin (T + m) → Bool, (Q_nu ν₂).pmf y * empFreq m w T y)| ≤ 4 / (T : ℝ) := by
  classical
  have hQ_exp : ∀ ν : ProbDist (Bool × (Fin (T + m) → Bool)),
      (∑ y : Fin (T + m) → Bool, (Q_nu ν).pmf y * empFreq m w T y) =
      ∑ bx : Bool × (Fin (T + m) → Bool), ν.pmf bx * condEmpFreq bx.1 m w T bx.2 := by
    intro ν
    unfold Q_nu channelJointDistB ProbDist.snd ProbDist.map ProbDist.prod; dsimp only
    trans (∑ z : (Bool × (Fin (T + m) → Bool)) × (Fin (T + m) → Bool),
        (ν.pmf z.1 * (coinDist (T + m)).pmf z.2) * empFreq m w T (trapdoorOut z.1.1 z.1.2 z.2))
    · trans (∑ y : Fin (T + m) → Bool, ∑ bx : Bool × (Fin (T + m) → Bool),
          ∑ z : (Bool × (Fin (T + m) → Bool)) × (Fin (T + m) → Bool),
            if (z.1, trapdoorOut z.1.1 z.1.2 z.2) = (bx, y) then
              (ν.pmf z.1 * (coinDist (T + m)).pmf z.2) * empFreq m w T y
            else 0)
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      · rw [Finset.sum_comm]; conv_lhs => arg 2; ext bx; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single z.1]
        · rw [Finset.sum_eq_single (trapdoorOut z.1.1 z.1.2 z.2)]
          · simp
          · intro y _ hne; simp [Prod.mk.injEq, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro bx _ hne; apply Finset.sum_eq_zero; intro y _; simp [Prod.mk.injEq, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bx _ => ?_
      rw [condEmpFreq_eq_avg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
  rw [hQ_exp ν₁, hQ_exp ν₂]
  -- Compare both with `∑ x, ν₁.snd.pmf x * phiFreq m w T x = ∑ x, ν₂.snd.pmf x * phiFreq m w T x`!
  have hphi_eq : (∑ bx : Bool × (Fin (T + m) → Bool), ν₁.pmf bx * phiFreq m w T bx.2) =
      ∑ bx : Bool × (Fin (T + m) → Bool), ν₂.pmf bx * phiFreq m w T bx.2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hx := congrArg (fun Q => Q.pmf x) hsnd
    unfold ProbDist.snd at hx; dsimp only at hx
    rw [hx]
  have hclose : ∀ ν : ProbDist (Bool × (Fin (T + m) → Bool)),
      |(∑ bx : Bool × (Fin (T + m) → Bool), ν.pmf bx * condEmpFreq bx.1 m w T bx.2) -
        (∑ bx : Bool × (Fin (T + m) → Bool), ν.pmf bx * phiFreq m w T bx.2)| ≤ 2 / (T : ℝ) := by
    intro ν
    rw [← Finset.sum_sub_distrib]
    calc |∑ bx, (ν.pmf bx * condEmpFreq bx.1 m w T bx.2 - ν.pmf bx * phiFreq m w T bx.2)|
        ≤ ∑ bx, |ν.pmf bx * (condEmpFreq bx.1 m w T bx.2 - phiFreq m w T bx.2)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun bx _ => by rw [mul_sub])
      _ ≤ ∑ bx, ν.pmf bx * (2 / (T : ℝ)) := by
          refine Finset.sum_le_sum fun bx _ => ?_
          rw [abs_mul, abs_of_nonneg (ν.nonneg bx)]
          exact mul_le_mul_of_nonneg_left (condEmpFreq_sub_phiFreq_le bx.1 m w hT bx.2) (ν.nonneg bx)
      _ = 2 / (T : ℝ) := by rw [← Finset.sum_mul, ν.sum_one, one_mul]
  have h1 := hclose ν₁
  have h2 := hclose ν₂
  rw [← hphi_eq] at h2
  have htri := abs_add_le
    ((∑ bx, ν₁.pmf bx * condEmpFreq bx.1 m w T bx.2) - (∑ bx, ν₁.pmf bx * phiFreq m w T bx.2))
    ((∑ bx, ν₁.pmf bx * phiFreq m w T bx.2) - (∑ bx, ν₂.pmf bx * condEmpFreq bx.1 m w T bx.2))
  rw [sub_add_sub_cancel, abs_sub_comm (∑ bx, ν₁.pmf bx * phiFreq m w T bx.2)] at htri
  have h42 : (4 : ℝ) / (T : ℝ) = 2 / (T : ℝ) + 2 / (T : ℝ) := by ring
  linarith

/-! ### 3. Uniqueness of the Optimal Output Process (Theorem 1(c)) -/

/-- **Uniqueness of the optimal output process relative to an extremal optimizer:**
If `P₀` is an extremal stationary capacity-achieving process and `P'` is any stationary
capacity-achieving process, then `P'.outDist m = P₀.outDist m` for every `m ≥ 1`. -/
theorem thm_convergence_c_unique_of_extreme
    (P₀ P' : StationaryJointProcess)
    (h0_opt : P₀.statRate = C_TD)
    (h0_ext : P₀.toSpace ∈ stationarySet.extremePoints ℝ)
    (h'_opt : P'.statRate = C_TD)
    (m : ℕ) (hm : 1 ≤ m) :
    P'.outDist m = P₀.outDist m := by
  classical
  apply probDist_ext; intro w
  by_contra hne
  set μ₀ := (P₀.outDist m).pmf w
  set μ' := (P'.outDist m).pmf w
  set δ := |μ' - μ₀| / 2
  have hδ_pos : 0 < δ := by
    have : 0 < |μ' - μ₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    change 0 < |μ' - μ₀| / 2
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Choose `T` large enough so that:
  -- 1. `4 / T ≤ δ / 2`,
  -- 2. `empFreqVar P₀ m w T / δ^2 < (δ / 4) * Real.exp (-(Real.log 2 * (10 + 1 / Real.log 2) / (δ / 4)))`!
  set u_thresh := (δ / 4) * Real.exp (-(Real.log 2 * (10 + 1 / Real.log 2) / (δ / 4)))
  have hu_thresh_pos : 0 < u_thresh := by positivity
  have herg := extremePoint_isOutputMeanErgodic P₀ h0_ext m w
  have hev_erg : ∀ᶠ T : ℕ in Filter.atTop, empFreqVar P₀ m w T < δ ^ 2 * u_thresh :=
    herg.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨T_erg, hT_erg⟩ := Filter.eventually_atTop.mp hev_erg
  obtain ⟨T_4, hT_4⟩ := exists_nat_gt (8 / δ)
  set T := max (max T_erg T_4) 1
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) le_rfl
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have h4T : 4 / (T : ℝ) < δ / 2 := by
    have hgt : 8 / δ < (T : ℝ) := lt_of_lt_of_le hT_4 (by exact_mod_cast le_trans (le_max_right T_erg T_4) (le_max_left _ _))
    rw [div_lt_iff₀ hT_pos]; linarith [(div_lt_iff₀ hδ_pos).mp hgt]
  have hv_lt : empFreqVar P₀ m w T < δ ^ 2 * u_thresh :=
    hT_erg T (le_trans (le_max_left T_erg T_4) (le_max_left _ _))
  -- Apply `thm_div_bound` at horizon `N = T + m` with `νPi = P'.nu (T + m)`!
  set N := T + m
  have hN1 : 1 ≤ N := by omega
  have hdiv := thm_div_bound hN1 P₀ h0_opt (P'.nu N)
  set V_N := Q_nu ((P₀.nu 0).fst.prod (P'.nu N).snd)
  set U_N := P₀.outDist N
  have hAbs : AbsCont V_N U_N := hdiv.1
  have hKL_le10 : klDivergence V_N U_N ≤ 10 := by
    have hF := P'.F_block_ge_of_opt h'_opt hN1
    linarith [hdiv.2]
  -- Define `A := { y | δ < |empFreq m w T y - μ₀| }`!
  let A : Finset (Fin N → Bool) := Finset.univ.filter fun y => δ < |empFreq m w T y - μ₀|
  set u := ∑ y ∈ A, U_N.pmf y
  set v := ∑ y ∈ A, V_N.pmf y
  -- Chebyshev: `u < u_thresh`!
  have hu_lt : u < u_thresh := by
    have hcheb : δ ^ 2 * u ≤ empFreqVar P₀ m w T := by
      unfold empFreqVar
      calc δ ^ 2 * u = ∑ y ∈ A, U_N.pmf y * δ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ ∑ y ∈ A, U_N.pmf y * (empFreq m w T y - μ₀) ^ 2 := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hgt : δ < |empFreq m w T y - μ₀| := (Finset.mem_filter.mp hy).2
            have hsq : δ ^ 2 ≤ (empFreq m w T y - μ₀) ^ 2 := by
              rw [← sq_abs (empFreq m w T y - μ₀)]
              exact pow_le_pow_left₀ (le_of_lt hδ_pos) (le_of_lt hgt) 2
            exact mul_le_mul_of_nonneg_left hsq (U_N.nonneg y)
        _ ≤ ∑ y : Fin N → Bool, U_N.pmf y * (empFreq m w T y - μ₀) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun y => mul_nonneg (U_N.nonneg y) (sq_nonneg _)
    have hδ2_pos : 0 < δ ^ 2 := by positivity
    nlinarith
  -- Lower bound `v ≥ δ / 2` via `empFreq_initBall_diff_le`!
  have hv_ge : δ / 2 ≤ v := by
    -- `E_{V_N}[empFreq] - μ'` is within `4 / T < δ / 2`!
    have hEV_close : |(∑ y : Fin N → Bool, V_N.pmf y * empFreq m w T y) - μ'| ≤ 4 / (T : ℝ) := by
      change |(∑ y : Fin N → Bool, V_N.pmf y * empFreq m w T y) - (P'.outDist m).pmf w| ≤ 4 / (T : ℝ)
      rw [← empFreq_mean_eq P' m w hT1]
      have hsnd : ((P₀.nu 0).fst.prod (P'.nu N).snd).snd = (P'.nu N).snd := by
        apply probDist_ext; intro x
        unfold ProbDist.snd ProbDist.prod; dsimp only
        rw [← Finset.sum_mul, (P₀.nu 0).fst.sum_one, one_mul]
      exact empFreq_initBall_diff_le hT1 w ((P₀.nu 0).fst.prod (P'.nu N).snd) (P'.nu N) hsnd
    have hEV_diff : 2 * δ - 4 / (T : ℝ) ≤ |(∑ y : Fin N → Bool, V_N.pmf y * empFreq m w T y) - μ₀| := by
      have htri : |μ' - μ₀| ≤ |(∑ y : Fin N → Bool, V_N.pmf y * empFreq m w T y) - μ₀| +
          |(∑ y : Fin N → Bool, V_N.pmf y * empFreq m w T y) - μ'| := by
        have := abs_add_le (μ' - ∑ y : Fin N → Bool, V_N.pmf y * empFreq m w T y)
          ((∑ y : Fin N → Bool, V_N.pmf y * empFreq m w T y) - μ₀)
        rw [abs_sub_comm μ' _, sub_add_sub_cancel, add_comm] at this
        exact this
      have : |μ' - μ₀| = 2 * δ := by unfold δ; ring
      linarith
    have hEV_upper : |(∑ y : Fin N → Bool, V_N.pmf y * empFreq m w T y) - μ₀| ≤ δ + v := by
      have h1 : (∑ y : Fin N → Bool, V_N.pmf y * empFreq m w T y) - μ₀ =
          ∑ y : Fin N → Bool, V_N.pmf y * (empFreq m w T y - μ₀) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, V_N.sum_one, one_mul]
      rw [h1]
      calc |∑ y, V_N.pmf y * (empFreq m w T y - μ₀)|
          ≤ ∑ y, |V_N.pmf y * (empFreq m w T y - μ₀)| := Finset.abs_sum_le_sum_abs _ _
        _ = (∑ y ∈ A, V_N.pmf y * |empFreq m w T y - μ₀|) + (∑ y ∈ Aᶜ, V_N.pmf y * |empFreq m w T y - μ₀|) := by
            rw [← Finset.sum_add_sum_compl A]
            congr 1 <;> refine Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (V_N.nonneg y)]
        _ ≤ (∑ y ∈ A, V_N.pmf y * 1) + (∑ y ∈ Aᶜ, V_N.pmf y * δ) := by
            refine add_le_add (Finset.sum_le_sum fun y _ => ?_) (Finset.sum_le_sum fun y hy => ?_)
            · have hle1 : |empFreq m w T y - μ₀| ≤ 1 := by
                have hμ0 : 0 ≤ μ₀ := (P₀.outDist m).nonneg w
                have hμ1 : μ₀ ≤ 1 := by
                  calc μ₀ ≤ ∑ z, (P₀.outDist m).pmf z :=
                        Finset.single_le_sum (fun z _ => (P₀.outDist m).nonneg z) (Finset.mem_univ w)
                    _ = 1 := (P₀.outDist m).sum_one
                rw [abs_le]; constructor <;> linarith [empFreq_nonneg m w T y, empFreq_le_one m w hT1 y]
              exact mul_le_mul_of_nonneg_left hle1 (V_N.nonneg y)
            · have hnot : ¬ (δ < |empFreq m w T y - μ₀|) := by
                intro hlt; exact (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩)
              exact mul_le_mul_of_nonneg_left (not_lt.mp hnot) (V_N.nonneg y)
        _ ≤ v + δ := by
            have hAc : ∑ y ∈ Aᶜ, V_N.pmf y ≤ 1 := by
              calc ∑ y ∈ Aᶜ, V_N.pmf y ≤ ∑ y : Fin N → Bool, V_N.pmf y :=
                    Finset.sum_le_univ_sum_of_nonneg fun y => V_N.nonneg y
                _ = 1 := V_N.sum_one
            simp_rw [mul_one, ← Finset.sum_mul]
            nlinarith
        _ = δ + v := by ring
    linarith
  -- Apply `klDivergence_event_lower`: `v * log2 (v / u) ≤ 10 + 1 / log 2`, contradicting `v ≥ δ / 2 > δ / 4` and `u < u_thresh`!
  have hv_pos : 0 < v := by linarith
  obtain ⟨hu_pos, hkl_ev⟩ := klDivergence_event_lower V_N U_N hAbs A hv_pos
  have hv_gt : δ / 4 < v := by linarith
  have hratio : Real.exp (Real.log 2 * (10 + 1 / Real.log 2) / (δ / 4)) < v / u := by
    rw [lt_div_iff₀ hu_pos]
    have hmul : Real.exp (Real.log 2 * (10 + 1 / Real.log 2) / (δ / 4)) * u_thresh = δ / 4 := by
      unfold u_thresh
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hexp_pos : 0 < Real.exp (Real.log 2 * (10 + 1 / Real.log 2) / (δ / 4)) := Real.exp_pos _
    calc Real.exp (Real.log 2 * (10 + 1 / Real.log 2) / (δ / 4)) * u
        < Real.exp (Real.log 2 * (10 + 1 / Real.log 2) / (δ / 4)) * u_thresh :=
          mul_lt_mul_of_pos_left hu_lt hexp_pos
      _ = δ / 4 := hmul
      _ < v := hv_gt
  have hlog_gt : (10 + 1 / Real.log 2) / (δ / 4) < log2 (v / u) := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hratio
    rw [Real.log_exp] at h1
    unfold log2
    rw [lt_div_iff₀ hlog2_pos]
    have : (10 + 1 / Real.log 2) / (δ / 4) * Real.log 2 = Real.log 2 * (10 + 1 / Real.log 2) / (δ / 4) := by ring
    linarith
  have hprod_gt : 10 + 1 / Real.log 2 < v * log2 (v / u) := by
    have h1 : (δ / 4) * ((10 + 1 / Real.log 2) / (δ / 4)) < v * log2 (v / u) :=
      mul_lt_mul'' hv_gt hlog_gt (by positivity) (by positivity)
    have hcancel : (δ / 4) * ((10 + 1 / Real.log 2) / (δ / 4)) = 10 + 1 / Real.log 2 := by
      field_simp [ne_of_gt (show 0 < δ / 4 by positivity)]
    linarith
  linarith

/-- **Theorem 1(c) (Uniqueness of the optimal output law `U`):**
Any two stationary capacity-achieving joint processes `P₁, P₂` induce the exact same
finite-dimensional output distributions `P₁.outDist m = P₂.outDist m` for all `m ≥ 1`. -/
theorem thm_convergence_c_unique
    (P₁ P₂ : StationaryJointProcess)
    (h1 : P₁.statRate = C_TD) (h2 : P₂.statRate = C_TD)
    (m : ℕ) (hm : 1 ≤ m) :
    P₁.outDist m = P₂.outDist m := by
  obtain ⟨P₀, h0_opt, h0_ext⟩ := thm_convergence_b
  rw [thm_convergence_c_unique_of_extreme P₀ P₁ h0_opt h0_ext h1 m hm,
      thm_convergence_c_unique_of_extreme P₀ P₂ h0_opt h0_ext h2 m hm]

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
