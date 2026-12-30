import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.PosteriorMean

/-!
# Theorem 1 (`thm:fano-slack`): Exact Sum-Rate Decomposition and Size-Biased Fano-Slack Identity

Proves:
1. Exact decomposition: `I(X₁, X₂; U) = 1 + h(p) - H(X₁ | U) - H(X₂ | U) + I(X₁; X₂ | U)`.
2. Exact size-biased Fano-slack identity: for `π(u) = min(P(X=0 | U=u), P(X=1 | U=u))`,
   `D = E[π(U)] ∈ (0, 1/2]`, error-tilted law `Q_π(u) = π(u) P_U(u) / D`, and
   survival-tilted law `Q_{1-π}(u) = (1 - π(u)) P_U(u) / (1 - D)`:
   `h(D) - E[h(π(U))] = D * KL(Q_π || P_U) + (1 - D) * KL(Q_{1-π} || P_U) ≥ D * KL(Q_π || P_U)`.
3. Single-letter and `n`-letter operational consequences (Eqs. (10)–(11)), plus the operational
   Shannon lower bound `SLB(D₁, D₂) ≤ R₁ + R₂` for `IsBergerTungAchievable`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

section FanoSlackDefs

variable {U : Type*} [Fintype U]

/-- Conditional MAP error probability `π(u) = min(P(X=false | U=u), P(X=true | U=u))`
    for a joint distribution `P` on `Bool × U` (defined as `0` when `P_U(u) = 0`). -/
noncomputable def condMapErr (P : ProbDist (Bool × U)) (u : U) : ℝ :=
  if P.snd.pmf u = 0 then 0 else min (P.pmf (false, u)) (P.pmf (true, u)) / P.snd.pmf u

/-- Expected MAP distortion `D = E[π(U)]`. -/
noncomputable def expectedMapErr (P : ProbDist (Bool × U)) : ℝ :=
  ∑ u : U, P.snd.pmf u * condMapErr P u

theorem condMapErr_mem_Icc (P : ProbDist (Bool × U)) (u : U) :
    0 ≤ condMapErr P u ∧ condMapErr P u ≤ 1 / 2 := by
  unfold condMapErr
  split_ifs with h0
  · norm_num
  · have hpos : 0 < P.snd.pmf u := lt_of_le_of_ne (P.snd.nonneg u) (Ne.symm h0)
    have hsum : P.pmf (false, u) + P.pmf (true, u) = P.snd.pmf u := by
      unfold ProbDist.snd; simp [Fintype.sum_bool, add_comm]
    constructor
    · exact div_nonneg (le_min (P.nonneg _) (P.nonneg _)) hpos.le
    · rw [div_le_iff₀ hpos]
      have hm1 := min_le_left (P.pmf (false, u)) (P.pmf (true, u))
      have hm2 := min_le_right (P.pmf (false, u)) (P.pmf (true, u))
      linarith

theorem expectedMapErr_mem_Icc (P : ProbDist (Bool × U)) :
    0 ≤ expectedMapErr P ∧ expectedMapErr P ≤ 1 / 2 := by
  unfold expectedMapErr
  constructor
  · exact Finset.sum_nonneg fun u _ => mul_nonneg (P.snd.nonneg u) (condMapErr_mem_Icc P u).1
  · calc ∑ u : U, P.snd.pmf u * condMapErr P u
        ≤ ∑ u : U, P.snd.pmf u * (1 / 2) :=
          Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left (condMapErr_mem_Icc P u).2 (P.snd.nonneg u)
      _ = 1 / 2 := by rw [← Finset.sum_mul, P.snd.sum_one, one_mul]

/-- `H(X | U) = E[h(π(U))]` for binary `X`. -/
theorem condEntropy_eq_expected_binaryEntropy (P : ProbDist (Bool × U)) :
    condEntropy P = ∑ u : U, P.snd.pmf u * binaryEntropy (condMapErr P u) := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  set q := P.snd.pmf u
  have hq_nn : 0 ≤ q := P.snd.nonneg u
  have hsum : P.pmf (false, u) + P.pmf (true, u) = q := by
    dsimp only [q]; unfold ProbDist.snd; simp [Fintype.sum_bool, add_comm]
  rw [Fintype.sum_bool]
  by_cases hq0 : q = 0
  · have hf0 : P.pmf (false, u) = 0 :=
      le_antisymm (by linarith [P.nonneg (true, u)]) (P.nonneg (false, u))
    have ht0 : P.pmf (true, u) = 0 :=
      le_antisymm (by linarith [P.nonneg (false, u)]) (P.nonneg (true, u))
    simp [hq0, hf0, ht0, negPLogP]
  · have hqpos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
    have hscale : ∀ r : ℝ, 0 ≤ r →
        negPLogP (q * r) = q * negPLogP r + r * negPLogP q := by
      intro r hr
      rcases hr.eq_or_lt with hr0 | hrpos
      · rw [← hr0]; simp [negPLogP]
      have hqr : 0 < q * r := mul_pos hqpos hrpos
      simp only [negPLogP, not_le.mpr hqr, not_le.mpr hqpos, not_le.mpr hrpos, ↓reduceIte, log2]
      rw [Real.log_mul hqpos.ne' hrpos.ne']
      ring
    set p₀ := P.pmf (false, u) / q
    set p₁ := P.pmf (true, u) / q
    have hp0 : 0 ≤ p₀ := div_nonneg (P.nonneg _) hqpos.le
    have hp1 : 0 ≤ p₁ := div_nonneg (P.nonneg _) hqpos.le
    have hp01 : p₀ + p₁ = 1 := by
      dsimp only [p₀, p₁]; rw [← add_div, hsum, div_self hqpos.ne']
    have hf : P.pmf (false, u) = q * p₀ := by dsimp only [p₀]; field_simp [hqpos.ne']
    have ht : P.pmf (true, u) = q * p₁ := by dsimp only [p₁]; field_simp [hqpos.ne']
    rw [hf, ht, hscale p₀ hp0, hscale p₁ hp1]
    have hmin : condMapErr P u = min p₀ p₁ := by
      unfold condMapErr
      rw [if_neg hq0]
      rcases le_total (P.pmf (false, u)) (P.pmf (true, u)) with h | h
      · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hqpos.le)]
      · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hqpos.le)]
    rw [hmin]
    have hbin : binaryEntropy (min p₀ p₁) = negPLogP p₀ + negPLogP p₁ := by
      rcases le_total p₀ p₁ with hle | hle
      · rw [min_eq_left hle]; unfold binaryEntropy; rw [show 1 - p₀ = p₁ by linarith]
      · rw [min_eq_right hle]; unfold binaryEntropy; rw [show 1 - p₁ = p₀ by linarith]; ring
    rw [hbin]
    linear_combination negPLogP q * hp01

/-- Any deterministic decoder `g : U → Bool` has expected Hamming error `≥ E[π(U)]`. -/
theorem expectedMapErr_le_decoder (P : ProbDist (Bool × U)) (g : U → Bool) :
    expectedMapErr P ≤ ∑ xu : Bool × U, P.pmf xu * binHamming.dist xu.1 (g xu.2) := by
  unfold expectedMapErr
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Fintype.sum_bool]
  unfold condMapErr
  split_ifs with h0
  · rw [h0, zero_mul]
    exact add_nonneg (mul_nonneg (P.nonneg _) (binHamming.nonneg _ _))
      (mul_nonneg (P.nonneg _) (binHamming.nonneg _ _))
  · rw [mul_div_cancel₀ _ h0]
    cases g u <;> simp [binHamming, min_le_left, min_le_right]

/-- Error-tilted distribution `Q_π(u) = π(u) P_U(u) / D` when `D = E[π(U)] > 0`. -/
noncomputable def errorTiltedDist (P : ProbDist (Bool × U)) (hD : 0 < expectedMapErr P) : ProbDist U where
  pmf := fun u => P.snd.pmf u * condMapErr P u / expectedMapErr P
  nonneg := fun u => div_nonneg (mul_nonneg (P.snd.nonneg u) (condMapErr_mem_Icc P u).1) hD.le
  sum_one := by rw [← Finset.sum_div]; exact div_self hD.ne'

/-- Survival-tilted distribution `Q_{1-π}(u) = (1 - π(u)) P_U(u) / (1 - D)` when `D < 1`. -/
noncomputable def survivalTiltedDist (P : ProbDist (Bool × U)) (hD : expectedMapErr P < 1) : ProbDist U where
  pmf := fun u => P.snd.pmf u * (1 - condMapErr P u) / (1 - expectedMapErr P)
  nonneg := fun u => div_nonneg
    (mul_nonneg (P.snd.nonneg u) (by linarith [(condMapErr_mem_Icc P u).2])) (by linarith)
  sum_one := by
    rw [← Finset.sum_div]
    have hnum : ∑ u : U, P.snd.pmf u * (1 - condMapErr P u) = 1 - expectedMapErr P := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, P.snd.sum_one]; rfl
    rw [hnum, div_self (by linarith)]

/-- **Theorem 1(2)** (Size-Biased Fano-Slack Identity):
    For `D = E[π(U)] > 0` (so `D ∈ (0, 1/2]`),
    `h(D) - E[h(π(U))] = D * KL(Q_π || P_U) + (1 - D) * KL(Q_{1-π} || P_U) ≥ D * KL(Q_π || P_U)`. -/
theorem size_biased_fano_slack_exact (P : ProbDist (Bool × U)) (hD : 0 < expectedMapErr P) :
    let D := expectedMapErr P
    let hD1 : D < 1 := lt_of_le_of_lt (expectedMapErr_mem_Icc P).2 (by norm_num)
    binaryEntropy D - ∑ u : U, P.snd.pmf u * binaryEntropy (condMapErr P u) =
      D * klDivergence (errorTiltedDist P hD) P.snd +
      (1 - D) * klDivergence (survivalTiltedDist P hD1) P.snd ∧
    D * klDivergence (errorTiltedDist P hD) P.snd ≤
      binaryEntropy D - ∑ u : U, P.snd.pmf u * binaryEntropy (condMapErr P u) := by
  intro D hD1
  have h1D : 0 < 1 - D := sub_pos.mpr hD1
  have hQ1 : D * klDivergence (errorTiltedDist P hD) P.snd =
      ∑ u : U, P.snd.pmf u * (-negPLogP (condMapErr P u)) - D * log2 D := by
    unfold klDivergence errorTiltedDist
    rw [Finset.mul_sum]
    have hDlog : D * log2 D = ∑ u : U, P.snd.pmf u * condMapErr P u * log2 D := by
      rw [← Finset.sum_mul]; rfl
    rw [hDlog, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    set q := P.snd.pmf u
    set π := condMapErr P u
    have hq_nn : 0 ≤ q := P.snd.nonneg u
    have hπ_nn : 0 ≤ π := (condMapErr_mem_Icc P u).1
    by_cases hq0 : q = 0
    · simp [show P.snd.pmf u = 0 from hq0, hq0, negPLogP]
    by_cases hπ0 : π = 0
    · simp [show condMapErr P u = 0 from hπ0, hπ0, negPLogP]
    have hqpos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
    have hπpos : 0 < π := lt_of_le_of_ne hπ_nn (Ne.symm hπ0)
    have hnum : 0 < q * π / D := div_pos (mul_pos hqpos hπpos) hD
    rw [if_neg (not_le.mpr hnum)]
    have hrat : (q * π / D) / q = π / D := by field_simp [hqpos.ne', hD.ne']
    rw [hrat]
    unfold negPLogP log2
    rw [if_neg (not_le.mpr hπpos), Real.log_div hπpos.ne' hD.ne']
    field_simp [hD.ne']
    ring
  have hQ2 : (1 - D) * klDivergence (survivalTiltedDist P hD1) P.snd =
      ∑ u : U, P.snd.pmf u * (-negPLogP (1 - condMapErr P u)) - (1 - D) * log2 (1 - D) := by
    unfold klDivergence survivalTiltedDist
    rw [Finset.mul_sum]
    have hDlog : (1 - D) * log2 (1 - D) =
        ∑ u : U, P.snd.pmf u * (1 - condMapErr P u) * log2 (1 - D) := by
      rw [← Finset.sum_mul]
      have : ∑ u : U, P.snd.pmf u * (1 - condMapErr P u) = 1 - D := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, P.snd.sum_one]; rfl
      rw [this]
    rw [hDlog, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    set q := P.snd.pmf u
    set π := condMapErr P u
    have hq_nn : 0 ≤ q := P.snd.nonneg u
    have h1π_pos : 0 < 1 - π := by linarith [(condMapErr_mem_Icc P u).2]
    by_cases hq0 : q = 0
    · simp [show P.snd.pmf u = 0 from hq0, hq0, negPLogP]
    have hqpos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
    have hnum : 0 < q * (1 - π) / (1 - D) := div_pos (mul_pos hqpos h1π_pos) h1D
    rw [if_neg (not_le.mpr hnum)]
    have hrat : (q * (1 - π) / (1 - D)) / q = (1 - π) / (1 - D) := by
      field_simp [hqpos.ne', h1D.ne']
    rw [hrat]
    unfold negPLogP log2
    rw [if_neg (not_le.mpr h1π_pos), Real.log_div h1π_pos.ne' h1D.ne']
    dsimp only [q, π, D] at h1D ⊢
    field_simp [h1D.ne']
  have heq : binaryEntropy D - ∑ u : U, P.snd.pmf u * binaryEntropy (condMapErr P u) =
      D * klDivergence (errorTiltedDist P hD) P.snd +
      (1 - D) * klDivergence (survivalTiltedDist P hD1) P.snd := by
    rw [hQ1, hQ2]
    have hbinD : binaryEntropy D = -D * log2 D - (1 - D) * log2 (1 - D) := by
      unfold binaryEntropy negPLogP
      rw [if_neg (not_le.mpr hD), if_neg (not_le.mpr h1D)]; ring
    rw [hbinD]
    have hsum_eq : ∑ u : U, P.snd.pmf u * binaryEntropy (condMapErr P u) =
        -(∑ u : U, P.snd.pmf u * (-negPLogP (condMapErr P u)) +
          ∑ u : U, P.snd.pmf u * (-negPLogP (1 - condMapErr P u))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => by unfold binaryEntropy; ring
    linarith
  refine ⟨heq, ?_⟩
  have hac : AbsCont (survivalTiltedDist P hD1) P.snd := fun u hu => by
    unfold survivalTiltedDist; simp [hu]
  have hnn : 0 ≤ (1 - D) * klDivergence (survivalTiltedDist P hD1) P.snd :=
    mul_nonneg h1D.le (klDivergence_nonneg _ _ hac)
  linarith

/-- **Theorem 1(1)** (Exact Sum-Rate Decomposition):
    For `(X₁, X₂, U)` with `(X₁, X₂) ~ DSBS(p)`,
    `I(X₁, X₂; U) = 1 + h(p) - H(X₁ | U) - H(X₂ | U) + I(X₁; X₂ | U)`. -/
theorem sum_rate_exact_decomposition {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1) :
    mutualInfo (Q.map (fun t => ((t.1, t.2.1), t.2.2))) =
      1 + binaryEntropy p -
      condEntropy (Q.map (fun t => (t.1, t.2.2))) -
      condEntropy (Q.map (fun t => (t.2.1, t.2.2))) +
      condMutualInfo Q := by
  have h1 : (Q.map (fun t => ((t.1, t.2.1), t.2.2))).fst = dsbsDist p hp0 hp1 := by
    rw [← map_fst_eq_fst, map_comp_eq]; exact hmarg
  have h2 : (Q.map (fun t => ((t.1, t.2.1), t.2.2))).snd = Q.map (fun t => t.2.2) := by
    rw [← map_snd_eq_snd, map_comp_eq]; rfl
  have h3 : shannonEntropy (Q.map (fun t => ((t.1, t.2.1), t.2.2))) = shannonEntropy Q := by
    let e : (Bool × Bool × U) ≃ ((Bool × Bool) × U) :=
      ⟨fun t => ((t.1, t.2.1), t.2.2), fun s => (s.1.1, s.1.2, s.2),
       fun ⟨_, _, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
    exact shannonEntropy_map_equiv e Q
  have hsnd1 : (Q.map (fun t => (t.1, t.2.2))).snd = Q.map (fun t => t.2.2) := by
    rw [← map_snd_eq_snd, map_comp_eq]; rfl
  have hsnd2 : (Q.map (fun t => (t.2.1, t.2.2))).snd = Q.map (fun t => t.2.2) := by
    rw [← map_snd_eq_snd, map_comp_eq]; rfl
  unfold mutualInfo condEntropy condMutualInfo
  dsimp only
  rw [h1, h2, h3, hsnd1, hsnd2, shannonEntropy_dsbs p hp0 hp1]
  ring

/-- Error-tilted KL term with convention `0 * KL = 0`. -/
noncomputable def sizeBiasedKL (P : ProbDist (Bool × U)) : ℝ :=
  if hD : 0 < expectedMapErr P then
    expectedMapErr P * klDivergence (errorTiltedDist P hD) P.snd
  else 0

theorem sizeBiasedKL_nonneg (P : ProbDist (Bool × U)) : 0 ≤ sizeBiasedKL P := by
  unfold sizeBiasedKL
  split_ifs with hD
  · refine mul_nonneg hD.le (klDivergence_nonneg _ _ fun u hu => ?_)
    unfold errorTiltedDist; simp [hu]
  · exact le_rfl

/-- `h(D) - H(X | U) ≥ sizeBiasedKL P` for all `D = E[π(U)] ∈ [0, 1/2]`. -/
theorem binaryEntropy_sub_condEntropy_ge_sizeBiasedKL (P : ProbDist (Bool × U)) :
    sizeBiasedKL P ≤ binaryEntropy (expectedMapErr P) - condEntropy P := by
  rw [condEntropy_eq_expected_binaryEntropy]
  unfold sizeBiasedKL
  split_ifs with hD
  · exact (size_biased_fano_slack_exact P hD).2
  · have hD0 : expectedMapErr P = 0 := le_antisymm (not_lt.mp hD) (expectedMapErr_mem_Icc P).1
    have hzero : ∀ u : U, P.snd.pmf u * binaryEntropy (condMapErr P u) = 0 := by
      intro u
      have hterm0 : P.snd.pmf u * condMapErr P u = 0 := by
        have hsum0 : ∑ v : U, P.snd.pmf v * condMapErr P v = 0 := hD0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun v _ =>
          mul_nonneg (P.snd.nonneg v) (condMapErr_mem_Icc P v).1)).mp hsum0 u (Finset.mem_univ u)
      rcases mul_eq_zero.mp hterm0 with hq | hπ
      · simp [hq]
      · simp [hπ, binaryEntropy, negPLogP, log2]
    rw [hD0, Finset.sum_eq_zero (fun u _ => hzero u)]
    simp [binaryEntropy, negPLogP, log2]

/-- **Theorem 1(3a)** (Single-letter lower bound):
    `I(X₁, X₂; U) ≥ SLB(D₁, D₂) + D₁ KL(Q_{π₁} || P_U) + D₂ KL(Q_{π₂} || P_U) + I(X₁; X₂ | U)`. -/
theorem sum_rate_fano_slack_lower {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1) :
    let P₁ := Q.map (fun t => (t.1, t.2.2))
    let P₂ := Q.map (fun t => (t.2.1, t.2.2))
    slb p (expectedMapErr P₁) (expectedMapErr P₂) +
      sizeBiasedKL P₁ + sizeBiasedKL P₂ + condMutualInfo Q ≤
      mutualInfo (Q.map (fun t => ((t.1, t.2.1), t.2.2))) := by
  intro P₁ P₂
  rw [sum_rate_exact_decomposition hp0 hp1 Q hmarg]
  have h1 := binaryEntropy_sub_condEntropy_ge_sizeBiasedKL P₁
  have h2 := binaryEntropy_sub_condEntropy_ge_sizeBiasedKL P₂
  unfold slb
  linarith

/-! ### Theorem 1(3b): `n`-Letter Operational Decomposition & Operational SLB Converse -/

/-- Joint distribution of `(X₁^n, X₂^n, M₁, M₂)` induced by a blocklength-`n` code on `DSBS(p)`. -/
noncomputable def blockCodeDist {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n M₁ M₂ : ℕ}
    (enc₁ : (Fin n → Bool) → Fin M₁) (enc₂ : (Fin n → Bool) → Fin M₂) :
    ProbDist ((Fin n → Bool) × (Fin n → Bool) × (Fin M₁ × Fin M₂)) :=
  (iidDist (dsbsDist p hp0 hp1) n).map fun x =>
    (fun i => (x i).1, fun i => (x i).2, (enc₁ (fun i => (x i).1), enc₂ (fun i => (x i).2)))

/-- Single-letterized time-index + message distribution of `(X_{1,I}, X_{2,I}, (I, M))`
    for `I ~ Unif(Fin n)` independent of `(X₁^n, X₂^n, M)`. -/
noncomputable def timeIndexMessageDist {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n M₁ M₂ : ℕ}
    (hn : 0 < n) (enc₁ : (Fin n → Bool) → Fin M₁) (enc₂ : (Fin n → Bool) → Fin M₂) :
    ProbDist (Bool × Bool × (Fin n × Fin M₁ × Fin M₂)) :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (ProbDist.uniform (α := Fin n) |>.prod (iidDist (dsbsDist p hp0 hp1) n)).map fun ix =>
    ((ix.2 ix.1).1, (ix.2 ix.1).2,
      (ix.1, enc₁ (fun j => (ix.2 j).1), enc₂ (fun j => (ix.2 j).2)))

/-- Helper: entropy of an `n`-fold i.i.d. distribution equals `n * H(P)`. -/
theorem shannonEntropy_iidDist {α : Type*} [Fintype α] (P : ProbDist α) (n : ℕ) :
    shannonEntropy (iidDist P n) = (n : ℝ) * shannonEntropy P := by
  induction n with
  | zero =>
    unfold shannonEntropy iidDist
    simp [negPLogP, log2]
  | succ k ih =>
    -- Split `Fin (k + 1) → α` into `α × (Fin k → α)`
    let e : (Fin (k + 1) → α) ≃ (α × (Fin k → α)) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, f⟩ => by simp }
    have heq : (iidDist P (k + 1)).map e = P.prod (iidDist P k) := by
      refine probDist_ext fun af => ?_
      have hmap : ((iidDist P (k + 1)).map e).pmf af = (iidDist P (k + 1)).pmf (e.symm af) := by
        classical
        unfold ProbDist.map; dsimp only
        rw [Finset.sum_eq_single (e.symm af)]
        · simp
        · intro x _ hne
          have : e x ≠ af := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmap]
      simp only [iidDist, ProbDist.prod, e, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
    have hsh : shannonEntropy (iidDist P (k + 1)) = shannonEntropy (P.prod (iidDist P k)) := by
      rw [← heq, shannonEntropy_map_equiv e]
    rw [hsh]
    -- `H(P × Q) = H(P) + H(Q)` since `mutualInfo (P.prod Q) = 0`
    have hmi : mutualInfo (P.prod (iidDist P k)) = 0 := mutualInfo_prod P (iidDist P k)
    have hfst : (P.prod (iidDist P k)).fst = P := by
      refine probDist_ext fun a => ?_
      simp [ProbDist.fst, ProbDist.prod, ← Finset.mul_sum, (iidDist P k).sum_one]
    have hsnd : (P.prod (iidDist P k)).snd = iidDist P k := by
      refine probDist_ext fun b => ?_
      simp [ProbDist.snd, ProbDist.prod, ← Finset.sum_mul, P.sum_one]
    unfold mutualInfo at hmi
    rw [hfst, hsnd] at hmi
    rw [Nat.cast_succ]
    linarith

/-- Helper: conditional entropy subadditivity `H(X^n | M) ≤ ∑_{i} H(X_i | M)`. -/
theorem condEntropy_vec_le_sum {α M : Type*} [Fintype α] [Fintype M]
    (n : ℕ) (Q : ProbDist ((Fin n → α) × M)) :
    condEntropy Q ≤ ∑ i : Fin n, condEntropy (Q.map (fun t => (t.1 i, t.2))) := by
  induction n with
  | zero =>
    let e : ((Fin 0 → α) × M) ≃ M :=
      ⟨Prod.snd, fun m => (fun i => i.elim0, m),
       fun ⟨f, m⟩ => Prod.ext (Subsingleton.elim _ _) rfl, fun _ => rfl⟩
    have heq : shannonEntropy Q = shannonEntropy Q.snd := by
      rw [← map_snd_eq_snd]
      exact (shannonEntropy_map_equiv e Q).symm
    unfold condEntropy; simp [heq]
  | succ k ih =>
    -- Chain rule: `H(X_0, X_{1..k} | M) = H(X_0 | M) + H(X_{1..k} | X_0, M) ≤ H(X_0 | M) + H(X_{1..k} | M)`.
    let Q₀ := Q.map (fun t => (t.1 0, t.2))
    let Qtail := Q.map (fun t => (fun i : Fin k => t.1 i.succ, t.2))
    have hstep : condEntropy Q ≤ condEntropy Q₀ + condEntropy Qtail := by
      let T : ProbDist (α × (Fin k → α) × M) :=
        Q.map (fun t => (t.1 0, (fun i : Fin k => t.1 i.succ), t.2))
      have hnn : 0 ≤ condMutualInfo T := condMutualInfo_nonneg T
      unfold condMutualInfo T at hnn; dsimp only at hnn
      rw [map_comp_eq, map_comp_eq, map_comp_eq] at hnn
      let e : ((Fin (k + 1) → α) × M) ≃ (α × (Fin k → α) × M) :=
        ⟨fun t => (t.1 0, fun i => t.1 i.succ, t.2),
         fun s => (Fin.cons s.1 s.2.1, s.2.2),
         fun ⟨x, m⟩ => Prod.ext (by ext i; refine Fin.cases ?_ ?_ i <;> simp) rfl,
         fun ⟨a, f, m⟩ => by simp⟩
      have hTeq : shannonEntropy (Q.map (fun t => (t.1 0, (fun i : Fin k => t.1 i.succ), t.2))) =
          shannonEntropy Q := shannonEntropy_map_equiv e Q
      have hsnd0 : Q₀.snd = Q.snd := by
        dsimp only [Q₀]; rw [← map_snd_eq_snd, map_comp_eq, ← map_snd_eq_snd]; rfl
      have hsndT : Qtail.snd = Q.snd := by
        dsimp only [Qtail]; rw [← map_snd_eq_snd, map_comp_eq, ← map_snd_eq_snd]; rfl
      have hTz : Q.map ((fun t : α × (Fin k → α) × M => t.2.2) ∘
          fun t => (t.1 0, (fun i : Fin k => t.1 i.succ), t.2)) = Q.snd := by
        rw [← map_snd_eq_snd]; rfl
      unfold condEntropy
      rw [hsnd0, hsndT]
      rw [hTeq, hTz] at hnn
      change shannonEntropy Q₀ + shannonEntropy Qtail - shannonEntropy Q - shannonEntropy Q.snd ≥ 0 at hnn
      linarith
    have hih := ih Qtail
    have htail_sum : (∑ i : Fin k, condEntropy (Qtail.map (fun t => (t.1 i, t.2)))) =
        ∑ i : Fin k, condEntropy (Q.map (fun t => (t.1 i.succ, t.2))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Qtail]; rw [map_comp_eq]; rfl
    rw [Fin.sum_univ_succ, ← htail_sum]
    linarith

/-- Helper: `H(X_I | I, M) = (1/n) ∑_i H(X_i | M)` for uniform independent `I`. -/
theorem condEntropy_timeIndex_eq_avg {α M : Type*} [Fintype α] [Fintype M]
    {n : ℕ} (hn : 0 < n) (Q : ProbDist ((Fin n → α) × M)) :
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    condEntropy ((ProbDist.uniform (α := Fin n) |>.prod Q).map fun t => (t.2.1 t.1, (t.1, t.2.2))) =
      (1 / (n : ℝ)) * ∑ i : Fin n, condEntropy (Q.map (fun t => (t.1 i, t.2))) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set R := (ProbDist.uniform (α := Fin n) |>.prod Q).map fun t => (t.2.1 t.1, (t.1, t.2.2))
  have hR_pmf : ∀ a i m, R.pmf (a, (i, m)) = (1 / (n : ℝ)) * (Q.map (fun t => (t.1 i, t.2))).pmf (a, m) := by
    intro a i m
    classical
    unfold R ProbDist.map ProbDist.prod ProbDist.uniform; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [Fintype.card_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xm _ => ?_
      by_cases h : xm.1 i = a ∧ xm.2 = m <;> simp [Prod.mk.injEq, h]
    · intro j _ hj; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRsnd_pmf : ∀ i m, R.snd.pmf (i, m) = (1 / (n : ℝ)) * Q.snd.pmf m := by
    intro i m
    unfold ProbDist.snd; dsimp only
    simp_rw [hR_pmf, ← Finset.mul_sum]
    congr 1
    have : (Q.map (fun t => (t.1 i, t.2))).snd = Q.snd := by
      rw [← map_snd_eq_snd, map_comp_eq, ← map_snd_eq_snd]; rfl
    exact congrArg (fun P => ProbDist.pmf P m) this
  have hscale : ∀ r : ℝ, 0 ≤ r →
      negPLogP ((1 / (n : ℝ)) * r) = (1 / (n : ℝ)) * negPLogP r + r * negPLogP (1 / (n : ℝ)) := by
    intro r hr
    have h1n : 0 < 1 / (n : ℝ) := by positivity
    rcases hr.eq_or_lt with rfl | hrpos
    · simp [negPLogP]
    have hpr : 0 < (1 / (n : ℝ)) * r := mul_pos h1n hrpos
    simp only [negPLogP, not_le.mpr hpr, not_le.mpr h1n, not_le.mpr hrpos, ↓reduceIte, log2]
    rw [Real.log_mul h1n.ne' hrpos.ne']; ring
  have hH_R : shannonEntropy R =
      (1 / (n : ℝ)) * (∑ i : Fin n, shannonEntropy (Q.map (fun t => (t.1 i, t.2)))) +
        (n : ℝ) * negPLogP (1 / (n : ℝ)) := by
    conv_lhs => unfold shannonEntropy
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    have h1 : ∀ i : Fin n,
        ∑ m : M, ∑ a : α, negPLogP (R.pmf (a, (i, m))) =
          (1 / (n : ℝ)) * shannonEntropy (Q.map (fun t => (t.1 i, t.2))) +
            negPLogP (1 / (n : ℝ)) := by
      intro i
      simp_rw [hR_pmf]
      have hterm : ∀ m a, negPLogP ((1 / (n : ℝ)) * (Q.map (fun t => (t.1 i, t.2))).pmf (a, m)) =
          (1 / (n : ℝ)) * negPLogP ((Q.map (fun t => (t.1 i, t.2))).pmf (a, m)) +
            (Q.map (fun t => (t.1 i, t.2))).pmf (a, m) * negPLogP (1 / (n : ℝ)) :=
        fun m a => hscale _ ((Q.map (fun t => (t.1 i, t.2))).nonneg _)
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Fintype.sum_prod_type_right, (Q.map (fun t => (t.1 i, t.2))).sum_one, one_mul]
      conv_rhs => unfold shannonEntropy
      rw [Fintype.sum_prod_type_right]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hH_Rsnd : shannonEntropy R.snd = shannonEntropy Q.snd + (n : ℝ) * negPLogP (1 / (n : ℝ)) := by
    conv_lhs => unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin n, ∑ m : M, negPLogP (R.snd.pmf (i, m)) =
        (1 / (n : ℝ)) * shannonEntropy Q.snd + negPLogP (1 / (n : ℝ)) := by
      intro i
      simp_rw [hRsnd_pmf]
      have hterm : ∀ m, negPLogP ((1 / (n : ℝ)) * Q.snd.pmf m) =
          (1 / (n : ℝ)) * negPLogP (Q.snd.pmf m) + Q.snd.pmf m * negPLogP (1 / (n : ℝ)) :=
        fun m => hscale _ (Q.snd.nonneg m)
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Q.snd.sum_one,
        one_mul]
      rfl
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn_pos.ne']
  unfold condEntropy
  rw [hH_R, hH_Rsnd]
  have hsnd_eq : ∀ i : Fin n, (Q.map (fun t => (t.1 i, t.2))).snd = Q.snd := fun i => by
    rw [← map_snd_eq_snd, map_comp_eq, ← map_snd_eq_snd]; rfl
  simp_rw [hsnd_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']
  ring

/-- **Theorem 1(3b)** (`n`-letter operational Fano-slack lower bound, Eq. (11)):
    For any blocklength-`n` code (`n > 0`) on `DSBS(p)` with message alphabets `Fin M₁, Fin M₂`,
    `R₁ + R₂ ≥ SLB(D₁, D₂) + D₁ KL(Q_{π₁} || P_{I, M}) + D₂ KL(Q_{π₂} || P_{I, M}) + (1/n) I(X₁^n; X₂^n | M)`. -/
theorem operational_fano_slack_lower {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n M₁ M₂ : ℕ} (hn : 0 < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : (Fin n → Bool) → Fin M₁) (enc₂ : (Fin n → Bool) → Fin M₂) :
    let Qn := blockCodeDist hp0 hp1 enc₁ enc₂
    let Qim := timeIndexMessageDist hp0 hp1 hn enc₁ enc₂
    let P₁ := Qim.map (fun t => (t.1, t.2.2))
    let P₂ := Qim.map (fun t => (t.2.1, t.2.2))
    slb p (expectedMapErr P₁) (expectedMapErr P₂) +
      sizeBiasedKL P₁ + sizeBiasedKL P₂ + condMutualInfo Qn / (n : ℝ) ≤
      log2 (M₁ : ℝ) / (n : ℝ) + log2 (M₂ : ℝ) / (n : ℝ) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro Qn Qim P₁ P₂
  -- 1. `log₂ M₁ + log₂ M₂ = log₂ (M₁ * M₂) ≥ H(M) ≥ I(X₁^n, X₂^n; M)`
  have hcard_le : shannonEntropy (Qn.map (fun t => t.2.2)) ≤ log2 (M₁ : ℝ) + log2 (M₂ : ℝ) := by
    have h1 := shannonEntropy_le_log2_card (Qn.map (fun t => t.2.2))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h1
    unfold log2 at h1 ⊢
    rw [Real.log_mul (Nat.cast_pos.mpr hM₁).ne' (Nat.cast_pos.mpr hM₂).ne', add_div] at h1
    exact h1
  have hmi_le_H : mutualInfo (Qn.map (fun t => ((t.1, t.2.1), t.2.2))) ≤
      shannonEntropy (Qn.map (fun t => t.2.2)) := by
    have h := mutualInfo_le_entropy_snd (Qn.map (fun t => ((t.1, t.2.1), t.2.2)))
    have hsnd : (Qn.map (fun t => ((t.1, t.2.1), t.2.2))).snd = Qn.map (fun t => t.2.2) := by
      rw [← map_snd_eq_snd, map_comp_eq]; rfl
    rwa [hsnd] at h
  -- 2. Exact `n`-letter decomposition:
  -- `I(X₁^n, X₂^n; M) = n(1 + h(p)) - H(X₁^n | M) - H(X₂^n | M) + I(X₁^n; X₂^n | M)`
  have hdecomp : mutualInfo (Qn.map (fun t => ((t.1, t.2.1), t.2.2))) =
      (n : ℝ) * (1 + binaryEntropy p) -
      condEntropy (Qn.map (fun t => (t.1, t.2.2))) -
      condEntropy (Qn.map (fun t => (t.2.1, t.2.2))) +
      condMutualInfo Qn := by
    have hH_src : shannonEntropy ((Qn.map (fun t => ((t.1, t.2.1), t.2.2))).fst) =
        (n : ℝ) * (1 + binaryEntropy p) := by
      have hfst : (Qn.map (fun t => ((t.1, t.2.1), t.2.2))).fst =
          (iidDist (dsbsDist p hp0 hp1) n).map (fun x => (fun i => (x i).1, fun i => (x i).2)) := by
        rw [← map_fst_eq_fst, map_comp_eq]; unfold Qn blockCodeDist; rw [map_comp_eq]; rfl
      rw [hfst]
      let e : (Fin n → Bool × Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
        ⟨fun x => (fun i => (x i).1, fun i => (x i).2), fun p i => (p.1 i, p.2 i),
         fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
      change shannonEntropy ((iidDist (dsbsDist p hp0 hp1) n).map e) = (n : ℝ) * (1 + binaryEntropy p)
      rw [shannonEntropy_map_equiv e, shannonEntropy_iidDist, shannonEntropy_dsbs p hp0 hp1]
    have h2 : (Qn.map (fun t => ((t.1, t.2.1), t.2.2))).snd = Qn.map (fun t => t.2.2) := by
      rw [← map_snd_eq_snd, map_comp_eq]; rfl
    have h3 : shannonEntropy (Qn.map (fun t => ((t.1, t.2.1), t.2.2))) = shannonEntropy Qn := by
      let e : ((Fin n → Bool) × (Fin n → Bool) × (Fin M₁ × Fin M₂)) ≃
          (((Fin n → Bool) × (Fin n → Bool)) × (Fin M₁ × Fin M₂)) :=
        ⟨fun t => ((t.1, t.2.1), t.2.2), fun s => (s.1.1, s.1.2, s.2),
         fun ⟨_, _, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
      exact shannonEntropy_map_equiv e Qn
    have hsnd1 : (Qn.map (fun t => (t.1, t.2.2))).snd = Qn.map (fun t => t.2.2) := by
      rw [← map_snd_eq_snd, map_comp_eq]; rfl
    have hsnd2 : (Qn.map (fun t => (t.2.1, t.2.2))).snd = Qn.map (fun t => t.2.2) := by
      rw [← map_snd_eq_snd, map_comp_eq]; rfl
    unfold mutualInfo condEntropy condMutualInfo
    dsimp only
    rw [hH_src, h2, h3, hsnd1, hsnd2]
    ring
  -- 3. Subadditivity: `H(X_j^n | M) / n ≤ H(X_{j, I} | I, M)`
  have hsub1 : condEntropy (Qn.map (fun t => (t.1, t.2.2))) / (n : ℝ) ≤ condEntropy P₁ := by
    have h1 := condEntropy_vec_le_sum n (Qn.map (fun t => (t.1, t.2.2)))
    have h2 := condEntropy_timeIndex_eq_avg hn (Qn.map (fun t => (t.1, t.2.2)))
    have hP1_eq : P₁ = (ProbDist.uniform (α := Fin n) |>.prod (Qn.map (fun t => (t.1, t.2.2)))).map
        fun t => (t.2.1 t.1, (t.1, t.2.2)) := by
      -- Both pushforward `(I, x^n)` via `(x_I.1, (I, enc₁ x₁, enc₂ x₂))`
      dsimp only [P₁, Qim, timeIndexMessageDist, Qn, blockCodeDist]
      rw [map_comp_eq, map_comp_eq]
      -- `prod` commutes with `map` on the second coordinate
      have hprod_map : ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
          (PA : ProbDist A) (PB : ProbDist B) (f : B → C),
          PA.prod (PB.map f) = (PA.prod PB).map (Prod.map id f) := by
        intro A B C _ _ _ PA PB f
        classical
        refine probDist_ext fun ac => ?_
        cases ac with | mk a c =>
        unfold ProbDist.prod ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp only [Prod.map_apply, id_eq, Prod.mk.injEq, true_and, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
        · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.map_apply, id_eq, Prod.mk.injEq, ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hprod_map (ProbDist.uniform (α := Fin n)) (iidDist (dsbsDist p hp0 hp1) n) _, map_comp_eq]; rfl
    rw [hP1_eq, h2, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h1 hn_pos.le
  have hsub2 : condEntropy (Qn.map (fun t => (t.2.1, t.2.2))) / (n : ℝ) ≤ condEntropy P₂ := by
    have h1 := condEntropy_vec_le_sum n (Qn.map (fun t => (t.2.1, t.2.2)))
    have h2 := condEntropy_timeIndex_eq_avg hn (Qn.map (fun t => (t.2.1, t.2.2)))
    have hP2_eq : P₂ = (ProbDist.uniform (α := Fin n) |>.prod (Qn.map (fun t => (t.2.1, t.2.2)))).map
        fun t => (t.2.1 t.1, (t.1, t.2.2)) := by
      dsimp only [P₂, Qim, timeIndexMessageDist, Qn, blockCodeDist]
      rw [map_comp_eq, map_comp_eq]
      have hprod_map : ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
          (PA : ProbDist A) (PB : ProbDist B) (f : B → C),
          PA.prod (PB.map f) = (PA.prod PB).map (Prod.map id f) := by
        intro A B C _ _ _ PA PB f
        classical
        refine probDist_ext fun ac => ?_
        cases ac with | mk a c =>
        unfold ProbDist.prod ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp only [Prod.map_apply, id_eq, Prod.mk.injEq, true_and, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
        · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.map_apply, id_eq, Prod.mk.injEq, ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hprod_map (ProbDist.uniform (α := Fin n)) (iidDist (dsbsDist p hp0 hp1) n) _, map_comp_eq]; rfl
    rw [hP2_eq, h2, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h1 hn_pos.le
  -- 4. Combine with `binaryEntropy_sub_condEntropy_ge_sizeBiasedKL`
  have hf1 := binaryEntropy_sub_condEntropy_ge_sizeBiasedKL P₁
  have hf2 := binaryEntropy_sub_condEntropy_ge_sizeBiasedKL P₂
  have hdiv : mutualInfo (Qn.map (fun t => ((t.1, t.2.1), t.2.2))) / (n : ℝ) ≤
      log2 (M₁ : ℝ) / (n : ℝ) + log2 (M₂ : ℝ) / (n : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (le_trans hmi_le_H hcard_le) hn_pos.le
  rw [hdecomp] at hdiv
  have hdiv_eq : ((n : ℝ) * (1 + binaryEntropy p) -
      condEntropy (Qn.map (fun t => (t.1, t.2.2))) -
      condEntropy (Qn.map (fun t => (t.2.1, t.2.2))) +
      condMutualInfo Qn) / (n : ℝ) =
      1 + binaryEntropy p -
      condEntropy (Qn.map (fun t => (t.1, t.2.2))) / (n : ℝ) -
      condEntropy (Qn.map (fun t => (t.2.1, t.2.2))) / (n : ℝ) +
      condMutualInfo Qn / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [hdiv_eq] at hdiv
  unfold slb
  linarith

/-- **Operational Shannon Lower Bound Converse**: Every operationally achievable
    `(R₁, R₂, D₁, D₂)` for `DSBS(p)` with `D₁, D₂ ∈ [0, 1/2]` satisfies `SLB(D₁, D₂) ≤ R₁ + R₂`. -/
theorem operational_slb_converse {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {R₁ R₂ D₁ D₂ : ℝ} (hD₁0 : 0 ≤ D₁) (hD₁1 : D₁ ≤ 1 / 2) (hD₂0 : 0 ≤ D₂) (hD₂1 : D₂ ≤ 1 / 2)
    (h : IsBergerTungAchievable (dsbsDist p hp0 hp1) binHamming binHamming R₁ R₂ D₁ D₂) :
    slb p D₁ D₂ ≤ R₁ + R₂ := by
  obtain ⟨hR₁, hR₂, hach⟩ := h
  -- Show `slb p D₁ D₂ ≤ R₁ + R₂ + η` for every `η > 0` by continuity of `binaryEntropy`
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hcont : ContinuousOn binaryEntropy (Set.Icc 0 1) := binaryEntropy_continuousOn
  -- Pick `ε > 0` small enough that `h(min(1/2, D_j + ε)) ≤ h(D_j) + η / 4` and `2ε ≤ η / 2`.
  have hδ₁ : ∃ δ₁ > 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - D₁| < δ₁ →
      binaryEntropy x ≤ binaryEntropy D₁ + η / 4 := by
    have hc := (Metric.continuousOn_iff.mp hcont) D₁ ⟨hD₁0, by linarith⟩ (η / 4) (by linarith)
    obtain ⟨δ₁, hδ₁, hmap⟩ := hc
    refine ⟨δ₁, hδ₁, fun x hx hdist => ?_⟩
    have := hmap x hx (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  have hδ₂ : ∃ δ₂ > 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - D₂| < δ₂ →
      binaryEntropy x ≤ binaryEntropy D₂ + η / 4 := by
    have hc := (Metric.continuousOn_iff.mp hcont) D₂ ⟨hD₂0, by linarith⟩ (η / 4) (by linarith)
    obtain ⟨δ₂, hδ₂, hmap⟩ := hc
    refine ⟨δ₂, hδ₂, fun x hx hdist => ?_⟩
    have := hmap x hx (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := hδ₁
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := hδ₂
  set ε := min (η / 4) (min (δ₁ / 2) (δ₂ / 2))
  have hεpos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  obtain ⟨N, hN⟩ := hach ε hεpos
  set n := max N 1
  have hn : 0 < n := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁ + ε))))
  set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂ + ε))))
  obtain ⟨enc₁, enc₂, dec₁, dec₂, havg1, havg2⟩ := hN n (le_max_left _ _)
  have hM₁ : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hop := operational_fano_slack_lower hp0 hp1 hn hM₁ hM₂ enc₁ enc₂
  set Qim := timeIndexMessageDist hp0 hp1 hn enc₁ enc₂
  set P₁ := Qim.map (fun t => (t.1, t.2.2))
  set P₂ := Qim.map (fun t => (t.2.1, t.2.2))
  -- Rate upper bounds: `log₂ M_j / n ≤ R_j + ε`
  have hlogM : ∀ (R : ℝ), 0 ≤ R →
      log2 ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) : ℕ) : ℝ) / (n : ℝ) ≤ R + ε := by
    intro R hR
    have hle := InfoTheory.Known.Certificates.MultiterminalSourceCoding.natMaxFloor_rpow_le
      (n := n) (r := R + ε) (by linarith)
    have hpos : (0 : ℝ) < (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog : log2 ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) : ℕ) : ℝ) ≤
        (n : ℝ) * (R + ε) := by
      unfold log2
      rw [div_le_iff₀ hlog2]
      calc Real.log ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) : ℕ) : ℝ)
          ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) * (R + ε))) := Real.log_le_log hpos hle
        _ = (n : ℝ) * (R + ε) * Real.log 2 := Real.log_rpow (by norm_num) _
    rw [div_le_iff₀ hn_pos]; linarith
  have hrate1 := hlogM R₁ hR₁
  have hrate2 := hlogM R₂ hR₂
  -- Distortion bounds: `expectedMapErr P_j ≤ D_j + ε`
  have hdist1 : expectedMapErr P₁ ≤ D₁ + ε := by
    have hdec := expectedMapErr_le_decoder P₁ (fun im => dec₁ im.2 im.1)
    have heq : (∑ xu : Bool × (Fin n × Fin M₁ × Fin M₂),
        P₁.pmf xu * binHamming.dist xu.1 (dec₁ xu.2.2 xu.2.1)) =
        ∑ x : Fin n → Bool × Bool, (∏ i : Fin n, (dsbsDist p hp0 hp1).pmf (x i)) *
          ((1 / (n : ℝ)) * ∑ i : Fin n, binHamming.dist (x i).1
            (dec₁ (enc₁ (fun j => (x j).1), enc₂ (fun j => (x j).2)) i)) := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      dsimp only [P₁, Qim, timeIndexMessageDist]
      rw [map_comp_eq, ← sum_pmf_mul_comp]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Function.comp_apply, ProbDist.prod, ProbDist.uniform, iidDist, Fintype.card_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    exact le_trans hdec (by rw [heq]; exact havg1)
  have hdist2 : expectedMapErr P₂ ≤ D₂ + ε := by
    have hdec := expectedMapErr_le_decoder P₂ (fun im => dec₂ im.2 im.1)
    have heq : (∑ xu : Bool × (Fin n × Fin M₁ × Fin M₂),
        P₂.pmf xu * binHamming.dist xu.1 (dec₂ xu.2.2 xu.2.1)) =
        ∑ x : Fin n → Bool × Bool, (∏ i : Fin n, (dsbsDist p hp0 hp1).pmf (x i)) *
          ((1 / (n : ℝ)) * ∑ i : Fin n, binHamming.dist (x i).2
            (dec₂ (enc₁ (fun j => (x j).1), enc₂ (fun j => (x j).2)) i)) := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      dsimp only [P₂, Qim, timeIndexMessageDist]
      rw [map_comp_eq, ← sum_pmf_mul_comp]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Function.comp_apply, ProbDist.prod, ProbDist.uniform, iidDist, Fintype.card_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    exact le_trans hdec (by rw [heq]; exact havg2)
  -- Monotonicity of `binaryEntropy` on `[0, 1/2]`
  have hh1 : binaryEntropy (expectedMapErr P₁) ≤ binaryEntropy D₁ + η / 4 := by
    set d₁ := min (1 / 2) (D₁ + ε)
    have hd1_le : expectedMapErr P₁ ≤ d₁ := le_min (expectedMapErr_mem_Icc P₁).2 hdist1
    have hmono : binaryEntropy (expectedMapErr P₁) ≤ binaryEntropy d₁ :=
      binaryEntropy_strictMonoOn.monotoneOn
        ⟨(expectedMapErr_mem_Icc P₁).1, (expectedMapErr_mem_Icc P₁).2⟩
        ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩ hd1_le
    have hd1_dist : |d₁ - D₁| < δ₁ := by
      have h1 : D₁ ≤ d₁ := le_min hD₁1 (by linarith)
      have h2 : d₁ ≤ D₁ + ε := min_le_right _ _
      rw [abs_of_nonneg (by linarith)]
      have hε1 : ε ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    exact le_trans hmono (hδ₁ d₁ ⟨le_min (by norm_num) (by linarith),
      le_trans (min_le_left _ _) (by norm_num)⟩ hd1_dist)
  have hh2 : binaryEntropy (expectedMapErr P₂) ≤ binaryEntropy D₂ + η / 4 := by
    set d₂ := min (1 / 2) (D₂ + ε)
    have hd2_le : expectedMapErr P₂ ≤ d₂ := le_min (expectedMapErr_mem_Icc P₂).2 hdist2
    have hmono : binaryEntropy (expectedMapErr P₂) ≤ binaryEntropy d₂ :=
      binaryEntropy_strictMonoOn.monotoneOn
        ⟨(expectedMapErr_mem_Icc P₂).1, (expectedMapErr_mem_Icc P₂).2⟩
        ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩ hd2_le
    have hd2_dist : |d₂ - D₂| < δ₂ := by
      have h1 : D₂ ≤ d₂ := le_min hD₂1 (by linarith)
      have h2 : d₂ ≤ D₂ + ε := min_le_right _ _
      rw [abs_of_nonneg (by linarith)]
      have hε2 : ε ≤ δ₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
    exact le_trans hmono (hδ₂ d₂ ⟨le_min (by norm_num) (by linarith),
      le_trans (min_le_left _ _) (by norm_num)⟩ hd2_dist)
  have hsb1 := sizeBiasedKL_nonneg P₁
  have hsb2 := sizeBiasedKL_nonneg P₂
  have hcmi : 0 ≤ condMutualInfo (blockCodeDist hp0 hp1 enc₁ enc₂) / (n : ℝ) :=
    div_nonneg (condMutualInfo_nonneg _) hn_pos.le
  have hεη : ε ≤ η / 4 := min_le_left _ _
  unfold slb at hop ⊢
  linarith

end FanoSlackDefs

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
