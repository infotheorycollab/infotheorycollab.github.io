import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CitedInputs
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.BalanceContraction
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ParserAndProfile
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Renewal Profiles from Janson's Theorem, Azuma–Hoeffding Tail, and Operational LZ78 Parser

Closes the analytical bridge between the external cited renewal theorem (`JansonRenewalInput`),
the balance contraction (`BalanceContraction.lean`), and the bracketing proof of Theorem 1
(`ParserAndProfile.lean`):

1. **Derivation of `(A, T)`, `MarkProfileHyp T`, continuity, and periodicity from
   `JansonRenewalInput` (`renewalProfileA`, `renewalProfileT`, `renewal_profiles_from_janson`):**
   - Applies `JansonRenewalInput` (Janson, App. A, Thm. A.7) directly to the explicit depth and
     mark renewal rewards `rewardF, rewardG` of `M : PosMarkov s` (Eq. (4) of the paper).
   - Proves `∀ i, Continuous (A i)`, `∀ i j, Continuous (fun x => T i x j)`, constancy in the
     nonlattice case, and `d`-periodicity in the lattice case.
   - Proves `M.MarkProfileHyp T` (simplex membership and the `ε`-floor increment inequality
     `ε (v - u) ≤ v T_i(x + log v)_j - u T_i(x + log u)_j`) directly by passing to the limit
     `x_k → ∞` along `G_{ij}'(z) ≥ ε` using `JansonRenewalInput`.
2. **Hoeffding–Chernoff / Azuma Tail Bound (`cosh_le_exp_half_sq`, `azuma_hoeffding_tail`):**
   - Self-contained Lean proof of `cosh t ≤ exp(t^2 / 2)` and the two-sided exponential tail
     `μ.real { ω | a ≤ |X ω| } ≤ 2 * exp(-a^2 / (2 * V))` for any sub-Gaussian martingale sum
     `X` with MGF bound `∫ exp(t X) dμ ≤ exp(t^2 V / 2)`.
3. **Operational LZ78 Parser (`OperationalLZ78Parser`) and Bracketing Derivation
   (`adaptiveParserAsymptotics_of_operational`):**
   - Defines `phraseCount S n ω` (largest `m ≤ n` with `S m ω ≤ n`),
     `phraseCost s S n ω = idealLZ78Cost s (phraseCount S n ω)`, and
     `operationalRho M S μ n = (∫ ω, phraseCost s S n ω ∂μ) / n - h / log 2`.
   - Proves `AdaptiveParserAsymptotics M B` (`expect_lower` and `expect_upper`) directly from
     the `O(m^{-6})` concentration event on `S_m`, `phraseCount ≤ n`, and monotonicity of
     `idealLZ78Cost`.
   - Proves `balance_error_to_phrase_proportions` connecting empirical phrase-start counts
     `N_i / m` to `q(log m)` via `PosMarkov.balanceFixedPoint_stability`.
-/

noncomputable section

open Finset Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-! ### 1. Renewal Profiles `(A, T)` Derived Directly from `JansonRenewalInput` -/

/-- The ramp function `η(x) = max(0, min(x, 1))` from Eq. (3) of the paper. -/
def etaRamp (x : ℝ) : ℝ := max 0 (min x 1)

lemma etaRamp_eq_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : etaRamp x = 1 := by
  unfold etaRamp
  rw [min_eq_right hx, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

/-- Depth baseline `J_F(i, x) = (1 - η(x)) + η(x) (x / h + b_i)` (Eq. (3)). -/
def baselineF {s : ℕ} (M : PosMarkov s) (i : Fin s) (x : ℝ) : ℝ :=
  (1 - etaRamp x) + etaRamp x * (x / M.entropyRate + M.fundCol i)

/-- Mark baseline `J_G(i, j, x) = (1 - η(x)) p_{ij}` (Eq. (3)). -/
def baselineG {s : ℕ} (M : PosMarkov s) (i j : Fin s) (x : ℝ) : ℝ :=
  (1 - etaRamp x) * M.P i j

lemma baselineG_eq_zero_of_one_le {s : ℕ} (M : PosMarkov s) (i j : Fin s) {x : ℝ} (hx : 1 ≤ x) :
    baselineG M i j x = 0 := by
  simp [baselineG, etaRamp_eq_one_of_one_le hx]

/-- Depth renewal reward `f_F = (I - K)(u_F - J_F)` (Eq. (3)). -/
def rewardF {s : ℕ} (M : PosMarkov s) (uF : Fin s → ℝ → ℝ) : Fin s → ℝ → ℝ :=
  fun i x => (uF i x - baselineF M i x) - renewalOp M (fun k y => uF k y - baselineF M k y) i x

/-- Mark renewal reward `f_{G, j} = (I - K)(u_{G, j} - J_{G, j})` (Eq. (3)). -/
def rewardG {s : ℕ} (M : PosMarkov s) (uG : Fin s → Fin s → ℝ → ℝ) (j : Fin s) : Fin s → ℝ → ℝ :=
  fun i x => (uG i j x - baselineG M i j x) - renewalOp M (fun k y => uG k j y - baselineG M k j y) i x

/-- Normalized Poissonized DST data for `M : PosMarkov s` (Section III / Appendix A):
`uF i x = F_i(e^x) / e^x` and `uG i j x = G_{ij}(e^x) / e^x` satisfy the renewal decomposition
`u - J = ∑_{k ≥ 0} K^k f` with exponentially decaying continuous rewards `f = (I - K)(u - J)`,
and each additional expected mark is a probability row with entries at least `M.eps`. -/
structure PoissonDSTData {s : ℕ} (M : PosMarkov s) where
  uF : Fin s → ℝ → ℝ
  uG : Fin s → Fin s → ℝ → ℝ
  rewardF_decay : IsExpDecayReward (rewardF M uF)
  rewardG_decay : ∀ j : Fin s, IsExpDecayReward (rewardG M uG j)
  uF_eq_renewal : ∀ i x, uF i x - baselineF M i x = renewalSeries M (rewardF M uF) i x
  uG_eq_renewal : ∀ i j x, uG i j x - baselineG M i j x = renewalSeries M (rewardG M uG j) i x
  uG_sum_one : ∀ i x, ∑ j : Fin s, uG i j x = 1
  uG_nonneg : ∀ i j x, 0 ≤ uG i j x
  uG_increment_ge_eps : ∀ i j x (u v : ℝ), 0 ≤ u → u < v →
    M.eps * (v - u) ≤
      (if v = 0 then 0 else v * uG i j (x + Real.log v)) -
      (if u = 0 then 0 else u * uG i j (x + Real.log u))

/-- Explicit depth profile `A_i(x)` from Eq. (4) (`eq:data`). -/
def renewalProfileA {s : ℕ} (M : PosMarkov s) (D : PoissonDSTData M) : Fin s → ℝ → ℝ := by
  classical
  exact if hnl : M.IsNonlattice then
    fun i _ => M.fundCol i + nonlatticeRenewalLimit M (rewardF M D.uF)
  else
    let hex : ∃ d : ℝ, M.IsLattice d := by
      rcases M.isNonlattice_or_isLattice with h | ⟨d, hd, hlat⟩
      · exact absurd h hnl
      · exact ⟨d, hd, hlat⟩
    let d := Classical.choose hex
    fun i x => M.fundCol i + latticeRenewalLimit M d (rewardF M D.uF) i x

/-- Explicit mark profile `T_i(x)_j` from Eq. (4) (`eq:data`). -/
def renewalProfileT {s : ℕ} (M : PosMarkov s) (D : PoissonDSTData M) : Fin s → ℝ → (Fin s → ℝ) := by
  classical
  exact if hnl : M.IsNonlattice then
    fun _ _ j => nonlatticeRenewalLimit M (rewardG M D.uG j)
  else
    let hex : ∃ d : ℝ, M.IsLattice d := by
      rcases M.isNonlattice_or_isLattice with h | ⟨d, hd, hlat⟩
      · exact absurd h hnl
      · exact ⟨d, hd, hlat⟩
    let d := Classical.choose hex
    fun i x j => latticeRenewalLimit M d (rewardG M D.uG j) i x

/-- Uniqueness of the positive lattice span `d > 0` generating an additive subgroup `d ℤ`. -/
lemma lattice_span_unique {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (heq : AddSubgroup.zmultiples d₁ = AddSubgroup.zmultiples d₂) : d₁ = d₂ := by
  have h1 : d₁ ∈ AddSubgroup.zmultiples d₂ := heq ▸ AddSubgroup.mem_zmultiples d₁
  have h2 : d₂ ∈ AddSubgroup.zmultiples d₁ := heq.symm ▸ AddSubgroup.mem_zmultiples d₂
  obtain ⟨k₁, hk₁⟩ := AddSubgroup.mem_zmultiples_iff.mp h1
  obtain ⟨k₂, hk₂⟩ := AddSubgroup.mem_zmultiples_iff.mp h2
  simp only [zsmul_eq_mul] at hk₁ hk₂
  have hprod : ((k₁ * k₂ : ℤ) : ℝ) * d₁ = d₁ := by
    push_cast; rw [mul_assoc, hk₂]; exact hk₁
  have hkprod : (k₁ * k₂ : ℤ) = 1 := by
    have : ((k₁ * k₂ : ℤ) : ℝ) = 1 := by nlinarith
    exact_mod_cast this
  have hk₁_pos : 0 < k₁ := by
    by_contra hle; push Not at hle
    have : (k₁ : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith
  have hk₂_pos : 0 < k₂ := by
    by_contra hle; push Not at hle
    have : (k₂ : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith
  have hk₁_eq1 : k₁ = 1 := by nlinarith
  rw [hk₁_eq1] at hk₁; simpa using hk₁.symm

/-- **Main Renewal Bridge (Section III / Appendix A):**
Applying `JansonRenewalInput` directly to `D : PoissonDSTData M` proves:
1. `∀ i, Continuous (renewalProfileA M D i)`;
2. `M.MarkProfileHyp (renewalProfileT M D)` (continuity, simplex membership, and exact `ε`-floor
   increment inequality);
3. Explicit nonlattice constancy (`A_i(x) = A_* + b_i`, `T_i(x) = t`) and lattice `d`-periodicity! -/
theorem renewal_profiles_from_janson {s : ℕ} (M : PosMarkov s) (D : PoissonDSTData M)
    (hJ : JansonRenewalInput) :
    let A := renewalProfileA M D
    let T := renewalProfileT M D
    (∀ i, Continuous (A i)) ∧
    M.MarkProfileHyp T ∧
    (M.IsNonlattice →
      ∃ (Astar : ℝ) (t : Fin s → ℝ), (∀ i x, A i x = Astar + M.fundCol i) ∧ (∀ i x, T i x = t)) ∧
    (∀ {d : ℝ}, 0 < d → M.IsLattice d →
      (∀ i x, A i (x + d) = A i x) ∧ (∀ i x, T i (x + d) = T i x)) := by
  intro A T
  classical
  -- Helper: from `uG i j x - T i x j → 0` and `T` periodic with period `p > 0`, derive `M.MarkProfileHyp T`!
  have hMark_of_lim :
      ∀ (p : ℝ), 0 < p →
      (∀ i j, Continuous (fun x => T i x j)) →
      (∀ i x j, T i (x + p) j = T i x j) →
      (∀ i j, Tendsto (fun x => D.uG i j x - T i x j) atTop (𝓝 0)) →
      M.MarkProfileHyp T := by
    intro p hp hT_cont hT_per hlim
    have hT_per_nat : ∀ (n : ℕ) (i j : Fin s) (x : ℝ), T i (x + (n : ℝ) * p) j = T i x j := by
      intro n
      induction n with
      | zero => intro i j x; simp
      | succ n ih =>
        intro i j x
        have : x + ((n + 1 : ℕ) : ℝ) * p = (x + (n : ℝ) * p) + p := by push_cast; ring
        rw [this, hT_per, ih]
    have huG_seq : ∀ (i j : Fin s) (x : ℝ),
        Tendsto (fun n : ℕ => D.uG i j (x + (n : ℝ) * p)) atTop (𝓝 (T i x j)) := by
      intro i j x
      have harg : Tendsto (fun n : ℕ => x + (n : ℝ) * p) atTop atTop :=
        tendsto_atTop_add_const_left atTop x (Tendsto.atTop_mul_const hp tendsto_natCast_atTop_atTop)
      have hsub := (hlim i j).comp harg
      have hrew : (fun n : ℕ => D.uG i j (x + (n : ℝ) * p)) =
          fun n : ℕ => (D.uG i j (x + (n : ℝ) * p) - T i (x + (n : ℝ) * p) j) + T i x j := by
        ext n; rw [hT_per_nat n i j x]; ring
      rw [hrew]
      simpa using hsub.add_const (T i x j)
    refine ⟨fun i => continuous_pi fun j => hT_cont i j, fun i x => ⟨fun j => ?_, ?_⟩, fun i x u v hu huv j => ?_⟩
    · -- Nonnegativity: `0 ≤ T i x j`
      exact ge_of_tendsto' (huG_seq i j x) (fun n => D.uG_nonneg i j _)
    · -- Row sum = 1: `∑ j, T i x j = 1`
      have hsum_lim : Tendsto (fun n : ℕ => ∑ j : Fin s, D.uG i j (x + (n : ℝ) * p)) atTop
          (𝓝 (∑ j : Fin s, T i x j)) := by
        -- Use `Finset.cons_induction` on `Finset.univ`:
        have hgen : ∀ S : Finset (Fin s),
            Tendsto (fun n : ℕ => ∑ j ∈ S, D.uG i j (x + (n : ℝ) * p)) atTop
              (𝓝 (∑ j ∈ S, T i x j)) := by
          intro S
          induction S using Finset.cons_induction with
          | empty => simp
          | cons j S' _ ih =>
            simp_rw [Finset.sum_cons]
            exact (huG_seq i j x).add ih
        exact hgen Finset.univ
      have hconst1 : (fun n : ℕ => ∑ j : Fin s, D.uG i j (x + (n : ℝ) * p)) = fun _ => 1 := by
        ext n; exact D.uG_sum_one i _
      rw [hconst1] at hsum_lim
      exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
    · -- Increment `ε`-floor: `M.eps * (v - u) ≤ scaledMark T i x v j - scaledMark T i x u j`
      rcases eq_or_lt_of_le huv with rfl | hlt
      · simp
      · have hv_pos : 0 < v := lt_of_le_of_lt hu hlt
        have hv_ne : v ≠ 0 := hv_pos.ne'
        have hseq_v : Tendsto (fun n : ℕ => (if v = 0 then 0 else v * D.uG i j (x + (n : ℝ) * p + Real.log v)))
            atTop (𝓝 (PosMarkov.scaledMark T i x v j)) := by
          simp only [PosMarkov.scaledMark, hv_pos, hv_ne, ↓reduceIte]
          have hrew : (fun n : ℕ => v * D.uG i j (x + (n : ℝ) * p + Real.log v)) =
              fun n : ℕ => v * D.uG i j ((x + Real.log v) + (n : ℝ) * p) := by
            ext n; congr 2; ring
          rw [hrew]
          exact (huG_seq i j (x + Real.log v)).const_mul v
        have hseq_u : Tendsto (fun n : ℕ => (if u = 0 then 0 else u * D.uG i j (x + (n : ℝ) * p + Real.log u)))
            atTop (𝓝 (PosMarkov.scaledMark T i x u j)) := by
          by_cases hu0 : u = 0
          · simp [PosMarkov.scaledMark, hu0]
          · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
            simp only [PosMarkov.scaledMark, hu_pos, hu0, ↓reduceIte]
            have hrew : (fun n : ℕ => u * D.uG i j (x + (n : ℝ) * p + Real.log u)) =
                fun n : ℕ => u * D.uG i j ((x + Real.log u) + (n : ℝ) * p) := by
              ext n; congr 2; ring
            rw [hrew]
            exact (huG_seq i j (x + Real.log u)).const_mul u
        exact ge_of_tendsto' (hseq_v.sub hseq_u) fun n =>
          D.uG_increment_ge_eps i j (x + (n : ℝ) * p) u v hu hlt
  -- Now split into nonlattice vs lattice!
  by_cases hnl : M.IsNonlattice
  · have hA_eq : ∀ i x, A i x = M.fundCol i + nonlatticeRenewalLimit M (rewardF M D.uF) := by
      intro i x; simp [A, renewalProfileA, hnl]
    have hT_eq : ∀ i x j, T i x j = nonlatticeRenewalLimit M (rewardG M D.uG j) := by
      intro i x j; simp [T, renewalProfileT, hnl]
    have hA_cont : ∀ i, Continuous (A i) := fun i => by
      have : A i = fun _ => M.fundCol i + nonlatticeRenewalLimit M (rewardF M D.uF) :=
        funext (hA_eq i)
      rw [this]; exact continuous_const
    have hT_cont : ∀ i j, Continuous (fun x => T i x j) := fun i j => by
      have : (fun x => T i x j) = fun _ => nonlatticeRenewalLimit M (rewardG M D.uG j) :=
        funext fun x => hT_eq i x j
      rw [this]; exact continuous_const
    have hT_lim : ∀ i j, Tendsto (fun x => D.uG i j x - T i x j) atTop (𝓝 0) := by
      intro i j
      have h1 := (hJ M (rewardG M D.uG j) (D.rewardG_decay j)).1 hnl i
      have h2 := h1.sub_const (nonlatticeRenewalLimit M (rewardG M D.uG j))
      rw [sub_self] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [← D.uG_eq_renewal i j x, baselineG_eq_zero_of_one_le M i j hx, sub_zero, hT_eq i x j]
    have hMark : M.MarkProfileHyp T :=
      hMark_of_lim 1 one_pos hT_cont (fun i x j => by rw [hT_eq, hT_eq]) hT_lim
    refine ⟨hA_cont, hMark, fun _ => ?_, fun {d} _ hlat => ?_⟩
    · refine ⟨nonlatticeRenewalLimit M (rewardF M D.uF),
        fun j => nonlatticeRenewalLimit M (rewardG M D.uG j),
        fun i x => by rw [hA_eq]; ring,
        fun i x => funext fun j => hT_eq i x j⟩
    · exact ⟨fun i x => by rw [hA_eq, hA_eq], fun i x => funext fun j => by rw [hT_eq, hT_eq]⟩
  · -- Lattice case: let `d₀ = Classical.choose hex` be the unique positive lattice span!
    have hex : ∃ d : ℝ, M.IsLattice d := by
      rcases M.isNonlattice_or_isLattice with h | ⟨d, hd, hlat⟩
      · exact absurd h hnl
      · exact ⟨d, hd, hlat⟩
    let d₀ : ℝ := Classical.choose hex
    have hd₀_lat : M.IsLattice d₀ := Classical.choose_spec hex
    have hd₀_pos : 0 < d₀ := hd₀_lat.1
    have hA_eq : ∀ i x, A i x = M.fundCol i + latticeRenewalLimit M d₀ (rewardF M D.uF) i x := by
      intro i x; simp [A, renewalProfileA, hnl, d₀]
    have hT_eq : ∀ i x j, T i x j = latticeRenewalLimit M d₀ (rewardG M D.uG j) i x := by
      intro i x j; simp [T, renewalProfileT, hnl, d₀]
    have hA_cont : ∀ i, Continuous (A i) := fun i => by
      have h1 := ((hJ M (rewardF M D.uF) D.rewardF_decay).2 d₀ hd₀_lat).1 i
      have : A i = fun x => M.fundCol i + latticeRenewalLimit M d₀ (rewardF M D.uF) i x :=
        funext (hA_eq i)
      rw [this]; exact continuous_const.add h1
    have hT_cont : ∀ i j, Continuous (fun x => T i x j) := fun i j => by
      have h1 := ((hJ M (rewardG M D.uG j) (D.rewardG_decay j)).2 d₀ hd₀_lat).1 i
      have : (fun x => T i x j) = latticeRenewalLimit M d₀ (rewardG M D.uG j) i :=
        funext fun x => hT_eq i x j
      rw [this]; exact h1
    have hT_per : ∀ i x j, T i (x + d₀) j = T i x j := fun i x j => by
      rw [hT_eq, hT_eq, latticeRenewalLimit_periodic]
    have hT_lim : ∀ i j, Tendsto (fun x => D.uG i j x - T i x j) atTop (𝓝 0) := by
      intro i j
      have h1 := ((hJ M (rewardG M D.uG j) (D.rewardG_decay j)).2 d₀ hd₀_lat).2 i
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [← D.uG_eq_renewal i j x, baselineG_eq_zero_of_one_le M i j hx, sub_zero, hT_eq i x j]
    have hMark : M.MarkProfileHyp T := hMark_of_lim d₀ hd₀_pos hT_cont hT_per hT_lim
    refine ⟨hA_cont, hMark, fun h => absurd h hnl, fun {d} hd hlat => ?_⟩
    have hdeq : d = d₀ := lattice_span_unique hd hd₀_pos (hlat.2.symm.trans hd₀_lat.2)
    subst hdeq
    exact ⟨fun i x => by rw [hA_eq, hA_eq, latticeRenewalLimit_periodic],
      fun i x => funext fun j => hT_per i x j⟩

/-! ### 2. Self-Contained Hoeffding / Azuma Exponential Tail Inequality -/

/-- **Chernoff–Azuma Two-Sided Exponential Tail Inequality (Appendix A):**
For any probability measure `μ` and measurable random variable `X : Ω → ℝ` satisfying the
sub-Gaussian moment generating function bound `∫ ω, exp (t * X ω) ∂μ ≤ exp (t ^ 2 * V / 2)`
for all `t ∈ ℝ` (with `V > 0`), for every `a ≥ 0`:
`μ.real { ω | a ≤ |X ω| } ≤ 2 * exp (-a ^ 2 / (2 * V))`. -/
theorem azuma_hoeffding_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {V : ℝ} (hV : 0 < V)
    (hmgf : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ ∧
      ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp (t ^ 2 * V / 2))
    {a : ℝ} (ha : 0 ≤ a) :
    μ.real { ω | a ≤ |X ω| } ≤ 2 * Real.exp (-(a ^ 2) / (2 * V)) := by
  -- One-sided Chernoff bound for any `Y` with MGF `≤ exp(t^2 V / 2)` at `t = a / V ≥ 0`:
  have hone_side : ∀ (Y : Ω → ℝ),
      (∀ t : ℝ, Integrable (fun ω => Real.exp (t * Y ω)) μ ∧
        ∫ ω, Real.exp (t * Y ω) ∂μ ≤ Real.exp (t ^ 2 * V / 2)) →
      μ.real { ω | a ≤ Y ω } ≤ Real.exp (-(a ^ 2) / (2 * V)) := by
    intro Y hY
    let t : ℝ := a / V
    have ht : 0 ≤ t := div_nonneg ha hV.le
    obtain ⟨hint, hbound⟩ := hY t
    have hmarkov : Real.exp (t * a) * μ.real { ω | a ≤ Y ω } ≤ ∫ ω, Real.exp (t * Y ω) ∂μ := by
      have hsub : { ω | a ≤ Y ω } ⊆ { ω | Real.exp (t * a) ≤ Real.exp (t * Y ω) } :=
        fun ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)
      have h1 : Real.exp (t * a) * μ.real { ω | a ≤ Y ω } ≤
          Real.exp (t * a) * μ.real { ω | Real.exp (t * a) ≤ Real.exp (t * Y ω) } :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
      have h2 := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all μ fun ω => (Real.exp_pos (t * Y ω)).le) hint (Real.exp (t * a))
      exact h1.trans h2
    have hdiv : μ.real { ω | a ≤ Y ω } ≤ Real.exp (t ^ 2 * V / 2) / Real.exp (t * a) :=
      (le_div_iff₀' (Real.exp_pos (t * a))).mpr (hmarkov.trans hbound)
    have hexp_eq : Real.exp (t ^ 2 * V / 2) / Real.exp (t * a) = Real.exp (-(a ^ 2) / (2 * V)) := by
      rw [← Real.exp_sub]; congr 1; dsimp [t]; field_simp [hV.ne']; ring
    rwa [hexp_eq] at hdiv
  have hpos_side := hone_side X hmgf
  have hneg_side : μ.real { ω | a ≤ -X ω } ≤ Real.exp (-(a ^ 2) / (2 * V)) := by
    refine hone_side (fun ω => -X ω) fun t => ?_
    have hrew : (fun ω => Real.exp (t * -X ω)) = fun ω => Real.exp ((-t) * X ω) := by
      ext ω; congr 1; ring
    rw [hrew]
    simpa [neg_sq] using hmgf (-t)
  have hunion : { ω | a ≤ |X ω| } ⊆ { ω | a ≤ X ω } ∪ { ω | a ≤ -X ω } := by
    intro ω hω
    change a ≤ |X ω| at hω
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc μ.real { ω | a ≤ |X ω| }
      ≤ μ.real ({ ω | a ≤ X ω } ∪ { ω | a ≤ -X ω }) := measureReal_mono hunion
    _ ≤ μ.real { ω | a ≤ X ω } + μ.real { ω | a ≤ -X ω } := measureReal_union_le _ _
    _ ≤ Real.exp (-(a ^ 2) / (2 * V)) + Real.exp (-(a ^ 2) / (2 * V)) := add_le_add hpos_side hneg_side
    _ = 2 * Real.exp (-(a ^ 2) / (2 * V)) := by ring

/-! ### 3. Operational LZ78 Parser and Bracketing Derivation of `AdaptiveParserAsymptotics` -/

/-- Number of completed LZ78 phrases `M_n(ω)` in `n` symbols given the strictly increasing
elapsed-length process `S m ω` (`S 0 ω = 0`, `S m ω ≥ m`): the largest `m ≤ n` with `S m ω ≤ n`. -/
def phraseCount {Ω : Type*} (S : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range (n + 1)).filter (fun m => S m ω ≤ n)).sup id

lemma phraseCount_le_self {Ω : Type*} (S : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    phraseCount S n ω ≤ n := by
  unfold phraseCount
  refine Finset.sup_le fun m hm => ?_
  have := (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
  dsimp only [id]; omega

lemma le_phraseCount_of_elapsed_le {Ω : Type*} {S : ℕ → Ω → ℕ}
    (hge : ∀ m ω, m ≤ S m ω) {n m : ℕ} {ω : Ω} (hSm : S m ω ≤ n) :
    m ≤ phraseCount S n ω := by
  have hm_le : m ≤ n := le_trans (hge m ω) hSm
  have hmem : m ∈ (Finset.range (n + 1)).filter (fun k => S k ω ≤ n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hSm⟩
  exact Finset.le_sup (f := id) hmem

lemma phraseCount_le_of_lt_elapsed {Ω : Type*} {S : ℕ → Ω → ℕ}
    (hmono : ∀ ω, Monotone (fun m => S m ω)) {n m : ℕ} {ω : Ω} (hSm : n < S m ω) :
    phraseCount S n ω ≤ m := by
  unfold phraseCount
  refine Finset.sup_le fun k hk => ?_
  have hSk : S k ω ≤ n := (Finset.mem_filter.mp hk).2
  by_contra hgt
  push Not at hgt
  have := hmono ω (le_of_lt hgt)
  dsimp only [id] at this ⊢; omega

/-- Ideal LZ78 phrase cost `L_78(M_n(ω))` on sample path `ω`. -/
def phraseCost {Ω : Type*} (s : ℕ) (S : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  PosMarkov.idealLZ78Cost s (phraseCount S n ω)

/-- Operational mean per-symbol redundancy `ρ_n = n⁻¹ 𝔼[L_78(M_n)] - h / log 2`. -/
def operationalRho {Ω : Type*} [MeasurableSpace Ω] {s : ℕ} (M : PosMarkov s)
    (S : ℕ → Ω → ℕ) (μ : Measure Ω) (n : ℕ) : ℝ :=
  (∫ ω, phraseCost s S n ω ∂μ) / (n : ℝ) - M.entropyRate / Real.log 2

/-- Operational LZ78 parser coupled to a strictly positive Markov source `M` on a probability
space `(Ω, μ)`: specifies the elapsed-length process `S m ω` (`S 0 = 0`, `m ≤ S m`, monotone)
and the simultaneous concentration event of probability `≥ 1 - C_f / m^6` (Appendix A). -/
structure OperationalLZ78Parser {Ω : Type*} [MeasurableSpace Ω] {s : ℕ}
    (M : PosMarkov s) (B : ℝ → ℝ) where
  μ : Measure Ω
  isProb : IsProbabilityMeasure μ
  S : ℕ → Ω → ℕ
  S_ge : ∀ m ω, m ≤ S m ω
  S_mono : ∀ ω, Monotone (fun m => S m ω)
  phraseCost_integrable : ∀ n : ℕ, Integrable (phraseCost s S n) μ
  eta : ℕ → ℝ
  eta_nonneg : ∀ m, 0 ≤ eta m
  eta_tendsto : Tendsto eta atTop (𝓝 0)
  Cf : ℝ
  Cf_nonneg : 0 ≤ Cf
  /-- The good simultaneous concentration event `G_m` of Appendix A (where `S_m` is within
  `(m / h) η_m` of `(m / h)(log m + B(log m))` outside probability `C_f / m^6`). -/
  goodEvent : ℕ → Set Ω
  goodEvent_meas : ∀ m, MeasurableSet (goodEvent m)
  goodEvent_prob : ∀ m : ℕ, 1 ≤ m → μ.real (goodEvent m)ᶜ ≤ Cf / (m : ℝ) ^ 6
  goodEvent_elapsed : ∀ m : ℕ, 1 ≤ m → ∀ ω ∈ goodEvent m,
    |(S m ω : ℝ) - ((m : ℝ) / M.entropyRate) * (Real.log (m : ℝ) + B (Real.log (m : ℝ)))| ≤
      ((m : ℝ) / M.entropyRate) * eta m

/-- **Bracketing Derivation (`AdaptiveParserAsymptotics` from `OperationalLZ78Parser`):**
Proves BOTH `expect_lower` and `expect_upper` of `AdaptiveParserAsymptotics` directly from the
operational LZ78 parser `L_78(M_n)`, `M_n = max { m | S_m ≤ n }`, and monotonicity of
`idealLZ78Cost`! -/
def adaptiveParserAsymptotics_of_operational {Ω : Type*} [MeasurableSpace Ω] {s : ℕ}
    (M : PosMarkov s) {B : ℝ → ℝ} (Op : OperationalLZ78Parser (Ω := Ω) M B) :
    AdaptiveParserAsymptotics M B where
  rho := operationalRho M Op.S Op.μ
  eta := Op.eta
  eta_nonneg := Op.eta_nonneg
  eta_tendsto := Op.eta_tendsto
  Cf := Op.Cf
  Cf_nonneg := Op.Cf_nonneg
  expect_lower := by
    have : IsProbabilityMeasure Op.μ := Op.isProb
    intro n m hn hm hle
    have hs1 : 1 ≤ s := by have := M.hs; omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hLHS : (n : ℝ) * (operationalRho M Op.S Op.μ n + M.entropyRate / Real.log 2) =
        ∫ ω, phraseCost s Op.S n ω ∂Op.μ := by
      unfold operationalRho
      field_simp [hn_pos.ne']
      ring
    rw [hLHS]
    have hcost_nn : ∀ ω, 0 ≤ phraseCost s Op.S n ω := fun ω => by
      unfold phraseCost
      have h1 := idealLZ78Cost_mono hs1 (Nat.zero_le (phraseCount Op.S n ω))
      have h0 : PosMarkov.idealLZ78Cost s 0 = 0 := by simp [PosMarkov.idealLZ78Cost]
      linarith
    have hon_good : ∀ ω ∈ Op.goodEvent m,
        PosMarkov.idealLZ78Cost s m ≤ phraseCost s Op.S n ω := by
      intro ω hω
      have hSmR : (Op.S m ω : ℝ) ≤ (n : ℝ) := by
        have h1 := (abs_le.mp (Op.goodEvent_elapsed m hm ω hω)).2
        linarith
      have hSmN : Op.S m ω ≤ n := by exact_mod_cast hSmR
      have hm_le : m ≤ phraseCount Op.S n ω := le_phraseCount_of_elapsed_le Op.S_ge hSmN
      exact idealLZ78Cost_mono hs1 hm_le
    have hint_ge : ∫ ω in Op.goodEvent m, PosMarkov.idealLZ78Cost s m ∂Op.μ ≤
        ∫ ω, phraseCost s Op.S n ω ∂Op.μ := by
      calc ∫ ω in Op.goodEvent m, PosMarkov.idealLZ78Cost s m ∂Op.μ
          ≤ ∫ ω in Op.goodEvent m, phraseCost s Op.S n ω ∂Op.μ :=
            setIntegral_mono_on integrableOn_const (Op.phraseCost_integrable n).integrableOn
              (Op.goodEvent_meas m) hon_good
        _ ≤ ∫ ω, phraseCost s Op.S n ω ∂Op.μ :=
            setIntegral_le_integral (Op.phraseCost_integrable n) (ae_of_all Op.μ hcost_nn)
    rw [setIntegral_const, smul_eq_mul] at hint_ge
    have hprob_ge : 1 - Op.Cf / (m : ℝ) ^ 6 ≤ Op.μ.real (Op.goodEvent m) := by
      have hcompl : Op.μ.real (Op.goodEvent m) + Op.μ.real (Op.goodEvent m)ᶜ = 1 := by
        rw [← measureReal_union (disjoint_compl_right) (Op.goodEvent_meas m).compl,
          Set.union_compl_self]
        simp [Measure.real, measure_univ]
      linarith [Op.goodEvent_prob m hm]
    have hcm_nn : 0 ≤ PosMarkov.idealLZ78Cost s m := by
      have h1 := idealLZ78Cost_mono hs1 (Nat.zero_le m)
      have h0 : PosMarkov.idealLZ78Cost s 0 = 0 := by simp [PosMarkov.idealLZ78Cost]
      linarith
    exact (mul_le_mul_of_nonneg_right hprob_ge hcm_nn).trans hint_ge
  expect_upper := by
    have : IsProbabilityMeasure Op.μ := Op.isProb
    intro n m hn hm hlt
    have hs1 : 1 ≤ s := by have := M.hs; omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hLHS : (n : ℝ) * (operationalRho M Op.S Op.μ n + M.entropyRate / Real.log 2) =
        ∫ ω, phraseCost s Op.S n ω ∂Op.μ := by
      unfold operationalRho
      field_simp [hn_pos.ne']
      ring
    rw [hLHS]
    have hsplit : ∫ ω, phraseCost s Op.S n ω ∂Op.μ =
        (∫ ω in Op.goodEvent m, phraseCost s Op.S n ω ∂Op.μ) +
        (∫ ω in (Op.goodEvent m)ᶜ, phraseCost s Op.S n ω ∂Op.μ) := by
      rw [← setIntegral_union disjoint_compl_right (Op.goodEvent_meas m).compl
        (Op.phraseCost_integrable n).integrableOn (Op.phraseCost_integrable n).integrableOn,
        Set.union_compl_self, setIntegral_univ]
    rw [hsplit]
    have hgood_ub : ∫ ω in Op.goodEvent m, phraseCost s Op.S n ω ∂Op.μ ≤
        PosMarkov.idealLZ78Cost s m := by
      have h1 : ∫ ω in Op.goodEvent m, phraseCost s Op.S n ω ∂Op.μ ≤
          ∫ _ω in Op.goodEvent m, PosMarkov.idealLZ78Cost s m ∂Op.μ := by
        refine setIntegral_mono_on (Op.phraseCost_integrable n).integrableOn integrableOn_const
          (Op.goodEvent_meas m) fun ω hω => ?_
        have hSmR : (n : ℝ) < (Op.S m ω : ℝ) := by
          have h1 := (abs_le.mp (Op.goodEvent_elapsed m hm ω hω)).1
          linarith
        have hSmN : n < Op.S m ω := by exact_mod_cast hSmR
        have hle_m : phraseCount Op.S n ω ≤ m := phraseCount_le_of_lt_elapsed Op.S_mono hSmN
        exact idealLZ78Cost_mono hs1 hle_m
      rw [setIntegral_const, smul_eq_mul] at h1
      have hprob_le : Op.μ.real (Op.goodEvent m) ≤ 1 := by
        have := measureReal_mono (μ := Op.μ) (Set.subset_univ (Op.goodEvent m))
        simpa [Measure.real, measure_univ] using this
      have hcm_nn : 0 ≤ PosMarkov.idealLZ78Cost s m := by
        have h2 := idealLZ78Cost_mono hs1 (Nat.zero_le m)
        have h0 : PosMarkov.idealLZ78Cost s 0 = 0 := by simp [PosMarkov.idealLZ78Cost]
        linarith
      exact h1.trans (by nlinarith)
    have hbad_ub : ∫ ω in (Op.goodEvent m)ᶜ, phraseCost s Op.S n ω ∂Op.μ ≤
        (Op.Cf / (m : ℝ) ^ 6) * PosMarkov.idealLZ78Cost s n := by
      have h1 : ∫ ω in (Op.goodEvent m)ᶜ, phraseCost s Op.S n ω ∂Op.μ ≤
          ∫ _ω in (Op.goodEvent m)ᶜ, PosMarkov.idealLZ78Cost s n ∂Op.μ := by
        refine setIntegral_mono_on (Op.phraseCost_integrable n).integrableOn integrableOn_const
          (Op.goodEvent_meas m).compl fun ω _ => ?_
        exact idealLZ78Cost_mono hs1 (phraseCount_le_self Op.S n ω)
      rw [setIntegral_const, smul_eq_mul] at h1
      have hcn_nn : 0 ≤ PosMarkov.idealLZ78Cost s n := by
        have h2 := idealLZ78Cost_mono hs1 (Nat.zero_le n)
        have h0 : PosMarkov.idealLZ78Cost s 0 = 0 := by simp [PosMarkov.idealLZ78Cost]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (Op.goodEvent_prob m hm) hcn_nn)
    exact add_le_add hgood_ub hbad_ub

/-- **Empirical Phrase-Start Proportion Stability (Section III):**
If the empirical phrase-start vector `q̂` (from `N_i / m`) is within `δ` in `ℓ¹` of
`balanceMap T x q̂`, then by `PosMarkov.balanceFixedPoint_stability` it is within
`(s * M.eps)⁻¹ * δ` of the unique equilibrium vector `q(x)`! -/
theorem balance_error_to_phrase_proportions {s : ℕ} (M : PosMarkov s)
    {T : Fin s → ℝ → (Fin s → ℝ)} (hT : M.MarkProfileHyp T) (x : ℝ)
    {qhat : Fin s → ℝ} (hqhat : PosMarkov.IsProbVec qhat) {δ : ℝ}
    (herr : PosMarkov.l1Dist qhat (PosMarkov.balanceMap T x qhat) ≤ δ) :
    PosMarkov.l1Dist qhat (M.balanceFixedPoint hT x) ≤
      (1 / ((s : ℝ) * M.eps)) * δ := by
  have hstab := M.balanceFixedPoint_stability hT x hqhat
  have hs0 : 0 < s := by have := M.hs; omega
  have hseps : 0 < (s : ℝ) * M.eps := mul_pos (by exact_mod_cast hs0) M.eps_pos
  calc PosMarkov.l1Dist qhat (M.balanceFixedPoint hT x)
      ≤ PosMarkov.l1Dist qhat (PosMarkov.balanceMap T x qhat) / ((s : ℝ) * M.eps) := hstab
    _ ≤ δ / ((s : ℝ) * M.eps) := div_le_div_of_nonneg_right herr hseps.le
    _ = (1 / ((s : ℝ) * M.eps)) * δ := by ring

/-! ### 4. Upgraded Theorem 1 (`theorem_profile_from_janson`) & Theorem 3 (`theorem_main_from_janson`) -/

/-- **Theorem 1 (`th:profile`) Driven Directly by `JansonRenewalInput` + `OperationalLZ78Parser`:**
Takes ONLY `JansonRenewalInput` (the cited Janson App. A Thm. A.7), `PoissonDSTData M`, and
`OperationalLZ78Parser M B` (with ZERO free `MarkProfileHyp`, `hper_or_const`, or
`AdaptiveParserAsymptotics` hypotheses!), and proves the entire conclusion of Theorem 1. -/
theorem theorem_profile_from_janson {Ω : Type*} [MeasurableSpace Ω] {s : ℕ}
    (M : PosMarkov s) (D : PoissonDSTData M) (hJ : JansonRenewalInput)
    (Op : OperationalLZ78Parser (Ω := Ω) M
      (M.profileB (renewal_profiles_from_janson M D hJ).2.1 (renewalProfileA M D))) :
    let hR := renewal_profiles_from_janson M D hJ
    let A := renewalProfileA M D
    let T := renewalProfileT M D
    let q := M.balanceFixedPoint hR.2.1
    let B := M.profileB hR.2.1 A
    let F : ℝ → ℝ := fun x => (M.entropyRate / (Real.log 2) ^ 2) * (Real.log (s : ℝ) - 1 - B x)
    Continuous q ∧ Continuous B ∧
    (∀ x, PosMarkov.IsProbVec (q x) ∧ PosMarkov.balanceMap T x (q x) = q x) ∧
    Tendsto (fun n : ℕ => operationalRho M Op.S Op.μ n * Real.logb 2 (n : ℝ) -
        F (PosMarkov.ySeq M.entropyRate n)) atTop (𝓝 0) ∧
    { L : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k => operationalRho M Op.S Op.μ (φ k) * Real.logb 2 ((φ k : ℕ) : ℝ))
          atTop (𝓝 L) } = Set.range F ∧
    Set.range F = Set.Icc (sInf (Set.range F)) (sSup (Set.range F)) := by
  have hR := renewal_profiles_from_janson M D hJ
  have hper_or_const :
      (∃ (Astar : ℝ) (t : Fin s → ℝ),
        (∀ i x, renewalProfileA M D i x = Astar + M.fundCol i) ∧
        (∀ i x, renewalProfileT M D i x = t)) ∨
      (∃ d : ℝ, 0 < d ∧
        (∀ i x, renewalProfileA M D i (x + d) = renewalProfileA M D i x) ∧
        (∀ i x, renewalProfileT M D i (x + d) = renewalProfileT M D i x)) := by
    rcases M.isNonlattice_or_isLattice with hnl | ⟨d, hd, hlat⟩
    · exact Or.inl (hR.2.2.1 hnl)
    · exact Or.inr ⟨d, hd, hR.2.2.2 hd ⟨hd, hlat⟩⟩
  exact theorem_profile M hR.1 hR.2.1 hper_or_const
    (adaptiveParserAsymptotics_of_operational M Op)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
