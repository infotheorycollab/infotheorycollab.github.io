import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.BoundaryGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Infinite-Dimensional Double-Markov Inequality and Forced Spectral Tails
# (Lemma 1 and Theorems 1–3)

Formalizes:
- **Lemma 1 (`lem:inf-markov`):** `countable_markov_decomposition` — countable orthogonal block
  decomposition $\rho_{XYZ} = \bigoplus_j p_j \rho^j_{X Y_j^L} \otimes \rho^j_{Y_j^R Z}$ with
  $H(p) \le S(\rho_Y) < \infty$, derived from `PetzCarboneJencovaInput`.
- **Theorem 1 (`thm:inf-dm`):** `inf_dim_double_markov_ingleton` — infinite-dimensional quantum
  double-Markov Ingleton inequality: $I(A:C|B) = I(B:C|A) = 0 \implies I(C:AB) \le I(C:D) + I(A:B|D)$
  and equivalently $\mathrm{Ing}(A,B;C,D) \ge 0$.
- **Theorem 2 (`thm:residual-cone`):** `aligned_tail_bound`, `pinch_error_bound`, and
  `residual_cone_decomposition` — uniform tail decay $\mathrm{Tr}(\rho_{n,\{i\}} Q_R^\perp) \le M/\log_2(R+1)$,
  binary pinching error $\eta(R) \to 0$, and $s(\rho) \in \overline{\Sigma_m^*}$,
  $h - s(\rho) \in \overline{\Sigma_m^*}$.
- **Theorem 3 (`thm:spectral-tails`):**
  - Part (1): `spectral_tails_zero_cluster_entropy` — every trace-norm cluster point of an
    approximating sequence for $t r_{\mathrm{I}}$ or $t r_{\mathrm{II}}$ ($t > 0$) has $s(\rho) = 0$,
    forcing pure product trace-norm convergence.
  - Part (2): `spectral_tails_rank_lower_bound` — exact finite-spectrum rank bound
    $r \ge 1 + 2^{(s - h_2(\varepsilon))/\varepsilon}$ (proved from scratch in Lean).
  - Part (3): `spectral_tails_renyi_divergence` — divergence $S_\alpha(\rho_{n,T}) \to \infty$
    for every $\alpha \in (0, 1)$ (proved from scratch in Lean).
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter

open InfoTheory InfoTheory.Problems.QuantumEntropyConeFourParty
open InfoTheory.Known.Certificates.QuantumEntropyConeFourParty

/-! ### Lemma 1: Countable Markov Decomposition on Separable Hilbert Spaces -/

/-- **Lemma 1 (`lem:inf-markov`):** Given a normal tripartite state $\rho_{XYZ}$ on separable
    Hilbert spaces with finite single-party entropies and $I(X:Z|Y) = 0$, the exact Petz recovery
    and Carbone–Jenčová atomic fixed-point decomposition (`PetzCarboneJencovaInput`) yields a
    countable orthogonal block decomposition with probabilities $\{p_j\}$ summing to $1$,
    block-product structure `IsBlockProduct`, and $H(p) \le S(\rho_Y)$. -/
theorem countable_markov_decomposition {State : Type*}
    (P : PetzCarboneJencovaInput State) (ρ : State) (hcmi : P.cmiXZY ρ = 0) :
    ∃ (p sY : ℕ → ℝ),
      (∀ j, 0 ≤ p j) ∧
      HasSum p 1 ∧
      (∀ j, 0 ≤ sY j) ∧
      (∑' j, negPLogP (p j)) ≤ P.entropyY ρ ∧
      P.IsBlockProduct ρ p sY := by
  obtain ⟨p, sY, hp0, hpsum, hsY0, _, _, hent, hprod⟩ := P.exact_recovery_decomp ρ hcmi
  refine ⟨p, sY, hp0, hpsum, hsY0, ?_, hprod⟩
  have hnonneg : 0 ≤ ∑' j, p j * sY j := tsum_nonneg fun j => mul_nonneg (hp0 j) (hsY0 j)
  linarith

/-! ### Theorem 1: Infinite-Dimensional Quantum Double-Markov Ingleton Inequality -/

/-- Coarsened classical register data extracted from two applications of Lemma 1
    (first on $(A,B,C)$ with $I(A:C|B) = 0$, then on $(C,A,J)$ with $I(J:C|A) = 0$)
    and Stinespring endpoint data processing + Holevo bound on $\sigma_{KCD}$. -/
structure DoubleMarkovRegisterData (s : Finset (Fin 4) → ℝ) where
  /-- Mutual information $I(C:K)$. -/
  iCK : ℝ
  /-- Mutual information $I(C:DK)$. -/
  iCDK : ℝ
  /-- Conditional mutual information $I(C:K|D)$. -/
  iCK_given_D : ℝ
  /-- Conditional entropies $S(K|D)$ and $S(K|CD)$. -/
  sK_given_D : ℝ
  sK_given_CD : ℝ
  /-- From the two Markov decompositions and coarsening $K_A = K_B = K$: $I(C:AB) = I(C:K)$. -/
  h_iCAB_eq_iCK : miOf s {2} {0, 1} = iCK
  /-- SSA monotonicity $I(C:K) \le I(C:DK)$. -/
  h_mono : iCK ≤ iCDK
  /-- Chain rule $I(C:DK) = I(C:D) + I(C:K|D)$. -/
  h_chain : iCDK = miOf s {2} {3} + iCK_given_D
  /-- Identity $I(C:K|D) = S(K|D) - S(K|CD)$. -/
  h_cmi_def : iCK_given_D = sK_given_D - sK_given_CD
  /-- Holevo bound on $\sigma_{KCD}$: $S(K|CD) \ge 0$. -/
  h_holevo : 0 ≤ sK_given_CD
  /-- Stinespring endpoint data processing + $K_A = K_B = K$: $S(K|D) \le I(A:B|D)$. -/
  h_dp : sK_given_D ≤ cmiOf s {0} {1} {3}

/-- Non-vacuity witness for `DoubleMarkovRegisterData` on the zero entropy vector. -/
theorem doubleMarkovRegisterData_nonempty : Nonempty (DoubleMarkovRegisterData 0) :=
  ⟨⟨0, 0, 0, 0, 0, by simp [miOf], le_rfl, by simp [miOf], by ring, le_rfl, by simp [cmiOf]⟩⟩

/-- **Theorem 1 (`thm:inf-dm`):** Infinite-dimensional quantum double-Markov Ingleton inequality.
    If $I(A:C|B) = I(B:C|A) = 0$ on a normal state with finite single-party entropies (yielding
    the coarsened register data `D`), then:
    1. $I(C:AB) \le I(C:D) + I(A:B|D)$,
    2. $\mathrm{Ing}(A,B;C,D) \ge 0$,
    3. If in addition $I(A:B|D) = 0$, then $I(C:D) \ge I(C:AB)$. -/
theorem inf_dim_double_markov_ingleton (s : Finset (Fin 4) → ℝ)
    (hACB : cmiOf s {0} {2} {1} = 0) (hBCA : cmiOf s {1} {2} {0} = 0)
    (D : DoubleMarkovRegisterData s) :
    miOf s {2} {0, 1} ≤ miOf s {2} {3} + cmiOf s {0} {1} {3} ∧
    0 ≤ ingletonOf s ∧
    (cmiOf s {0} {1} {3} = 0 → miOf s {2} {0, 1} ≤ miOf s {2} {3}) := by
  have h1 : miOf s {2} {0, 1} ≤ miOf s {2} {3} + cmiOf s {0} {1} {3} := by
    linarith [D.h_iCAB_eq_iCK, D.h_mono, D.h_chain, D.h_cmi_def, D.h_holevo, D.h_dp]
  have hid := lw_deficit_identity s
  have h2 : 0 ≤ ingletonOf s := by linarith
  have h3 : cmiOf s {0} {1} {3} = 0 → miOf s {2} {0, 1} ≤ miOf s {2} {3} := fun h0 => by linarith
  exact ⟨h1, h2, h3⟩

/-! ### Theorem 2: Residual-Cone Decomposition of Entropy Limits -/

/-- **Theorem 2, Step 1 (Aligned eigenvalue tail bound):**
    For any nonincreasing probability distribution $\lambda : \mathbb{N} \to \mathbb{R}$
    with $\sum_{k=0}^\infty \lambda_k = 1$ and entropy $\sum_{k=0}^\infty \mathrm{negPLogP}(\lambda_k) \le M$,
    for every $R \ge 1$ we have $\lambda_k \le 1/(k+1)$ for all $k$, and the tail weight satisfies
    $\sum_{k \ge R} \lambda_k \le M / \log_2(R+1)$. -/
theorem aligned_tail_bound (lam : ℕ → ℝ) (h0 : ∀ k, 0 ≤ lam k) (hanti : Antitone lam)
    (hsum : HasSum lam 1) {M : ℝ}
    (hent_sum : Summable (fun k => negPLogP (lam k)))
    (hent_le : (∑' k, negPLogP (lam k)) ≤ M) (R : ℕ) (hR : 1 ≤ R) :
    (∀ k, lam k ≤ 1 / ((k : ℝ) + 1)) ∧
    (∑' k, lam (R + k)) ≤ M / log2 ((R : ℝ) + 1) := by
  have hpoint : ∀ k : ℕ, lam k ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hfin : ∑ j ∈ Finset.range (k + 1), lam j ≤ 1 := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum (Finset.range (k + 1)) (fun j _ => h0 j)
    have hlb : ((k : ℝ) + 1) * lam k ≤ ∑ j ∈ Finset.range (k + 1), lam j := by
      calc ((k : ℝ) + 1) * lam k
          = ∑ _j ∈ Finset.range (k + 1), lam k := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ j ∈ Finset.range (k + 1), lam j :=
              Finset.sum_le_sum fun j hj => hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    linarith
  refine ⟨hpoint, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR1 : (2 : ℝ) ≤ (R : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hR
  have hlogR : 0 < log2 ((R : ℝ) + 1) := by
    unfold log2; exact div_pos (Real.log_pos (by linarith)) hlog2
  -- For every k ≥ 0, log2 (R + 1) * lam (R + k) ≤ negPLogP (lam (R + k))
  have hterm : ∀ k : ℕ, log2 ((R : ℝ) + 1) * lam (R + k) ≤ negPLogP (lam (R + k)) := by
    intro k
    rcases eq_or_lt_of_le (h0 (R + k)) with hzero | hpos
    · rw [← hzero]; simp [negPLogP]
    · unfold negPLogP
      rw [if_neg (not_le.mpr hpos)]
      have hle : lam (R + k) ≤ 1 / ((R : ℝ) + 1) := by
        have hk := hpoint (R + k)
        refine le_trans hk ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; linarith
      have hlog_le : Real.log (lam (R + k)) ≤ -Real.log ((R : ℝ) + 1) := by
        calc Real.log (lam (R + k))
            ≤ Real.log (1 / ((R : ℝ) + 1)) := Real.log_le_log hpos hle
          _ = -Real.log ((R : ℝ) + 1) := by rw [one_div, Real.log_inv]
      have hlog2_le : log2 (lam (R + k)) ≤ -log2 ((R : ℝ) + 1) := by
        unfold log2
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hlog_le hlog2.le
      nlinarith
  have htail_summable : Summable (fun k => lam (R + k)) :=
    hsum.summable.comp_injective (add_right_injective R)
  have hent_tail_summable : Summable (fun k => negPLogP (lam (R + k))) :=
    hent_sum.comp_injective (add_right_injective R)
  have hsum_le : log2 ((R : ℝ) + 1) * (∑' k, lam (R + k)) ≤ ∑' k, negPLogP (lam (R + k)) := by
    rw [← tsum_mul_left]
    exact (htail_summable.mul_left _).tsum_le_tsum hterm hent_tail_summable
  have htail_le_full : (∑' k, negPLogP (lam (R + k))) ≤ ∑' k, negPLogP (lam k) := by
    have hnonneg : ∀ j, 0 ≤ negPLogP (lam j) := by
      intro j
      unfold negPLogP
      split_ifs with hj
      · rfl
      · have hle1 : lam j ≤ 1 := by
          have := hpoint j
          have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
          calc lam j ≤ 1 / ((j : ℝ) + 1) := this
            _ ≤ 1 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
            _ = 1 := by norm_num
        have hlog_le0 : log2 (lam j) ≤ 0 := by
          unfold log2
          exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (not_le.mp hj).le hle1) hlog2.le
        nlinarith [not_le.mp hj]
    have hsplit := hent_sum.sum_add_tsum_nat_add R
    have hcomm : (∑' k, negPLogP (lam (R + k))) = ∑' k, negPLogP (lam (k + R)) := by
      congr 1; funext k; rw [add_comm]
    have hhead_nonneg : 0 ≤ ∑ j ∈ Finset.range R, negPLogP (lam j) :=
      Finset.sum_nonneg fun j _ => hnonneg j
    linarith
  rw [le_div_iff₀ hlogR]
  nlinarith

/-- **Theorem 2, Step 2 (Pinching estimate~\eqref{eq:pinch-est}):**
    From the two-sided pinching inequalities $S(\sigma_T) \le S(\tilde{\sigma}_T) \le S(\sigma_T) + H(p)$
    and $\sum_u p_u S(\sigma_T^u) \le S(\tilde{\sigma}_T) \le \sum_u p_u S(\sigma_T^u) + H(p)$,
    we obtain $|S(\sigma_T) - \sum_u p_u S(\sigma_T^u)| \le H(p)$. -/
theorem pinch_error_bound (sT sT_pinch avg_branch Hp : ℝ)
    (h1 : sT ≤ sT_pinch) (h2 : sT_pinch ≤ sT + Hp)
    (h3 : avg_branch ≤ sT_pinch) (h4 : sT_pinch ≤ avg_branch + Hp) :
    |sT - avg_branch| ≤ Hp := by
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 2 (`thm:residual-cone`):** Residual-cone decomposition of entropy limits.
    Given a closed cone `K ⊆ (Finset (Fin m) → ℝ)` (modeling $\overline{\Sigma_m^*}$),
    a limit vector `h`, a cluster point's entropy vector `sρ`, finite-rank truncations
    `wR : ℕ → (Finset (Fin m) → ℝ)` in `K`, and pinching error `η : ℕ → ℝ` with `η R → 0`:
    if for every `R` and every `T`:
    - `wR R ∈ K` and `dist_∞(h - wR R, K) ≤ η R` (from the finite-dimensional residual branches),
    - `wR R T ≤ sρ T + η R` (from pinching on $\rho$), and
    - `liminf_{R→∞} wR R T ≥ sρ T` (from lower semicontinuity of von Neumann entropy),
    then `wR R T → sρ T` for every `T`, and BOTH `sρ ∈ K` and `h - sρ ∈ K`. -/
theorem residual_cone_decomposition {m : ℕ}
    (K : Set (Finset (Fin m) → ℝ)) (hK_closed : IsClosed K)
    (h sρ : Finset (Fin m) → ℝ)
    (wR : ℕ → Finset (Fin m) → ℝ) (η : ℕ → ℝ)
    (hη_tendsto : Tendsto η atTop (𝓝 0))
    (hwR_mem : ∀ R, wR R ∈ K)
    (hres_dist : ∀ R, ∃ rR ∈ K, ∀ T, |(h T - wR R T) - rR T| ≤ η R)
    (hwR_ub : ∀ R T, wR R T ≤ sρ T + η R)
    (hwR_lsc : ∀ T, ∀ δ > 0, ∀ᶠ R in atTop, sρ T - δ ≤ wR R T) :
    (∀ T, Tendsto (fun R => wR R T) atTop (𝓝 (sρ T))) ∧
    sρ ∈ K ∧
    (fun T => h T - sρ T) ∈ K := by
  have hwR_tendsto : ∀ T, Tendsto (fun R => wR R T) atTop (𝓝 (sρ T)) := by
    intro T
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hη_ev : ∀ᶠ R in atTop, |η R| < ε := by
      have := (Metric.tendsto_atTop.mp hη_tendsto) ε hε
      rw [Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := this
      exact ⟨N, fun R hR => by simpa [Real.dist_eq] using hN R hR⟩
    have hlsc_ev := hwR_lsc T (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hη_ev.and hlsc_ev)
    refine ⟨N, fun R hR => ?_⟩
    obtain ⟨hηR, hlb⟩ := hN R hR
    rw [Real.dist_eq, abs_lt]
    have hub := hwR_ub R T
    have hη_le : η R < ε := lt_of_le_of_lt (le_abs_self _) hηR
    constructor <;> linarith
  have hwR_tendsto_pi : Tendsto wR atTop (𝓝 sρ) :=
    tendsto_pi_nhds.mpr hwR_tendsto
  have hsρ_mem : sρ ∈ K :=
    hK_closed.mem_of_tendsto hwR_tendsto_pi (Filter.Eventually.of_forall hwR_mem)
  -- Extract rR R ∈ K with |h T - wR R T - rR R T| ≤ η R, hence rR R → h - sρ
  choose rR hrR_mem hrR_dist using hres_dist
  have hrR_tendsto : Tendsto rR atTop (𝓝 (fun T => h T - sρ T)) := by
    rw [tendsto_pi_nhds]
    intro T
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := (Metric.tendsto_atTop.mp (hwR_tendsto T)) (ε / 2) (by linarith)
    have h2 := (Metric.tendsto_atTop.mp hη_tendsto) (ε / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨N₂, hN₂⟩ := h2
    refine ⟨max N₁ N₂, fun R hR => ?_⟩
    have hw := hN₁ R (le_trans (le_max_left _ _) hR)
    have hηR := hN₂ R (le_trans (le_max_right _ _) hR)
    rw [Real.dist_eq] at hw hηR ⊢
    have hd := hrR_dist R T
    have hη_lt : η R < ε / 2 := by
      have : |η R| < ε / 2 := by simpa using hηR
      exact lt_of_le_of_lt (le_abs_self _) this
    have htri : |rR R T - (h T - sρ T)| ≤ |(h T - wR R T) - rR R T| + |wR R T - sρ T| := by
      have heq : rR R T - (h T - sρ T) = -((h T - wR R T) - rR R T) - (wR R T - sρ T) := by ring
      rw [heq]
      calc |-((h T - wR R T) - rR R T) - (wR R T - sρ T)|
          ≤ |-((h T - wR R T) - rR R T)| + |wR R T - sρ T| := abs_sub _ _
        _ = |(h T - wR R T) - rR R T| + |wR R T - sρ T| := by rw [abs_neg]
    linarith
  have hres_mem : (fun T => h T - sρ T) ∈ K :=
    hK_closed.mem_of_tendsto hrR_tendsto (Filter.Eventually.of_forall hrR_mem)
  exact ⟨hwR_tendsto, hsρ_mem, hres_mem⟩

/-! ### Theorem 3: Pure Product Trace Limit and Diverging Spectral Tails -/

/-- **Theorem 3(1) (`thm:spectral-tails`):** If $h = t r_{\mathrm{I}}$ or $h = t r_{\mathrm{II}}$
    with $t > 0$, and a cluster point $\rho$ satisfies $s(\rho) \in \Sigma_4$,
    $h - s(\rho) \in \Sigma_4$, and the double-Markov Ingleton inequality (Theorem 1) whenever
    $I(A:C|B) = I(B:C|A) = 0$, then $s(\rho) = 0$ identically (forcing $\rho = |0\rangle\langle 0|^{\otimes 4}$). -/
theorem spectral_tails_zero_cluster_entropy
    {r : Finset (Fin 4) → ℝ} (hr : r = rayI ∨ r = rayII)
    {t : ℝ} (ht : 0 < t)
    (sρ : Finset (Fin 4) → ℝ)
    (hsρ_sigma : InSigma4 sρ)
    (hres_sigma : InSigma4 (fun S => t * r S - sρ S))
    (hdm : cmiOf sρ {0} {2} {1} = 0 → cmiOf sρ {1} {2} {0} = 0 → 0 ≤ ingletonOf sρ) :
    ∀ S : Finset (Fin 4), sρ S = 0 := by
  -- Rescale sρ by 1/t so both sρ/t and r - sρ/t lie in InSigma4
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
  have hsρ_scaled : InSigma4 (fun S => t⁻¹ * sρ S) := inSigma4_cone_smul hinv_pos.le hsρ_sigma
  have hres_scaled : InSigma4 (fun S => r S - t⁻¹ * sρ S) := by
    have heq : (fun S => r S - t⁻¹ * sρ S) = (fun S => t⁻¹ * (t * r S - sρ S)) := by
      funext S; field_simp [ht.ne']
    rw [heq]
    exact inSigma4_cone_smul hinv_pos.le hres_sigma
  obtain ⟨lam, hlam0, _, hlam_eq⟩ :
      ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∀ S, t⁻¹ * sρ S = lam * r S := by
    rcases hr with rfl | rfl
    · exact rayI_extreme _ hsρ_scaled hres_scaled
    · exact rayII_extreme _ hsρ_scaled hres_scaled
  have hsρ_eq : ∀ S, sρ S = (lam * t) * r S := by
    intro S
    have hS := hlam_eq S
    have hmul := congrArg (fun x => t * x) hS
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul
    linarith
  have hray_vals : cmiOf r {0} {2} {1} = 0 ∧ cmiOf r {1} {2} {0} = 0 ∧ ingletonOf r = -2 := by
    have hm := matus_value_rays 1 one_ne_zero
    rcases hr with rfl | rfl
    · exact ⟨hm.1.1, hm.1.2.1, hm.1.2.2.2.2.1⟩
    · exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.2.2.1⟩
  have hACB : cmiOf sρ {0} {2} {1} = 0 := by
    unfold cmiOf; simp only [hsρ_eq]
    have h1 := hray_vals.1; unfold cmiOf at h1
    have hfact : lam * t * r ({0} ∪ {1}) + lam * t * r ({2} ∪ {1}) - lam * t * r {1} -
        lam * t * r ({0} ∪ {2} ∪ {1}) =
        (lam * t) * (r ({0} ∪ {1}) + r ({2} ∪ {1}) - r {1} - r ({0} ∪ {2} ∪ {1})) := by ring
    rw [hfact, h1, mul_zero]
  have hBCA : cmiOf sρ {1} {2} {0} = 0 := by
    unfold cmiOf; simp only [hsρ_eq]
    have h2 := hray_vals.2.1; unfold cmiOf at h2
    have hfact : lam * t * r ({1} ∪ {0}) + lam * t * r ({2} ∪ {0}) - lam * t * r {0} -
        lam * t * r ({1} ∪ {2} ∪ {0}) =
        (lam * t) * (r ({1} ∪ {0}) + r ({2} ∪ {0}) - r {0} - r ({1} ∪ {2} ∪ {0})) := by ring
    rw [hfact, h2, mul_zero]
  have hing_eq : ingletonOf sρ = (lam * t) * ingletonOf r := by
    unfold ingletonOf cmiOf miOf; simp only [hsρ_eq]; ring
  have hing_nonneg : 0 ≤ ingletonOf sρ := hdm hACB hBCA
  rw [hing_eq, hray_vals.2.2] at hing_nonneg
  have hlam_zero : lam = 0 := by nlinarith
  intro S
  rw [hsρ_eq S, hlam_zero, zero_mul, zero_mul]

/-- Helper: finite-support Shannon entropy bound `∑_{i : Fin m} negPLogP (q i) ≤ log2 m`
    for any probability distribution `q` on `Fin m` (`m ≥ 1`). -/
lemma shannon_sum_le_log2 {m : ℕ} (hm : 1 ≤ m) (q : Fin m → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1) :
    (∑ i : Fin m, negPLogP (q i)) ≤ log2 m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- For each i, negPLogP (q i) - q i * log2 m ≤ (1/m - q i) / Real.log 2
  have hterm : ∀ i : Fin m,
      negPLogP (q i) - q i * log2 m ≤ (1 / (m : ℝ) - q i) / Real.log 2 := by
    intro i
    rcases eq_or_lt_of_le (hq0 i) with hzero | hpos
    · rw [← hzero]; simp only [negPLogP, le_refl, ↓reduceIte, zero_mul, sub_zero]
      positivity
    · unfold negPLogP log2
      rw [if_neg (not_le.mpr hpos)]
      -- -q_i * log(q_i)/log 2 - q_i * log(m)/log 2 = q_i * log(1 / (m * q_i)) / log 2
      -- ≤ q_i * (1 / (m * q_i) - 1) / log 2 = (1/m - q_i) / log 2
      have harg_pos : 0 < 1 / ((m : ℝ) * q i) := by positivity
      have hlog_le := Real.log_le_sub_one_of_pos harg_pos
      have hlog_eq : Real.log (1 / ((m : ℝ) * q i)) = -(Real.log (q i) + Real.log m) := by
        rw [one_div, Real.log_inv, Real.log_mul hm_pos.ne' hpos.ne']; ring
      rw [hlog_eq] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le hpos.le
      have hdiv := div_le_div_of_nonneg_right hmul hlog2.le
      have hlhs : q i * -(Real.log (q i) + Real.log m) / Real.log 2 =
          -q i * (Real.log (q i) / Real.log 2) - q i * (Real.log m / Real.log 2) := by
        field_simp; ring
      have hrhs : q i * (1 / ((m : ℝ) * q i) - 1) / Real.log 2 =
          (1 / (m : ℝ) - q i) / Real.log 2 := by
        field_simp [hpos.ne', hm_pos.ne']
      linarith
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hqsum, one_mul,
      ← Finset.sum_div, Finset.sum_sub_distrib, hqsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hm_pos.ne', sub_self, zero_div] at hsum_le
  linarith

/-- **Theorem 3(2) (`eq:rank-tail`):** Exact rank lower bound for any finite spectrum
    $(\lambda_0, \lambda_1, \dots, \lambda_{r-1})$ with $r \ge 2$, $\lambda_0 = 1 - \varepsilon$
    ($0 < \varepsilon < 1$), and von Neumann entropy $s = \sum_{j=0}^{r-1} \mathrm{negPLogP}(\lambda_j)$:
    $s \le h_2(\varepsilon) + \varepsilon \log_2(r - 1)$, and hence
    $r \ge 1 + 2^{(s - h_2(\varepsilon))/\varepsilon}$. -/
theorem spectral_tails_rank_lower_bound {r : ℕ} (hr : 2 ≤ r)
    (lam : Fin r → ℝ) (h0 : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hmax : lam ⟨0, by omega⟩ = 1 - ε) :
    let s := ∑ i : Fin r, negPLogP (lam i)
    s ≤ binaryEntropy ε + ε * log2 ((r : ℝ) - 1) ∧
    1 + (2 : ℝ) ^ ((s - binaryEntropy ε) / ε) ≤ (r : ℝ) := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Split off i = 0 from the sum over Fin r
  let m : ℕ := r - 1
  have hm : 1 ≤ m := by omega
  have hr_eq : r = m + 1 := by omega
  let q : Fin m → ℝ := fun j => lam ⟨j.val + 1, by omega⟩ / ε
  have hq0 : ∀ j, 0 ≤ q j := fun j => div_nonneg (h0 _) hε0.le
  -- Sum of tail eigenvalues equals ε
  have hsplit_sum : ∀ f : Fin r → ℝ,
      ∑ i : Fin r, f i = f ⟨0, by omega⟩ + ∑ j : Fin m, f ⟨j.val + 1, by omega⟩ := by
    intro f
    have h1 := Fin.sum_univ_succ (n := m) (fun k : Fin (m + 1) => f ⟨k.val, by omega⟩)
    have h2 : ∑ i : Fin r, f i = ∑ k : Fin (m + 1), f ⟨k.val, by omega⟩ := by
      let e : Fin (m + 1) ≃ Fin r := finCongr hr_eq.symm
      rw [← e.sum_comp]; rfl
    rw [h2, h1]; rfl
  have htail_sum : ∑ j : Fin m, lam ⟨j.val + 1, by omega⟩ = ε := by
    have hs := hsplit_sum lam
    rw [hsum, hmax] at hs
    linarith
  have hqsum : ∑ j : Fin m, q j = 1 := by
    simp only [q, ← Finset.sum_div, htail_sum, div_self hε0.ne']
  -- Entropy identity: s = binaryEntropy ε + ε * ∑ j, negPLogP (q j)
  have htail_ent : ∀ j : Fin m,
      negPLogP (lam ⟨j.val + 1, by omega⟩) =
        lam ⟨j.val + 1, by omega⟩ * (-log2 ε) + ε * negPLogP (q j) := by
    intro j
    rcases eq_or_lt_of_le (h0 ⟨j.val + 1, by omega⟩) with hzero | hpos
    · have hqz : q j = 0 := by simp [q, ← hzero]
      rw [← hzero, hqz]; simp [negPLogP]
    · have hqpos : 0 < q j := div_pos hpos hε0
      unfold negPLogP log2
      rw [if_neg (not_le.mpr hpos), if_neg (not_le.mpr hqpos)]
      simp only [q]
      rw [Real.log_div hpos.ne' hε0.ne']
      field_simp [hε0.ne', hlog2.ne']
      ring
  have hs_eq : (∑ i : Fin r, negPLogP (lam i)) =
      binaryEntropy ε + ε * ∑ j : Fin m, negPLogP (q j) := by
    rw [hsplit_sum (fun i => negPLogP (lam i)), hmax]
    simp_rw [htail_ent]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, htail_sum, ← Finset.mul_sum]
    unfold binaryEntropy negPLogP
    rw [if_neg (not_le.mpr hε0)]
    ring
  have hsh := shannon_sum_le_log2 hm q hq0 hqsum
  have hm_cast : (m : ℝ) = (r : ℝ) - 1 := by
    have : (m : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hr_eq.symm
    linarith
  rw [hm_cast] at hsh
  have hs_le : (∑ i : Fin r, negPLogP (lam i)) ≤ binaryEntropy ε + ε * log2 ((r : ℝ) - 1) := by
    rw [hs_eq]
    nlinarith [hsh]
  refine ⟨hs_le, ?_⟩
  have hdiv : ((∑ i : Fin r, negPLogP (lam i)) - binaryEntropy ε) / ε ≤ log2 ((r : ℝ) - 1) := by
    rw [div_le_iff₀ hε0]; linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hdiv
  have h2log : (2 : ℝ) ^ log2 ((r : ℝ) - 1) = (r : ℝ) - 1 := by
    have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    unfold log2
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : Real.log 2 * (Real.log ((r : ℝ) - 1) / Real.log 2) = Real.log ((r : ℝ) - 1) := by
      field_simp [hlog2.ne']
    rw [this, Real.exp_log hr1]
  rw [h2log] at hpow
  linarith

/-- Helper for Theorem 3(3): on $(0, e^{-1/(1-\alpha)}]$, $x \mapsto x^{1-\alpha}\log_2(1/x)$
    is monotone increasing. -/
lemma rpow_mul_log2_inv_mono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.exp (-(1 / (1 - α)))) :
    x ^ (1 - α) * log2 (1 / x) ≤ y ^ (1 - α) * log2 (1 / y) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1α : 0 < 1 - α := by linarith
  -- Equivalently, -x^(1-α) log x ≤ -y^(1-α) log y
  suffices h : -(x ^ (1 - α) * Real.log x) ≤ -(y ^ (1 - α) * Real.log y) by
    unfold log2
    rw [one_div, one_div, Real.log_inv, Real.log_inv]
    have h1 : x ^ (1 - α) * (-Real.log x / Real.log 2) = -(x ^ (1 - α) * Real.log x) / Real.log 2 := by ring
    have h2 : y ^ (1 - α) * (-Real.log y / Real.log 2) = -(y ^ (1 - α) * Real.log y) / Real.log 2 := by ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right h hlog2.le
  -- Derivative of g(z) = -z^(1-α) log z is -z^(-α) * ((1-α) log z + 1) ≥ 0 on (0, exp(-1/(1-α))]
  have hmono : MonotoneOn (fun z : ℝ => -(z ^ (1 - α) * Real.log z))
      (Set.Icc x (Real.exp (-(1 / (1 - α))))) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro z hz
      have hz0 : 0 < z := lt_of_lt_of_le hx hz.1
      exact ((Real.continuousAt_rpow_const z (1 - α) (Or.inl hz0.ne')).mul
        (Real.continuousAt_log hz0.ne')).neg.continuousWithinAt
    · intro z hz
      have hz0 : 0 < z := lt_of_lt_of_le hx (interior_subset hz).1
      exact (((Real.hasDerivAt_rpow_const (Or.inl hz0.ne')).mul
        (Real.hasDerivAt_log hz0.ne')).neg).differentiableAt.differentiableWithinAt
    · intro z hz
      have hzm := interior_subset hz
      have hz0 : 0 < z := lt_of_lt_of_le hx hzm.1
      have hd : HasDerivAt (fun w : ℝ => -(w ^ (1 - α) * Real.log w))
          (-(((1 - α) * z ^ (1 - α - 1)) * Real.log z + z ^ (1 - α) * z⁻¹)) z :=
        ((Real.hasDerivAt_rpow_const (Or.inl hz0.ne')).mul (Real.hasDerivAt_log hz0.ne')).neg
      rw [hd.deriv]
      have hpow_eq : z ^ (1 - α) * z⁻¹ = z ^ (1 - α - 1) := by
        rw [← Real.rpow_neg_one z, ← Real.rpow_add hz0]; ring_nf
      rw [hpow_eq]
      have hfact : -(((1 - α) * z ^ (1 - α - 1)) * Real.log z + z ^ (1 - α - 1)) =
          z ^ (1 - α - 1) * (-(1 - α) * Real.log z - 1) := by ring
      rw [hfact]
      apply mul_nonneg (Real.rpow_nonneg hz0.le _)
      have hlogz : Real.log z ≤ -(1 / (1 - α)) := by
        calc Real.log z ≤ Real.log (Real.exp (-(1 / (1 - α)))) := Real.log_le_log hz0 hzm.2
          _ = -(1 / (1 - α)) := Real.log_exp _
      have hmul : (1 - α) * Real.log z ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hlogz h1α.le
        have hcalc : (1 - α) * -(1 / (1 - α)) = -1 := by field_simp [h1α.ne']
        linarith
      linarith
  exact hmono ⟨le_rfl, le_trans hxy hy⟩ ⟨hxy, hy⟩ hxy

/-- **Theorem 3(3) (`thm:spectral-tails`):** Pointwise Rényi-$\alpha$ lower bound and divergence.
    For any $\alpha \in (0, 1)$, any finite spectrum $\lambda : \mathrm{Fin}\,r \to \mathbb{R}$
    with $\lambda_0 = 1 - \varepsilon$ and $0 < \varepsilon \le e^{-1/(1-\alpha)}$,
    $$s \le (1-\varepsilon)\log_2\frac{1}{1-\varepsilon} + \Big(\sum_j \lambda_j^\alpha\Big)\varepsilon^{1-\alpha}\log_2\frac{1}{\varepsilon}.$$
    Consequently, along any sequence with $\varepsilon_n \to 0^+$ and $s_n \to h_T > 0$,
    $\sum_j \lambda_{n,j}^\alpha \to \infty$ and $S_\alpha(\rho_{n,T}) \to \infty$. -/
theorem spectral_tails_renyi_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → ℝ) (h0 : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ Real.exp (-(1 / (1 - α))))
    (hmax : lam ⟨0, by omega⟩ = 1 - ε) :
    (∑ i : Fin r, negPLogP (lam i)) ≤
      negPLogP (1 - ε) + (∑ i : Fin r, lam i ^ α) * (ε ^ (1 - α) * log2 (1 / ε)) := by
  have hε1 : ε < 1 := by
    have hneg : -(1 / (1 - α)) < 0 := neg_lt_zero.mpr (div_pos one_pos (by linarith))
    exact lt_of_le_of_lt hε_le (Real.exp_lt_one_iff.mpr hneg)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- For every i ≠ 0, lam i ≤ ε
  have hle_ε : ∀ i : Fin r, i ≠ ⟨0, by omega⟩ → lam i ≤ ε := by
    intro i hi
    have h2 : lam ⟨0, by omega⟩ + lam i ≤ ∑ j : Fin r, lam j := by
      have hsub : ({⟨0, by omega⟩, i} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => h0 j)
      rw [Finset.sum_pair hi.symm] at this
      exact this
    linarith
  -- For every i ≠ 0, negPLogP (lam i) ≤ lam i ^ α * (ε ^ (1 - α) * log2 (1 / ε))
  have hterm : ∀ i : Fin r, i ≠ ⟨0, by omega⟩ →
      negPLogP (lam i) ≤ lam i ^ α * (ε ^ (1 - α) * log2 (1 / ε)) := by
    intro i hi
    rcases eq_or_lt_of_le (h0 i) with hzero | hpos
    · rw [← hzero]; simp only [negPLogP, le_refl, ↓reduceIte]
      have h1 : 0 ≤ (0 : ℝ) ^ α := Real.rpow_nonneg le_rfl α
      have h2 : 0 ≤ ε ^ (1 - α) * log2 (1 / ε) := by
        apply mul_nonneg (Real.rpow_nonneg hε0.le _)
        unfold log2; exact div_nonneg (Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ hε0 |>.mpr hε1.le)) hlog2.le
      exact mul_nonneg h1 h2
    · have hmono := rpow_mul_log2_inv_mono hα0 hα1 hpos (hle_ε i hi) hε_le
      have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hpos.le α)
      have hlhs : lam i ^ α * (lam i ^ (1 - α) * log2 (1 / lam i)) = negPLogP (lam i) := by
        rw [← mul_assoc, ← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
        unfold negPLogP log2
        rw [if_neg (not_le.mpr hpos), one_div, Real.log_inv]
        ring
      linarith
  -- Sum over i ≠ 0 and add i = 0
  have hsplit : ∀ f : Fin r → ℝ,
      ∑ i : Fin r, f i = f ⟨0, by omega⟩ + ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, f i := by
    intro f
    exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ _)).symm
  rw [hsplit (fun i => negPLogP (lam i)), hmax]
  have htail : ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, negPLogP (lam i) ≤
      (∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, lam i ^ α) * (ε ^ (1 - α) * log2 (1 / ε)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => hterm i (Finset.ne_of_mem_erase hi)
  have hnonneg0 : 0 ≤ lam ⟨0, by omega⟩ ^ α * (ε ^ (1 - α) * log2 (1 / ε)) := by
    apply mul_nonneg (Real.rpow_nonneg (h0 _) α)
    apply mul_nonneg (Real.rpow_nonneg hε0.le _)
    unfold log2
    exact div_nonneg (Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hε0).mpr hε1.le)) hlog2.le
  rw [hsplit (fun i => lam i ^ α), add_mul]
  linarith

/-- **Theorem 3(3b) (Divergence of Rényi-$\alpha$ entropy):**
    Along any sequence with $\varepsilon_n \to 0^+$, $s_n \to h_T > 0$, and
    $s_n \le \mathrm{negPLogP}(1 - \varepsilon_n) + Z_n \varepsilon_n^{1-\alpha}\log_2(1/\varepsilon_n)$
    (where $Z_n = \sum_j \lambda_{n,j}^\alpha > 0$), we have $Z_n \to +\infty$ and
    $S_\alpha = \frac{1}{1-\alpha}\log_2(Z_n) \to +\infty$. -/
theorem spectral_tails_renyi_divergence {α hT : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hhT : 0 < hT)
    (ε s Z : ℕ → ℝ)
    (hε_pos : ∀ n, 0 < ε n)
    (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (hs_tendsto : Tendsto s atTop (𝓝 hT))
    (hbound : ∀ᶠ n in atTop,
      s n ≤ negPLogP (1 - ε n) + Z n * ((ε n) ^ (1 - α) * log2 (1 / ε n))) :
    Tendsto Z atTop atTop ∧
    Tendsto (fun n => (1 / (1 - α)) * log2 (Z n)) atTop atTop := by
  have h1α : 0 < 1 - α := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- First show ε_n^(1-α) * log2 (1 / ε_n) → 0
  -- Elementary bound: for x ∈ (0, 1), log(1/x) ≤ (2/(1-α)) * x^(-(1-α)/2)
  -- because log u ≤ u - 1 ≤ u applied to u = (1/x)^((1-α)/2)!
  have htail_to_zero : Tendsto (fun n => (ε n) ^ (1 - α) * log2 (1 / ε n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set c : ℝ := 2 / ((1 - α) * Real.log 2)
    have hc : 0 < c := by positivity
    -- Choose η > 0 so that η < 1 and c * η^((1-α)/2) < δ
    set η : ℝ := min (1 / 2) ((δ / (2 * c)) ^ (2 / (1 - α)))
    have hη_pos : 0 < η := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) η hη_pos
    refine ⟨N, fun n hn => ?_⟩
    have hεn_lt : ε n < η := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at this
      exact this
    have hεn1 : ε n < 1 := lt_of_lt_of_le hεn_lt (le_trans (min_le_left _ _) (by norm_num))
    have hnonneg : 0 ≤ (ε n) ^ (1 - α) * log2 (1 / ε n) := by
      apply mul_nonneg (Real.rpow_nonneg (hε_pos n).le _)
      unfold log2
      exact div_nonneg (Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hε_pos n)).mpr hεn1.le)) hlog2.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    -- Bound log(1/ε_n) ≤ (2/(1-α)) * (1/ε_n)^((1-α)/2)
    have hεn_pos : 0 < ε n := hε_pos n
    have hu_pos : 0 < (1 / ε n) ^ ((1 - α) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hlog_u : Real.log ((1 / ε n) ^ ((1 - α) / 2)) ≤ (1 / ε n) ^ ((1 - α) / 2) := by
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    rw [Real.log_rpow (by positivity : 0 < 1 / ε n)] at hlog_u
    have hlog_inv : Real.log (1 / ε n) ≤ (2 / (1 - α)) * (1 / ε n) ^ ((1 - α) / 2) := by
      have := mul_le_mul_of_nonneg_left hlog_u (by positivity : (0 : ℝ) ≤ 2 / (1 - α))
      have hcalc : 2 / (1 - α) * ((1 - α) / 2 * Real.log (1 / ε n)) = Real.log (1 / ε n) := by
        field_simp [h1α.ne']
      linarith
    have hprod_le : (ε n) ^ (1 - α) * log2 (1 / ε n) ≤ c * (ε n) ^ ((1 - α) / 2) := by
      unfold log2
      have hmul := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hlog_inv hlog2.le) (Real.rpow_nonneg hεn_pos.le (1 - α))
      have hpow : (ε n) ^ (1 - α) * (1 / ε n) ^ ((1 - α) / 2) = (ε n) ^ ((1 - α) / 2) := by
        rw [one_div, Real.inv_rpow hεn_pos.le, ← Real.rpow_neg hεn_pos.le,
            ← Real.rpow_add hεn_pos]
        congr 1; ring
      have hcalc : (ε n) ^ (1 - α) * (2 / (1 - α) * (1 / ε n) ^ ((1 - α) / 2) / Real.log 2) =
          c * (ε n) ^ ((1 - α) / 2) := by
        simp only [c]; rw [← hpow]; field_simp [h1α.ne', hlog2.ne']
      linarith
    have hε_rpow : (ε n) ^ ((1 - α) / 2) ≤ δ / (2 * c) := by
      have h1 : ε n ≤ (δ / (2 * c)) ^ (2 / (1 - α)) := le_trans hεn_lt.le (min_le_right _ _)
      have h2 := Real.rpow_le_rpow (hε_pos n).le h1 (by positivity : (0 : ℝ) ≤ (1 - α) / 2)
      rw [← Real.rpow_mul (by positivity)] at h2
      have hexp : 2 / (1 - α) * ((1 - α) / 2) = 1 := by field_simp [h1α.ne']
      rw [hexp, Real.rpow_one] at h2
      exact h2
    have hfinal : c * (ε n) ^ ((1 - α) / 2) ≤ δ / 2 := by
      have := mul_le_mul_of_nonneg_left hε_rpow hc.le
      have hcalc : c * (δ / (2 * c)) = δ / 2 := by field_simp [hc.ne']
      linarith
    linarith
  -- Also negPLogP (1 - ε n) → 0 since 1 - ε n → 1
  have hlead_to_zero : Tendsto (fun n => negPLogP (1 - ε n)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x => -x * (Real.log x / Real.log 2)) 1 := by
      fun_prop (disch := norm_num)
    have h1 : Tendsto (fun n => 1 - ε n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hε_tendsto
    have hlim : Tendsto (fun n => -(1 - ε n) * (Real.log (1 - ε n) / Real.log 2)) atTop (𝓝 0) := by
      have hc : Tendsto (fun n => -(1 - ε n) * (Real.log (1 - ε n) / Real.log 2)) atTop (𝓝 (-1 * (Real.log 1 / Real.log 2))) :=
        hcont.tendsto.comp h1
      simpa [Real.log_one] using hc
    refine hlim.congr' ?_
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) (1 / 2) (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hε_lt : ε n < 1 / 2 := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at this; exact this
    unfold negPLogP log2
    rw [if_neg (by linarith)]
  -- Deduce Z n → +∞
  have hZ_atTop : Tendsto Z atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    set M' : ℝ := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hs_ev : ∀ᶠ n in atTop, hT / 2 ≤ s n := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hs_tendsto) (hT / 2) (by linarith)
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        have := hN n hn; rw [Real.dist_eq, abs_lt] at this; linarith⟩
    have hl_ev : ∀ᶠ n in atTop, negPLogP (1 - ε n) ≤ hT / 4 := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlead_to_zero) (hT / 4) (by linarith)
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        have := hN n hn; rw [Real.dist_eq, sub_zero, abs_lt] at this; linarith⟩
    have ht_ev : ∀ᶠ n in atTop, (ε n) ^ (1 - α) * log2 (1 / ε n) ≤ hT / (4 * M') := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_to_zero) (hT / (4 * M')) (by positivity)
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        have := hN n hn; rw [Real.dist_eq, sub_zero, abs_lt] at this; linarith⟩
    have hε_lt1 : ∀ᶠ n in atTop, ε n < 1 := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_tendsto) 1 one_pos
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        have := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at this; exact this⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hbound.and (hs_ev.and (hl_ev.and (ht_ev.and hε_lt1))))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hb, hs, hl, ht, hε1⟩ := hN n hn
    have ht_pos : 0 < (ε n) ^ (1 - α) * log2 (1 / ε n) := by
      apply mul_pos (Real.rpow_pos_of_pos (hε_pos n) _)
      unfold log2
      exact div_pos (Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (hε_pos n)).mpr hε1)) hlog2
    have h1 : hT / 4 ≤ Z n * ((ε n) ^ (1 - α) * log2 (1 / ε n)) := by linarith
    have hM'_le : M' ≤ Z n := by
      by_contra hlt
      push_neg at hlt
      have : Z n * ((ε n) ^ (1 - α) * log2 (1 / ε n)) < M' * (hT / (4 * M')) := by
        calc Z n * ((ε n) ^ (1 - α) * log2 (1 / ε n))
            < M' * ((ε n) ^ (1 - α) * log2 (1 / ε n)) := mul_lt_mul_of_pos_right hlt ht_pos
          _ ≤ M' * (hT / (4 * M')) := mul_le_mul_of_nonneg_left ht hM'.le
      have hcalc : M' * (hT / (4 * M')) = hT / 4 := by field_simp [hM'.ne']
      linarith
    exact le_trans (le_max_left _ _) hM'_le
  refine ⟨hZ_atTop, ?_⟩
  -- (1 / (1 - α)) * log2 (Z n) → +∞
  have hlogZ : Tendsto (fun n => Real.log (Z n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hZ_atTop
  have hconst_pos : 0 < 1 / ((1 - α) * Real.log 2) := by positivity
  have heq : (fun n => (1 / (1 - α)) * log2 (Z n)) =
      (fun n => (1 / ((1 - α) * Real.log 2)) * Real.log (Z n)) := by
    funext n; unfold log2; field_simp [h1α.ne', hlog2.ne']
  rw [heq]
  exact Filter.Tendsto.const_mul_atTop hconst_pos hlogZ

end InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter
