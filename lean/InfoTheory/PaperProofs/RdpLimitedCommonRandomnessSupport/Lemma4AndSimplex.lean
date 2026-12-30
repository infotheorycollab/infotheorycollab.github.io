import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.CitedInputs

/-!
# Lemma 4 Limits, Simplex Compactness, and Theorem 2 Converse

This module proves:
1. **Lemma 4 (`lem:kl-sc`) asymptotic limits**:
   - `kl_soft_covering_part1_limsup`:
     `limsup_{n→∞} (1/n) E[D(F_n ‖ ν^{⊗n})] ≤ [I(U; T) - S]_+`
     for any `N_n` with `(1/n) log₂ N_n → S`.
   - `kl_soft_covering_part2_exp_decay_asymp`:
     whenever `I(U; T) < S` and `(1/n) log₂ N_n → S`,
     `∃ β > 0, C > 0, ∀ᶠ n, E[D(F_n ‖ ν^{⊗n})] ≤ C exp(-β n)`.
2. **Simplex compactness & continuity** for finite-alphabet `ProbDist`:
   - Continuity of `shannonEntropy`, `mutualInfo`, `condMutualInfo`, `klDivergence` (on
     `AbsCont · P`), and `expectDist` on the compact probability simplex.
   - `dmsRklFeasible_attained`: the feasible set of Theorem 2 is nonempty and compact, and the
     infimum `dmsRklOpt` is attained by a feasible `J*`.
3. **Theorem 2 (`thm:dms-rkl`) full operational converse**:
   - `thm_dms_rkl_operational_converse`: from any sequence of `(n+1, R, R_c, ∞)` codes achieving
     `(D, P)` under `dmsPerRKL`, `dmsRklOpt P d R Rc P ≤ D`, hence
     `dmsRklOpt P d R Rc P ≤ dmsDStar P d (dmsPerRKL P) R Rc ⊤ hRc P`.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

/-! ### 1. Lemma 4 (`lem:kl-sc`): Asymptotic Limits via Hoeffding Concentration -/

/-- Upper bound on the information density deviation `|i(u; t) - I(U; T)|` on `supp(P_{U, T})`. -/
lemma exists_infoDensity_bound {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : Channel α β) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : α × β, 0 < (jointOfChannel P W).pmf p →
      |infoDensity P W p.1 p.2 - mutualInfo (jointOfChannel P W)| ≤ B := by
  let f : α × β → ℝ := fun p => |infoDensity P W p.1 p.2 - mutualInfo (jointOfChannel P W)|
  refine ⟨(∑ p : α × β, f p) + 1, by positivity, fun p _ => ?_⟩
  have hle : f p ≤ ∑ q : α × β, f q :=
    Finset.single_le_sum (fun q _ => abs_nonneg _) (Finset.mem_univ p)
  linarith

/-- Hoeffding tail bound on the positive excess `(1/n) E[max(i_n(U^n; T^n) - n I, 0)]`:
for any `ε > 0`, it is bounded by `ε + B * exp(-n ε² / (2 B²))`. -/
lemma infoDensity_excess_le {α β : Type*} [Fintype α] [Fintype β]
    {n : ℕ} (hn : 0 < n) (P : ProbDist α) (W : Channel α β)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hbnd : ∀ p : α × β, 0 < (jointOfChannel P W).pmf p →
      |infoDensity P W p.1 p.2 - mutualInfo (jointOfChannel P W)| ≤ B) :
    (1 / (n : ℝ)) *
      expectDist (jointOfChannel (iidDist P n) (iidChannel W n))
        (fun p => max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 -
          (n : ℝ) * mutualInfo (jointOfChannel P W)) 0) ≤
    ε + B * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set I := mutualInfo (jointOfChannel P W)
  set J := jointOfChannel (iidDist P n) (iidChannel W n)
  set J1 := jointOfChannel P W
  let good : (Fin n → α) × (Fin n → β) → Prop :=
    fun p => infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I ≤ (n : ℝ) * ε
  have hbad_val : ∀ p : (Fin n → α) × (Fin n → β), 0 < J.pmf p →
      max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I) 0 ≤ (n : ℝ) * B := by
    intro p hp
    have ⟨_, hsum_i⟩ := infoDensity_iidChannel_eq_sum P W n p.1 p.2 hp
    have hcoord_pos : ∀ i : Fin n, 0 < J1.pmf (p.1 i, p.2 i) := fun i => by
      change 0 < (jointOfChannel (iidDist P n) (iidChannel W n)).pmf p at hp
      rw [jointOfChannel_iidChannel_pmf] at hp
      by_contra hnp
      have h0 : J1.pmf (p.1 i, p.2 i) = 0 := le_antisymm (not_lt.mp hnp) (J1.nonneg _)
      have : (iidDist J1 n).pmf (fun j => (p.1 j, p.2 j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith
    apply max_le _ (mul_nonneg hn_pos.le hB.le)
    rw [hsum_i]
    have hdiff : (∑ i : Fin n, infoDensity P W (p.1 i) (p.2 i)) - (n : ℝ) * I =
        ∑ i : Fin n, (infoDensity P W (p.1 i) (p.2 i) - I) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hdiff]
    calc ∑ i : Fin n, (infoDensity P W (p.1 i) (p.2 i) - I)
        ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => (abs_le.mp (hbnd (p.1 i, p.2 i) (hcoord_pos i))).2
      _ = (n : ℝ) * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbad_prob : (∑ p : (Fin n → α) × (Fin n → β), if ¬ good p then J.pmf p else 0) ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
    let e : (Fin n → α × β) ≃ (Fin n → α) × (Fin n → β) :=
      { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum_eq : (∑ p : (Fin n → α) × (Fin n → β), if ¬ good p then J.pmf p else 0) =
        ∑ z : Fin n → α × β, if ¬ good (e z) then (iidDist J1 n).pmf z else 0 := by
      symm
      exact Fintype.sum_equiv e _ _ fun z => by
        by_cases hg : good (e z)
        · simp [hg]
        · simp only [hg, not_false_eq_true, ite_true]
          exact (jointOfChannel_iidChannel_pmf P W n (e z).1 (e z).2).symm
    rw [hsum_eq]
    have hle_tail : (∑ z : Fin n → α × β, if ¬ good (e z) then (iidDist J1 n).pmf z else 0) ≤
        ∑ z : Fin n → α × β,
          if (1 / (n : ℝ)) * (∑ i : Fin n, infoDensity P W (z i).1 (z i).2) -
              expectDist J1 (fun q => infoDensity P W q.1 q.2) ≥ ε
          then (iidDist J1 n).pmf z else 0 := by
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : 0 < (iidDist J1 n).pmf z
      · have hJp : 0 < J.pmf (e z) := by
          change 0 < (jointOfChannel (iidDist P n) (iidChannel W n)).pmf (e z)
          rw [jointOfChannel_iidChannel_pmf]; exact hz
        have hsum_i := (infoDensity_iidChannel_eq_sum P W n (e z).1 (e z).2 hJp).2
        have hmean_eq : expectDist J1 (fun q => infoDensity P W q.1 q.2) = I :=
          expectDist_infoDensity_eq_mutualInfo P W
        by_cases hng : ¬ good (e z)
        · have hgt : (n : ℝ) * ε < (∑ i : Fin n, infoDensity P W (z i).1 (z i).2) - (n : ℝ) * I := by
            have := not_le.mp hng; rwa [hsum_i] at this
          have hge : ε ≤ (1 / (n : ℝ)) * (∑ i : Fin n, infoDensity P W (z i).1 (z i).2) -
              expectDist J1 (fun q => infoDensity P W q.1 q.2) := by
            rw [hmean_eq]
            have h1 : (n : ℝ) * (I + ε) < ∑ i : Fin n, infoDensity P W (z i).1 (z i).2 := by linarith
            have h2 : I + ε < (1 / (n : ℝ)) * (∑ i : Fin n, infoDensity P W (z i).1 (z i).2) := by
              rw [one_div, lt_inv_mul_iff₀ hn_pos]; exact h1
            linarith
          simp only [hng, not_false_eq_true, ite_true]
          rw [ite_eq_left hge]
        · simp only [hng, ite_false]
          split_ifs <;> [exact ((iidDist J1 n).nonneg z); exact le_rfl]
      · have h0 : (iidDist J1 n).pmf z = 0 := le_antisymm (not_lt.mp hz) ((iidDist J1 n).nonneg z)
        simp [h0]
    exact hle_tail.trans (hoeffding_iid_probDist J1 hn hB hε.le (fun q hq => by
      rw [expectDist_infoDensity_eq_mutualInfo]; exact hbnd q hq))
  have hexp_le :
      expectDist J (fun p => max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I) 0) ≤
      (n : ℝ) * ε + ((n : ℝ) * B) * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
    calc expectDist J (fun p => max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I) 0)
        ≤ ∑ p : (Fin n → α) × (Fin n → β),
            ((if good p then J.pmf p * ((n : ℝ) * ε) else 0) +
             (if ¬ good p then J.pmf p * ((n : ℝ) * B) else 0)) := by
          unfold expectDist; refine Finset.sum_le_sum fun p _ => ?_
          by_cases hp : 0 < J.pmf p
          · by_cases hg : good p
            · simp only [hg, not_true_eq_false, ite_true, ite_false, add_zero]
              exact mul_le_mul_of_nonneg_left (max_le hg (mul_nonneg hn_pos.le hε.le)) hp.le
            · simp only [hg, not_false_eq_true, ite_true, ite_false, zero_add]
              exact mul_le_mul_of_nonneg_left (hbad_val p hp) hp.le
          · have h0 : J.pmf p = 0 := le_antisymm (not_lt.mp hp) (J.nonneg p)
            simp [h0]
      _ = (∑ p, if good p then J.pmf p else 0) * ((n : ℝ) * ε) +
          (∑ p, if ¬ good p then J.pmf p else 0) * ((n : ℝ) * B) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
          congr 1 <;> exact Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      _ ≤ 1 * ((n : ℝ) * ε) + Real.exp (-(n : ℝ) * ε ^ 2 / (2 * B ^ 2)) * ((n : ℝ) * B) := by
          have h1 : (∑ p, if good p then J.pmf p else 0) ≤ 1 :=
            (Finset.sum_le_sum fun p _ => by split_ifs <;> [exact le_rfl; exact J.nonneg p]).trans J.sum_one.le
          exact add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
            (mul_le_mul_of_nonneg_right hbad_prob (by positivity))
      _ = (n : ℝ) * ε + ((n : ℝ) * B) * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by ring
  calc (1 / (n : ℝ)) * expectDist J (fun p => max (infoDensity (iidDist P n) (iidChannel W n) p.1 p.2 - (n : ℝ) * I) 0)
      ≤ (1 / (n : ℝ)) * ((n : ℝ) * ε + ((n : ℝ) * B) * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * B ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = ε + B * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by field_simp [ne_of_gt hn_pos]

/-- **Lemma 4(i) (`lem:kl-sc`, asymptotic limsup):**
If `(1/n) log₂ N_n → S`, then
`limsup_{n→∞} (1/n) E[D(F_n ‖ ν^{⊗n})] ≤ [I(U; T) - S]_+`. -/
theorem kl_soft_covering_part1_limsup {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : Channel α β) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    {S : ℝ} (hS : Tendsto (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℝ)) * log2 (N n : ℝ)) atTop (𝓝 S)) :
    limsup (fun n : ℕ =>
      (((1 / ((n + 1 : ℕ) : ℝ)) *
        expectDist (iidDist (iidDist P (n + 1)) (N n))
          (fun c => klDivergence (codebookMixture (hN n) (iidChannel W (n + 1)) c)
            (iidDist (outputMarginal P W) (n + 1))) : ℝ) : EReal)) atTop ≤
    ((max (mutualInfo (jointOfChannel P W) - S) 0 : ℝ) : EReal) := by
  obtain ⟨B, hB, hbnd⟩ := exists_infoDensity_bound P W
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  cases b with
  | bot => exact absurd hb not_lt_bot
  | top => exact le_top
  | coe r =>
    have hr : max (mutualInfo (jointOfChannel P W) - S) 0 < r := EReal.coe_lt_coe_iff.mp hb
    set ε := (r - max (mutualInfo (jointOfChannel P W) - S) 0) / 4
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hterm1 : Tendsto (fun n : ℕ => max (mutualInfo (jointOfChannel P W) -
        (1 / ((n + 1 : ℕ) : ℝ)) * log2 (N n : ℝ)) 0) atTop
        (𝓝 (max (mutualInfo (jointOfChannel P W) - S) 0)) :=
      (tendsto_const_nhds.sub hS).max tendsto_const_nhds
    have hterm2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hterm3 : Tendsto (fun n : ℕ => B * Real.exp (-(((n + 1 : ℕ) : ℝ)) * ε ^ 2 / (2 * B ^ 2)))
        atTop (𝓝 0) := by
      have hc : 0 < ε ^ 2 / (2 * B ^ 2) := by positivity
      have hexp : Tendsto (fun n : ℕ => Real.exp (-((ε ^ 2 / (2 * B ^ 2)) * ((n + 1 : ℕ) : ℝ))))
          atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc hnat)
      have hmul : Tendsto (fun n : ℕ => B * Real.exp (-((ε ^ 2 / (2 * B ^ 2)) * ((n + 1 : ℕ) : ℝ))))
          atTop (𝓝 (B * 0)) := hexp.const_mul B
      rw [mul_zero] at hmul
      refine hmul.congr fun n => ?_
      congr 2; ring
    have hsum : Tendsto (fun n : ℕ =>
        max (mutualInfo (jointOfChannel P W) - (1 / ((n + 1 : ℕ) : ℝ)) * log2 (N n : ℝ)) 0 +
        (1 / ((n + 1 : ℕ) : ℝ)) + ε +
        B * Real.exp (-(((n + 1 : ℕ) : ℝ)) * ε ^ 2 / (2 * B ^ 2)))
        atTop (𝓝 (max (mutualInfo (jointOfChannel P W) - S) 0 + 0 + ε + 0)) :=
      ((hterm1.add hterm2).add tendsto_const_nhds).add hterm3
    have hlim_lt : max (mutualInfo (jointOfChannel P W) - S) 0 + 0 + ε + 0 < r := by
      dsimp only [ε]; linarith
    have hev : ∀ᶠ n in atTop,
        (1 / ((n + 1 : ℕ) : ℝ)) *
          expectDist (iidDist (iidDist P (n + 1)) (N n))
            (fun c => klDivergence (codebookMixture (hN n) (iidChannel W (n + 1)) c)
              (iidDist (outputMarginal P W) (n + 1))) ≤ r := by
      refine (hsum.eventually (gt_mem_nhds hlim_lt)).mono fun n hn => ?_
      have h1 := kl_soft_covering_part1_finite_n (Nat.succ_pos n) (hN n) P W
      have h2 := infoDensity_excess_le (Nat.succ_pos n) P W hB hε hbnd
      linarith
    exact limsup_le_of_eventually_le (hev.mono fun n hn => EReal.coe_le_coe_iff.mpr hn)

/-- **Lemma 4(ii) (`lem:kl-sc`, asymptotic exponential decay when `S > I(U; T)`):**
If `I(U; T) < S` and `(1/n) log₂ N_n → S`, then there exist `β > 0` and `C > 0` such that
eventually `E[D(F_n ‖ ν^{⊗n})] ≤ C exp(-β n)`. -/
theorem kl_soft_covering_part2_exp_decay_asymp {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : Channel α β) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    {S : ℝ} (hIS : mutualInfo (jointOfChannel P W) < S)
    (hS : Tendsto (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℝ)) * log2 (N n : ℝ)) atTop (𝓝 S)) :
    ∃ β_exp > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      expectDist (iidDist (iidDist P (n + 1)) (N n))
        (fun c => klDivergence (codebookMixture (hN n) (iidChannel W (n + 1)) c)
          (iidDist (outputMarginal P W) (n + 1))) ≤
      C * Real.exp (-β_exp * ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨B, hB, hbnd⟩ := exists_infoDensity_bound P W
  set I := mutualInfo (jointOfChannel P W)
  set S' := (I + S) / 2
  have hIS' : I < S' := by dsimp only [S']; linarith
  have hS'S : S' < S := by dsimp only [S']; linarith
  set δ := (S' - I) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c1 := δ * Real.log 2
  set c2 := δ ^ 2 / (2 * B ^ 2)
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  set β_exp := min c1 (c2 / 2)
  have hβ : 0 < β_exp := lt_min hc1 (by positivity)
  have hev_N : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * S') ≤ (N n : ℝ) := by
    refine (hS.eventually (lt_mem_nhds hS'S)).mono fun n hn => ?_
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hN n
    have hlog : ((n + 1 : ℕ) : ℝ) * S' ≤ log2 (N n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hn.le hn_pos.le
      have heq : ((n + 1 : ℕ) : ℝ) * ((1 / ((n + 1 : ℕ) : ℝ)) * log2 (N n : ℝ)) = log2 (N n : ℝ) := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have h2 : (2 : ℝ) ^ log2 (N n : ℝ) = (N n : ℝ) := by
      unfold log2; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [mul_div_cancel₀ _ (ne_of_gt hln2), Real.exp_log hN_pos]
    rw [← h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
  -- Bound `(n (B + |I|) + 1) * exp(-(c2/2) n)` by a constant `K0`
  have hpoly : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) * (B + |I|) + 1) *
      Real.exp (-(c2 / 2) * ((n + 1 : ℕ) : ℝ)) ≤ (B + |I|) / (c2 / 2) + 1 := fun n => by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : (c2 / 2) * ((n + 1 : ℕ) : ℝ) ≤ Real.exp ((c2 / 2) * ((n + 1 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp ((c2 / 2) * ((n + 1 : ℕ) : ℝ))]
    have hexp_inv : Real.exp (-(c2 / 2) * ((n + 1 : ℕ) : ℝ)) ≤
        1 / ((c2 / 2) * ((n + 1 : ℕ) : ℝ)) := by
      rw [show -(c2 / 2) * ((n + 1 : ℕ) : ℝ) = -((c2 / 2) * ((n + 1 : ℕ) : ℝ)) by ring,
          Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) h1
    have hexp_le1 : Real.exp (-(c2 / 2) * ((n + 1 : ℕ) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hterm_a : (((n + 1 : ℕ) : ℝ) * (B + |I|)) *
        Real.exp (-(c2 / 2) * ((n + 1 : ℕ) : ℝ)) ≤ (B + |I|) / (c2 / 2) := by
      calc (((n + 1 : ℕ) : ℝ) * (B + |I|)) * Real.exp (-(c2 / 2) * ((n + 1 : ℕ) : ℝ))
          ≤ (((n + 1 : ℕ) : ℝ) * (B + |I|)) * (1 / ((c2 / 2) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_inv (by positivity)
        _ = (B + |I|) / (c2 / 2) := by field_simp [ne_of_gt hn_pos, ne_of_gt hc2]
    nlinarith
  refine ⟨β_exp, hβ, 1 / Real.log 2 + ((B + |I|) / (c2 / 2) + 1), by positivity, ?_⟩
  refine hev_N.mono fun n hNge => ?_
  have hbase := kl_soft_covering_part2_exp_decay (Nat.succ_pos n) (hN n) P W hIS' hB hNge hbnd
  have ht1 : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ)) * δ) / Real.log 2 ≤
      (1 / Real.log 2) * Real.exp (-β_exp * ((n + 1 : ℕ) : ℝ)) := by
    have hpow : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ)) * δ) =
        Real.exp (-c1 * ((n + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp only [c1]; ring
    rw [hpow, div_eq_mul_inv, mul_comm, one_div]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hle : β_exp ≤ c1 := min_le_left _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
  have ht2 : (((n + 1 : ℕ) : ℝ) * (B + |I|) + 1) *
      Real.exp (-(((n + 1 : ℕ) : ℝ)) * δ ^ 2 / (2 * B ^ 2)) ≤
      ((B + |I|) / (c2 / 2) + 1) * Real.exp (-β_exp * ((n + 1 : ℕ) : ℝ)) := by
    have hsplit : Real.exp (-(((n + 1 : ℕ) : ℝ)) * δ ^ 2 / (2 * B ^ 2)) =
        Real.exp (-(c2 / 2) * ((n + 1 : ℕ) : ℝ)) * Real.exp (-(c2 / 2) * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c2]; ring
    rw [hsplit, ← mul_assoc]
    have hle : β_exp ≤ c2 / 2 := min_le_right _ _
    have hexp_mono : Real.exp (-(c2 / 2) * ((n + 1 : ℕ) : ℝ)) ≤
        Real.exp (-β_exp * ((n + 1 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
    calc ((((n + 1 : ℕ) : ℝ) * (B + |I|) + 1) * Real.exp (-(c2 / 2) * ((n + 1 : ℕ) : ℝ))) *
          Real.exp (-(c2 / 2) * ((n + 1 : ℕ) : ℝ))
        ≤ ((B + |I|) / (c2 / 2) + 1) * Real.exp (-(c2 / 2) * ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hpoly n) (Real.exp_pos _).le
      _ ≤ ((B + |I|) / (c2 / 2) + 1) * Real.exp (-β_exp * ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_mono (by positivity)
  linarith

/-! ### 2. Simplex Compactness & Continuity of Information Functionals -/

/-- The standard probability simplex on a finite type `ι` as a subset of `ι → ℝ`. -/
def probSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  { p | (∀ i, 0 ≤ p i) ∧ ∑ i : ι, p i = 1 }

private lemma cont_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contOn_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι) {S : Set X}
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `probSimplex ι` is compact in `ι → ℝ`. -/
theorem isCompact_probSimplex (ι : Type*) [Fintype ι] : IsCompact (probSimplex ι) := by
  have hsub : probSimplex ι ⊆ Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1) := by
    intro p ⟨hnn, hsum⟩ i _
    exact ⟨hnn i, (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)).trans hsum.le⟩
  have hclosed : IsClosed (probSimplex ι) := by
    have h1 : IsClosed { p : ι → ℝ | ∀ i, 0 ≤ p i } := by
      have : { p : ι → ℝ | ∀ i, 0 ≤ p i } = ⋂ i : ι, { p : ι → ℝ | 0 ≤ p i } := by ext; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { p : ι → ℝ | ∑ i : ι, p i = 1 } :=
      isClosed_eq (cont_finset_sum Finset.univ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Convert a point in `probSimplex ι` to a `ProbDist ι`. -/
def probDistOfSimplex {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : p ∈ probSimplex ι) : ProbDist ι :=
  ⟨p, hp.1, hp.2⟩

/-- Continuity of `negPLogP` on `[0, ∞)`. -/
lemma continuousOn_negPLogP : ContinuousOn negPLogP (Set.Ici (0 : ℝ)) := by
  have hmul : ContinuousOn (fun x : ℝ => -(x * Real.log x) / Real.log 2) (Set.Ici 0) :=
    ((Real.continuous_mul_log.neg).div_const (Real.log 2)).continuousOn
  refine hmul.congr fun x hx => ?_
  unfold negPLogP log2
  by_cases hle : x ≤ 0
  · have hx0 : x = 0 := le_antisymm hle hx
    subst hx0; simp
  · rw [ite_eq_right hle]; ring

/-- Continuity of `shannonEntropy` as a function of `p ∈ probSimplex ι`. -/
lemma continuousOn_shannonEntropy_simplex (ι : Type*) [Fintype ι] :
    ContinuousOn (fun p : ι → ℝ => ∑ i : ι, negPLogP (p i)) (probSimplex ι) := by
  refine contOn_finset_sum Finset.univ fun i _ => ?_
  exact continuousOn_negPLogP.comp (continuous_apply i).continuousOn (fun p hp => hp.1 i)

/-- Linear marginal map `mapPmf f p b = ∑ a, if f a = b then p a else 0`. -/
noncomputable def mapPmf {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (p : α → ℝ) (b : β) : ℝ :=
  ∑ a : α, if f a = b then p a else 0

/-- `mapPmf f` is continuous. -/
lemma continuous_mapPmf {α β : Type*} [Fintype α] [Fintype β] (f : α → β) :
    Continuous (mapPmf f) := by
  refine continuous_pi fun b => cont_finset_sum Finset.univ fun a _ => ?_
  by_cases h : f a = b
  · simp only [h, ↓reduceIte]; exact continuous_apply a
  · simp only [h, ↓reduceIte]; exact continuous_const

lemma mapPmf_mem_probSimplex {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    {p : α → ℝ} (hp : p ∈ probSimplex α) : mapPmf f p ∈ probSimplex β := by
  refine ⟨fun b => Finset.sum_nonneg fun a _ => by split_ifs <;> [exact hp.1 a; exact le_rfl], ?_⟩
  unfold mapPmf; rw [Finset.sum_comm]; simp [hp.2]

lemma probDist_map_pmf_eq_mapPmf {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) (b : β) :
    (P.map f).pmf b = mapPmf f P.pmf b := rfl

/-- Continuity of `klDivergence · P` on the closed subset of `probSimplex α` supported on `supp(P)`. -/
lemma continuousOn_klDivergence_simplex {α : Type*} [Fintype α] (P : ProbDist α) :
    ContinuousOn (fun p : α → ℝ => ∑ a : α, if p a ≤ 0 then 0 else p a * log2 (p a / P.pmf a))
      { p ∈ probSimplex α | ∀ a, P.pmf a = 0 → p a = 0 } := by
  refine contOn_finset_sum Finset.univ fun a _ => ?_
  by_cases hPa : P.pmf a = 0
  · have hzero : ContinuousOn (fun _ : α → ℝ => (0 : ℝ))
        { p ∈ probSimplex α | ∀ b, P.pmf b = 0 → p b = 0 } := continuousOn_const
    refine hzero.congr fun p hp => ?_
    have hpa0 : p a = 0 := hp.2 a hPa
    simp [hpa0]
  · have hPa_pos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm hPa)
    have hcont : ContinuousOn (fun p : α → ℝ =>
        (p a * Real.log (p a) - p a * Real.log (P.pmf a)) / Real.log 2)
        { p ∈ probSimplex α | ∀ b, P.pmf b = 0 → p b = 0 } := by
      have h1 : Continuous (fun p : α → ℝ => p a * Real.log (p a)) :=
        Real.continuous_mul_log.comp (continuous_apply a)
      have h2 : Continuous (fun p : α → ℝ => p a * Real.log (P.pmf a)) :=
        (continuous_apply a).mul continuous_const
      exact ((h1.sub h2).div_const (Real.log 2)).continuousOn
    refine hcont.congr fun p hp => ?_
    by_cases hle : p a ≤ 0
    · have hpa0 : p a = 0 := le_antisymm hle (hp.1.1 a)
      simp [hpa0]
    · have hpa_pos : 0 < p a := lt_of_not_ge hle
      rw [ite_eq_right hle]; unfold log2
      rw [Real.log_div (ne_of_gt hpa_pos) hPa]
      ring

/-- Polynomial characterization of `IsMarkovChain` on `α × U × β`:
`IsMarkovChain J ↔ ∀ x u y, J(x, u, y) * P_U(u) = P_{X,U}(x, u) * P_{Y,U}(y, u)`. -/
lemma isMarkovChain_iff_poly {α U β : Type*} [Fintype α] [Fintype U] [Fintype β]
    (J : ProbDist (α × U × β)) :
    IsMarkovChain J ↔
      ∀ x u y,
        J.pmf (x, u, y) * (J.map (fun t => t.2.1)).pmf u =
        (J.map (fun t => (t.1, t.2.1))).pmf (x, u) * (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u) := by
  let Q := J.map (fun t => (t.1, t.2.2, t.2.1))
  have hQ_pmf : ∀ x u y, Q.pmf (x, y, u) = J.pmf (x, u, y) := fun x u y => by
    unfold Q ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hne; exact ite_eq_right (by intro h; exact hne (Prod.mk.inj (Prod.mk.inj h).2).1)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ =>
          ite_eq_right (by intro h; exact hne (Prod.mk.inj (Prod.mk.inj h).2).2)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ =>
        ite_eq_right (by intro h; exact hne (Prod.mk.inj h).1)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_xz : Q.map (fun t => (t.1, t.2.2)) = J.map (fun t => (t.1, t.2.1)) := by
    unfold Q; rw [map_comp_eq]; rfl
  have hQ_yz : Q.map (fun t => (t.2.1, t.2.2)) = J.map (fun t => (t.2.2, t.2.1)) := by
    unfold Q; rw [map_comp_eq]; rfl
  have hQ_z : Q.map (fun t => t.2.2) = J.map (fun t => t.2.1) := by
    unfold Q; rw [map_comp_eq]; rfl
  unfold IsMarkovChain
  rw [condMutualInfo_eq_zero_iff]
  constructor
  · intro hci x u y
    have h1 := congrArg (fun d => d.pmf (x, y, u)) hci
    rw [hQ_pmf] at h1
    change J.pmf (x, u, y) = if (Q.map (fun t => t.2.2)).pmf u = 0 then 0 else
      (Q.map (fun t => (t.1, t.2.2))).pmf (x, u) * (Q.map (fun t => (t.2.1, t.2.2))).pmf (y, u) /
      (Q.map (fun t => t.2.2)).pmf u at h1
    rw [hQ_xz, hQ_yz, hQ_z] at h1
    by_cases hu : (J.map (fun t => t.2.1)).pmf u = 0
    · rw [hu, mul_zero]
      have hxz0 : (J.map (fun t => (t.1, t.2.1))).pmf (x, u) = 0 := by
        have hle : (J.map (fun t => (t.1, t.2.1))).pmf (x, u) ≤ (J.map (fun t => t.2.1)).pmf u := by
          unfold ProbDist.map; dsimp only
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases h1 : (t.1, t.2.1) = (x, u)
          · have h2 : t.2.1 = u := (Prod.mk.inj h1).2
            rw [ite_eq_left h1, ite_eq_left h2]
          · rw [ite_eq_right h1]; split_ifs <;> [exact J.nonneg t; exact le_rfl]
        exact le_antisymm (hle.trans hu.le) ((J.map _).nonneg _)
      rw [hxz0, zero_mul]
    · rw [ite_eq_right hu] at h1
      rw [h1]; field_simp [hu]
  · intro hpoly
    apply (by intro A B h; cases A; cases B; congr; funext x; exact h x :
      ∀ {A B : ProbDist (α × β × U)}, (∀ t, A.pmf t = B.pmf t) → A = B)
    rintro ⟨x, y, u⟩
    rw [hQ_pmf]
    change J.pmf (x, u, y) = if (Q.map (fun t => t.2.2)).pmf u = 0 then 0 else
      (Q.map (fun t => (t.1, t.2.2))).pmf (x, u) * (Q.map (fun t => (t.2.1, t.2.2))).pmf (y, u) /
      (Q.map (fun t => t.2.2)).pmf u
    rw [hQ_xz, hQ_yz, hQ_z]
    by_cases hu : (J.map (fun t => t.2.1)).pmf u = 0
    · rw [ite_eq_left hu]
      have hle : J.pmf (x, u, y) ≤ (J.map (fun t => t.2.1)).pmf u := by
        unfold ProbDist.map; dsimp only
        calc J.pmf (x, u, y)
            = if (x, u, y).2.1 = u then J.pmf (x, u, y) else 0 := by simp
          _ ≤ ∑ t : α × U × β, if t.2.1 = u then J.pmf t else 0 :=
              Finset.single_le_sum (f := fun t : α × U × β => if t.2.1 = u then J.pmf t else 0)
                (fun t _ => by split_ifs <;> [exact J.nonneg t; exact le_rfl])
                (Finset.mem_univ (x, u, y))
      exact le_antisymm (hle.trans hu.le) (J.nonneg _)
    · rw [ite_eq_right hu]
      have hp := hpoly x u y
      field_simp [hu]; linarith

/-- The feasible set of Theorem 2 as a subset of `probSimplex (α × Fin (2m + 1) × α)`. -/
def dmsRklFeasibleSet {α : Type*} [Fintype α] (P : ProbDist α) (R Rc Pper : ℝ) :
    Set (α × Fin (2 * Fintype.card α + 1) × α → ℝ) :=
  { p | ∃ hp : p ∈ probSimplex (α × Fin (2 * Fintype.card α + 1) × α),
        DmsRklFeasible P R Rc Pper (probDistOfSimplex p hp) }

/-- Nonemptiness of the Theorem 2 feasible set for any `R, R_c, P ≥ 0`: take `X ⊥ U ⊥ Y` with
`X ~ P`, `U = 0`, `Y ~ P`. -/
theorem dmsRklFeasible_nonempty {α : Type*} [Fintype α] (P : ProbDist α)
    {R Rc Pper : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper) :
    ∃ J : ProbDist (α × Fin (2 * Fintype.card α + 1) × α), DmsRklFeasible P R Rc Pper J := by
  let J : ProbDist (α × Fin (2 * Fintype.card α + 1) × α) :=
    { pmf := fun t => if t.2.1 = 0 then P.pmf t.1 * P.pmf t.2.2 else 0
      nonneg := fun t => by by_cases h : t.2.1 = 0 <;> simp [h, mul_nonneg (P.nonneg _) (P.nonneg _)]
      sum_one := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x : α, ∑ p : Fin (2 * Fintype.card α + 1) × α,
            (if p.1 = 0 then P.pmf x * P.pmf p.2 else 0) = P.pmf x := fun x => by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single 0]
          · simp only [↓reduceIte, ← Finset.mul_sum, P.sum_one, mul_one]
          · intro u _ hne; exact Finset.sum_eq_zero fun _ _ => ite_eq_right hne
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h1]; exact P.sum_one }
  have hX : J.map (fun t => t.1) = P := by
    apply (by intro A B h; cases A; cases B; congr; funext x; exact h x :
      ∀ {A B : ProbDist α}, (∀ a, A.pmf a = B.pmf a) → A = B)
    intro x; unfold ProbDist.map; dsimp only [J]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single 0]
      · simp only [↓reduceIte, ← Finset.mul_sum, P.sum_one, mul_one]
      · intro u _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => ite_eq_right hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hY : J.map (fun t => t.2.2) = P := by
    apply (by intro A B h; cases A; cases B; congr; funext x; exact h x :
      ∀ {A B : ProbDist α}, (∀ a, A.pmf a = B.pmf a) → A = B)
    intro y; unfold ProbDist.map; dsimp only [J]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : α, ∑ p : Fin (2 * Fintype.card α + 1) × α,
        (if p.2 = y then if p.1 = 0 then P.pmf x * P.pmf p.2 else 0 else 0) =
        P.pmf x * P.pmf y := fun x => by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hne; exact ite_eq_right hne
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hne; exact Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right hne, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1, ← Finset.sum_mul, P.sum_one, one_mul]
  have hU : ∀ u : Fin (2 * Fintype.card α + 1), (J.map (fun t => t.2.1)).pmf u = if u = 0 then 1 else 0 := by
    intro u; unfold ProbDist.map; dsimp only [J]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : α, ∑ p : Fin (2 * Fintype.card α + 1) × α,
        (if p.1 = u then if p.1 = 0 then P.pmf x * P.pmf p.2 else 0 else 0) =
        if u = 0 then P.pmf x else 0 := fun x => by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · by_cases hu : u = 0
        · subst hu; simp only [↓reduceIte, ← Finset.mul_sum, P.sum_one, mul_one]
        · rw [ite_eq_right hu]; exact Finset.sum_eq_zero fun _ _ => by simp [hu]
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => ite_eq_right hne
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    by_cases hu : u = 0
    · subst hu; simp [P.sum_one]
    · simp [hu]
  have hXU : ∀ x u, (J.map (fun t => (t.1, t.2.1))).pmf (x, u) = if u = 0 then P.pmf x else 0 := by
    intro x u; unfold ProbDist.map; dsimp only [J]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · by_cases hu : u = 0
        · subst hu; simp only [↓reduceIte, ← Finset.mul_sum, P.sum_one, mul_one]
        · rw [ite_eq_right hu]; exact Finset.sum_eq_zero fun _ _ => by simp [hu]
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by intro h; exact hne (Prod.mk.inj h).2)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by intro h; exact hne (Prod.mk.inj h).1)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hYU : ∀ y u, (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u) = if u = 0 then P.pmf y else 0 := by
    intro y u; unfold ProbDist.map; dsimp only [J]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : α, ∑ p : Fin (2 * Fintype.card α + 1) × α,
        (if (p.2, p.1) = (y, u) then if p.1 = 0 then P.pmf x * P.pmf p.2 else 0 else 0) =
        if u = 0 then P.pmf x * P.pmf y else 0 := fun x => by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single y]
        · by_cases hu : u = 0
          · subst hu; simp
          · simp [hu]
        · intro y' _ hne; exact ite_eq_right (by intro h; exact hne (Prod.mk.inj h).1)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by intro h; exact hne (Prod.mk.inj h).2)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    by_cases hu : u = 0
    · subst hu; simp [← Finset.sum_mul, P.sum_one]
    · simp [hu]
  have hMC : IsMarkovChain J := by
    rw [isMarkovChain_iff_poly]; intro x u y
    rw [hU, hXU, hYU]; dsimp only [J]
    by_cases hu : u = 0 <;> simp [hu]
  have hIX0 : mutualInfo (J.map (fun t => (t.1, t.2.1))) = 0 := by
    rw [mutualInfo_eq_zero_iff_indep]
    apply (by intro A B h; cases A; cases B; congr; funext x; exact h x :
      ∀ {A B : ProbDist (α × Fin (2 * Fintype.card α + 1))}, (∀ t, A.pmf t = B.pmf t) → A = B)
    rintro ⟨x, u⟩
    have hf : (J.map (fun t => (t.1, t.2.1))).fst.pmf x = P.pmf x := by
      change ∑ u', (J.map (fun t => (t.1, t.2.1))).pmf (x, u') = P.pmf x
      simp_rw [hXU]; rw [Finset.sum_eq_single 0]
      · simp
      · intro u' _ hne; exact ite_eq_right hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs : (J.map (fun t => (t.1, t.2.1))).snd.pmf u = if u = 0 then 1 else 0 := by
      change ∑ x', (J.map (fun t => (t.1, t.2.1))).pmf (x', u) = _
      simp_rw [hXU]; by_cases hu : u = 0 <;> simp [hu, P.sum_one]
    rw [hXU]; change (if u = 0 then P.pmf x else 0) =
      (J.map (fun t => (t.1, t.2.1))).fst.pmf x * (J.map (fun t => (t.1, t.2.1))).snd.pmf u
    rw [hf, hs]; by_cases hu : u = 0 <;> simp [hu]
  have hIY0 : mutualInfo (J.map (fun t => (t.2.2, t.2.1))) = 0 := by
    rw [mutualInfo_eq_zero_iff_indep]
    apply (by intro A B h; cases A; cases B; congr; funext x; exact h x :
      ∀ {A B : ProbDist (α × Fin (2 * Fintype.card α + 1))}, (∀ t, A.pmf t = B.pmf t) → A = B)
    rintro ⟨y, u⟩
    have hf : (J.map (fun t => (t.2.2, t.2.1))).fst.pmf y = P.pmf y := by
      change ∑ u', (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u') = P.pmf y
      simp_rw [hYU]; rw [Finset.sum_eq_single 0]
      · simp
      · intro u' _ hne; exact ite_eq_right hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs : (J.map (fun t => (t.2.2, t.2.1))).snd.pmf u = if u = 0 then 1 else 0 := by
      change ∑ y', (J.map (fun t => (t.2.2, t.2.1))).pmf (y', u) = _
      simp_rw [hYU]; by_cases hu : u = 0 <;> simp [hu, P.sum_one]
    rw [hYU]; change (if u = 0 then P.pmf y else 0) =
      (J.map (fun t => (t.2.2, t.2.1))).fst.pmf y * (J.map (fun t => (t.2.2, t.2.1))).snd.pmf u
    rw [hf, hs]; by_cases hu : u = 0 <;> simp [hu]
  have hkl0 : klDivergence P P = 0 := by unfold klDivergence; simp [log2]
  refine ⟨J, hX, hMC, by rw [hY]; exact fun _ h => h, by linarith, ?_⟩
  rw [hY, hkl0, zero_add, hIY0]
  exact max_le (by linarith) hP

/-- Compactness of `dmsRklFeasibleSet P R Rc Pper` inside `probSimplex`. -/
theorem isCompact_dmsRklFeasibleSet {α : Type*} [Fintype α] (P : ProbDist α)
    (R Rc Pper : ℝ) :
    IsCompact (dmsRklFeasibleSet P R Rc Pper) := by
  let ι := α × Fin (2 * Fintype.card α + 1) × α
  -- Express `dmsRklFeasibleSet` as a closed subset of `probSimplex ι`
  let mX : (ι → ℝ) → (α → ℝ) := mapPmf (fun t : ι => t.1)
  let mY : (ι → ℝ) → (α → ℝ) := mapPmf (fun t : ι => t.2.2)
  let mU : (ι → ℝ) → (Fin (2 * Fintype.card α + 1) → ℝ) := mapPmf (fun t : ι => t.2.1)
  let mXU : (ι → ℝ) → (α × Fin (2 * Fintype.card α + 1) → ℝ) := mapPmf (fun t : ι => (t.1, t.2.1))
  let mYU : (ι → ℝ) → (α × Fin (2 * Fintype.card α + 1) → ℝ) := mapPmf (fun t : ι => (t.2.2, t.2.1))
  have hmX_cont : Continuous mX := continuous_mapPmf (fun t : ι => t.1)
  have hmY_cont : Continuous mY := continuous_mapPmf (fun t : ι => t.2.2)
  have hmU_cont : Continuous mU := continuous_mapPmf (fun t : ι => t.2.1)
  have hmXU_cont : Continuous mXU := continuous_mapPmf (fun t : ι => (t.1, t.2.1))
  have hmYU_cont : Continuous mYU := continuous_mapPmf (fun t : ι => (t.2.2, t.2.1))
  -- Closed base: `S₀ := {p ∈ probSimplex ι | mX p = P.pmf ∧ ∀ y, P.pmf y = 0 → mY p y = 0 ∧ Markov}`
  let S0 : Set (ι → ℝ) :=
    probSimplex ι ∩
    { p | mX p = P.pmf } ∩
    { p | ∀ y, P.pmf y = 0 → mY p y = 0 } ∩
    { p | ∀ x u y, p (x, u, y) * mU p u = mXU p (x, u) * mYU p (y, u) }
  have hS0_compact : IsCompact S0 := by
    have h1 : IsClosed { p : ι → ℝ | mX p = P.pmf } := isClosed_eq hmX_cont continuous_const
    have h2 : IsClosed { p : ι → ℝ | ∀ y, P.pmf y = 0 → mY p y = 0 } := by
      have : { p : ι → ℝ | ∀ y, P.pmf y = 0 → mY p y = 0 } =
          ⋂ (y : α) (_ : P.pmf y = 0), { p : ι → ℝ | mY p y = 0 } := by ext; simp
      rw [this]
      exact isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply y).comp hmY_cont) continuous_const
    have h3 : IsClosed { p : ι → ℝ | ∀ x u y, p (x, u, y) * mU p u = mXU p (x, u) * mYU p (y, u) } := by
      have : { p : ι → ℝ | ∀ x u y, p (x, u, y) * mU p u = mXU p (x, u) * mYU p (y, u) } =
          ⋂ x : α, ⋂ u : Fin (2 * Fintype.card α + 1), ⋂ y : α,
            { p : ι → ℝ | p (x, u, y) * mU p u = mXU p (x, u) * mYU p (y, u) } := by ext; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_iInter fun u => isClosed_iInter fun y =>
        isClosed_eq ((continuous_apply (x, u, y)).mul ((continuous_apply u).comp hmU_cont))
          (((continuous_apply (x, u)).comp hmXU_cont).mul ((continuous_apply (y, u)).comp hmYU_cont))
    exact (((isCompact_probSimplex ι).inter_right h1).inter_right h2).inter_right h3
  -- Continuity of `I(X; U)`, `I(Y; U)`, and `KL(P_Y ‖ P)` on `S0`
  let fIX : (ι → ℝ) → ℝ := fun p =>
    (∑ x : α, negPLogP (mX p x)) + (∑ u, negPLogP (mU p u)) - (∑ q, negPLogP (mXU p q))
  let fIY : (ι → ℝ) → ℝ := fun p =>
    (∑ y : α, negPLogP (mY p y)) + (∑ u, negPLogP (mU p u)) - (∑ q, negPLogP (mYU p q))
  let fKL : (ι → ℝ) → ℝ := fun p =>
    ∑ y : α, if mY p y ≤ 0 then 0 else mY p y * log2 (mY p y / P.pmf y)
  have hfIX_cont : ContinuousOn fIX S0 := by
    have h1 : ContinuousOn (fun p => ∑ x : α, negPLogP (mX p x)) S0 :=
      (continuousOn_shannonEntropy_simplex α).comp hmX_cont.continuousOn fun p hp =>
        mapPmf_mem_probSimplex _ hp.1.1.1
    have h2 : ContinuousOn (fun p => ∑ u, negPLogP (mU p u)) S0 :=
      (continuousOn_shannonEntropy_simplex _).comp hmU_cont.continuousOn fun p hp =>
        mapPmf_mem_probSimplex _ hp.1.1.1
    have h3 : ContinuousOn (fun p => ∑ q, negPLogP (mXU p q)) S0 :=
      (continuousOn_shannonEntropy_simplex _).comp hmXU_cont.continuousOn fun p hp =>
        mapPmf_mem_probSimplex _ hp.1.1.1
    exact (h1.add h2).sub h3
  have hfIY_cont : ContinuousOn fIY S0 := by
    have h1 : ContinuousOn (fun p => ∑ y : α, negPLogP (mY p y)) S0 :=
      (continuousOn_shannonEntropy_simplex α).comp hmY_cont.continuousOn fun p hp =>
        mapPmf_mem_probSimplex _ hp.1.1.1
    have h2 : ContinuousOn (fun p => ∑ u, negPLogP (mU p u)) S0 :=
      (continuousOn_shannonEntropy_simplex _).comp hmU_cont.continuousOn fun p hp =>
        mapPmf_mem_probSimplex _ hp.1.1.1
    have h3 : ContinuousOn (fun p => ∑ q, negPLogP (mYU p q)) S0 :=
      (continuousOn_shannonEntropy_simplex _).comp hmYU_cont.continuousOn fun p hp =>
        mapPmf_mem_probSimplex _ hp.1.1.1
    exact (h1.add h2).sub h3
  have hfKL_cont : ContinuousOn fKL S0 :=
    (continuousOn_klDivergence_simplex P).comp hmY_cont.continuousOn fun p hp =>
      ⟨mapPmf_mem_probSimplex _ hp.1.1.1, hp.1.2⟩
  have hfP_cont : ContinuousOn (fun p => fKL p + max (fIY p - (R + Rc)) 0) S0 :=
    hfKL_cont.add (ContinuousOn.sup (hfIY_cont.sub continuousOn_const) continuousOn_const)
  have heq : dmsRklFeasibleSet P R Rc Pper =
      S0 ∩ { p | fIX p ≤ R } ∩ { p | fKL p + max (fIY p - (R + Rc)) 0 ≤ Pper } := by
    ext p
    have hmi_eq : ∀ (hp : p ∈ probSimplex ι),
        let J := probDistOfSimplex p hp
        mutualInfo (J.map (fun t => (t.1, t.2.1))) = fIX p ∧
        mutualInfo (J.map (fun t => (t.2.2, t.2.1))) = fIY p ∧
        klDivergence (J.map (fun t => t.2.2)) P = fKL p ∧
        (∀ u, (J.map (fun t => t.2.1)).pmf u = mU p u) ∧
        (∀ q, (J.map (fun t => (t.1, t.2.1))).pmf q = mXU p q) ∧
        (∀ q, (J.map (fun t => (t.2.2, t.2.1))).pmf q = mYU p q) := fun hp => by
      intro J
      have hfstX : ∀ x, (J.map (fun t => (t.1, t.2.1))).fst.pmf x = mX p x := fun x => by
        change ∑ u : Fin (2 * Fintype.card α + 1), (J.map (fun t => (t.1, t.2.1))).pmf (x, u) = mX p x
        simp_rw [probDist_map_pmf_eq_mapPmf]; unfold mapPmf mX
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hx : t.1 = x
        · rw [ite_eq_left hx, Finset.sum_eq_single t.2.1]
          · simp [hx, J, probDistOfSimplex]
          · intro u _ hne; exact ite_eq_right (by intro h; exact hne (Prod.mk.inj h).2.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hx]
          exact Finset.sum_eq_zero fun u _ => ite_eq_right (by intro h; exact hx (Prod.mk.inj h).1)
      have hsndX : ∀ u, (J.map (fun t => (t.1, t.2.1))).snd.pmf u = mU p u := fun u => by
        change ∑ x : α, (J.map (fun t => (t.1, t.2.1))).pmf (x, u) = mU p u
        simp_rw [probDist_map_pmf_eq_mapPmf]; unfold mapPmf mU
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hu : t.2.1 = u
        · rw [ite_eq_left hu, Finset.sum_eq_single t.1]
          · simp [hu, J, probDistOfSimplex]
          · intro x _ hne; exact ite_eq_right (by intro h; exact hne (Prod.mk.inj h).1.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hu]
          exact Finset.sum_eq_zero fun x _ => ite_eq_right (by intro h; exact hu (Prod.mk.inj h).2)
      have hfstY : ∀ y, (J.map (fun t => (t.2.2, t.2.1))).fst.pmf y = mY p y := fun y => by
        change ∑ u : Fin (2 * Fintype.card α + 1), (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u) = mY p y
        simp_rw [probDist_map_pmf_eq_mapPmf]; unfold mapPmf mY
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hy : t.2.2 = y
        · rw [ite_eq_left hy, Finset.sum_eq_single t.2.1]
          · simp [hy, J, probDistOfSimplex]
          · intro u _ hne; exact ite_eq_right (by intro h; exact hne (Prod.mk.inj h).2.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hy]
          exact Finset.sum_eq_zero fun u _ => ite_eq_right (by intro h; exact hy (Prod.mk.inj h).1)
      have hsndY : ∀ u, (J.map (fun t => (t.2.2, t.2.1))).snd.pmf u = mU p u := fun u => by
        change ∑ y : α, (J.map (fun t => (t.2.2, t.2.1))).pmf (y, u) = mU p u
        simp_rw [probDist_map_pmf_eq_mapPmf]; unfold mapPmf mU
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hu : t.2.1 = u
        · rw [ite_eq_left hu, Finset.sum_eq_single t.2.2]
          · simp [hu, J, probDistOfSimplex]
          · intro y _ hne; exact ite_eq_right (by intro h; exact hne (Prod.mk.inj h).1.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hu]
          exact Finset.sum_eq_zero fun y _ => ite_eq_right (by intro h; exact hu (Prod.mk.inj h).2)
      have hmU_eq : ∀ u, (J.map (fun t => t.2.1)).pmf u = mU p u := fun u =>
        probDist_map_pmf_eq_mapPmf J (fun t => t.2.1) u
      have hmXU_eq : ∀ q, (J.map (fun t => (t.1, t.2.1))).pmf q = mXU p q := fun q =>
        probDist_map_pmf_eq_mapPmf J (fun t => (t.1, t.2.1)) q
      have hmYU_eq : ∀ q, (J.map (fun t => (t.2.2, t.2.1))).pmf q = mYU p q := fun q =>
        probDist_map_pmf_eq_mapPmf J (fun t => (t.2.2, t.2.1)) q
      have hmY_eq : ∀ y, (J.map (fun t => t.2.2)).pmf y = mY p y := fun y =>
        probDist_map_pmf_eq_mapPmf J (fun t => t.2.2) y
      refine ⟨?_, ?_, ?_, hmU_eq, hmXU_eq, hmYU_eq⟩
      · unfold mutualInfo shannonEntropy fIX
        simp_rw [hfstX, hsndX, hmXU_eq]
      · unfold mutualInfo shannonEntropy fIY
        simp_rw [hfstY, hsndY, hmYU_eq]
      · unfold klDivergence fKL
        simp_rw [hmY_eq]
    constructor
    · rintro ⟨hp, hX, hMC, hac, hR', hP'⟩
      have hmc' := (isMarkovChain_iff_poly (probDistOfSimplex p hp)).mp hMC
      have ⟨h1, h2, h3, hU, hXU, hYU⟩ := hmi_eq hp
      have hmc_s : ∀ x u y, p (x, u, y) * mU p u = mXU p (x, u) * mYU p (y, u) := fun x u y => by
        rw [← hU, ← hXU, ← hYU]; exact hmc' x u y
      refine ⟨⟨⟨⟨⟨hp, congrArg ProbDist.pmf hX⟩, hac⟩, hmc_s⟩, ?_⟩, ?_⟩
      · change fIX p ≤ R; linarith
      · change fKL p + max (fIY p - (R + Rc)) 0 ≤ Pper; rw [← h2, ← h3]; exact hP'
    · rintro ⟨⟨⟨⟨⟨hp, hX⟩, hac⟩, hmc_s⟩, hR'⟩, hP'⟩
      have ⟨h1, h2, h3, hU, hXU, hYU⟩ := hmi_eq hp
      have hmc'' : IsMarkovChain (probDistOfSimplex p hp) := by
        rw [isMarkovChain_iff_poly]; intro x u y
        rw [hU, hXU, hYU]; exact hmc_s x u y
      refine ⟨hp, ?_, hmc'', hac, ?_, ?_⟩
      · cases P; dsimp only at hX; unfold ProbDist.map; congr
      · change fIX p ≤ R at hR'; linarith
      · change fKL p + max (fIY p - (R + Rc)) 0 ≤ Pper at hP'; rw [h2, h3]; exact hP'
  rw [heq]
  -- Closed subsets of a compact space `S0` via `IsCompact.of_isClosed_subset` / `ContinuousOn.preimage_isClosed_of_isClosed`
  have hS0_closed : IsClosed S0 := hS0_compact.isClosed
  have h1 : IsClosed (S0 ∩ { p | fIX p ≤ R }) := by
    have := hfIX_cont.preimage_isClosed_of_isClosed hS0_closed (isClosed_Iic (a := R))
    simpa [Set.preimage, Set.Iic] using this
  have h2 : IsClosed (S0 ∩ { p | fKL p + max (fIY p - (R + Rc)) 0 ≤ Pper }) := by
    have := hfP_cont.preimage_isClosed_of_isClosed hS0_closed (isClosed_Iic (a := Pper))
    simpa [Set.preimage, Set.Iic] using this
  have hEq2 : S0 ∩ { p | fIX p ≤ R } ∩ { p | fKL p + max (fIY p - (R + Rc)) 0 ≤ Pper } =
      (S0 ∩ { p | fIX p ≤ R }) ∩ (S0 ∩ { p | fKL p + max (fIY p - (R + Rc)) 0 ≤ Pper }) := by
    ext p; simp; tauto
  rw [hEq2]
  exact hS0_compact.of_isClosed_subset (h1.inter h2) (fun p hp => hp.1.1)

/-- Attainment of the minimum in Theorem 2 (`eq:dms-rkl`). -/
theorem dmsRklOpt_attained {α : Type*} [Fintype α] (P : ProbDist α) (d : α → α → ℝ)
    {R Rc Pper : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper) :
    ∃ J : ProbDist (α × Fin (2 * Fintype.card α + 1) × α),
      DmsRklFeasible P R Rc Pper J ∧
      expectDist J (fun t => d t.1 t.2.2) = dmsRklOpt P d R Rc Pper := by
  let ι := α × Fin (2 * Fintype.card α + 1) × α
  let obj : (ι → ℝ) → ℝ := fun p => ∑ t : ι, p t * d t.1 t.2.2
  have hobj_cont : Continuous obj :=
    cont_finset_sum Finset.univ fun t _ => (continuous_apply t).mul continuous_const
  obtain ⟨J0, hJ0⟩ := dmsRklFeasible_nonempty P hR hRc hP
  have hne : (dmsRklFeasibleSet P R Rc Pper).Nonempty :=
    ⟨J0.pmf, ⟨J0.nonneg, J0.sum_one⟩, hJ0⟩
  obtain ⟨pstar, hpstar_mem, hpstar_min⟩ :=
    (isCompact_dmsRklFeasibleSet P R Rc Pper).exists_isMinOn hne hobj_cont.continuousOn
  obtain ⟨hp_simp, hfeas⟩ := hpstar_mem
  refine ⟨probDistOfSimplex pstar hp_simp, hfeas, ?_⟩
  unfold dmsRklOpt
  apply le_antisymm
  · refine le_csInf ⟨obj pstar, probDistOfSimplex pstar hp_simp, hfeas, rfl⟩ ?_
    rintro val ⟨J, hJ, rfl⟩
    exact hpstar_min ⟨⟨J.nonneg, J.sum_one⟩, hJ⟩
  · exact csInf_le ⟨obj pstar, fun val ⟨J, hJ, hv⟩ => hv ▸ hpstar_min ⟨⟨J.nonneg, J.sum_one⟩, hJ⟩⟩
      ⟨probDistOfSimplex pstar hp_simp, hfeas, rfl⟩

/-! ### 3. Theorem 2 (`thm:dms-rkl`) Full Operational Converse -/

private lemma absCont_timeShare_Y {α L : Type*} [Fintype α] [Fintype L]
    {n : ℕ} [Nonempty (Fin n)] (P : ProbDist α)
    (J : ProbDist ((Fin n → α) × L × (Fin n → α)))
    (hac : AbsCont (J.map (fun t => t.2.2)) (iidDist P n)) :
    AbsCont (((J.prod (ProbDist.uniform (α := Fin n))).map
      (fun p => (p.1.1 p.2, (p.1.2.1, p.2), p.1.2.2 p.2))).map (fun t => t.2.2)) P := by
  intro y hPy
  rw [map_comp_eq]; unfold ProbDist.map; dsimp only [Function.comp_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hy : p.1.2.2 p.2 = y
  · rw [ite_eq_left hy]
    have hiid0 : (iidDist P n).pmf p.1.2.2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p.2) (hy.symm ▸ hPy)
    have hout0 : (J.map (fun t => t.2.2)).pmf p.1.2.2 = 0 := hac _ hiid0
    have hj0 : J.pmf p.1 = 0 := by
      have hle : J.pmf p.1 ≤ (J.map (fun t => t.2.2)).pmf p.1.2.2 := by
        unfold ProbDist.map; dsimp only
        have h1 : J.pmf p.1 ≤ ∑ t, if t.2.2 = p.1.2.2 then J.pmf t else 0 := by
          calc J.pmf p.1
              = if p.1.2.2 = p.1.2.2 then J.pmf p.1 else 0 := by simp
            _ ≤ ∑ t, if t.2.2 = p.1.2.2 then J.pmf t else 0 :=
                Finset.single_le_sum (f := fun t => if t.2.2 = p.1.2.2 then J.pmf t else 0)
                  (fun t _ => by split_ifs <;> [exact J.nonneg t; exact le_rfl])
                  (Finset.mem_univ p.1)
        exact h1.trans (Finset.sum_le_sum fun t _ => by by_cases h : t.2.2 = p.1.2.2 <;> simp [h])
      exact le_antisymm (hle.trans hout0.le) (J.nonneg p.1)
    change J.pmf p.1 * _ = 0
    rw [hj0, zero_mul]
  · exact ite_eq_right hy

private lemma dms_rkl_converse_of_single_letter {α : Type*} {U : Type} [Fintype α] [Fintype U]
    (P : ProbDist α) (d : α → α → ℝ) {R Rc Pn Dval : ℝ}
    (hCara : CitedCaratheodory α d)
    (Jt : ProbDist (α × U × α))
    (hX_t : Jt.map (fun t => t.1) = P)
    (hMC_t : IsMarkovChain Jt)
    (hIX_t : mutualInfo (Jt.map (fun t => (t.1, t.2.1))) ≤ R)
    (hP_t : klDivergence (Jt.map (fun t => t.2.2)) P +
      max (mutualInfo (Jt.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 ≤ Pn)
    (hd_t : expectDist Jt (fun t => d t.1 t.2.2) = Dval)
    (hac_t : AbsCont (Jt.map (fun t => t.2.2)) P) :
    ∃ p : α × Fin (2 * Fintype.card α + 1) × α → ℝ,
      p ∈ dmsRklFeasibleSet P R Rc Pn ∧
      (∑ t, p t * d t.1 t.2.2) = Dval := by
  obtain ⟨J', hMC', hX', hY', hIX', hIY', hd'⟩ := hCara.reduce (U := U) Jt hMC_t
  have hac' : AbsCont (J'.map (fun t => t.2.2)) P := by rw [hY']; exact hac_t
  have hfeas' : DmsRklFeasible P R Rc Pn J' :=
    ⟨hX'.trans hX_t, hMC', hac', by rwa [hIX'], by rwa [hY', hIY']⟩
  have hJ'eq : probDistOfSimplex J'.pmf ⟨J'.nonneg, J'.sum_one⟩ = J' := by
    cases J'; rfl
  refine ⟨J'.pmf, ⟨⟨J'.nonneg, J'.sum_one⟩, hJ'eq.symm ▸ hfeas'⟩, ?_⟩
  change expectDist J' (fun t => d t.1 t.2.2) = Dval
  rw [hd', hd_t]

private lemma dms_rkl_converse_single_joint {α : Type*} {L : Type} [Fintype α] [Fintype L]
    (P : ProbDist α) (d : α → α → ℝ) {n : ℕ} {R Rc Pn : ℝ}
    (hCara : CitedCaratheodory α d)
    (J : ProbDist ((Fin (n + 1) → α) × L × (Fin (n + 1) → α)))
    (hX : J.map (fun t => t.1) = iidDist P (n + 1))
    (hMC : IsMarkovChain J)
    (hIX : mutualInfo (J.map (fun t => (t.1, t.2.1))) ≤ ((n + 1 : ℕ) : ℝ) * R)
    (hIY : mutualInfo (J.map (fun t => (t.2.2, t.2.1))) ≤ ((n + 1 : ℕ) : ℝ) * (R + Rc))
    (hac : AbsCont (J.map (fun t => t.2.2)) (iidDist P (n + 1)))
    (hPn : (1 / ((n + 1 : ℕ) : ℝ)) * klDivergence (J.map (fun t => t.2.2)) (iidDist P (n + 1)) ≤ Pn) :
    ∃ p : α × Fin (2 * Fintype.card α + 1) × α → ℝ,
      p ∈ dmsRklFeasibleSet P R Rc Pn ∧
      (∑ t, p t * d t.1 t.2.2) =
        (1 / ((n + 1 : ℕ) : ℝ)) * expectDist J (fun t => ∑ i : Fin (n + 1), d (t.1 i) (t.2.2 i)) := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hKL_le : klDivergence (J.map (fun t => t.2.2)) (iidDist P (n + 1)) ≤ ((n + 1 : ℕ) : ℝ) * Pn := by
    have hm := mul_le_mul_of_nonneg_left hPn hn_pos.le
    have heq : ((n + 1 : ℕ) : ℝ) * ((1 / ((n + 1 : ℕ) : ℝ)) *
        klDivergence (J.map (fun t => t.2.2)) (iidDist P (n + 1))) =
        klDivergence (J.map (fun t => t.2.2)) (iidDist P (n + 1)) := by
      field_simp [ne_of_gt hn_pos]
    linarith
  have hconv := thm_dms_rkl_converse (Nat.succ_pos n) P J d hX hMC hIX hIY hKL_le hac
  exact dms_rkl_converse_of_single_letter P d hCara _ hconv.1 hconv.2.1 hconv.2.2.1
    hconv.2.2.2.1 hconv.2.2.2.2 (@absCont_timeShare_Y α L _ _ (n + 1) ⟨⟨0, Nat.succ_pos n⟩⟩ P J hac)

/-- **Theorem 2 (`thm:dms-rkl`, full operational converse):**
Assuming `CitedCaratheodory α d`, for any `R, R_c, P ≥ 0`, every achievable distortion `D` under
normalized reverse KL (`dmsPerRKL`) satisfies `dmsRklOpt P d R Rc P ≤ D`.
Hence `(dmsRklOpt P d R Rc P : EReal) ≤ dmsDStar P d (dmsPerRKL P) R Rc ⊤ hRc P`. -/
theorem thm_dms_rkl_operational_converse {α : Type*} [Fintype α] (P : ProbDist α)
    (d : α → α → ℝ) {R Rc Pper : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper)
    (hCara : CitedCaratheodory α d) :
    (dmsRklOpt P d R Rc Pper : EReal) ≤ dmsDStar P d (dmsPerRKL P) R Rc ⊤ hRc Pper := by
  unfold dmsDStar
  refine le_sInf ?_
  rintro x ⟨D, rfl, C, hD_lim, hP_lim⟩
  have hseq : ∀ k : ℕ, ∃ p : α × Fin (2 * Fintype.card α + 1) × α → ℝ,
      p ∈ dmsRklFeasibleSet P R Rc (Pper + 1 / ((k + 1 : ℕ) : ℝ)) ∧
      (∑ t, p t * d t.1 t.2.2) ≤ D + 1 / ((k + 1 : ℕ) : ℝ) := fun k => by
    have hε : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨n, hDn, hPn⟩ := ((eventually_le_of_limsup_le hε hD_lim).and
      (eventually_le_of_limsup_le hε hP_lim)).exists
    have hDn_r : (C n).distortion P d hRc ≤ D + 1 / ((k + 1 : ℕ) : ℝ) :=
      EReal.coe_le_coe_iff.mp hDn
    unfold dmsPerRKL at hPn
    have hac : AbsCont ((C n).outputDist P hRc) (iidDist P (n + 1)) := by
      by_contra hnac
      rw [ite_eq_right hnac] at hPn
      exact not_lt_of_ge hPn (EReal.coe_lt_top _)
    rw [ite_eq_left hac] at hPn
    have hPn_r : (1 / ((n + 1 : ℕ) : ℝ)) * klDivergence ((C n).outputDist P hRc) (iidDist P (n + 1)) ≤
        Pper + 1 / ((k + 1 : ℕ) : ℝ) := EReal.coe_le_coe_iff.mp hPn
    obtain ⟨p, hp_f, hp_d⟩ := dms_rkl_converse_single_joint P d hCara ((C n).jointLaw P hRc)
      ((C n).marginal_X P hRc) ((C n).isMarkovChain P hRc)
      ((C n).mutualInfo_X_le P hR hRc) ((C n).mutualInfo_Y_le P hR hRc) hac hPn_r
    exact ⟨p, hp_f, hp_d.symm ▸ hDn_r⟩
  choose p hp_feas hp_dist using hseq
  -- All `p k` lie in the compact set `dmsRklFeasibleSet P R Rc (Pper + 1)`
  have hp_in : ∀ k : ℕ, p k ∈ dmsRklFeasibleSet P R Rc (Pper + 1) := fun k => by
    obtain ⟨hp_s, h1, h2, h3, h4, h5⟩ := hp_feas k
    have hle1 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity)
    exact ⟨hp_s, h1, h2, h3, h4, by linarith⟩
  -- Extract a convergent subsequence `p (φ j) → p*`
  obtain ⟨pstar, hpstar_in, φ, hφ_mono, hp_tend⟩ :=
    (isCompact_dmsRklFeasibleSet P R Rc (Pper + 1)).tendsto_subseq hp_in
  -- Show `pstar ∈ dmsRklFeasibleSet P R Rc Pper` by closedness of each `dmsRklFeasibleSet P R Rc (Pper + ε)`
  have hpstar_feas : pstar ∈ dmsRklFeasibleSet P R Rc Pper := by
    obtain ⟨hp_s, h1, h2, h3, h4, _⟩ := hpstar_in
    refine ⟨hp_s, h1, h2, h3, h4, ?_⟩
    -- For every `m : ℕ`, eventually `φ j ≥ m`, so `p (φ j) ∈ dmsRklFeasibleSet P R Rc (Pper + 1/(m+1))`
    have hbound : ∀ m : ℕ,
        klDivergence ((probDistOfSimplex pstar hp_s).map (fun t => t.2.2)) P +
          max (mutualInfo ((probDistOfSimplex pstar hp_s).map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 ≤
        Pper + 1 / ((m + 1 : ℕ) : ℝ) := fun m => by
      have hev : ∀ᶠ j in atTop, p (φ j) ∈ dmsRklFeasibleSet P R Rc (Pper + 1 / ((m + 1 : ℕ) : ℝ)) := by
        refine (hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop m)).mono fun j hj => ?_
        obtain ⟨hps, ha, hb, hc, hd, he⟩ := hp_feas (φ j)
        have hle : (1 : ℝ) / ((φ j + 1 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj)
        exact ⟨hps, ha, hb, hc, hd, by linarith⟩
      have hmem := (isCompact_dmsRklFeasibleSet P R Rc (Pper + 1 / ((m + 1 : ℕ) : ℝ))).isClosed.mem_of_tendsto
        hp_tend hev
      obtain ⟨_, _, _, _, _, h5⟩ := hmem
      exact h5
    have ht0 : Tendsto (fun m : ℕ => Pper + 1 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 Pper) := by
      have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h1 := tendsto_const_nhds (x := Pper).add h0
      rwa [add_zero] at h1
    exact ge_of_tendsto ht0 (Eventually.of_forall hbound)
  -- Distortion limit: `∑ t, pstar t * d t.1 t.2.2 ≤ D`
  have hobj_cont : Continuous (fun q : α × Fin (2 * Fintype.card α + 1) × α → ℝ =>
      ∑ t, q t * d t.1 t.2.2) :=
    cont_finset_sum Finset.univ fun t _ => (continuous_apply t).mul continuous_const
  have hobj_tend : Tendsto (fun j => ∑ t, p (φ j) t * d t.1 t.2.2) atTop
      (𝓝 (∑ t, pstar t * d t.1 t.2.2)) := (hobj_cont.tendsto pstar).comp hp_tend
  have hD_tend : Tendsto (fun j : ℕ => D + 1 / ((φ j + 1 : ℕ) : ℝ)) atTop (𝓝 D) := by
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h1 := tendsto_const_nhds (x := D).add (h0.comp hφ_mono.tendsto_atTop)
    rwa [add_zero] at h1
  have hdist_le : (∑ t, pstar t * d t.1 t.2.2) ≤ D :=
    le_of_tendsto_of_tendsto hobj_tend hD_tend (Eventually.of_forall fun j => hp_dist (φ j))
  obtain ⟨hp_s, hfeas_star⟩ := hpstar_feas
  have hopt_le : dmsRklOpt P d R Rc Pper ≤ ∑ t, pstar t * d t.1 t.2.2 := by
    obtain ⟨Jopt, hJopt, hJopt_eq⟩ := dmsRklOpt_attained P d hR hRc hP
    rw [← hJopt_eq]
    unfold dmsRklOpt at hJopt_eq
    rw [hJopt_eq]
    have hbdd : BddBelow { val : ℝ | ∃ J : ProbDist (α × Fin (2 * Fintype.card α + 1) × α),
        DmsRklFeasible P R Rc Pper J ∧ val = expectDist J (fun t => d t.1 t.2.2) } := by
      obtain ⟨p0, hp0, hmin⟩ := (isCompact_dmsRklFeasibleSet P R Rc Pper).exists_isMinOn
        ⟨pstar, hp_s, hfeas_star⟩ hobj_cont.continuousOn
      exact ⟨∑ t, p0 t * d t.1 t.2.2, fun val ⟨J, hJ, hv⟩ => hv ▸ hmin ⟨⟨J.nonneg, J.sum_one⟩, hJ⟩⟩
    exact csInf_le hbdd ⟨probDistOfSimplex pstar hp_s, hfeas_star, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hopt_le.trans hdist_le)

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness

