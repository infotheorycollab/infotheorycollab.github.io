import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.ChannelAnalytics
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.ThreeMessage
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Converse

/-!
# Three-Message Lower Bound (Lemma 1), BZH Upper Bound (Lemma 3), and Anytime Converses

This module proves:
1. **Lemma 1** (`lem_three_msg`): `P_f(n, 3) ≥ c_q * 2^(-n * F₃(q))` for all `n ≥ 1`.
2. **Lemma 3** (`lem_bzh_bound`): `E_f(q, R) ≤ E_BZH(q, R)` for all `R ∈ (0, C)`.
3. **Theorem 1(i) converse** (`anytime_feedback_converse`): Any feedback-achievable
   anytime reliability `α` at positive rate satisfies `α ≤ F₃(q)`, hence `C_any(α) = 0`
   for all `α > F₃(q)`.
4. **Theorem 1(ii) converse** (`anytime_nofeedback_converse`): Any no-feedback-achievable
   anytime reliability `α` at positive rate satisfies `α ≤ D(q) / 2`, hence
   `C_any^nf(α) = 0` for all `α > D(q) / 2`.
-/

namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport

open Real
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-! ### 1. Lemma 1: Three-Message Feedback Error Lower Bound -/

/-- **Lemma 1** (`lem:three-msg`): For every `q ∈ (0, 1/2)`, there exists `c_q > 0`
such that `P_f(n, 3) ≥ c_q * 2^(-n * F₃(q))` for every `n ≥ 1`. -/
theorem lem_three_msg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (2 : ℝ) ^ (-(n : ℝ) * F3_bsc q) ≤ P_f q n 3 := by
  refine ⟨threeMsgConst q, threeMsgConst_pos hq0 hq1, fun n _ => ?_⟩
  exact three_msg_lower_bound hq0 hq1 n

/-! ### 2. Lemma 3: BZH Straight-Line Upper Bound -/

/-- **Lemma 3** (`lem:bzh-bound`): For every `q ∈ (0, 1/2)` and every `R ∈ (0, C(q))`,
`E_f(q, R) ≤ E_BZH(q, R)`. -/
theorem lem_bzh_bound {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hR0 : 0 < R) (hRC : R < C_bsc q) :
    E_f_bsc q R ≤ E_BZH_bsc q R := by
  unfold E_f_bsc E_BZH_bsc P_f
  rw [if_neg hR0.ne']
  -- Show limsup ≤ tangentBound q R by showing limsup ≤ tangentBound q R + ε for all ε > 0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hconv := bsc_feedback_converse hq0 hq1 hR0 hRC hε
  -- Also need IsCoboundedUnder (· ≤ ·) to apply limsup_le_of_le
  have hcb : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ => -log2 (minAvgErrorProb q n (msgCount n R)) / (n : ℝ)) := by
    refine ⟨0, fun b hb => ?_⟩
    obtain ⟨n, hn, hnb⟩ := ((Filter.eventually_ge_atTop 1).and hb).exists
    refine le_trans ?_ hnb
    have hnn' : 0 ≤ minAvgErrorProb q n (msgCount n R) :=
      minAvgErrorProb_nonneg hq0.le (by linarith)
    have hle1' : minAvgErrorProb q n (msgCount n R) ≤ 1 := by
      have hm : 0 < msgCount n R := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
      let enc : FeedbackEncoder (msgCount n R) n := fun _ _ _ => false
      let dec : Decoder (msgCount n R) n := fun _ => ⟨0, hm⟩
      have h1 : minAvgErrorProb q n (msgCount n R) ≤ avgErrorProb q enc dec :=
        csInf_le ⟨0, fun e ⟨e', d', he⟩ => he ▸ avgErrorProb_nonneg hq0.le (by linarith) e' d'⟩
          ⟨enc, dec, rfl⟩
      have h2 : avgErrorProb q enc dec ≤ 1 := by
        unfold avgErrorProb
        have hsum : ∑ i : Fin (msgCount n R), ∑ y : Fin n → Bool,
            (if dec y ≠ i then bscProb q enc i y else 0) ≤ (msgCount n R : ℝ) := by
          calc ∑ i : Fin (msgCount n R), ∑ y : Fin n → Bool,
                (if dec y ≠ i then bscProb q enc i y else 0)
              ≤ ∑ i : Fin (msgCount n R), ∑ y : Fin n → Bool, bscProb q enc i y := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y _ => ?_
                split_ifs
                · exact le_rfl
                · exact bscProb_nonneg hq0.le (by linarith) enc i y
            _ = ∑ _i : Fin (msgCount n R), (1 : ℝ) := by
                simp_rw [sum_bscProb_eq_one]
            _ = (msgCount n R : ℝ) := by simp
        have hmpos : (0 : ℝ) < (msgCount n R : ℝ) := Nat.cast_pos.mpr hm
        calc (1 / (msgCount n R : ℝ)) * ∑ i : Fin (msgCount n R), ∑ y : Fin n → Bool,
              (if dec y ≠ i then bscProb q enc i y else 0)
            ≤ (1 / (msgCount n R : ℝ)) * (msgCount n R : ℝ) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 := one_div_mul_cancel hmpos.ne'
      exact h1.trans h2
    have hlog : log2 (minAvgErrorProb q n (msgCount n R)) ≤ 0 := by
      rcases eq_or_lt_of_le hnn' with h0 | hpos
      · rw [← h0]; simp [log2]
      · have := log2_le_log2 hpos hle1'; simpa using this
    exact div_nonneg (neg_nonneg.mpr hlog) (Nat.cast_nonneg n)
  exact Filter.limsup_le_of_le hcb hconv

/-! ### 3. Suffix Expurgation Helper for Anytime Converses -/

/-- Given an anytime code of rate `R > 0`, a horizon `n`, and `m ≤ k_n`, there exists
a deterministic suffix `s : Fin (k_n - m) → Bool` such that the induced `(n, 2^m)`
fixed-length feedback code on the first `m` bits has average block error at most
`∑_{i=1}^m perBitErrorProb q code i n`. -/
lemma exists_prefix_block_code {q R : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hR : 0 < R)
    (code : AnytimeFeedbackCode R) (n m : ℕ) (hm : m ≤ bitsAvailable R n) :
    ∃ (enc : FeedbackEncoder (2 ^ m) n) (dec : Decoder (2 ^ m) n),
      (code.IsNoFeedback → ∀ (j : Fin n) (i : Fin (2 ^ m)) (y₁ y₂ : Fin j → Bool),
        enc j i y₁ = enc j i y₂) ∧
      avgErrorProb q enc dec ≤
        ∑ idx : Fin m, perBitErrorProb hR.le q code (idx.1 + 1) n := by
  set k := bitsAvailable R n
  -- Equiv between `Fin k → Bool` and `(Fin m → Bool) × (Fin (k - m) → Bool)`
  let join : (Fin m → Bool) → (Fin (k - m) → Bool) → (Fin k → Bool) :=
    fun p s idx => if h : idx.1 < m then p ⟨idx.1, h⟩ else s ⟨idx.1 - m, by omega⟩
  -- Equiv between `Fin (2^m)` and `Fin m → Bool` via cardinality
  let bitsEquiv : Fin (2 ^ m) ≃ (Fin m → Bool) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin m → Bool) = 2 ^ m)).symm
  -- For each suffix `s : Fin (k - m) → Bool`, define the induced encoder and decoder
  let encS : (Fin (k - m) → Bool) → FeedbackEncoder (2 ^ m) n :=
    fun s j msg y_prev =>
      code.enc j.1 (finPrefix (bitsAvailable_mono hR.le j.2) (join (bitsEquiv msg) s)) y_prev
  let decS : Decoder (2 ^ m) n :=
    fun y => bitsEquiv.symm (fun i : Fin m => code.dec n y ⟨i.1, lt_of_lt_of_le i.2 hm⟩)
  -- The average over all suffixes `s` of `avgErrorProb q (encS s) decS` is ≤ ∑ perBitErrorProb
  have havg_le :
      (1 / (2 : ℝ) ^ (k - m)) * ∑ s : Fin (k - m) → Bool, avgErrorProb q (encS s) decS ≤
      ∑ idx : Fin m, perBitErrorProb hR.le q code (idx.1 + 1) n := by
    -- Bijection `(Fin m → Bool) × (Fin (k - m) → Bool) ≃ (Fin k → Bool)`
    let splitEquiv : (Fin m → Bool) × (Fin (k - m) → Bool) ≃ (Fin k → Bool) :=
      { toFun := fun ps => join ps.1 ps.2
        invFun := fun b => (fun i => b ⟨i.1, lt_of_lt_of_le i.2 hm⟩,
          fun i => b ⟨m + i.1, by omega⟩)
        left_inv := fun ⟨p, s⟩ => by
          ext i
          · simp [join, i.2]
          · simp only [join]
            have hnot : ¬ (m + i.1 < m) := by omega
            simp [hnot]
        right_inv := fun b => by
          ext i
          simp only [join]
          split_ifs with h
          · rfl
          · congr 1; apply Fin.ext; simp only; omega }
    have hprob_eq : ∀ (s : Fin (k - m) → Bool) (msg : Fin (2 ^ m)) (y : Fin n → Bool),
        bscProb q (encS s) msg y = anytimeBscProbPrefix hR.le q code n (join (bitsEquiv msg) s) y := by
      intro s msg y; rfl
    have hdec_iff : ∀ (msg : Fin (2 ^ m)) (y : Fin n → Bool),
        decS y ≠ msg ↔ ∃ idx : Fin m, code.dec n y ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩ ≠ bitsEquiv msg idx := by
      intro msg y
      constructor
      · intro hne
        by_contra hall
        push_neg at hall
        apply hne
        apply bitsEquiv.injective
        simp only [decS, Equiv.apply_symm_apply]
        ext idx; exact hall idx
      · rintro ⟨idx, hne⟩ heq
        apply hne
        have h := congr_arg (fun x => bitsEquiv x idx) heq
        simpa [decS] using h
    -- Rewrite LHS as sum over (p, s) via bitsEquiv and splitEquiv
    have hlhs :
        (1 / (2 : ℝ) ^ (k - m)) * ∑ s : Fin (k - m) → Bool, avgErrorProb q (encS s) decS =
        (1 / (2 : ℝ) ^ k) * ∑ b : Fin k → Bool, ∑ y : Fin n → Bool,
          if (∃ idx : Fin m, code.dec n y ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩ ≠ b ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩)
          then anytimeBscProbPrefix hR.le q code n b y else 0 := by
      unfold avgErrorProb
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc]
      have hpow : (1 / (2 : ℝ) ^ (k - m)) * (1 / ((2 ^ m : ℕ) : ℝ)) = 1 / (2 : ℝ) ^ k := by
        push_cast
        rw [one_div_mul_one_div, ← pow_add, Nat.sub_add_cancel hm]
      rw [hpow]
      congr 1
      rw [Finset.sum_comm]
      have hreidx :
          ∑ msg : Fin (2 ^ m), ∑ s : Fin (k - m) → Bool,
            ∑ y : Fin n → Bool, (if decS y ≠ msg then bscProb q (encS s) msg y else 0) =
          ∑ ps : (Fin m → Bool) × (Fin (k - m) → Bool),
            ∑ y : Fin n → Bool,
              if (∃ idx : Fin m, code.dec n y ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩ ≠ ps.1 idx)
              then anytimeBscProbPrefix hR.le q code n (join ps.1 ps.2) y else 0 := by
        rw [Fintype.sum_prod_type]
        rw [← Equiv.sum_comp bitsEquiv.symm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun y _ => ?_
        rw [hprob_eq, Equiv.apply_symm_apply]
        have hd := hdec_iff (bitsEquiv.symm p) y
        rw [Equiv.apply_symm_apply] at hd
        simp only [hd]
      rw [hreidx, ← Equiv.sum_comp splitEquiv]
      refine Finset.sum_congr rfl fun ps _ => Finset.sum_congr rfl fun y _ => ?_
      have hjoin_eq : ∀ idx : Fin m,
          splitEquiv ps ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩ = ps.1 idx := by
        intro idx; simp [splitEquiv, join, idx.2]
      have hiff : (∃ idx : Fin m, code.dec n y ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩ ≠ ps.1 idx) ↔
          (∃ idx : Fin m, code.dec n y ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩ ≠
            splitEquiv ps ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩) := by
        simp_rw [hjoin_eq]
      simp only [hiff]
      rfl
    rw [hlhs]
    -- Union bound over idx : Fin m
    have hunion : ∀ (b : Fin k → Bool) (y : Fin n → Bool),
        (if (∃ idx : Fin m, code.dec n y ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩ ≠ b ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩)
         then anytimeBscProbPrefix hR.le q code n b y else 0) ≤
        ∑ idx : Fin m,
          if (∃ h : idx.1 < k, code.dec n y ⟨idx.1, h⟩ ≠ b ⟨idx.1, h⟩)
          then anytimeBscProbPrefix hR.le q code n b y else 0 := by
      intro b y
      have hnn : 0 ≤ anytimeBscProbPrefix hR.le q code n b y := by
        unfold anytimeBscProbPrefix
        refine Finset.prod_nonneg fun j _ => ?_
        dsimp only
        split_ifs <;> linarith
      split_ifs with hex
      · rcases hex with ⟨idx₀, hne⟩
        calc anytimeBscProbPrefix hR.le q code n b y
            = (if (∃ h : idx₀.1 < k, code.dec n y ⟨idx₀.1, h⟩ ≠ b ⟨idx₀.1, h⟩)
               then anytimeBscProbPrefix hR.le q code n b y else 0) := by
              rw [if_pos ⟨lt_of_lt_of_le idx₀.2 hm, hne⟩]
          _ ≤ ∑ idx : Fin m,
                if (∃ h : idx.1 < k, code.dec n y ⟨idx.1, h⟩ ≠ b ⟨idx.1, h⟩)
                then anytimeBscProbPrefix hR.le q code n b y else 0 := by
              refine Finset.single_le_sum (f := fun idx : Fin m =>
                if (∃ h : idx.1 < k, code.dec n y ⟨idx.1, h⟩ ≠ b ⟨idx.1, h⟩)
                then anytimeBscProbPrefix hR.le q code n b y else 0) ?_ (Finset.mem_univ idx₀)
              intro idx _
              by_cases h : ∃ h' : idx.1 < k, code.dec n y ⟨idx.1, h'⟩ ≠ b ⟨idx.1, h'⟩
              · rw [if_pos h]; exact hnn
              · rw [if_neg h]
      · exact Finset.sum_nonneg fun idx _ => by
          by_cases h : ∃ h' : idx.1 < k, code.dec n y ⟨idx.1, h'⟩ ≠ b ⟨idx.1, h'⟩
          · rw [if_pos h]; exact hnn
          · rw [if_neg h]
    calc (1 / (2 : ℝ) ^ k) * ∑ b : Fin k → Bool, ∑ y : Fin n → Bool,
          (if (∃ idx : Fin m, code.dec n y ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩ ≠ b ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩)
           then anytimeBscProbPrefix hR.le q code n b y else 0)
        ≤ (1 / (2 : ℝ) ^ k) * ∑ b : Fin k → Bool, ∑ y : Fin n → Bool,
            ∑ idx : Fin m,
              (if (∃ h : idx.1 < k, code.dec n y ⟨idx.1, h⟩ ≠ b ⟨idx.1, h⟩)
               then anytimeBscProbPrefix hR.le q code n b y else 0) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun y _ => hunion b y)
            (by positivity)
      _ = ∑ idx : Fin m, perBitErrorProb hR.le q code (idx.1 + 1) n := by
          unfold perBitErrorProb
          simp_rw [Nat.add_sub_cancel, ← Finset.mul_sum]
          congr 1
          calc ∑ b : Fin k → Bool, ∑ y : Fin n → Bool, ∑ idx : Fin m,
                (if (∃ h : idx.1 < k, code.dec n y ⟨idx.1, h⟩ ≠ b ⟨idx.1, h⟩)
                 then anytimeBscProbPrefix hR.le q code n b y else 0)
              = ∑ b : Fin k → Bool, ∑ idx : Fin m, ∑ y : Fin n → Bool,
                (if (∃ h : idx.1 < k, code.dec n y ⟨idx.1, h⟩ ≠ b ⟨idx.1, h⟩)
                 then anytimeBscProbPrefix hR.le q code n b y else 0) :=
                Finset.sum_congr rfl fun b _ => Finset.sum_comm
            _ = ∑ idx : Fin m, ∑ b : Fin k → Bool, ∑ y : Fin n → Bool,
                (if (∃ h : idx.1 < k, code.dec n y ⟨idx.1, h⟩ ≠ b ⟨idx.1, h⟩)
                 then anytimeBscProbPrefix hR.le q code n b y else 0) := Finset.sum_comm
  -- By pigeonhole (minimum ≤ average), some suffix `s*` achieves ≤ RHS
  have hne : (Finset.univ : Finset (Fin (k - m) → Bool)).Nonempty := Finset.univ_nonempty
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_min_image Finset.univ (fun s => avgErrorProb q (encS s) decS) hne
  have hmin_le : avgErrorProb q (encS s₀) decS ≤
      (1 / (2 : ℝ) ^ (k - m)) * ∑ s : Fin (k - m) → Bool, avgErrorProb q (encS s) decS := by
    have hsum_ge : ((2 : ℝ) ^ (k - m)) * avgErrorProb q (encS s₀) decS ≤
        ∑ s : Fin (k - m) → Bool, avgErrorProb q (encS s) decS := by
      calc ((2 : ℝ) ^ (k - m)) * avgErrorProb q (encS s₀) decS
          = ∑ _s : Fin (k - m) → Bool, avgErrorProb q (encS s₀) decS := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
        _ ≤ ∑ s : Fin (k - m) → Bool, avgErrorProb q (encS s) decS :=
            Finset.sum_le_sum fun s _ => hs₀ s (Finset.mem_univ s)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - m) := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hpos]
    exact hsum_ge
  refine ⟨encS s₀, decS, fun hnf j msg y₁ y₂ => hnf j.1 _ y₁ y₂, hmin_le.trans havg_le⟩

/-! ### 4. Theorem 1(i) Converse: Feedback Zero-Rate Ceiling `α ≤ F₃(q)` -/

/-- **Theorem 1(i) converse**: If rate `R > 0` is achievable with feedback at anytime
reliability `α > 0`, then `α ≤ F₃(q)`. -/
theorem anytime_feedback_converse {q R α : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hach : IsAnytimeAchievable q R α) :
    α ≤ F3_bsc q := by
  rcases hach with ⟨hR, hα, code, K, hK, hbound⟩
  obtain ⟨c, hc0, h3lb⟩ := lem_three_msg hq0 hq1
  set s2 := arrivalTime R 2
  -- For every n ≥ max 1 s2, construct a 3-message feedback code of length n with error ≤ (8/3) K 2^(-α(n - s2))
  have hstep : ∀ n : ℕ, max 1 s2 ≤ n →
      c * (2 : ℝ) ^ (-(n : ℝ) * F3_bsc q) ≤
        (8 / 3 : ℝ) * K * (2 : ℝ) ^ (-α * ((n - s2 : ℕ) : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hns2 : s2 ≤ n := le_trans (le_max_right _ _) hn
    have h2le : 2 ≤ bitsAvailable R n := (arrivalTime_le_iff hR).mp hns2
    obtain ⟨enc4, dec4, _, herr4⟩ := exists_prefix_block_code hq0.le (by linarith) hR code n 2 h2le
    -- Restrict enc4, dec4 from 4 messages to 3 messages {0, 1, 2}
    let emb : Fin 3 → Fin (2 ^ 2) := fun i => ⟨i.1, by omega⟩
    let enc3 : FeedbackEncoder 3 n := fun j i y_prev => enc4 j (emb i) y_prev
    let dec3 : Decoder 3 n := fun y =>
      let m := dec4 y
      if h : m.1 < 3 then ⟨m.1, h⟩ else 0
    have herr3_le : avgErrorProb q enc3 dec3 ≤ (4 / 3 : ℝ) * avgErrorProb q enc4 dec4 := by
      unfold avgErrorProb
      have hsum : ∑ i : Fin 3, ∑ y : Fin n → Bool, (if dec3 y ≠ i then bscProb q enc3 i y else 0) ≤
          ∑ i : Fin (2 ^ 2), ∑ y : Fin n → Bool, (if dec4 y ≠ i then bscProb q enc4 i y else 0) := by
        have h3_le : ∀ i : Fin 3,
            ∑ y : Fin n → Bool, (if dec3 y ≠ i then bscProb q enc3 i y else 0) ≤
            ∑ y : Fin n → Bool, (if dec4 y ≠ emb i then bscProb q enc4 (emb i) y else 0) := by
          intro i
          refine Finset.sum_le_sum fun y _ => ?_
          have hprob : bscProb q enc3 i y = bscProb q enc4 (emb i) y := rfl
          rw [hprob]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h1
            have h2' : dec4 y = emb i := not_not.mp h2
            simp only [dec3, h2', emb, i.2, ↓reduceDIte, Fin.eta]
          · exact bscProb_nonneg hq0.le (by linarith) enc4 (emb i) y
          · exact le_rfl
        calc ∑ i : Fin 3, ∑ y : Fin n → Bool, (if dec3 y ≠ i then bscProb q enc3 i y else 0)
            ≤ ∑ i : Fin 3, ∑ y : Fin n → Bool, (if dec4 y ≠ emb i then bscProb q enc4 (emb i) y else 0) :=
              Finset.sum_le_sum fun i _ => h3_le i
          _ ≤ ∑ i : Fin (2 ^ 2), ∑ y : Fin n → Bool, (if dec4 y ≠ i then bscProb q enc4 i y else 0) := by
              have hfin : ∑ i : Fin 3, (fun j : Fin (2 ^ 2) =>
                  ∑ y : Fin n → Bool, (if dec4 y ≠ j then bscProb q enc4 j y else 0)) (emb i) ≤
                ∑ j : Fin (2 ^ 2),
                  ∑ y : Fin n → Bool, (if dec4 y ≠ j then bscProb q enc4 j y else 0) := by
                have hinj : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using h)
                rw [← Finset.sum_image (f := fun j : Fin (2 ^ 2) =>
                    ∑ y : Fin n → Bool, (if dec4 y ≠ j then bscProb q enc4 j y else 0))
                    (fun a _ b _ h => hinj h)]
                refine Finset.sum_le_univ_sum_of_nonneg fun j =>
                  Finset.sum_nonneg fun y _ => by
                    split_ifs
                    · exact bscProb_nonneg hq0.le (by linarith) enc4 j y
                    · exact le_rfl
              exact hfin
      have h1 : (1 / (3 : ℝ)) * ∑ i : Fin 3, ∑ y : Fin n → Bool,
            (if dec3 y ≠ i then bscProb q enc3 i y else 0) ≤
          (1 / (3 : ℝ)) * ∑ i : Fin (2 ^ 2), ∑ y : Fin n → Bool,
            (if dec4 y ≠ i then bscProb q enc4 i y else 0) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      have hcast : ((2 ^ 2 : ℕ) : ℝ) = 4 := by norm_num
      rw [hcast]
      linarith
    have hsum2 : ∑ idx : Fin 2, perBitErrorProb hR.le q code (idx.1 + 1) n ≤
        2 * K * (2 : ℝ) ^ (-α * ((n - s2 : ℕ) : ℝ)) := by
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one]
      have hs1_le : arrivalTime R 1 ≤ s2 := by
        unfold arrivalTime s2
        exact Nat.ceil_mono (div_le_div_of_nonneg_right (by norm_num) hR.le)
      have hb1 := hbound 1 n (by omega) (le_trans hs1_le hns2)
      have hb2 := hbound 2 n (by omega) hns2
      have hexp : (2 : ℝ) ^ (-α * ((n - arrivalTime R 1 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-α * ((n - s2 : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hsub : (n - s2 : ℕ) ≤ n - arrivalTime R 1 := Nat.sub_le_sub_left hs1_le n
        have : ((n - s2 : ℕ) : ℝ) ≤ ((n - arrivalTime R 1 : ℕ) : ℝ) := Nat.cast_le.mpr hsub
        nlinarith
      nlinarith
    have hpf : P_f q n 3 ≤ avgErrorProb q enc3 dec3 :=
      csInf_le ⟨0, fun e ⟨e', d', he⟩ => he ▸ avgErrorProb_nonneg hq0.le (by linarith) e' d'⟩
        ⟨enc3, dec3, rfl⟩
    calc c * (2 : ℝ) ^ (-(n : ℝ) * F3_bsc q)
        ≤ P_f q n 3 := h3lb n hn1
      _ ≤ avgErrorProb q enc3 dec3 := hpf
      _ ≤ (4 / 3 : ℝ) * avgErrorProb q enc4 dec4 := herr3_le
      _ ≤ (4 / 3 : ℝ) * (2 * K * (2 : ℝ) ^ (-α * ((n - s2 : ℕ) : ℝ))) := by nlinarith
      _ = (8 / 3 : ℝ) * K * (2 : ℝ) ^ (-α * ((n - s2 : ℕ) : ℝ)) := by ring
  -- Take n → ∞ to conclude α ≤ F₃(q)
  by_contra hlt
  push_neg at hlt
  have hKpos : 0 < K := by
    have h := hstep (max 1 s2) le_rfl
    have hpos : 0 < c * (2 : ℝ) ^ (-((max 1 s2 : ℕ) : ℝ) * F3_bsc q) := by positivity
    by_contra hKle
    push_neg at hKle
    have hK0 : K = 0 := le_antisymm hKle hK
    rw [hK0] at h
    have h0 : (8 / 3 : ℝ) * 0 * (2 : ℝ) ^ (-α * ((max 1 s2 - s2 : ℕ) : ℝ)) = 0 := by ring
    linarith
  -- Choose n large enough that (8/3) K * 2^(α * s2) < c * 2^((α - F₃) * n)
  set C_ratio := (8 / 3 : ℝ) * K * (2 : ℝ) ^ (α * (s2 : ℝ)) / c
  have hCpos : 0 < C_ratio := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (log2 C_ratio / (α - F3_bsc q))
  set n := max (max 1 s2) N
  have hn_s2 : s2 ≤ n := le_trans (le_max_right 1 s2) (le_max_left _ _)
  have h := hstep n (le_max_left _ _)
  have hsub : ((n - s2 : ℕ) : ℝ) = (n : ℝ) - (s2 : ℝ) := Nat.cast_sub hn_s2
  rw [hsub] at h
  have hpow_split : (2 : ℝ) ^ (-α * ((n : ℝ) - (s2 : ℝ))) =
      (2 : ℝ) ^ (-(n : ℝ) * α) * (2 : ℝ) ^ (α * (s2 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [hpow_split] at h
  have hrearr : (2 : ℝ) ^ ((α - F3_bsc q) * (n : ℝ)) ≤ C_ratio := by
    have h1 : (2 : ℝ) ^ ((α - F3_bsc q) * (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * α) =
        (2 : ℝ) ^ (-(n : ℝ) * F3_bsc q) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) * α) := by positivity
    rw [le_div_iff₀ hc0]
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((n : ℝ) * α)))
    have hcancel1 : (2 : ℝ) ^ (-(n : ℝ) * F3_bsc q) * (2 : ℝ) ^ ((n : ℝ) * α) =
        (2 : ℝ) ^ ((α - F3_bsc q) * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hcancel2 : (2 : ℝ) ^ (-(n : ℝ) * α) * (2 : ℝ) ^ (α * (s2 : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * α) =
        (2 : ℝ) ^ (α * (s2 : ℝ)) := by
      calc (2 : ℝ) ^ (-(n : ℝ) * α) * (2 : ℝ) ^ (α * (s2 : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * α)
          = ((2 : ℝ) ^ (-(n : ℝ) * α) * (2 : ℝ) ^ ((n : ℝ) * α)) * (2 : ℝ) ^ (α * (s2 : ℝ)) := by ring
        _ = (2 : ℝ) ^ (α * (s2 : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; simp
    have hkey : c * (2 : ℝ) ^ ((α - F3_bsc q) * (n : ℝ)) ≤
        (8 / 3 : ℝ) * K * (2 : ℝ) ^ (α * (s2 : ℝ)) := by
      calc c * (2 : ℝ) ^ ((α - F3_bsc q) * (n : ℝ))
          = c * (2 : ℝ) ^ (-(n : ℝ) * F3_bsc q) * (2 : ℝ) ^ ((n : ℝ) * α) := by rw [← hcancel1]; ring
        _ ≤ (8 / 3 : ℝ) * K * ((2 : ℝ) ^ (-(n : ℝ) * α) * (2 : ℝ) ^ (α * (s2 : ℝ))) *
              (2 : ℝ) ^ ((n : ℝ) * α) := hmul
        _ = (8 / 3 : ℝ) * K * (2 : ℝ) ^ (α * (s2 : ℝ)) := by rw [mul_assoc, hcancel2]
    linarith
  have hlog := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hrearr
  rw [log2_two_rpow] at hlog
  have hn_ge_N : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hdiff : 0 < α - F3_bsc q := by linarith
  have hgt : log2 C_ratio < (α - F3_bsc q) * (n : ℝ) := by
    have := (div_lt_iff₀ hdiff).mp hN
    nlinarith
  linarith

/-! ### 5. Theorem 1(ii) Converse: No-Feedback Ceiling `α ≤ D(q) / 2` -/

/-- Plotkin average-distance bound: for `N ≥ 2` binary vectors of length `n`, there exists
a distinct pair `(i, j)` with Hamming distance `d(i, j) ≤ n * N / (2 * (N - 1))`. -/
lemma plotkin_min_hamming_dist {N n : ℕ} (hN : 2 ≤ N) (c : Fin N → Fin n → Bool) :
    ∃ i j : Fin N, i ≠ j ∧
      ((Finset.univ.filter fun t : Fin n => c i t ≠ c j t).card : ℝ) ≤
        (n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1)) := by
  -- Sum of Hamming distances over all ordered pairs (i, j) is ≤ n * N^2 / 2
  have hcoord : ∀ t : Fin n,
      ∑ i : Fin N, ∑ j : Fin N, (if c i t ≠ c j t then (1 : ℝ) else 0) ≤ (N : ℝ) ^ 2 / 2 := by
    intro t
    set a := ((Finset.univ.filter fun i : Fin N => c i t = true).card : ℝ)
    set b := ((Finset.univ.filter fun i : Fin N => c i t = false).card : ℝ)
    have hab : a + b = (N : ℝ) := by
      have hcard : (Finset.univ.filter fun i : Fin N => c i t = true).card +
          (Finset.univ.filter fun i : Fin N => c i t = false).card = N := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin N => c i t = true)
            (Finset.univ.filter fun i : Fin N => c i t = false) := by
          rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
        rw [← Finset.card_union_of_disjoint hdisj]
        have hunion : (Finset.univ.filter fun i : Fin N => c i t = true) ∪
            (Finset.univ.filter fun i : Fin N => c i t = false) = Finset.univ := by
          ext i; simp
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      simp only [a, b]
      exact_mod_cast hcard
    have hsum_eq : ∑ i : Fin N, ∑ j : Fin N, (if c i t ≠ c j t then (1 : ℝ) else 0) = 2 * a * b := by
      have hinner : ∀ i : Fin N,
          ∑ j : Fin N, (if c i t ≠ c j t then (1 : ℝ) else 0) =
            if c i t = true then b else a := by
        intro i
        cases hi : c i t
        · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq]
          simp only [a, Finset.sum_boole]
          congr 1; congr 1; ext j; cases c j t <;> simp
        · simp only [↓reduceIte, ne_eq]
          simp only [b, Finset.sum_boole]
          congr 1; congr 1; ext j; cases c j t <;> simp
      simp_rw [hinner]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hfilter_f : (Finset.univ.filter fun x : Fin N => ¬ c x t = true) =
          Finset.univ.filter fun x : Fin N => c x t = false := by
        ext x; simp
      rw [hfilter_f]
      change a * b + b * a = 2 * a * b
      ring
    rw [hsum_eq]
    nlinarith [sq_nonneg (a - b), hab]
  have htotal : ∑ i : Fin N, ∑ j : Fin N,
      ((Finset.univ.filter fun t : Fin n => c i t ≠ c j t).card : ℝ) ≤ (n : ℝ) * (N : ℝ) ^ 2 / 2 := by
    have hswap : ∑ i : Fin N, ∑ j : Fin N,
        ((Finset.univ.filter fun t : Fin n => c i t ≠ c j t).card : ℝ) =
      ∑ t : Fin n, ∑ i : Fin N, ∑ j : Fin N, (if c i t ≠ c j t then (1 : ℝ) else 0) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      calc ∑ i : Fin N, ∑ j : Fin N, ∑ t : Fin n, (if c i t ≠ c j t then (1 : ℝ) else 0)
          = ∑ i : Fin N, ∑ t : Fin n, ∑ j : Fin N, (if c i t ≠ c j t then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ t : Fin n, ∑ i : Fin N, ∑ j : Fin N, (if c i t ≠ c j t then (1 : ℝ) else 0) :=
            Finset.sum_comm
    rw [hswap]
    calc ∑ t : Fin n, ∑ i : Fin N, ∑ j : Fin N, (if c i t ≠ c j t then (1 : ℝ) else 0)
        ≤ ∑ _t : Fin n, ((N : ℝ) ^ 2 / 2) := Finset.sum_le_sum fun t _ => hcoord t
      _ = (n : ℝ) * (N : ℝ) ^ 2 / 2 := by simp; ring
  -- Restrict to off-diagonal pairs (diagonal contributes 0)
  let offDiag : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hoff_card : (offDiag.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    have hcard : offDiag.card = N * N - N := by
      have hdiag : (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2).card = N := by
        have heq : (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2) =
            Finset.univ.image (fun i : Fin N => (i, i)) := by
          ext ⟨a, b⟩; simp [eq_comm]
        rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      have hcompl : (Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2).card +
          (Finset.univ.filter fun p : Fin N × Fin N => ¬ p.1 = p.2).card =
          (Finset.univ : Finset (Fin N × Fin N)).card :=
        Finset.card_filter_add_card_filter_not _
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcompl
      have hoff_eq : offDiag = Finset.univ.filter fun p : Fin N × Fin N => ¬ p.1 = p.2 := rfl
      rw [hoff_eq]; omega
    rw [hcard, Nat.cast_sub (by nlinarith : N ≤ N * N)]
    push_cast; ring
  have hoff_ne : offDiag.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [offDiag]
  obtain ⟨⟨i₀, j₀⟩, hmem, hmin⟩ := Finset.exists_min_image offDiag
    (fun p => ((Finset.univ.filter fun t : Fin n => c p.1 t ≠ c p.2 t).card : ℝ)) hoff_ne
  refine ⟨i₀, j₀, (Finset.mem_filter.mp hmem).2, ?_⟩
  have hsum_eq : ∑ p ∈ offDiag, ((Finset.univ.filter fun t : Fin n => c p.1 t ≠ c p.2 t).card : ℝ) =
      ∑ i : Fin N, ∑ j : Fin N, ((Finset.univ.filter fun t : Fin n => c i t ≠ c j t).card : ℝ) := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    simp [hp]
  have hmin_mul : (offDiag.card : ℝ) *
      ((Finset.univ.filter fun t : Fin n => c i₀ t ≠ c j₀ t).card : ℝ) ≤
      (n : ℝ) * (N : ℝ) ^ 2 / 2 := by
    calc (offDiag.card : ℝ) *
          ((Finset.univ.filter fun t : Fin n => c i₀ t ≠ c j₀ t).card : ℝ)
        = ∑ _p ∈ offDiag, ((Finset.univ.filter fun t : Fin n => c i₀ t ≠ c j₀ t).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ offDiag, ((Finset.univ.filter fun t : Fin n => c p.1 t ≠ c p.2 t).card : ℝ) :=
          Finset.sum_le_sum fun p hp => hmin p hp
      _ = ∑ i : Fin N, ∑ j : Fin N, ((Finset.univ.filter fun t : Fin n => c i t ≠ c j t).card : ℝ) :=
          hsum_eq
      _ ≤ (n : ℝ) * (N : ℝ) ^ 2 / 2 := htotal
  rw [hoff_card] at hmin_mul
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Pairwise BSC error lower bound between two codewords at Hamming distance `d`:
`∑_y min(P(y | c₁), P(y | c₂)) ≥ (√(q/p) / (d + 1)) * 2^(-d * D(q))`. -/
lemma pairwise_bsc_min_prob_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {n : ℕ} (c₁ c₂ : Fin n → Bool) :
    let d := (Finset.univ.filter fun t : Fin n => c₁ t ≠ c₂ t).card
    (Real.sqrt (q / (1 - q)) / ((d : ℝ) + 1)) * (2 : ℝ) ^ (-(d : ℝ) * D_bsc q) ≤
      ∑ y : Fin n → Bool,
        min (∏ t : Fin n, if y t = c₁ t then (1 - q) else q)
            (∏ t : Fin n, if y t = c₂ t then (1 - q) else q) := by
  intro d
  have hp : 0 < 1 - q := by linarith
  let S : Finset (Fin n) := Finset.univ.filter fun t : Fin n => c₁ t ≠ c₂ t
  have hScard : S.card = d := rfl
  -- Restrict sum to y that flip exactly k = (d + 1) / 2 positions in S (and agree outside S? No, sum over ALL y with k flips in S!)
  set k := (d + 1) / 2
  have hk_le : k ≤ d := by omega
  have hdk_le_k : d - k ≤ k := by omega
  let Good : Finset (Fin n → Bool) :=
    Finset.univ.filter fun y => (S.filter fun t => y t ≠ c₁ t).card = k
  -- For any y ∈ Good, P(y | c₁) ≤ P(y | c₂) because on S, y has k mismatches with c₁ and d - k ≤ k with c₂,
  -- and outside S, c₁ t = c₂ t!
  have hmin_eq : ∀ y ∈ Good,
      min (∏ t : Fin n, if y t = c₁ t then (1 - q) else q)
          (∏ t : Fin n, if y t = c₂ t then (1 - q) else q) =
      ∏ t : Fin n, if y t = c₁ t then (1 - q) else q := by
    intro y hy
    have hcard_y : (S.filter fun t => y t ≠ c₁ t).card = k := (Finset.mem_filter.mp hy).2
    apply min_eq_left
    -- Split product over S and Sᶜ
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin n => c₁ t ≠ c₂ t),
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin n => c₁ t ≠ c₂ t)]
    have hcompl : ∏ t ∈ Finset.univ.filter (fun t : Fin n => ¬ c₁ t ≠ c₂ t),
          (if y t = c₁ t then (1 - q) else q) =
        ∏ t ∈ Finset.univ.filter (fun t : Fin n => ¬ c₁ t ≠ c₂ t),
          (if y t = c₂ t then (1 - q) else q) := by
      refine Finset.prod_congr rfl fun t ht => ?_
      have heq : c₁ t = c₂ t := not_not.mp (Finset.mem_filter.mp ht).2
      rw [heq]
    rw [hcompl]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun t _ => by split_ifs <;> linarith)
    -- On S, prod for c₁ is q^k * (1-q)^(d-k), prod for c₂ is q^(d-k) * (1-q)^k
    have hS1 : ∏ t ∈ S, (if y t = c₁ t then (1 - q) else q) = (1 - q) ^ (d - k) * q ^ k := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun t => y t = c₁ t)]
      have h1 : ∏ t ∈ S.filter (fun t => y t = c₁ t), (if y t = c₁ t then (1 - q) else q) =
          (1 - q) ^ (S.filter (fun t => y t = c₁ t)).card := by
        rw [Finset.prod_congr rfl (fun t ht => if_pos (Finset.mem_filter.mp ht).2), Finset.prod_const]
      have h2 : ∏ t ∈ S.filter (fun t => ¬ y t = c₁ t), (if y t = c₁ t then (1 - q) else q) =
          q ^ (S.filter (fun t => ¬ y t = c₁ t)).card := by
        rw [Finset.prod_congr rfl (fun t ht => if_neg (Finset.mem_filter.mp ht).2), Finset.prod_const]
      have hc1 : (S.filter (fun t => y t = c₁ t)).card = d - k := by
        have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun t => y t = c₁ t)
        have hne_eq : (S.filter (fun t => ¬ y t = c₁ t)) = (S.filter (fun t => y t ≠ c₁ t)) := rfl
        rw [hne_eq, hcard_y, hScard] at hsum; omega
      rw [h1, h2, hc1]
      have hne_eq : (S.filter (fun t => ¬ y t = c₁ t)) = (S.filter (fun t => y t ≠ c₁ t)) := rfl
      rw [hne_eq, hcard_y]
    have hS2 : ∏ t ∈ S, (if y t = c₂ t then (1 - q) else q) = (1 - q) ^ k * q ^ (d - k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun t => y t = c₂ t)]
      have hiff : ∀ t ∈ S, (y t = c₂ t ↔ y t ≠ c₁ t) := by
        intro t ht
        have hne : c₁ t ≠ c₂ t := (Finset.mem_filter.mp ht).2
        cases hy : y t <;> cases h1 : c₁ t <;> cases h2 : c₂ t <;> simp_all
      have hf1 : S.filter (fun t => y t = c₂ t) = S.filter (fun t => y t ≠ c₁ t) :=
        Finset.filter_congr hiff
      have hf2 : S.filter (fun t => ¬ y t = c₂ t) = S.filter (fun t => y t = c₁ t) :=
        Finset.filter_congr fun t ht => by rw [hiff t ht, not_not]
      have h1 : ∏ t ∈ S.filter (fun t => y t = c₂ t), (if y t = c₂ t then (1 - q) else q) =
          (1 - q) ^ k := by
        rw [Finset.prod_congr rfl (fun t ht => if_pos (Finset.mem_filter.mp ht).2),
          Finset.prod_const, hf1, hcard_y]
      have h2 : ∏ t ∈ S.filter (fun t => ¬ y t = c₂ t), (if y t = c₂ t then (1 - q) else q) =
          q ^ (d - k) := by
        rw [Finset.prod_congr rfl (fun t ht => if_neg (Finset.mem_filter.mp ht).2),
          Finset.prod_const, hf2]
        have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun t => y t = c₁ t)
        have hne_eq : (S.filter (fun t => ¬ y t = c₁ t)) = (S.filter (fun t => y t ≠ c₁ t)) := rfl
        rw [hne_eq, hcard_y, hScard] at hsum
        congr 1; omega
      rw [h1, h2]
    change ∏ t ∈ S, (if y t = c₁ t then (1 - q) else q) ≤
        ∏ t ∈ S, (if y t = c₂ t then (1 - q) else q)
    rw [hS1, hS2]
    -- Since d - k ≤ k and q < 1 - q: (1-q)^(d-k) * q^k ≤ (1-q)^k * q^(d-k)
    have hdiff : k = (d - k) + (2 * k - d) := by omega
    rw [hdiff, pow_add (1 - q), pow_add q]
    have hpow : q ^ (2 * k - d) ≤ (1 - q) ^ (2 * k - d) :=
      pow_le_pow_left₀ hq0.le (by linarith) _
    have hcomm : (1 - q) ^ (d - ((d - k) + (2 * k - d))) * (q ^ (d - k) * q ^ (2 * k - d)) =
        ((1 - q) ^ (d - k) * q ^ (d - k)) * q ^ (2 * k - d) := by
      have : d - ((d - k) + (2 * k - d)) = d - k := by omega
      rw [this]; ring
    have hcomm2 : (1 - q) ^ (d - k) * (1 - q) ^ (2 * k - d) * q ^ (d - ((d - k) + (2 * k - d))) =
        ((1 - q) ^ (d - k) * q ^ (d - k)) * (1 - q) ^ (2 * k - d) := by
      have : d - ((d - k) + (2 * k - d)) = d - k := by omega
      rw [this]; ring
    rw [hcomm, hcomm2]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  -- Now sum over Good equals (d.choose k) * q^k * (1 - q)^(d - k)!
  have hsum_good : ∑ y ∈ Good, (∏ t : Fin n, if y t = c₁ t then (1 - q) else q) =
      (Nat.choose d k : ℝ) * q ^ k * (1 - q) ^ (d - k) := by
    let flipEquiv : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun z t => xor (c₁ t) (z t)
        invFun := fun y t => xor (c₁ t) (y t)
        left_inv := fun z => by
          ext t; dsimp only
          cases c₁ t <;> cases z t <;> rfl
        right_inv := fun y => by
          ext t; dsimp only
          cases c₁ t <;> cases y t <;> rfl }
    have hprob : ∀ z : Fin n → Bool,
        (∏ t : Fin n, if flipEquiv z t = c₁ t then (1 - q) else q) =
        ∏ t : Fin n, if z t = false then (1 - q) else q := by
      intro z
      refine Finset.prod_congr rfl fun t _ => ?_
      simp only [flipEquiv, Equiv.coe_fn_mk]
      have hiff : ((c₁ t ^^ z t) = c₁ t) ↔ (z t = false) := by
        generalize c₁ t = a; generalize z t = b; cases a <;> cases b <;> decide
      simp [hiff]
    have hmem_iff : ∀ z : Fin n → Bool,
        flipEquiv z ∈ Good ↔ (S.filter fun t => z t = true).card = k := by
      intro z
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, flipEquiv, Equiv.coe_fn_mk]
      have hf : (S.filter fun t => xor (c₁ t) (z t) ≠ c₁ t) = (S.filter fun t => z t = true) := by
        ext t; simp only [Finset.mem_filter]; constructor
        · rintro ⟨ht, hne⟩; refine ⟨ht, ?_⟩; cases hc : c₁ t <;> cases hz : z t <;> simp_all
        · rintro ⟨ht, hz⟩; refine ⟨ht, ?_⟩; cases hc : c₁ t <;> simp_all
      rw [hf]
    -- Sum over z with exactly k trues in S: factor into S and Sᶜ!
    have hsum_z : ∑ y ∈ Good, (∏ t : Fin n, if y t = c₁ t then (1 - q) else q) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => (S.filter fun t => z t = true).card = k),
          ∏ t : Fin n, if z t = false then (1 - q) else q := by
      refine Finset.sum_bij (fun y _ => flipEquiv.symm y) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hmem_iff, Equiv.apply_symm_apply]; exact hy
      · intro y₁ _ y₂ _ h; exact flipEquiv.symm.injective h
      · intro z hz
        refine ⟨flipEquiv z, (hmem_iff z).mpr (Finset.mem_filter.mp hz).2, by simp⟩
      · intro y _
        have := hprob (flipEquiv.symm y)
        simpa using this
    rw [hsum_z]
    -- Partition by subset A = S.filter (fun t => z t = true) ∈ S.powersetCard k
    let toSub : (Fin n → Bool) → Finset (Fin n) := fun z => S.filter fun t => z t = true
    have hfiber : ∀ A ∈ S.powersetCard k,
        ∑ z ∈ (Finset.univ.filter fun z : Fin n → Bool => toSub z = A),
          (∏ t : Fin n, if z t = false then (1 - q) else q) =
        q ^ k * (1 - q) ^ (d - k) := by
      intro A hA
      have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
      have hAcard : A.card = k := (Finset.mem_powersetCard.mp hA).2
      -- Split product into S and Sᶜ
      have hsplit : ∀ z ∈ Finset.univ.filter (fun z : Fin n → Bool => toSub z = A),
          (∏ t : Fin n, if z t = false then (1 - q) else q) =
          (q ^ k * (1 - q) ^ (d - k)) *
            (∏ t ∈ Sᶜ, if z t = false then (1 - q) else q) := by
        intro z hz
        have htoA : toSub z = A := (Finset.mem_filter.mp hz).2
        rw [← Finset.prod_mul_prod_compl S]
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not S (fun t => z t = true)]
        have h1 : ∏ t ∈ S.filter (fun t => z t = true), (if z t = false then (1 - q) else q) =
            q ^ k := by
          have hcongr : ∀ t ∈ S.filter (fun t => z t = true),
              (if z t = false then (1 - q) else q) = q := by
            intro t ht; rw [(Finset.mem_filter.mp ht).2]; simp
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
          change q ^ (toSub z).card = q ^ k
          rw [htoA, hAcard]
        have h2 : ∏ t ∈ S.filter (fun t => ¬ z t = true), (if z t = false then (1 - q) else q) =
            (1 - q) ^ (d - k) := by
          have hcongr : ∀ t ∈ S.filter (fun t => ¬ z t = true),
              (if z t = false then (1 - q) else q) = (1 - q) := by
            intro t ht
            have hf : z t = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp ht).2
            rw [hf]; simp
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
          have hc := Finset.card_filter_add_card_filter_not (s := S) (p := fun t => z t = true)
          have htoA_card : (S.filter (fun t => z t = true)).card = k := by
            change (toSub z).card = k; rw [htoA, hAcard]
          rw [htoA_card, hScard] at hc
          congr 1; omega
        rw [h1, h2]
      rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
      -- The sum of ∏_{t ∈ Sᶜ} (if z t = false then 1-q else q) over z matching A on S is 1!
      have hcompl_one : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => toSub z = A),
          (∏ t ∈ Sᶜ, if z t = false then (1 - q) else q) = 1 := by
        have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => toSub z = A),
            (∏ t ∈ Sᶜ, if z t = false then (1 - q) else q) =
          ∑ w : {t : Fin n // t ∈ Sᶜ} → Bool, ∏ t : {t : Fin n // t ∈ Sᶜ}, if w t = false then (1 - q) else q := by
          refine Finset.sum_bij (fun z _ t => z t.1) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro z₁ hz₁ z₂ hz₂ heq
            have h1 : toSub z₁ = A := (Finset.mem_filter.mp hz₁).2
            have h2 : toSub z₂ = A := (Finset.mem_filter.mp hz₂).2
            ext t
            by_cases ht : t ∈ S
            · have hiff1 : z₁ t = true ↔ t ∈ A := by rw [← h1]; simp [toSub, ht]
              have hiff2 : z₂ t = true ↔ t ∈ A := by rw [← h2]; simp [toSub, ht]
              cases h1' : z₁ t <;> cases h2' : z₂ t <;> simp_all
            · exact congr_fun heq ⟨t, Finset.mem_compl.mpr ht⟩
          · intro w _
            refine ⟨fun t => if h : t ∈ S then decide (t ∈ A) else w ⟨t, Finset.mem_compl.mpr h⟩,
              ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              ext t; simp only [toSub, Finset.mem_filter]
              constructor
              · rintro ⟨ht, hdec⟩
                simp only [ht, ↓reduceDIte, decide_eq_true_eq] at hdec
                exact hdec
              · intro ht
                exact ⟨hAS ht, by simp [hAS ht, ht]⟩
            · ext ⟨t, ht⟩
              have hnot : t ∉ S := Finset.mem_compl.mp ht
              simp [hnot]
          · intro z _
            exact (Finset.prod_coe_sort Sᶜ (fun t => if z t = false then (1 - q) else q)).symm
        rw [hbij]
        have hps := Fintype.prod_sum (fun (_ : {t : Fin n // t ∈ Sᶜ}) (b : Bool) =>
          if b = false then (1 - q) else q)
        rw [← hps]
        refine Finset.prod_eq_one fun _ _ => ?_
        simp
      rw [hcompl_one, mul_one]
    have hgroup :
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => (S.filter fun t => z t = true).card = k),
          (∏ t : Fin n, if z t = false then (1 - q) else q) =
        ∑ A ∈ S.powersetCard k,
          ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => toSub z = A),
            (∏ t : Fin n, if z t = false then (1 - q) else q) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powersetCard]
        constructor
        · intro hcard; exact ⟨toSub z, ⟨Finset.filter_subset _ _, hcard⟩, rfl⟩
        · rintro ⟨A, ⟨_, hA⟩, rfl⟩; exact hA
      · intro A _ B _ hAB
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z hzA hzB
        have h1 : toSub z = A := (Finset.mem_filter.mp hzA).2
        have h2 : toSub z = B := (Finset.mem_filter.mp hzB).2
        exact hAB (h1.symm.trans h2)
    rw [hgroup, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      hScard, nsmul_eq_mul]
    ring
  -- Lower bound: choose d k ≥ 2^d / (d + 1) and q^k (1-q)^(d-k) ≥ √(q/(1-q)) (q(1-q))^(d/2)
  have hchoose : (2 : ℝ) ^ d / ((d : ℝ) + 1) ≤ (Nat.choose d k : ℝ) := by
    have hmax : ∀ j : ℕ, j ≤ d → Nat.choose d j ≤ Nat.choose d k := by
      intro j hj
      have := Nat.choose_le_middle j d
      -- Note: (d + 1) / 2 and d / 2 have the same binomial coefficient!
      have hmid : Nat.choose d (d / 2) = Nat.choose d k := by
        by_cases heven : Even d
        · rcases heven with ⟨r, hr⟩
          have h1 : (d + 1) / 2 = r := by omega
          have h2 : d / 2 = r := by omega
          simp only [k, h1, h2]
        · rw [Nat.not_even_iff_odd] at heven
          rcases heven with ⟨r, hr⟩
          have hk' : k = r + 1 := by omega
          have hd' : d / 2 = r := by omega
          rw [hk', hd', ← Nat.choose_symm (by omega : r ≤ d)]
          congr 1; omega
      rw [← hmid]
      exact this
    have hsum : (2 : ℝ) ^ d ≤ ((d : ℝ) + 1) * (Nat.choose d k : ℝ) := by
      have hnat : 2 ^ d ≤ (d + 1) * Nat.choose d k := by
        rw [← Nat.sum_range_choose d]
        calc ∑ j ∈ Finset.range (d + 1), Nat.choose d j
            ≤ ∑ _j ∈ Finset.range (d + 1), Nat.choose d k :=
              Finset.sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          _ = (d + 1) * Nat.choose d k := by simp
      exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpow_lb : Real.sqrt (q / (1 - q)) * ((1 - q) * q) ^ ((d : ℝ) / 2) ≤
      q ^ k * (1 - q) ^ (d - k) := by
    have h2k : 2 * k = d ∨ 2 * k = d + 1 := by omega
    rcases h2k with h | h
    · have hk_eq : (k : ℝ) = (d : ℝ) / 2 := by
        have : (2 : ℝ) * (k : ℝ) = (d : ℝ) := by exact_mod_cast h
        linarith
      have hdk_eq : ((d - k : ℕ) : ℝ) = (d : ℝ) / 2 := by
        rw [Nat.cast_sub hk_le]; linarith
      have hrhs : q ^ k * (1 - q) ^ (d - k) = ((1 - q) * q) ^ ((d : ℝ) / 2) := by
        rw [Real.mul_rpow hp.le hq0.le, ← Real.rpow_natCast q k, ← Real.rpow_natCast (1 - q) (d - k),
          hk_eq, hdk_eq]; ring
      rw [hrhs]
      have hsq : Real.sqrt (q / (1 - q)) ≤ 1 :=
        Real.sqrt_le_one.mpr ((div_le_one hp).mpr (by linarith))
      exact mul_le_of_le_one_left (by positivity) hsq
    · have hk_eq : (k : ℝ) = (d : ℝ) / 2 + 1 / 2 := by
        have : (2 : ℝ) * (k : ℝ) = (d : ℝ) + 1 := by exact_mod_cast h
        linarith
      have hdk_eq : ((d - k : ℕ) : ℝ) = (d : ℝ) / 2 - 1 / 2 := by
        rw [Nat.cast_sub hk_le]; linarith
      rw [Real.sqrt_eq_rpow, Real.div_rpow hq0.le hp.le, Real.mul_rpow hp.le hq0.le,
        ← Real.rpow_natCast q k, ← Real.rpow_natCast (1 - q) (d - k), hk_eq, hdk_eq]
      rw [Real.rpow_add hq0, Real.rpow_sub hp]
      have hpne : (1 - q) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
      field_simp [hpne]
      ring_nf; exact le_rfl
  have h2D : (2 : ℝ) ^ (-(d : ℝ) * D_bsc q) = (2 : ℝ) ^ d * ((1 - q) * q) ^ ((d : ℝ) / 2) := by
    have hD : (2 : ℝ) ^ (-D_bsc q) = 2 * Real.sqrt ((1 - q) * q) := by
      rw [← A_cut_half hq0 (by linarith), A_cut_eq_cosh hq0 (by linarith) (1 / 2)]
      simp
    have hpow : (2 : ℝ) ^ (-(d : ℝ) * D_bsc q) = ((2 : ℝ) ^ (-D_bsc q)) ^ (d : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hpow, hD, Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), Real.rpow_natCast]
    congr 2; ring
  calc (Real.sqrt (q / (1 - q)) / ((d : ℝ) + 1)) * (2 : ℝ) ^ (-(d : ℝ) * D_bsc q)
      = ((2 : ℝ) ^ d / ((d : ℝ) + 1)) * (Real.sqrt (q / (1 - q)) * ((1 - q) * q) ^ ((d : ℝ) / 2)) := by
        rw [h2D]; ring
    _ ≤ (Nat.choose d k : ℝ) * (q ^ k * (1 - q) ^ (d - k)) :=
        mul_le_mul hchoose hpow_lb (by positivity) (Nat.cast_nonneg _)
    _ = ∑ y ∈ Good, (∏ t : Fin n, if y t = c₁ t then (1 - q) else q) := by
        rw [hsum_good]; ring
    _ = ∑ y ∈ Good, min (∏ t : Fin n, if y t = c₁ t then (1 - q) else q)
          (∏ t : Fin n, if y t = c₂ t then (1 - q) else q) :=
        Finset.sum_congr rfl fun y hy => (hmin_eq y hy).symm
    _ ≤ ∑ y : Fin n → Bool, min (∏ t : Fin n, if y t = c₁ t then (1 - q) else q)
          (∏ t : Fin n, if y t = c₂ t then (1 - q) else q) :=
        Finset.sum_le_univ_sum_of_nonneg fun y =>
          le_min (Finset.prod_nonneg fun t _ => by split_ifs <;> linarith)
            (Finset.prod_nonneg fun t _ => by split_ifs <;> linarith)

/-- **Theorem 1(ii) converse**: If rate `R > 0` is achievable *without feedback* at anytime
reliability `α > 0`, then `α ≤ D(q) / 2`. -/
theorem anytime_nofeedback_converse {q R α : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hach : IsAnytimeAchievableNoFeedback q R α) :
    α ≤ D_bsc q / 2 := by
  rcases hach with ⟨hR, hα, code, K, hnf, hK, hbound⟩
  -- For every m ≥ 2, show α ≤ (2^m / (2 * (2^m - 1))) * D(q)
  have hfor_m : ∀ m : ℕ, 2 ≤ m →
      α ≤ ((2 ^ m : ℕ) : ℝ) / (2 * (((2 ^ m : ℕ) : ℝ) - 1)) * D_bsc q := by
    intro m hm
    set N := 2 ^ m
    have hN2 : 2 ≤ N := by
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      omega
    set sm := arrivalTime R m
    -- For every n ≥ max 1 sm, obtain a no-feedback (n, N) code with error ≤ m * K * 2^(-α(n - sm))
    have hstep : ∀ n : ℕ, max 1 sm ≤ n →
        (Real.sqrt (q / (1 - q)) / ((N : ℝ) * ((n : ℝ) + 1))) *
          (2 : ℝ) ^ (-((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))) * D_bsc q) ≤
        (m : ℝ) * K * (2 : ℝ) ^ (-α * ((n - sm : ℕ) : ℝ)) := by
      intro n hn
      have hnsm : sm ≤ n := le_trans (le_max_right _ _) hn
      have hmle : m ≤ bitsAvailable R n := (arrivalTime_le_iff hR).mp hnsm
      obtain ⟨enc, dec, henc_nf, herr⟩ := exists_prefix_block_code hq0.le (by linarith) hR code n m hmle
      -- Extract fixed codewords c : Fin N → Fin n → Bool
      let c : Fin N → Fin n → Bool := fun i t => enc t i (fun _ => false)
      have hprob_eq : ∀ (i : Fin N) (y : Fin n → Bool),
          bscProb q enc i y = ∏ t : Fin n, if y t = c i t then (1 - q) else q := by
        intro i y
        unfold bscProb
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [henc_nf hnf t i (prefixOf y t) (fun _ => false)]
      obtain ⟨i₀, j₀, hij, hdist⟩ := plotkin_min_hamming_dist hN2 c
      set d := (Finset.univ.filter fun t : Fin n => c i₀ t ≠ c j₀ t).card
      have hd_le_n : d ≤ n := by
        calc d ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp
      have hpair := pairwise_bsc_min_prob_ge hq0 hq1 (c i₀) (c j₀)
      -- avgErrorProb ≥ (1/N) * ∑_y min(P(y|i₀), P(y|j₀))
      have havg_ge : (1 / (N : ℝ)) * ∑ y : Fin n → Bool,
            min (∏ t : Fin n, if y t = c i₀ t then (1 - q) else q)
                (∏ t : Fin n, if y t = c j₀ t then (1 - q) else q) ≤
          avgErrorProb q enc dec := by
        unfold avgErrorProb
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hpair_sum :
            ∑ y : Fin n → Bool,
              min (∏ t : Fin n, if y t = c i₀ t then (1 - q) else q)
                  (∏ t : Fin n, if y t = c j₀ t then (1 - q) else q) ≤
            (∑ y : Fin n → Bool, if dec y ≠ i₀ then bscProb q enc i₀ y else 0) +
            (∑ y : Fin n → Bool, if dec y ≠ j₀ then bscProb q enc j₀ y else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun y _ => ?_
          rw [hprob_eq i₀ y, hprob_eq j₀ y]
          by_cases h1 : dec y = i₀
          · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
            rw [if_pos hij]
            exact min_le_right _ _
          · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte]
            have hnn : 0 ≤ (if dec y ≠ j₀ then ∏ t : Fin n, if y t = c j₀ t then (1 - q) else q else 0) := by
              split_ifs
              · exact Finset.prod_nonneg fun t _ => by split_ifs <;> linarith
              · exact le_rfl
            linarith [min_le_left (∏ t : Fin n, if y t = c i₀ t then (1 - q) else q)
              (∏ t : Fin n, if y t = c j₀ t then (1 - q) else q)]
        have h2sub : (∑ y : Fin n → Bool, if dec y ≠ i₀ then bscProb q enc i₀ y else 0) +
            (∑ y : Fin n → Bool, if dec y ≠ j₀ then bscProb q enc j₀ y else 0) ≤
            ∑ i : Fin N, ∑ y : Fin n → Bool, if dec y ≠ i then bscProb q enc i y else 0 := by
          have hpair_eq : (∑ y : Fin n → Bool, if dec y ≠ i₀ then bscProb q enc i₀ y else 0) +
              (∑ y : Fin n → Bool, if dec y ≠ j₀ then bscProb q enc j₀ y else 0) =
              ∑ i ∈ ({i₀, j₀} : Finset (Fin N)),
                ∑ y : Fin n → Bool, if dec y ≠ i then bscProb q enc i y else 0 :=
            (Finset.sum_pair (f := fun i : Fin N =>
              ∑ y : Fin n → Bool, if dec y ≠ i then bscProb q enc i y else 0) hij).symm
          rw [hpair_eq]
          refine Finset.sum_le_univ_sum_of_nonneg fun i =>
            Finset.sum_nonneg fun y _ => by
              split_ifs
              · exact bscProb_nonneg hq0.le (by linarith) enc i y
              · exact le_rfl
        exact hpair_sum.trans h2sub
      -- Upper bound on ∑ perBitErrorProb
      have hsum_ub : ∑ idx : Fin m, perBitErrorProb hR.le q code (idx.1 + 1) n ≤
          (m : ℝ) * K * (2 : ℝ) ^ (-α * ((n - sm : ℕ) : ℝ)) := by
        calc ∑ idx : Fin m, perBitErrorProb hR.le q code (idx.1 + 1) n
            ≤ ∑ _idx : Fin m, (K * (2 : ℝ) ^ (-α * ((n - sm : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun idx _ => ?_
              have hsi_le : arrivalTime R (idx.1 + 1) ≤ sm := by
                unfold arrivalTime sm
                apply Nat.ceil_mono
                apply div_le_div_of_nonneg_right _ hR.le
                exact_mod_cast Nat.succ_le_of_lt idx.2
              have hb := hbound (idx.1 + 1) n (by omega) (le_trans hsi_le hnsm)
              have hexp : (2 : ℝ) ^ (-α * ((n - arrivalTime R (idx.1 + 1) : ℕ) : ℝ)) ≤
                  (2 : ℝ) ^ (-α * ((n - sm : ℕ) : ℝ)) := by
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                have hsub : (n - sm : ℕ) ≤ n - arrivalTime R (idx.1 + 1) :=
                  Nat.sub_le_sub_left hsi_le n
                have : ((n - sm : ℕ) : ℝ) ≤ ((n - arrivalTime R (idx.1 + 1) : ℕ) : ℝ) :=
                  Nat.cast_le.mpr hsub
                nlinarith
              exact hb.trans (mul_le_mul_of_nonneg_left hexp hK)
          _ = (m : ℝ) * K * (2 : ℝ) ^ (-α * ((n - sm : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      -- Combine with d ≤ n and d ≤ n * N / (2*(N-1))
      have hDpos := D_bsc_pos hq0 hq1
      have hpow_le : (2 : ℝ) ^ (-((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))) * D_bsc q) ≤
          (2 : ℝ) ^ (-(d : ℝ) * D_bsc q) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith [hdist]
      have hdenom_le : Real.sqrt (q / (1 - q)) / ((N : ℝ) * ((n : ℝ) + 1)) ≤
          (1 / (N : ℝ)) * (Real.sqrt (q / (1 - q)) / ((d : ℝ) + 1)) := by
        rw [one_div, inv_mul_eq_div, div_div]
        apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
        have hdn : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hd_le_n
        nlinarith [show (0 : ℝ) < (N : ℝ) by positivity]
      calc (Real.sqrt (q / (1 - q)) / ((N : ℝ) * ((n : ℝ) + 1))) *
            (2 : ℝ) ^ (-((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))) * D_bsc q)
          ≤ (1 / (N : ℝ)) * ((Real.sqrt (q / (1 - q)) / ((d : ℝ) + 1)) *
              (2 : ℝ) ^ (-(d : ℝ) * D_bsc q)) := by
            rw [← mul_assoc]
            exact mul_le_mul hdenom_le hpow_le (by positivity) (by positivity)
        _ ≤ (1 / (N : ℝ)) * ∑ y : Fin n → Bool,
              min (∏ t : Fin n, if y t = c i₀ t then (1 - q) else q)
                  (∏ t : Fin n, if y t = c j₀ t then (1 - q) else q) :=
            mul_le_mul_of_nonneg_left hpair (by positivity)
        _ ≤ avgErrorProb q enc dec := havg_ge
        _ ≤ ∑ idx : Fin m, perBitErrorProb hR.le q code (idx.1 + 1) n := herr
        _ ≤ (m : ℝ) * K * (2 : ℝ) ^ (-α * ((n - sm : ℕ) : ℝ)) := hsum_ub
    -- Let n → ∞ to get α ≤ (N / (2*(N-1))) * D
    set E_m := (N : ℝ) / (2 * ((N : ℝ) - 1)) * D_bsc q
    by_contra hlt
    push_neg at hlt
    set δ := α - E_m
    have hδ : 0 < δ := by linarith
    have hKpos : 0 < K := by
      have h := hstep (max 1 sm) le_rfl
      have hpos : 0 < (Real.sqrt (q / (1 - q)) / ((N : ℝ) * (((max 1 sm : ℕ) : ℝ) + 1))) *
          (2 : ℝ) ^ (-(((max 1 sm : ℕ) : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))) * D_bsc q) := by
        have hp : 0 < 1 - q := by linarith
        positivity
      by_contra hKle
      push_neg at hKle
      have hK0 : K = 0 := le_antisymm hKle hK
      rw [hK0] at h
      have h0 : (m : ℝ) * 0 * (2 : ℝ) ^ (-α * ((max 1 sm - sm : ℕ) : ℝ)) = 0 := by ring
      linarith
    -- For large n, 2^(δ * n) > ((m * K * 2^(α * sm) * N) / √(q/(1-q))) * (n + 1)
    set C₀ := (m : ℝ) * K * (2 : ℝ) ^ (α * (sm : ℝ)) * (N : ℝ) / Real.sqrt (q / (1 - q))
    have hC₀ : 0 < C₀ := by
      have hp : 0 < 1 - q := by linarith
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    -- Use 2^(δ * n) = exp(δ * ln 2 * n) ≥ (δ * ln 2 * n)^2 / 2
    set a := δ * Real.log 2
    have ha : 0 < a := mul_pos hδ log2_pos_denom
    obtain ⟨M_n, hMn⟩ := exists_nat_gt (max (2 * C₀ / a ^ 2) (4 * C₀ / a ^ 2 + 2))
    set n := max (max 1 sm) (max M_n 1)
    have hn_sm : sm ≤ n := le_trans (le_max_right 1 sm) (le_max_left _ _)
    have hn_1 : 1 ≤ n := le_trans (le_max_right M_n 1) (le_max_right _ _)
    have h := hstep n (le_max_left _ _)
    have hsub : ((n - sm : ℕ) : ℝ) = (n : ℝ) - (sm : ℝ) := Nat.cast_sub hn_sm
    rw [hsub] at h
    have hpow_split : (2 : ℝ) ^ (-α * ((n : ℝ) - (sm : ℝ))) =
        (2 : ℝ) ^ (-(n : ℝ) * α) * (2 : ℝ) ^ (α * (sm : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [hpow_split] at h
    have hrearr : (2 : ℝ) ^ (δ * (n : ℝ)) ≤ C₀ * ((n : ℝ) + 1) := by
      have hsq_pos : 0 < Real.sqrt (q / (1 - q)) := Real.sqrt_pos.mpr (div_pos hq0 (by linarith))
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_right h
        (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((n : ℝ) * α)))
      have hc1 : (2 : ℝ) ^ (-((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))) * D_bsc q) *
          (2 : ℝ) ^ ((n : ℝ) * α) = (2 : ℝ) ^ (δ * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; simp only [δ, E_m]; ring
      have hc2 : (2 : ℝ) ^ (-(n : ℝ) * α) * (2 : ℝ) ^ (α * (sm : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * α) =
          (2 : ℝ) ^ (α * (sm : ℝ)) := by
        calc (2 : ℝ) ^ (-(n : ℝ) * α) * (2 : ℝ) ^ (α * (sm : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * α)
            = ((2 : ℝ) ^ (-(n : ℝ) * α) * (2 : ℝ) ^ ((n : ℝ) * α)) * (2 : ℝ) ^ (α * (sm : ℝ)) := by ring
          _ = (2 : ℝ) ^ (α * (sm : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; simp
      have h1 : (Real.sqrt (q / (1 - q)) / ((N : ℝ) * ((n : ℝ) + 1))) * (2 : ℝ) ^ (δ * (n : ℝ)) ≤
          (m : ℝ) * K * (2 : ℝ) ^ (α * (sm : ℝ)) := by
        calc (Real.sqrt (q / (1 - q)) / ((N : ℝ) * ((n : ℝ) + 1))) * (2 : ℝ) ^ (δ * (n : ℝ))
            = (Real.sqrt (q / (1 - q)) / ((N : ℝ) * ((n : ℝ) + 1))) *
                (2 : ℝ) ^ (-((n : ℝ) * (N : ℝ) / (2 * ((N : ℝ) - 1))) * D_bsc q) *
                (2 : ℝ) ^ ((n : ℝ) * α) := by rw [← hc1]; ring
          _ ≤ (m : ℝ) * K * ((2 : ℝ) ^ (-(n : ℝ) * α) * (2 : ℝ) ^ (α * (sm : ℝ))) *
                (2 : ℝ) ^ ((n : ℝ) * α) := hmul
          _ = (m : ℝ) * K * (2 : ℝ) ^ (α * (sm : ℝ)) := by rw [mul_assoc, hc2]
      have h2 : (2 : ℝ) ^ (δ * (n : ℝ)) ≤
          ((m : ℝ) * K * (2 : ℝ) ^ (α * (sm : ℝ)) * (N : ℝ) / Real.sqrt (q / (1 - q))) *
            ((n : ℝ) + 1) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ hsq_pos]
        nlinarith
      exact h2
    -- Quadratic lower bound on 2^(δ * n) = exp(a * n) > (a * n)^2 / 2
    have hexp_lb : (a * (n : ℝ)) ^ 2 / 2 < (2 : ℝ) ^ (δ * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have harg : Real.log 2 * (δ * (n : ℝ)) = a * (n : ℝ) := by simp only [a]; ring
      rw [harg]
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ a * (n : ℝ)) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have han : 0 < a * (n : ℝ) := mul_pos ha (Nat.cast_pos.mpr hn_1)
      linarith
    have hn_ge : 4 * C₀ / a ^ 2 + 2 < (n : ℝ) := by
      have : (M_n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
      linarith [le_max_right (2 * C₀ / a ^ 2) (4 * C₀ / a ^ 2 + 2)]
    have hn_1' : (1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_1
    have hcontra : C₀ * ((n : ℝ) + 1) < (a * (n : ℝ)) ^ 2 / 2 := by
      have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have h2 : 4 * C₀ < a ^ 2 * (n : ℝ) := by
        have := (div_lt_iff₀ (sq_pos_of_pos ha)).mp (by linarith : 4 * C₀ / a ^ 2 < (n : ℝ))
        linarith
      nlinarith
    linarith
  -- Let m → ∞: (2^m / (2*(2^m - 1))) * D → D / 2
  by_contra hgt
  push_neg at hgt
  have hDpos := D_bsc_pos hq0 hq1
  obtain ⟨m, hm⟩ := exists_nat_gt (D_bsc q / (2 * (α - D_bsc q / 2)) + 2)
  set m' := max m 2
  have hbound_m := hfor_m m' (le_max_right _ _)
  have h2m_gt : (m' : ℝ) < ((2 ^ m' : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_two_pow_self
  have h2m_sub : (D_bsc q / (2 * (α - D_bsc q / 2)) + 1) < ((2 ^ m' : ℕ) : ℝ) - 1 := by
    have : (m : ℝ) ≤ (m' : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    linarith
  have hdiff_pos : 0 < α - D_bsc q / 2 := by linarith
  have hN1_pos : (0 : ℝ) < ((2 ^ m' : ℕ) : ℝ) - 1 := by
    have : (4 : ℝ) ≤ ((2 ^ m' : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (le_max_right m 2)
    linarith
  have hlt : ((2 ^ m' : ℕ) : ℝ) / (2 * (((2 ^ m' : ℕ) : ℝ) - 1)) * D_bsc q < α := by
    have hsplit : ((2 ^ m' : ℕ) : ℝ) / (2 * (((2 ^ m' : ℕ) : ℝ) - 1)) =
        1 / 2 + 1 / (2 * (((2 ^ m' : ℕ) : ℝ) - 1)) := by
      field_simp [hN1_pos.ne']; ring
    rw [hsplit, add_mul]
    have hsmall : 1 / (2 * (((2 ^ m' : ℕ) : ℝ) - 1)) * D_bsc q < α - D_bsc q / 2 := by
      rw [one_div, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * (α - D_bsc q / 2))).mp
        (by linarith : D_bsc q / (2 * (α - D_bsc q / 2)) < ((2 ^ m' : ℕ) : ℝ) - 1)
      linarith
    linarith
  linarith

end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
