import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.DifferentialIMMSE
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.MarkerBracket

/-!
# Theorem 6, Part 1: Strict Finite-Block Subadditivity and Nonattainment

Formalizes Part 1 of Theorem 6 (`thm:finite-brackets`):
1. Full support and explicit lower bound `P_ℓ^*(p)(w) ≥ 2^{-ℓ p^{1-ℓ}}` for the unique
   capacity-achieving input distribution `P_ℓ^*(p)`.
2. KKT capacity condition `D_KL(W_ℓ(·|w) ‖ Q_ℓ) = J_ℓ(p)` for all `w ∈ {0, 1}^ℓ`.
3. Strict subadditivity (eq. (627)–(629)):
   `J_{m+n}(p) ≤ J_m(p) + J_n(p) - min_{(x,b) ∈ {(u,b_m),(v,b_n)}} [-s log₂(1 - P^*(x)(1 - 2^{-2b/s}))] < J_m(p) + J_n(p)`.
4. Finite-block nonattainment: `F(p) ≤ J_{2n}(p)/(2n) < J_n(p)/n` for every `n ≥ 1`.
-/

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators
open Filter Topology
open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### Helper distributions and basic bounds -/

/-- Point-mass (Dirac) distribution at `a₀`. -/
def pointDist {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) : ProbDist α where
  pmf a := if a = a₀ then 1 else 0
  nonneg a := by split_ifs <;> norm_num
  sum_one := by simp

/-- Row distribution `W(· | x)` of a DMC `W`. -/
def dmcRow {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (x : α) : ProbDist β where
  pmf y := W.trans x y
  nonneg y := W.nonneg x y
  sum_one := W.sum_one x

/-- Product of two `ProbDist`s. -/
def prodDist {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (Q : ProbDist β) :
    ProbDist (α × β) where
  pmf p := P.pmf p.1 * Q.pmf p.2
  nonneg p := mul_nonneg (P.nonneg p.1) (Q.nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_one, mul_one, P.sum_one]

/-- Concavity of `P ↦ W.mutualInfo P` for any DMC `W`. -/
lemma dmc_mutualInfo_concave {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (P₁ P₂ : ProbDist α) :
    t * W.mutualInfo P₁ + (1 - t) * W.mutualInfo P₂ ≤
      W.mutualInfo (mixDist t ht0 ht1 P₁ P₂) := by
  by_cases h0 : t = 0
  · subst h0
    have heq : mixDist 0 ht0 ht1 P₁ P₂ = P₂ := by
      apply probDist_ext; intro a; simp [mixDist]
    rw [heq]; ring_nf; exact le_rfl
  by_cases h1 : t = 1
  · subst h1
    have heq : mixDist 1 ht0 ht1 P₁ P₂ = P₁ := by
      apply probDist_ext; intro a; simp [mixDist]
    rw [heq]; ring_nf; exact le_rfl
  have ht0' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  have ht1' : t < 1 := lt_of_le_of_ne ht1 h1
  rw [mutualInfo_eq_entropy_output_sub, mutualInfo_eq_entropy_output_sub,
    mutualInfo_eq_entropy_output_sub]
  have hout : (W.joint (mixDist t ht0 ht1 P₁ P₂)).snd =
      mixDist t ht0 ht1 (W.joint P₁).snd (W.joint P₂).snd := by
    apply probDist_ext; intro b
    simp only [ProbDist.snd, DMC.joint, mixDist]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hH_le : t * shannonEntropy (W.joint P₁).snd + (1 - t) * shannonEntropy (W.joint P₂).snd ≤
      shannonEntropy (W.joint (mixDist t ht0 ht1 P₁ P₂)).snd := by
    rw [hout]
    by_cases hne : (W.joint P₁).snd = (W.joint P₂).snd
    · have hm : mixDist t ht0 ht1 (W.joint P₁).snd (W.joint P₂).snd = (W.joint P₁).snd := by
        apply probDist_ext; intro b; simp only [mixDist, ← hne]; ring
      rw [hm, ← hne]; linarith
    · exact (shannonEntropy_strictConcave ht0' ht1' hne).le
  have hlin : ∑ a, (mixDist t ht0 ht1 P₁ P₂).pmf a * ∑ b, negPLogP (W.trans a b) =
      t * (∑ a, P₁.pmf a * ∑ b, negPLogP (W.trans a b)) +
      (1 - t) * (∑ a, P₂.pmf a * ∑ b, negPLogP (W.trans a b)) := by
    simp only [mixDist, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linarith

/-- Upper bound `J_n(p) ≤ n * p` via Bernstein decomposition and `I_k(P) ≤ k`. -/
theorem J_le_mul_p {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    J n p ≤ (n : ℝ) * p := by
  let P₀ : ProbDist (Word n) := pointDist (fun _ => false)
  unfold J binaryDeletionMaxMI
  refine csSup_le ⟨_, ⟨P₀, rfl⟩⟩ ?_
  rintro _ ⟨P, rfl⟩
  rw [bernstein_decomp hp0 hp1 P]
  have hIk : ∀ k : Fin (n + 1), fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2) ≤ (k.1 : ℝ) := fun k => by
    unfold fixedLenMI DMC.mutualInfo
    have h1 := mutualInfo_le_entropy_snd ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint P)
    have h2 := shannonEntropy_le_log2_card ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint P).snd
    have hcard : (Fintype.card (Fin k.1 → Bool) : ℝ) = (2 : ℝ) ^ k.1 := by
      simp [Fintype.card_fun, Fintype.card_bool]
    rw [hcard] at h2
    have hlog : log2 ((2 : ℝ) ^ k.1) = (k.1 : ℝ) := by
      unfold log2; rw [Real.log_pow]; field_simp [(Real.log_pos one_lt_two).ne']
    linarith
  have hle : ∑ k : Fin (n + 1), (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) *
      fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2) ≤
      ∑ k : Fin (n + 1), (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) * (k.1 : ℝ) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hIk k) (by positivity)
  refine hle.trans_eq ?_
  -- Binomial mean: ∑_{k=0}^n C(n,k) p^k (1-p)^{n-k} * k = n * p
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, Fin.val_succ]
    have hterm : ∀ k : Fin (m + 1),
        (Nat.choose (m + 1) (k.1 + 1) : ℝ) * p ^ (k.1 + 1) * (1 - p) ^ (m + 1 - (k.1 + 1)) * ((k.1 + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * p * ((Nat.choose m k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (m - k.1)) := fun k => by
      have hbin : (Nat.choose (m + 1) (k.1 + 1) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m k.1 : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m k.1).symm.trans (by ring)
      have hsub : m + 1 - (k.1 + 1) = m - k.1 := by omega
      rw [hsub, pow_succ]
      calc (Nat.choose (m + 1) (k.1 + 1) : ℝ) * (p ^ k.1 * p) * (1 - p) ^ (m - k.1) * ((k.1 + 1 : ℕ) : ℝ)
          = ((Nat.choose (m + 1) (k.1 + 1) : ℝ) * ((k.1 + 1 : ℕ) : ℝ)) * p * (p ^ k.1 * (1 - p) ^ (m - k.1)) := by ring
        _ = ((m + 1 : ℕ) : ℝ) * (Nat.choose m k.1 : ℝ) * p * (p ^ k.1 * (1 - p) ^ (m - k.1)) := by rw [hbin]
        _ = _ := by ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hbinom : ∑ k : Fin (m + 1), (Nat.choose m k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (m - k.1) = 1 := by
      have h := add_pow p (1 - p) m
      rw [add_sub_cancel, one_pow] at h
      rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k))]
      calc ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)
          = ∑ k ∈ Finset.range (m + 1), p ^ k * (1 - p) ^ (m - k) * (Nat.choose m k : ℝ) :=
            Finset.sum_congr rfl fun k _ => by ring
        _ = 1 := h.symm
    rw [hbinom, mul_one]

/-! ### Full support and KKT optimality of `P_n^*(p)` -/

/-- Full-length fixed channel `fixedLenMI P n le_rfl = shannonEntropy P`. -/
lemma fixedLenMI_full {n : ℕ} (P : ProbDist (Word n)) :
    fixedLenMI P n le_rfl = shannonEntropy P := by
  unfold fixedLenMI
  rw [mutualInfo_eq_entropy_output_sub]
  have htrans : ∀ x y : Word n, (fixedLenChannel n n le_rfl).trans x y = if x = y then 1 else 0 := fun x y => by
    simp only [fixedLenChannel, Nat.choose_self, Nat.cast_one, div_one]
    by_cases hxy : x = y
    · subst hxy
      have hcnt : subseqCount (List.ofFn x) (List.ofFn x) = 1 := by
        rw [subseqCount_eq_card_masks]
        have hfilt : Finset.univ.filter (fun D : Fin n → Bool => applyMask x D = List.ofFn x) = {fun _ => true} := by
          ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hD
            have hcard : (Finset.univ.filter (fun i : Fin n => D i = true)).card = n := by
              rw [← length_applyMask x D, hD, List.length_ofFn]
            have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
            funext i; exact (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
          · rintro rfl; unfold applyMask; simp [List.ofFn_eq_map]
        rw [hfilt, Finset.card_singleton]
      simp [hcnt]
    · have hcnt : subseqCount (List.ofFn x) (List.ofFn y) = 0 := by
        rw [subseqCount_eq_card_masks, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro D hD
        have hmask := (Finset.mem_filter.mp hD).2
        have hcard : (Finset.univ.filter (fun i : Fin n => D i = true)).card = n := by
          rw [← length_applyMask x D, hmask, List.length_ofFn]
        have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
        have hDtrue : D = fun _ => true := funext fun i =>
          (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
        subst hDtrue
        have hof : List.ofFn x = List.ofFn y := by simpa [applyMask, List.ofFn_eq_map] using hmask
        exact hxy (List.ofFn_injective hof)
      simp [hxy, hcnt]
  have hsnd : ((fixedLenChannel n n le_rfl).joint P).snd = P := by
    apply probDist_ext; intro y
    simp only [ProbDist.snd, DMC.joint]
    simp_rw [htrans]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [hxy]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hcond : ∑ x : Word n, P.pmf x * ∑ y : Word n, negPLogP ((fixedLenChannel n n le_rfl).trans x y) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    have h0 : ∑ y : Word n, negPLogP ((fixedLenChannel n n le_rfl).trans x y) = 0 := by
      apply Finset.sum_eq_zero; intro y _
      rw [htrans x y]
      split_ifs <;> simp [negPLogP, log2]
    rw [h0, mul_zero]
  rw [hsnd, hcond, sub_zero]

/-- **Full support of `P_n^*(p)`:** Every word `w ∈ {0, 1}^n` has strictly positive probability
under the capacity-achieving input distribution `P_n^*(p)` for `p ∈ (0, 1)`. -/
theorem full_support_maximizer {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Pstar : ProbDist (Word n)) (hPstar : deletionChannelMI (1 - p) n Pstar = J n p) :
    ∀ w : Word n, 0 < Pstar.pmf w := by
  intro w₀
  by_contra hnot
  have hw0 : Pstar.pmf w₀ = 0 := le_antisymm (not_lt.mp hnot) (Pstar.nonneg w₀)
  -- Pick ε ∈ (0, 1/2) small enough that p^n * (-log2 ε) > J n p
  let M : ℝ := (J n p + 1) / p ^ n
  have hM_pos : 0 < M := div_pos (by linarith [J_nonneg n p]) (pow_pos hp0 n)
  let ε : ℝ := min (1 / 2) (Real.exp (-(M * Real.log 2)))
  have hε0 : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let Pε : ProbDist (Word n) := mixDist (1 - ε) (by linarith) (by linarith) Pstar (pointDist w₀)
  -- Show shannonEntropy Pε = (1 - ε) * shannonEntropy Pstar + binaryEntropy ε
  have hH_Pε : shannonEntropy Pε = (1 - ε) * shannonEntropy Pstar + binaryEntropy ε := by
    unfold shannonEntropy binaryEntropy
    have hsplit : ∀ w : Word n, negPLogP (Pε.pmf w) =
        if w = w₀ then negPLogP ε
        else (1 - ε) * negPLogP (Pstar.pmf w) + Pstar.pmf w * negPLogP (1 - ε) := fun w => by
      have hpmf : Pε.pmf w = (1 - ε) * Pstar.pmf w + ε * (pointDist w₀).pmf w := by
        simp [Pε, mixDist]
      by_cases hw : w = w₀
      · subst hw; simp [hpmf, hw0, pointDist]
      · simp only [hw, ↓reduceIte]
        have hpmf' : Pε.pmf w = (1 - ε) * Pstar.pmf w := by simp [hpmf, pointDist, hw]
        rw [hpmf', negPLogP_mul_eq (by linarith : 0 ≤ 1 - ε) (Pstar.nonneg w)]; ring
    simp_rw [hsplit]
    rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ w₀), Finset.sum_singleton]
    have hrest : ∑ w ∈ Finset.univ.filter (fun w => ¬w = w₀),
        ((1 - ε) * negPLogP (Pstar.pmf w) + Pstar.pmf w * negPLogP (1 - ε)) =
        (1 - ε) * (∑ w : Word n, negPLogP (Pstar.pmf w)) + negPLogP (1 - ε) := by
      have hadd : ∀ f : Word n → ℝ, f w₀ = 0 →
          ∑ w ∈ Finset.univ.filter (fun w => ¬w = w₀), f w = ∑ w : Word n, f w := fun f hf => by
        have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ w₀)
        rw [hf, zero_add] at h
        have hfeq : Finset.univ.filter (fun w => ¬w = w₀) = Finset.univ.erase w₀ := by
          ext w; simp [Finset.mem_erase]
        rw [hfeq, h]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hadd (fun w => negPLogP (Pstar.pmf w)) (by simp [hw0, negPLogP]),
        hadd (fun w => Pstar.pmf w) hw0, Pstar.sum_one, one_mul]
    rw [hrest]
    have hb1 : negPLogP ε = -(ε * log2 ε) := by unfold negPLogP; rw [if_neg (not_le.mpr hε0)]; ring
    have hb2 : negPLogP (1 - ε) = -((1 - ε) * log2 (1 - ε)) := by
      unfold negPLogP; rw [if_neg (not_le.mpr (by linarith : 0 < 1 - ε))]; ring
    rw [hb1, hb2]; ring
  -- Lower bound I(Pε) via Bernstein decomposition
  have hI_lb : (1 - ε) * J n p + p ^ n * binaryEntropy ε ≤ deletionChannelMI (1 - p) n Pε := by
    rw [← hPstar, bernstein_decomp hp0.le hp1.le Pstar, bernstein_decomp hp0.le hp1.le Pε]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
      mul_one, fixedLenMI_full, hH_Pε]
    have hlt_le : (1 - ε) * ∑ k : Fin n, (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) *
        fixedLenMI Pstar k.1 (Nat.lt_succ_iff.mp k.castSucc.2) ≤
        ∑ k : Fin n, (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) *
          fixedLenMI Pε k.1 (Nat.lt_succ_iff.mp k.castSucc.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hconc := dmc_mutualInfo_concave (fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.castSucc.2))
        (by linarith : 0 ≤ 1 - ε) (by linarith : 1 - ε ≤ 1) Pstar (pointDist w₀)
      have hnn : 0 ≤ (fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.castSucc.2)).mutualInfo (pointDist w₀) :=
        mutualInfo_nonneg _
      have hfk : (1 - ε) * fixedLenMI Pstar k.1 (Nat.lt_succ_iff.mp k.castSucc.2) ≤
          fixedLenMI Pε k.1 (Nat.lt_succ_iff.mp k.castSucc.2) := by
        unfold fixedLenMI; nlinarith
      have hw : 0 ≤ (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) := by positivity
      nlinarith
    have hsum_eq : (1 - ε) * (∑ k : Fin n, (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) *
          fixedLenMI Pstar k.1 (Nat.lt_succ_iff.mp k.castSucc.2) + p ^ n * shannonEntropy Pstar) +
        p ^ n * binaryEntropy ε =
        (1 - ε) * (∑ k : Fin n, (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) *
          fixedLenMI Pstar k.1 (Nat.lt_succ_iff.mp k.castSucc.2)) +
        p ^ n * ((1 - ε) * shannonEntropy Pstar + binaryEntropy ε) := by ring
    simp only [Fin.val_castSucc]
    linarith
  have hI_ub : deletionChannelMI (1 - p) n Pε ≤ J n p := deletionChannelMI_le_J hp0.le hp1.le n Pε
  -- Show binaryEntropy ε ≥ -ε * log2 ε ≥ ε * M, hence p^n * binaryEntropy ε ≥ ε * (J n p + 1) > ε * J n p
  have hbin_ge : ε * M ≤ binaryEntropy ε := by
    unfold binaryEntropy negPLogP
    rw [if_neg (not_le.mpr hε0), if_neg (not_le.mpr (by linarith : 0 < 1 - ε))]
    have h2 : 0 ≤ -((1 - ε) * log2 (1 - ε)) := by
      unfold log2
      have hlog : Real.log (1 - ε) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have hdiv : Real.log (1 - ε) / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog (Real.log_pos one_lt_two).le
      nlinarith
    have hlogε : log2 ε ≤ -M := by
      unfold log2
      rw [div_le_iff₀ (Real.log_pos one_lt_two)]
      have hle : ε ≤ Real.exp (-(M * Real.log 2)) := min_le_right _ _
      have hlog_le := Real.log_le_log hε0 hle
      rw [Real.log_exp] at hlog_le
      linarith
    have hmul_le : ε * M ≤ -(ε * log2 ε) := by nlinarith
    linarith
  have hstrict : ε * J n p < p ^ n * binaryEntropy ε := by
    have h1 : p ^ n * (ε * M) = ε * (J n p + 1) := by
      dsimp [M]; field_simp [(pow_pos hp0 n).ne']
    have h2 : p ^ n * (ε * M) ≤ p ^ n * binaryEntropy ε :=
      mul_le_mul_of_nonneg_left hbin_ge (pow_pos hp0 n).le
    nlinarith
  linarith

/-- Helper: filtering `List.finRange m` by `i < k` (`k ≤ m`). -/
lemma finRange_filter_lt (m k : ℕ) (hk : k ≤ m) :
    (List.finRange m).filter (fun i : Fin m => decide (i.1 < k)) =
    (List.finRange k).map (fun j : Fin k => ⟨j.1, by omega⟩) := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    by_cases hkm : k ≤ m
    · rw [List.finRange_succ_last, List.filter_append, List.filter_singleton]
      have hlt : ¬(m < k) := by omega
      simp only [Fin.val_last, decide_eq_true_eq, hlt, decide_false, cond_false, List.append_nil,
        List.filter_map]
      have hcomp : ((fun i : Fin (m + 1) => decide (i.1 < k)) ∘ Fin.castSucc) =
          fun i : Fin m => decide (i.1 < k) := funext fun i => rfl
      rw [hcomp, ih hkm, List.map_map]; rfl
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have h1 : (List.finRange (m + 1)).filter (fun i : Fin (m + 1) => decide (i.1 < m + 1)) =
          List.finRange (m + 1) := by
        rw [List.filter_eq_self]; intro i _; simp [i.2]
      have h2 : (List.finRange (m + 1)).map (fun j : Fin (m + 1) => (⟨j.1, j.2⟩ : Fin (m + 1))) =
          List.finRange (m + 1) := by
        simpa using List.map_id (List.finRange (m + 1))
      exact h1.trans h2.symm

/-- Derivative of `t ↦ negPLogP ((1 - t) * a + t * b)` at `t = 0` when `a > 0`. -/
lemma hasDerivAt_negPLogP_affine (a b : ℝ) (ha : 0 < a) :
    HasDerivAt (fun t : ℝ => negPLogP ((1 - t) * a + t * b))
      (-((b - a) * (log2 a + 1 / Real.log 2))) 0 := by
  have hq0 : (1 - (0 : ℝ)) * a + 0 * b = a := by ring
  have hq_deriv : HasDerivAt (fun t : ℝ => (1 - t) * a + t * b) (b - a) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 - t) * a) (-a) 0 := by
      have := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).mul_const a
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => t * b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
    exact (h1.add h2).congr_deriv (by ring)
  have hneg_deriv : HasDerivAt negPLogP (-(log2 a + 1 / Real.log 2)) a := by
    have heq : negPLogP =ᶠ[𝓝 a] (fun r => -(r * Real.log r / Real.log 2)) := by
      filter_upwards [Ioi_mem_nhds ha] with r hr
      unfold negPLogP log2; rw [if_neg (not_le.mpr hr)]; ring
    have hd1 : HasDerivAt (fun r : ℝ => r * Real.log r) (1 * Real.log a + a * a⁻¹) a :=
      (hasDerivAt_id a).mul (Real.hasDerivAt_log ha.ne')
    have hd2 := (hd1.div_const (Real.log 2)).neg
    refine (hd2.congr_deriv ?_).congr_of_eventuallyEq heq
    unfold log2
    rw [mul_inv_cancel₀ ha.ne', one_mul]
    ring
  have hcomp := (hq0 ▸ hneg_deriv).comp (0 : ℝ) hq_deriv
  exact hcomp.congr_deriv (by ring)

set_option maxHeartbeats 600000 in
/-- **KKT capacity condition on the interior of the simplex:**
For `p ∈ (0, 1)` and the unique maximizer `Pstar` of `J_n(p)`, every input word `w ∈ {0, 1}^n`
satisfies `D_KL(W_n(· | w) ‖ Q_n) = J_n(p)`. -/
theorem kkt_maximizer_eq {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Pstar : ProbDist (Word n)) (hPstar : deletionChannelMI (1 - p) n Pstar = J n p) :
    let W := deletionDMC p hp0.le hp1.le n
    let Q := (W.joint Pstar).snd
    ∀ w : Word n, klDivergence (dmcRow W w) Q = J n p := by
  intro W Q w₀
  have hfull := full_support_maximizer hp0 hp1 Pstar hPstar
  -- Every output y has Q(y) > 0 because every y is a subsequence of some word (e.g. padded with false)
  have hQ_pos : ∀ y : DelOut n, 0 < Q.pmf y := fun y => by
    -- Pad y.2 with false to length n
    let x : Word n := fun i => if h : i.1 < y.1.1 then y.2 ⟨i.1, h⟩ else false
    let D : Fin n → Bool := fun i => decide (i.1 < y.1.1)
    have hmask : applyMask x D = List.ofFn y.2 := by
      unfold applyMask
      have hfilt : (List.finRange n).filter (fun i => D i) =
          (List.finRange y.1.1).map (fun j => ⟨j.1, by have := y.1.2; omega⟩) :=
        finRange_filter_lt n y.1.1 (Nat.lt_succ_iff.mp y.1.2)
      rw [hfilt, List.map_map]
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hky : k < y.1.1 := by simpa using hk2
        simp [x, hky]
    have hcnt : 0 < subseqCount (List.ofFn x) (List.ofFn y.2) := by
      rw [subseqCount_eq_card_masks, Finset.card_pos]
      exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmask⟩⟩
    have htrans_pos : 0 < W.trans x y := by
      simp only [W, deletionDMC, deletionProb, List.length_ofFn, sub_sub_cancel]
      rw [if_pos (Nat.lt_succ_iff.mp y.1.2)]
      have : (0 : ℝ) < subseqCount (List.ofFn x) (List.ofFn y.2) := Nat.cast_pos.mpr hcnt
      have : 0 < 1 - p := by linarith
      positivity
    calc 0 < Pstar.pmf x * W.trans x y := mul_pos (hfull x) htrans_pos
      _ ≤ Q.pmf y := Finset.single_le_sum (fun x' _ => mul_nonneg (Pstar.nonneg x') (W.nonneg x' y)) (Finset.mem_univ x)
  -- Consider f(t) = ∑ y negPLogP (Q_t(y)) - ∑ x P_t(x) H(W(·|x)) for P_t = (1-t) Pstar + t δ_{w₀}
  let q_t : ℝ → DelOut n → ℝ := fun t y => (1 - t) * Q.pmf y + t * W.trans w₀ y
  let f : ℝ → ℝ := fun t =>
    (∑ y : DelOut n, negPLogP (q_t t y)) -
    ((1 - t) * (∑ x : Word n, Pstar.pmf x * ∑ y : DelOut n, negPLogP (W.trans x y)) +
     t * (∑ y : DelOut n, negPLogP (W.trans w₀ y)))
  -- Compute derivative of f at t = 0
  have hf_deriv : HasDerivAt f (klDivergence (dmcRow W w₀) Q - J n p) 0 := by
    -- Derivative of t ↦ negPLogP (q_t t y) at t = 0 is -(W.trans w₀ y - Q.pmf y) * (log2 (Q.pmf y) + 1 / Real.log 2)
    have hterm : ∀ y : DelOut n,
        HasDerivAt (fun t => negPLogP (q_t t y))
          (-((W.trans w₀ y - Q.pmf y) * (log2 (Q.pmf y) + 1 / Real.log 2))) 0 := fun y =>
      hasDerivAt_negPLogP_affine (Q.pmf y) (W.trans w₀ y) (hQ_pos y)
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) (fun y _ => hterm y)
    have hlin_d : HasDerivAt (fun t : ℝ =>
        (1 - t) * (∑ x : Word n, Pstar.pmf x * ∑ y : DelOut n, negPLogP (W.trans x y)) +
        t * (∑ y : DelOut n, negPLogP (W.trans w₀ y)))
        ((∑ y : DelOut n, negPLogP (W.trans w₀ y)) -
         (∑ x : Word n, Pstar.pmf x * ∑ y : DelOut n, negPLogP (W.trans x y))) 0 := by
      have h1 := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).mul_const
        (∑ x : Word n, Pstar.pmf x * ∑ y : DelOut n, negPLogP (W.trans x y)))
      have h2 := (hasDerivAt_id (0 : ℝ)).mul_const (∑ y : DelOut n, negPLogP (W.trans w₀ y))
      exact (h1.add h2).congr_deriv (by ring)
    refine (hsum_d.sub hlin_d).congr_deriv ?_
    -- Simplify derivative to klDivergence (dmcRow W w₀) Q - J n p!
    have hsum_diff : ∑ y : DelOut n, (W.trans w₀ y - Q.pmf y) = 0 := by
      rw [Finset.sum_sub_distrib, W.sum_one w₀, Q.sum_one, sub_self]
    have h1 : ∑ y : DelOut n, -((W.trans w₀ y - Q.pmf y) * (log2 (Q.pmf y) + 1 / Real.log 2)) =
        (∑ y : DelOut n, -(W.trans w₀ y * log2 (Q.pmf y))) - shannonEntropy Q := by
      have hterm_eq : ∀ y : DelOut n,
          -((W.trans w₀ y - Q.pmf y) * (log2 (Q.pmf y) + 1 / Real.log 2)) =
          -(W.trans w₀ y * log2 (Q.pmf y)) - negPLogP (Q.pmf y) -
          (W.trans w₀ y - Q.pmf y) * (1 / Real.log 2) := fun y => by
        unfold negPLogP; rw [if_neg (not_le.mpr (hQ_pos y))]; ring
      simp_rw [hterm_eq, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_diff, zero_mul, sub_zero]
      rfl
    have hkl : klDivergence (dmcRow W w₀) Q =
        (∑ y : DelOut n, -(W.trans w₀ y * log2 (Q.pmf y))) - ∑ y : DelOut n, negPLogP (W.trans w₀ y) := by
      unfold klDivergence dmcRow
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hw : W.trans w₀ y ≤ 0
      · have hw0 : W.trans w₀ y = 0 := le_antisymm hw (W.nonneg w₀ y)
        simp [hw0, negPLogP]
      · have hwp : 0 < W.trans w₀ y := not_le.mp hw
        simp only [hw, ↓reduceIte, negPLogP, log2, Real.log_div hwp.ne' (hQ_pos y).ne']
        ring
    have hJ_eq : J n p = shannonEntropy Q - ∑ x : Word n, Pstar.pmf x * ∑ y : DelOut n, negPLogP (W.trans x y) := by
      rw [← hPstar, ← deletionDMC_mutualInfo_eq p hp0.le hp1.le n Pstar, mutualInfo_eq_entropy_output_sub]
    rw [h1, hkl, hJ_eq]; ring
  -- Show f has a local maximum at t = 0
  have hmax : IsLocalMax f 0 := by
    -- Pick δ > 0 such that for |t| < δ, (1 - t) Pstar + t δ_{w₀} is a valid ProbDist!
    let δ : ℝ := min (1 / 2) (Pstar.pmf w₀ / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (half_pos (hfull w₀))
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
    have hPt_nn : ∀ x : Word n, 0 ≤ (1 - t) * Pstar.pmf x + t * (pointDist w₀).pmf x := fun x => by
      by_cases hx : x = w₀
      · subst hx; simp only [pointDist, ↓reduceIte, mul_one]
        have hle : δ ≤ Pstar.pmf x / 2 := min_le_right _ _
        have h1t : 1 / 2 < 1 - t := by linarith [ht.2, min_le_left (1 / 2) (Pstar.pmf x / 2)]
        nlinarith [ht.1, hfull x]
      · simp only [pointDist, hx, ↓reduceIte, mul_zero, add_zero]
        have h1t : 0 ≤ 1 - t := by linarith [ht.2, min_le_left (1 / 2) (Pstar.pmf w₀ / 2)]
        exact mul_nonneg h1t (Pstar.nonneg x)
    let Pt : ProbDist (Word n) :=
      { pmf := fun x => (1 - t) * Pstar.pmf x + t * (pointDist w₀).pmf x
        nonneg := hPt_nn
        sum_one := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Pstar.sum_one, (pointDist w₀).sum_one]
          ring }
    have hft : f t = deletionChannelMI (1 - p) n Pt := by
      rw [← deletionDMC_mutualInfo_eq p hp0.le hp1.le n Pt, mutualInfo_eq_entropy_output_sub]
      dsimp only [f, q_t]
      congr 1
      · unfold shannonEntropy
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        simp only [ProbDist.snd, DMC.joint, Pt, Q]
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single w₀]
        · simp [pointDist, W]
        · intro x _ hx; simp [pointDist, hx]
        · intro h; exact absurd (Finset.mem_univ w₀) h
      · simp only [Pt, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single w₀]
        · simp [pointDist, W]
        · intro x _ hx; simp [pointDist, hx]
        · intro h; exact absurd (Finset.mem_univ w₀) h
    have hf0 : f 0 = J n p := by
      rw [← hPstar, ← deletionDMC_mutualInfo_eq p hp0.le hp1.le n Pstar, mutualInfo_eq_entropy_output_sub]
      simp [f, q_t, shannonEntropy, Q, W]
    rw [hft, hf0]
    exact deletionChannelMI_le_J hp0.le hp1.le n Pt
  have hd0 := hmax.hasDerivAt_eq_zero hf_deriv
  linarith

/-- **Explicit lower bound on `P_ℓ^*(p)(w)`:**
For `ℓ ≥ 1`, `p ∈ (0, 1)`, and `w ∈ {0, 1}^ℓ`, `P_ℓ^*(p)(w) ≥ 2^{-ℓ p^{1-ℓ}}`. -/
theorem maximizer_lower_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Pstar : ProbDist (Word ℓ)) (hPstar : deletionChannelMI (1 - p) ℓ Pstar = J ℓ p)
    (w : Word ℓ) :
    (2 : ℝ) ^ (-(ℓ : ℝ) * p ^ (1 - (ℓ : ℤ))) ≤ Pstar.pmf w := by
  let W := deletionDMC p hp0.le hp1.le ℓ
  let Q := (W.joint Pstar).snd
  have hkkt := kkt_maximizer_eq hp0 hp1 Pstar hPstar w
  have hfull := full_support_maximizer hp0 hp1 Pstar hPstar
  -- Full-length event |y| = ℓ contributes p^ℓ * log2 (1 / Pstar.pmf w); |y| < ℓ contributes ≥ 0!
  have hfull_W : ∀ y : Word ℓ, W.trans w ⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, y⟩ = if y = w then p ^ ℓ else 0 := fun y => by
    simp only [W, deletionDMC, deletionProb, List.length_ofFn, le_refl, ↓reduceIte,
      sub_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    by_cases hy : y = w
    · subst hy
      have hcnt : subseqCount (List.ofFn y) (List.ofFn y) = 1 := by
        rw [subseqCount_eq_card_masks]
        have hfilt : Finset.univ.filter (fun D : Fin ℓ → Bool => applyMask y D = List.ofFn y) = {fun _ => true} := by
          ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hD
            have hcard : (Finset.univ.filter (fun i : Fin ℓ => D i = true)).card = ℓ := by
              rw [← length_applyMask y D, hD, List.length_ofFn]
            have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (show (Finset.univ : Finset (Fin ℓ)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
            funext i; exact (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
          · rintro rfl; unfold applyMask; simp [List.ofFn_eq_map]
        rw [hfilt, Finset.card_singleton]
      simp [hcnt]
    · have hcnt : subseqCount (List.ofFn w) (List.ofFn y) = 0 := by
        rw [subseqCount_eq_card_masks, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro D hD
        have hmask := (Finset.mem_filter.mp hD).2
        have hcard : (Finset.univ.filter (fun i : Fin ℓ => D i = true)).card = ℓ := by
          rw [← length_applyMask w D, hmask, List.length_ofFn]
        have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (show (Finset.univ : Finset (Fin ℓ)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
        have hDtrue : D = fun _ => true := funext fun i =>
          (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
        subst hDtrue
        exact hy (List.ofFn_injective (by simpa [applyMask, List.ofFn_eq_map] using hmask)).symm
      simp [hy, hcnt]
  have hfull_Q : ∀ y : Word ℓ, Q.pmf ⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, y⟩ = p ^ ℓ * Pstar.pmf y := fun y => by
    simp only [Q, ProbDist.snd, DMC.joint]
    have hterm : ∀ x : Word ℓ, Pstar.pmf x * W.trans x ⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, y⟩ =
        if x = y then Pstar.pmf y * p ^ ℓ else 0 := fun x => by
      have hW : W.trans x ⟨⟨ℓ, Nat.lt_succ_self ℓ⟩, y⟩ = if y = x then p ^ ℓ else 0 := by
        -- Same argument as hfull_W with x in place of w
        simp only [W, deletionDMC, deletionProb, List.length_ofFn, le_refl, ↓reduceIte,
          sub_sub_cancel, Nat.sub_self, pow_zero, mul_one]
        by_cases hy : y = x
        · subst hy
          have hcnt : subseqCount (List.ofFn y) (List.ofFn y) = 1 := by
            rw [subseqCount_eq_card_masks]
            have hfilt : Finset.univ.filter (fun D : Fin ℓ → Bool => applyMask y D = List.ofFn y) = {fun _ => true} := by
              ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hD
                have hcard : (Finset.univ.filter (fun i : Fin ℓ => D i = true)).card = ℓ := by
                  rw [← length_applyMask y D, hD, List.length_ofFn]
                have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                  (show (Finset.univ : Finset (Fin ℓ)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
                funext i; exact (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
              · rintro rfl; unfold applyMask; simp [List.ofFn_eq_map]
            rw [hfilt, Finset.card_singleton]
          simp [hcnt]
        · have hcnt : subseqCount (List.ofFn x) (List.ofFn y) = 0 := by
            rw [subseqCount_eq_card_masks, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro D hD
            have hmask := (Finset.mem_filter.mp hD).2
            have hcard : (Finset.univ.filter (fun i : Fin ℓ => D i = true)).card = ℓ := by
              rw [← length_applyMask x D, hmask, List.length_ofFn]
            have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (show (Finset.univ : Finset (Fin ℓ)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
            have hDtrue : D = fun _ => true := funext fun i =>
              (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
            subst hDtrue
            exact hy (List.ofFn_injective (by simpa [applyMask, List.ofFn_eq_map] using hmask)).symm
          simp [hy, hcnt]
      rw [hW]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ y]
    simp [mul_comm]
  -- Split klDivergence over fibers k < ℓ and k = ℓ
  have hkl_ge : p ^ ℓ * log2 (1 / Pstar.pmf w) ≤ klDivergence (dmcRow W w) Q := by
    unfold klDivergence dmcRow
    rw [Fintype.sum_sigma, Fin.sum_univ_castSucc]
    -- Fiber k = ℓ equals p^ℓ * log2 (1 / Pstar.pmf w)
    have hlast : ∑ y : Fin ℓ → Bool,
        (if W.trans w ⟨Fin.last ℓ, y⟩ ≤ 0 then 0
         else W.trans w ⟨Fin.last ℓ, y⟩ * log2 (W.trans w ⟨Fin.last ℓ, y⟩ / Q.pmf ⟨Fin.last ℓ, y⟩)) =
        p ^ ℓ * log2 (1 / Pstar.pmf w) := by
      rw [Finset.sum_eq_single w]
      · have h1 : W.trans w ⟨Fin.last ℓ, w⟩ = p ^ ℓ := (hfull_W w).trans (if_pos rfl)
        have h2 : Q.pmf ⟨Fin.last ℓ, w⟩ = p ^ ℓ * Pstar.pmf w := hfull_Q w
        rw [h1, h2, if_neg (not_le.mpr (pow_pos hp0 ℓ))]
        congr 1; congr 1; field_simp [(pow_pos hp0 ℓ).ne', (hfull w).ne']
      · intro y _ hy
        have h1 : W.trans w ⟨Fin.last ℓ, y⟩ = 0 := (hfull_W y).trans (if_neg hy)
        rw [h1]; simp
      · intro h; exact absurd (Finset.mem_univ w) h
    -- Fibers k < ℓ have total mass 1 - p^ℓ under both W(·|w) and Q, so their KL contribution is ≥ 0!
    have hlt_nn : 0 ≤ ∑ k : Fin ℓ, ∑ y : Fin k.1 → Bool,
        (if W.trans w ⟨k.castSucc, y⟩ ≤ 0 then 0
         else W.trans w ⟨k.castSucc, y⟩ * log2 (W.trans w ⟨k.castSucc, y⟩ / Q.pmf ⟨k.castSucc, y⟩)) := by
      have h1 : ∀ k : Fin ℓ, ∑ y : Fin k.1 → Bool,
          (if W.trans w ⟨k.castSucc, y⟩ ≤ 0 then 0
           else W.trans w ⟨k.castSucc, y⟩ * log2 (W.trans w ⟨k.castSucc, y⟩ / Q.pmf ⟨k.castSucc, y⟩)) ≥
          (∑ y : Fin k.1 → Bool, (W.trans w ⟨k.castSucc, y⟩ - Q.pmf ⟨k.castSucc, y⟩)) / Real.log 2 := fun k => by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hw : W.trans w ⟨k.castSucc, y⟩ ≤ 0
        · have hw0 : W.trans w ⟨k.castSucc, y⟩ = 0 := le_antisymm hw (W.nonneg w _)
          rw [if_pos hw, hw0, zero_sub]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Q.nonneg _)) (Real.log_pos one_lt_two).le
        · have hwp : 0 < W.trans w ⟨k.castSucc, y⟩ := not_le.mp hw
          have hQp : 0 < Q.pmf ⟨k.castSucc, y⟩ := by
            calc 0 < Pstar.pmf w * W.trans w ⟨k.castSucc, y⟩ := mul_pos (hfull w) hwp
              _ ≤ Q.pmf ⟨k.castSucc, y⟩ := Finset.single_le_sum (fun x' _ => mul_nonneg (Pstar.nonneg x') (W.nonneg x' _)) (Finset.mem_univ w)
          rw [if_neg hw]
          unfold log2
          -- a * log (a / b) ≥ a - b  (from log (b / a) ≤ b / a - 1)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hQp hwp)
          have hneg : Real.log (W.trans w ⟨k.castSucc, y⟩ / Q.pmf ⟨k.castSucc, y⟩) =
              -Real.log (Q.pmf ⟨k.castSucc, y⟩ / W.trans w ⟨k.castSucc, y⟩) := by
            rw [Real.log_div hwp.ne' hQp.ne', Real.log_div hQp.ne' hwp.ne']; ring
          rw [hneg, mul_div_assoc', div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)]
          have hmul := mul_le_mul_of_nonneg_left hlog hwp.le
          have hsimp : W.trans w ⟨k.castSucc, y⟩ * (Q.pmf ⟨k.castSucc, y⟩ / W.trans w ⟨k.castSucc, y⟩ - 1) =
              Q.pmf ⟨k.castSucc, y⟩ - W.trans w ⟨k.castSucc, y⟩ := by field_simp [hwp.ne']
          linarith
      have hsum_ge := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k
      have hdiff0 : ∑ k : Fin ℓ, (∑ y : Fin k.1 → Bool, (W.trans w ⟨k.castSucc, y⟩ - Q.pmf ⟨k.castSucc, y⟩)) / Real.log 2 = 0 := by
        rw [← Finset.sum_div]
        have hnum : ∑ k : Fin ℓ, ∑ y : Fin k.1 → Bool, (W.trans w ⟨k.castSucc, y⟩ - Q.pmf ⟨k.castSucc, y⟩) = 0 := by
          simp_rw [Finset.sum_sub_distrib]
          have hW_sum : ∑ k : Fin ℓ, ∑ y : Fin k.1 → Bool, W.trans w ⟨k.castSucc, y⟩ = 1 - p ^ ℓ := by
            have htot := W.sum_one w
            rw [Fintype.sum_sigma, Fin.sum_univ_castSucc] at htot
            have hlastW : ∑ y : Fin ℓ → Bool, W.trans w ⟨Fin.last ℓ, y⟩ = p ^ ℓ := by
              rw [Finset.sum_eq_single w]
              · exact (hfull_W w).trans (if_pos rfl)
              · intro y _ hy; exact (hfull_W y).trans (if_neg hy)
              · intro h; exact absurd (Finset.mem_univ w) h
            have htot' : (∑ k : Fin ℓ, ∑ y : Fin k.1 → Bool, W.trans w ⟨k.castSucc, y⟩) +
                ∑ y : Fin ℓ → Bool, W.trans w ⟨Fin.last ℓ, y⟩ = 1 := htot
            linarith
          have hQ_sum : ∑ k : Fin ℓ, ∑ y : Fin k.1 → Bool, Q.pmf ⟨k.castSucc, y⟩ = 1 - p ^ ℓ := by
            have htot := Q.sum_one
            rw [Fintype.sum_sigma, Fin.sum_univ_castSucc] at htot
            have hlastQ : ∑ y : Fin ℓ → Bool, Q.pmf ⟨Fin.last ℓ, y⟩ = p ^ ℓ := by
              have : ∀ y : Fin ℓ → Bool, Q.pmf ⟨Fin.last ℓ, y⟩ = p ^ ℓ * Pstar.pmf y := hfull_Q
              simp_rw [this, ← Finset.mul_sum, Pstar.sum_one, mul_one]
            have htot' : (∑ k : Fin ℓ, ∑ y : Fin k.1 → Bool, Q.pmf ⟨k.castSucc, y⟩) +
                ∑ y : Fin ℓ → Bool, Q.pmf ⟨Fin.last ℓ, y⟩ = 1 := htot
            linarith
          linarith
        rw [hnum, zero_div]
      linarith
    have hgoal : p ^ ℓ * log2 (1 / Pstar.pmf w) ≤
        (∑ k : Fin ℓ, ∑ y : Fin k.1 → Bool,
          if W.trans w ⟨k.castSucc, y⟩ ≤ 0 then 0
          else W.trans w ⟨k.castSucc, y⟩ * log2 (W.trans w ⟨k.castSucc, y⟩ / Q.pmf ⟨k.castSucc, y⟩)) +
        ∑ y : Fin ℓ → Bool,
          if W.trans w ⟨Fin.last ℓ, y⟩ ≤ 0 then 0
          else W.trans w ⟨Fin.last ℓ, y⟩ * log2 (W.trans w ⟨Fin.last ℓ, y⟩ / Q.pmf ⟨Fin.last ℓ, y⟩) := by
      linarith
    exact hgoal
  -- Combine with J ℓ p ≤ ℓ * p
  have hlog_le : log2 (1 / Pstar.pmf w) ≤ (ℓ : ℝ) * p ^ (1 - (ℓ : ℤ)) := by
    have h1 : p ^ ℓ * log2 (1 / Pstar.pmf w) ≤ (ℓ : ℝ) * p :=
      hkl_ge.trans (hkkt.le.trans (J_le_mul_p hp0.le hp1.le))
    have hpz : p ^ (1 - (ℓ : ℤ)) = p / p ^ ℓ := by
      rw [zpow_sub₀ hp0.ne', zpow_one, zpow_natCast]
    rw [hpz, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos hp0 ℓ)).mpr (by linarith)
  -- Exponentiate base 2
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hpow : (2 : ℝ) ^ (-(ℓ : ℝ) * p ^ (1 - (ℓ : ℤ))) ≤ (2 : ℝ) ^ (-log2 (1 / Pstar.pmf w)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  refine hpow.trans_eq ?_
  unfold log2
  rw [Real.rpow_def_of_pos h2pos, Real.log_div one_ne_zero (hfull w).ne', Real.log_one, zero_sub]
  have hcancel : Real.log 2 * -(-Real.log (Pstar.pmf w) / Real.log 2) = Real.log (Pstar.pmf w) := by
    field_simp [(Real.log_pos one_lt_two).ne']
  rw [hcancel, Real.exp_log (hfull w)]

/-! ### Gibbs variational principle and binary entropy lower bound -/

/-- **Gibbs variational principle:** For any `P, Pstar` with `Pstar > 0`, fixed `x₀`, and `s, c > 0`,
`s D_KL(P ‖ Pstar) + c P(x₀) ≥ -s log₂(1 - Pstar(x₀)(1 - 2^{-c/s})) > 0`. -/
theorem gibbs_variational_bound {α : Type*} [Fintype α] [DecidableEq α]
    (P Pstar : ProbDist α) (hPstar : ∀ x, 0 < Pstar.pmf x)
    (x₀ : α) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    0 < -s * log2 (1 - Pstar.pmf x₀ * (1 - (2 : ℝ) ^ (-c / s))) ∧
    -s * log2 (1 - Pstar.pmf x₀ * (1 - (2 : ℝ) ^ (-c / s))) ≤
      s * klDivergence P Pstar + c * P.pmf x₀ := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hpow_lt : (2 : ℝ) ^ (-c / s) < 1 := by
    have : -c / s < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hs
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two this
  have hpow_pos : 0 < (2 : ℝ) ^ (-c / s) := Real.rpow_pos_of_pos h2pos _
  have hP0_le : Pstar.pmf x₀ ≤ 1 := by
    have := Finset.single_le_sum (fun x _ => Pstar.nonneg x) (Finset.mem_univ x₀)
    linarith [Pstar.sum_one]
  let Z : ℝ := 1 - Pstar.pmf x₀ * (1 - (2 : ℝ) ^ (-c / s))
  have hZ_lt1 : Z < 1 := by dsimp [Z]; nlinarith [hPstar x₀]
  have hZ_pos : 0 < Z := by dsimp [Z]; nlinarith [hPstar x₀]
  have hpos_val : 0 < -s * log2 Z := by
    unfold log2
    have hlog : Real.log Z < 0 := Real.log_neg hZ_pos hZ_lt1
    have hdiv : Real.log Z / Real.log 2 < 0 := div_neg_of_neg_of_pos hlog (Real.log_pos one_lt_two)
    nlinarith
  refine ⟨hpos_val, ?_⟩
  let R : ProbDist α :=
    { pmf := fun x => Pstar.pmf x * (if x = x₀ then (2 : ℝ) ^ (-c / s) else 1) / Z
      nonneg := fun x => by
        refine div_nonneg (mul_nonneg (Pstar.nonneg x) ?_) hZ_pos.le
        split_ifs <;> linarith
      sum_one := by
        rw [← Finset.sum_div, div_eq_iff hZ_pos.ne', one_mul]
        have hsplit : ∑ x : α, Pstar.pmf x * (if x = x₀ then (2 : ℝ) ^ (-c / s) else 1) =
            (∑ x : α, Pstar.pmf x) - Pstar.pmf x₀ * (1 - (2 : ℝ) ^ (-c / s)) := by
          have h1 : ∀ x : α, Pstar.pmf x * (if x = x₀ then (2 : ℝ) ^ (-c / s) else 1) =
              Pstar.pmf x - if x = x₀ then Pstar.pmf x₀ * (1 - (2 : ℝ) ^ (-c / s)) else 0 := fun x => by
            split_ifs with hx
            · subst hx; ring
            · ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ x₀)]
        rw [hsplit, Pstar.sum_one] }
  have hR_pos : ∀ x, 0 < R.pmf x := fun x => by
    dsimp [R]; refine div_pos (mul_pos (hPstar x) ?_) hZ_pos; split_ifs <;> linarith
  have hkl_nn : 0 ≤ klDivergence P R := klDivergence_nonneg P R (fun x h => absurd h (hR_pos x).ne')
  have hid : s * klDivergence P Pstar + c * P.pmf x₀ = s * klDivergence P R - s * log2 Z := by
    unfold klDivergence
    rw [Finset.mul_sum, Finset.mul_sum]
    have hc_sum : c * P.pmf x₀ = ∑ x : α, if x = x₀ then c * P.pmf x else 0 := by
      simp
    have hZ_sum : s * log2 Z = ∑ x : α, s * P.pmf x * log2 Z := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, P.sum_one, mul_one]
    rw [hc_sum, hZ_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : P.pmf x ≤ 0
    · have hx0 : P.pmf x = 0 := le_antisymm hx (P.nonneg x)
      simp [hx0]
    · have hxp : 0 < P.pmf x := not_le.mp hx
      simp only [hx, ↓reduceIte]
      have hRx : R.pmf x = Pstar.pmf x * (if x = x₀ then (2 : ℝ) ^ (-c / s) else 1) / Z := rfl
      rw [hRx]
      by_cases heq : x = x₀
      · subst heq
        simp only [↓reduceIte]
        unfold log2
        rw [Real.log_div hxp.ne' (hPstar x).ne',
          Real.log_div hxp.ne' (div_pos (mul_pos (hPstar x) hpow_pos) hZ_pos).ne',
          Real.log_div (mul_pos (hPstar x) hpow_pos).ne' hZ_pos.ne',
          Real.log_mul (hPstar x).ne' hpow_pos.ne',
          Real.log_rpow h2pos]
        field_simp [hs.ne', (Real.log_pos one_lt_two).ne']; ring
      · simp only [heq, ↓reduceIte, mul_one, add_zero]
        unfold log2
        rw [Real.log_div hxp.ne' (hPstar x).ne',
          Real.log_div hxp.ne' (div_pos (hPstar x) hZ_pos).ne',
          Real.log_div (hPstar x).ne' hZ_pos.ne']
        ring
  nlinarith

/-- Binary entropy lower bound `h_2(t) ≥ 2 min(t, 1 - t)` on `[0, 1]`. -/
lemma binaryEntropy_ge_two_min {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * min t (1 - t) ≤ binaryEntropy t := by
  by_cases h0 : t = 0
  · subst h0; unfold binaryEntropy negPLogP; simp [log2]
  by_cases h1 : t = 1
  · subst h1; unfold binaryEntropy negPLogP; simp [log2]
  have ht0' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
  have ht1' : t < 1 := lt_of_le_of_ne ht1 h1
  -- By symmetry, reduce to t ≤ 1/2
  suffices hhalf : ∀ u : ℝ, 0 < u → u ≤ 1 / 2 → 2 * u ≤ binaryEntropy u by
    by_cases hle : t ≤ 1 / 2
    · rw [min_eq_left (by linarith)]; exact hhalf t ht0' hle
    · rw [min_eq_right (by linarith)]
      have hsym : binaryEntropy t = binaryEntropy (1 - t) := by
        unfold binaryEntropy; ring_nf
      rw [hsym]; exact hhalf (1 - t) (by linarith) (by linarith)
  intro u hu0 hu1
  -- Since u ≤ 1/2, -log2 u ≥ 1 and -log2 (1 - u) ≥ 0, wait: we want 2u ≤ -u log2 u - (1-u) log2 (1-u).
  -- Actually binaryEntropy is concave on [0, 1/2] with binaryEntropy 0 = 0 and binaryEntropy (1/2) = 1!
  -- Direct proof: g(u) = binaryEntropy u - 2 u has g(0) = 0, g(1/2) = 0, and g''(u) < 0 on (0, 1/2)!
  -- Even simpler: -log2 u ≥ 1, so -u log2 u ≥ u; and -(1-u) log2 (1-u) ≥ u (for u ∈ (0, 1/2]):
  -- Indeed, log(1-u) ≤ -u, so -(1-u) log2(1-u) ≥ (1-u) u / ln 2 ≥ (1/2) u / ln 2? No, 1/(2 ln 2) ≈ 0.72 < 1!
  -- Use exact concavity of shannonEntropy on Bool: (2u) * 1 + (1 - 2u) * 0 ≤ H(Bern(u))!
  let P_unif : ProbDist Bool :=
    { pmf := fun _ => 1 / 2, nonneg := fun _ => by norm_num, sum_one := by simp }
  let P_zero : ProbDist Bool :=
    { pmf := fun b => if b then 0 else 1, nonneg := fun b => by cases b <;> norm_num, sum_one := by simp }
  let P_u : ProbDist Bool := mixDist (2 * u) (by linarith) (by linarith) P_unif P_zero
  have hH_unif : shannonEntropy P_unif = 1 := by
    unfold shannonEntropy P_unif
    simp only [Fintype.sum_bool, negPLogP, log2]
    rw [if_neg (by norm_num)]
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hlog]; field_simp [(Real.log_pos one_lt_two).ne']; ring
  have hH_zero : shannonEntropy P_zero = 0 := by
    unfold shannonEntropy P_zero
    simp [Fintype.sum_bool, negPLogP, log2]
  have hH_u : shannonEntropy P_u = binaryEntropy u := by
    unfold shannonEntropy binaryEntropy P_u mixDist P_unif P_zero
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, mul_one]
    rw [show 2 * u * (1 / 2) = u by ring, show u + (1 - 2 * u) = 1 - u by ring]
  by_cases hu_half : u = 1 / 2
  · subst hu_half
    have : P_u = P_unif := by apply probDist_ext; intro b; cases b <;> simp [P_u, mixDist, P_unif, P_zero] <;> ring
    rw [← hH_u, this, hH_unif]; norm_num
  · have hu_lt : u < 1 / 2 := lt_of_le_of_ne hu1 hu_half
    have hne : P_unif ≠ P_zero := by
      intro h; have := congr_arg (fun d => d.pmf true) h; simp [P_unif, P_zero] at this
    have hsc := shannonEntropy_strictConcave (by linarith : 0 < 2 * u) (by linarith : 2 * u < 1) hne
    change (2 * u) * shannonEntropy P_unif + (1 - 2 * u) * shannonEntropy P_zero < shannonEntropy P_u at hsc
    rw [hH_unif, hH_zero, hH_u] at hsc; linarith

/-- Cross-entropy lower bound: for `w₁, w₂ ≥ 0` and `q₁, q₂ > 0` with `q₁ + q₂ ≤ 1`,
`w₁ log₂(1/q₁) + w₂ log₂(1/q₂) ≥ 2 min(w₁, w₂)`. -/
lemma two_point_cross_entropy_lb {w₁ w₂ q₁ q₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hqsum : q₁ + q₂ ≤ 1) :
    2 * min w₁ w₂ ≤ w₁ * log2 (1 / q₁) + w₂ * log2 (1 / q₂) := by
  by_cases hsum : w₁ + w₂ = 0
  · have h1 : w₁ = 0 := by linarith
    have h2 : w₂ = 0 := by linarith
    simp [h1, h2]
  have hsum_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm hsum)
  -- Normalize q' = (q₁/(q₁+q₂), q₂/(q₁+q₂)); since q₁+q₂ ≤ 1, log2(1/q_i) ≥ log2(1/q'_i)
  let s := q₁ + q₂
  have hs_pos : 0 < s := add_pos hq₁ hq₂
  have hq1_le : log2 (1 / (q₁ / s)) ≤ log2 (1 / q₁) := by
    unfold log2
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (Real.log_pos one_lt_two).le
    rw [div_le_div_iff₀ (div_pos hq₁ hs_pos) hq₁, one_mul, one_mul]
    exact (le_div_iff₀ hs_pos).mpr (by nlinarith)
  have hq2_le : log2 (1 / (q₂ / s)) ≤ log2 (1 / q₂) := by
    unfold log2
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (Real.log_pos one_lt_two).le
    rw [div_le_div_iff₀ (div_pos hq₂ hs_pos) hq₂, one_mul, one_mul]
    exact (le_div_iff₀ hs_pos).mpr (by nlinarith)
  -- Now compare with (w₁ + w₂) * h_2(w₁ / (w₁ + w₂)) via D_KL ≥ 0 on Bool!
  let Pw : ProbDist Bool :=
    { pmf := fun b => if b then w₁ / (w₁ + w₂) else w₂ / (w₁ + w₂)
      nonneg := fun b => by cases b <;> positivity
      sum_one := by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; field_simp [hsum_pos.ne'] }
  let Pq : ProbDist Bool :=
    { pmf := fun b => if b then q₁ / s else q₂ / s
      nonneg := fun b => by cases b <;> positivity
      sum_one := by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; dsimp only [s]; field_simp [hs_pos.ne'] }
  have hPq_pos : ∀ b, 0 < Pq.pmf b := fun b => by cases b <;> simp [Pq] <;> positivity
  have hkl : 0 ≤ klDivergence Pw Pq := klDivergence_nonneg Pw Pq (fun b h => absurd h (hPq_pos b).ne')
  have hcross : (w₁ + w₂) * binaryEntropy (w₁ / (w₁ + w₂)) ≤
      w₁ * log2 (1 / (q₁ / s)) + w₂ * log2 (1 / (q₂ / s)) := by
    have hmul : 0 ≤ (w₁ + w₂) * klDivergence Pw Pq := mul_nonneg hsum_pos.le hkl
    have hid : (w₁ + w₂) * klDivergence Pw Pq =
        (w₁ * log2 (1 / (q₁ / s)) + w₂ * log2 (1 / (q₂ / s))) -
        (w₁ + w₂) * binaryEntropy (w₁ / (w₁ + w₂)) := by
      unfold klDivergence binaryEntropy negPLogP Pw Pq
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      have h1m : 1 - w₁ / (w₁ + w₂) = w₂ / (w₁ + w₂) := by field_simp [hsum_pos.ne']; ring
      rw [h1m]
      by_cases hw1 : w₁ = 0
      · subst hw1
        have hw2p : 0 < w₂ := by linarith
        simp only [zero_div, le_refl, ↓reduceIte, zero_mul, zero_add, div_self hw2p.ne',
          not_le.mpr one_pos, log2, Real.log_one, zero_div, sub_zero, neg_zero, mul_zero,
          one_mul, add_zero]
      · by_cases hw2 : w₂ = 0
        · subst hw2
          have hw1p : 0 < w₁ := by linarith
          simp only [add_zero, div_self hw1p.ne', not_le.mpr one_pos, ↓reduceIte, zero_div, le_refl,
            log2, Real.log_one, zero_div, mul_zero, zero_mul, sub_zero, neg_zero, one_mul]
        · have hw1p : 0 < w₁ := lt_of_le_of_ne hw₁ (Ne.symm hw1)
          have hw2p : 0 < w₂ := lt_of_le_of_ne hw₂ (Ne.symm hw2)
          have hr1 : 0 < w₁ / (w₁ + w₂) := div_pos hw1p hsum_pos
          have hr2 : 0 < w₂ / (w₁ + w₂) := div_pos hw2p hsum_pos
          simp only [not_le.mpr hr1, not_le.mpr hr2, ↓reduceIte]
          unfold log2
          rw [Real.log_div hr1.ne' (div_pos hq₁ hs_pos).ne',
            Real.log_div hr2.ne' (div_pos hq₂ hs_pos).ne',
            Real.log_div one_ne_zero (div_pos hq₁ hs_pos).ne',
            Real.log_div one_ne_zero (div_pos hq₂ hs_pos).ne', Real.log_one]
          field_simp [hsum_pos.ne', (Real.log_pos one_lt_two).ne']; ring
    linarith
  have hbin := binaryEntropy_ge_two_min (div_nonneg hw₁ hsum_pos.le) ((div_le_one hsum_pos).mpr (by linarith))
  have hmin_eq : (w₁ + w₂) * (2 * min (w₁ / (w₁ + w₂)) (1 - w₁ / (w₁ + w₂))) = 2 * min w₁ w₂ := by
    have h1m : 1 - w₁ / (w₁ + w₂) = w₂ / (w₁ + w₂) := by field_simp [hsum_pos.ne']; ring
    rw [h1m]
    rcases le_total w₁ w₂ with hle | hle
    · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right hle hsum_pos.le)]; field_simp [hsum_pos.ne']
    · rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right hle hsum_pos.le)]; field_simp [hsum_pos.ne']
  have hstep1 : 2 * min w₁ w₂ ≤ (w₁ + w₂) * binaryEntropy (w₁ / (w₁ + w₂)) := by
    rw [← hmin_eq]; exact mul_le_mul_of_nonneg_left hbin hsum_pos.le
  have hstep2 : w₁ * log2 (1 / (q₁ / s)) + w₂ * log2 (1 / (q₂ / s)) ≤
      w₁ * log2 (1 / q₁) + w₂ * log2 (1 / q₂) :=
    add_le_add (mul_le_mul_of_nonneg_left hq1_le hw₁) (mul_le_mul_of_nonneg_left hq2_le hw₂)
  linarith

/-! ### Theorem 6, Part 1: Strict finite-block subadditivity -/

/-- Constant-`false` on first `m` bits, constant-`true` on last `n` bits (word `u = (0^m, 1^n)`). -/
def wordU (m n : ℕ) : Word (m + n) :=
  fun i => decide (m ≤ i.1)

/-- Constant-`true` on first `m` bits, constant-`false` on last `n` bits (word `v = (1^m, 0^n)`). -/
def wordV (m n : ℕ) : Word (m + n) :=
  fun i => decide (i.1 < m)

/-- **Theorem 6, Part 1 (`thm:finite-brackets`, Strict Finite-Block Subadditivity):**
For `p ∈ (0, 1)` and `m, n ≥ 1`, let `P_m^*(p)` and `P_n^*(p)` be the unique maximizers of
`J_m(p)` and `J_n(p)`, `P^* = P_m^*(p) ⊗ P_n^*(p)` on `{0, 1}^{m+n}`, `s = p^{m+n}`,
`b_m = m p (1-p)^{m+n-1}`, `b_n = n p (1-p)^{m+n-1}`, `u = (0^m, 1^n)`, `v = (1^m, 0^n)`. Then:
1. `J_{m+n}(p) ≤ J_m(p) + J_n(p) - min(-s log₂(1 - P^*(u)(1 - 2^{-2 b_m / s})), -s log₂(1 - P^*(v)(1 - 2^{-2 b_n / s})))`
   `< J_m(p) + J_n(p)`.
2. `F(p) ≤ J_{2n}(p) / (2n) < J_n(p) / n` for every `n ≥ 1`. -/
theorem thm_finite_brackets_strict_subadd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Pm : ProbDist (Word m)) (hPm : deletionChannelMI (1 - p) m Pm = J m p)
    (Pn : ProbDist (Word n)) (hPn : deletionChannelMI (1 - p) n Pn = J n p) :
    let Pstar : ProbDist (Word (m + n)) := (prodDist Pm Pn).map (splitWordEquiv m n).symm
    let s : ℝ := p ^ (m + n)
    let bm : ℝ := (m : ℝ) * p * (1 - p) ^ (m + n - 1)
    let bn : ℝ := (n : ℝ) * p * (1 - p) ^ (m + n - 1)
    let gap : ℝ := min
      (-s * log2 (1 - Pstar.pmf (wordU m n) * (1 - (2 : ℝ) ^ (-(2 * bm) / s))))
      (-s * log2 (1 - Pstar.pmf (wordV m n) * (1 - (2 : ℝ) ^ (-(2 * bn) / s))))
    0 < gap ∧ J (m + n) p ≤ J m p + J n p - gap := by
  classical
  intro Pstar s bm bn gap
  have hfull_m := full_support_maximizer hp0 hp1 Pm hPm
  have hfull_n := full_support_maximizer hp0 hp1 Pn hPn
  have hPstar_pmf : ∀ x : Word (m + n),
      Pstar.pmf x = Pm.pmf (splitWordEquiv m n x).1 * Pn.pmf (splitWordEquiv m n x).2 := fun x => by
    simp only [Pstar, ProbDist.map, prodDist]
    rw [Finset.sum_eq_single (splitWordEquiv m n x)]
    · simp
    · intro ab _ hab
      have : (splitWordEquiv m n).symm ab ≠ x := fun h => hab (by rw [← h, Equiv.apply_symm_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPstar_pos : ∀ x : Word (m + n), 0 < Pstar.pmf x := fun x => by
    rw [hPstar_pmf]; exact mul_pos (hfull_m _) (hfull_n _)
  have hs_pos : 0 < s := pow_pos hp0 (m + n)
  have hbm_pos : 0 < bm := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have : 0 < 1 - p := by linarith
    positivity
  have hbn_pos : 0 < bn := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have : 0 < 1 - p := by linarith
    positivity
  have hgap_pos : 0 < gap := lt_min
    (gibbs_variational_bound Pstar Pstar hPstar_pos (wordU m n) hs_pos (by linarith : 0 < 2 * bm)).1
    (gibbs_variational_bound Pstar Pstar hPstar_pos (wordV m n) hs_pos (by linarith : 0 < 2 * bn)).1
  refine ⟨hgap_pos, ?_⟩
  -- Prove J_m(p) + J_n(p) - I_P(X; Y) ≥ gap for every input distribution P on Word (m + n)
  let P₀ : ProbDist (Word (m + n)) := pointDist (fun _ => false)
  unfold J binaryDeletionMaxMI
  refine csSup_le ⟨_, ⟨P₀, rfl⟩⟩ ?_
  rintro _ ⟨P, rfl⟩
  -- Let W_m, W_n be the block deletion channels and Q_m, Q_n the optimal output laws
  let Wm := deletionDMC p hp0.le hp1.le m
  let Wn := deletionDMC p hp0.le hp1.le n
  let Qm := (Wm.joint Pm).snd
  let Qn := (Wn.joint Pn).snd
  let Wmn : DMC (Word (m + n)) (DelOut m × DelOut n) :=
    { trans := fun x z => Wm.trans (splitWordEquiv m n x).1 z.1 * Wn.trans (splitWordEquiv m n x).2 z.2
      nonneg := fun x z => mul_nonneg (Wm.nonneg _ _) (Wn.nonneg _ _)
      sum_one := fun x => by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, Wn.sum_one, mul_one, Wm.sum_one] }
  let PXZ : ProbDist (Word (m + n) × (DelOut m × DelOut n)) := Wmn.joint P
  let PZ : ProbDist (DelOut m × DelOut n) := PXZ.snd
  let Qmn : ProbDist (DelOut m × DelOut n) := prodDist Qm Qn
  -- Step 1: Compensation identity J_m + J_n - I(X; Z) = D_KL(P_Z ‖ Q_m ⊗ Q_n)
  have hkkt_m := kkt_maximizer_eq hp0 hp1 Pm hPm
  have hkkt_n := kkt_maximizer_eq hp0 hp1 Pn hPn
  have hQmn_pos : ∀ z : DelOut m × DelOut n, 0 < Qmn.pmf z := fun z => by
    -- Positive because Wm, Wn have positive transitions from padded words and Pm, Pn have full support
    have hQm_pos : ∀ y : DelOut m, 0 < Qm.pmf y := fun y => by
      let x : Word m := fun i => if h : i.1 < y.1.1 then y.2 ⟨i.1, h⟩ else false
      let D : Fin m → Bool := fun i => decide (i.1 < y.1.1)
      have hmask : applyMask x D = List.ofFn y.2 := by
        unfold applyMask
        have hfilt : (List.finRange m).filter (fun i => D i) =
            (List.finRange y.1.1).map (fun j => ⟨j.1, by have := y.1.2; omega⟩) :=
          finRange_filter_lt m y.1.1 (Nat.lt_succ_iff.mp y.1.2)
        rw [hfilt, List.map_map]
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          have hky : k < y.1.1 := by simpa using hk2
          simp [x, hky]
      have hcnt : 0 < subseqCount (List.ofFn x) (List.ofFn y.2) := by
        rw [subseqCount_eq_card_masks, Finset.card_pos]
        exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmask⟩⟩
      have htp : 0 < Wm.trans x y := by
        simp only [Wm, deletionDMC, deletionProb, List.length_ofFn, sub_sub_cancel]
        rw [if_pos (Nat.lt_succ_iff.mp y.1.2)]
        have : (0 : ℝ) < subseqCount (List.ofFn x) (List.ofFn y.2) := Nat.cast_pos.mpr hcnt
        have : 0 < 1 - p := by linarith
        positivity
      calc 0 < Pm.pmf x * Wm.trans x y := mul_pos (hfull_m x) htp
        _ ≤ Qm.pmf y := Finset.single_le_sum (fun x' _ => mul_nonneg (Pm.nonneg x') (Wm.nonneg x' y)) (Finset.mem_univ x)
    have hQn_pos : ∀ y : DelOut n, 0 < Qn.pmf y := fun y => by
      let x : Word n := fun i => if h : i.1 < y.1.1 then y.2 ⟨i.1, h⟩ else false
      let D : Fin n → Bool := fun i => decide (i.1 < y.1.1)
      have hmask : applyMask x D = List.ofFn y.2 := by
        unfold applyMask
        have hfilt : (List.finRange n).filter (fun i => D i) =
            (List.finRange y.1.1).map (fun j => ⟨j.1, by have := y.1.2; omega⟩) :=
          finRange_filter_lt n y.1.1 (Nat.lt_succ_iff.mp y.1.2)
        rw [hfilt, List.map_map]
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          have hky : k < y.1.1 := by simpa using hk2
          simp [x, hky]
      have hcnt : 0 < subseqCount (List.ofFn x) (List.ofFn y.2) := by
        rw [subseqCount_eq_card_masks, Finset.card_pos]
        exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmask⟩⟩
      have htp : 0 < Wn.trans x y := by
        simp only [Wn, deletionDMC, deletionProb, List.length_ofFn, sub_sub_cancel]
        rw [if_pos (Nat.lt_succ_iff.mp y.1.2)]
        have : (0 : ℝ) < subseqCount (List.ofFn x) (List.ofFn y.2) := Nat.cast_pos.mpr hcnt
        have : 0 < 1 - p := by linarith
        positivity
      calc 0 < Pn.pmf x * Wn.trans x y := mul_pos (hfull_n x) htp
        _ ≤ Qn.pmf y := Finset.single_le_sum (fun x' _ => mul_nonneg (Pn.nonneg x') (Wn.nonneg x' y)) (Finset.mem_univ x)
    exact mul_pos (hQm_pos z.1) (hQn_pos z.2)
  have hcomp : J m p + J n p - mutualInfo PXZ = klDivergence PZ Qmn := by
    -- For every x, D_KL(Wmn(·|x) ‖ Qmn) = D_KL(Wm(·|x₁) ‖ Qm) + D_KL(Wn(·|x₂) ‖ Qn) = J_m + J_n
    have hrow_kl : ∀ x : Word (m + n), klDivergence (dmcRow Wmn x) Qmn = J m p + J n p := fun x => by
      rw [← hkkt_m (splitWordEquiv m n x).1, ← hkkt_n (splitWordEquiv m n x).2]
      unfold klDivergence dmcRow Wmn Qmn prodDist
      rw [Fintype.sum_prod_type]
      have hterm : ∀ z1 : DelOut m,
          ∑ z2 : DelOut n,
            (if Wm.trans (splitWordEquiv m n x).1 z1 * Wn.trans (splitWordEquiv m n x).2 z2 ≤ 0 then 0
             else Wm.trans (splitWordEquiv m n x).1 z1 * Wn.trans (splitWordEquiv m n x).2 z2 *
               log2 ((Wm.trans (splitWordEquiv m n x).1 z1 * Wn.trans (splitWordEquiv m n x).2 z2) /
                 (Qm.pmf z1 * Qn.pmf z2))) =
          (if Wm.trans (splitWordEquiv m n x).1 z1 ≤ 0 then 0
           else Wm.trans (splitWordEquiv m n x).1 z1 * log2 (Wm.trans (splitWordEquiv m n x).1 z1 / Qm.pmf z1)) +
          Wm.trans (splitWordEquiv m n x).1 z1 *
            ∑ z2 : DelOut n,
              (if Wn.trans (splitWordEquiv m n x).2 z2 ≤ 0 then 0
               else Wn.trans (splitWordEquiv m n x).2 z2 * log2 (Wn.trans (splitWordEquiv m n x).2 z2 / Qn.pmf z2)) := fun z1 => by
        by_cases hz1 : Wm.trans (splitWordEquiv m n x).1 z1 ≤ 0
        · have hz10 : Wm.trans (splitWordEquiv m n x).1 z1 = 0 := le_antisymm hz1 (Wm.nonneg _ _)
          simp [hz10]
        · have hz1p : 0 < Wm.trans (splitWordEquiv m n x).1 z1 := not_le.mp hz1
          rw [if_neg hz1, Finset.mul_sum]
          have hadd : ∀ z2 : DelOut n,
              (if Wm.trans (splitWordEquiv m n x).1 z1 * Wn.trans (splitWordEquiv m n x).2 z2 ≤ 0 then 0
               else Wm.trans (splitWordEquiv m n x).1 z1 * Wn.trans (splitWordEquiv m n x).2 z2 *
                 log2 ((Wm.trans (splitWordEquiv m n x).1 z1 * Wn.trans (splitWordEquiv m n x).2 z2) /
                   (Qm.pmf z1 * Qn.pmf z2))) =
              Wn.trans (splitWordEquiv m n x).2 z2 *
                (Wm.trans (splitWordEquiv m n x).1 z1 * log2 (Wm.trans (splitWordEquiv m n x).1 z1 / Qm.pmf z1)) +
              Wm.trans (splitWordEquiv m n x).1 z1 *
                (if Wn.trans (splitWordEquiv m n x).2 z2 ≤ 0 then 0
                 else Wn.trans (splitWordEquiv m n x).2 z2 * log2 (Wn.trans (splitWordEquiv m n x).2 z2 / Qn.pmf z2)) := fun z2 => by
            by_cases hz2 : Wn.trans (splitWordEquiv m n x).2 z2 ≤ 0
            · have hz20 : Wn.trans (splitWordEquiv m n x).2 z2 = 0 := le_antisymm hz2 (Wn.nonneg _ _)
              simp [hz20]
            · have hz2p : 0 < Wn.trans (splitWordEquiv m n x).2 z2 := not_le.mp hz2
              have hprod : 0 < Wm.trans (splitWordEquiv m n x).1 z1 * Wn.trans (splitWordEquiv m n x).2 z2 := mul_pos hz1p hz2p
              rw [if_neg (not_le.mpr hprod), if_neg hz2]
              have hQ1p : 0 < Qm.pmf z1 := by
                have := hQmn_pos (z1, z2); dsimp [Qmn, prodDist] at this
                by_contra h; have h0 : Qm.pmf z1 = 0 := le_antisymm (not_lt.mp h) (Qm.nonneg z1); simp [h0] at this
              have hQ2p : 0 < Qn.pmf z2 := by
                have := hQmn_pos (z1, z2); dsimp [Qmn, prodDist] at this
                by_contra h; have h0 : Qn.pmf z2 = 0 := le_antisymm (not_lt.mp h) (Qn.nonneg z2); simp [h0] at this
              unfold log2
              rw [Real.log_div hprod.ne' (mul_pos hQ1p hQ2p).ne',
                Real.log_mul hz1p.ne' hz2p.ne', Real.log_mul hQ1p.ne' hQ2p.ne',
                Real.log_div hz1p.ne' hQ1p.ne', Real.log_div hz2p.ne' hQ2p.ne']
              ring
          simp_rw [hadd, Finset.sum_add_distrib, ← Finset.sum_mul, Wn.sum_one, one_mul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Wm.sum_one, one_mul]
      rfl
    -- Average hrow_kl over P: J_m + J_n = ∑ x P(x) D_KL(Wmn(·|x) ‖ Qmn) = I(X; Z) + D_KL(PZ ‖ Qmn)
    have havg : J m p + J n p = ∑ x : Word (m + n), P.pmf x * klDivergence (dmcRow Wmn x) Qmn := by
      simp_rw [hrow_kl, ← Finset.sum_mul, P.sum_one, one_mul]
    have hmi_eq : mutualInfo PXZ = shannonEntropy PZ - ∑ x : Word (m + n), P.pmf x * ∑ z, negPLogP (Wmn.trans x z) :=
      mutualInfo_eq_entropy_output_sub Wmn P
    rw [havg, hmi_eq]
    unfold klDivergence shannonEntropy dmcRow
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsub : ∀ z : DelOut m × DelOut n,
        (∑ x : Word (m + n), P.pmf x * (if Wmn.trans x z ≤ 0 then 0 else Wmn.trans x z * log2 (Wmn.trans x z / Qmn.pmf z))) -
        (negPLogP (PZ.pmf z) - ∑ x : Word (m + n), P.pmf x * negPLogP (Wmn.trans x z)) =
        if PZ.pmf z ≤ 0 then 0 else PZ.pmf z * log2 (PZ.pmf z / Qmn.pmf z) := fun z => by
      have hPZ : PZ.pmf z = ∑ x : Word (m + n), P.pmf x * Wmn.trans x z := rfl
      have hterm : ∀ x : Word (m + n),
          P.pmf x * (if Wmn.trans x z ≤ 0 then 0 else Wmn.trans x z * log2 (Wmn.trans x z / Qmn.pmf z)) +
          P.pmf x * negPLogP (Wmn.trans x z) = -(P.pmf x * Wmn.trans x z) * log2 (Qmn.pmf z) := fun x => by
        by_cases hw : Wmn.trans x z ≤ 0
        · have hw0 : Wmn.trans x z = 0 := le_antisymm hw (Wmn.nonneg x z)
          simp [hw0, negPLogP]
        · have hwp : 0 < Wmn.trans x z := not_le.mp hw
          simp only [hw, ↓reduceIte, negPLogP, log2, Real.log_div hwp.ne' (hQmn_pos z).ne']
          ring
      have hcomb : (∑ x : Word (m + n), P.pmf x * (if Wmn.trans x z ≤ 0 then 0 else Wmn.trans x z * log2 (Wmn.trans x z / Qmn.pmf z))) +
          (∑ x : Word (m + n), P.pmf x * negPLogP (Wmn.trans x z)) = -PZ.pmf z * log2 (Qmn.pmf z) := by
        rw [← Finset.sum_add_distrib]
        simp_rw [hterm]
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← hPZ]
      by_cases hPz : PZ.pmf z ≤ 0
      · have hPz0 : PZ.pmf z = 0 := le_antisymm hPz (PZ.nonneg z)
        rw [if_pos hPz]; simp only [hPz0, negPLogP, le_refl, ↓reduceIte, neg_zero, zero_mul] at hcomb ⊢; linarith
      · have hPzp : 0 < PZ.pmf z := not_le.mp hPz
        rw [if_neg hPz]
        have hnp : negPLogP (PZ.pmf z) = -(PZ.pmf z * log2 (PZ.pmf z)) := by
          unfold negPLogP; rw [if_neg hPz]; ring
        rw [hnp]
        unfold log2 at hcomb ⊢
        rw [Real.log_div hPzp.ne' (hQmn_pos z).ne']
        have hsplit : PZ.pmf z * ((Real.log (PZ.pmf z) - Real.log (Qmn.pmf z)) / Real.log 2) =
            PZ.pmf z * (Real.log (PZ.pmf z) / Real.log 2) - PZ.pmf z * (Real.log (Qmn.pmf z) / Real.log 2) := by ring
        rw [hsplit]
        linarith
    have hsum_comb :
        (∑ z : DelOut m × DelOut n, ∑ x : Word (m + n),
          P.pmf x * (if Wmn.trans x z ≤ 0 then 0 else Wmn.trans x z * log2 (Wmn.trans x z / Qmn.pmf z))) -
        ((∑ z : DelOut m × DelOut n, negPLogP (PZ.pmf z)) -
          ∑ z : DelOut m × DelOut n, ∑ x : Word (m + n), P.pmf x * negPLogP (Wmn.trans x z)) =
        ∑ z : DelOut m × DelOut n, if PZ.pmf z ≤ 0 then 0 else PZ.pmf z * log2 (PZ.pmf z / Qmn.pmf z) := by
      have h1 : ∀ a b c : DelOut m × DelOut n → ℝ,
          (∑ z, a z) - ((∑ z, b z) - ∑ z, c z) = ∑ z, (a z - (b z - c z)) := fun a b c => by
        simp_rw [Finset.sum_sub_distrib]
      rw [h1]; exact Finset.sum_congr rfl fun z _ => hsub z
    have hswap : ∑ x : Word (m + n), ∑ z : DelOut m × DelOut n, P.pmf x * negPLogP (Wmn.trans x z) =
        ∑ z : DelOut m × DelOut n, ∑ x : Word (m + n), P.pmf x * negPLogP (Wmn.trans x z) := Finset.sum_comm
    rw [hswap]; exact hsum_comb
  -- Step 2: Lower bound D_KL(P_Z ‖ Q_m ⊗ Q_n) ≥ s * D_KL(P ‖ P^*) by restricting to full-length (m, n)
  have hkl_ge_s : s * klDivergence P Pstar ≤ klDivergence PZ Qmn := by
    have hfull_PZ : ∀ x : Word (m + n),
        PZ.pmf (⟨⟨m, Nat.lt_succ_self m⟩, (splitWordEquiv m n x).1⟩,
                ⟨⟨n, Nat.lt_succ_self n⟩, (splitWordEquiv m n x).2⟩) = s * P.pmf x := fun x => by
      simp only [PZ, PXZ, ProbDist.snd, DMC.joint, Wmn]
      rw [Finset.sum_eq_single x]
      · have hm1 : Wm.trans (splitWordEquiv m n x).1 ⟨⟨m, Nat.lt_succ_self m⟩, (splitWordEquiv m n x).1⟩ = p ^ m := by
          simp only [Wm, deletionDMC, deletionProb, List.length_ofFn, le_refl, ↓reduceIte,
            sub_sub_cancel, Nat.sub_self, pow_zero, mul_one]
          have hcnt : subseqCount (List.ofFn (splitWordEquiv m n x).1) (List.ofFn (splitWordEquiv m n x).1) = 1 := by
            rw [subseqCount_eq_card_masks]
            have hfilt : Finset.univ.filter (fun D : Fin m → Bool => applyMask (splitWordEquiv m n x).1 D = List.ofFn (splitWordEquiv m n x).1) = {fun _ => true} := by
              ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hD
                have hcard : (Finset.univ.filter (fun i : Fin m => D i = true)).card = m := by
                  rw [← length_applyMask _ D, hD, List.length_ofFn]
                have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                  (show (Finset.univ : Finset (Fin m)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
                funext i; exact (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
              · rintro rfl; unfold applyMask; simp [List.ofFn_eq_map]
            rw [hfilt, Finset.card_singleton]
          simp [hcnt]
        have hn1 : Wn.trans (splitWordEquiv m n x).2 ⟨⟨n, Nat.lt_succ_self n⟩, (splitWordEquiv m n x).2⟩ = p ^ n := by
          simp only [Wn, deletionDMC, deletionProb, List.length_ofFn, le_refl, ↓reduceIte,
            sub_sub_cancel, Nat.sub_self, pow_zero, mul_one]
          have hcnt : subseqCount (List.ofFn (splitWordEquiv m n x).2) (List.ofFn (splitWordEquiv m n x).2) = 1 := by
            rw [subseqCount_eq_card_masks]
            have hfilt : Finset.univ.filter (fun D : Fin n → Bool => applyMask (splitWordEquiv m n x).2 D = List.ofFn (splitWordEquiv m n x).2) = {fun _ => true} := by
              ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hD
                have hcard : (Finset.univ.filter (fun i : Fin n => D i = true)).card = n := by
                  rw [← length_applyMask _ D, hD, List.length_ofFn]
                have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                  (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
                funext i; exact (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
              · rintro rfl; unfold applyMask; simp [List.ofFn_eq_map]
            rw [hfilt, Finset.card_singleton]
          simp [hcnt]
        rw [hm1, hn1]; dsimp [s]; rw [pow_add]; ring
      · intro x' _ hx'
        have hne : splitWordEquiv m n x' ≠ splitWordEquiv m n x := fun h => hx' ((splitWordEquiv m n).injective h)
        have h0 : Wm.trans (splitWordEquiv m n x').1 ⟨⟨m, Nat.lt_succ_self m⟩, (splitWordEquiv m n x).1⟩ *
            Wn.trans (splitWordEquiv m n x').2 ⟨⟨n, Nat.lt_succ_self n⟩, (splitWordEquiv m n x).2⟩ = 0 := by
          by_cases h1 : (splitWordEquiv m n x').1 = (splitWordEquiv m n x).1
          · have h2 : (splitWordEquiv m n x').2 ≠ (splitWordEquiv m n x).2 := fun h2 => hne (Prod.ext h1 h2)
            have hc0 : subseqCount (List.ofFn (splitWordEquiv m n x').2) (List.ofFn (splitWordEquiv m n x).2) = 0 := by
              rw [subseqCount_eq_card_masks, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro D hD
              have hmask := (Finset.mem_filter.mp hD).2
              have hcard : (Finset.univ.filter (fun i : Fin n => D i = true)).card = n := by
                rw [← length_applyMask _ D, hmask, List.length_ofFn]
              have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
              have hDtrue : D = fun _ => true := funext fun i =>
                (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
              subst hDtrue
              exact h2 (List.ofFn_injective (by simpa [applyMask, List.ofFn_eq_map] using hmask))
            simp [Wn, deletionDMC, deletionProb, hc0]
          · have hc0 : subseqCount (List.ofFn (splitWordEquiv m n x').1) (List.ofFn (splitWordEquiv m n x).1) = 0 := by
              rw [subseqCount_eq_card_masks, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro D hD
              have hmask := (Finset.mem_filter.mp hD).2
              have hcard : (Finset.univ.filter (fun i : Fin m => D i = true)).card = m := by
                rw [← length_applyMask _ D, hmask, List.length_ofFn]
              have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                (show (Finset.univ : Finset (Fin m)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
              have hDtrue : D = fun _ => true := funext fun i =>
                (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
              subst hDtrue
              exact h1 (List.ofFn_injective (by simpa [applyMask, List.ofFn_eq_map] using hmask))
            simp [Wm, deletionDMC, deletionProb, hc0]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hfull_Qmn : ∀ x : Word (m + n),
        Qmn.pmf (⟨⟨m, Nat.lt_succ_self m⟩, (splitWordEquiv m n x).1⟩,
                 ⟨⟨n, Nat.lt_succ_self n⟩, (splitWordEquiv m n x).2⟩) = s * Pstar.pmf x := fun x => by
      have h1 : Qm.pmf ⟨⟨m, Nat.lt_succ_self m⟩, (splitWordEquiv m n x).1⟩ = p ^ m * Pm.pmf (splitWordEquiv m n x).1 := by
        -- Same as hfull_PZ for single block
        simp only [Qm, ProbDist.snd, DMC.joint]
        rw [Finset.sum_eq_single (splitWordEquiv m n x).1]
        · simp only [Wm, deletionDMC, deletionProb, List.length_ofFn, le_refl, ↓reduceIte,
            sub_sub_cancel, Nat.sub_self, pow_zero, mul_one]
          have hcnt : subseqCount (List.ofFn (splitWordEquiv m n x).1) (List.ofFn (splitWordEquiv m n x).1) = 1 := by
            rw [subseqCount_eq_card_masks]
            have hfilt : Finset.univ.filter (fun D : Fin m → Bool => applyMask (splitWordEquiv m n x).1 D = List.ofFn (splitWordEquiv m n x).1) = {fun _ => true} := by
              ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hD
                have hcard : (Finset.univ.filter (fun i : Fin m => D i = true)).card = m := by
                  rw [← length_applyMask _ D, hD, List.length_ofFn]
                have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                  (show (Finset.univ : Finset (Fin m)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
                funext i; exact (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
              · rintro rfl; unfold applyMask; simp [List.ofFn_eq_map]
            rw [hfilt, Finset.card_singleton]
          simp [hcnt]; ring
        · intro x' _ hx'
          have hc0 : subseqCount (List.ofFn x') (List.ofFn (splitWordEquiv m n x).1) = 0 := by
            rw [subseqCount_eq_card_masks, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro D hD
            have hmask := (Finset.mem_filter.mp hD).2
            have hcard : (Finset.univ.filter (fun i : Fin m => D i = true)).card = m := by
              rw [← length_applyMask _ D, hmask, List.length_ofFn]
            have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (show (Finset.univ : Finset (Fin m)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
            have hDtrue : D = fun _ => true := funext fun i =>
              (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
            subst hDtrue
            exact hx' (List.ofFn_injective (by simpa [applyMask, List.ofFn_eq_map] using hmask))
          simp [Wm, deletionDMC, deletionProb, hc0]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : Qn.pmf ⟨⟨n, Nat.lt_succ_self n⟩, (splitWordEquiv m n x).2⟩ = p ^ n * Pn.pmf (splitWordEquiv m n x).2 := by
        simp only [Qn, ProbDist.snd, DMC.joint]
        rw [Finset.sum_eq_single (splitWordEquiv m n x).2]
        · simp only [Wn, deletionDMC, deletionProb, List.length_ofFn, le_refl, ↓reduceIte,
            sub_sub_cancel, Nat.sub_self, pow_zero, mul_one]
          have hcnt : subseqCount (List.ofFn (splitWordEquiv m n x).2) (List.ofFn (splitWordEquiv m n x).2) = 1 := by
            rw [subseqCount_eq_card_masks]
            have hfilt : Finset.univ.filter (fun D : Fin n → Bool => applyMask (splitWordEquiv m n x).2 D = List.ofFn (splitWordEquiv m n x).2) = {fun _ => true} := by
              ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hD
                have hcard : (Finset.univ.filter (fun i : Fin n => D i = true)).card = n := by
                  rw [← length_applyMask _ D, hD, List.length_ofFn]
                have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                  (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
                funext i; exact (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
              · rintro rfl; unfold applyMask; simp [List.ofFn_eq_map]
            rw [hfilt, Finset.card_singleton]
          simp [hcnt]; ring
        · intro x' _ hx'
          have hc0 : subseqCount (List.ofFn x') (List.ofFn (splitWordEquiv m n x).2) = 0 := by
            rw [subseqCount_eq_card_masks, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro D hD
            have hmask := (Finset.mem_filter.mp hD).2
            have hcard : (Finset.univ.filter (fun i : Fin n => D i = true)).card = n := by
              rw [← length_applyMask _ D, hmask, List.length_ofFn]
            have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
            have hDtrue : D = fun _ => true := funext fun i =>
              (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
            subst hDtrue
            exact hx' (List.ofFn_injective (by simpa [applyMask, List.ofFn_eq_map] using hmask))
          simp [Wn, deletionDMC, deletionProb, hc0]
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [Qmn, prodDist]
      rw [h1, h2, hPstar_pmf x]; dsimp [s]; rw [pow_add]; ring
    -- Split D_KL(PZ ‖ Qmn) into full-length set S_full and its complement!
    let emb : Word (m + n) ↪ DelOut m × DelOut n :=
      ⟨fun x => (⟨⟨m, Nat.lt_succ_self m⟩, (splitWordEquiv m n x).1⟩,
                 ⟨⟨n, Nat.lt_succ_self n⟩, (splitWordEquiv m n x).2⟩),
       fun x₁ x₂ h => by
         have h1 := (Prod.mk.inj h).1
         have h2 := (Prod.mk.inj h).2
         have h1' : (splitWordEquiv m n x₁).1 = (splitWordEquiv m n x₂).1 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
         have h2' : (splitWordEquiv m n x₁).2 = (splitWordEquiv m n x₂).2 := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
         exact (splitWordEquiv m n).injective (Prod.ext h1' h2')⟩
    let S_full : Finset (DelOut m × DelOut n) := Finset.univ.map emb
    unfold klDivergence
    rw [← Finset.sum_add_sum_compl S_full]
    have hsum_full : ∑ z ∈ S_full, (if PZ.pmf z ≤ 0 then 0 else PZ.pmf z * log2 (PZ.pmf z / Qmn.pmf z)) =
        s * ∑ x : Word (m + n), (if P.pmf x ≤ 0 then 0 else P.pmf x * log2 (P.pmf x / Pstar.pmf x)) := by
      rw [Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (if PZ.pmf (emb x) ≤ 0 then 0 else _) = _
      have h1 := hfull_PZ x
      have h2 := hfull_Qmn x
      change PZ.pmf (emb x) = s * P.pmf x at h1
      change Qmn.pmf (emb x) = s * Pstar.pmf x at h2
      rw [h1, h2]
      by_cases hx : P.pmf x ≤ 0
      · have hx0 : P.pmf x = 0 := le_antisymm hx (P.nonneg x)
        simp [hx0]
      · have hxp : 0 < P.pmf x := not_le.mp hx
        rw [if_neg (not_le.mpr (mul_pos hs_pos hxp)), if_neg hx]
        rw [mul_div_mul_left _ _ hs_pos.ne']; ring
    have hsum_compl : 0 ≤ ∑ z ∈ S_fullᶜ, (if PZ.pmf z ≤ 0 then 0 else PZ.pmf z * log2 (PZ.pmf z / Qmn.pmf z)) := by
      have hge : ∑ z ∈ S_fullᶜ, (PZ.pmf z - Qmn.pmf z) / Real.log 2 ≤
          ∑ z ∈ S_fullᶜ, (if PZ.pmf z ≤ 0 then 0 else PZ.pmf z * log2 (PZ.pmf z / Qmn.pmf z)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hPz : PZ.pmf z ≤ 0
        · have hPz0 : PZ.pmf z = 0 := le_antisymm hPz (PZ.nonneg z)
          rw [if_pos hPz, hPz0, zero_sub]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Qmn.nonneg z)) (Real.log_pos one_lt_two).le
        · have hPzp : 0 < PZ.pmf z := not_le.mp hPz
          rw [if_neg hPz]; unfold log2
          have hlog := Real.log_le_sub_one_of_pos (div_pos (hQmn_pos z) hPzp)
          have hneg : Real.log (PZ.pmf z / Qmn.pmf z) = -Real.log (Qmn.pmf z / PZ.pmf z) := by
            rw [Real.log_div hPzp.ne' (hQmn_pos z).ne', Real.log_div (hQmn_pos z).ne' hPzp.ne']; ring
          rw [hneg, mul_div_assoc', div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)]
          have hmul := mul_le_mul_of_nonneg_left hlog hPzp.le
          have hsimp : PZ.pmf z * (Qmn.pmf z / PZ.pmf z - 1) = Qmn.pmf z - PZ.pmf z := by field_simp [hPzp.ne']
          linarith
      have hzero : ∑ z ∈ S_fullᶜ, (PZ.pmf z - Qmn.pmf z) / Real.log 2 = 0 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib]
        have hPZc : ∑ z ∈ S_fullᶜ, PZ.pmf z = 1 - s := by
          have h1 := PZ.sum_one
          rw [← Finset.sum_add_sum_compl S_full] at h1
          have hfull_s : ∑ z ∈ S_full, PZ.pmf z = s := by
            rw [Finset.sum_map]
            have : ∀ x, PZ.pmf (emb x) = s * P.pmf x := hfull_PZ
            simp_rw [this, ← Finset.mul_sum, P.sum_one, mul_one]
          linarith
        have hQmnc : ∑ z ∈ S_fullᶜ, Qmn.pmf z = 1 - s := by
          have h1 := Qmn.sum_one
          rw [← Finset.sum_add_sum_compl S_full] at h1
          have hfull_s : ∑ z ∈ S_full, Qmn.pmf z = s := by
            rw [Finset.sum_map]
            have : ∀ x, Qmn.pmf (emb x) = s * Pstar.pmf x := hfull_Qmn
            simp_rw [this, ← Finset.mul_sum, Pstar.sum_one, mul_one]
          linarith
        rw [hPZc, hQmnc, sub_self, zero_div]
      linarith
    rw [hsum_full]; linarith
  -- Step 3: Bound I(X; Z) - I(X; Y) ≥ 2 * min(bm * P(u), bn * P(v))!
  -- Map Z = (Y₁, Y₂) ↦ Y = concat(Y₁, Y₂) : DelOut (m + n), and L = |Y₁| : Fin (m + 1)
  let concatOut : DelOut m × DelOut n → DelOut (m + n) := fun ⟨y1, y2⟩ =>
    let l := List.ofFn y1.2 ++ List.ofFn y2.2
    ⟨⟨l.length, by simp only [l, List.length_append, List.length_ofFn]; have := y1.1.2; have := y2.1.2; omega⟩,
     fun i => l.get i⟩
  have hXY_eq : PXZ.map (fun q => (q.1, concatOut q.2)) = (deletionDMC p hp0.le hp1.le (m + n)).joint P := by
    apply probDist_ext; intro ⟨x, y⟩
    simp only [ProbDist.map, DMC.joint, PXZ, Wmn]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [Prod.mk.injEq, true_and]
      have hfactor : ∑ z : DelOut m × DelOut n,
          (if concatOut z = y then P.pmf x * (Wm.trans (splitWordEquiv m n x).1 z.1 * Wn.trans (splitWordEquiv m n x).2 z.2) else 0) =
          P.pmf x * ∑ z : DelOut m × DelOut n,
            if concatOut z = y then Wm.trans (splitWordEquiv m n x).1 z.1 * Wn.trans (splitWordEquiv m n x).2 z.2 else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      rw [hfactor]; congr 1
      -- Show ∑_{concat(y1, y2) = y} Wm(y1|x1) Wn(y2|x2) = W_{m+n}(y|x) via mask bijection!
      simp only [Wm, Wn, deletionDMC]
      simp_rw [deletionProb_eq_sum_maskWeight p]
      have hsplit_mask :
          ∑ D : Fin (m + n) → Bool, (if applyMask x D = List.ofFn y.2 then maskWeight p D else 0) =
          ∑ z : DelOut m × DelOut n,
            if concatOut z = y then
              (∑ D1 : Fin m → Bool, if applyMask (splitWordEquiv m n x).1 D1 = List.ofFn z.1.2 then maskWeight p D1 else 0) *
              (∑ D2 : Fin n → Bool, if applyMask (splitWordEquiv m n x).2 D2 = List.ofFn z.2.2 then maskWeight p D2 else 0)
            else 0 := by
        -- Use splitWordEquiv m n on masks D : Fin (m + n) → Bool!
        rw [← Equiv.sum_comp (splitWordEquiv m n).symm, Fintype.sum_prod_type]
        have hconcat_mask : ∀ D1 : Fin m → Bool, ∀ D2 : Fin n → Bool,
            applyMask x ((splitWordEquiv m n).symm (D1, D2)) =
            applyMask (splitWordEquiv m n x).1 D1 ++ applyMask (splitWordEquiv m n x).2 D2 := fun D1 D2 => by
          conv_lhs => rw [← (splitWordEquiv m n).symm_apply_apply x]
          exact applyMask_append (splitWordEquiv m n x).1 (splitWordEquiv m n x).2 D1 D2
        have hw_mask : ∀ D1 : Fin m → Bool, ∀ D2 : Fin n → Bool,
            maskWeight p ((splitWordEquiv m n).symm (D1, D2)) = maskWeight p D1 * maskWeight p D2 := fun D1 D2 =>
          maskWeight_append p D1 D2
        simp_rw [hconcat_mask, hw_mask]
        symm
        calc _ = ∑ z : DelOut m × DelOut n, ∑ D1 : Fin m → Bool, ∑ D2 : Fin n → Bool,
                if concatOut z = y ∧ applyMask (splitWordEquiv m n x).1 D1 = List.ofFn z.1.2 ∧
                  applyMask (splitWordEquiv m n x).2 D2 = List.ofFn z.2.2
                then maskWeight p D1 * maskWeight p D2 else 0 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases hz : concatOut z = y
              · simp only [hz, true_and, ↓reduceIte]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun D1 _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun D2 _ => ?_
                by_cases h1 : applyMask (splitWordEquiv m n x).1 D1 = List.ofFn z.1.2 <;>
                by_cases h2 : applyMask (splitWordEquiv m n x).2 D2 = List.ofFn z.2.2 <;>
                simp [h1, h2]
              · simp [hz]
          _ = ∑ D1 : Fin m → Bool, ∑ D2 : Fin n → Bool, ∑ z : DelOut m × DelOut n,
                if concatOut z = y ∧ applyMask (splitWordEquiv m n x).1 D1 = List.ofFn z.1.2 ∧
                  applyMask (splitWordEquiv m n x).2 D2 = List.ofFn z.2.2
                then maskWeight p D1 * maskWeight p D2 else 0 := by
              calc _ = ∑ D1 : Fin m → Bool, ∑ z : DelOut m × DelOut n, ∑ D2 : Fin n → Bool, _ := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun D1 _ => Finset.sum_congr rfl fun D2 _ => ?_
              let z₀ : DelOut m × DelOut n :=
                (applyMaskOut (splitWordEquiv m n x).1 D1, applyMaskOut (splitWordEquiv m n x).2 D2)
              rw [Finset.sum_eq_single z₀]
              · have h1 : applyMask (splitWordEquiv m n x).1 D1 = List.ofFn z₀.1.2 := (ofFn_applyMaskOut _ _).symm
                have h2 : applyMask (splitWordEquiv m n x).2 D2 = List.ofFn z₀.2.2 := (ofFn_applyMaskOut _ _).symm
                have hiff : concatOut z₀ = y ↔
                    applyMask (splitWordEquiv m n x).1 D1 ++ applyMask (splitWordEquiv m n x).2 D2 = List.ofFn y.2 := by
                  rw [h1, h2]
                  exact concatOut_eq_iff z₀.1 z₀.2 y
                by_cases h : concatOut z₀ = y
                · rw [if_pos ⟨h, h1, h2⟩, if_pos (hiff.mp h)]
                · rw [if_neg (fun hc => h hc.1), if_neg (fun hc => h (hiff.mpr hc))]
              · intro z _ hz
                have hnot : ¬(concatOut z = y ∧ applyMask (splitWordEquiv m n x).1 D1 = List.ofFn z.1.2 ∧
                    applyMask (splitWordEquiv m n x).2 D2 = List.ofFn z.2.2) := by
                  rintro ⟨_, h1, h2⟩
                  apply hz; exact Prod.ext
                    ((applyMaskOut_eq_iff _ _ _).mpr h1).symm
                    ((applyMaskOut_eq_iff _ _ _).mpr h2).symm
                rw [if_neg hnot]
              · intro h; exact absurd (Finset.mem_univ z₀) h
      exact hsplit_mask.symm
    · intro x' _ hx'; apply Finset.sum_eq_zero; intro z _
      have hne : (x', concatOut z) ≠ (x, y) := fun h => hx' (Prod.mk.inj h).1
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  -- Rewrite I(X; Z) - I(X; Y) = H(Y | X) - H(Z | X) + H(Z) - H(Y) = ∑_{x, y} P(x, y) * D_KL(P(L|x,y) ‖ P(L|y)) ≥ 2 min(bm P(u), bn P(v))!
  have hI_diff_ge : 2 * min (bm * P.pmf (wordU m n)) (bn * P.pmf (wordV m n)) ≤
      mutualInfo PXZ - deletionChannelMI (1 - p) (m + n) P := by
    rw [← deletionDMC_mutualInfo_eq p hp0.le hp1.le (m + n) P]
    change _ ≤ mutualInfo PXZ - mutualInfo ((deletionDMC p hp0.le hp1.le (m + n)).joint P)
    rw [← hXY_eq]
    -- Write I(X; Z) - I(X; Y) = ∑_{x, z} P(x, z) log2 (P(x, z) P(Y(z)) / (P(x, Y(z)) P(z)))!
    -- Wait: P(x, Y(z)) = ∑_{z' : concat z' = Y(z)} P(x, z'), and P(Y(z)) = ∑_{z' : concat z' = Y(z)} P(z').
    -- Even cleaner: I(X; Z) - I(X; Y) = ∑_{x, y} P_{X,Y}(x, y) * D_KL(P_{Z|X=x,Y=y} ‖ P_{Z|Y=y})!
    -- Restricting the nonnegative sum over (x, y) to x ∈ {u, v} and y = y₀ := single-bit `false`!
    let PXY := PXZ.map (fun q => (q.1, concatOut q.2))
    let PY := PXY.snd
    have hid : mutualInfo PXZ - mutualInfo PXY =
        ∑ x : Word (m + n), ∑ y : DelOut (m + n),
          ∑ z : DelOut m × DelOut n,
            if concatOut z = y then
              if PXZ.pmf (x, z) ≤ 0 then 0
              else PXZ.pmf (x, z) * log2 ((PXZ.pmf (x, z) * PY.pmf y) / (PXY.pmf (x, y) * PZ.pmf z))
            else 0 := by
      -- Standard identity: I(X; Z) - I(X; Y) = H(Z) - H(Y) - H(X, Z) + H(X, Y) (since PXZ.fst = PXY.fst = P)
      unfold mutualInfo
      have hfst_eq : PXZ.fst = PXY.fst := by
        apply probDist_ext; intro x
        simp only [ProbDist.fst, PXY, ProbDist.map]
        symm
        rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single (concatOut z)]
          · simp
          · intro y _ hy; simp [Prod.mk.injEq, Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hx'; apply Finset.sum_eq_zero; intro z _
          apply Finset.sum_eq_zero; intro y _; simp [Prod.mk.injEq, hx']
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hfst_eq]
      -- Simplify RHS by summing over y first: unique y = concatOut z!
      have hrhs : (∑ x : Word (m + n), ∑ y : DelOut (m + n), ∑ z : DelOut m × DelOut n,
            if concatOut z = y then
              if PXZ.pmf (x, z) ≤ 0 then 0
              else PXZ.pmf (x, z) * log2 ((PXZ.pmf (x, z) * PY.pmf y) / (PXY.pmf (x, y) * PZ.pmf z))
            else 0) =
          ∑ x : Word (m + n), ∑ z : DelOut m × DelOut n,
            if PXZ.pmf (x, z) ≤ 0 then 0
            else PXZ.pmf (x, z) * log2 ((PXZ.pmf (x, z) * PY.pmf (concatOut z)) /
              (PXY.pmf (x, concatOut z) * PZ.pmf z)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (concatOut z)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hrhs]
      -- Expand log2 ((a * b) / (c * d)) = log2 a + log2 b - log2 c - log2 d!
      have hterm : ∀ (x : Word (m + n)) (z : DelOut m × DelOut n),
          (if PXZ.pmf (x, z) ≤ 0 then 0
           else PXZ.pmf (x, z) * log2 ((PXZ.pmf (x, z) * PY.pmf (concatOut z)) /
             (PXY.pmf (x, concatOut z) * PZ.pmf z))) =
          -negPLogP (PXZ.pmf (x, z)) +
          (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PY.pmf (concatOut z))) -
          (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PXY.pmf (x, concatOut z))) -
          (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PZ.pmf z)) := fun x z => by
        by_cases h0 : PXZ.pmf (x, z) ≤ 0
        · have h0' : PXZ.pmf (x, z) = 0 := le_antisymm h0 (PXZ.nonneg (x, z))
          simp [h0, h0', negPLogP]
        · have hp : 0 < PXZ.pmf (x, z) := not_le.mp h0
          have hPXY_pos : 0 < PXY.pmf (x, concatOut z) := by
            have hle : PXZ.pmf (x, z) ≤ PXY.pmf (x, concatOut z) := by
              have := Finset.single_le_sum
                (f := fun q : Word (m + n) × (DelOut m × DelOut n) =>
                  if (q.1, concatOut q.2) = (x, concatOut z) then PXZ.pmf q else 0)
                (fun q _ => by split_ifs; exact PXZ.nonneg q; exact le_rfl)
                (Finset.mem_univ (x, z))
              simpa [PXY, ProbDist.map] using this
            exact lt_of_lt_of_le hp hle
          have hPY_pos : 0 < PY.pmf (concatOut z) :=
            lt_of_lt_of_le hPXY_pos (Finset.single_le_sum (fun x' _ => PXY.nonneg (x', _)) (Finset.mem_univ x))
          have hPZ_pos : 0 < PZ.pmf z :=
            lt_of_lt_of_le hp (Finset.single_le_sum (fun x' _ => PXZ.nonneg (x', z)) (Finset.mem_univ x))
          simp only [h0, ↓reduceIte, negPLogP, log2,
            Real.log_div (mul_pos hp hPY_pos).ne' (mul_pos hPXY_pos hPZ_pos).ne',
            Real.log_mul hp.ne' hPY_pos.ne', Real.log_mul hPXY_pos.ne' hPZ_pos.ne']
          ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hH_XZ : ∑ x, ∑ z, -negPLogP (PXZ.pmf (x, z)) = -shannonEntropy PXZ := by
        unfold shannonEntropy; rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_neg_distrib (f := fun z => negPLogP (PXZ.pmf (x, z)))
      have hH_Z : ∑ x, ∑ z, (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PZ.pmf z)) =
          -shannonEntropy PZ := by
        rw [Finset.sum_comm]; unfold shannonEntropy; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hPz : PZ.pmf z ≤ 0
        · have hPz0 : PZ.pmf z = 0 := le_antisymm hPz (PZ.nonneg z)
          have hall0 : ∀ x, PXZ.pmf (x, z) = 0 := fun x => by
            have hle : PXZ.pmf (x, z) ≤ PZ.pmf z :=
              Finset.single_le_sum (fun x' _ => PXZ.nonneg (x', z)) (Finset.mem_univ x)
            linarith [PXZ.nonneg (x, z)]
          simp [hPz0, hall0, negPLogP]
        · have hPzp : 0 < PZ.pmf z := not_le.mp hPz
          have h1 : ∀ x, (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PZ.pmf z)) =
              PXZ.pmf (x, z) * log2 (PZ.pmf z) := fun x => by
            split_ifs with hx
            · have : PXZ.pmf (x, z) = 0 := le_antisymm hx (PXZ.nonneg (x, z)); simp [this]
            · rfl
          simp_rw [h1, ← Finset.sum_mul]
          unfold negPLogP; rw [if_neg hPz]; change PZ.pmf z * log2 (PZ.pmf z) = _; ring
      have hH_XY : ∑ x, ∑ z, (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PXY.pmf (x, concatOut z))) =
          -shannonEntropy PXY := by
        unfold shannonEntropy; rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_neg_distrib]
        have hfib : ∑ z : DelOut m × DelOut n,
              (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PXY.pmf (x, concatOut z))) =
            ∑ y : DelOut (m + n), ∑ z ∈ Finset.univ.filter (fun z => concatOut z = y),
              (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PXY.pmf (x, y))) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := concatOut) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z hz => by
            rw [(Finset.mem_filter.mp hz).2]
        rw [hfib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hPXY_sum : PXY.pmf (x, y) = ∑ z ∈ Finset.univ.filter (fun z => concatOut z = y), PXZ.pmf (x, z) := by
          simp only [PXY, ProbDist.map]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun z _ => by simp [Prod.mk.injEq]
          · intro x' _ hx'; apply Finset.sum_eq_zero; intro z _; simp [Prod.mk.injEq, hx']
          · intro h; exact absurd (Finset.mem_univ x) h
        by_cases hPxy : PXY.pmf (x, y) ≤ 0
        · have hPxy0 : PXY.pmf (x, y) = 0 := le_antisymm hPxy (PXY.nonneg (x, y))
          have hall0 : ∀ z ∈ Finset.univ.filter (fun z => concatOut z = y), PXZ.pmf (x, z) = 0 := fun z hz => by
            have := Finset.single_le_sum (fun z' _ => PXZ.nonneg (x, z')) hz
            linarith [PXZ.nonneg (x, z)]
          rw [hPxy0]; simp only [negPLogP, le_refl, ↓reduceIte, neg_zero]
          apply Finset.sum_eq_zero; intro z hz; simp [hall0 z hz]
        · have h1 : ∀ z ∈ Finset.univ.filter (fun z => concatOut z = y),
              (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PXY.pmf (x, y))) =
              PXZ.pmf (x, z) * log2 (PXY.pmf (x, y)) := fun z _ => by
            split_ifs with hx
            · have : PXZ.pmf (x, z) = 0 := le_antisymm hx (PXZ.nonneg (x, z)); simp [this]
            · rfl
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← hPXY_sum]
          unfold negPLogP; rw [if_neg hPxy]; ring
      have hH_Y : ∑ x, ∑ z, (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PY.pmf (concatOut z))) =
          -shannonEntropy PY := by
        unfold shannonEntropy; rw [← Finset.sum_neg_distrib]
        have hfib : ∑ x : Word (m + n), ∑ z : DelOut m × DelOut n,
              (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PY.pmf (concatOut z))) =
            ∑ y : DelOut (m + n), ∑ x : Word (m + n), ∑ z ∈ Finset.univ.filter (fun z => concatOut z = y),
              (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PY.pmf y)) := by
          trans (∑ x : Word (m + n), ∑ y : DelOut (m + n), ∑ z ∈ Finset.univ.filter (fun z => concatOut z = y),
              (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PY.pmf y)))
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_fiberwise_of_maps_to (g := concatOut) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z hz => by
              rw [(Finset.mem_filter.mp hz).2]
          · exact Finset.sum_comm
        rw [hfib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hPY_sum : PY.pmf y = ∑ x : Word (m + n), ∑ z ∈ Finset.univ.filter (fun z => concatOut z = y), PXZ.pmf (x, z) := by
          simp only [PY, ProbDist.snd, PXY, ProbDist.map]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun z _ => by simp [Prod.mk.injEq]
          · intro x' _ hx'; apply Finset.sum_eq_zero; intro z _; simp [Prod.mk.injEq, hx']
          · intro h; exact absurd (Finset.mem_univ x) h
        by_cases hPy : PY.pmf y ≤ 0
        · have hPy0 : PY.pmf y = 0 := le_antisymm hPy (PY.nonneg y)
          rw [hPy0]; simp only [negPLogP, le_refl, ↓reduceIte, neg_zero]
          apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro z hz
          have hle : PXZ.pmf (x, z) ≤ PY.pmf y := by
            rw [hPY_sum]
            exact (Finset.single_le_sum (fun z' _ => PXZ.nonneg (x, z')) hz).trans
              (Finset.single_le_sum (fun x' _ => Finset.sum_nonneg fun z' _ => PXZ.nonneg (x', z')) (Finset.mem_univ x))
          have h0 : PXZ.pmf (x, z) = 0 := le_antisymm (by linarith) (PXZ.nonneg (x, z))
          simp [h0]
        · have h1 : ∀ x, ∀ z ∈ Finset.univ.filter (fun z => concatOut z = y),
              (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PY.pmf y)) =
              PXZ.pmf (x, z) * log2 (PY.pmf y) := fun x z _ => by
            split_ifs with hx
            · have : PXZ.pmf (x, z) = 0 := le_antisymm hx (PXZ.nonneg (x, z)); simp [this]
            · rfl
          have h2 : ∑ x, ∑ z ∈ Finset.univ.filter (fun z => concatOut z = y),
              (if PXZ.pmf (x, z) ≤ 0 then 0 else PXZ.pmf (x, z) * log2 (PY.pmf y)) =
              PY.pmf y * log2 (PY.pmf y) := by
            trans (∑ x, ∑ z ∈ Finset.univ.filter (fun z => concatOut z = y), PXZ.pmf (x, z) * log2 (PY.pmf y))
            · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z hz => h1 x z hz
            · rw [hPY_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
          rw [h2]; unfold negPLogP; rw [if_neg hPy]; ring
      rw [hH_XZ, hH_Z, hH_XY, hH_Y]; ring
    rw [hid]
    -- Every (x, y) inner sum is ≥ 0 by Gibbs' inequality!
    have hxy_nn : ∀ (x : Word (m + n)) (y : DelOut (m + n)),
        0 ≤ ∑ z : DelOut m × DelOut n,
          if concatOut z = y then
            if PXZ.pmf (x, z) ≤ 0 then 0
            else PXZ.pmf (x, z) * log2 ((PXZ.pmf (x, z) * PY.pmf y) / (PXY.pmf (x, y) * PZ.pmf z))
          else 0 := fun x y => by
      have hPXY_sum : PXY.pmf (x, y) = ∑ z : DelOut m × DelOut n, if concatOut z = y then PXZ.pmf (x, z) else 0 := by
        simp only [PXY, ProbDist.map]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · refine Finset.sum_congr rfl fun z _ => by simp [Prod.mk.injEq]
        · intro x' _ hx'; apply Finset.sum_eq_zero; intro z _; simp [Prod.mk.injEq, hx']
        · intro h; exact absurd (Finset.mem_univ x) h
      have hPY_sum : PY.pmf y = ∑ z : DelOut m × DelOut n, if concatOut z = y then PZ.pmf z else 0 := by
        simp only [PY, ProbDist.snd, PXY, ProbDist.map]
        rw [Finset.sum_comm]
        have h1 : ∀ q : Word (m + n) × (DelOut m × DelOut n),
            ∑ x' : Word (m + n), (if (q.1, concatOut q.2) = (x', y) then PXZ.pmf q else 0) =
            if concatOut q.2 = y then PXZ.pmf q else 0 := fun q => by
          rw [Finset.sum_eq_single q.1]
          · simp
          · intro x' _ hx'; simp [Prod.mk.injEq, Ne.symm hx']
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ q : Word (m + n) × (DelOut m × DelOut n), if concatOut q.2 = y then PXZ.pmf q else 0)
        · exact Finset.sum_congr rfl fun q _ => by convert h1 q
        · rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => by
            by_cases hz : concatOut z = y
            · simp [hz, PZ, ProbDist.snd]
            · simp [hz]
      by_cases hPxy : PXY.pmf (x, y) ≤ 0
      · have hPxy0 : PXY.pmf (x, y) = 0 := le_antisymm hPxy (PXY.nonneg (x, y))
        apply Finset.sum_nonneg; intro z _
        by_cases hz : concatOut z = y
        · have hle : PXZ.pmf (x, z) ≤ PXY.pmf (x, y) := by
            rw [hPXY_sum]
            have := Finset.single_le_sum (f := fun z' : DelOut m × DelOut n => if concatOut z' = y then PXZ.pmf (x, z') else 0)
              (fun z' _ => by split_ifs; exact PXZ.nonneg _; exact le_rfl) (Finset.mem_univ z)
            simpa [hz] using this
          have h0 : PXZ.pmf (x, z) = 0 := le_antisymm (by linarith) (PXZ.nonneg (x, z))
          simp [hz, h0]
        · simp [hz]
      · have hPxyp : 0 < PXY.pmf (x, y) := not_le.mp hPxy
        have hPyp : 0 < PY.pmf y :=
          lt_of_lt_of_le hPxyp (Finset.single_le_sum (fun x' _ => PXY.nonneg (x', y)) (Finset.mem_univ x))
        have hge : ∑ z : DelOut m × DelOut n,
            (if concatOut z = y then (PXZ.pmf (x, z) - PXY.pmf (x, y) * PZ.pmf z / PY.pmf y) / Real.log 2 else 0) ≤
            ∑ z : DelOut m × DelOut n,
              if concatOut z = y then
                if PXZ.pmf (x, z) ≤ 0 then 0
                else PXZ.pmf (x, z) * log2 ((PXZ.pmf (x, z) * PY.pmf y) / (PXY.pmf (x, y) * PZ.pmf z))
              else 0 := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hz : concatOut z = y
          · rw [if_pos hz, if_pos hz]
            by_cases hxz : PXZ.pmf (x, z) ≤ 0
            · have hxz0 : PXZ.pmf (x, z) = 0 := le_antisymm hxz (PXZ.nonneg (x, z))
              rw [if_pos hxz, hxz0, zero_sub]
              have hterm_nn : 0 ≤ PXY.pmf (x, y) * PZ.pmf z / PY.pmf y :=
                div_nonneg (mul_nonneg hPxyp.le (PZ.nonneg z)) hPyp.le
              exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hterm_nn) (Real.log_pos one_lt_two).le
            · have hxzp : 0 < PXZ.pmf (x, z) := not_le.mp hxz
              have hPzp : 0 < PZ.pmf z :=
                lt_of_lt_of_le hxzp (Finset.single_le_sum (fun x' _ => PXZ.nonneg (x', z)) (Finset.mem_univ x))
              rw [if_neg hxz]; unfold log2
              have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hPxyp hPzp) (mul_pos hxzp hPyp))
              have hneg : Real.log ((PXZ.pmf (x, z) * PY.pmf y) / (PXY.pmf (x, y) * PZ.pmf z)) =
                  -Real.log ((PXY.pmf (x, y) * PZ.pmf z) / (PXZ.pmf (x, z) * PY.pmf y)) := by
                rw [Real.log_div (mul_pos hxzp hPyp).ne' (mul_pos hPxyp hPzp).ne',
                  Real.log_div (mul_pos hPxyp hPzp).ne' (mul_pos hxzp hPyp).ne']; ring
              rw [hneg, mul_div_assoc', div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)]
              have hmul := mul_le_mul_of_nonneg_left hlog hxzp.le
              have hsimp : PXZ.pmf (x, z) * ((PXY.pmf (x, y) * PZ.pmf z) / (PXZ.pmf (x, z) * PY.pmf y) - 1) =
                  PXY.pmf (x, y) * PZ.pmf z / PY.pmf y - PXZ.pmf (x, z) := by
                field_simp [hxzp.ne', hPyp.ne']
              linarith
          · rw [if_neg hz, if_neg hz]
        have hzero : ∑ z : DelOut m × DelOut n,
            (if concatOut z = y then (PXZ.pmf (x, z) - PXY.pmf (x, y) * PZ.pmf z / PY.pmf y) / Real.log 2 else 0) = 0 := by
          have h1 : ∀ z, (if concatOut z = y then (PXZ.pmf (x, z) - PXY.pmf (x, y) * PZ.pmf z / PY.pmf y) / Real.log 2 else 0) =
              ((if concatOut z = y then PXZ.pmf (x, z) else 0) -
               (PXY.pmf (x, y) / PY.pmf y) * (if concatOut z = y then PZ.pmf z else 0)) / Real.log 2 := fun z => by
            split_ifs <;> ring
          simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hPXY_sum, ← hPY_sum]
          rw [div_mul_cancel₀ _ hPyp.ne', sub_self, zero_div]
        linarith
    -- Now restrict to y₀ = single-symbol `false` and x ∈ {wordU m n, wordV m n}!
    let y₀ : DelOut (m + n) := ⟨⟨1, by omega⟩, fun _ => false⟩
    let z₁ : DelOut m × DelOut n := (⟨⟨1, by omega⟩, fun _ => false⟩, ⟨⟨0, Nat.zero_lt_succ n⟩, Fin.elim0⟩)
    let z₀ : DelOut m × DelOut n := (⟨⟨0, Nat.zero_lt_succ m⟩, Fin.elim0⟩, ⟨⟨1, by omega⟩, fun _ => false⟩)
    have hz1_c : concatOut z₁ = y₀ := by
      exact (InfoTheory.PaperProofs.DeletionChannelCapacityBounds.concatOut_eq_iff z₁.1 z₁.2 y₀).mpr
        (by simp [z₁, y₀, List.ofFn_succ])
    have hz0_c : concatOut z₀ = y₀ := by
      exact (InfoTheory.PaperProofs.DeletionChannelCapacityBounds.concatOut_eq_iff z₀.1 z₀.2 y₀).mpr
        (by simp [z₀, y₀, List.ofFn_succ])
    have huv_ne : wordU m n ≠ wordV m n := by
      intro h
      have h0 := congr_fun h ⟨0, by omega⟩
      simp [wordU, wordV, show ¬(m ≤ 0) by omega, show (0 : ℕ) < m by omega] at h0
    -- Compute PXZ(u, z₁) = bm * P(u), PXY(u, y₀) = bm * P(u), PXZ(v, z₀) = bn * P(v), PXY(v, y₀) = bn * P(v)
    have hcnt_zero_m : subseqCount (List.ofFn (splitWordEquiv m n (wordU m n)).1) [false] = m := by
      have hword : (splitWordEquiv m n (wordU m n)).1 = fun _ => false := by
        funext i; simp [splitWordEquiv, wordU, Nat.not_le.mpr i.2]
      rw [hword, subseqCount_eq_card_masks]
      have hfilt : Finset.univ.filter (fun D : Fin m → Bool => applyMask (fun _ : Fin m => false) D = [false]) =
          Finset.univ.filter (fun D : Fin m → Bool => (Finset.univ.filter (fun i : Fin m => D i = true)).card = 1) := by
        ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; rw [← length_applyMask _ D, h]; rfl
        · intro h
          have hlen : (applyMask (fun _ : Fin m => false) D).length = 1 := by rw [length_applyMask, h]
          apply List.ext_getElem (by simp [hlen])
          intro i hi1 hi2
          have hi0 : i = 0 := by omega
          subst hi0; simp [applyMask]
      rw [hfilt]
      refine Finset.card_bij (fun (D : Fin m → Bool) hD =>
        Classical.choose (Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hD).2]; norm_num :
          0 < (Finset.univ.filter (fun i : Fin m => D i = true)).card)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
      · intro D₁ hD₁ D₂ hD₂ heq
        have h1 : ∀ D : Fin m → Bool, (Finset.univ.filter (fun i : Fin m => D i = true)).card = 1 →
            ∀ j, D j = true → D = fun i => decide (i = j) := fun D hcard j hj => by
          have hsub : {j} ⊆ Finset.univ.filter (fun i : Fin m => D i = true) := by simp [hj]
          have hfeq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; simp)
          funext i
          by_cases hij : i = j
          · subst hij; simp [hj]
          · simp only [hij, decide_false]
            by_contra hDt
            have hi : i ∈ Finset.univ.filter (fun i : Fin m => D i = true) := by
              simp [Bool.eq_true_of_not_eq_false hDt]
            rw [← hfeq, Finset.mem_singleton] at hi; exact hij hi
        have hs1 := (Finset.mem_filter.mp (Classical.choose_spec (Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hD₁).2]; norm_num)))).2
        have hs2 := (Finset.mem_filter.mp (Classical.choose_spec (Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hD₂).2]; norm_num)))).2
        rw [h1 D₁ (Finset.mem_filter.mp hD₁).2 _ hs1, h1 D₂ (Finset.mem_filter.mp hD₂).2 _ hs2, heq]
      · intro j _
        refine ⟨fun i => decide (i = j), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : Finset.univ.filter (fun i : Fin m => decide (i = j) = true) = {j} := by ext i; simp
          rw [this, Finset.card_singleton]
        · have hmem := Classical.choose_spec (Finset.card_pos.mp (by
            have : Finset.univ.filter (fun i : Fin m => decide (i = j) = true) = {j} := by ext i; simp
            rw [this]; simp : 0 < (Finset.univ.filter (fun i : Fin m => decide (i = j) = true)).card))
          simpa using hmem
    have hcnt_zero_n : subseqCount (List.ofFn (splitWordEquiv m n (wordV m n)).2) [false] = n := by
      have hword : (splitWordEquiv m n (wordV m n)).2 = fun _ => false := by
        funext i; simp [splitWordEquiv, wordV]
      rw [hword, subseqCount_eq_card_masks]
      have hfilt : Finset.univ.filter (fun D : Fin n → Bool => applyMask (fun _ : Fin n => false) D = [false]) =
          Finset.univ.filter (fun D : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => D i = true)).card = 1) := by
        ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; rw [← length_applyMask _ D, h]; rfl
        · intro h
          have hlen : (applyMask (fun _ : Fin n => false) D).length = 1 := by rw [length_applyMask, h]
          apply List.ext_getElem (by simp [hlen])
          intro i hi1 hi2
          have hi0 : i = 0 := by omega
          subst hi0; simp [applyMask]
      rw [hfilt]
      refine Finset.card_bij (fun (D : Fin n → Bool) hD =>
        Classical.choose (Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hD).2]; norm_num :
          0 < (Finset.univ.filter (fun i : Fin n => D i = true)).card)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
      · intro D₁ hD₁ D₂ hD₂ heq
        have h1 : ∀ D : Fin n → Bool, (Finset.univ.filter (fun i : Fin n => D i = true)).card = 1 →
            ∀ j, D j = true → D = fun i => decide (i = j) := fun D hcard j hj => by
          have hsub : {j} ⊆ Finset.univ.filter (fun i : Fin n => D i = true) := by simp [hj]
          have hfeq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; simp)
          funext i
          by_cases hij : i = j
          · subst hij; simp [hj]
          · simp only [hij, decide_false]
            by_contra hDt
            have hi : i ∈ Finset.univ.filter (fun i : Fin n => D i = true) := by
              simp [Bool.eq_true_of_not_eq_false hDt]
            rw [← hfeq, Finset.mem_singleton] at hi; exact hij hi
        have hs1 := (Finset.mem_filter.mp (Classical.choose_spec (Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hD₁).2]; norm_num)))).2
        have hs2 := (Finset.mem_filter.mp (Classical.choose_spec (Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hD₂).2]; norm_num)))).2
        rw [h1 D₁ (Finset.mem_filter.mp hD₁).2 _ hs1, h1 D₂ (Finset.mem_filter.mp hD₂).2 _ hs2, heq]
      · intro j _
        refine ⟨fun i => decide (i = j), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have : Finset.univ.filter (fun i : Fin n => decide (i = j) = true) = {j} := by ext i; simp
          rw [this, Finset.card_singleton]
        · have hmem := Classical.choose_spec (Finset.card_pos.mp (by
            have : Finset.univ.filter (fun i : Fin n => decide (i = j) = true) = {j} := by ext i; simp
            rw [this]; simp : 0 < (Finset.univ.filter (fun i : Fin n => decide (i = j) = true)).card))
          simpa using hmem
    have hPXZ_u : PXZ.pmf (wordU m n, z₁) = bm * P.pmf (wordU m n) := by
      simp only [PXZ, DMC.joint, Wmn, Wm, Wn, deletionDMC, deletionProb, z₁, List.length_ofFn,
        sub_sub_cancel, hm, Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one, pow_one]
      have hof1 : List.ofFn (fun _ : Fin 1 => false) = [false] := rfl
      have hof0 : List.ofFn (Fin.elim0 : Fin 0 → Bool) = [] := rfl
      have hnil : subseqCount (List.ofFn (splitWordEquiv m n (wordU m n)).2) [] = 1 := by
        rw [subseqCount_eq_card_masks]
        have hfilt : Finset.univ.filter (fun D : Fin n → Bool => applyMask (splitWordEquiv m n (wordU m n)).2 D = []) = {fun _ => false} := by
          ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            have h0 : (Finset.univ.filter (fun i : Fin n => D i = true)).card = 0 := by rw [← length_applyMask _ D, h]; rfl
            funext i; by_contra hDt
            have hi : i ∈ Finset.univ.filter (fun i : Fin n => D i = true) := by simp [Bool.eq_true_of_not_eq_false hDt]
            exact absurd (Finset.card_pos.mpr ⟨i, hi⟩) (by omega)
          · rintro rfl; unfold applyMask; simp
        rw [hfilt, Finset.card_singleton]
      rw [hof1, hof0, hcnt_zero_m, hnil]
      have hexp : m - 1 + n = m + n - 1 := by omega
      dsimp [bm]; rw [← hexp, pow_add]; ring
    have hPXZ_v : PXZ.pmf (wordV m n, z₀) = bn * P.pmf (wordV m n) := by
      simp only [PXZ, DMC.joint, Wmn, Wm, Wn, deletionDMC, deletionProb, z₀, List.length_ofFn,
        sub_sub_cancel, hn, Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one, pow_one]
      have hof1 : List.ofFn (fun _ : Fin 1 => false) = [false] := rfl
      have hof0 : List.ofFn (Fin.elim0 : Fin 0 → Bool) = [] := rfl
      have hnil : subseqCount (List.ofFn (splitWordEquiv m n (wordV m n)).1) [] = 1 := by
        rw [subseqCount_eq_card_masks]
        have hfilt : Finset.univ.filter (fun D : Fin m → Bool => applyMask (splitWordEquiv m n (wordV m n)).1 D = []) = {fun _ => false} := by
          ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            have h0 : (Finset.univ.filter (fun i : Fin m => D i = true)).card = 0 := by rw [← length_applyMask _ D, h]; rfl
            funext i; by_contra hDt
            have hi : i ∈ Finset.univ.filter (fun i : Fin m => D i = true) := by simp [Bool.eq_true_of_not_eq_false hDt]
            exact absurd (Finset.card_pos.mpr ⟨i, hi⟩) (by omega)
          · rintro rfl; unfold applyMask; simp
        rw [hfilt, Finset.card_singleton]
      rw [hof1, hof0, hcnt_zero_n, hnil]
      have hexp : m + (n - 1) = m + n - 1 := by omega
      dsimp [bn]; rw [← hexp, pow_add]; ring
    -- Also for u, z₁ is the ONLY z with concatOut z = y₀ and PXZ(u, z) > 0 (since u's second half is all-true!)
    have hPXY_u : PXY.pmf (wordU m n, y₀) = bm * P.pmf (wordU m n) := by
      rw [← hPXZ_u]
      simp only [PXY, ProbDist.map]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (wordU m n)]
      · rw [Finset.sum_eq_single z₁]
        · simp [hz1_c]
        · intro z _ hz
          by_cases hcz : concatOut z = y₀
          · have hlen : z.1.1.1 + z.2.1.1 = 1 := by
              have := congr_arg (fun o : DelOut (m + n) => o.1.1) hcz
              simpa [concatOut, y₀] using this
            have h0 : z.2.1.1 = 1 := by
              by_contra hne
              have hz1' : z.1.1.1 = 1 := by omega
              have hz2' : z.2.1.1 = 0 := by omega
              apply hz; apply Prod.ext
              · have hof : List.ofFn z.1.2 = [false] := by
                  have := congr_arg (fun o : DelOut (m + n) => List.ofFn o.2) hcz
                  have hnil : List.ofFn z.2.2 = [] := List.eq_nil_of_length_eq_zero (by simp [hz2'])
                  simpa [concatOut, List.ofFn_get, hnil, y₀] using this
                cases hz1m : z.1 with
                | mk k f =>
                  rw [hz1m] at hz1' hof; dsimp at hz1' hof
                  have h1lt : 1 < m + 1 := by omega
                  have hk : k = ⟨1, h1lt⟩ := Fin.ext hz1'
                  subst hk; congr 1; exact List.ofFn_injective hof
              · cases hz2m : z.2 with
                | mk k f =>
                  rw [hz2m] at hz2'; dsimp at hz2'
                  have hk : k = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hz2'
                  subst hk; congr 1; funext j; exact Fin.elim0 j
            -- Since z.2 has length 1 and concatOut z = y₀ = [false], z.2 = [false], impossible from all-true second half of u!
            have hof2 : List.ofFn z.2.2 = [false] := by
              have := congr_arg (fun o : DelOut (m + n) => List.ofFn o.2) hcz
              have hz1' : z.1.1.1 = 0 := by omega
              have hnil : List.ofFn z.1.2 = [] := List.eq_nil_of_length_eq_zero (by simp [hz1'])
              simpa [concatOut, List.ofFn_get, hnil, y₀] using this
            have hc0 : subseqCount (List.ofFn (splitWordEquiv m n (wordU m n)).2) (List.ofFn z.2.2) = 0 := by
              rw [hof2, subseqCount_eq_card_masks, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro D hD
              have hmem : false ∈ applyMask (splitWordEquiv m n (wordU m n)).2 D := by
                rw [(Finset.mem_filter.mp hD).2]; simp
              simp only [applyMask, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hmem
              obtain ⟨i, _, hi⟩ := hmem
              simp [splitWordEquiv, wordU] at hi
            simp [PXZ, DMC.joint, Wmn, Wn, deletionDMC, deletionProb, hc0]
          · simp [Prod.mk.injEq, hcz]
        · intro h; exact absurd (Finset.mem_univ z₁) h
      · intro x' _ hx'; apply Finset.sum_eq_zero; intro z _; simp [Prod.mk.injEq, hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPXY_v : PXY.pmf (wordV m n, y₀) = bn * P.pmf (wordV m n) := by
      rw [← hPXZ_v]
      simp only [PXY, ProbDist.map]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (wordV m n)]
      · rw [Finset.sum_eq_single z₀]
        · simp [hz0_c]
        · intro z _ hz
          by_cases hcz : concatOut z = y₀
          · have hlen : z.1.1.1 + z.2.1.1 = 1 := by
              have := congr_arg (fun o : DelOut (m + n) => o.1.1) hcz
              simpa [concatOut, y₀] using this
            have h0 : z.1.1.1 = 1 := by
              by_contra hne
              have hz1' : z.1.1.1 = 0 := by omega
              have hz2' : z.2.1.1 = 1 := by omega
              apply hz; apply Prod.ext
              · cases hz1m : z.1 with
                | mk k f =>
                  rw [hz1m] at hz1'; dsimp at hz1'
                  have hk : k = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hz1'
                  subst hk; congr 1; funext j; exact Fin.elim0 j
              · have hof : List.ofFn z.2.2 = [false] := by
                  have := congr_arg (fun o : DelOut (m + n) => List.ofFn o.2) hcz
                  have hnil : List.ofFn z.1.2 = [] := List.eq_nil_of_length_eq_zero (by simp [hz1'])
                  simpa [concatOut, List.ofFn_get, hnil, y₀] using this
                cases hz2m : z.2 with
                | mk k f =>
                  rw [hz2m] at hz2' hof; dsimp at hz2' hof
                  have h1lt : 1 < n + 1 := by omega
                  have hk : k = ⟨1, h1lt⟩ := Fin.ext hz2'
                  subst hk; congr 1; exact List.ofFn_injective hof
            have hof1 : List.ofFn z.1.2 = [false] := by
              have := congr_arg (fun o : DelOut (m + n) => List.ofFn o.2) hcz
              have hz2' : z.2.1.1 = 0 := by omega
              have hnil : List.ofFn z.2.2 = [] := List.eq_nil_of_length_eq_zero (by simp [hz2'])
              simpa [concatOut, List.ofFn_get, hnil, y₀] using this
            have hc0 : subseqCount (List.ofFn (splitWordEquiv m n (wordV m n)).1) (List.ofFn z.1.2) = 0 := by
              rw [hof1, subseqCount_eq_card_masks, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro D hD
              have hmem : false ∈ applyMask (splitWordEquiv m n (wordV m n)).1 D := by
                rw [(Finset.mem_filter.mp hD).2]; simp
              simp only [applyMask, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hmem
              obtain ⟨i, _, hi⟩ := hmem
              simp [splitWordEquiv, wordV, i.2] at hi
            simp [PXZ, DMC.joint, Wmn, Wm, deletionDMC, deletionProb, hc0]
          · simp [Prod.mk.injEq, hcz]
        · intro h; exact absurd (Finset.mem_univ z₀) h
      · intro x' _ hx'; apply Finset.sum_eq_zero; intro z _; simp [Prod.mk.injEq, hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    -- If either P(u) = 0 or P(v) = 0, LHS = 0 ≤ RHS (by hxy_nn)!
    by_cases hPu : P.pmf (wordU m n) = 0
    · have hmin0 : min (bm * P.pmf (wordU m n)) (bn * P.pmf (wordV m n)) = 0 := by
        rw [hPu, mul_zero]; exact min_eq_left (mul_nonneg hbn_pos.le (P.nonneg _))
      rw [hmin0, mul_zero]
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hxy_nn x y
    by_cases hPv : P.pmf (wordV m n) = 0
    · have hmin0 : min (bm * P.pmf (wordU m n)) (bn * P.pmf (wordV m n)) = 0 := by
        rw [hPv, mul_zero]; exact min_eq_right (mul_nonneg hbm_pos.le (P.nonneg _))
      rw [hmin0, mul_zero]
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hxy_nn x y
    have hPup : 0 < P.pmf (wordU m n) := lt_of_le_of_ne (P.nonneg _) (Ne.symm hPu)
    have hPvp : 0 < P.pmf (wordV m n) := lt_of_le_of_ne (P.nonneg _) (Ne.symm hPv)
    have hwu : 0 < bm * P.pmf (wordU m n) := mul_pos hbm_pos hPup
    have hwv : 0 < bn * P.pmf (wordV m n) := mul_pos hbn_pos hPvp
    have hPZ1_pos : 0 < PZ.pmf z₁ := lt_of_lt_of_le (hPXZ_u ▸ hwu)
      (Finset.single_le_sum (fun x' _ => PXZ.nonneg (x', z₁)) (Finset.mem_univ _))
    have hPZ0_pos : 0 < PZ.pmf z₀ := lt_of_lt_of_le (hPXZ_v ▸ hwv)
      (Finset.single_le_sum (fun x' _ => PXZ.nonneg (x', z₀)) (Finset.mem_univ _))
    have hPY0_pos : 0 < PY.pmf y₀ := lt_of_lt_of_le (hPXY_u ▸ hwu)
      (Finset.single_le_sum (fun x' _ => PXY.nonneg (x', y₀)) (Finset.mem_univ _))
    -- q₁ = PZ(z₁) / PY(y₀), q₀ = PZ(z₀) / PY(y₀) satisfy q₁ + q₀ ≤ 1!
    have hqsum : PZ.pmf z₁ / PY.pmf y₀ + PZ.pmf z₀ / PY.pmf y₀ ≤ 1 := by
      rw [← add_div, div_le_one hPY0_pos]
      have hz_ne : z₁ ≠ z₀ := fun h => by
        have := congr_arg (fun z : DelOut m × DelOut n => z.1.1.1) h
        simp [z₁, z₀] at this
      have hPY_eq : PY.pmf y₀ = ∑ z : DelOut m × DelOut n, if concatOut z = y₀ then PZ.pmf z else 0 := by
        simp only [PY, ProbDist.snd, PXY, ProbDist.map]
        rw [Finset.sum_comm]
        have h1 : ∀ q : Word (m + n) × (DelOut m × DelOut n),
            ∑ x' : Word (m + n), (if (q.1, concatOut q.2) = (x', y₀) then PXZ.pmf q else 0) =
            if concatOut q.2 = y₀ then PXZ.pmf q else 0 := fun q => by
          rw [Finset.sum_eq_single q.1]
          · simp
          · intro x' _ hx'; simp [Prod.mk.injEq, Ne.symm hx']
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ q : Word (m + n) × (DelOut m × DelOut n), if concatOut q.2 = y₀ then PXZ.pmf q else 0)
        · exact Finset.sum_congr rfl fun q _ => by convert h1 q
        · rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => by
            by_cases hz : concatOut z = y₀ <;> simp [hz, PZ, ProbDist.snd]
      rw [hPY_eq]
      have hpair : ∑ z ∈ ({z₁, z₀} : Finset (DelOut m × DelOut n)), (if concatOut z = y₀ then PZ.pmf z else 0) ≤
          ∑ z : DelOut m × DelOut n, if concatOut z = y₀ then PZ.pmf z else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun z => by split_ifs; exact PZ.nonneg z; exact le_rfl
      rw [Finset.sum_pair hz_ne, if_pos hz1_c, if_pos hz0_c] at hpair
      exact hpair
    -- Restrict the sum over (x, y) to ({u, v}, y₀) and evaluate!
    have hterm_u : bm * P.pmf (wordU m n) * log2 (1 / (PZ.pmf z₁ / PY.pmf y₀)) =
        ∑ z : DelOut m × DelOut n,
          if concatOut z = y₀ then
            if PXZ.pmf (wordU m n, z) ≤ 0 then 0
            else PXZ.pmf (wordU m n, z) * log2 ((PXZ.pmf (wordU m n, z) * PY.pmf y₀) / (PXY.pmf (wordU m n, y₀) * PZ.pmf z))
          else 0 := by
      rw [Finset.sum_eq_single z₁]
      · rw [if_pos hz1_c, hPXZ_u, hPXY_u, if_neg (not_le.mpr hwu)]
        congr 1; congr 1; field_simp [hwu.ne', hPZ1_pos.ne', hPY0_pos.ne']
      · intro z _ hz
        by_cases hcz : concatOut z = y₀
        · have h0 : PXZ.pmf (wordU m n, z) = 0 := by
            have hsum_u : PXY.pmf (wordU m n, y₀) = ∑ z' : DelOut m × DelOut n,
                if concatOut z' = y₀ then PXZ.pmf (wordU m n, z') else 0 := by
              simp only [PXY, ProbDist.map]
              rw [Fintype.sum_prod_type, Finset.sum_eq_single (wordU m n)]
              · refine Finset.sum_congr rfl fun z' _ => by simp [Prod.mk.injEq]
              · intro x' _ hx'; apply Finset.sum_eq_zero; intro z' _; simp [Prod.mk.injEq, hx']
              · intro h; exact absurd (Finset.mem_univ _) h
            have hle : PXZ.pmf (wordU m n, z₁) + PXZ.pmf (wordU m n, z) ≤ PXY.pmf (wordU m n, y₀) := by
              rw [hsum_u]
              have hpair := Finset.sum_le_univ_sum_of_nonneg (s := ({z₁, z} : Finset (DelOut m × DelOut n)))
                (f := fun z' => if concatOut z' = y₀ then PXZ.pmf (wordU m n, z') else 0)
                (fun z' => by split_ifs; exact PXZ.nonneg _; exact le_rfl)
              rw [Finset.sum_pair (Ne.symm hz), if_pos hz1_c, if_pos hcz] at hpair
              exact hpair
            linarith [PXZ.nonneg (wordU m n, z)]
          simp [hcz, h0]
        · simp [hcz]
      · intro h; exact absurd (Finset.mem_univ z₁) h
    have hterm_v : bn * P.pmf (wordV m n) * log2 (1 / (PZ.pmf z₀ / PY.pmf y₀)) =
        ∑ z : DelOut m × DelOut n,
          if concatOut z = y₀ then
            if PXZ.pmf (wordV m n, z) ≤ 0 then 0
            else PXZ.pmf (wordV m n, z) * log2 ((PXZ.pmf (wordV m n, z) * PY.pmf y₀) / (PXY.pmf (wordV m n, y₀) * PZ.pmf z))
          else 0 := by
      rw [Finset.sum_eq_single z₀]
      · rw [if_pos hz0_c, hPXZ_v, hPXY_v, if_neg (not_le.mpr hwv)]
        congr 1; congr 1; field_simp [hwv.ne', hPZ0_pos.ne', hPY0_pos.ne']
      · intro z _ hz
        by_cases hcz : concatOut z = y₀
        · have h0 : PXZ.pmf (wordV m n, z) = 0 := by
            have hsum_v : PXY.pmf (wordV m n, y₀) = ∑ z' : DelOut m × DelOut n,
                if concatOut z' = y₀ then PXZ.pmf (wordV m n, z') else 0 := by
              simp only [PXY, ProbDist.map]
              rw [Fintype.sum_prod_type, Finset.sum_eq_single (wordV m n)]
              · refine Finset.sum_congr rfl fun z' _ => by simp [Prod.mk.injEq]
              · intro x' _ hx'; apply Finset.sum_eq_zero; intro z' _; simp [Prod.mk.injEq, hx']
              · intro h; exact absurd (Finset.mem_univ _) h
            have hle : PXZ.pmf (wordV m n, z₀) + PXZ.pmf (wordV m n, z) ≤ PXY.pmf (wordV m n, y₀) := by
              rw [hsum_v]
              have hpair := Finset.sum_le_univ_sum_of_nonneg (s := ({z₀, z} : Finset (DelOut m × DelOut n)))
                (f := fun z' => if concatOut z' = y₀ then PXZ.pmf (wordV m n, z') else 0)
                (fun z' => by split_ifs; exact PXZ.nonneg _; exact le_rfl)
              rw [Finset.sum_pair (Ne.symm hz), if_pos hz0_c, if_pos hcz] at hpair
              exact hpair
            linarith [PXZ.nonneg (wordV m n, z)]
          simp [hcz, h0]
        · simp [hcz]
      · intro h; exact absurd (Finset.mem_univ z₀) h
    have hcross := two_point_cross_entropy_lb hwu.le hwv.le (div_pos hPZ1_pos hPY0_pos) (div_pos hPZ0_pos hPY0_pos) hqsum
    rw [hterm_u, hterm_v] at hcross
    have hdrop : (∑ z : DelOut m × DelOut n,
            if concatOut z = y₀ then
              if PXZ.pmf (wordU m n, z) ≤ 0 then 0
              else PXZ.pmf (wordU m n, z) * log2 ((PXZ.pmf (wordU m n, z) * PY.pmf y₀) / (PXY.pmf (wordU m n, y₀) * PZ.pmf z))
            else 0) +
          (∑ z : DelOut m × DelOut n,
            if concatOut z = y₀ then
              if PXZ.pmf (wordV m n, z) ≤ 0 then 0
              else PXZ.pmf (wordV m n, z) * log2 ((PXZ.pmf (wordV m n, z) * PY.pmf y₀) / (PXY.pmf (wordV m n, y₀) * PZ.pmf z))
            else 0) ≤
        ∑ x : Word (m + n), ∑ y : DelOut (m + n), ∑ z : DelOut m × DelOut n,
          if concatOut z = y then
            if PXZ.pmf (x, z) ≤ 0 then 0
            else PXZ.pmf (x, z) * log2 ((PXZ.pmf (x, z) * PY.pmf y) / (PXY.pmf (x, y) * PZ.pmf z))
          else 0 := by
      have hpair := Finset.sum_le_univ_sum_of_nonneg (s := ({wordU m n, wordV m n} : Finset (Word (m + n))))
        (f := fun x => ∑ y : DelOut (m + n), ∑ z : DelOut m × DelOut n,
          if concatOut z = y then
            if PXZ.pmf (x, z) ≤ 0 then 0
            else PXZ.pmf (x, z) * log2 ((PXZ.pmf (x, z) * PY.pmf y) / (PXY.pmf (x, y) * PZ.pmf z))
          else 0)
        (fun x => Finset.sum_nonneg fun y _ => hxy_nn x y)
      rw [Finset.sum_pair huv_ne] at hpair
      have hu_le := Finset.single_le_sum (fun y _ => hxy_nn (wordU m n) y) (Finset.mem_univ y₀)
      have hv_le := Finset.single_le_sum (fun y _ => hxy_nn (wordV m n) y) (Finset.mem_univ y₀)
      linarith
    linarith
  -- Step 4: Combine via Gibbs variational principle on whichever of (u, bm), (v, bn) attains the min!
  have hcomb : s * klDivergence P Pstar + 2 * min (bm * P.pmf (wordU m n)) (bn * P.pmf (wordV m n)) ≤
      J m p + J n p - deletionChannelMI (1 - p) (m + n) P := by linarith
  have hgv_u := (gibbs_variational_bound P Pstar hPstar_pos (wordU m n) hs_pos (by linarith : 0 < 2 * bm)).2
  have hgv_v := (gibbs_variational_bound P Pstar hPstar_pos (wordV m n) hs_pos (by linarith : 0 < 2 * bn)).2
  have hgap_le : gap ≤ s * klDivergence P Pstar + 2 * min (bm * P.pmf (wordU m n)) (bn * P.pmf (wordV m n)) := by
    by_cases hle : bm * P.pmf (wordU m n) ≤ bn * P.pmf (wordV m n)
    · rw [min_eq_left hle]
      calc gap ≤ -s * log2 (1 - Pstar.pmf (wordU m n) * (1 - (2 : ℝ) ^ (-(2 * bm) / s))) := min_le_left _ _
        _ ≤ s * klDivergence P Pstar + 2 * bm * P.pmf (wordU m n) := hgv_u
        _ = _ := by ring
    · rw [min_eq_right (le_of_not_ge hle)]
      calc gap ≤ -s * log2 (1 - Pstar.pmf (wordV m n) * (1 - (2 : ℝ) ^ (-(2 * bn) / s))) := min_le_right _ _
        _ ≤ s * klDivergence P Pstar + 2 * bn * P.pmf (wordV m n) := hgv_v
        _ = _ := by ring
  have hJ_goal : deletionChannelMI (1 - p) (m + n) P ≤ J m p + J n p - gap := by linarith
  exact hJ_goal

/-- **Finite-block nonattainment corollary:** For every `n ≥ 1` and `p ∈ (0, 1)`,
`F(p) ≤ J_{2n}(p) / (2n) < J_n(p) / n`. -/
theorem finite_block_nonattainment {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    F p ≤ J (2 * n) p / (2 * n : ℝ) ∧ J (2 * n) p / (2 * n : ℝ) < J n p / (n : ℝ) := by
  obtain ⟨Pn, hPn, _⟩ := existsUnique_maximizer_J (n := n) hp0 hp1
  obtain ⟨hgap, hsub⟩ := thm_finite_brackets_strict_subadd hn hn hp0 hp1 Pn hPn Pn hPn
  have h2n : n + n = 2 * n := by omega
  have hJ2n_lt : J (2 * n) p < 2 * J n p := by
    rw [← h2n]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  constructor
  · -- F p ≤ J (2n) p / (2n) from Fekete / subadditivity (J_{k * 2n} ≤ k * J_{2n})
    have hiter : ∀ k : ℕ, 1 ≤ k → J (k * (2 * n)) p / ((k * (2 * n) : ℕ) : ℝ) ≤ J (2 * n) p / (2 * n : ℝ) := by
      intro k hk
      have hmul : J (k * (2 * n)) p ≤ (k : ℝ) * J (2 * n) p := by
        induction k with
        | zero => omega
        | succ k' ih =>
          cases k' with
          | zero => simp
          | succ k'' =>
            have hstep := J_add_le hp0.le hp1.le ((k'' + 1) * (2 * n)) (2 * n)
            have heq : (k'' + 1) * (2 * n) + 2 * n = (k'' + 2) * (2 * n) := by ring
            rw [heq] at hstep
            have hih := ih (by omega)
            push_cast at hih ⊢
            linarith
      have hpos : (0 : ℝ) < (k * (2 * n) : ℕ) := Nat.cast_pos.mpr (by nlinarith)
      rw [div_le_div_iff₀ hpos (by positivity)]
      push_cast at hmul ⊢
      nlinarith
    have hlim : Tendsto (fun k : ℕ => J (k * (2 * n)) p / ((k * (2 * n) : ℕ) : ℝ)) atTop (𝓝 (F p)) :=
      (tendsto_J_div_F hp0.le hp1.le).comp
        (tendsto_atTop_atTop_of_monotone (fun a b h => Nat.mul_le_mul_right (2 * n) h)
          (fun b => ⟨b, Nat.le_mul_of_pos_right b (by omega)⟩))
    exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, hiter⟩)
  · rw [div_lt_div_iff₀ (by positivity) hn_pos]
    nlinarith

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
