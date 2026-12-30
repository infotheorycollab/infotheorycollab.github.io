import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.Model
import InfoTheory.Bridge.ContinuityAndShearer

/-!
# Code Repetition, Independence, and Fano Helpers for Wiretap Network Codes

Provides reusable operational lemmas used across Propositions/Theorems 1, 2, 4:
- `mutualInfo_eq_zero_of_prod`: product joint distribution has `I(X; Y) = 0`.
- `wiretapCode_fano`: Fano's inequality `H(M | Y_{in(t)}) ≤ 1 + P_e · log₂ K` at any sink `t`.
- `weaklyAchievable_le_numE`: every weakly achievable rate satisfies `R ≤ |E|`.
- `perfectSecrecyCap_le_zeroErrorStrong` and `zeroErrorStrong_le_weak`.
- `perfectSecrecyCap_ge_of_single_code`: `q`-fold i.i.d. repetition of a single blocklength-`n₀`
  zero-error perfect-secrecy code gives `C_s^p(G) ≥ log₂(K₀) / n₀`.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge

/-- If a joint distribution `P` on `α × β` equals `P.fst.prod P.snd`, then `mutualInfo P = 0`. -/
lemma mutualInfo_eq_zero_of_prod {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) (h : P = P.fst.prod P.snd) : mutualInfo P = 0 := by
  unfold mutualInfo
  conv_lhs => rhs; rw [h]
  rw [shannonEntropy_prod]
  ring

/-- Binary entropy is at most `1` bit on `[0, 1]`. -/
lemma binaryEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binaryEntropy p ≤ 1 := by
  have h := shannonEntropy_le_log2_card (ProbDist.bernoulli p hp0 hp1)
  have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
  have hlog : log2 (2 : ℝ) = 1 := by
    unfold log2; exact div_self (Real.log_pos one_lt_two).ne'
  rw [hcard, hlog] at h
  have hber : shannonEntropy (ProbDist.bernoulli p hp0 hp1) = binaryEntropy p := by
    unfold shannonEntropy binaryEntropy ProbDist.bernoulli
    simp [Fintype.sum_bool]
  linarith

/-- Joint distribution of `(M, Y_{in(t)})` at a sink `t`. -/
noncomputable def WiretapCode.sinkJointDist {G : WiretapDAG} {n K : ℕ}
    (c : WiretapCode G n K) (t : Fin G.numV) :
    ProbDist (Fin K × ({ e : Fin G.numE // e ∈ G.inEdges t } → (Fin n → Bool))) :=
  c.inputDist.map (fun p => (p.1, fun e => c.evalEdge p.1 p.2 e.1))

/-- Fano's inequality at a sink `t`: `H(M | Y_{in(t)}) ≤ 1 + sinkErrorProb c t ht * log2 K`. -/
theorem wiretapCode_fano {G : WiretapDAG} {n K : ℕ} (c : WiretapCode G n K)
    (t : Fin G.numV) (ht : t ∈ G.sinks) :
    condEntropy (c.sinkJointDist t) ≤ 1 + c.sinkErrorProb t ht * log2 (K : ℝ) := by
  letI : Nonempty (Fin K) := ⟨⟨0, c.K_pos⟩⟩
  let g : ({ e : Fin G.numE // e ∈ G.inEdges t } → (Fin n → Bool)) → Fin K :=
    fun y => c.dec t ht (fun e' he' => y ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩⟩)
  have hfano := fano_inequality_card (c.sinkJointDist t) g
  have hPe_eq : estErrorProb (c.sinkJointDist t) g = c.sinkErrorProb t ht := by
    unfold estErrorProb WiretapCode.sinkErrorProb WiretapCode.sinkJointDist WiretapCode.decodeAt
    simp only [ProbDist.map]
    -- Rewrite ∑ ab, if g ab.2 ≠ ab.1 then (∑ p, if ... then inputDist.pmf p else 0) else 0
    trans (∑ ab : Fin K × ({ e : Fin G.numE // e ∈ G.inEdges t } → (Fin n → Bool)),
        ∑ p : Fin K × Fin c.numRand,
          if (p.1, fun e : { e // e ∈ G.inEdges t } => c.evalEdge p.1 p.2 e.1) = ab ∧ g ab.2 ≠ ab.1
          then c.inputDist.pmf p else 0)
    · refine Finset.sum_congr rfl fun ab _ => ?_
      by_cases h : g ab.2 ≠ ab.1
      · rw [if_pos h]
        refine Finset.sum_congr rfl fun p _ => by by_cases hp : (p.1, fun e : { e // e ∈ G.inEdges t } => c.evalEdge p.1 p.2 e.1) = ab <;> simp [hp, h]
      · rw [if_neg h]; symm; exact Finset.sum_eq_zero fun p _ => by simp [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (p.1, fun e : { e // e ∈ G.inEdges t } => c.evalEdge p.1 p.2 e.1)]
    · dsimp only [g, WiretapCode.decodeAt]
      simp only [true_and]
    · intro ab _ hab
      have hnot : ¬ ((p.1, fun e : { e // e ∈ G.inEdges t } => c.evalEdge p.1 p.2 e.1) = ab ∧ g ab.2 ≠ ab.1) :=
        fun h => hab h.1.symm
      rw [if_neg hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hPe_eq] at hfano
  have hPe0 : 0 ≤ c.sinkErrorProb t ht := c.sinkErrorProb_nonneg t ht
  have hPe1 : c.sinkErrorProb t ht ≤ 1 := by
    calc c.sinkErrorProb t ht
        ≤ ∑ p : Fin K × Fin c.numRand, c.inputDist.pmf p :=
          Finset.sum_le_sum fun p _ => by split_ifs; exact le_rfl; exact c.inputDist.nonneg p
      _ = 1 := c.inputDist.sum_one
  have hbin : binaryEntropy (c.sinkErrorProb t ht) ≤ 1 := binaryEntropy_le_one hPe0 hPe1
  have hcard : (Fintype.card (Fin K) : ℝ) = (K : ℝ) := by simp
  rw [hcard] at hfano
  linarith

/-- Message marginal of `c.sinkJointDist t` is uniform on `Fin K`, so its entropy is `log2 K`. -/
lemma sinkJointDist_fst_entropy {G : WiretapDAG} {n K : ℕ} (c : WiretapCode G n K)
    (t : Fin G.numV) :
    shannonEntropy (c.sinkJointDist t).fst = log2 (K : ℝ) := by
  letI : Nonempty (Fin K) := ⟨⟨0, c.K_pos⟩⟩
  have hfst : (c.sinkJointDist t).fst = (ProbDist.uniform : ProbDist (Fin K)) := by
    ext m
    simp only [WiretapCode.sinkJointDist, ProbDist.fst, ProbDist.map, WiretapCode.inputDist, ProbDist.prod]
    rw [Finset.sum_comm]
    trans (∑ p : Fin K × Fin c.numRand,
        if p.1 = m then (ProbDist.uniform : ProbDist (Fin K)).pmf m * c.randDist.pmf p.2 else 0)
    · refine Finset.sum_congr rfl fun ⟨p1, p2⟩ _ => ?_
      dsimp only
      by_cases hm : p1 = m
      · subst hm
        rw [if_pos rfl, Finset.sum_eq_single (fun e => c.evalEdge p1 p2 e.1)]
        · simp
        · intro y _ hy
          have : (p1, fun e : { e // e ∈ G.inEdges t } => c.evalEdge p1 p2 e.1) ≠ (p1, y) :=
            fun h => hy (congr_arg Prod.snd h).symm
          rw [if_neg this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hm]
        refine Finset.sum_eq_zero fun y _ => ?_
        have : (p1, fun e => c.evalEdge p1 p2 e.1) ≠ (m, y) := fun h => hm (congr_arg Prod.fst h)
        rw [if_neg this]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, ← Finset.mul_sum, c.randDist.sum_one, mul_one]
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun r _ => by rw [if_neg hm']
    · intro h; exact absurd (Finset.mem_univ m) h
  rw [hfst]
  unfold shannonEntropy ProbDist.uniform
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr c.K_pos
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1K : 0 < (1 : ℝ) / (K : ℝ) := by positivity
  simp only [negPLogP, not_le.mpr h1K, ↓reduceIte]
  unfold log2
  rw [one_div, Real.log_inv]
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  field_simp

/-- Entropy of `Y_{in(t)}` is at most `n * |E|`. -/
lemma sinkJointDist_snd_entropy_le {G : WiretapDAG} {n K : ℕ} (c : WiretapCode G n K)
    (t : Fin G.numV) :
    shannonEntropy (c.sinkJointDist t).snd ≤ (n : ℝ) * (G.numE : ℝ) := by
  have hle := shannonEntropy_le_log2_card (c.sinkJointDist t).snd
  have hcard : Fintype.card ({ e : Fin G.numE // e ∈ G.inEdges t } → (Fin n → Bool)) =
      2 ^ (n * (G.inEdges t).card) := by
    simp [Fintype.card_fun, Fintype.card_coe, pow_mul, mul_comm]
  rw [hcard] at hle
  have hlog : log2 ((2 ^ (n * (G.inEdges t).card) : ℕ) : ℝ) = (n : ℝ) * ((G.inEdges t).card : ℝ) := by
    unfold log2
    push_cast
    rw [Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    push_cast
    field_simp
  rw [hlog] at hle
  have hin : (G.inEdges t).card ≤ G.numE := by
    calc (G.inEdges t).card ≤ (Finset.univ : Finset (Fin G.numE)).card := Finset.card_le_univ _
      _ = G.numE := by simp
  have hinR : ((G.inEdges t).card : ℝ) ≤ (G.numE : ℝ) := by exact_mod_cast hin
  nlinarith

/-- Every weakly achievable rate satisfies `R ≤ G.numE`. -/
theorem weaklyAchievable_le_numE (G : WiretapDAG) {R : ℝ} (hR : WeaklyAchievable G R) :
    R ≤ (G.numE : ℝ) := by
  obtain ⟨hR0, n, hn, c, herr, _⟩ := hR
  obtain ⟨t₀, ht₀⟩ := G.sinks_nonempty
  have hstep : ∀ j, 0 < n j →
      (1 - (c j).sinkErrorProb t₀ ht₀) * R ≤ (G.numE : ℝ) + 1 / (n j : ℝ) +
        (c j).sinkErrorProb t₀ ht₀ / (n j : ℝ) := by
    intro j hnj
    have hnjR : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr hnj
    have hfano := wiretapCode_fano (c j) t₀ ht₀
    have hfst := sinkJointDist_fst_entropy (c j) t₀
    have hsnd := sinkJointDist_snd_entropy_le (c j) t₀
    have hsub := shannonEntropy_subadd ((c j).sinkJointDist t₀)
    -- H(M) ≤ H(M, Y) = H(Y) + H(M | Y)
    have hHMY : shannonEntropy ((c j).sinkJointDist t₀).fst ≤
        shannonEntropy ((c j).sinkJointDist t₀).snd + condEntropy ((c j).sinkJointDist t₀) := by
      unfold condEntropy
      have hmi : 0 ≤ mutualInfo ((c j).sinkJointDist t₀) := mutualInfo_nonneg _
      unfold mutualInfo at hmi
      have hle : shannonEntropy ((c j).sinkJointDist t₀).fst ≤
          shannonEntropy ((c j).sinkJointDist t₀) := by
        have h := condEntropy_nonneg (((c j).sinkJointDist t₀).map Prod.swap)
        unfold condEntropy at h
        rw [shannonEntropy_swap, snd_map_swap] at h
        linarith
      linarith
    rw [hfst] at hHMY
    have hlogK : log2 ((2 ^ Nat.ceil ((n j : ℝ) * R) : ℕ) : ℝ) = (Nat.ceil ((n j : ℝ) * R) : ℝ) := by
      unfold log2; push_cast; rw [Real.log_pow]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp
    rw [hlogK] at hHMY hfano
    have hceil_ge : (n j : ℝ) * R ≤ (Nat.ceil ((n j : ℝ) * R) : ℝ) := Nat.le_ceil _
    have hceil_lt : (Nat.ceil ((n j : ℝ) * R) : ℝ) ≤ (n j : ℝ) * R + 1 := by
      have h0 : 0 ≤ (n j : ℝ) * R := mul_nonneg hnjR.le hR0
      exact (Nat.ceil_lt_add_one h0).le
    have hPe0 : 0 ≤ (c j).sinkErrorProb t₀ ht₀ := (c j).sinkErrorProb_nonneg t₀ ht₀
    have hcomb : (n j : ℝ) * R ≤
        (n j : ℝ) * (G.numE : ℝ) + 1 + (c j).sinkErrorProb t₀ ht₀ * ((n j : ℝ) * R + 1) := by
      nlinarith
    have hdiv := (div_le_div_iff_of_pos_right hnjR).mpr hcomb
    have hEq1 : ((n j : ℝ) * R) / (n j : ℝ) = R := by field_simp
    have hEq2 : ((n j : ℝ) * (G.numE : ℝ) + 1 +
        (c j).sinkErrorProb t₀ ht₀ * ((n j : ℝ) * R + 1)) / (n j : ℝ) =
        (G.numE : ℝ) + 1 / (n j : ℝ) + (c j).sinkErrorProb t₀ ht₀ * R +
        (c j).sinkErrorProb t₀ ht₀ / (n j : ℝ) := by field_simp; ring
    rw [hEq1, hEq2] at hdiv
    linarith
  have hlim_lhs : Tendsto (fun j => (1 - (c j).sinkErrorProb t₀ ht₀) * R) atTop (nhds R) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (herr t₀ ht₀)).mul_const R
    simpa using this
  have hlim_inv : Tendsto (fun j => (1 : ℝ) / (n j : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun j => ((n j : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
    exact h1.congr fun j => (one_div _).symm
  have hlim_rhs : Tendsto (fun j => (G.numE : ℝ) + 1 / (n j : ℝ) +
      (c j).sinkErrorProb t₀ ht₀ / (n j : ℝ)) atTop (nhds (G.numE : ℝ)) := by
    have h1 := (tendsto_const_nhds (x := (G.numE : ℝ))).add hlim_inv
    have h2 : Tendsto (fun j => (c j).sinkErrorProb t₀ ht₀ / (n j : ℝ)) atTop (nhds 0) := by
      have := (herr t₀ ht₀).mul hlim_inv
      simpa [div_eq_mul_inv] using this
    simpa using h1.add h2
  have hev : ∀ᶠ j in atTop, (1 - (c j).sinkErrorProb t₀ ht₀) * R ≤
      (G.numE : ℝ) + 1 / (n j : ℝ) + (c j).sinkErrorProb t₀ ht₀ / (n j : ℝ) := by
    filter_upwards [hn.eventually (Filter.eventually_gt_atTop 0)] with j hj
    exact hstep j hj
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev

lemma weaklyAchievable_bddAbove (G : WiretapDAG) :
    BddAbove { R : ℝ | WeaklyAchievable G R } :=
  ⟨G.numE, fun _ hR => weaklyAchievable_le_numE G hR⟩

lemma zeroErrorStronglyAchievable_bddAbove (G : WiretapDAG) :
    BddAbove { R : ℝ | ZeroErrorStronglyAchievable G R } :=
  ⟨G.numE, fun _ hR => weaklyAchievable_le_numE G (zeroErrorStronglyAchievable_imp_weakly G hR)⟩

lemma zeroErrorStrongSecrecyCap_le_weak (G : WiretapDAG) :
    zeroErrorStrongSecrecyCap G ≤ weakSecrecyCap G :=
  csSup_le_csSup (weaklyAchievable_bddAbove G) ⟨0, zero_zeroErrorStronglyAchievable G⟩
    (fun _ h => zeroErrorStronglyAchievable_imp_weakly G h)

lemma zero_le_zeroErrorStrongSecrecyCap (G : WiretapDAG) :
    0 ≤ zeroErrorStrongSecrecyCap G :=
  le_csSup (zeroErrorStronglyAchievable_bddAbove G) (zero_zeroErrorStronglyAchievable G)

lemma zero_le_weakSecrecyCap (G : WiretapDAG) :
    0 ≤ weakSecrecyCap G :=
  le_trans (zero_le_zeroErrorStrongSecrecyCap G) (zeroErrorStrongSecrecyCap_le_weak G)

/-- Every perfectly achievable rate is weakly achievable? Actually `C_s^p ≤ C_s^zs`:
for any `R' < R` with `PerfectlyAchievable G R`, `2 ^ ceil(n_j R') ≤ K_j` for large `j`,
and restricting to the first `2 ^ ceil(n_j R')` messages preserves zero error and zero leakage!
Hence `perfectSecrecyCap G ≤ zeroErrorStrongSecrecyCap G`. -/
lemma perfectlyAchievable_le_numE (G : WiretapDAG) {R : ℝ} (hR : PerfectlyAchievable G R) :
    R ≤ (G.numE : ℝ) := by
  obtain ⟨_, n, K, hn, hrate, c, herr, _⟩ := hR
  obtain ⟨t₀, ht₀⟩ := G.sinks_nonempty
  have hstep : ∀ j, 0 < n j → log2 (K j : ℝ) / (n j : ℝ) ≤ (G.numE : ℝ) + 1 / (n j : ℝ) := by
    intro j hnj
    have hnjR : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr hnj
    have hfano := wiretapCode_fano (c j) t₀ ht₀
    rw [herr j t₀ ht₀, zero_mul, add_zero] at hfano
    have hfst := sinkJointDist_fst_entropy (c j) t₀
    have hsnd := sinkJointDist_snd_entropy_le (c j) t₀
    have hHMY : shannonEntropy ((c j).sinkJointDist t₀).fst ≤
        shannonEntropy ((c j).sinkJointDist t₀).snd + condEntropy ((c j).sinkJointDist t₀) := by
      unfold condEntropy
      have h := condEntropy_nonneg (((c j).sinkJointDist t₀).map Prod.swap)
      unfold condEntropy at h
      rw [shannonEntropy_swap, snd_map_swap] at h
      linarith
    rw [hfst] at hHMY
    have hcomb : log2 (K j : ℝ) ≤ (n j : ℝ) * (G.numE : ℝ) + 1 := by linarith
    have hdiv := (div_le_div_iff_of_pos_right hnjR).mpr hcomb
    have hEq : ((n j : ℝ) * (G.numE : ℝ) + 1) / (n j : ℝ) = (G.numE : ℝ) + 1 / (n j : ℝ) := by
      field_simp
    rw [hEq] at hdiv
    exact hdiv
  have hlim_inv : Tendsto (fun j => (1 : ℝ) / (n j : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun j => ((n j : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
    exact h1.congr fun j => (one_div _).symm
  have hlim_rhs : Tendsto (fun j => (G.numE : ℝ) + 1 / (n j : ℝ)) atTop (nhds (G.numE : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (G.numE : ℝ))).add hlim_inv
  have hev : ∀ᶠ j in atTop, log2 (K j : ℝ) / (n j : ℝ) ≤ (G.numE : ℝ) + 1 / (n j : ℝ) := by
    filter_upwards [hn.eventually (Filter.eventually_gt_atTop 0)] with j hj
    exact hstep j hj
  exact le_of_tendsto_of_tendsto hrate hlim_rhs hev

lemma perfectlyAchievable_bddAbove (G : WiretapDAG) :
    BddAbove { R : ℝ | PerfectlyAchievable G R } :=
  ⟨G.numE, fun _ hR => perfectlyAchievable_le_numE G hR⟩

lemma zero_le_perfectSecrecyCap (G : WiretapDAG) :
    0 ≤ perfectSecrecyCap G :=
  le_csSup (perfectlyAchievable_bddAbove G) (zero_perfectlyAchievable G)

/-- Restrict a zero-error, zero-leakage code of message size `K` to any `1 ≤ K' ≤ K` messages
(preserving zero error and zero leakage). -/
def WiretapCode.restrictMessages {G : WiretapDAG} {n K K' : ℕ}
    (c : WiretapCode G n K) (hK' : 0 < K') (hle : K' ≤ K) : WiretapCode G n K' where
  K_pos := hK'
  numRand := c.numRand
  numRand_pos := c.numRand_pos
  randDist := c.randDist
  sourceEnc := fun m r e he => c.sourceEnc ⟨m.1, lt_of_lt_of_le m.2 hle⟩ r e he
  relay := c.relay
  dec := fun t ht y =>
    let d := c.dec t ht y
    if h : d.1 < K' then ⟨d.1, h⟩ else ⟨0, hK'⟩

lemma WiretapCode.evalEdge_restrictMessages {G : WiretapDAG} {n K K' : ℕ}
    (c : WiretapCode G n K) (hK' : 0 < K') (hle : K' ≤ K)
    (m : Fin K') (r : Fin c.numRand) (e : Fin G.numE) :
    (c.restrictMessages hK' hle).evalEdge m r e =
      c.evalEdge ⟨m.1, lt_of_lt_of_le m.2 hle⟩ r e := by
  induction hord : G.topoOrd (G.tail e) using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases hs : G.tail e = G.source
    · rw [WiretapCode.evalEdge_source (c.restrictMessages hK' hle) m r e hs,
          WiretapCode.evalEdge_source c ⟨m.1, lt_of_lt_of_le m.2 hle⟩ r e hs]
      rfl
    · rw [WiretapCode.evalEdge_relay (c.restrictMessages hK' hle) m r e hs,
          WiretapCode.evalEdge_relay c ⟨m.1, lt_of_lt_of_le m.2 hle⟩ r e hs]
      exact congrArg (c.relay e hs) (by
        funext e' he'
        exact ih (G.topoOrd (G.tail e')) (by rw [← hord, ← he']; exact G.acyclic e') e' rfl)

lemma WiretapCode.sinkErrorProb_restrictMessages_zero {G : WiretapDAG} {n K K' : ℕ}
    (c : WiretapCode G n K) (hK' : 0 < K') (hle : K' ≤ K)
    (t : Fin G.numV) (ht : t ∈ G.sinks) (herr : c.sinkErrorProb t ht = 0) :
    (c.restrictMessages hK' hle).sinkErrorProb t ht = 0 := by
  letI : Nonempty (Fin K') := ⟨⟨0, hK'⟩⟩
  unfold sinkErrorProb at herr ⊢
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : (c.restrictMessages hK' hle).inputDist.pmf p = 0
  · simp [hp]
  · -- Show c.inputDist.pmf (⟨p.1.1, _⟩, p.2) > 0, so c decodes correctly
    have hr_pos : 0 < c.randDist.pmf p.2 := by
      have hnn := c.randDist.nonneg p.2
      rcases hnn.eq_or_lt with h0 | hpos
      · exfalso; apply hp
        change (ProbDist.uniform : ProbDist (Fin K')).pmf p.1 * c.randDist.pmf p.2 = 0
        rw [← h0, mul_zero]
      · exact hpos
    let pBig : Fin K × Fin c.numRand := (⟨p.1.1, lt_of_lt_of_le p.1.2 hle⟩, p.2)
    have hbig_pos : 0 < c.inputDist.pmf pBig := by
      simp only [WiretapCode.inputDist, ProbDist.prod, ProbDist.uniform, pBig]
      have hKpos : (0 : ℝ) < (Fintype.card (Fin K) : ℝ) := by simp [c.K_pos]
      positivity
    have hzero_term : (if c.decodeAt t ht pBig.1 pBig.2 ≠ pBig.1 then c.inputDist.pmf pBig else 0) = 0 := by
      have hsum_eq := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun q : Fin K × Fin c.numRand => if c.decodeAt t ht q.1 q.2 ≠ q.1 then c.inputDist.pmf q else 0)
        (fun q _ => by split_ifs; exact c.inputDist.nonneg q; exact le_rfl) |>.mp herr pBig (Finset.mem_univ pBig)
      exact hsum_eq
    have hdec_big : c.decodeAt t ht pBig.1 pBig.2 = pBig.1 := by
      by_contra hne
      simp [hne] at hzero_term
      linarith
    have hdec_small : (c.restrictMessages hK' hle).decodeAt t ht p.1 p.2 = p.1 := by
      unfold decodeAt at hdec_big ⊢
      have heval : (fun e' (_ : G.head e' = t) => (c.restrictMessages hK' hle).evalEdge p.1 p.2 e') =
          (fun e' _ => c.evalEdge pBig.1 pBig.2 e') := by
        funext e' _; exact c.evalEdge_restrictMessages hK' hle p.1 p.2 e'
      change (let d := c.dec t ht (fun e' _ => (c.restrictMessages hK' hle).evalEdge p.1 p.2 e')
        if h : d.1 < K' then ⟨d.1, h⟩ else ⟨0, hK'⟩) = p.1
      rw [heval]
      simp only [hdec_big, pBig, p.1.2, ↓reduceDIte]
    simp [hdec_small]

/-- Every joint distribution `P` is absolutely continuous with respect to `P.fst.prod P.snd`. -/
lemma absCont_prod_marginals {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    AbsCont P (P.fst.prod P.snd) := by
  intro ⟨a, b⟩ h
  simp only [ProbDist.prod, mul_eq_zero] at h
  rcases h with h1 | h2
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => P.nonneg (a, b'))).mp h1 b (Finset.mem_univ b)
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => P.nonneg (a', b))).mp h2 a (Finset.mem_univ a)

lemma WiretapCode.wiretapLeakage_restrictMessages_zero {G : WiretapDAG} {n K K' : ℕ}
    (c : WiretapCode G n K) (hK' : 0 < K') (hle : K' ≤ K)
    (Z : Finset (Fin G.numE)) (hleak : c.wiretapLeakage Z = 0) :
    (c.restrictMessages hK' hle).wiretapLeakage Z = 0 := by
  letI : Nonempty (Fin K) := ⟨⟨0, c.K_pos⟩⟩
  letI : Nonempty (Fin K') := ⟨⟨0, hK'⟩⟩
  have hprod : c.tapJointDist Z = (c.tapJointDist Z).fst.prod (c.tapJointDist Z).snd := by
    have hkl := mutualInfo_eq_klDivergence (c.tapJointDist Z)
    have hzero : klDivergence (c.tapJointDist Z) ((c.tapJointDist Z).fst.prod (c.tapJointDist Z).snd) = 0 := by
      unfold WiretapCode.wiretapLeakage at hleak
      linarith
    exact (klDivergence_eq_zero_iff (c.tapJointDist Z) ((c.tapJointDist Z).fst.prod (c.tapJointDist Z).snd)
      (absCont_prod_marginals (c.tapJointDist Z))).mp hzero
  let q := (c.tapJointDist Z).snd
  have hcond : ∀ (m : Fin K') (y : { e : Fin G.numE // e ∈ Z } → (Fin n → Bool)),
      (∑ r : Fin c.numRand, if (fun e : Z => c.evalEdge ⟨m.1, lt_of_lt_of_le m.2 hle⟩ r e.1) = y
        then c.randDist.pmf r else 0) = q.pmf y := by
    intro m y
    let mBig : Fin K := ⟨m.1, lt_of_lt_of_le m.2 hle⟩
    have hpmf := congr_arg (fun P => P.pmf (mBig, y)) hprod
    have hfst_m : (c.tapJointDist Z).fst.pmf mBig = (1 : ℝ) / (K : ℝ) := by
      simp only [WiretapCode.tapJointDist, ProbDist.fst, ProbDist.map, WiretapCode.inputDist,
        ProbDist.prod, ProbDist.uniform]
      rw [Finset.sum_comm]
      trans (∑ p : Fin K × Fin c.numRand,
          if p.1 = mBig then (1 : ℝ) / (K : ℝ) * c.randDist.pmf p.2 else 0)
      · refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hm : p.1 = mBig
        · rw [if_pos hm, Finset.sum_eq_single (fun e => c.evalEdge p.1 p.2 e.1)]
          · simp [hm]
          · intro z _ hz
            have : (p.1, fun e : Z => c.evalEdge p.1 p.2 e.1) ≠ (mBig, z) := fun h => hz (congr_arg Prod.snd h).symm
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hm]
          refine Finset.sum_eq_zero fun z _ => ?_
          have : (p.1, fun e => c.evalEdge p.1 p.2 e.1) ≠ (mBig, z) := fun h => hm (congr_arg Prod.fst h)
          simp [this]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single mBig]
      · simp only [↓reduceIte, ← Finset.mul_sum, c.randDist.sum_one, mul_one]
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun r _ => by rw [if_neg hm']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlhs : (c.tapJointDist Z).pmf (mBig, y) =
        ((1 : ℝ) / (K : ℝ)) * (∑ r : Fin c.numRand,
          if (fun e : Z => c.evalEdge mBig r e.1) = y then c.randDist.pmf r else 0) := by
      simp only [WiretapCode.tapJointDist, ProbDist.map, WiretapCode.inputDist,
        ProbDist.prod, ProbDist.uniform]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single mBig]
      · simp only [Fintype.card_fin]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by simp
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun r _ => ?_
        have : (m', fun e : Z => c.evalEdge m' r e.1) ≠ (mBig, y) := fun h => hm' (congr_arg Prod.fst h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs] at hpmf
    simp only [ProbDist.prod, hfst_m] at hpmf
    have hKpos : (1 : ℝ) / (K : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr c.K_pos
      positivity
    exact mul_left_cancel₀ hKpos hpmf
  have hsmall_eq : (c.restrictMessages hK' hle).tapJointDist Z =
      ((c.restrictMessages hK' hle).tapJointDist Z).fst.prod
      ((c.restrictMessages hK' hle).tapJointDist Z).snd := by
    have hpmf_small : ∀ (m : Fin K') (y : { e : Fin G.numE // e ∈ Z } → (Fin n → Bool)),
        ((c.restrictMessages hK' hle).tapJointDist Z).pmf (m, y) =
        ((1 : ℝ) / (K' : ℝ)) * q.pmf y := by
      intro m y
      simp only [WiretapCode.tapJointDist, ProbDist.map, WiretapCode.inputDist,
        ProbDist.prod, ProbDist.uniform]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
      · simp only [Fintype.card_fin]
        rw [← hcond m y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have heval : (fun e : Z => (c.restrictMessages hK' hle).evalEdge m r e.1) =
            (fun e : Z => c.evalEdge ⟨m.1, lt_of_lt_of_le m.2 hle⟩ r e.1) := by
          funext e; exact c.evalEdge_restrictMessages hK' hle m r e.1
        simp only [Prod.mk.injEq, true_and]
        rw [heval]
        change (if (fun e : Z => c.evalEdge ⟨m.1, lt_of_lt_of_le m.2 hle⟩ r e.1) = y then (1 : ℝ) / (K' : ℝ) * c.randDist.pmf r else 0) =
          (1 : ℝ) / (K' : ℝ) * if (fun e : Z => c.evalEdge ⟨m.1, lt_of_lt_of_le m.2 hle⟩ r e.1) = y then c.randDist.pmf r else 0
        split_ifs <;> ring
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun r _ => ?_
        have : (m', fun e : Z => (c.restrictMessages hK' hle).evalEdge m' r e.1) ≠ (m, y) :=
          fun h => hm' (congr_arg Prod.fst h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext ⟨m, y⟩
    simp only [ProbDist.prod, ProbDist.fst, ProbDist.snd, hpmf_small]
    rw [← Finset.mul_sum, q.sum_one, mul_one]
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK'ne : (K' : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK').ne'
    field_simp
  exact mutualInfo_eq_zero_of_prod _ hsmall_eq

/-- `C_s^p(G) ≤ C_s^zs(G)`. -/
theorem perfectSecrecyCap_le_zeroErrorStrong (G : WiretapDAG) :
    perfectSecrecyCap G ≤ zeroErrorStrongSecrecyCap G := by
  refine csSup_le ⟨0, zero_perfectlyAchievable G⟩ fun R hR => ?_
  by_cases hR0 : R = 0
  · rw [hR0]; exact zero_le_zeroErrorStrongSecrecyCap G
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    -- Show R - ε/2 (or max 0 (R - ε/2)) is zero-error strongly achievable
    by_cases hsmall : R ≤ ε / 2
    · have h0 := zero_le_zeroErrorStrongSecrecyCap G; linarith
    · set R' : ℝ := R - ε / 2
      have hR'pos : 0 < R' := by simp only [R']; linarith
      obtain ⟨_, n, K, hn, hrate, c, herr, hleak⟩ := hR
      -- Eventually 2 ^ ceil(n_j * R') ≤ K_j
      have hev1 : ∀ᶠ j in atTop, R' + ε / 4 < log2 (K j : ℝ) / (n j : ℝ) :=
        hrate.eventually (lt_mem_nhds (by unfold R'; linarith))
      have hev2 : ∀ᶠ j in atTop, (4 : ℝ) / ε < (n j : ℝ) :=
        (tendsto_natCast_atTop_atTop.comp hn).eventually (Filter.eventually_gt_atTop (4 / ε))
      have hev3 : ∀ᶠ j in atTop, 0 < n j := hn.eventually (Filter.eventually_gt_atTop 0)
      have hev : ∀ᶠ j in atTop, 2 ^ Nat.ceil ((n j : ℝ) * R') ≤ K j := by
        filter_upwards [hev1, hev2, hev3] with j hj1 hj2 hj3
        have hnjR : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr hj3
        have hceil_lt : (Nat.ceil ((n j : ℝ) * R') : ℝ) < (n j : ℝ) * R' + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg hnjR.le hR'pos.le)
        have h1_lt : (1 : ℝ) < (n j : ℝ) * (ε / 4) := by
          have := (div_lt_iff₀ hε).mp hj2
          linarith
        have hlog_lt : (Nat.ceil ((n j : ℝ) * R') : ℝ) < log2 (K j : ℝ) := by
          have := (lt_div_iff₀ hnjR).mp hj1
          linarith
        have hpow_lt : ((2 ^ Nat.ceil ((n j : ℝ) * R') : ℕ) : ℝ) < (K j : ℝ) := by
          have hKpos : (0 : ℝ) < (K j : ℝ) := Nat.cast_pos.mpr (c j).K_pos
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          unfold log2 at hlog_lt
          have hmul := (lt_div_iff₀ hlog2).mp hlog_lt
          have hexp := Real.exp_lt_exp.mpr hmul
          rw [Real.exp_log hKpos] at hexp
          have hlhs : Real.exp ((Nat.ceil ((n j : ℝ) * R') : ℝ) * Real.log 2) =
              ((2 ^ Nat.ceil ((n j : ℝ) * R') : ℕ) : ℝ) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            push_cast; rfl
          linarith
        exact le_of_lt (by exact_mod_cast hpow_lt)
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
      have hzs : ZeroErrorStronglyAchievable G R' := by
        refine ⟨hR'pos.le, fun j => n (j + N₀), hn.comp (tendsto_add_atTop_nat N₀),
          fun j => (c (j + N₀)).restrictMessages (Nat.pos_of_ne_zero (by positivity)) (hN₀ (j + N₀) (by omega)),
          ?_, ?_⟩
        · intro j t ht
          exact (c (j + N₀)).sinkErrorProb_restrictMessages_zero _ _ t ht (herr (j + N₀) t ht)
        · intro Z hZ
          have : (fun j => ((c (j + N₀)).restrictMessages
              (Nat.pos_of_ne_zero (by positivity)) (hN₀ (j + N₀) (by omega))).wiretapLeakage Z) =
              fun _ => 0 :=
            funext fun j => (c (j + N₀)).wiretapLeakage_restrictMessages_zero _ _ Z (hleak (j + N₀) Z hZ)
          rw [this]; exact tendsto_const_nhds
      have hle : R' ≤ zeroErrorStrongSecrecyCap G :=
        le_csSup (zeroErrorStronglyAchievable_bddAbove G) hzs
      unfold R' at hle
      linarith

/-- `q`-fold independent repetition of a single blocklength-`n₀`, message-size-`K₀` wiretap code. -/
noncomputable def WiretapCode.repeatCode {G : WiretapDAG} {n₀ K₀ : ℕ}
    (c : WiretapCode G n₀ K₀) (q : ℕ) (hq : 0 < q) : WiretapCode G (q * n₀) (K₀ ^ q) :=
  let eM : Fin (K₀ ^ q) ≃ (Fin q → Fin K₀) := (Fintype.equivFinOfCardEq (by simp)).symm
  let eR : Fin (c.numRand ^ q) ≃ (Fin q → Fin c.numRand) := (Fintype.equivFinOfCardEq (by simp)).symm
  let eB : Fin (q * n₀) ≃ Fin q × Fin n₀ := finProdFinEquiv.symm
  { K_pos := Nat.pow_pos c.K_pos
    numRand := c.numRand ^ q
    numRand_pos := Nat.pow_pos c.numRand_pos
    randDist :=
      { pmf := fun r => ∏ i : Fin q, c.randDist.pmf (eR r i)
        nonneg := fun r => Finset.prod_nonneg fun i _ => c.randDist.nonneg _
        sum_one := by
          rw [← Equiv.sum_comp eR.symm]
          simp only [Equiv.apply_symm_apply]
          rw [← Fintype.prod_sum]
          simp [c.randDist.sum_one] }
    sourceEnc := fun m r e he idx =>
      c.sourceEnc (eM m (eB idx).1) (eR r (eB idx).1) e he (eB idx).2
    relay := fun e he y idx =>
      c.relay e he (fun e' he' j => y e' he' (eB.symm ((eB idx).1, j))) (eB idx).2
    dec := fun t ht y =>
      eM.symm fun i => c.dec t ht (fun e' he' j => y e' he' (eB.symm (i, j))) }

lemma WiretapCode.evalEdge_repeatCode {G : WiretapDAG} {n₀ K₀ : ℕ}
    (c : WiretapCode G n₀ K₀) (q : ℕ) (hq : 0 < q)
    (m : Fin (K₀ ^ q)) (r : Fin (c.numRand ^ q)) (e : Fin G.numE) (idx : Fin (q * n₀)) :
    let eM : Fin (K₀ ^ q) ≃ (Fin q → Fin K₀) := (Fintype.equivFinOfCardEq (by simp)).symm
    let eR : Fin (c.numRand ^ q) ≃ (Fin q → Fin c.numRand) := (Fintype.equivFinOfCardEq (by simp)).symm
    let eB : Fin (q * n₀) ≃ Fin q × Fin n₀ := finProdFinEquiv.symm
    (c.repeatCode q hq).evalEdge m r e idx =
      c.evalEdge (eM m (eB idx).1) (eR r (eB idx).1) e (eB idx).2 := by
  induction hord : G.topoOrd (G.tail e) using Nat.strong_induction_on generalizing e idx with
  | ind k ih =>
    intro eM eR eB
    by_cases hs : G.tail e = G.source
    · rw [WiretapCode.evalEdge_source (c.repeatCode q hq) m r e hs,
          WiretapCode.evalEdge_source c _ _ e hs]
      rfl
    · rw [WiretapCode.evalEdge_relay (c.repeatCode q hq) m r e hs,
          WiretapCode.evalEdge_relay c _ _ e hs]
      dsimp only [WiretapCode.repeatCode]
      exact congrArg (fun f => c.relay e hs f (eB idx).2) (by
        funext e' he' j
        have hrec := ih (G.topoOrd (G.tail e')) (by rw [← hord, ← he']; exact G.acyclic e')
          e' (eB.symm ((eB idx).1, j)) rfl
        dsimp only at hrec
        rw [show (finProdFinEquiv.symm (eB.symm ((eB idx).1, j))) = ((eB idx).1, j) from
          Equiv.apply_symm_apply eB _] at hrec
        exact hrec)

lemma WiretapCode.repeatCode_error_zero {G : WiretapDAG} {n₀ K₀ : ℕ}
    (c : WiretapCode G n₀ K₀) (q : ℕ) (hq : 0 < q)
    (t : Fin G.numV) (ht : t ∈ G.sinks) (herr : c.sinkErrorProb t ht = 0) :
    (c.repeatCode q hq).sinkErrorProb t ht = 0 := by
  letI : Nonempty (Fin (K₀ ^ q)) := ⟨⟨0, Nat.pow_pos c.K_pos⟩⟩
  let eM : Fin (K₀ ^ q) ≃ (Fin q → Fin K₀) := (Fintype.equivFinOfCardEq (by simp)).symm
  let eR : Fin (c.numRand ^ q) ≃ (Fin q → Fin c.numRand) := (Fintype.equivFinOfCardEq (by simp)).symm
  unfold sinkErrorProb at herr ⊢
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : (c.repeatCode q hq).inputDist.pmf p = 0
  · simp [hp]
  · have hcoord_pos : ∀ i : Fin q, 0 < c.randDist.pmf (eR p.2 i) := by
      intro i
      rcases (c.randDist.nonneg (eR p.2 i)).eq_or_lt with h0 | hpos
      · exfalso; apply hp
        have hprod0 : (∏ j : Fin q, c.randDist.pmf (eR p.2 j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
        change (ProbDist.uniform.pmf p.1) * (∏ j : Fin q, c.randDist.pmf (eR p.2 j)) = 0
        rw [hprod0, mul_zero]
      · exact hpos
    have hdec_i : ∀ i : Fin q, c.decodeAt t ht (eM p.1 i) (eR p.2 i) = eM p.1 i := by
      intro i
      have hpos_i : 0 < c.inputDist.pmf (eM p.1 i, eR p.2 i) := by
        simp only [WiretapCode.inputDist, ProbDist.prod, ProbDist.uniform]
        have hKpos : (0 : ℝ) < (Fintype.card (Fin K₀) : ℝ) := by simp [c.K_pos]
        have := hcoord_pos i
        positivity
      have hzero_i := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun q' : Fin K₀ × Fin c.numRand => if c.decodeAt t ht q'.1 q'.2 ≠ q'.1 then c.inputDist.pmf q' else 0)
        (fun q' _ => by split_ifs; exact c.inputDist.nonneg q'; exact le_rfl) |>.mp herr (eM p.1 i, eR p.2 i) (Finset.mem_univ _)
      by_contra hne
      simp [hne] at hzero_i
      linarith
    have hdec_all : (c.repeatCode q hq).decodeAt t ht p.1 p.2 = p.1 := by
      unfold decodeAt
      change eM.symm (fun i => c.dec t ht (fun e' he' j =>
        (c.repeatCode q hq).evalEdge p.1 p.2 e' (finProdFinEquiv (i, j)))) = p.1
      have heval : (fun i => c.dec t ht (fun e' he' j =>
          (c.repeatCode q hq).evalEdge p.1 p.2 e' (finProdFinEquiv (i, j)))) = eM p.1 := by
        funext i
        have hi := hdec_i i
        unfold decodeAt at hi
        convert hi using 2
        funext e' he' j
        simpa using c.evalEdge_repeatCode q hq p.1 p.2 e' (finProdFinEquiv (i, j))
      rw [heval, Equiv.symm_apply_apply]
    simp [hdec_all]

lemma WiretapCode.repeatCode_leakage_zero {G : WiretapDAG} {n₀ K₀ : ℕ}
    (c : WiretapCode G n₀ K₀) (q : ℕ) (hq : 0 < q)
    (Z : Finset (Fin G.numE)) (hleak : c.wiretapLeakage Z = 0) :
    (c.repeatCode q hq).wiretapLeakage Z = 0 := by
  letI : Nonempty (Fin K₀) := ⟨⟨0, c.K_pos⟩⟩
  letI : Nonempty (Fin (K₀ ^ q)) := ⟨⟨0, Nat.pow_pos c.K_pos⟩⟩
  let eM : Fin (K₀ ^ q) ≃ (Fin q → Fin K₀) := (Fintype.equivFinOfCardEq (by simp)).symm
  let eR : Fin (c.numRand ^ q) ≃ (Fin q → Fin c.numRand) := (Fintype.equivFinOfCardEq (by simp)).symm
  have hprod : c.tapJointDist Z = (c.tapJointDist Z).fst.prod (c.tapJointDist Z).snd := by
    have hkl := mutualInfo_eq_klDivergence (c.tapJointDist Z)
    have hzero : klDivergence (c.tapJointDist Z) ((c.tapJointDist Z).fst.prod (c.tapJointDist Z).snd) = 0 := by
      unfold WiretapCode.wiretapLeakage at hleak; linarith
    exact (klDivergence_eq_zero_iff (c.tapJointDist Z) ((c.tapJointDist Z).fst.prod (c.tapJointDist Z).snd)
      (absCont_prod_marginals (c.tapJointDist Z))).mp hzero
  let qDist := (c.tapJointDist Z).snd
  have hcond : ∀ (m : Fin K₀) (y : { e : Fin G.numE // e ∈ Z } → (Fin n₀ → Bool)),
      (∑ r : Fin c.numRand, if (fun e : Z => c.evalEdge m r e.1) = y
        then c.randDist.pmf r else 0) = qDist.pmf y := by
    intro m y
    have hpmf := congr_arg (fun P => P.pmf (m, y)) hprod
    have hfst_m : (c.tapJointDist Z).fst.pmf m = (1 : ℝ) / (K₀ : ℝ) := by
      simp only [WiretapCode.tapJointDist, ProbDist.fst, ProbDist.map, WiretapCode.inputDist,
        ProbDist.prod, ProbDist.uniform]
      rw [Finset.sum_comm]
      trans (∑ p : Fin K₀ × Fin c.numRand,
          if p.1 = m then (1 : ℝ) / (K₀ : ℝ) * c.randDist.pmf p.2 else 0)
      · refine Finset.sum_congr rfl fun p _ => ?_
        rcases p with ⟨p1, p2⟩; dsimp only
        by_cases hm : p1 = m
        · subst hm; rw [if_pos rfl, Finset.sum_eq_single (fun e => c.evalEdge p1 p2 e.1)]
          · simp
          · intro z _ hz
            have : (p1, fun e : Z => c.evalEdge p1 p2 e.1) ≠ (p1, z) := fun h => hz (congr_arg Prod.snd h).symm
            rw [if_neg this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hm]
          refine Finset.sum_eq_zero fun z _ => ?_
          have : (p1, fun e => c.evalEdge p1 p2 e.1) ≠ (m, z) := fun h => hm (congr_arg Prod.fst h)
          rw [if_neg this]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
      · simp only [↓reduceIte, ← Finset.mul_sum, c.randDist.sum_one, mul_one]
      · intro m' _ hm'; simp [hm']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlhs : (c.tapJointDist Z).pmf (m, y) =
        ((1 : ℝ) / (K₀ : ℝ)) * (∑ r : Fin c.numRand,
          if (fun e : Z => c.evalEdge m r e.1) = y then c.randDist.pmf r else 0) := by
      simp only [WiretapCode.tapJointDist, ProbDist.map, WiretapCode.inputDist,
        ProbDist.prod, ProbDist.uniform]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
      · simp only [Fintype.card_fin]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by simp
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun r _ => ?_
        have : (m', fun e : Z => c.evalEdge m' r e.1) ≠ (m, y) := fun h => hm' (congr_arg Prod.fst h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs] at hpmf
    simp only [ProbDist.prod, hfst_m] at hpmf
    have hKpos : (1 : ℝ) / (K₀ : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr c.K_pos; positivity
    exact mul_left_cancel₀ hKpos hpmf
  -- Show tapJointDist of repeatCode factors as uniform × (product of qDist)
  let qProd : ({ e : Fin G.numE // e ∈ Z } → (Fin (q * n₀) → Bool)) → ℝ :=
    fun y => ∏ i : Fin q, qDist.pmf (fun e j => y e (finProdFinEquiv (i, j)))
  have hpmf_rep : ∀ (m : Fin (K₀ ^ q)) (y : { e : Fin G.numE // e ∈ Z } → (Fin (q * n₀) → Bool)),
      ((c.repeatCode q hq).tapJointDist Z).pmf (m, y) =
      ((1 : ℝ) / ((K₀ ^ q : ℕ) : ℝ)) * qProd y := by
    intro m y
    simp only [WiretapCode.tapJointDist, ProbDist.map, WiretapCode.inputDist,
      ProbDist.prod, ProbDist.uniform]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
    · simp only [Fintype.card_fin]
      trans ((1 : ℝ) / ((K₀ ^ q : ℕ) : ℝ) * (∑ r : Fin (c.numRand ^ q),
          if (m, fun e : Z => (c.repeatCode q hq).evalEdge m r e.1) = (m, y)
          then (c.repeatCode q hq).randDist.pmf r else 0))
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by
          by_cases hr : (m, fun e : Z => (c.repeatCode q hq).evalEdge m r e.1) = (m, y) <;> simp [hr]
      congr 1
      change (∑ r : Fin (c.numRand ^ q),
        if (m, fun e : Z => (c.repeatCode q hq).evalEdge m r e.1) = (m, y)
        then ∏ i : Fin q, c.randDist.pmf (eR r i) else 0) = qProd y
      rw [← Equiv.sum_comp eR.symm]
      simp only [Equiv.apply_symm_apply]
      have hfactor : ∀ r : Fin q → Fin c.numRand,
          (if (m, fun e : Z => (c.repeatCode q hq).evalEdge m (eR.symm r) e.1) = (m, y)
            then ∏ i : Fin q, c.randDist.pmf (r i) else 0) =
          ∏ i : Fin q, (if (fun e : Z => c.evalEdge (eM m i) (r i) e.1) =
            (fun e j => y e (finProdFinEquiv (i, j))) then c.randDist.pmf (r i) else 0) := by
        intro r
        have hiff : ((m, fun e : Z => (c.repeatCode q hq).evalEdge m (eR.symm r) e.1) = (m, y)) ↔
            ∀ i : Fin q, (fun e : Z => c.evalEdge (eM m i) (r i) e.1) =
              (fun e j => y e (finProdFinEquiv (i, j))) := by
          constructor
          · intro h i
            have h2 := congr_arg Prod.snd h
            funext e j
            have h3 := congr_fun (congr_fun h2 e) (finProdFinEquiv (i, j))
            have hev := c.evalEdge_repeatCode q hq m (eR.symm r) e.1 (finProdFinEquiv (i, j))
            simpa [eR] using hev.symm.trans h3
          · intro hall
            congr 1; funext e idx
            have hi := congr_fun (congr_fun (hall (finProdFinEquiv.symm idx).1) e) (finProdFinEquiv.symm idx).2
            have hev := c.evalEdge_repeatCode q hq m (eR.symm r) e.1 idx
            dsimp only at hev
            rw [show (Fintype.equivFinOfCardEq (by simp)).symm (eR.symm r) = r from Equiv.apply_symm_apply eR r] at hev
            exact hev.trans (hi.trans (by rw [Prod.mk.eta, Equiv.apply_symm_apply]))
        by_cases hall : ∀ i : Fin q, (fun e : Z => c.evalEdge (eM m i) (r i) e.1) =
            (fun e j => y e (finProdFinEquiv (i, j)))
        · rw [if_pos (hiff.mpr hall)]
          refine Finset.prod_congr rfl fun i _ => by simp [hall i]
        · rw [if_neg (mt hiff.mp hall)]
          push_neg at hall
          obtain ⟨i, hi⟩ := hall
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp_rw [hfactor]
      rw [← Fintype.prod_sum (fun i x =>
        if (fun e : Z => c.evalEdge (eM m i) x e.1) = (fun e j => y e (finProdFinEquiv (i, j)))
        then c.randDist.pmf x else 0)]
      refine Finset.prod_congr rfl fun i _ => hcond (eM m i) (fun e j => y e (finProdFinEquiv (i, j)))
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun r _ => ?_
      have : (m', fun e : Z => (c.repeatCode q hq).evalEdge m' r e.1) ≠ (m, y) :=
        fun h => hm' (congr_arg Prod.fst h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Hence tapJointDist = fst.prod snd
  have hqsum : ∑ y, qProd y = 1 := by
    let eY : ({ e : Fin G.numE // e ∈ Z } → (Fin (q * n₀) → Bool)) ≃
        (Fin q → ({ e : Fin G.numE // e ∈ Z } → (Fin n₀ → Bool))) :=
      { toFun := fun y i e j => y e (finProdFinEquiv (i, j))
        invFun := fun f e idx => f (finProdFinEquiv.symm idx).1 e (finProdFinEquiv.symm idx).2
        left_inv := fun y => by funext e idx; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := fun f => by funext i e j; simp }
    rw [← Equiv.sum_comp eY.symm]
    have hqprod : ∀ f, qProd (eY.symm f) = ∏ i : Fin q, qDist.pmf (f i) := by
      intro f; unfold qProd
      refine Finset.prod_congr rfl fun i _ => ?_
      change qDist.pmf (fun e j => f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 e
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = qDist.pmf (f i)
      congr 1; funext e j
      rw [Equiv.symm_apply_apply]
    simp_rw [hqprod, ← Fintype.prod_sum, qDist.sum_one, Finset.prod_const_one]
  have hrep_prod : (c.repeatCode q hq).tapJointDist Z =
      ((c.repeatCode q hq).tapJointDist Z).fst.prod ((c.repeatCode q hq).tapJointDist Z).snd := by
    ext ⟨m, y⟩
    simp only [ProbDist.prod, ProbDist.fst, ProbDist.snd, hpmf_rep]
    rw [← Finset.mul_sum, hqsum, mul_one]
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne : ((K₀ ^ q : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pow_pos c.K_pos)).ne'
    field_simp
  exact mutualInfo_eq_zero_of_prod _ hrep_prod

/-- A single blocklength-`n₀` (`0 < n₀`) zero-error perfect-secrecy code of message size `K₀`
implies `log2 K₀ / n₀ ≤ perfectSecrecyCap G`. -/
theorem perfectSecrecyCap_ge_of_single_code {G : WiretapDAG} {n₀ K₀ : ℕ}
    (hn₀ : 0 < n₀) (c : WiretapCode G n₀ K₀)
    (herr : ∀ t (ht : t ∈ G.sinks), c.sinkErrorProb t ht = 0)
    (hleak : ∀ Z ∈ G.wiretaps, c.wiretapLeakage Z = 0) :
    log2 (K₀ : ℝ) / (n₀ : ℝ) ≤ perfectSecrecyCap G := by
  have hK₀1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast c.K_pos
  have hR0 : 0 ≤ log2 (K₀ : ℝ) / (n₀ : ℝ) := by
    apply div_nonneg _ (Nat.cast_nonneg n₀)
    unfold log2
    exact div_nonneg (Real.log_nonneg hK₀1) (Real.log_pos one_lt_two).le
  have hperf : PerfectlyAchievable G (log2 (K₀ : ℝ) / (n₀ : ℝ)) := by
    refine ⟨hR0, fun j => (j + 1) * n₀, fun j => K₀ ^ (j + 1), ?_, ?_,
      fun j => c.repeatCode (j + 1) (Nat.succ_pos j), ?_, ?_⟩
    · refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun j hj => ?_⟩
      calc b ≤ j + 1 := by omega
        _ = (j + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (j + 1) * n₀ := Nat.mul_le_mul_left (j + 1) hn₀
    · have hconst : (fun j : ℕ => log2 ((K₀ ^ (j + 1) : ℕ) : ℝ) / (((j + 1) * n₀ : ℕ) : ℝ)) =
          fun _ => log2 (K₀ : ℝ) / (n₀ : ℝ) := by
        funext j
        unfold log2
        push_cast
        rw [Real.log_pow]
        have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
      rw [hconst]; exact tendsto_const_nhds
    · intro j t ht; exact c.repeatCode_error_zero (j + 1) (Nat.succ_pos j) t ht (herr t ht)
    · intro j Z hZ; exact c.repeatCode_leakage_zero (j + 1) (Nat.succ_pos j) Z (hleak Z hZ)
  exact le_csSup (perfectlyAchievable_bddAbove G) hperf

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
