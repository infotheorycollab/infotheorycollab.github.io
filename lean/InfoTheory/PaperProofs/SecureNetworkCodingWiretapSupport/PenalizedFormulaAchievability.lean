import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.PenalizedFormulaConverse
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.QuasiBinning

/-!
# Theorem 1 (Part B): Achievability, Zero-Error Exponentially Strong Secrecy, and Full Theorem 1

Completes the proof of Theorem 1 (`thm:penalized`) of
*Secure Network Coding for General Wiretap Collections*:
1. `exists_rational_approx_of_almostEntropic`: every `h ∈ K_m` is approximated within `δ` in
   `ℓ_∞` by the entropy vector of a rational-valued joint pmf `P'` with common denominator `D₀`.
2. Fiber-index conditioning on the quasi-uniform type class `Q^{(t)}` enforcing exact deterministic
   relays and zero-error decoders on `S*` with `∑_z max_u P(u, z) ≤ 2^{D(H^{(t)}) - H^{(t)}(U | Y_Z)}`.
3. Random binning into `2K` bins + Markov pruning to `K` good bins + Audenaert entropy continuity
   yielding zero decoding error and `max_{Z ∈ Z} I(M; Y_Z) ≤ 2^{-γ n}` for all sufficiently large `n`.
4. `theorem1_penalized_formula`: full statement of Theorem 1 (`C_s^w = C_s^zs = max Φ` +
   zero-error exponential total leakage for all `0 < R < C_s^w`).
-/

open scoped BigOperators
open Filter Topology Finset

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### 1. Rational PMF Approximation of Almost-Entropic Vectors -/

/-- Any `P : ProbDist α` can be approximated in total variation within `ε > 0` by a
rational-valued distribution `P'` with common denominator `D₀ > 0`. -/
lemma exists_rational_tv_approx {α : Type*} [Fintype α] [DecidableEq α]
    (P : ProbDist α) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D₀ : ℕ) (_ : 0 < D₀) (num : α → ℕ) (P' : ProbDist α),
      (∑ a : α, num a = D₀) ∧
      (∀ a : α, P'.pmf a = (num a : ℝ) / (D₀ : ℝ)) ∧
      tvDistance P' P < ε := by
  have hne : Nonempty α := by
    by_contra h
    haveI : IsEmpty α := not_nonempty_iff.mp h
    have := P.sum_one
    simp at this
  obtain ⟨a₀⟩ := hne
  haveI : Nonempty α := ⟨a₀⟩
  set C : ℕ := Fintype.card α
  have hCpos : 0 < C := Fintype.card_pos
  -- Choose D₀ > C / ε
  obtain ⟨D₀, hD₀_gt⟩ := exists_nat_gt ((C : ℝ) / ε)
  have hD₀_pos : 0 < D₀ := by
    have : (0 : ℝ) < (D₀ : ℝ) := lt_trans (by positivity) hD₀_gt
    exact_mod_cast this
  have hD₀R : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀_pos
  let numOther : α → ℕ := fun a => Nat.floor ((D₀ : ℝ) * P.pmf a)
  have hsum_le : ∑ a ∈ (Finset.univ : Finset α).erase a₀, numOther a ≤ D₀ := by
    have h1 : ((∑ a ∈ (Finset.univ : Finset α).erase a₀, numOther a : ℕ) : ℝ) ≤ (D₀ : ℝ) := by
      push_cast
      calc ∑ a ∈ (Finset.univ : Finset α).erase a₀, (Nat.floor ((D₀ : ℝ) * P.pmf a) : ℝ)
          ≤ ∑ a ∈ (Finset.univ : Finset α).erase a₀, (D₀ : ℝ) * P.pmf a :=
            Finset.sum_le_sum fun a _ => Nat.floor_le (mul_nonneg hD₀R.le (P.nonneg a))
        _ ≤ ∑ a : α, (D₀ : ℝ) * P.pmf a :=
            Finset.sum_le_univ_sum_of_nonneg fun a => mul_nonneg hD₀R.le (P.nonneg a)
        _ = (D₀ : ℝ) * ∑ a : α, P.pmf a := (Finset.mul_sum _ _ _).symm
        _ = (D₀ : ℝ) := by rw [P.sum_one, mul_one]
    exact_mod_cast h1
  let num : α → ℕ := fun a =>
    if a = a₀ then D₀ - ∑ b ∈ (Finset.univ : Finset α).erase a₀, numOther b else numOther a
  have hsum : ∑ a : α, num a = D₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    have h1 : num a₀ = D₀ - ∑ b ∈ (Finset.univ : Finset α).erase a₀, numOther b := by simp [num]
    have h2 : ∑ a ∈ (Finset.univ : Finset α).erase a₀, num a =
        ∑ a ∈ (Finset.univ : Finset α).erase a₀, numOther a :=
      Finset.sum_congr rfl fun a ha => by simp [num, (Finset.mem_erase.mp ha).1]
    rw [h1, h2]
    omega
  let P' : ProbDist α :=
    { pmf := fun a => (num a : ℝ) / (D₀ : ℝ)
      nonneg := fun a => by positivity
      sum_one := by rw [← Finset.sum_div, ← Nat.cast_sum, hsum, div_self hD₀R.ne'] }
  refine ⟨D₀, hD₀_pos, num, P', hsum, fun _ => rfl, ?_⟩
  -- Bound TV(P', P) = (1/2) * ∑_a |P'(a) - P(a)| ≤ (C - 1) / D₀ < C / D₀ < ε
  unfold tvDistance
  have hother : ∀ a ∈ (Finset.univ : Finset α).erase a₀,
      0 ≤ P.pmf a - P'.pmf a ∧ P.pmf a - P'.pmf a < 1 / (D₀ : ℝ) := by
    intro a ha
    have hne' : a ≠ a₀ := (Finset.mem_erase.mp ha).1
    have hnum_eq : num a = Nat.floor ((D₀ : ℝ) * P.pmf a) := by simp [num, hne', numOther]
    have hfl_le : (num a : ℝ) ≤ (D₀ : ℝ) * P.pmf a := by
      rw [hnum_eq]; exact Nat.floor_le (mul_nonneg hD₀R.le (P.nonneg a))
    have hfl_lt : (D₀ : ℝ) * P.pmf a < (num a : ℝ) + 1 := by
      rw [hnum_eq]; exact Nat.lt_floor_add_one _
    have hP'_eq : P'.pmf a = (num a : ℝ) / (D₀ : ℝ) := rfl
    rw [hP'_eq]
    constructor
    · have : (num a : ℝ) / (D₀ : ℝ) ≤ P.pmf a := (div_le_iff₀ hD₀R).mpr (by linarith)
      linarith
    · have : P.pmf a - (num a : ℝ) / (D₀ : ℝ) = ((D₀ : ℝ) * P.pmf a - (num a : ℝ)) / (D₀ : ℝ) := by
        field_simp
      rw [this]
      exact (div_lt_div_iff_of_pos_right hD₀R).mpr (by linarith)
  have ha0_eq : P'.pmf a₀ - P.pmf a₀ =
      ∑ a ∈ (Finset.univ : Finset α).erase a₀, (P.pmf a - P'.pmf a) := by
    have h1 := P'.sum_one
    have h2 := P.sum_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at h1 h2
    rw [Finset.sum_sub_distrib]
    linarith
  have ha0_nn : 0 ≤ P'.pmf a₀ - P.pmf a₀ := by
    rw [ha0_eq]; exact Finset.sum_nonneg fun a ha => (hother a ha).1
  have hsum_abs : ∑ a : α, |P'.pmf a - P.pmf a| =
      2 * ∑ a ∈ (Finset.univ : Finset α).erase a₀, (P.pmf a - P'.pmf a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), abs_of_nonneg ha0_nn, ha0_eq]
    have h2 : ∑ a ∈ (Finset.univ : Finset α).erase a₀, |P'.pmf a - P.pmf a| =
        ∑ a ∈ (Finset.univ : Finset α).erase a₀, (P.pmf a - P'.pmf a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [abs_sub_comm, abs_of_nonneg (hother a ha).1]
    rw [h2]; ring
  rw [hsum_abs]
  have hbound : ∑ a ∈ (Finset.univ : Finset α).erase a₀, (P.pmf a - P'.pmf a) ≤ (C : ℝ) / (D₀ : ℝ) := by
    calc ∑ a ∈ (Finset.univ : Finset α).erase a₀, (P.pmf a - P'.pmf a)
        ≤ ∑ _a ∈ (Finset.univ : Finset α).erase a₀, (1 / (D₀ : ℝ)) :=
          Finset.sum_le_sum fun a ha => (hother a ha).2.le
      _ = (((Finset.univ : Finset α).erase a₀).card : ℝ) / (D₀ : ℝ) := by
          simp [div_eq_mul_inv]
      _ ≤ (C : ℝ) / (D₀ : ℝ) := by
          apply div_le_div_of_nonneg_right _ hD₀R.le
          have : ((Finset.univ : Finset α).erase a₀).card ≤ C := by
            calc _ ≤ (Finset.univ : Finset α).card := Finset.card_le_card (Finset.erase_subset _ _)
              _ = C := Finset.card_univ
          exact_mod_cast this
  have hCD : (C : ℝ) / (D₀ : ℝ) < ε := by
    rw [div_lt_iff₀ hD₀R]
    have := (div_lt_iff₀ hε).mp hD₀_gt
    linarith
  linarith

/-- Every `h ∈ K_m` (for `m > 0`) is approximated within `δ > 0` in `ℓ_∞` by the entropy vector of a
rational-valued joint distribution `P'` on `Fin m → Fin k` with common denominator `D₀ > 0`. -/
theorem exists_rational_approx_of_almostEntropic' {m : ℕ} (hm : 0 < m)
    {h : Finset (Fin m) → ℝ} (hh : InAlmostEntropicCone m h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (_ : 0 < k) (D₀ : ℕ) (_ : 0 < D₀)
      (num : (Fin m → Fin k) → ℕ) (P' : ProbDist (Fin m → Fin k)),
      (∑ x, num x = D₀) ∧
      (∀ x, P'.pmf x = (num x : ℝ) / (D₀ : ℝ)) ∧
      supDist (subsetEntropyVec P') h ≤ δ := by
  obtain ⟨hApprox, ⟨k, P, hP⟩, hdist⟩ := hh (δ / 2) (by linarith)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk
    haveI : IsEmpty (Fin m → Fin 0) := ⟨fun f => Fin.elim0 (f ⟨0, hm⟩)⟩
    have := P.sum_one; simp at this
  set Mlog : ℝ := Real.logb 2 (max 1 ((k ^ m : ℝ) - 1)) + 1
  have hMlog_pos : 0 < Mlog := by
    have hlog_nn : 0 ≤ Real.logb 2 (max 1 ((k ^ m : ℝ) - 1)) :=
      Real.logb_nonneg one_lt_two (le_max_left _ _)
    linarith
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp binaryEntropy_tendsto_zero (δ / 4) (by linarith)
  set ε_tv : ℝ := min r₀ (δ / (4 * Mlog))
  have hε_tv_pos : 0 < ε_tv := lt_min hr₀_pos (by positivity)
  obtain ⟨D₀, hD₀_pos, num, P', hsum, hpmf, htv⟩ := exists_rational_tv_approx P hε_tv_pos
  refine ⟨k, hk_pos, D₀, hD₀_pos, num, P', hsum, hpmf, ?_⟩
  rw [supDist_le_iff]
  intro S
  have h1 : |h S - hApprox S| < δ / 2 := hdist S
  have h2 : |subsetEntropyVec P' S - hApprox S| ≤ δ / 2 := by
    rw [hP S]
    unfold subsetEntropyVec
    have htvS : tvDistance (P'.map (fun x (i : S) => x i.1)) (P.map (fun x (i : S) => x i.1)) ≤
        tvDistance P' P := tvDistance_map_le _ P' P
    have hcont := shannonEntropy_continuity_sharp
      (P'.map (fun x (i : S) => x i.1)) (P.map (fun x (i : S) => x i.1))
    set tvS := tvDistance (P'.map (fun x (i : S) => x i.1)) (P.map (fun x (i : S) => x i.1))
    have htvS_nn : 0 ≤ tvS := tvDistance_nonneg _ _
    have htvS_lt : tvS < ε_tv := lt_of_le_of_lt htvS htv
    have hcard_le : (Fintype.card ({ i : Fin m // i ∈ S } → Fin k) : ℝ) ≤ (k ^ m : ℝ) := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      have hSm : S.card ≤ m := by
        calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
          _ = m := by simp
      have hpow : k ^ S.card ≤ k ^ m := Nat.pow_le_pow_right hk_pos hSm
      exact_mod_cast hpow
    have hlog_le : Real.logb 2 (max 1 ((Fintype.card ({ i : Fin m // i ∈ S } → Fin k) : ℝ) - 1)) ≤ Mlog := by
      have hle : Real.logb 2 (max 1 ((Fintype.card ({ i : Fin m // i ∈ S } → Fin k) : ℝ) - 1)) ≤
          Real.logb 2 (max 1 ((k ^ m : ℝ) - 1)) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) (max_le_max_left 1 (by linarith))
      linarith
    have hterm1 : tvS * Real.logb 2 (max 1 ((Fintype.card ({ i : Fin m // i ∈ S } → Fin k) : ℝ) - 1)) ≤ δ / 4 := by
      calc tvS * Real.logb 2 (max 1 ((Fintype.card ({ i : Fin m // i ∈ S } → Fin k) : ℝ) - 1))
          ≤ tvS * Mlog := mul_le_mul_of_nonneg_left hlog_le htvS_nn
        _ ≤ (δ / (4 * Mlog)) * Mlog :=
            mul_le_mul_of_nonneg_right (le_trans htvS_lt.le (min_le_right _ _)) hMlog_pos.le
        _ = δ / 4 := by field_simp
    have hterm2 : binaryEntropy tvS ≤ δ / 4 := by
      rcases htvS_nn.eq_or_lt with h0 | hpos
      · rw [← h0]; simp [binaryEntropy, negPLogP, log2]; linarith
      · have hdist0 : dist tvS 0 < r₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
          exact lt_of_lt_of_le htvS_lt (min_le_left _ _)
        have hlt := hr₀ hpos hdist0
        rw [Real.dist_eq, sub_zero] at hlt
        exact (abs_lt.mp hlt).2.le
    linarith
  calc |subsetEntropyVec P' S - h S|
      = |(subsetEntropyVec P' S - hApprox S) + (hApprox S - h S)| := by ring_nf
    _ ≤ |subsetEntropyVec P' S - hApprox S| + |hApprox S - h S| := abs_add_le _ _
    _ = |subsetEntropyVec P' S - hApprox S| + |h S - hApprox S| := by rw [abs_sub_comm (hApprox S)]
    _ ≤ δ / 2 + δ / 2 := add_le_add h2 h1.le
    _ = δ := by ring

/-! ### 2. Conditional-Law Mutual Information Bound via Audenaert Continuity -/

/-- For a joint distribution `P` on `Fin K × Ω` whose first marginal is uniform on `Fin K`,
`mutualInfo P ≤ (1 / K) * ∑ b : Fin K, |H(P.snd) - H(P_{Y|M=b})|`. -/
lemma mutualInfo_le_avg_abs_entropy_diff {K : ℕ} {Ω : Type*} [Fintype Ω]
    (hK : 0 < K) (condDist : Fin K → ProbDist Ω) :
    letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    let P : ProbDist (Fin K × Ω) :=
      { pmf := fun p => ((1 : ℝ) / (K : ℝ)) * (condDist p.1).pmf p.2
        nonneg := fun p => mul_nonneg (by positivity) ((condDist p.1).nonneg p.2)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum]
          simp only [ProbDist.sum_one, mul_one,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
          field_simp }
    mutualInfo P ≤ ((1 : ℝ) / (K : ℝ)) * ∑ b : Fin K, |shannonEntropy P.snd - shannonEntropy (condDist b)| := by
  intro P
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  -- Compute H(P) = log2 K + (1/K) ∑_b H(condDist b)
  have hH_P : shannonEntropy P = log2 (K : ℝ) + ((1 : ℝ) / (K : ℝ)) * ∑ b : Fin K, shannonEntropy (condDist b) := by
    unfold shannonEntropy
    dsimp only [P]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ b : Fin K,
        ∑ y : Ω, negPLogP (((1 : ℝ) / (K : ℝ)) * (condDist b).pmf y) =
        ((1 : ℝ) / (K : ℝ)) * shannonEntropy (condDist b) + ((1 : ℝ) / (K : ℝ)) * log2 (K : ℝ) := by
      intro b
      have hterm : ∀ y : Ω, negPLogP (((1 : ℝ) / (K : ℝ)) * (condDist b).pmf y) =
          ((1 : ℝ) / (K : ℝ)) * negPLogP ((condDist b).pmf y) +
          (condDist b).pmf y * (((1 : ℝ) / (K : ℝ)) * log2 (K : ℝ)) := by
        intro y
        rcases ((condDist b).nonneg y).eq_or_lt with h0 | hy_pos
        · rw [← h0]; simp [negPLogP]
        · have h1K : 0 < (1 : ℝ) / (K : ℝ) := by positivity
          have hprod : 0 < ((1 : ℝ) / (K : ℝ)) * (condDist b).pmf y := mul_pos h1K hy_pos
          simp only [negPLogP, not_le.mpr hprod, not_le.mpr hy_pos, ↓reduceIte]
          rw [log2_mul_pos h1K hy_pos]
          have hlog1K : log2 ((1 : ℝ) / (K : ℝ)) = -log2 (K : ℝ) := by
            unfold log2; rw [one_div, Real.log_inv, neg_div]
          rw [hlog1K]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        (condDist b).sum_one, one_mul]
      rfl
    rw [Finset.sum_congr rfl fun b _ => hinner b, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcancel : (K : ℝ) * (((1 : ℝ) / (K : ℝ)) * log2 (K : ℝ)) = log2 (K : ℝ) := by field_simp
    rw [hcancel]; simp only [shannonEntropy]; ring
  have hH_fst : shannonEntropy P.fst = log2 (K : ℝ) := by
    have hfst : P.fst = (ProbDist.uniform : ProbDist (Fin K)) := by
      apply probDist_ext; intro b
      simp only [ProbDist.fst, P, ProbDist.uniform, ← Finset.mul_sum, (condDist b).sum_one, mul_one,
        Fintype.card_fin]
    rw [hfst]
    unfold shannonEntropy ProbDist.uniform
    simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1K : 0 < (1 : ℝ) / (K : ℝ) := by positivity
    simp only [negPLogP, not_le.mpr h1K, ↓reduceIte]
    unfold log2; rw [one_div, Real.log_inv]; field_simp
  have hmi_eq : mutualInfo P = ((1 : ℝ) / (K : ℝ)) * ∑ b : Fin K, (shannonEntropy P.snd - shannonEntropy (condDist b)) := by
    unfold mutualInfo
    rw [hH_P, hH_fst, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    have hcancel : ((1 : ℝ) / (K : ℝ)) * ((K : ℝ) * shannonEntropy P.snd) = shannonEntropy P.snd := by
      field_simp
    rw [hcancel]; ring
  rw [hmi_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun b _ => le_abs_self _

/-! ### 3. Main Achievability Theorem (Zero Error and Exponentially Vanishing Total Leakage) -/

set_option maxHeartbeats 4000000 in
/-- **Theorem 1 (Achievability):** For every wiretap DAG `G` with `∅ ∈ G.wiretaps`,
for every `0 < R < penalizedMax G`, there exist `γ > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`,
there exists a blocklength-`n` code of message size `K = 2 ^ ⌈n R⌉` with zero decoding error
at every sink and `max_{Z ∈ Z} I(M; Y_Z) ≤ 2^{-γ n}`. -/
theorem theorem1_achievability (G : WiretapDAG) (hEmpty : ∅ ∈ G.wiretaps)
    {R : ℝ} (hR0 : 0 < R) (hRlt : R < penalizedMax G) :
    ∃ (γ : ℝ) (_ : 0 < γ) (N₀ : ℕ), ∀ n ≥ N₀,
      ∃ c : WiretapCode G n (2 ^ Nat.ceil ((n : ℝ) * R)),
        (∀ t (ht : t ∈ G.sinks), c.sinkErrorProb t ht = 0) ∧
        (∀ Z ∈ G.wiretaps, c.wiretapLeakage Z ≤ (2 : ℝ) ^ (-γ * (n : ℝ))) := by
  classical
  -- Step 1: Fix a maximizer h ∈ K_m(2|E|) with Φ(h) = penalizedMax G > R
  let m : ℕ := G.numE + 1
  obtain ⟨h, hh_slice, hPhi_eq⟩ := exists_eq_penalizedMax G
  have hR_lt_Phi : R < penalizedPhi G h := hPhi_eq.symm ▸ hRlt
  set Δ : ℝ := penalizedDen G h
  have hΔ_ge1 : 1 ≤ Δ := one_le_penalizedDen G h
  have hΔ_pos : 0 < Δ := by linarith
  set η : ℝ := Δ * (penalizedPhi G h - R)
  have hη_pos : 0 < η := mul_pos hΔ_pos (sub_pos.mpr hR_lt_Phi)
  have hNum_eq : penalizedNum G h = Δ * R + η := by
    unfold η Δ penalizedPhi at *; field_simp [hΔ_pos.ne']; ring
  -- Step 2: Set tolerances ε, δ and approximate h by rational pmf P'
  set ε : ℝ := η / (8 * (R + 1 + (G.numE : ℝ) + (G.sinks.card : ℝ)))
  have hε_pos : 0 < ε := by positivity
  set δ : ℝ := min (ε / 2) (η / (8 * (1 + (G.numE : ℝ) + (G.sinks.card : ℝ))))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨k, hk_pos, D₀, hD₀_pos, num, P', hsum, hpmf, hdist⟩ :=
    exists_rational_approx_of_almostEntropic' (Nat.succ_pos G.numE) hh_slice.1 hδ_pos
  set h' : Finset (Fin m) → ℝ := subsetEntropyVec P'
  have h'_edge : ∀ e : Fin G.numE, h' {e.succ} ≤ Δ + ε / 2 := by
    intro e
    have hd := (abs_le.mp (le_trans (abs_sub_le_supDist h' h {e.succ}) hdist)).2
    have he := edge_le_penalizedDen G h e
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith
  -- Lipschitz bound on penalizedNum: penalizedNum G h' ≥ Δ * R + 3η/4
  have h'_slack : Δ * R + 3 * η / 4 ≤ penalizedNum G h' := by
    have hcond_lip : ∀ A B : Finset (Fin m), |condSetFn h A B - condSetFn h' A B| ≤ 2 * δ := by
      intro A B; unfold condSetFn
      have h1 := le_trans (abs_sub_le_supDist h' h (A ∪ B)) hdist
      have h2 := le_trans (abs_sub_le_supDist h' h B) hdist
      calc |(h (A ∪ B) - h B) - (h' (A ∪ B) - h' B)|
          = |(h' B - h B) - (h' (A ∪ B) - h (A ∪ B))| := by ring_nf
        _ ≤ |h' B - h B| + |h' (A ∪ B) - h (A ∪ B)| := abs_sub _ _
        _ ≤ δ + δ := add_le_add h2 h1
        _ = 2 * δ := by ring
    have hmin_diff : G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h {0} (edgeImg Z)) -
        G.wiretaps.inf' G.wiretaps_nonempty (fun Z => condSetFn h' {0} (edgeImg Z)) ≤ 2 * δ := by
      -- Pick Z_min where h' attains min
      obtain ⟨Z₀, hZ₀, hZ₀_eq⟩ := Finset.exists_mem_eq_inf' G.wiretaps_nonempty
        (fun Z => condSetFn h' {0} (edgeImg Z))
      have h1 := Finset.inf'_le (f := fun Z => condSetFn h {0} (edgeImg Z)) hZ₀
      have h2 := (abs_le.mp (hcond_lip {0} (edgeImg Z₀))).2
      linarith
    have hD_diff : penaltyD G h' - penaltyD G h ≤ 2 * ((G.numE : ℝ) + (G.sinks.card : ℝ)) * δ := by
      unfold penaltyD
      have h1 : ∑ e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source),
          (condSetFn h' {e.succ} (edgeImg (G.inEdges (G.tail e))) -
           condSetFn h {e.succ} (edgeImg (G.inEdges (G.tail e)))) ≤ 2 * (G.numE : ℝ) * δ := by
        calc _ ≤ ∑ _e ∈ Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source), (2 * δ) :=
              Finset.sum_le_sum fun e _ => by
                linarith [(abs_le.mp (hcond_lip {e.succ} (edgeImg (G.inEdges (G.tail e))))).1]
          _ = ((Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source)).card : ℝ) * (2 * δ) := by simp
          _ ≤ (G.numE : ℝ) * (2 * δ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : (Finset.univ.filter (fun e : Fin G.numE => G.tail e ≠ G.source)).card ≤ G.numE := by
                calc _ ≤ (Finset.univ : Finset (Fin G.numE)).card := Finset.card_filter_le _ _
                  _ = G.numE := by simp
              exact_mod_cast this
          _ = 2 * (G.numE : ℝ) * δ := by ring
      have h2 : ∑ t ∈ G.sinks, (condSetFn h' {0} (edgeImg (G.inEdges t)) -
          condSetFn h {0} (edgeImg (G.inEdges t))) ≤ 2 * (G.sinks.card : ℝ) * δ := by
        calc _ ≤ ∑ _t ∈ G.sinks, (2 * δ) :=
              Finset.sum_le_sum fun t _ => by
                linarith [(abs_le.mp (hcond_lip {0} (edgeImg (G.inEdges t)))).1]
          _ = 2 * (G.sinks.card : ℝ) * δ := by simp; ring
      rw [Finset.sum_sub_distrib] at h1 h2
      linarith
    have hδ_le2 : 2 * (1 + (G.numE : ℝ) + (G.sinks.card : ℝ)) * δ ≤ η / 4 := by
      have hle : δ ≤ η / (8 * (1 + (G.numE : ℝ) + (G.sinks.card : ℝ))) := min_le_right _ _
      have hpos : 0 < 1 + (G.numE : ℝ) + (G.sinks.card : ℝ) := by positivity
      calc 2 * (1 + (G.numE : ℝ) + (G.sinks.card : ℝ)) * δ
          ≤ 2 * (1 + (G.numE : ℝ) + (G.sinks.card : ℝ)) * (η / (8 * (1 + (G.numE : ℝ) + (G.sinks.card : ℝ)))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = η / 4 := by field_simp; ring
    unfold penalizedNum at hNum_eq ⊢
    linarith
  -- Step 3: Set exponential rate γ₀ and γ
  set γ₀ : ℝ := η / (8 * (Δ + ε))
  have hγ₀_pos : 0 < γ₀ := by positivity
  set γ : ℝ := γ₀ / 2
  have hγ_pos : 0 < γ := by positivity
  -- Helper: asymptotic polynomial/logarithmic terms are eventually dominated by linear terms
  -- Choose N₀ large enough so all asymptotic inequalities hold for all n ≥ N₀
  have hεR : ε * R ≤ η / 8 := by
    unfold ε
    have hpos : 0 < R + 1 + (G.numE : ℝ) + (G.sinks.card : ℝ) := by positivity
    have hR_le : R ≤ R + 1 + (G.numE : ℝ) + (G.sinks.card : ℝ) := by
      have : (0 : ℝ) ≤ 1 + (G.numE : ℝ) + (G.sinks.card : ℝ) := by positivity
      linarith
    calc (η / (8 * (R + 1 + (G.numE : ℝ) + (G.sinks.card : ℝ)))) * R
        ≤ (η / (8 * (R + 1 + (G.numE : ℝ) + (G.sinks.card : ℝ)))) * (R + 1 + (G.numE : ℝ) + (G.sinks.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ = η / 8 := by field_simp
  -- For any n ≥ N₀, define q(n) = ⌊n / (D₀ * (Δ + ε))⌋ and t(n) = q(n) * D₀
  -- Asymptotic bounds on t(n), ε_n, and Audenaert leakage
  set C_type : ℝ := (1 + (G.numE : ℝ) + (G.sinks.card : ℝ)) * ((k ^ m : ℕ) : ℝ)
  have hC_type_nn : 0 ≤ C_type := by positivity
  -- Eventual condition 1: q(n) ≥ 1 and t(n) ≥ n / (2 * (Δ + ε))
  have hev_t : ∀ᶠ n : ℕ in atTop,
      1 ≤ Nat.floor ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε))) ∧
      (n : ℝ) / (2 * (Δ + ε)) ≤ ((Nat.floor ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε))) * D₀ : ℕ) : ℝ) ∧
      1 + (D₀ : ℝ) * (Δ + ε) * R + C_type * log2 (((n : ℕ) : ℝ) + 1) ≤
        (η / 8) * ((Nat.floor ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε))) * D₀ : ℕ) : ℝ) := by
    have hlim_q : Tendsto (fun n : ℕ => (n : ℝ) / ((D₀ : ℝ) * (Δ + ε))) atTop atTop :=
      (tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)
    have h1 : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ) / ((D₀ : ℝ) * (Δ + ε)) :=
      hlim_q.eventually (Filter.eventually_ge_atTop 2)
    have hlog_div : Tendsto (fun n : ℕ => log2 ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ => Real.log (x + 1) / (x + 1)) atTop (nhds 0) := by
        have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        simpa [Function.comp_def] using this
      have hmul : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
          simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hadd : Tendsto (fun n : ℕ => (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
        refine hadd.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop 0] with n hn
        have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        field_simp
      have hdiv2 : Tendsto (fun n : ℕ =>
          (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)) / Real.log 2)
          atTop (nhds 0) := by
        simpa using ((h0.comp tendsto_natCast_atTop_atTop).mul hmul).div_const (Real.log 2)
      refine hdiv2.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      unfold log2; field_simp
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim_lhs : Tendsto (fun n : ℕ =>
        (1 + (D₀ : ℝ) * (Δ + ε) * R) / (n : ℝ) + C_type * (log2 ((n : ℝ) + 1) / (n : ℝ)))
        atTop (nhds 0) := by
      have ha := hinv.const_mul (1 + (D₀ : ℝ) * (Δ + ε) * R)
      have hb := hlog_div.const_mul C_type
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using ha.add hb
    have h2 : ∀ᶠ n : ℕ in atTop,
        (1 + (D₀ : ℝ) * (Δ + ε) * R) / (n : ℝ) + C_type * (log2 ((n : ℝ) + 1) / (n : ℝ)) ≤
        η / (16 * (Δ + ε)) :=
      hlim_lhs.eventually (ge_mem_nhds (div_pos hη_pos (mul_pos (by norm_num) (add_pos hΔ_pos hε_pos))))
    filter_upwards [h1, h2, Filter.eventually_gt_atTop 0] with n hn1 hn2 hn0
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hq_ge2 : 2 ≤ Nat.floor ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε))) := Nat.le_floor hn1
    have hq_ge1 : 1 ≤ Nat.floor ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε))) := by omega
    have hfl_gt : (n : ℝ) / ((D₀ : ℝ) * (Δ + ε)) - 1 ≤ (Nat.floor ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε))) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε)))]
    have hfl_half : (n : ℝ) / (2 * (D₀ : ℝ) * (Δ + ε)) ≤ (Nat.floor ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε))) : ℝ) := by
      have : (n : ℝ) / (2 * (D₀ : ℝ) * (Δ + ε)) = ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε))) / 2 := by
        have hD0R : (D₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD₀_pos).ne'
        have hDe : Δ + ε ≠ 0 := (add_pos hΔ_pos hε_pos).ne'
        field_simp
      linarith
    have ht_ge : (n : ℝ) / (2 * (Δ + ε)) ≤ ((Nat.floor ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε))) * D₀ : ℕ) : ℝ) := by
      push_cast
      have hD0R : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀_pos
      have := mul_le_mul_of_nonneg_right hfl_half hD0R.le
      have hrw : (n : ℝ) / (2 * (D₀ : ℝ) * (Δ + ε)) * (D₀ : ℝ) = (n : ℝ) / (2 * (Δ + ε)) := by
        field_simp
      linarith
    refine ⟨hq_ge1, ht_ge, ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hn2 hnR.le
    have hlhs_eq : ((1 + (D₀ : ℝ) * (Δ + ε) * R) / (n : ℝ) + C_type * (log2 ((n : ℝ) + 1) / (n : ℝ))) * (n : ℝ) =
        1 + (D₀ : ℝ) * (Δ + ε) * R + C_type * log2 ((n : ℝ) + 1) := by
      field_simp
    rw [hlhs_eq] at hmul
    have hrhs_le : η / (16 * (Δ + ε)) * (n : ℝ) ≤ (η / 8) * ((Nat.floor ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε))) * D₀ : ℕ) : ℝ) := by
      have : η / (16 * (Δ + ε)) * (n : ℝ) = (η / 8) * ((n : ℝ) / (2 * (Δ + ε))) := by
        have hDe : Δ + ε ≠ 0 := (add_pos hΔ_pos hε_pos).ne'
        field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left ht_ge (by positivity)
    exact le_trans hmul hrhs_le
  -- Eventual condition 2: exponential decay dominates polynomial prefactor in Audenaert bound
  have hev_exp : ∀ᶠ n : ℕ in atTop,
      ((G.wiretaps.card : ℝ) * Real.sqrt 2) * (2 : ℝ) ^ (-(η / (8 * (Δ + ε))) * (n : ℝ)) ≤ 1 / 32 ∧
      ∀ Z ∈ G.wiretaps,
        8 * (((G.wiretaps.card : ℝ) * Real.sqrt 2) * (2 : ℝ) ^ (-γ₀ * (n : ℝ))) * ((n : ℝ) * (Z.card : ℝ)) +
        binaryEntropy (8 * (((G.wiretaps.card : ℝ) * Real.sqrt 2) * (2 : ℝ) ^ (-γ₀ * (n : ℝ)))) ≤
        (2 : ℝ) ^ (-γ * (n : ℝ)) := by
    set A0 : ℝ := (G.wiretaps.card : ℝ) * Real.sqrt 2
    have hA0_pos : 0 < A0 := by
      have : 0 < G.wiretaps.card := Finset.card_pos.mpr G.wiretaps_nonempty
      positivity
    -- 2^(-γ₀ n) → 0
    have hpow_lim : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-γ₀ * (n : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ (-γ₀)) ^ n) atTop (nhds 0) := by
        refine tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) ?_
        exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ₀_pos)
      refine h1.congr fun n => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    -- n * 2^(-γ n) → 0
    have hn_pow_lim : Tendsto (fun n : ℕ => (n : ℝ) * (2 : ℝ) ^ (-γ * (n : ℝ))) atTop (nhds 0) := by
      have hr : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ_pos)
      have h0 : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
      have hlim := tendsto_self_mul_const_pow_of_lt_one (r := (2 : ℝ) ^ (-γ)) h0.le hr
      refine hlim.congr fun n => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    -- For binaryEntropy(x) with 0 < x ≤ 1/4: binaryEntropy x ≤ x * (2 - log2 x)
    -- Actually even simpler: for 0 < x ≤ 1/4, -(1-x) log₂(1-x) ≤ 2x (since -ln(1-x) ≤ 2x for x ≤ 1/2),
    -- so binaryEntropy x ≤ x * (-log2 x + 2)!
    have hbin_le : ∀ x : ℝ, 0 < x → x ≤ 1 / 4 → binaryEntropy x ≤ x * (-log2 x + 2) := by
      intro x hx0 hx4
      unfold binaryEntropy negPLogP
      have h1x : 0 < 1 - x := by linarith
      simp only [not_le.mpr hx0, not_le.mpr h1x, ↓reduceIte]
      have h2 : -(1 - x) * log2 (1 - x) ≤ 2 * x := by
        -- ln(1 - x) ≥ -x / (1 - x) (from 1 - 1/(1-x) ≤ ln(1-x) since ln t ≥ 1 - 1/t)
        have hlog := Real.one_sub_inv_le_log_of_pos h1x
        have hmul : (1 - x) * (1 - (1 - x)⁻¹) ≤ (1 - x) * Real.log (1 - x) :=
          mul_le_mul_of_nonneg_left hlog h1x.le
        have hsimp : (1 - x) * (1 - (1 - x)⁻¹) = -x := by field_simp [h1x.ne']; ring
        rw [hsimp] at hmul
        have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
          have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
          norm_num at this; linarith
        unfold log2
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hdiv : -(1 - x) * (Real.log (1 - x) / Real.log 2) ≤ x / Real.log 2 := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right hlog2_pos]
          linarith
        have hxdiv : x / Real.log 2 ≤ 2 * x := by
          rw [div_le_iff₀ hlog2_pos]; nlinarith
        linarith
      linarith
    have h1 : ∀ᶠ n : ℕ in atTop, A0 * (2 : ℝ) ^ (-γ₀ * (n : ℝ)) ≤ 1 / 32 :=
      (hpow_lim.const_mul A0).eventually (ge_mem_nhds (by norm_num))
    have h2 : ∀ᶠ n : ℕ in atTop,
        (8 * A0 * ((G.numE : ℝ) + γ₀)) * ((n : ℝ) * (2 : ℝ) ^ (-γ * (n : ℝ))) +
        (8 * A0 * (2 + |log2 (8 * A0)|)) * (2 : ℝ) ^ (-γ * (n : ℝ)) ≤ 1 := by
      have ha := hn_pow_lim.const_mul (8 * A0 * ((G.numE : ℝ) + γ₀))
      have hpow_g : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-γ * (n : ℝ))) atTop (nhds 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ_pos))
        refine h.congr fun n => by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hb := hpow_g.const_mul (8 * A0 * (2 + |log2 (8 * A0)|))
      have hsum := ha.add hb
      rw [mul_zero, mul_zero, add_zero] at hsum
      exact hsum.eventually (ge_mem_nhds zero_lt_one)
    filter_upwards [h1, h2] with n hn1 hn2
    refine ⟨hn1, fun Z _ => ?_⟩
    set x : ℝ := 8 * (A0 * (2 : ℝ) ^ (-γ₀ * (n : ℝ)))
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 4 := by linarith
    have hb := hbin_le x hx_pos hx_le
    have hlogx : -log2 x ≤ γ₀ * (n : ℝ) + |log2 (8 * A0)| := by
      have hx_eq : x = (8 * A0) * (2 : ℝ) ^ (-γ₀ * (n : ℝ)) := by unfold x; ring
      rw [hx_eq, log2_mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)]
      have hlogpow : log2 ((2 : ℝ) ^ (-γ₀ * (n : ℝ))) = -γ₀ * (n : ℝ) := by
        unfold log2; rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        have hne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
      rw [hlogpow]
      linarith [neg_le_abs (log2 (8 * A0))]
    have hZ_le : (Z.card : ℝ) ≤ (G.numE : ℝ) := by
      have : Z.card ≤ G.numE := by
        calc Z.card ≤ (Finset.univ : Finset (Fin G.numE)).card := Finset.card_le_univ _
          _ = G.numE := by simp
      exact_mod_cast this
    have hsplit_pow : (2 : ℝ) ^ (-γ₀ * (n : ℝ)) = (2 : ℝ) ^ (-γ * (n : ℝ)) * (2 : ℝ) ^ (-γ * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; unfold γ; ring
    have hpow_pos : 0 < (2 : ℝ) ^ (-γ * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    calc x * ((n : ℝ) * (Z.card : ℝ)) + binaryEntropy x
        ≤ x * ((n : ℝ) * (Z.card : ℝ)) + x * (-log2 x + 2) := by linarith [hb]
      _ = x * ((n : ℝ) * (Z.card : ℝ) + -log2 x + 2) := by ring
      _ ≤ x * ((n : ℝ) * (G.numE : ℝ) + (γ₀ * (n : ℝ) + |log2 (8 * A0)|) + 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
      _ = ((8 * A0 * ((G.numE : ℝ) + γ₀)) * ((n : ℝ) * (2 : ℝ) ^ (-γ * (n : ℝ))) +
           (8 * A0 * (2 + |log2 (8 * A0)|)) * (2 : ℝ) ^ (-γ * (n : ℝ))) * (2 : ℝ) ^ (-γ * (n : ℝ)) := by
          unfold x; rw [hsplit_pow]; ring
      _ ≤ 1 * (2 : ℝ) ^ (-γ * (n : ℝ)) := mul_le_mul_of_nonneg_right hn2 hpow_pos.le
      _ = (2 : ℝ) ^ (-γ * (n : ℝ)) := one_mul _
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_t.and hev_exp)
  refine ⟨γ, hγ_pos, N₀, fun n hn => ?_⟩
  obtain ⟨⟨hq_ge1, ht_ge, hslack_n⟩, ⟨hε_small, hleak_step⟩⟩ := hN₀ n hn
  -- Step 4: Construct the blocklength-n wiretap code using Lemma 2 + fiber conditioning + binning
  set q : ℕ := Nat.floor ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε)))
  have hq_pos : 0 < q := by omega
  set t : ℕ := q * D₀
  have ht_pos : 0 < t := Nat.mul_pos hq_pos hD₀_pos
  have ht_le_n : (t : ℝ) * (Δ + ε) ≤ (n : ℝ) := by
    have hfl : (q : ℝ) ≤ (n : ℝ) / ((D₀ : ℝ) * (Δ + ε)) :=
      Nat.floor_le (by positivity)
    have hD0 : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀_pos
    have hmul := mul_le_mul_of_nonneg_right hfl (mul_pos hD0 (by positivity : 0 < Δ + ε)).le
    have hsimp : (n : ℝ) / ((D₀ : ℝ) * (Δ + ε)) * ((D₀ : ℝ) * (Δ + ε)) = (n : ℝ) := by
      field_simp
    push_cast [t]; linarith
  have ht_le_n_nat : t ≤ n := by
    have h1 : (t : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h1
  -- Apply Lemma 2 Part 1 to P' at length t = q * D₀
  have hL2 := lemma2_quasi_uniform (α := fun _ : Fin m => Fin k) hD₀_pos hq_pos P' num hsum hpmf
  have hP'_mem : P' ∈ typesSet (Fin m → Fin k) ht_pos := rational_mem_typesSet hD₀_pos hq_pos P' num hsum hpmf
  have hT_ne : (typeClass ht_pos P').Nonempty := by
    simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and] at hP'_mem
    obtain ⟨x₀, hx₀⟩ := hP'_mem
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  let Q := uniformOnFinset (typeClass ht_pos P') hT_ne
  let proj (A : Finset (Fin m)) (x : Fin t → (Fin m → Fin k)) : Fin t → ((i : A) → Fin k) :=
    fun j i => x j i.1
  let Pmarg (A : Finset (Fin m)) : ProbDist ((i : A) → Fin k) :=
    P'.map (fun x (i : A) => x i.1)
  let Ht (A : Finset (Fin m)) : ℝ := shannonEntropy (Q.map (proj A))
  have hA_info : ∀ A : Finset (Fin m), ∃ hA_ne : (typeClass ht_pos (Pmarg A)).Nonempty,
      Q.map (proj A) = uniformOnFinset (typeClass ht_pos (Pmarg A)) hA_ne ∧
      (t : ℝ) * h' A - (Fintype.card ((i : A) → Fin k) : ℝ) * log2 ((t : ℝ) + 1) ≤ Ht A ∧
      Ht A ≤ (t : ℝ) * h' A := hL2.1
  have hfib_info := hL2.2
  -- Edge alphabet embeddings: for each e, |T_{e.succ}| ≤ 2^n, so there is an injection into Fin n → Bool
  have hedge_emb : ∀ e : Fin G.numE,
      ∃ f : { y : Fin t → ((i : ({e.succ} : Finset (Fin m))) → Fin k) // y ∈ typeClass ht_pos (Pmarg {e.succ}) } →
        (Fin n → Bool), Function.Injective f := by
    intro e
    obtain ⟨hAe, hQe, _, hUe⟩ := hA_info {e.succ}
    have hcard_le : (typeClass ht_pos (Pmarg {e.succ})).card ≤ 2 ^ n := by
      have hH_eq : Ht {e.succ} = log2 ((typeClass ht_pos (Pmarg {e.succ})).card : ℝ) := by
        unfold Ht; rw [hQe, shannonEntropy_uniformOnFinset]
      have hlog_le : log2 ((typeClass ht_pos (Pmarg {e.succ})).card : ℝ) ≤ (n : ℝ) := by
        have h1 := h'_edge e
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        have h2 : (t : ℝ) * h' {e.succ} ≤ (t : ℝ) * (Δ + ε) := by nlinarith
        linarith
      have hpos : (0 : ℝ) < ((typeClass ht_pos (Pmarg {e.succ})).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hAe)
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      unfold log2 at hlog_le
      have hmul := (div_le_iff₀ hlog2).mp hlog_le
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log hpos] at hexp
      have hrhs : Real.exp ((n : ℝ) * Real.log 2) = ((2 ^ n : ℕ) : ℝ) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; push_cast; rfl
      rw [hrhs] at hexp
      exact_mod_cast hexp
    have hcard_fin : Fintype.card { y // y ∈ typeClass ht_pos (Pmarg {e.succ}) } ≤ Fintype.card (Fin n → Bool) := by
      rw [Fintype.card_coe]; simp [hcard_le]
    exact Function.Embedding.nonempty_of_card_le hcard_fin |>.elim fun emb => ⟨emb, emb.injective⟩
  choose embedEdge hembed_inj using hedge_emb
  -- Step 5: Fiber-index conditioning across all non-source edges and all sinks
  -- For any F, G : Finset (Fin m), every g ∈ T_G has fiber size N_{F|G} = |T_{F∪G}| / |T_G|
  let fiberCard (F G : Finset (Fin m)) : ℕ :=
    (typeClass ht_pos (Pmarg (F ∪ G))).card / (typeClass ht_pos (Pmarg G)).card
  have hfiberCard_mul : ∀ (F G : Finset (Fin m)) (g : Fin t → ((i : G) → Fin k)),
      g ∈ typeClass ht_pos (Pmarg G) →
      ((typeClass ht_pos (Pmarg (F ∪ G))).filter
        (fun fg => (fun j (i : G) => fg j ⟨i.1, Finset.mem_union_right F i.2⟩) = g)).card =
      fiberCard F G := by
    intro F G g hg
    have hmul := (hfib_info F G g hg).1
    have hGpos : 0 < (typeClass ht_pos (Pmarg G)).card :=
      Finset.card_pos.mpr ⟨g, hg⟩
    unfold fiberCard
    exact Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hGpos) (by simpa [Pmarg] using hmul)
  have hfiberCard_rpow : ∀ (F G : Finset (Fin m)),
      (fiberCard F G : ℝ) = (2 : ℝ) ^ (condSetFn Ht F G) := by
    intro F G
    obtain ⟨hG_ne, _, _, _⟩ := hA_info G
    obtain ⟨g₀, hg₀⟩ := hG_ne
    rw [← hfiberCard_mul F G g₀ hg₀]
    exact (hfib_info F G g₀ hg₀).2
  -- Define a bijection from each fiber over g to Fin (fiberCard F G)
  have hfiber_idx : ∀ (F G : Finset (Fin m)) (g : Fin t → ((i : G) → Fin k)),
      g ∈ typeClass ht_pos (Pmarg G) →
      Nonempty ({ fg : Fin t → ((i : (F ∪ G : Finset (Fin m))) → Fin k) //
        fg ∈ typeClass ht_pos (Pmarg (F ∪ G)) ∧
        (fun j (i : G) => fg j ⟨i.1, Finset.mem_union_right F i.2⟩) = g } ≃ Fin (fiberCard F G)) := by
    intro F G g hg
    apply Fintype.card_eq.mp
    rw [Fintype.card_fin]
    have hsub : Fintype.card { fg // fg ∈ typeClass ht_pos (Pmarg (F ∪ G)) ∧
        (fun j (i : G) => fg j ⟨i.1, Finset.mem_union_right F i.2⟩) = g } =
        ((typeClass ht_pos (Pmarg (F ∪ G))).filter
          (fun fg => (fun j (i : G) => fg j ⟨i.1, Finset.mem_union_right F i.2⟩) = g)).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact
        { toFun := fun ⟨fg, h1, h2⟩ => ⟨fg, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
          invFun := fun ⟨fg, h⟩ => ⟨fg, (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hsub, hfiberCard_mul F G g hg]
  let idxOf (F G : Finset (Fin m)) (g : Fin t → ((i : G) → Fin k)) (hg : g ∈ typeClass ht_pos (Pmarg G)) :
      { fg // fg ∈ typeClass ht_pos (Pmarg (F ∪ G)) ∧
        (fun j (i : G) => fg j ⟨i.1, Finset.mem_union_right F i.2⟩) = g } ≃ Fin (fiberCard F G) :=
    Classical.choice (hfiber_idx F G g hg)
  let nonSrc : Finset (Fin G.numE) := Finset.univ.filter (fun e => G.tail e ≠ G.source)
  let JointIdx : Type :=
    ((e : nonSrc) → Fin (fiberCard {e.1.succ} (edgeImg (G.inEdges (G.tail e.1))))) ×
    ((s : G.sinks) → Fin (fiberCard {0} (edgeImg (G.inEdges s.1))))
  have hproj_in_T : ∀ (A : Finset (Fin m)) (x : Fin t → (Fin m → Fin k)),
      x ∈ typeClass ht_pos P' → proj A x ∈ typeClass ht_pos (Pmarg A) := by
    intro A x hx
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    change empiricalType ht_pos ((fun v (i : A) => v i.1) ∘ x) = P'.map (fun v (i : A) => v i.1)
    rw [empiricalType_comp_map, hx]
  let jointIndex (x : { x // x ∈ typeClass ht_pos P' }) : JointIdx :=
    (fun e => idxOf {e.1.succ} (edgeImg (G.inEdges (G.tail e.1)))
        (proj (edgeImg (G.inEdges (G.tail e.1))) x.1) (hproj_in_T _ x.1 x.2)
        ⟨proj ({e.1.succ} ∪ edgeImg (G.inEdges (G.tail e.1))) x.1, hproj_in_T _ x.1 x.2, rfl⟩,
     fun s => idxOf {0} (edgeImg (G.inEdges s.1))
        (proj (edgeImg (G.inEdges s.1)) x.1) (hproj_in_T _ x.1 x.2)
        ⟨proj ({0} ∪ edgeImg (G.inEdges s.1)) x.1, hproj_in_T _ x.1 x.2, rfl⟩)
  -- Cardinality of JointIdx equals 2^{D(Ht)}
  have hJointCard : (Fintype.card JointIdx : ℝ) = (2 : ℝ) ^ (penaltyD G Ht) := by
    simp only [JointIdx, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Nat.cast_mul, Nat.cast_prod]
    simp_rw [hfiberCard_rpow]
    rw [Finset.prod_coe_sort (s := nonSrc) (f := fun e => (2 : ℝ) ^ condSetFn Ht {e.succ} (edgeImg (G.inEdges (G.tail e)))),
        Finset.prod_coe_sort (s := G.sinks) (f := fun s => (2 : ℝ) ^ condSetFn Ht {0} (edgeImg (G.inEdges s))),
        ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rfl
  -- Pigeonhole: pick iStar : JointIdx with fiber SStar of size |SStar| * |JointIdx| ≥ |typeClass ht_pos P'|
  have hex_iStar : ∃ iStar : JointIdx,
      (typeClass ht_pos P').card ≤
        ((Finset.univ : Finset { x // x ∈ typeClass ht_pos P' }).filter (fun x => jointIndex x = iStar)).card *
        Fintype.card JointIdx := by
    have hsum_fib : (typeClass ht_pos P').card =
        ∑ i : JointIdx,
          ((Finset.univ : Finset { x // x ∈ typeClass ht_pos P' }).filter (fun x => jointIndex x = i)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := jointIndex)
        (s := (Finset.univ : Finset { x // x ∈ typeClass ht_pos P' }))
        (t := (Finset.univ : Finset JointIdx)) (fun _ _ => Finset.mem_univ _)
      simpa [Fintype.card_coe] using h1
    have hJne : (Finset.univ : Finset JointIdx).Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hT_ne
      exact ⟨jointIndex ⟨x₀, hx₀⟩, Finset.mem_univ _⟩
    obtain ⟨iStar, _, hiStar_max⟩ := Finset.exists_max_image (Finset.univ : Finset JointIdx)
      (fun i => ((Finset.univ : Finset { x // x ∈ typeClass ht_pos P' }).filter (fun x => jointIndex x = i)).card) hJne
    refine ⟨iStar, ?_⟩
    rw [hsum_fib]
    calc ∑ i : JointIdx, ((Finset.univ : Finset { x // x ∈ typeClass ht_pos P' }).filter (fun x => jointIndex x = i)).card
        ≤ ∑ _i : JointIdx, ((Finset.univ : Finset { x // x ∈ typeClass ht_pos P' }).filter (fun x => jointIndex x = iStar)).card :=
          Finset.sum_le_sum fun i _ => hiStar_max i (Finset.mem_univ i)
      _ = Fintype.card JointIdx * _ := by simp
      _ = _ := mul_comm _ _
  obtain ⟨iStar, hiStar⟩ := hex_iStar
  let SStar : Finset (Fin t → (Fin m → Fin k)) :=
    ((Finset.univ : Finset { x // x ∈ typeClass ht_pos P' }).filter (fun x => jointIndex x = iStar)).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hSStar_sub : SStar ⊆ typeClass ht_pos P' := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
    exact hy
  have hSStar_card : (typeClass ht_pos P').card ≤ SStar.card * Fintype.card JointIdx := by
    simpa [SStar, Finset.card_map] using hiStar
  have hSStar_ne : SStar.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, zero_mul] at hSStar_card
    exact absurd hSStar_card (not_le.mpr (Finset.card_pos.mpr hT_ne))
  have hSStar_idx : ∀ x ∈ SStar, ∀ hx : x ∈ typeClass ht_pos P', jointIndex ⟨x, hx⟩ = iStar := by
    intro x hx hxT
    rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, hyf, rfl⟩
    exact (Finset.mem_filter.mp hyf).2
  -- Deterministic relay and decoder properties on SStar!
  have hSStar_relay : ∀ (e : Fin G.numE) (he : G.tail e ≠ G.source) (x₁ x₂ : Fin t → (Fin m → Fin k)),
      x₁ ∈ SStar → x₂ ∈ SStar →
      proj (edgeImg (G.inEdges (G.tail e))) x₁ = proj (edgeImg (G.inEdges (G.tail e))) x₂ →
      proj {e.succ} x₁ = proj {e.succ} x₂ := by
    intro e he x₁ x₂ hx₁ hx₂ hin
    have hx₁T := hSStar_sub hx₁
    have hx₂T := hSStar_sub hx₂
    have hi1 := congr_fun (congr_arg Prod.fst (hSStar_idx x₁ hx₁ hx₁T)) ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    have hi2 := congr_fun (congr_arg Prod.fst (hSStar_idx x₂ hx₂ hx₂T)) ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    have hiEq := hi1.trans hi2.symm
    -- Transport along hin
    let g := proj (edgeImg (G.inEdges (G.tail e))) x₁
    have hfg12 : proj ({e.succ} ∪ edgeImg (G.inEdges (G.tail e))) x₁ =
        proj ({e.succ} ∪ edgeImg (G.inEdges (G.tail e))) x₂ := by
      have harg : (⟨proj ({e.succ} ∪ edgeImg (G.inEdges (G.tail e))) x₁, hproj_in_T _ x₁ hx₁T, rfl⟩ :
          { fg // fg ∈ typeClass ht_pos (Pmarg ({e.succ} ∪ edgeImg (G.inEdges (G.tail e)))) ∧
            (fun j (i : edgeImg (G.inEdges (G.tail e))) => fg j ⟨i.1, Finset.mem_union_right _ i.2⟩) = g }) =
          ⟨proj ({e.succ} ∪ edgeImg (G.inEdges (G.tail e))) x₂, hproj_in_T _ x₂ hx₂T, hin.symm⟩ := by
        apply (idxOf {e.succ} (edgeImg (G.inEdges (G.tail e))) g (hproj_in_T _ x₁ hx₁T)).injective
        dsimp only [jointIndex] at hiEq
        have hidx_eq : ∀ {F G : Finset (Fin m)} {g₁ g₂}
            (h1 : g₁ ∈ typeClass ht_pos (Pmarg G)) (h2 : g₂ ∈ typeClass ht_pos (Pmarg G))
            (hg : g₁ = g₂) {fg} (hfg : fg ∈ typeClass ht_pos (Pmarg (F ∪ G)))
            (p1 : (fun j (i : G) => fg j ⟨i.1, Finset.mem_union_right F i.2⟩) = g₁)
            (p2 : (fun j (i : G) => fg j ⟨i.1, Finset.mem_union_right F i.2⟩) = g₂),
            idxOf F G g₁ h1 ⟨fg, hfg, p1⟩ = idxOf F G g₂ h2 ⟨fg, hfg, p2⟩ := by
          rintro F G g₁ _ h1 h2 rfl fg hfg p1 p2; rfl
        have htrans := hidx_eq (F := {e.succ}) (G := edgeImg (G.inEdges (G.tail e)))
          (hproj_in_T _ x₂ hx₂T) (hproj_in_T _ x₁ hx₁T) hin.symm
          (hproj_in_T _ x₂ hx₂T) rfl hin.symm
        exact hiEq.trans htrans
      exact congr_arg Subtype.val harg
    funext j ⟨i, hi⟩
    have hi_eq : i = e.succ := Finset.mem_singleton.mp hi
    subst hi_eq
    have hval := congr_fun (congr_fun hfg12 j) ⟨e.succ, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
    exact hval
  have hSStar_sink : ∀ (s : Fin G.numV) (hs : s ∈ G.sinks) (x₁ x₂ : Fin t → (Fin m → Fin k)),
      x₁ ∈ SStar → x₂ ∈ SStar →
      proj (edgeImg (G.inEdges s)) x₁ = proj (edgeImg (G.inEdges s)) x₂ →
      proj {0} x₁ = proj {0} x₂ := by
    intro s hs x₁ x₂ hx₁ hx₂ hin
    have hx₁T := hSStar_sub hx₁
    have hx₂T := hSStar_sub hx₂
    have hi1 := congr_fun (congr_arg Prod.snd (hSStar_idx x₁ hx₁ hx₁T)) ⟨s, hs⟩
    have hi2 := congr_fun (congr_arg Prod.snd (hSStar_idx x₂ hx₂ hx₂T)) ⟨s, hs⟩
    have hiEq := hi1.trans hi2.symm
    let g := proj (edgeImg (G.inEdges s)) x₁
    have hfg12 : proj ({0} ∪ edgeImg (G.inEdges s)) x₁ = proj ({0} ∪ edgeImg (G.inEdges s)) x₂ := by
      have harg : (⟨proj ({0} ∪ edgeImg (G.inEdges s)) x₁, hproj_in_T _ x₁ hx₁T, rfl⟩ :
          { fg // fg ∈ typeClass ht_pos (Pmarg ({0} ∪ edgeImg (G.inEdges s))) ∧
            (fun j (i : edgeImg (G.inEdges s)) => fg j ⟨i.1, Finset.mem_union_right _ i.2⟩) = g }) =
          ⟨proj ({0} ∪ edgeImg (G.inEdges s)) x₂, hproj_in_T _ x₂ hx₂T, hin.symm⟩ := by
        apply (idxOf {0} (edgeImg (G.inEdges s)) g (hproj_in_T _ x₁ hx₁T)).injective
        dsimp only [jointIndex] at hiEq
        have hidx_eq : ∀ {F G : Finset (Fin m)} {g₁ g₂}
            (h1 : g₁ ∈ typeClass ht_pos (Pmarg G)) (h2 : g₂ ∈ typeClass ht_pos (Pmarg G))
            (hg : g₁ = g₂) {fg} (hfg : fg ∈ typeClass ht_pos (Pmarg (F ∪ G)))
            (p1 : (fun j (i : G) => fg j ⟨i.1, Finset.mem_union_right F i.2⟩) = g₁)
            (p2 : (fun j (i : G) => fg j ⟨i.1, Finset.mem_union_right F i.2⟩) = g₂),
            idxOf F G g₁ h1 ⟨fg, hfg, p1⟩ = idxOf F G g₂ h2 ⟨fg, hfg, p2⟩ := by
          rintro F G g₁ _ h1 h2 rfl fg hfg p1 p2; rfl
        have htrans := hidx_eq (F := {0}) (G := edgeImg (G.inEdges s))
          (hproj_in_T _ x₂ hx₂T) (hproj_in_T _ x₁ hx₁T) hin.symm
          (hproj_in_T _ x₂ hx₂T) rfl hin.symm
        exact hiEq.trans htrans
      exact congr_arg Subtype.val harg
    funext j ⟨i, hi⟩
    have hi_eq : i = 0 := Finset.mem_singleton.mp hi
    subst hi_eq
    exact congr_fun (congr_fun hfg12 j) ⟨0, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
  -- Step 6: Conditioned distribution P on SStar and fiber-max bound (Equation (5))
  let P := uniformOnFinset SStar hSStar_ne
  let UType := Fin t → ((i : ({0} : Finset (Fin m))) → Fin k)
  haveI : Nonempty UType := ⟨fun _ _ => ⟨0, hk_pos⟩⟩
  let ZType (Z : Finset (Fin G.numE)) := Fin t → ((i : edgeImg Z) → Fin k)
  let P_UZ (Z : Finset (Fin G.numE)) : ProbDist (UType × ZType Z) :=
    P.map (fun x => (proj {0} x, proj (edgeImg Z) x))
  have hfiber_max_bound : ∀ Z ∈ G.wiretaps,
      ∑ z : ZType Z, Finset.univ.sup' Finset.univ_nonempty (fun u : UType => (P_UZ Z).pmf (u, z)) ≤
      (2 : ℝ) ^ (penaltyD G Ht - condSetFn Ht {0} (edgeImg Z)) := by
    intro Z _
    obtain ⟨hZ_ne, hQZ, _, _⟩ := hA_info (edgeImg Z)
    obtain ⟨hUZ_ne, hQUZ, _, _⟩ := hA_info ({0} ∪ edgeImg Z)
    have hP_le_Q : ∀ x, P.pmf x ≤ (2 : ℝ) ^ (penaltyD G Ht) * Q.pmf x := by
      intro x
      simp only [P, Q, uniformOnFinset]
      by_cases hx : x ∈ SStar
      · have hxT := hSStar_sub hx
        simp only [hx, hxT, ↓reduceIte]
        have hSpos : (0 : ℝ) < (SStar.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSStar_ne)
        have hTpos : (0 : ℝ) < ((typeClass ht_pos P').card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hT_ne)
        have hcr : ((typeClass ht_pos P').card : ℝ) ≤ (SStar.card : ℝ) * (2 : ℝ) ^ (penaltyD G Ht) := by
          rw [← hJointCard]; exact_mod_cast hSStar_card
        rw [mul_one_div, div_le_div_iff₀ hSpos hTpos, one_mul]
        linarith
      · simp only [hx, ↓reduceIte]; positivity
    have hPUZ_le : ∀ (u : UType) (z : ZType Z),
        (P_UZ Z).pmf (u, z) ≤
          if z ∈ typeClass ht_pos (Pmarg (edgeImg Z))
          then (2 : ℝ) ^ (penaltyD G Ht - Ht ({0} ∪ edgeImg Z)) else 0 := by
      intro u z
      by_cases hz : z ∈ typeClass ht_pos (Pmarg (edgeImg Z))
      · simp only [hz, ↓reduceIte]
        -- P_UZ(u, z) ≤ 2^{D(Ht)} * Q_UZ(u, z) ≤ 2^{D(Ht)} / |T_{U, Z}|
        have h1 : (P_UZ Z).pmf (u, z) ≤ (2 : ℝ) ^ (penaltyD G Ht) *
            (Q.map (fun x => (proj {0} x, proj (edgeImg Z) x))).pmf (u, z) := by
          simp only [P_UZ, ProbDist.map, Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs
          · exact hP_le_Q x
          · simp
        -- Show Q_UZ(u, z) ≤ 1 / |T_{{0} ∪ edgeImg Z}|
        let eUZ : ((i : ({0} ∪ edgeImg Z : Finset (Fin m))) → Fin k) ≃
            (((i : ({0} : Finset (Fin m))) → Fin k) × ((i : edgeImg Z) → Fin k)) :=
          { toFun := fun v => (fun i => v ⟨i.1, Finset.mem_union_left _ i.2⟩,
                               fun i => v ⟨i.1, Finset.mem_union_right _ i.2⟩)
            invFun := fun p ⟨i, hi⟩ =>
              if h0 : i = 0 then p.1 ⟨i, by simp [h0]⟩
              else p.2 ⟨i, by
                rcases Finset.mem_union.mp hi with h1 | h2
                · exact absurd (Finset.mem_singleton.mp h1) h0
                · exact h2⟩
            left_inv := fun v => by
              funext ⟨i, hi⟩
              by_cases h0 : i = 0
              · subst h0; simp
              · simp [h0]
            right_inv := fun ⟨v1, v2⟩ => by
              ext ⟨i, hi⟩
              · have : i = 0 := Finset.mem_singleton.mp hi; subst this; simp
              · have hne : i ≠ 0 := by
                  rcases Finset.mem_image.mp hi with ⟨e, _, rfl⟩; exact Fin.succ_ne_zero e
                simp [hne] }
        let uz : Fin t → ((i : ({0} ∪ edgeImg Z : Finset (Fin m))) → Fin k) :=
          fun j => eUZ.symm (u j, z j)
        have hQ_eq : (Q.map (fun x => (proj {0} x, proj (edgeImg Z) x))).pmf (u, z) =
            (Q.map (proj ({0} ∪ edgeImg Z))).pmf uz := by
          simp only [ProbDist.map]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hiff : ((proj {0} x, proj (edgeImg Z) x) = (u, z)) ↔ (proj ({0} ∪ edgeImg Z) x = uz) := by
            constructor
            · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
              funext j; apply eUZ.injective
              simp only [uz, Equiv.apply_symm_apply]
              exact Prod.ext (congr_fun h1 j) (congr_fun h2 j)
            · intro h
              refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
              · have h1 := congr_arg (fun v => (eUZ v).1) (congr_fun h j)
                simp only [uz, Equiv.apply_symm_apply] at h1
                exact h1
              · have h2 := congr_arg (fun v => (eUZ v).2) (congr_fun h j)
                simp only [uz, Equiv.apply_symm_apply] at h2
                exact h2
          by_cases hc : proj ({0} ∪ edgeImg Z) x = uz
          · rw [if_pos (hiff.mpr hc), if_pos hc]
          · rw [if_neg (mt hiff.mp hc), if_neg hc]
        rw [hQ_eq, hQUZ] at h1
        have hQ_le : (uniformOnFinset (typeClass ht_pos (Pmarg ({0} ∪ edgeImg Z))) hUZ_ne).pmf uz ≤
            (1 : ℝ) / ((typeClass ht_pos (Pmarg ({0} ∪ edgeImg Z))).card : ℝ) := by
          simp only [uniformOnFinset]; split_ifs; exact le_rfl; positivity
        have hcard_rpow : ((typeClass ht_pos (Pmarg ({0} ∪ edgeImg Z))).card : ℝ) =
            (2 : ℝ) ^ (Ht ({0} ∪ edgeImg Z)) := by
          have hH : Ht ({0} ∪ edgeImg Z) = log2 ((typeClass ht_pos (Pmarg ({0} ∪ edgeImg Z))).card : ℝ) := by
            unfold Ht; rw [hQUZ, shannonEntropy_uniformOnFinset]
          rw [hH]; unfold log2
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
          have hpos : (0 : ℝ) < ((typeClass ht_pos (Pmarg ({0} ∪ edgeImg Z))).card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr hUZ_ne)
          have hsimp : Real.log 2 * (Real.log ((typeClass ht_pos (Pmarg ({0} ∪ edgeImg Z))).card : ℝ) / Real.log 2) =
              Real.log ((typeClass ht_pos (Pmarg ({0} ∪ edgeImg Z))).card : ℝ) := by field_simp
          rw [hsimp, Real.exp_log hpos]
        calc (P_UZ Z).pmf (u, z)
            ≤ (2 : ℝ) ^ (penaltyD G Ht) * ((1 : ℝ) / ((typeClass ht_pos (Pmarg ({0} ∪ edgeImg Z))).card : ℝ)) :=
              le_trans h1 (mul_le_mul_of_nonneg_left hQ_le (by positivity))
          _ = (2 : ℝ) ^ (penaltyD G Ht) / (2 : ℝ) ^ (Ht ({0} ∪ edgeImg Z)) := by rw [hcard_rpow, mul_one_div]
          _ = (2 : ℝ) ^ (penaltyD G Ht - Ht ({0} ∪ edgeImg Z)) :=
              (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _).symm
      · simp only [hz, ↓reduceIte]
        have hzero : (P_UZ Z).pmf (u, z) = 0 := by
          simp only [P_UZ, ProbDist.map, P, uniformOnFinset]
          refine Finset.sum_eq_zero fun x _ => ?_
          split_ifs with h1 h2
          · exfalso
            have hz_eq : proj (edgeImg Z) x = z := congr_arg Prod.snd h1
            exact hz (hz_eq ▸ hproj_in_T (edgeImg Z) x (hSStar_sub h2))
          · rfl
          · rfl
        rw [hzero]
    have hZ_rpow : ((typeClass ht_pos (Pmarg (edgeImg Z))).card : ℝ) = (2 : ℝ) ^ (Ht (edgeImg Z)) := by
      have hH : Ht (edgeImg Z) = log2 ((typeClass ht_pos (Pmarg (edgeImg Z))).card : ℝ) := by
        unfold Ht; rw [hQZ, shannonEntropy_uniformOnFinset]
      rw [hH]; unfold log2
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have hpos : (0 : ℝ) < ((typeClass ht_pos (Pmarg (edgeImg Z))).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hZ_ne)
      have hsimp : Real.log 2 * (Real.log ((typeClass ht_pos (Pmarg (edgeImg Z))).card : ℝ) / Real.log 2) =
          Real.log ((typeClass ht_pos (Pmarg (edgeImg Z))).card : ℝ) := by field_simp
      rw [hsimp, Real.exp_log hpos]
    calc ∑ z : ZType Z, Finset.univ.sup' Finset.univ_nonempty (fun u : UType => (P_UZ Z).pmf (u, z))
        ≤ ∑ z : ZType Z, if z ∈ typeClass ht_pos (Pmarg (edgeImg Z))
            then (2 : ℝ) ^ (penaltyD G Ht - Ht ({0} ∪ edgeImg Z)) else 0 :=
          Finset.sum_le_sum fun z _ => Finset.sup'_le _ _ fun u _ => hPUZ_le u z
      _ = ((typeClass ht_pos (Pmarg (edgeImg Z))).card : ℝ) * (2 : ℝ) ^ (penaltyD G Ht - Ht ({0} ∪ edgeImg Z)) := by
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (fun z => z ∈ typeClass ht_pos (Pmarg (edgeImg Z))) =
              typeClass ht_pos (Pmarg (edgeImg Z)) := by ext z; simp
          rw [hf, Finset.sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ (Ht (edgeImg Z)) * (2 : ℝ) ^ (penaltyD G Ht - Ht ({0} ∪ edgeImg Z)) := by rw [hZ_rpow]
      _ = (2 : ℝ) ^ (penaltyD G Ht - condSetFn Ht {0} (edgeImg Z)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; unfold condSetFn; ring
  -- Step 7: Random binning into 2K bins (Lemma 2 Part 2) and existence of good deterministic φ
  set K : ℕ := 2 ^ Nat.ceil ((n : ℝ) * R)
  have hK_pos : 0 < K := Nat.pow_pos (by omega)
  set M_bin : ℕ := 2 * K
  have hM_pos : 0 < M_bin := by omega
  set ε_n : ℝ := ((G.wiretaps.card : ℝ) * Real.sqrt 2) * (2 : ℝ) ^ (-γ₀ * (n : ℝ))
  have hε_n_le : ε_n ≤ 1 / 32 := hε_small
  -- Bound exponent: ⌈nR⌉ + D(Ht) - condSetFn Ht {0} (edgeImg Z) ≤ -(η / 4) * t ≤ -2 γ₀ n
  have hexp_bound : ∀ Z ∈ G.wiretaps,
      (Nat.ceil ((n : ℝ) * R) : ℝ) + penaltyD G Ht - condSetFn Ht {0} (edgeImg Z) ≤ -2 * γ₀ * (n : ℝ) := by
    intro Z hZ
    -- Relate Ht to t * h' via Lemma 2 Part 1
    have hHt_diff : ∀ A B : Finset (Fin m),
        |condSetFn Ht A B - (t : ℝ) * condSetFn h' A B| ≤ ((k ^ m : ℕ) : ℝ) * log2 ((t : ℝ) + 1) := by
      intro A B
      obtain ⟨_, _, hlo1, hhi1⟩ := hA_info (A ∪ B)
      obtain ⟨_, _, hlo2, hhi2⟩ := hA_info B
      have hc1 : (Fintype.card ((i : (A ∪ B : Finset (Fin m))) → Fin k) : ℝ) ≤ ((k ^ m : ℕ) : ℝ) := by
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        exact_mod_cast Nat.pow_le_pow_right hk_pos (le_trans (Finset.card_le_univ _) (by simp))
      have hc2 : (Fintype.card ((i : B) → Fin k) : ℝ) ≤ ((k ^ m : ℕ) : ℝ) := by
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        exact_mod_cast Nat.pow_le_pow_right hk_pos (le_trans (Finset.card_le_univ _) (by simp))
      have hlog_nn : 0 ≤ log2 ((t : ℝ) + 1) := by
        unfold log2; exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])) (Real.log_pos one_lt_two).le
      have hm1 := mul_le_mul_of_nonneg_right hc1 hlog_nn
      have hm2 := mul_le_mul_of_nonneg_right hc2 hlog_nn
      unfold condSetFn
      rw [abs_le]
      constructor <;> linarith
    have hD_Ht : penaltyD G Ht - (t : ℝ) * penaltyD G h' ≤
        ((G.numE : ℝ) + (G.sinks.card : ℝ)) * ((k ^ m : ℕ) : ℝ) * log2 ((t : ℝ) + 1) := by
      unfold penaltyD
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      have h1 : ∑ e ∈ nonSrc, (condSetFn Ht {e.succ} (edgeImg (G.inEdges (G.tail e))) -
          (t : ℝ) * condSetFn h' {e.succ} (edgeImg (G.inEdges (G.tail e)))) ≤
          (G.numE : ℝ) * (((k ^ m : ℕ) : ℝ) * log2 ((t : ℝ) + 1)) := by
        calc _ ≤ ∑ _e ∈ nonSrc, (((k ^ m : ℕ) : ℝ) * log2 ((t : ℝ) + 1)) :=
              Finset.sum_le_sum fun e _ => (abs_le.mp (hHt_diff _ _)).2
          _ = (nonSrc.card : ℝ) * (((k ^ m : ℕ) : ℝ) * log2 ((t : ℝ) + 1)) := by simp
          _ ≤ (G.numE : ℝ) * (((k ^ m : ℕ) : ℝ) * log2 ((t : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by
                have : 0 ≤ log2 ((t : ℝ) + 1) := by
                  unfold log2; exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])) (Real.log_pos one_lt_two).le
                positivity)
              have : nonSrc.card ≤ G.numE := by
                calc nonSrc.card ≤ (Finset.univ : Finset (Fin G.numE)).card := Finset.card_filter_le _ _
                  _ = G.numE := by simp
              exact_mod_cast this
      have h2 : ∑ s ∈ G.sinks, (condSetFn Ht {0} (edgeImg (G.inEdges s)) -
          (t : ℝ) * condSetFn h' {0} (edgeImg (G.inEdges s))) ≤
          (G.sinks.card : ℝ) * (((k ^ m : ℕ) : ℝ) * log2 ((t : ℝ) + 1)) := by
        calc _ ≤ ∑ _s ∈ G.sinks, (((k ^ m : ℕ) : ℝ) * log2 ((t : ℝ) + 1)) :=
              Finset.sum_le_sum fun s _ => (abs_le.mp (hHt_diff _ _)).2
          _ = (G.sinks.card : ℝ) * (((k ^ m : ℕ) : ℝ) * log2 ((t : ℝ) + 1)) := by simp
      rw [Finset.sum_sub_distrib] at h1 h2
      linarith
    have hZ_Ht : (t : ℝ) * condSetFn h' {0} (edgeImg Z) - condSetFn Ht {0} (edgeImg Z) ≤
        ((k ^ m : ℕ) : ℝ) * log2 ((t : ℝ) + 1) := by
      linarith [(abs_le.mp (hHt_diff {0} (edgeImg Z))).1]
    have hZ_min : penalizedNum G h' ≤ condSetFn h' {0} (edgeImg Z) - penaltyD G h' := by
      unfold penalizedNum
      linarith [Finset.inf'_le (f := fun Z' => condSetFn h' {0} (edgeImg Z')) hZ]
    have hn_le_t : (n : ℝ) ≤ (t : ℝ) * (Δ + ε) + (D₀ : ℝ) * (Δ + ε) := by
      have hfl := Nat.lt_floor_add_one ((n : ℝ) / ((D₀ : ℝ) * (Δ + ε)))
      have hD0 : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀_pos
      have hmul := mul_le_mul_of_nonneg_right hfl.le (mul_pos hD0 (by positivity : 0 < Δ + ε)).le
      have hsimp : (n : ℝ) / ((D₀ : ℝ) * (Δ + ε)) * ((D₀ : ℝ) * (Δ + ε)) = (n : ℝ) := by field_simp
      push_cast [t]; linarith
    have hceil_le : (Nat.ceil ((n : ℝ) * R) : ℝ) ≤ (n : ℝ) * R + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hlog_t_le : log2 ((t : ℝ) + 1) ≤ log2 ((n : ℝ) + 1) := by
      unfold log2
      refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
      have htn : (t : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ht_le_n_nat
      exact Real.log_le_log (by positivity) (by linarith)
    have hC_le : C_type * log2 ((t : ℝ) + 1) ≤ C_type * log2 ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlog_t_le hC_type_nn
    have hcomb1 : (Nat.ceil ((n : ℝ) * R) : ℝ) + penaltyD G Ht - condSetFn Ht {0} (edgeImg Z) ≤
        (t : ℝ) * ((Δ + ε) * R - (Δ * R + 3 * η / 4)) + (1 + (D₀ : ℝ) * (Δ + ε) * R + C_type * log2 ((n : ℝ) + 1)) := by
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have hdiff : penaltyD G h' - condSetFn h' {0} (edgeImg Z) ≤ -(Δ * R + 3 * η / 4) := by
        linarith [h'_slack, hZ_min]
      have h1 : (t : ℝ) * (penaltyD G h' - condSetFn h' {0} (edgeImg Z)) ≤ -(t : ℝ) * (Δ * R + 3 * η / 4) := by
        linarith [mul_le_mul_of_nonneg_left hdiff ht_nn]
      have h2 : (n : ℝ) * R ≤ (t : ℝ) * ((Δ + ε) * R) + (D₀ : ℝ) * (Δ + ε) * R := by
        linarith [mul_le_mul_of_nonneg_right hn_le_t hR0.le]
      have hsum_Ht : penaltyD G Ht - condSetFn Ht {0} (edgeImg Z) ≤
          (t : ℝ) * (penaltyD G h' - condSetFn h' {0} (edgeImg Z)) + C_type * log2 ((t : ℝ) + 1) := by
        unfold C_type; push_cast at hD_Ht hZ_Ht ⊢; linarith [hD_Ht, hZ_Ht]
      linarith [hceil_le, h1, h2, hC_le, hsum_Ht]
    have hcomb2 : (t : ℝ) * ((Δ + ε) * R - (Δ * R + 3 * η / 4)) ≤ -(5 * η / 8) * (t : ℝ) := by
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have hεR' : (Δ + ε) * R - (Δ * R + 3 * η / 4) ≤ -(5 * η / 8) := by linarith [hεR]
      linarith [mul_le_mul_of_nonneg_left hεR' ht_nn]
    have hcomb3 : -(η / 2) * (t : ℝ) ≤ -2 * γ₀ * (n : ℝ) := by
      have hDe : Δ + ε ≠ 0 := (add_pos hΔ_pos hε_pos).ne'
      have : -2 * γ₀ * (n : ℝ) = -(η / 2) * ((n : ℝ) / (2 * (Δ + ε))) := by unfold γ₀; field_simp; ring
      rw [this]
      linarith [mul_le_mul_of_nonneg_left ht_ge (by linarith : (0 : ℝ) ≤ η / 2)]
    linarith [hslack_n]
  -- Existence of deterministic φ : UType → Fin M_bin with summed L1 error ≤ ε_n
  have hex_phi : ∃ φ : UType → Fin M_bin,
      ∑ Z ∈ G.wiretaps, ∑ b : Fin M_bin, ∑ z : ZType Z,
        |(∑ u : UType, if φ u = b then (P_UZ Z).pmf (u, z) else 0) - (P_UZ Z).snd.pmf z / (M_bin : ℝ)| ≤ ε_n := by
    let errOf (φ : UType → Fin M_bin) : ℝ :=
      ∑ Z ∈ G.wiretaps, ∑ b : Fin M_bin, ∑ z : ZType Z,
        |(∑ u : UType, if φ u = b then (P_UZ Z).pmf (u, z) else 0) - (P_UZ Z).snd.pmf z / (M_bin : ℝ)|
    have havg : ((Fintype.card (UType → Fin M_bin) : ℝ)⁻¹) * ∑ φ : UType → Fin M_bin, errOf φ ≤ ε_n := by
      have hswap : ((Fintype.card (UType → Fin M_bin) : ℝ)⁻¹) * ∑ φ : UType → Fin M_bin, errOf φ =
          ∑ Z ∈ G.wiretaps, ((Fintype.card (UType → Fin M_bin) : ℝ)⁻¹) * ∑ φ : UType → Fin M_bin,
            ∑ b : Fin M_bin, ∑ z : ZType Z,
              |(∑ u : UType, if φ u = b then (P_UZ Z).pmf (u, z) else 0) - (P_UZ Z).snd.pmf z / (M_bin : ℝ)| := by
        unfold errOf; rw [Finset.sum_comm, Finset.mul_sum]
      rw [hswap]
      calc ∑ Z ∈ G.wiretaps, _
          ≤ ∑ Z ∈ G.wiretaps, Real.sqrt ((M_bin : ℝ) * (2 : ℝ) ^ (penaltyD G Ht - condSetFn Ht {0} (edgeImg Z))) := by
            refine Finset.sum_le_sum fun Z hZ => ?_
            exact le_trans (lemma2_random_binning (P_UZ Z) hM_pos)
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hfiber_max_bound Z hZ) (Nat.cast_nonneg _)))
        _ ≤ ∑ _Z ∈ G.wiretaps, (Real.sqrt 2 * (2 : ℝ) ^ (-γ₀ * (n : ℝ))) := by
            refine Finset.sum_le_sum fun Z hZ => ?_
            have hM_rpow : (M_bin : ℝ) = 2 * (2 : ℝ) ^ (Nat.ceil ((n : ℝ) * R) : ℝ) := by
              simp only [M_bin, K, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Real.rpow_natCast]
            rw [hM_rpow, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            have hle_exp : (2 : ℝ) ^ ((Nat.ceil ((n : ℝ) * R) : ℝ) + (penaltyD G Ht - condSetFn Ht {0} (edgeImg Z))) ≤
                (2 : ℝ) ^ (-2 * γ₀ * (n : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hexp_bound Z hZ])
            calc Real.sqrt (2 * (2 : ℝ) ^ ((Nat.ceil ((n : ℝ) * R) : ℝ) + (penaltyD G Ht - condSetFn Ht {0} (edgeImg Z))))
                ≤ Real.sqrt (2 * (2 : ℝ) ^ (-2 * γ₀ * (n : ℝ))) :=
                  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle_exp (by norm_num))
              _ = Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ (-2 * γ₀ * (n : ℝ))) := Real.sqrt_mul (by norm_num) _
              _ = Real.sqrt 2 * (2 : ℝ) ^ (-γ₀ * (n : ℝ)) := by
                  congr 1
                  have hsq : (2 : ℝ) ^ (-2 * γ₀ * (n : ℝ)) = ((2 : ℝ) ^ (-γ₀ * (n : ℝ))) ^ 2 := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                    congr 1; push_cast; ring
                  rw [hsq, Real.sqrt_sq (Real.rpow_nonneg (by norm_num) _)]
        _ = ε_n := by simp [ε_n, mul_assoc]
    obtain ⟨φ, _, hφ_min⟩ := Finset.exists_min_image (Finset.univ : Finset (UType → Fin M_bin)) errOf Finset.univ_nonempty
    refine ⟨φ, ?_⟩
    have hFpos : (0 : ℝ) < (Fintype.card (UType → Fin M_bin) : ℝ) := by
      simp only [Fintype.card_fun, Fintype.card_fin]; positivity
    have hsum_ge : (Fintype.card (UType → Fin M_bin) : ℝ) * errOf φ ≤ ∑ φ' : UType → Fin M_bin, errOf φ' := by
      calc (Fintype.card (UType → Fin M_bin) : ℝ) * errOf φ
          = ∑ _φ' : UType → Fin M_bin, errOf φ := by simp
        _ ≤ ∑ φ' : UType → Fin M_bin, errOf φ' := Finset.sum_le_sum fun φ' _ => hφ_min φ' (Finset.mem_univ φ')
    have hle : errOf φ ≤ ((Fintype.card (UType → Fin M_bin) : ℝ)⁻¹) * ∑ φ' : UType → Fin M_bin, errOf φ' := by
      rw [inv_mul_eq_div, le_div_iff₀ hFpos, mul_comm]; exact hsum_ge
    exact le_trans hle havg
  obtain ⟨φ, hφ_err⟩ := hex_phi
  -- Step 8: Markov pruning to K good bins B ⊆ Fin (2K)
  let rowErr (b : Fin M_bin) : ℝ :=
    ∑ Z ∈ G.wiretaps, ∑ z : ZType Z,
      |(∑ u : UType, if φ u = b then (P_UZ Z).pmf (u, z) else 0) - (P_UZ Z).snd.pmf z / (M_bin : ℝ)|
  have hsum_rowErr : ∑ b : Fin M_bin, rowErr b ≤ ε_n := by
    unfold rowErr
    rw [Finset.sum_comm]
    exact hφ_err
  let goodBins : Finset (Fin M_bin) := Finset.univ.filter (fun b => rowErr b ≤ ε_n / (K : ℝ))
  have hgood_card : K ≤ goodBins.card := by
    by_contra hlt
    push_neg at hlt
    have hbad_ge : K + 1 ≤ (Finset.univ.filter (fun b : Fin M_bin => ¬ rowErr b ≤ ε_n / (K : ℝ))).card := by
      have htot : goodBins.card + (Finset.univ.filter (fun b : Fin M_bin => ¬ rowErr b ≤ ε_n / (K : ℝ))).card = 2 * K := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M_bin)))
          (p := fun b => rowErr b ≤ ε_n / (K : ℝ))
        simp only [Finset.card_univ, Fintype.card_fin, M_bin] at h1
        convert h1 using 2
      omega
    have hbad_sum : ε_n < ∑ b ∈ Finset.univ.filter (fun b : Fin M_bin => ¬ rowErr b ≤ ε_n / (K : ℝ)), rowErr b := by
      have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      have hε_nn : 0 ≤ ε_n := by positivity
      have hgt : ∀ b ∈ Finset.univ.filter (fun b : Fin M_bin => ¬ rowErr b ≤ ε_n / (K : ℝ)),
          ε_n / (K : ℝ) < rowErr b := fun b hb => not_le.mp (Finset.mem_filter.mp hb).2
      have hbad_ne : (Finset.univ.filter (fun b : Fin M_bin => ¬ rowErr b ≤ ε_n / (K : ℝ))).Nonempty :=
        Finset.card_pos.mp (by omega)
      have hlt_s := Finset.sum_lt_sum_of_nonempty hbad_ne hgt
      simp only [Finset.sum_const, nsmul_eq_mul] at hlt_s
      have hgeR : (K : ℝ) ≤ ((Finset.univ.filter (fun b : Fin M_bin => ¬ rowErr b ≤ ε_n / (K : ℝ))).card : ℝ) := by
        exact_mod_cast (by omega : K ≤ _)
      have hKmul : ε_n = (K : ℝ) * (ε_n / (K : ℝ)) := by field_simp [hKposR.ne']
      have h1 : (K : ℝ) * (ε_n / (K : ℝ)) ≤ _ * (ε_n / (K : ℝ)) :=
        mul_le_mul_of_nonneg_right hgeR (div_nonneg hε_nn hKposR.le)
      linarith
    have hsub_le : ∑ b ∈ Finset.univ.filter (fun b : Fin M_bin => ¬ rowErr b ≤ ε_n / (K : ℝ)), rowErr b ≤
        ∑ b : Fin M_bin, rowErr b :=
      Finset.sum_le_univ_sum_of_nonneg fun b => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  obtain ⟨Bset, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hgood_card
  let binOf : Fin K ≃ Bset := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB_card])).symm
  -- Mass p_b of each bin b ∈ Bset satisfies p_b ≥ 1 / (4 K) > 0
  let binMass (b : Fin M_bin) : ℝ :=
    ∑ x ∈ SStar, if φ (proj {0} x) = b then P.pmf x else 0
  have hbinMass_ge : ∀ b ∈ Bset, (1 : ℝ) / (4 * (K : ℝ)) ≤ binMass b := by
    intro b hb
    have hgood_b : rowErr b ≤ ε_n / (K : ℝ) := (Finset.mem_filter.mp (hB_sub hb)).2
    have hterm_empty : ∑ z : ZType ∅,
        |(∑ u : UType, if φ u = b then (P_UZ ∅).pmf (u, z) else 0) - (P_UZ ∅).snd.pmf z / (M_bin : ℝ)| ≤ rowErr b := by
      unfold rowErr
      exact Finset.single_le_sum (f := fun Z => ∑ z : ZType Z,
        |(∑ u : UType, if φ u = b then (P_UZ Z).pmf (u, z) else 0) - (P_UZ Z).snd.pmf z / (M_bin : ℝ)|)
        (fun Z _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hEmpty
    -- ZType ∅ has a unique element z₀ with (P_UZ ∅).snd.pmf z₀ = 1 and ∑_u [φ u = b] (P_UZ ∅).pmf (u, z₀) = binMass b
    haveI : Unique (ZType ∅) :=
      ⟨⟨fun _ i => absurd i.2 (by simp [edgeImg])⟩, fun f => funext fun _ => funext fun i => absurd i.2 (by simp [edgeImg])⟩
    rw [Fintype.sum_unique] at hterm_empty
    have hsnd1 : (P_UZ ∅).snd.pmf default = 1 := by
      have := (P_UZ ∅).snd.sum_one; rwa [Fintype.sum_unique] at this
    have hbm_eq : (∑ u : UType, if φ u = b then (P_UZ ∅).pmf (u, default) else 0) = binMass b := by
      simp only [P_UZ, ProbDist.map, binMass]
      trans (∑ u : UType, ∑ x, if φ u = b ∧ proj {0} x = u then P.pmf x else 0)
      · refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : φ u = b
        · rw [if_pos hu]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hdef : proj (edgeImg ∅) x = default := Subsingleton.elim _ _
          by_cases hx : proj {0} x = u <;> simp [hu, hx, hdef]
        · rw [if_neg hu]; symm; exact Finset.sum_eq_zero fun x _ => by simp [hu]
      rw [Finset.sum_comm]
      have h2 : ∀ x : Fin t → (Fin m → Fin k),
          (∑ u : UType, if φ u = b ∧ proj {0} x = u then P.pmf x else 0) =
          if φ (proj {0} x) = b then P.pmf x else 0 := by
        intro x
        rw [Finset.sum_eq_single (proj {0} x)]
        · simp
        · intro u _ hu; simp [Ne.symm hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h2]
      symm
      refine Finset.sum_subset (Finset.subset_univ SStar) fun x _ hx => ?_
      simp [P, uniformOnFinset, hx]
    rw [hsnd1, hbm_eq] at hterm_empty
    have habs := (abs_le.mp (le_trans hterm_empty hgood_b)).1
    have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hM_eq : (M_bin : ℝ) = 2 * (K : ℝ) := by simp [M_bin]
    rw [hM_eq] at habs
    have hε_4 : ε_n ≤ 1 / 4 := by linarith
    have : 1 / (2 * (K : ℝ)) - ε_n / (K : ℝ) ≥ 1 / (4 * (K : ℝ)) := by
      have : 1 / (2 * (K : ℝ)) - 1 / (4 * (K : ℝ)) = 1 / (4 * (K : ℝ)) := by field_simp; ring
      have hdiv4 : (1 / 4 : ℝ) / (K : ℝ) = 1 / (4 * (K : ℝ)) := by ring
      have hle : ε_n / (K : ℝ) ≤ (1 / 4) / (K : ℝ) := div_le_div_of_nonneg_right hε_4 hKposR.le
      linarith
    linarith
  -- Step 9: Build conditional distributions P_b = P(· | φ(U^t) = binOf m) on SStar
  let SStarBin (mIdx : Fin K) : Finset (Fin t → (Fin m → Fin k)) :=
    SStar.filter (fun x => φ (proj {0} x) = (binOf mIdx).1)
  have hSStarBin_ne : ∀ mIdx : Fin K, (SStarBin mIdx).Nonempty := by
    intro mIdx
    by_contra hemp
    have h0 : binMass (binOf mIdx).1 = 0 := by
      unfold binMass
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : φ (proj {0} x) ≠ (binOf mIdx).1 := fun h =>
        hemp ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩
      simp [hne]
    have hge := hbinMass_ge (binOf mIdx).1 (binOf mIdx).2
    have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have : (0 : ℝ) < 1 / (4 * (K : ℝ)) := by positivity
    linarith
  -- Uniform distribution on SStarBin mIdx equals P(· | φ(U^t) = binOf mIdx) since P is uniform on SStar!
  let condLaw (mIdx : Fin K) : ProbDist (Fin t → (Fin m → Fin k)) :=
    uniformOnFinset (SStarBin mIdx) (hSStarBin_ne mIdx)
  -- Product randomness Θ = ∀ mIdx : Fin K, { x // x ∈ SStarBin mIdx } (encoded as Fin numRand)
  let RandType := ∀ mIdx : Fin K, { x // x ∈ SStarBin mIdx }
  let numRand : ℕ := Fintype.card RandType
  have hnumRand_pos : 0 < numRand := by
    haveI : Nonempty RandType := ⟨fun mIdx => ⟨(hSStarBin_ne mIdx).choose, (hSStarBin_ne mIdx).choose_spec⟩⟩
    exact Fintype.card_pos
  let eRand : Fin numRand ≃ RandType := (Fintype.equivFin RandType).symm
  let randDist : ProbDist (Fin numRand) :=
    { pmf := fun r => ∏ mIdx : Fin K, (condLaw mIdx).pmf (eRand r mIdx).1
      nonneg := fun r => Finset.prod_nonneg fun mIdx _ => (condLaw mIdx).nonneg _
      sum_one := by
        rw [← Equiv.sum_comp eRand.symm]
        simp only [Equiv.apply_symm_apply]
        rw [← Fintype.prod_sum (fun mIdx (x : { x // x ∈ SStarBin mIdx }) => (condLaw mIdx).pmf x.1)]
        refine Finset.prod_eq_one fun mIdx _ => ?_
        have h1 : ∑ x : { x // x ∈ SStarBin mIdx }, (condLaw mIdx).pmf x.1 =
            ∑ x ∈ SStarBin mIdx, (condLaw mIdx).pmf x := Finset.sum_coe_sort _ _
        rw [h1]
        have hsub : ∑ x ∈ SStarBin mIdx, (condLaw mIdx).pmf x = ∑ x, (condLaw mIdx).pmf x :=
          Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [condLaw, uniformOnFinset, hx]
        rw [hsub, (condLaw mIdx).sum_one] }
  -- Deterministic relay and sink decoder functions lifted through embedEdge
  -- For each non-source edge e, given incoming binary strings y_in, if there exists x ∈ SStar matching y_in,
  -- output embedEdge e (proj {e.succ} x); otherwise output all-false!
  let relayFn (e : Fin G.numE) (_ : G.tail e ≠ G.source)
      (yIn : (e' : Fin G.numE) → G.head e' = G.tail e → (Fin n → Bool)) : Fin n → Bool :=
    if h : ∃ (x : Fin t → (Fin m → Fin k)) (hx : x ∈ SStar), ∀ (e' : Fin G.numE) (he' : G.head e' = G.tail e),
        embedEdge e' ⟨proj {e'.succ} x, hproj_in_T _ x (hSStar_sub hx)⟩ = yIn e' he' then
      let x := Classical.choose h
      have hx : x ∈ SStar := (Classical.choose_spec h).1
      embedEdge e ⟨proj {e.succ} x, hproj_in_T _ x (hSStar_sub hx)⟩
    else fun _ => false
  let decFn (s : Fin G.numV) (_ : s ∈ G.sinks)
      (yIn : (e' : Fin G.numE) → G.head e' = s → (Fin n → Bool)) : Fin K :=
    if h : ∃ (x : Fin t → (Fin m → Fin k)) (hx : x ∈ SStar), ∀ (e' : Fin G.numE) (he' : G.head e' = s),
        embedEdge e' ⟨proj {e'.succ} x, hproj_in_T _ x (hSStar_sub hx)⟩ = yIn e' he' then
      let x := Classical.choose h
      if hb : φ (proj {0} x) ∈ Bset then binOf.symm ⟨φ (proj {0} x), hb⟩ else ⟨0, hK_pos⟩
    else ⟨0, hK_pos⟩
  let code : WiretapCode G n K :=
    { K_pos := hK_pos
      numRand := numRand
      numRand_pos := hnumRand_pos
      randDist := randDist
      sourceEnc := fun mIdx r e _ =>
        let x := (eRand r mIdx).1
        have hx : x ∈ SStar := (Finset.mem_filter.mp (eRand r mIdx).2).1
        embedEdge e ⟨proj {e.succ} x, hproj_in_T _ x (hSStar_sub hx)⟩
      relay := relayFn
      dec := decFn }
  -- Prove by topological induction that code.evalEdge mIdx r e = embedEdge e (proj {e.succ} (eRand r mIdx).1)!
  have heval_eq : ∀ (mIdx : Fin K) (r : Fin numRand) (e : Fin G.numE),
      code.evalEdge mIdx r e =
        embedEdge e ⟨proj {e.succ} (eRand r mIdx).1,
          hproj_in_T _ (eRand r mIdx).1 (hSStar_sub (Finset.mem_filter.mp (eRand r mIdx).2).1)⟩ := by
    intro mIdx r e
    induction hord : G.topoOrd (G.tail e) using Nat.strong_induction_on generalizing e with
    | ind d ih =>
      by_cases hs : G.tail e = G.source
      · rw [WiretapCode.evalEdge_source code mIdx r e hs]
      · rw [WiretapCode.evalEdge_relay code mIdx r e hs]
        dsimp only [code, relayFn]
        have hx0 : (eRand r mIdx).1 ∈ SStar := (Finset.mem_filter.mp (eRand r mIdx).2).1
        have hex : ∃ (x : Fin t → (Fin m → Fin k)) (hx : x ∈ SStar), ∀ (e' : Fin G.numE) (he' : G.head e' = G.tail e),
            embedEdge e' ⟨proj {e'.succ} x, hproj_in_T _ x (hSStar_sub hx)⟩ = code.evalEdge mIdx r e' := by
          refine ⟨(eRand r mIdx).1, hx0, fun e' he' => ?_⟩
          exact (ih (G.topoOrd (G.tail e')) (by rw [← hord, ← he']; exact G.acyclic e') e' rfl).symm
        rw [dif_pos hex]
        set x' := Classical.choose hex
        have hx' : x' ∈ SStar := (Classical.choose_spec hex).1
        have hmatch := (Classical.choose_spec hex).2
        have hin_eq : proj (edgeImg (G.inEdges (G.tail e))) x' =
            proj (edgeImg (G.inEdges (G.tail e))) (eRand r mIdx).1 := by
          funext j ⟨i, hi⟩
          rcases Finset.mem_image.mp hi with ⟨e', he', rfl⟩
          have hhead : G.head e' = G.tail e := (Finset.mem_filter.mp he').2
          have hm := hmatch e' hhead
          have hev := ih (G.topoOrd (G.tail e')) (by rw [← hord, ← hhead]; exact G.acyclic e') e' rfl
          rw [hev] at hm
          have hinj := hembed_inj e' hm
          exact congr_fun (congr_fun (congr_arg Subtype.val hinj) j) ⟨e'.succ, Finset.mem_singleton_self _⟩
        have hproj_eq := hSStar_relay e hs x' (eRand r mIdx).1 hx' hx0 hin_eq
        congr 1; exact Subtype.ext hproj_eq
  refine ⟨code, ?_, ?_⟩
  · -- Zero decoding error at every sink!
    intro s hs
    unfold WiretapCode.sinkErrorProb
    refine Finset.sum_eq_zero fun ⟨mIdx, r⟩ _ => ?_
    have hdec : code.decodeAt s hs mIdx r = mIdx := by
      unfold WiretapCode.decodeAt
      dsimp only [code, decFn]
      have hx0 : (eRand r mIdx).1 ∈ SStar := (Finset.mem_filter.mp (eRand r mIdx).2).1
      have hφ0 : φ (proj {0} (eRand r mIdx).1) = (binOf mIdx).1 := (Finset.mem_filter.mp (eRand r mIdx).2).2
      have hex : ∃ (x : Fin t → (Fin m → Fin k)) (hx : x ∈ SStar), ∀ (e' : Fin G.numE) (he' : G.head e' = s),
          embedEdge e' ⟨proj {e'.succ} x, hproj_in_T _ x (hSStar_sub hx)⟩ = code.evalEdge mIdx r e' :=
        ⟨(eRand r mIdx).1, hx0, fun e' _ => (heval_eq mIdx r e').symm⟩
      rw [dif_pos hex]
      set x' := Classical.choose hex
      have hx' : x' ∈ SStar := (Classical.choose_spec hex).1
      have hmatch := (Classical.choose_spec hex).2
      have hin_eq : proj (edgeImg (G.inEdges s)) x' = proj (edgeImg (G.inEdges s)) (eRand r mIdx).1 := by
        funext j ⟨i, hi⟩
        rcases Finset.mem_image.mp hi with ⟨e', he', rfl⟩
        have hm := hmatch e' (Finset.mem_filter.mp he').2
        rw [heval_eq mIdx r e'] at hm
        exact congr_fun (congr_fun (congr_arg Subtype.val (hembed_inj e' hm)) j) ⟨e'.succ, Finset.mem_singleton_self _⟩
      have h0_eq := hSStar_sink s hs x' (eRand r mIdx).1 hx' hx0 hin_eq
      rw [h0_eq, hφ0]
      simp only [(binOf mIdx).2, ↓reduceDIte]
      exact binOf.symm_apply_apply mIdx
    simp [hdec]
  · -- Exponentially vanishing total wiretap leakage I(M; Y_Z) ≤ 2^{-γ n}
    intro Z hZ
    -- Marginal of eRand r mIdx under randDist is condLaw mIdx
    have hcond_law : ∀ (mIdx : Fin K) (z : ZType Z),
        ((condLaw mIdx).map (proj (edgeImg Z))).pmf z =
        (∑ u : UType, if φ u = (binOf mIdx).1 then (P_UZ Z).pmf (u, z) else 0) / binMass (binOf mIdx).1 := by
      intro mIdx z
      have hbm_pos : 0 < binMass (binOf mIdx).1 := by
        have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
        linarith [hbinMass_ge (binOf mIdx).1 (binOf mIdx).2, (by positivity : (0 : ℝ) < 1 / (4 * (K : ℝ)))]
      have hbm_eq : binMass (binOf mIdx).1 = ((SStarBin mIdx).card : ℝ) / (SStar.card : ℝ) := by
        unfold binMass
        have h1 : ∀ x ∈ SStar, (if φ (proj {0} x) = (binOf mIdx).1 then P.pmf x else 0) =
            if x ∈ SStarBin mIdx then (1 : ℝ) / (SStar.card : ℝ) else 0 := by
          intro x hx; simp [SStarBin, P, uniformOnFinset, hx]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
        have hf : SStar.filter (fun x => x ∈ SStarBin mIdx) = SStarBin mIdx := by
          ext x; simp [SStarBin]
        rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hnum_eq : (∑ u : UType, if φ u = (binOf mIdx).1 then (P_UZ Z).pmf (u, z) else 0) =
          (((SStarBin mIdx).filter (fun x => proj (edgeImg Z) x = z)).card : ℝ) / (SStar.card : ℝ) := by
        simp only [P_UZ, ProbDist.map]
        trans (∑ u : UType, ∑ x, if φ u = (binOf mIdx).1 ∧ proj {0} x = u ∧ proj (edgeImg Z) x = z then P.pmf x else 0)
        · refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : φ u = (binOf mIdx).1
          · rw [if_pos hu]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx1 : proj {0} x = u <;> by_cases hx2 : proj (edgeImg Z) x = z <;> simp [hu, hx1, hx2]
          · rw [if_neg hu]; symm; exact Finset.sum_eq_zero fun x _ => by simp [hu]
        rw [Finset.sum_comm]
        have h2 : ∀ x, (∑ u : UType, if φ u = (binOf mIdx).1 ∧ proj {0} x = u ∧ proj (edgeImg Z) x = z then P.pmf x else 0) =
            if φ (proj {0} x) = (binOf mIdx).1 ∧ proj (edgeImg Z) x = z then P.pmf x else 0 := by
          intro x
          rw [Finset.sum_eq_single (proj {0} x)]
          · simp
          · intro u _ hu; simp [Ne.symm hu]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h2]
        have h3 : ∀ x, (if φ (proj {0} x) = (binOf mIdx).1 ∧ proj (edgeImg Z) x = z then P.pmf x else 0) =
            if x ∈ (SStarBin mIdx).filter (fun x => proj (edgeImg Z) x = z) then (1 : ℝ) / (SStar.card : ℝ) else 0 := by
          intro x
          by_cases hx : x ∈ SStar <;> simp [SStarBin, P, uniformOnFinset, hx]
        simp_rw [h3, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun x => x ∈ (SStarBin mIdx).filter (fun x => proj (edgeImg Z) x = z)) =
            (SStarBin mIdx).filter (fun x => proj (edgeImg Z) x = z) := by ext x; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hnum_eq, hbm_eq]
      simp only [ProbDist.map, condLaw, uniformOnFinset]
      trans (∑ x, if x ∈ (SStarBin mIdx).filter (fun x => proj (edgeImg Z) x = z) then (1 : ℝ) / ((SStarBin mIdx).card : ℝ) else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h1 : x ∈ SStarBin mIdx <;> by_cases h2 : proj (edgeImg Z) x = z <;> simp [h1, h2]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun x => x ∈ (SStarBin mIdx).filter (fun x => proj (edgeImg Z) x = z)) =
          (SStarBin mIdx).filter (fun x => proj (edgeImg Z) x = z) := by ext x; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hSpos : (SStar.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hSStar_ne)
      rw [div_div_div_cancel_right₀ hSpos]
    -- Relate code.tapJointDist Z to the conditional laws P̃_{Y_Z | M=mIdx}
    -- The map z ↦ (fun e : Z => embedEdge e.1 ...) is injective on typeClass ht_pos (Pmarg (edgeImg Z))!
    -- Even simpler: compute code.tapJointDist Z directly as P_code with condTapDist mIdx = (condLaw mIdx).map (fun x (e : Z) => embedEdge e.1 ...)
    let condTap (mIdx : Fin K) : ProbDist ({ e : Fin G.numE // e ∈ Z } → (Fin n → Bool)) :=
      (condLaw mIdx).map (fun x (e : Z) =>
        if hx : x ∈ SStar then embedEdge e.1 ⟨proj {e.1.succ} x, hproj_in_T _ x (hSStar_sub hx)⟩
        else fun _ => false)
    have htap_eq : code.tapJointDist Z =
        { pmf := fun p => ((1 : ℝ) / (K : ℝ)) * (condTap p.1).pmf p.2
          nonneg := fun p => mul_nonneg (by positivity) ((condTap p.1).nonneg p.2)
          sum_one := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum]
            simp only [ProbDist.sum_one, mul_one,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK_pos).ne'
            field_simp } := by
      apply probDist_ext; intro ⟨mIdx, y⟩
      simp only [WiretapCode.tapJointDist, ProbDist.map, WiretapCode.inputDist, ProbDist.prod, ProbDist.uniform]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single mIdx]
      · simp only [Fintype.card_fin]
        have hfac : ∀ r : Fin numRand,
            (if (mIdx, fun e : Z => code.evalEdge mIdx r e.1) = (mIdx, y) then (1 : ℝ) / (K : ℝ) * code.randDist.pmf r else 0) =
            (1 : ℝ) / (K : ℝ) * (if (mIdx, fun e : Z => code.evalEdge mIdx r e.1) = (mIdx, y) then code.randDist.pmf r else 0) := by
          intro r; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun r _ => hfac r, ← Finset.mul_sum]
        congr 1
        -- Marginal of randDist on coordinate mIdx is condLaw mIdx
        change (∑ r : Fin numRand, if (mIdx, fun e : Z => code.evalEdge mIdx r e.1) = (mIdx, y)
          then ∏ j : Fin K, (condLaw j).pmf (eRand r j).1 else 0) = (condTap mIdx).pmf y
        rw [← Equiv.sum_comp eRand.symm]
        simp only [Equiv.apply_symm_apply]
        -- Factor out coordinate mIdx from the product sum over RandType
        let splitR : RandType ≃ { x // x ∈ SStarBin mIdx } × ((j : { j : Fin K // j ≠ mIdx }) → { x // x ∈ SStarBin j.1 }) :=
          { toFun := fun f => (f mIdx, fun j => f j.1)
            invFun := fun p j => if hj : j = mIdx then hj.symm ▸ p.1 else p.2 ⟨j, hj⟩
            left_inv := fun f => by
              funext j
              by_cases hj : j = mIdx
              · subst hj; simp
              · simp [hj]
            right_inv := fun ⟨x, g⟩ =>
              Prod.ext (by dsimp only; exact dif_pos rfl) (funext fun ⟨j, hj⟩ => by dsimp only; exact dif_neg hj) }
        rw [← Equiv.sum_comp splitR.symm, Fintype.sum_prod_type]
        have hinner : ∀ x : { x // x ∈ SStarBin mIdx },
            (∑ g : ((j : { j : Fin K // j ≠ mIdx }) → { x // x ∈ SStarBin j.1 }),
              if (mIdx, fun e : Z => code.evalEdge mIdx (eRand.symm (splitR.symm (x, g))) e.1) = (mIdx, y)
              then ∏ j : Fin K, (condLaw j).pmf (splitR.symm (x, g) j).1 else 0) =
            if (fun e : Z => embedEdge e.1 ⟨proj {e.1.succ} x.1,
                hproj_in_T _ x.1 (hSStar_sub (Finset.mem_filter.mp x.2).1)⟩) = y
            then (condLaw mIdx).pmf x.1 else 0 := by
          intro x
          have heval_x : ∀ g, (fun e : Z => code.evalEdge mIdx (eRand.symm (splitR.symm (x, g))) e.1) =
              (fun e : Z => embedEdge e.1 ⟨proj {e.1.succ} x.1,
                hproj_in_T _ x.1 (hSStar_sub (Finset.mem_filter.mp x.2).1)⟩) := by
            intro g; funext e
            rw [heval_eq]
            have h1 : eRand (eRand.symm (splitR.symm (x, g))) mIdx = x := by
              rw [Equiv.apply_symm_apply]; simp [splitR]
            simp [h1]
          simp_rw [heval_x, Prod.mk.injEq, true_and]
          by_cases hy : (fun e : Z => embedEdge e.1 ⟨proj {e.1.succ} x.1,
              hproj_in_T _ x.1 (hSStar_sub (Finset.mem_filter.mp x.2).1)⟩) = y
          · simp only [if_pos hy]
            have hprod_split : ∀ g, (∏ j : Fin K, (condLaw j).pmf (splitR.symm (x, g) j).1) =
                (condLaw mIdx).pmf x.1 * ∏ j : { j : Fin K // j ≠ mIdx }, (condLaw j.1).pmf (g j).1 := by
              intro g
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ mIdx)]
              congr 1
              · simp [splitR]
              · rw [← Finset.prod_coe_sort ((Finset.univ : Finset (Fin K)).erase mIdx)]
                refine Finset.prod_nbij' (fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩)
                  (fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩)
                  (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ => rfl) (fun _ _ => rfl) fun j _ => by
                    have hne := (Finset.mem_erase.mp j.2).1
                    simp [splitR, hne]
            simp_rw [hprod_split, ← Finset.mul_sum]
            rw [← Fintype.prod_sum (fun (j : { j : Fin K // j ≠ mIdx }) (v : { x // x ∈ SStarBin j.1 }) => (condLaw j.1).pmf v.1)]
            have hones : ∀ j : { j : Fin K // j ≠ mIdx }, ∑ v : { x // x ∈ SStarBin j.1 }, (condLaw j.1).pmf v.1 = 1 := by
              intro j
              rw [Finset.sum_coe_sort]
              have hsub : ∑ v ∈ SStarBin j.1, (condLaw j.1).pmf v = ∑ v, (condLaw j.1).pmf v :=
                Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by simp [condLaw, uniformOnFinset, hv]
              rw [hsub, (condLaw j.1).sum_one]
            simp_rw [hones]
            simp
          · simp only [if_neg hy, Finset.sum_const_zero]
        simp_rw [hinner]
        have hinner2 : ∀ x : { x // x ∈ SStarBin mIdx },
            (if (fun e : Z => embedEdge e.1 ⟨proj {e.1.succ} x.1,
                hproj_in_T _ x.1 (hSStar_sub (Finset.mem_filter.mp x.2).1)⟩) = y
              then (condLaw mIdx).pmf x.1 else 0) =
            (if (fun e : Z => if hx : x.1 ∈ SStar then embedEdge e.1 ⟨proj {e.1.succ} x.1, hproj_in_T _ x.1 (hSStar_sub hx)⟩ else fun _ => false) = y
              then (condLaw mIdx).pmf x.1 else 0) := by
          intro x
          have hxS : x.1 ∈ SStar := (Finset.mem_filter.mp x.2).1
          simp only [hxS, ↓reduceDIte]
        simp_rw [hinner2]
        rw [Finset.sum_coe_sort (SStarBin mIdx) (fun x =>
          if (fun e : Z => if hx : x ∈ SStar then embedEdge e.1 ⟨proj {e.1.succ} x, hproj_in_T _ x (hSStar_sub hx)⟩ else fun _ => false) = y
          then (condLaw mIdx).pmf x else 0)]
        simp only [condTap, ProbDist.map]
        rw [← Finset.sum_subset (Finset.subset_univ (SStarBin mIdx)) (fun x _ hx => by
          split_ifs <;> simp [condLaw, uniformOnFinset, hx])]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases heq : (fun e : Z => if hx : x ∈ SStar then embedEdge e.1 ⟨proj {e.1.succ} x, hproj_in_T _ x (hSStar_sub hx)⟩ else fun _ => false) = y
        · simp only [heq, ↓reduceIte]
        · simp only [heq, ↓reduceIte]
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun r _ => ?_
        have : (m', fun e : Z => code.evalEdge m' r e.1) ≠ (mIdx, y) := fun h => hm' (congr_arg Prod.fst h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Apply mutualInfo_le_avg_abs_entropy_diff and Audenaert continuity
    have hmi_le := mutualInfo_le_avg_abs_entropy_diff hK_pos condTap
    have htv_bound : ∀ mIdx : Fin K, tvDistance (condTap mIdx) (code.tapJointDist Z).snd ≤ 8 * ε_n := by
      -- First bound tvDistance ((condLaw mIdx).map (proj (edgeImg Z))) (P_UZ Z).snd ≤ 4 * ε_n
      have htv_base : ∀ j : Fin K, tvDistance ((condLaw j).map (proj (edgeImg Z))) (P_UZ Z).snd ≤ 4 * ε_n := by
        intro j
        unfold tvDistance
        have hbm_ge := hbinMass_ge (binOf j).1 (binOf j).2
        have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
        have hbm_pos : 0 < binMass (binOf j).1 := by linarith [(by positivity : (0 : ℝ) < 1 / (4 * (K : ℝ)))]
        have hrow_le : rowErr (binOf j).1 ≤ ε_n / (K : ℝ) := (Finset.mem_filter.mp (hB_sub (binOf j).2)).2
        have hZ_err : ∑ z : ZType Z,
            |(∑ u : UType, if φ u = (binOf j).1 then (P_UZ Z).pmf (u, z) else 0) - (P_UZ Z).snd.pmf z / (M_bin : ℝ)| ≤
            rowErr (binOf j).1 := by
          unfold rowErr
          exact Finset.single_le_sum (f := fun Z' => ∑ z : ZType Z',
            |(∑ u : UType, if φ u = (binOf j).1 then (P_UZ Z').pmf (u, z) else 0) - (P_UZ Z').snd.pmf z / (M_bin : ℝ)|)
            (fun Z' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hZ
        have hbm_diff : |binMass (binOf j).1 - 1 / (M_bin : ℝ)| ≤ rowErr (binOf j).1 := by
          have hterm_empty : ∑ z : ZType ∅,
              |(∑ u : UType, if φ u = (binOf j).1 then (P_UZ ∅).pmf (u, z) else 0) - (P_UZ ∅).snd.pmf z / (M_bin : ℝ)| ≤
              rowErr (binOf j).1 := by
            unfold rowErr
            exact Finset.single_le_sum (f := fun Z' => ∑ z : ZType Z',
              |(∑ u : UType, if φ u = (binOf j).1 then (P_UZ Z').pmf (u, z) else 0) - (P_UZ Z').snd.pmf z / (M_bin : ℝ)|)
              (fun Z' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hEmpty
          haveI : Unique (ZType ∅) :=
            ⟨⟨fun _ i => absurd i.2 (by simp [edgeImg])⟩, fun f => funext fun _ => funext fun i => absurd i.2 (by simp [edgeImg])⟩
          rw [Fintype.sum_unique] at hterm_empty
          have hsnd1 : (P_UZ ∅).snd.pmf default = 1 := by
            have := (P_UZ ∅).snd.sum_one; rwa [Fintype.sum_unique] at this
          have hbm_eq : (∑ u : UType, if φ u = (binOf j).1 then (P_UZ ∅).pmf (u, default) else 0) = binMass (binOf j).1 := by
            simp only [P_UZ, ProbDist.map, binMass]
            trans (∑ u : UType, ∑ x, if φ u = (binOf j).1 ∧ proj {0} x = u then P.pmf x else 0)
            · refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : φ u = (binOf j).1
              · rw [if_pos hu]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hdef : proj (edgeImg ∅) x = default := Subsingleton.elim _ _
                by_cases hx : proj {0} x = u <;> simp [hu, hx, hdef]
              · rw [if_neg hu]; symm; exact Finset.sum_eq_zero fun x _ => by simp [hu]
            rw [Finset.sum_comm]
            have h2 : ∀ x, (∑ u : UType, if φ u = (binOf j).1 ∧ proj {0} x = u then P.pmf x else 0) =
                if φ (proj {0} x) = (binOf j).1 then P.pmf x else 0 := by
              intro x; rw [Finset.sum_eq_single (proj {0} x)]; simp; intro u _ hu; simp [Ne.symm hu]; intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [h2]; symm
            exact Finset.sum_subset (Finset.subset_univ SStar) fun x _ hx => by simp [P, uniformOnFinset, hx]
          rwa [hsnd1, hbm_eq] at hterm_empty
        have hl1_le : ∑ z : ZType Z, |((condLaw j).map (proj (edgeImg Z))).pmf z - (P_UZ Z).snd.pmf z| ≤
            (2 * rowErr (binOf j).1) / binMass (binOf j).1 := by
          have hterm : ∀ z : ZType Z,
              |((condLaw j).map (proj (edgeImg Z))).pmf z - (P_UZ Z).snd.pmf z| ≤
              (|(∑ u : UType, if φ u = (binOf j).1 then (P_UZ Z).pmf (u, z) else 0) - (P_UZ Z).snd.pmf z / (M_bin : ℝ)| +
               (P_UZ Z).snd.pmf z * |binMass (binOf j).1 - 1 / (M_bin : ℝ)|) / binMass (binOf j).1 := by
            intro z
            rw [hcond_law j z]
            have heq : (∑ u : UType, if φ u = (binOf j).1 then (P_UZ Z).pmf (u, z) else 0) / binMass (binOf j).1 - (P_UZ Z).snd.pmf z =
                (((∑ u : UType, if φ u = (binOf j).1 then (P_UZ Z).pmf (u, z) else 0) - (P_UZ Z).snd.pmf z / (M_bin : ℝ)) -
                 (P_UZ Z).snd.pmf z * (binMass (binOf j).1 - 1 / (M_bin : ℝ))) / binMass (binOf j).1 := by
              field_simp [hbm_pos.ne']; ring
            rw [heq, abs_div, abs_of_pos hbm_pos]
            apply div_le_div_of_nonneg_right _ hbm_pos.le
            calc |_ - _| ≤ |_| + |(P_UZ Z).snd.pmf z * (binMass (binOf j).1 - 1 / (M_bin : ℝ))| := abs_sub _ _
              _ = _ + (P_UZ Z).snd.pmf z * |binMass (binOf j).1 - 1 / (M_bin : ℝ)| := by
                  rw [abs_mul, abs_of_nonneg ((P_UZ Z).snd.nonneg z)]
          calc ∑ z : ZType Z, _
              ≤ ∑ z : ZType Z, (|(∑ u : UType, if φ u = (binOf j).1 then (P_UZ Z).pmf (u, z) else 0) - (P_UZ Z).snd.pmf z / (M_bin : ℝ)| +
                  (P_UZ Z).snd.pmf z * |binMass (binOf j).1 - 1 / (M_bin : ℝ)|) / binMass (binOf j).1 :=
                Finset.sum_le_sum fun z _ => hterm z
            _ = ((∑ z : ZType Z, |(∑ u : UType, if φ u = (binOf j).1 then (P_UZ Z).pmf (u, z) else 0) - (P_UZ Z).snd.pmf z / (M_bin : ℝ)|) +
                 |binMass (binOf j).1 - 1 / (M_bin : ℝ)|) / binMass (binOf j).1 := by
                rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, (P_UZ Z).snd.sum_one, one_mul]
            _ ≤ (2 * rowErr (binOf j).1) / binMass (binOf j).1 := by
                apply div_le_div_of_nonneg_right (by linarith) hbm_pos.le
        have hdiv_le : (2 * rowErr (binOf j).1) / binMass (binOf j).1 ≤ 8 * ε_n := by
          have h1 : 2 * rowErr (binOf j).1 ≤ 2 * (ε_n / (K : ℝ)) := by linarith
          have h2 : (2 * (ε_n / (K : ℝ))) / (1 / (4 * (K : ℝ))) = 8 * ε_n := by field_simp [hKposR.ne']; ring
          have h3 : (2 * rowErr (binOf j).1) / binMass (binOf j).1 ≤ (2 * (ε_n / (K : ℝ))) / (1 / (4 * (K : ℝ))) := by
            have hε_nn : 0 ≤ ε_n := by
              have h1 : (0 : ℝ) ≤ (G.wiretaps.card : ℝ) := Nat.cast_nonneg _
              have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
              have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (-γ₀ * (n : ℝ)) := (Real.rpow_pos_of_pos (by norm_num) _).le
              exact mul_nonneg (mul_nonneg h1 h2) h3
            calc (2 * rowErr (binOf j).1) / binMass (binOf j).1
                ≤ (2 * (ε_n / (K : ℝ))) / binMass (binOf j).1 := div_le_div_of_nonneg_right h1 hbm_pos.le
              _ ≤ (2 * (ε_n / (K : ℝ))) / (1 / (4 * (K : ℝ))) :=
                  div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (div_nonneg hε_nn hKposR.le))
                    (div_pos one_pos (mul_pos (by norm_num) hKposR)) hbm_ge
          linarith
        linarith
      -- Map through the deterministic embedding z ↦ (fun e : Z => embedEdge e.1 ...)
      let embZ : ZType Z → ({ e : Fin G.numE // e ∈ Z } → (Fin n → Bool)) := fun z e =>
        if h : (fun j (i : ({e.1.succ} : Finset (Fin m))) => z j ⟨e.1.succ, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩) ∈
            typeClass ht_pos (Pmarg {e.1.succ}) then
          embedEdge e.1 ⟨_, h⟩
        else fun _ => false
      have hcondTap_eq : ∀ j : Fin K, condTap j = ((condLaw j).map (proj (edgeImg Z))).map embZ := by
        intro j
        apply probDist_ext; intro y
        simp only [condTap, ProbDist.map]
        symm
        trans (∑ z : ZType Z, ∑ x, if embZ z = y ∧ proj (edgeImg Z) x = z then (condLaw j).pmf x else 0)
        · refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : embZ z = y
          · rw [if_pos hz]; refine Finset.sum_congr rfl fun x _ => by by_cases hx : proj (edgeImg Z) x = z <;> simp [hx, hz]
          · rw [if_neg hz]; symm; exact Finset.sum_eq_zero fun x _ => by simp [hz]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (proj (edgeImg Z) x)]
        · simp only [and_true]
          by_cases hx : x ∈ SStarBin j
          · have hxS : x ∈ SStar := (Finset.mem_filter.mp hx).1
            have hemb_x : embZ (proj (edgeImg Z) x) =
                fun e : Z => embedEdge e.1 ⟨proj {e.1.succ} x, hproj_in_T _ x (hSStar_sub hxS)⟩ := by
              funext e
              have he_mem : (fun j (i : ({e.1.succ} : Finset (Fin m))) =>
                  proj (edgeImg Z) x j ⟨e.1.succ, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩) =
                  proj {e.1.succ} x := by
                funext l ⟨i, hi⟩; have : i = e.1.succ := Finset.mem_singleton.mp hi; subst this; rfl
              dsimp only [embZ]
              have hT : (fun l (i : ({e.1.succ} : Finset (Fin m))) =>
                  proj (edgeImg Z) x l ⟨e.1.succ, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩) ∈
                  typeClass ht_pos (Pmarg {e.1.succ}) := by rw [he_mem]; exact hproj_in_T _ x (hSStar_sub hxS)
              simp only [hT, ↓reduceDIte]
              congr 1; exact Subtype.ext he_mem
            simp only [hxS, ↓reduceDIte, hemb_x]
          · simp [condLaw, uniformOnFinset, hx]
        · intro z _ hz; rw [if_neg (fun h => hz h.2.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro mIdx
      let Qref := (P_UZ Z).snd.map embZ
      have htv_ref : ∀ j : Fin K, tvDistance (condTap j) Qref ≤ 4 * ε_n := fun j => by
        rw [hcondTap_eq j]; exact le_trans (tvDistance_map_le embZ _ _) (htv_base j)
      have hsnd_avg : ∀ y, (code.tapJointDist Z).snd.pmf y = ((1 : ℝ) / (K : ℝ)) * ∑ j : Fin K, (condTap j).pmf y := by
        intro y; rw [htap_eq]; simp only [ProbDist.snd, ← Finset.mul_sum]
      have htv_snd : tvDistance (code.tapJointDist Z).snd Qref ≤ 4 * ε_n := by
        unfold tvDistance
        have h1 : ∑ y, |(code.tapJointDist Z).snd.pmf y - Qref.pmf y| ≤
            ((1 : ℝ) / (K : ℝ)) * ∑ j : Fin K, ∑ y, |(condTap j).pmf y - Qref.pmf y| := by
          have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
          have hterm : ∀ y, |(code.tapJointDist Z).snd.pmf y - Qref.pmf y| ≤
              ((1 : ℝ) / (K : ℝ)) * ∑ j : Fin K, |(condTap j).pmf y - Qref.pmf y| := by
            intro y
            rw [hsnd_avg y]
            have heq : ((1 : ℝ) / (K : ℝ)) * (∑ j : Fin K, (condTap j).pmf y) - Qref.pmf y =
                ((1 : ℝ) / (K : ℝ)) * ∑ j : Fin K, ((condTap j).pmf y - Qref.pmf y) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
              have : ((1 : ℝ) / (K : ℝ)) * ((K : ℝ) * Qref.pmf y) = Qref.pmf y := by field_simp [hKposR.ne']
              rw [this]
            rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (K : ℝ))]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          calc ∑ y, _ ≤ ∑ y, ((1 : ℝ) / (K : ℝ)) * ∑ j : Fin K, |(condTap j).pmf y - Qref.pmf y| :=
                Finset.sum_le_sum fun y _ => hterm y
            _ = ((1 : ℝ) / (K : ℝ)) * ∑ j : Fin K, ∑ y, |(condTap j).pmf y - Qref.pmf y| := by
                rw [← Finset.mul_sum, Finset.sum_comm]
        have h2 : ∑ j : Fin K, ((1 / 2 : ℝ) * ∑ y, |(condTap j).pmf y - Qref.pmf y|) ≤ (K : ℝ) * (4 * ε_n) := by
          calc _ ≤ ∑ _j : Fin K, (4 * ε_n) := Finset.sum_le_sum fun j _ => htv_ref j
            _ = (K : ℝ) * (4 * ε_n) := by simp
        have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
        rw [← Finset.mul_sum] at h2
        calc (1 / 2 : ℝ) * ∑ y, |(code.tapJointDist Z).snd.pmf y - Qref.pmf y|
            ≤ (1 / 2 : ℝ) * (((1 : ℝ) / (K : ℝ)) * ∑ j : Fin K, ∑ y, |(condTap j).pmf y - Qref.pmf y|) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = ((1 : ℝ) / (K : ℝ)) * ((1 / 2 : ℝ) * ∑ j : Fin K, ∑ y, |(condTap j).pmf y - Qref.pmf y|) := by ring
          _ ≤ ((1 : ℝ) / (K : ℝ)) * ((K : ℝ) * (4 * ε_n)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 4 * ε_n := by field_simp [hKposR.ne']
      -- Triangle inequality for tvDistance
      have htri : tvDistance (condTap mIdx) (code.tapJointDist Z).snd ≤
          tvDistance (condTap mIdx) Qref + tvDistance (code.tapJointDist Z).snd Qref := by
        unfold tvDistance
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
        calc |(condTap mIdx).pmf y - (code.tapJointDist Z).snd.pmf y|
            = |((condTap mIdx).pmf y - Qref.pmf y) - ((code.tapJointDist Z).snd.pmf y - Qref.pmf y)| := by ring_nf
          _ ≤ |(condTap mIdx).pmf y - Qref.pmf y| + |(code.tapJointDist Z).snd.pmf y - Qref.pmf y| := abs_sub _ _
      linarith [htv_ref mIdx, htv_snd]
    -- Apply Audenaert continuity + monotonicity of binaryEntropy on [0, 1/2]
    have hbin_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → binaryEntropy a ≤ binaryEntropy b := by
      intro a b ha hab hb
      -- binaryEntropy is concave and symmetric around 1/2, hence nondecreasing on [0, 1/2]!
      -- Specifically, b = t * (1 - a) + (1 - t) * a? Even simpler: b = λ * (1/2) + (1 - λ) * a with λ ∈ [0, 1]
      -- No: 1/2 is the max (value 1) and a ≤ b ≤ 1/2 means b = (1 - t) * a + t * (1 - a) for t = (b - a)/(1 - 2a)!
      by_cases ha_half : a = 1 / 2
      · have : b = 1 / 2 := le_antisymm hb (ha_half ▸ hab)
        rw [ha_half, this]
      · have hden : 0 < 1 - 2 * a := by
          have : a < 1 / 2 := lt_of_le_of_ne (le_trans hab hb) ha_half
          linarith
        set lam : ℝ := (b - a) / (1 - 2 * a)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
        have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hb_eq : b = (1 - lam) * a + lam * (1 - a) := by
          have h1 : lam * (1 - 2 * a) = b - a := div_mul_cancel₀ (b - a) hden.ne'
          nlinarith
        have hconc := shannonEntropy_concave (1 - lam) (by linarith) (by linarith)
          (ProbDist.bernoulli a ha (by linarith)) (ProbDist.bernoulli (1 - a) (by linarith) (by linarith))
        have hmix : probMix (1 - lam) (by linarith) (by linarith)
            (ProbDist.bernoulli a ha (by linarith)) (ProbDist.bernoulli (1 - a) (by linarith) (by linarith)) =
            ProbDist.bernoulli b (le_trans ha hab) (by linarith) := by
          apply probDist_ext; intro x; cases x
          · simp only [probMix, ProbDist.bernoulli, ↓reduceIte, Bool.false_eq_true]; linarith
          · simp only [probMix, ProbDist.bernoulli, ↓reduceIte]; linarith
        have hHber : ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
            shannonEntropy (ProbDist.bernoulli p hp0 hp1) = binaryEntropy p := fun p hp0 hp1 => by
          unfold shannonEntropy binaryEntropy ProbDist.bernoulli; simp [Fintype.sum_bool]
        have hsym : binaryEntropy (1 - a) = binaryEntropy a := by
          unfold binaryEntropy; ring_nf
        rw [hmix, hHber, hHber, hHber, hsym] at hconc
        linarith
    have hlog_card : Real.logb 2 (max 1 ((Fintype.card ({ e : Fin G.numE // e ∈ Z } → (Fin n → Bool)) : ℝ) - 1)) ≤
        (n : ℝ) * (Z.card : ℝ) := by
      have hcard : Fintype.card ({ e : Fin G.numE // e ∈ Z } → (Fin n → Bool)) = 2 ^ (n * Z.card) := by
        simp [Fintype.card_fun, Fintype.card_coe, pow_mul, mul_comm]
      rw [hcard]
      have hle : max (1 : ℝ) (((2 ^ (n * Z.card) : ℕ) : ℝ) - 1) ≤ ((2 ^ (n * Z.card) : ℕ) : ℝ) := by
        apply max_le
        · exact_mod_cast Nat.one_le_pow (n * Z.card) 2 (by omega)
        · linarith
      calc Real.logb 2 (max 1 (((2 ^ (n * Z.card) : ℕ) : ℝ) - 1))
          ≤ Real.logb 2 ((2 ^ (n * Z.card) : ℕ) : ℝ) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hle
        _ = (n : ℝ) * (Z.card : ℝ) := by
            push_cast; rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_mul]
    have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    unfold WiretapCode.wiretapLeakage
    rw [← htap_eq] at hmi_le
    refine le_trans hmi_le ?_
    calc ((1 : ℝ) / (K : ℝ)) * ∑ mIdx : Fin K,
            |shannonEntropy (code.tapJointDist Z).snd - shannonEntropy (condTap mIdx)|
        ≤ ((1 : ℝ) / (K : ℝ)) * ∑ _mIdx : Fin K,
            (8 * ε_n * ((n : ℝ) * (Z.card : ℝ)) + binaryEntropy (8 * ε_n)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun mIdx _ => ?_) (by positivity)
          have hc := shannonEntropy_continuity_sharp (code.tapJointDist Z).snd (condTap mIdx)
          rw [tvDistance_comm] at hc
          have htv := htv_bound mIdx
          have htv_nn := tvDistance_nonneg (condTap mIdx) (code.tapJointDist Z).snd
          have h1 : tvDistance (condTap mIdx) (code.tapJointDist Z).snd *
              Real.logb 2 (max 1 ((Fintype.card ({ e : Fin G.numE // e ∈ Z } → (Fin n → Bool)) : ℝ) - 1)) ≤
              8 * ε_n * ((n : ℝ) * (Z.card : ℝ)) :=
            mul_le_mul htv hlog_card (Real.logb_nonneg one_lt_two (le_max_left _ _)) (by positivity)
          have h2 : binaryEntropy (tvDistance (condTap mIdx) (code.tapJointDist Z).snd) ≤ binaryEntropy (8 * ε_n) :=
            hbin_mono htv_nn htv (by linarith)
          linarith
      _ = 8 * ε_n * ((n : ℝ) * (Z.card : ℝ)) + binaryEntropy (8 * ε_n) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hKposR.ne']
      _ ≤ (2 : ℝ) ^ (-γ * (n : ℝ)) := hleak_step Z hZ

/-- **Theorem 1 (`thm:penalized`):**
For every unit-capacity wiretap DAG `(G, T, Z)` with `∅ ∈ Z`:
1. `C_s^w(G) = C_s^zs(G) = max_{h ∈ K_m(2|E|)} Φ(h)`.
2. For every `0 < R < C_s^w(G)`, there exist `γ > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`,
   there is a blocklength-`n` code of message size `2^{⌈nR⌉}` with zero decoding error at
   every sink and `max_{Z ∈ Z} I(M; Y_Z) ≤ 2^{-γ n}`. -/
theorem theorem1_penalized_formula (G : WiretapDAG) (hEmpty : ∅ ∈ G.wiretaps) :
    (weakSecrecyCap G = penalizedMax G ∧ zeroErrorStrongSecrecyCap G = penalizedMax G) ∧
    (∀ R : ℝ, 0 < R → R < weakSecrecyCap G →
      ∃ (γ : ℝ) (_ : 0 < γ) (N₀ : ℕ), ∀ n ≥ N₀,
        ∃ c : WiretapCode G n (2 ^ Nat.ceil ((n : ℝ) * R)),
          (∀ t (ht : t ∈ G.sinks), c.sinkErrorProb t ht = 0) ∧
          (∀ Z ∈ G.wiretaps, c.wiretapLeakage Z ≤ (2 : ℝ) ^ (-γ * (n : ℝ)))) := by
  have hconv : weakSecrecyCap G ≤ penalizedMax G := theorem1_converse G hEmpty
  have hzs_le : zeroErrorStrongSecrecyCap G ≤ weakSecrecyCap G := zeroErrorStrongSecrecyCap_le_weak G
  have hzs_ge : penalizedMax G ≤ zeroErrorStrongSecrecyCap G := by
    by_cases h0 : penalizedMax G ≤ 0
    · exact le_trans h0 (zero_le_zeroErrorStrongSecrecyCap G)
    · have hpos : 0 < penalizedMax G := not_le.mp h0
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      by_cases hsmall : penalizedMax G ≤ ε / 2
      · linarith [zero_le_zeroErrorStrongSecrecyCap G]
      · set R : ℝ := penalizedMax G - ε / 2
        have hR0 : 0 < R := by simp only [R]; linarith
        have hRlt : R < penalizedMax G := by unfold R; linarith
        obtain ⟨γ, hγ, N₀, hcodes⟩ := theorem1_achievability G hEmpty hR0 hRlt
        have hach : ZeroErrorStronglyAchievable G R := by
          refine ⟨hR0.le, fun j => j + N₀, tendsto_add_atTop_nat N₀,
            fun j => (hcodes (j + N₀) (by omega)).choose,
            fun j t ht => (hcodes (j + N₀) (by omega)).choose_spec.1 t ht,
            fun Z hZ => ?_⟩
          refine squeeze_zero (fun j => WiretapCode.wiretapLeakage_nonneg _ Z)
            (fun j => (hcodes (j + N₀) (by omega)).choose_spec.2 Z hZ) ?_
          have hlim : Tendsto (fun j : ℕ => ((2 : ℝ) ^ (-γ)) ^ (j + N₀)) atTop (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ))).comp
              (tendsto_add_atTop_nat N₀)
          refine hlim.congr fun j => ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hle : R ≤ zeroErrorStrongSecrecyCap G := le_csSup (zeroErrorStronglyAchievable_bddAbove G) hach
        unfold R at hle; linarith
  have hw_eq : weakSecrecyCap G = penalizedMax G := le_antisymm hconv (le_trans hzs_ge hzs_le)
  have hzs_eq : zeroErrorStrongSecrecyCap G = penalizedMax G := le_antisymm (le_trans hzs_le hconv) hzs_ge
  refine ⟨⟨hw_eq, hzs_eq⟩, fun R hR0 hRlt => ?_⟩
  rw [hw_eq] at hRlt
  exact theorem1_achievability G hEmpty hR0 hRlt

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
