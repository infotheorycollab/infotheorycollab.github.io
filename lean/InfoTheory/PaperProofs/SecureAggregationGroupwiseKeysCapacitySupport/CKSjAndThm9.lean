import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.CKTwoCompCapacity

/-!
# Theorem 9 Part 1 (`ckSj`, `thm_ck_all_field`, `thm_c5_k4e_part1`) & Full Unified Theorem 9 (`thm_c5_k4e`)

This module finishes the final piece of Theorem 9 (`thm:c5-k4e`):
1. Parametric all-field two-component layer `ckSj` (`K ≥ 4`, `2 ≤ j ≤ K / 2`) on `C_K`.
2. `thm_ck_all_field`: for every `K ≥ 4` and every finite field `F`,
   `((1 : ℝ), ((K^2 - 4*K + 5 : ℝ) / (K^2 - 3*K + 3 : ℝ))) ∈ CommCapacityRegion (cycleGraph K hK) (K - 1) 0`.
3. `thm_c5_k4e_part1` and full unified `thm_c5_k4e` combining Parts 1, 2, and 3 of Theorem 9.
-/

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

open scoped BigOperators

-- ============================================================================
-- Section 1: All-Field `C_K` (`K ≥ 4`, `2 ≤ j ≤ K / 2`) Base Layer `ckSj`
-- ============================================================================

section CKSj

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- Active-sender specification for `ckSj` (`K ≥ 4`, `2 ≤ j ≤ K / 2`):
    - `U1 = univ`: all `K` users send
    - `U1 = univ.erase 1`: `{2, ..., j}` send (`j - 1` users)
    - `U1 = univ.erase (j + 1)`: `{j + 2, ..., K - 1, 0}` send (`K - j - 1` users, i.e., `pathPos (j + 2) k ≤ K - j - 2`)
    - all other dropouts `d`: all `K - 1` surviving users send -/
def ckSj_yDim (K : ℕ) (hK : 4 ≤ K) (j : ℕ) (_hj2 : 2 ≤ j) (_hjhalf : j ≤ K / 2)
    (U1 : Finset (Fin K)) (k : Fin K) : ℕ :=
  haveI : NeZero K := ⟨by omega⟩
  match findDropout U1 with
  | none => 1
  | some d =>
    if d.1 = 1 then if 2 ≤ k.1 ∧ k.1 ≤ j then 1 else 0
    else if d.1 = j + 1 then if pathPos hK (finAdd ⟨j + 1, by omega⟩ 1) k ≤ K - j - 2 then 1 else 0
    else if k ≠ d then 1 else 0

/-- Round-1 masks of `ckSj` (`keyDim = 3`: slot 0 = `c_i`, slot 1 = `z_t` (`t ∉ {0, j}`), slot 2 = `q_i`):
    - `M_1 = c_0 + z_1`
    - `M_t = z_t - z_{t-1}` (`2 ≤ t ≤ j - 1`)
    - `M_j = -z_{j-1}`
    - `M_{j+1} = -c_j + z_{j+1}`
    - `M_t = z_t - z_{t-1}` (`j + 2 ≤ t ≤ K - 1`)
    - `M_0 = -z_{K-1}` -/
def ckSj_enc1 (K : ℕ) (hK : 4 ≤ K) (j : ℕ) (_hj2 : 2 ≤ j) (_hjhalf : j ≤ K / 2)
    (k : Fin K) (w : Fin 1 → F)
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin 3 → F) : Fin 1 → F :=
  haveI : NeZero K := ⟨by omega⟩
  if k.1 = 0 then
    ![w 0 - getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1]
  else if k.1 = 1 then
    ![w 0 + getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 + getCK hK z k (mem_cycleEdge_left hK k) 1]
  else if k.1 = j then
    ![w 0 - getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1]
  else if k.1 = j + 1 then
    ![w 0 - getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 + getCK hK z k (mem_cycleEdge_left hK k) 1]
  else
    ![w 0 + getCK hK z k (mem_cycleEdge_left hK k) 1 - getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1]

/-- Local Round-2 target `τ_k` of `ckSj` for dropout `d : Fin K`. -/
def ckSj_tau (K : ℕ) (hK : 4 ≤ K) (j : ℕ) (_hj2 : 2 ≤ j) (_hjhalf : j ≤ K / 2) (d k : Fin K)
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin 3 → F) : F :=
  haveI : NeZero K := ⟨by omega⟩
  if d.1 = 1 then
    (if k.1 = 2 then -getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1 else 0) +
    (if k.1 = j then -getCK hK z k (mem_cycleEdge_left hK k) 0 else 0)
  else if d.1 = j + 1 then
    (if k = finAdd ⟨j + 1, by omega⟩ 1 then -getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1 else 0) +
    (if k.1 = 0 then getCK hK z k (mem_cycleEdge_left hK k) 0 else 0)
  else if d.1 = 0 then
    (if k.1 = 1 then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 else 0) +
    (if k.1 = j then -getCK hK z k (mem_cycleEdge_left hK k) 0 else 0) +
    (if k.1 = K - 1 then getCK hK z k (mem_cycleEdge_left hK k) 1 else 0)
  else if d.1 = j then
    (if k.1 = 1 then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 else 0) +
    (if k.1 = j + 1 then -getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 else 0) +
    (if k.1 = j - 1 then getCK hK z k (mem_cycleEdge_left hK k) 1 else 0)
  else
    (if k.1 = 1 then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 else 0) +
    (if k.1 = j then -getCK hK z k (mem_cycleEdge_left hK k) 0 else 0) +
    (if k = finAdd d 1 then -getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1 else 0) +
    (if k = finSub d 1 then getCK hK z k (mem_cycleEdge_left hK k) 1 else 0)

/-- Non-dependent scalar Round-2 value of `ckSj`. -/
def ckSj_val (K : ℕ) (hK : 4 ≤ K) (j : ℕ) (hj2 : 2 ≤ j) (hjhalf : j ≤ K / 2)
    (U1 : Finset (Fin K)) (k : Fin K)
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin 3 → F) : F :=
  haveI : NeZero K := ⟨by omega⟩
  match findDropout U1 with
  | none =>
    getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 - getCK hK z k (mem_cycleEdge_left hK k) 0
  | some d =>
    if d.1 = 1 then
      if 2 ≤ k.1 ∧ k.1 ≤ j then
        let r := pathPos hK ⟨2, by omega⟩ k
        ckSj_tau F K hK j hj2 hjhalf d k z +
          (if r < j - 2 then getCK hK z k (mem_cycleEdge_left hK k) 2 else 0) -
          (if 0 < r then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 2 else 0)
      else 0
    else if d.1 = j + 1 then
      let s := finAdd (⟨j + 1, by omega⟩ : Fin K) 1
      let r := pathPos hK s k
      if r ≤ K - j - 2 then
        ckSj_tau F K hK j hj2 hjhalf d k z +
          (if r < K - j - 2 then getCK hK z k (mem_cycleEdge_left hK k) 2 else 0) -
          (if 0 < r then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 2 else 0)
      else 0
    else if k ≠ d then
      let r := pathPos hK (finAdd d 1) k
      ckSj_tau F K hK j hj2 hjhalf d k z +
        (if r < K - 2 then getCK hK z k (mem_cycleEdge_left hK k) 2 else 0) -
        (if 0 < r then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 2 else 0)
    else 0

def ckSj_enc2 (K : ℕ) (hK : 4 ≤ K) (j : ℕ) (hj2 : 2 ≤ j) (hjhalf : j ≤ K / 2)
    (U1 : Finset (Fin K)) (k : Fin K)
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin 3 → F) :
    Fin (ckSj_yDim K hK j hj2 hjhalf U1 k) → F :=
  fun _ => ckSj_val F K hK j hj2 hjhalf U1 k z

abbrev ckSj (K : ℕ) (hK : 4 ≤ K) (j : ℕ) (hj2 : 2 ≤ j) (hjhalf : j ≤ K / 2) :
    LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0 where
  L := 1
  hL := by omega
  xDim := fun _ => 1
  yDim := fun U1 _ k => ckSj_yDim K hK j hj2 hjhalf U1 k
  keyDim := fun _ => 3
  enc1 := ckSj_enc1 F K hK j hj2 hjhalf
  enc1_add := fun k w1 w2 z1 z2 => by
    funext l; fin_cases l
    simp only [ckSj_enc1, Pi.add_apply, getCK]
    split_ifs <;> (simp; ring)
  enc2 := fun U1 _ k _ _ z => ckSj_enc2 F K hK j hj2 hjhalf U1 k z
  enc2_add := fun U1 _ k _ _ _ z1 z2 => by
    funext _; simp only [ckSj_enc2, ckSj_val, Pi.add_apply]
    have htau_add : ∀ d : Fin K, ckSj_tau F K hK j hj2 hjhalf d k (z1 + z2) =
        ckSj_tau F K hK j hj2 hjhalf d k z1 + ckSj_tau F K hK j hj2 hjhalf d k z2 := fun d => by
      simp only [ckSj_tau, getCK, Pi.add_apply]
      by_cases h1 : d.1 = 1
      · simp only [h1, ↓reduceIte]; split_ifs <;> ring
      · simp only [h1, ↓reduceIte]
        by_cases h2 : d.1 = j + 1
        · simp only [h2, ↓reduceIte]; split_ifs <;> ring
        · simp only [h2, ↓reduceIte]
          by_cases h3 : d.1 = 0
          · simp only [h3, ↓reduceIte]; split_ifs <;> ring
          · simp only [h3, ↓reduceIte]
            by_cases h4 : d.1 = j <;> simp only [h4, ↓reduceIte] <;> split_ifs <;> ring
    cases findDropout U1 with
    | none => simp only [getCK, Pi.add_apply]; ring
    | some d =>
      dsimp only; split_ifs <;> (try simp only [htau_add d, getCK, Pi.add_apply]) <;> ring

/-- Exact Round-1 mask sum of `ckSj` over all `K` users: `∑ M_k = c_0 - c_j`. -/
lemma ckSj_enc1_sum_all (K : ℕ) (hK : 4 ≤ K) (j : ℕ) (hj2 : 2 ≤ j) (hjhalf : j ≤ K / 2)
    (w : Fin K → Fin 1 → F)
    (z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F) :
    ∑ k : Fin K, ckSj_enc1 F K hK j hj2 hjhalf k (w k) (fun e => z e.1) 0 =
      (∑ k : Fin K, w k 0) + z (cycleEdgeSub K hK ⟨0, by omega⟩) 0 - z (cycleEdgeSub K hK ⟨j, by omega⟩) 0 := by
  haveI : NeZero K := ⟨by omega⟩
  let m : Fin K → F := fun k =>
    if k.1 = 0 then -z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 1
    else if k.1 = 1 then z (cycleEdgeSub K hK ⟨0, by omega⟩) 0 + z (cycleEdgeSub K hK k) 1
    else if k.1 = j then -z (cycleEdgeSub K hK (finSub k 1)) 1
    else if k.1 = j + 1 then -z (cycleEdgeSub K hK ⟨j, by omega⟩) 0 + z (cycleEdgeSub K hK k) 1
    else z (cycleEdgeSub K hK k) 1 - z (cycleEdgeSub K hK (finSub k 1)) 1
  have hrew : ∀ k : Fin K, ckSj_enc1 F K hK j hj2 hjhalf k (w k) (fun e => z e.1) 0 = w k 0 + m k := by
    intro k; simp only [ckSj_enc1, m, getCK]
    split_ifs with h0 h1 hj hjp1
    · have hk : k = ⟨0, by omega⟩ := Fin.ext h0
      have hsub : finSub k 1 = ⟨K - 1, by omega⟩ := by
        rw [hk]; exact finSub_mk_zero_one hK (by omega)
      rw [hsub]; simp; ring
    · have hk : k = ⟨1, by omega⟩ := Fin.ext h1
      have hsub : finSub k 1 = ⟨0, by omega⟩ := by
        rw [hk]
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K), show 1 + (K - 1) = K by omega]
      rw [hsub]; simp; ring
    · simp; ring
    · have hsub : finSub k 1 = ⟨j, by omega⟩ := by
        ext; simp only [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
        rw [hjp1, show j + 1 + (K - 1) = j + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub]; simp; ring
    · simp; ring
  simp_rw [hrew, Finset.sum_add_distrib]
  suffices hm : ∑ k : Fin K, m k = z (cycleEdgeSub K hK ⟨0, by omega⟩) 0 - z (cycleEdgeSub K hK ⟨j, by omega⟩) 0 by
    rw [hm]; ring
  have hsr : ∑ k : Fin K, m k = ∑ i ∈ Finset.range K, (if h : i < K then m ⟨i, h⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < K then m ⟨i, h⟩ else 0) K]
    exact Finset.sum_congr rfl fun k _ => by simp [k.2]
  rw [hsr]
  -- Split `range K = {0} ∪ {1..j} ∪ {j+1..K-1}`:
  --   `∑_{t=1}^{j} m t = c_0` and `∑_{t=j+1}^{K-1} m t = -c_j + z_{K-1}` and `m 0 = -z_{K-1}`!
  have htel1 : ∀ (n : ℕ) (_hn1 : 1 ≤ n) (hnj : n < j),
      ∑ i ∈ Finset.range n, (if h : i + 1 < K then m ⟨i + 1, h⟩ else 0) =
        z (cycleEdgeSub K hK ⟨0, by omega⟩) 0 + z (cycleEdgeSub K hK ⟨n, by omega⟩) 1 := by
    intro n hn1 hnj
    induction n with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; simp [m, show (1 : ℕ) < K by omega]
      · rw [Finset.sum_range_succ, ih (by omega) (by omega)]
        have hrK : r + 1 < K := by omega
        rw [dif_pos hrK]
        simp only [m, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
          show r + 1 ≠ j by omega, show r + 1 ≠ j + 1 by omega, ↓reduceIte]
        have hprev : finSub (⟨r + 1, hrK⟩ : Fin K) 1 = ⟨r, by omega⟩ := by
          ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
          rw [show r + 1 + (K - 1) = r + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprev]; ring
  have htel2 : ∀ (n : ℕ) (_hn1 : 1 ≤ n) (hnK : j + n < K),
      ∑ i ∈ Finset.range n, (if h : j + 1 + i < K then m ⟨j + 1 + i, h⟩ else 0) =
        -z (cycleEdgeSub K hK ⟨j, by omega⟩) 0 + z (cycleEdgeSub K hK ⟨j + n, by omega⟩) 1 := by
    intro n hn1 hnK
    induction n with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        rw [Finset.sum_range_one, dif_pos (by omega : j + 1 + 0 < K)]
        simp [m, show j ≠ 0 by omega, show j + 1 ≠ 1 by omega, show j + 1 ≠ j by omega]
      · rw [Finset.sum_range_succ, ih (by omega) (by omega)]
        have hrK : j + 1 + r < K := by omega
        rw [dif_pos hrK]
        simp only [m, show j + 1 + r ≠ 0 by omega, show j + 1 + r ≠ 1 by omega,
          show j + 1 + r ≠ j by omega, show j + 1 + r ≠ j + 1 by omega, ↓reduceIte]
        have hprev : finSub (⟨j + 1 + r, hrK⟩ : Fin K) 1 = ⟨j + r, by omega⟩ := by
          ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
          rw [show j + 1 + r + (K - 1) = (j + r) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprev, show (⟨j + 1 + r, hrK⟩ : Fin K) = ⟨j + (r + 1), by omega⟩ from Fin.ext (by dsimp; omega)]
        ring
  have hsplit : ∑ i ∈ Finset.range K, (if h : i < K then m ⟨i, h⟩ else 0) =
      m ⟨0, by omega⟩ +
      (∑ i ∈ Finset.range (j - 1), (if h : i + 1 < K then m ⟨i + 1, h⟩ else 0)) +
      m ⟨j, by omega⟩ +
      (∑ i ∈ Finset.range (K - 1 - j), (if h : j + 1 + i < K then m ⟨j + 1 + i, h⟩ else 0)) := by
    have hKeq : Finset.range K = Finset.range ((j + 1) + (K - 1 - j)) := by congr 1; omega
    have hj1 : Finset.range (j + 1) = Finset.range (j + 1) := rfl
    have hj0 : Finset.range j = Finset.range ((j - 1) + 1) := by congr 1; omega
    rw [hKeq, Finset.sum_range_add, Finset.sum_range_succ, hj0, Finset.sum_range_succ']
    simp only [show 0 < K by omega, show j < K by omega, ↓reduceDIte]
    ring
  rw [hsplit, htel1 (j - 1) (by omega) (by omega), htel2 (K - 1 - j) (by omega) (by omega)]
  have hprev_j : finSub (⟨j, by omega⟩ : Fin K) 1 = ⟨j - 1, by omega⟩ := by
    ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
    rw [show j + (K - 1) = (j - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hlast_eq : (⟨j + (K - 1 - j), by omega⟩ : Fin K) = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  simp only [m, show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte, hprev_j, hlast_eq]
  ring

/-- Helper: telescoping sum of `c_{k-1} - c_k` for `k = 1, ..., j` equals `c_0 - c_j`. -/
lemma cycle_diff_prefix {K : ℕ} [NeZero K] (hK : 4 ≤ K) (j : ℕ) (hj1 : 1 ≤ j) (hjK : j < K) (c : Fin K → F) :
    ∑ t ∈ Finset.range j, (if ht : t + 1 < K then c (finSub ⟨t + 1, ht⟩ 1) - c ⟨t + 1, ht⟩ else 0) =
      c ⟨0, by omega⟩ - c ⟨j, by omega⟩ := by
  induction j with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      have h10 : finSub (⟨1, by omega⟩ : Fin K) 1 = ⟨0, by omega⟩ := by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K), show 1 + (K - 1) = K by omega]
      simp [show (1 : ℕ) < K by omega, h10]
    · rw [Finset.sum_range_succ, ih (by omega) (by omega), dif_pos (by omega : r + 1 < K)]
      have hprev : finSub (⟨r + 1, by omega⟩ : Fin K) 1 = ⟨r, by omega⟩ := by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
        rw [show r + 1 + (K - 1) = r + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hprev]; ring

lemma ckSj_dec (K : ℕ) (hK : 4 ≤ K) (j : ℕ) (hj2 : 2 ≤ j) (hjhalf : j ≤ K / 2) :
    ∀ (U1 U2 : Finset (Fin K)) (hU1 : K - 1 ≤ U1.card) (hsub : U2 ⊆ U1), K - 1 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin 1 → F) × (∀ k : ↥U2, Fin (ckSj_yDim K hK j hj2 hjhalf U1 k.1) → F)) → (Fin 1 → F),
        ∀ ω : (ckSj F K hK j hj2 hjhalf).toSecAggScheme.Omega,
          dec ((ckSj F K hK j hj2 hjhalf).toSecAggScheme.XSet U1 ω,
               (ckSj F K hK j hj2 hjhalf).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (ckSj F K hK j hj2 hjhalf).toSecAggScheme.Sigma U1 ω := by
  haveI : NeZero K := ⟨by omega⟩
  intro U1 U2 hU1 hsub hU2
  rcases finset_card_ge_pred_cases U1 hU1 with rfl | ⟨d, rfl⟩
  · -- `U1 = univ`: either `{1..j} ⊆ U2` (sum `Y_1..Y_j = c_0 - c_j`), or its complement `⊆ U2` (negated sum = `c_0 - c_j`)!
    let P : Finset (Fin K) := Finset.univ.filter (fun k : Fin K => 1 ≤ k.1 ∧ k.1 ≤ j)
    by_cases hP : P ⊆ U2
    · refine ⟨fun p => ![(∑ k : Fin K, p.1 ⟨k, Finset.mem_univ _⟩ 0) -
          ∑ k ∈ P, if hk : k ∈ P then p.2 ⟨k, hP hk⟩ ⟨0, by simp [ckSj_yDim, findDropout_univ]⟩ else 0], fun ω => ?_⟩
      funext l; fin_cases l
      let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
      let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
      change (∑ k : Fin K, ckSj_enc1 F K hK j hj2 hjhalf k (w k) (fun e => z e.1) 0) -
        (∑ k ∈ P, if hk : k ∈ P then ckSj_enc2 F K hK j hj2 hjhalf Finset.univ k (fun e => z e.1)
          ⟨0, by simp [ckSj_yDim, findDropout_univ]⟩ else 0) = ∑ k : Fin K, w k 0
      rw [ckSj_enc1_sum_all F K hK j hj2 hjhalf w z]
      have hPsum : (∑ k ∈ P, if hk : k ∈ P then ckSj_enc2 F K hK j hj2 hjhalf Finset.univ k (fun e => z e.1)
          ⟨0, by simp [ckSj_yDim, findDropout_univ]⟩ else 0) =
          z (cycleEdgeSub K hK ⟨0, by omega⟩) 0 - z (cycleEdgeSub K hK ⟨j, by omega⟩) 0 := by
        have hrew : ∀ k ∈ P, (if hk : k ∈ P then ckSj_enc2 F K hK j hj2 hjhalf Finset.univ k (fun e => z e.1)
            ⟨0, by simp [ckSj_yDim, findDropout_univ]⟩ else 0) =
            z (cycleEdgeSub K hK (finSub k 1)) 0 - z (cycleEdgeSub K hK k) 0 := fun k hk => by
          rw [dif_pos hk]; simp [ckSj_enc2, ckSj_val, findDropout_univ, getCK]
        rw [Finset.sum_congr rfl hrew]
        rw [← cycle_diff_prefix F hK j (by omega) (by omega) (fun u => z (cycleEdgeSub K hK u) 0)]
        symm
        refine Finset.sum_bij (fun t ht => ⟨t + 1, by rw [Finset.mem_range] at ht; omega⟩) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_range] at ht; simp [P]; omega
        · intro t1 _ t2 _ heq; have := congrArg Fin.val heq; dsimp at this; omega
        · intro k hk; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨k.1 - 1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
        · intro t ht; rw [Finset.mem_range] at ht; rw [dif_pos (by omega)]
      rw [hPsum]; ring
    · -- Since `U2.card ≥ K - 1` and `¬(P ⊆ U2)`, `U2 = univ.erase d0` for some `d0 ∈ P`, so `univ \ P ⊆ U2`!
      have hcomp : Finset.univ \ P ⊆ U2 := by
        rcases finset_card_ge_pred_cases U2 hU2 with rfl | ⟨d0, hd0_eq⟩
        · exact fun x _ => Finset.mem_univ x
        · intro x hx
          rw [hd0_eq]; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
          intro hxd0; subst hxd0
          apply hP; intro y hy
          rw [hd0_eq]; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ y⟩
          intro hyx; subst hyx; exact (Finset.mem_sdiff.mp hx).2 hy
      refine ⟨fun p => ![(∑ k : Fin K, p.1 ⟨k, Finset.mem_univ _⟩ 0) +
          ∑ k ∈ Finset.univ \ P, if hk : k ∈ Finset.univ \ P then
            p.2 ⟨k, hcomp hk⟩ ⟨0, by simp [ckSj_yDim, findDropout_univ]⟩ else 0], fun ω => ?_⟩
      funext l; fin_cases l
      let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
      let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
      change (∑ k : Fin K, ckSj_enc1 F K hK j hj2 hjhalf k (w k) (fun e => z e.1) 0) +
        (∑ k ∈ Finset.univ \ P, if hk : k ∈ Finset.univ \ P then
          ckSj_enc2 F K hK j hj2 hjhalf Finset.univ k (fun e => z e.1)
            ⟨0, by simp [ckSj_yDim, findDropout_univ]⟩ else 0) = ∑ k : Fin K, w k 0
      rw [ckSj_enc1_sum_all F K hK j hj2 hjhalf w z]
      let g (k : Fin K) : F := z (cycleEdgeSub K hK (finSub k 1)) 0 - z (cycleEdgeSub K hK k) 0
      have hCsum : (∑ k ∈ Finset.univ \ P, if hk : k ∈ Finset.univ \ P then
          ckSj_enc2 F K hK j hj2 hjhalf Finset.univ k (fun e => z e.1)
            ⟨0, by simp [ckSj_yDim, findDropout_univ]⟩ else 0) = ∑ k ∈ Finset.univ \ P, g k :=
        Finset.sum_congr rfl fun k hk => by rw [dif_pos hk]; simp [ckSj_enc2, ckSj_val, findDropout_univ, getCK, g]
      have hPsum : ∑ k ∈ P, g k = z (cycleEdgeSub K hK ⟨0, by omega⟩) 0 - z (cycleEdgeSub K hK ⟨j, by omega⟩) 0 := by
        rw [← cycle_diff_prefix F hK j (by omega) (by omega) (fun u => z (cycleEdgeSub K hK u) 0)]
        symm
        refine Finset.sum_bij (fun t ht => ⟨t + 1, by rw [Finset.mem_range] at ht; omega⟩) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_range] at ht; simp [P]; omega
        · intro t1 _ t2 _ heq; have := congrArg Fin.val heq; dsimp at this; omega
        · intro k hk; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨k.1 - 1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
        · intro t ht; rw [Finset.mem_range] at ht; rw [dif_pos (by omega)]
      have htot : ∑ k ∈ Finset.univ \ P, g k + ∑ k ∈ P, g k = 0 := by
        rw [Finset.sum_sdiff (Finset.subset_univ P)]
        exact cycle_diff_sum_zero F hK (fun u => z (cycleEdgeSub K hK u) 0)
      rw [hCsum]; linear_combination htot - hPsum
  · -- `U1 = univ.erase d`: `U2 = U1`!
    have hEq : U2 = Finset.univ.erase d := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    by_cases hd1 : d.1 = 1
    · rcases d with ⟨dv, hdv⟩; dsimp only at hd1; subst hd1
      let s : Fin K := ⟨2, by omega⟩
      have hmem_s : ∀ r ∈ Finset.range (j - 1), finAdd s r ∈ Finset.univ.erase (⟨1, hdv⟩ : Fin K) := by
        intro r hr; rw [Finset.mem_range] at hr
        refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
        have hv := congrArg Fin.val h; simp only [finAdd, s] at hv
        rw [Nat.mod_eq_of_lt (by omega : 2 + r < K)] at hv; omega
      have hrange_s : ∀ r ∈ Finset.range (j - 1), 2 ≤ (finAdd s r).1 ∧ (finAdd s r).1 ≤ j := by
        intro r hr; rw [Finset.mem_range] at hr
        simp only [finAdd, s]; rw [Nat.mod_eq_of_lt (by omega : 2 + r < K)]; omega
      refine ⟨fun p => ![(∑ k : ↥(Finset.univ.erase (⟨1, hdv⟩ : Fin K)), p.1 k 0) -
          ∑ r ∈ Finset.range (j - 1), if hr : r ∈ Finset.range (j - 1) then
            p.2 ⟨finAdd s r, hmem_s r hr⟩
              ⟨0, by simp [ckSj_yDim, findDropout_erase, (hrange_s r hr).1, (hrange_s r hr).2]⟩ else 0], fun ω => ?_⟩
      funext l; fin_cases l
      let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
      let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
      change (∑ k : ↥(Finset.univ.erase (⟨1, hdv⟩ : Fin K)), ckSj_enc1 F K hK j hj2 hjhalf k.1 (w k.1) (fun e => z e.1) 0) -
        (∑ r ∈ Finset.range (j - 1), if hr : r ∈ Finset.range (j - 1) then
          ckSj_enc2 F K hK j hj2 hjhalf (Finset.univ.erase ⟨1, hdv⟩) (finAdd s r) (fun e => z e.1)
            ⟨0, by simp [ckSj_yDim, findDropout_erase, (hrange_s r hr).1, (hrange_s r hr).2]⟩ else 0) =
        ∑ k ∈ Finset.univ.erase (⟨1, hdv⟩ : Fin K), w k 0
      let τ : Fin K → F := fun k => ckSj_tau F K hK j hj2 hjhalf ⟨1, hdv⟩ k (fun e => z e.1)
      let q : Fin K → F := fun u => z (cycleEdgeSub K hK u) 2
      have hYsum : (∑ r ∈ Finset.range (j - 1), if hr : r ∈ Finset.range (j - 1) then
          ckSj_enc2 F K hK j hj2 hjhalf (Finset.univ.erase ⟨1, hdv⟩) (finAdd s r) (fun e => z e.1)
            ⟨0, by simp [ckSj_yDim, findDropout_erase, (hrange_s r hr).1, (hrange_s r hr).2]⟩ else 0) =
          ∑ r ∈ Finset.range (j - 1), τ (finAdd s r) := by
        have hterm : ∀ r ∈ Finset.range (j - 1),
            (if hr : r ∈ Finset.range (j - 1) then
              ckSj_enc2 F K hK j hj2 hjhalf (Finset.univ.erase ⟨1, hdv⟩) (finAdd s r) (fun e => z e.1)
                ⟨0, by simp [ckSj_yDim, findDropout_erase, (hrange_s r hr).1, (hrange_s r hr).2]⟩ else 0) =
            τ (finAdd s r) + (if r < j - 2 then q (finAdd s r) else 0) -
              (if 0 < r then q (finSub (finAdd s r) 1) else 0) := fun r hr => by
          rw [dif_pos hr]
          have hpos := pathPos_finAdd hK s r (by rw [Finset.mem_range] at hr; omega)
          simp only [ckSj_enc2, ckSj_val, findDropout_erase, ↓reduceIte,
            (hrange_s r hr).1, (hrange_s r hr).2, and_self, getCK, τ, q]
          dsimp only [s] at hpos ⊢; rw [hpos]
        rw [Finset.sum_congr rfl hterm]
        have hpc := pathChain_sum hK s (j - 2) (by omega) τ q
        rwa [show j - 2 + 1 = j - 1 by omega] at hpc
      rw [hYsum]
      have hτsum : ∑ r ∈ Finset.range (j - 1), τ (finAdd s r) =
          -z (cycleEdgeSub K hK ⟨1, hdv⟩) 1 - z (cycleEdgeSub K hK ⟨j, by omega⟩) 0 := by
        have hsplit : ∀ r ∈ Finset.range (j - 1),
            τ (finAdd s r) =
              (if r = 0 then -z (cycleEdgeSub K hK ⟨1, hdv⟩) 1 else 0) +
              (if r = j - 2 then -z (cycleEdgeSub K hK ⟨j, by omega⟩) 0 else 0) := by
          intro r hr; rw [Finset.mem_range] at hr
          have hval : (finAdd s r).1 = 2 + r := by simp [finAdd, s, Nat.mod_eq_of_lt (by omega : 2 + r < K)]
          simp only [τ, ckSj_tau, ↓reduceIte, hval, getCK]
          have h1 : (2 + r = 2) ↔ r = 0 := by omega
          have h2 : (2 + r = j) ↔ r = j - 2 := by omega
          simp only [h1, h2]
          congr 1
          · split_ifs with h0
            · subst h0; congr 3; ext; simp [finSub, finAdd, s, Nat.mod_eq_of_lt (by omega : 1 < K),
                Nat.mod_eq_of_lt (by omega : 2 < K)]
              rw [show 2 + (K - 1) = 1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · rfl
          · split_ifs with hj2'
            · subst hj2'; have heq : finAdd s (j - 2) = ⟨j, by omega⟩ := Fin.ext (by
                simp [finAdd, s, Nat.mod_eq_of_lt (by omega : 2 + (j - 2) < K)]; omega)
              rw [heq]
            · rfl
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
            Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_range.mpr (by omega)),
            Finset.sum_ite_eq' _ (j - 2), if_pos (Finset.mem_range.mpr (by omega))]
        ring
      have hsub1 : ∀ (inst : NeZero K), @finSub K inst ⟨1, hdv⟩ 1 = ⟨0, by omega⟩ := fun _ => by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K), show 1 + (K - 1) = K by omega]
      rw [hτsum, Finset.sum_coe_sort (Finset.univ.erase (⟨1, hdv⟩ : Fin K))
            (fun k => ckSj_enc1 F K hK j hj2 hjhalf k (w k) (fun e => z e.1) 0),
          Finset.sum_erase_eq_sub (Finset.mem_univ _),
          ckSj_enc1_sum_all F K hK j hj2 hjhalf w z, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      simp only [ckSj_enc1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, getCK, Matrix.cons_val_zero, hsub1]
      ring
    · by_cases hdjp1 : d.1 = j + 1
      · rcases d with ⟨dv, hdv⟩; dsimp only at hd1 hdjp1; subst hdjp1
        let s : Fin K := finAdd ⟨j + 1, hdv⟩ 1
        have hmem_s : ∀ r ∈ Finset.range (K - j - 1), finAdd s r ∈ Finset.univ.erase (⟨j + 1, hdv⟩ : Fin K) := by
          intro r hr; rw [Finset.mem_range] at hr
          refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
          have hlast : finAdd s (K - 1) = ⟨j + 1, hdv⟩ := by
            ext; simp only [finAdd, s]; rw [Nat.mod_add_mod, show j + 1 + 1 + (K - 1) = j + 1 + K by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hdv]
          have h1 := pathPos_finAdd hK s r (by omega)
          rw [h, ← hlast, pathPos_finAdd hK s (K - 1) (by omega)] at h1; omega
        have hpos_s : ∀ r ∈ Finset.range (K - j - 1), pathPos hK s (finAdd s r) ≤ K - j - 2 := by
          intro r hr; rw [Finset.mem_range] at hr
          rw [pathPos_finAdd hK s r (by omega)]; omega
        refine ⟨fun p => ![(∑ k : ↥(Finset.univ.erase (⟨j + 1, hdv⟩ : Fin K)), p.1 k 0) -
            ∑ r ∈ Finset.range (K - j - 1), if hr : r ∈ Finset.range (K - j - 1) then
              p.2 ⟨finAdd s r, hmem_s r hr⟩
                ⟨0, by have hp := hpos_s r hr; dsimp only [s] at hp ⊢; simp [ckSj_yDim, findDropout_erase, show j ≠ 0 by omega, hp]⟩ else 0], fun ω => ?_⟩
        funext l; fin_cases l
        let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
        let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
        change (∑ k : ↥(Finset.univ.erase (⟨j + 1, hdv⟩ : Fin K)), ckSj_enc1 F K hK j hj2 hjhalf k.1 (w k.1) (fun e => z e.1) 0) -
          (∑ r ∈ Finset.range (K - j - 1), if hr : r ∈ Finset.range (K - j - 1) then
            ckSj_enc2 F K hK j hj2 hjhalf (Finset.univ.erase ⟨j + 1, hdv⟩) (finAdd s r) (fun e => z e.1)
              ⟨0, by have hp := hpos_s r hr; dsimp only [s] at hp ⊢; simp [ckSj_yDim, findDropout_erase, show j ≠ 0 by omega, hp]⟩ else 0) =
          ∑ k ∈ Finset.univ.erase (⟨j + 1, hdv⟩ : Fin K), w k 0
        let τ : Fin K → F := fun k => ckSj_tau F K hK j hj2 hjhalf ⟨j + 1, hdv⟩ k (fun e => z e.1)
        let q : Fin K → F := fun u => z (cycleEdgeSub K hK u) 2
        have hYsum : (∑ r ∈ Finset.range (K - j - 1), if hr : r ∈ Finset.range (K - j - 1) then
            ckSj_enc2 F K hK j hj2 hjhalf (Finset.univ.erase ⟨j + 1, hdv⟩) (finAdd s r) (fun e => z e.1)
              ⟨0, by have hp := hpos_s r hr; dsimp only [s] at hp ⊢; simp [ckSj_yDim, findDropout_erase, show j ≠ 0 by omega, hp]⟩ else 0) =
            ∑ r ∈ Finset.range (K - j - 1), τ (finAdd s r) := by
          have hterm : ∀ r ∈ Finset.range (K - j - 1),
              (if hr : r ∈ Finset.range (K - j - 1) then
                ckSj_enc2 F K hK j hj2 hjhalf (Finset.univ.erase ⟨j + 1, hdv⟩) (finAdd s r) (fun e => z e.1)
                  ⟨0, by have hp := hpos_s r hr; dsimp only [s] at hp ⊢; simp [ckSj_yDim, findDropout_erase, show j ≠ 0 by omega, hp]⟩ else 0) =
              τ (finAdd s r) + (if r < K - j - 2 then q (finAdd s r) else 0) -
                (if 0 < r then q (finSub (finAdd s r) 1) else 0) := fun r hr => by
            rw [dif_pos hr]
            have hpos := pathPos_finAdd hK s r (by rw [Finset.mem_range] at hr; omega)
            simp only [ckSj_enc2, ckSj_val, findDropout_erase, hd1, ↓reduceIte, getCK, τ, q]
            dsimp only [s] at hpos ⊢; rw [hpos, if_pos (by rw [Finset.mem_range] at hr; omega)]
          rw [Finset.sum_congr rfl hterm]
          have hpc := pathChain_sum hK s (K - j - 2) (by omega) τ q
          rwa [show K - j - 2 + 1 = K - j - 1 by omega] at hpc
        rw [hYsum]
        have hτsum : ∑ r ∈ Finset.range (K - j - 1), τ (finAdd s r) =
            -z (cycleEdgeSub K hK ⟨j + 1, hdv⟩) 1 + z (cycleEdgeSub K hK ⟨0, by omega⟩) 0 := by
          have hsub_s : ∀ (inst : NeZero K), @finSub K inst s 1 = ⟨j + 1, hdv⟩ := fun _ => by
            ext; simp only [finSub, finAdd, s, Nat.mod_eq_of_lt (by omega : 1 < K)]
            rw [Nat.mod_add_mod, show j + 1 + 1 + (K - 1) = j + 1 + K by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hdv]
          have hzero_at : finAdd s (K - j - 2) = ⟨0, by omega⟩ := by
            ext; simp only [finAdd, s]
            rw [Nat.mod_add_mod, show j + 1 + 1 + (K - j - 2) = K by omega, Nat.mod_self]
          have hsplit : ∀ r ∈ Finset.range (K - j - 1),
              τ (finAdd s r) =
                (if r = 0 then -z (cycleEdgeSub K hK ⟨j + 1, hdv⟩) 1 else 0) +
                (if r = K - j - 2 then z (cycleEdgeSub K hK ⟨0, by omega⟩) 0 else 0) := by
            intro r hr; rw [Finset.mem_range] at hr
            simp only [τ, ckSj_tau, hd1, ↓reduceIte, getCK]
            have h1 : (finAdd s r = s) ↔ r = 0 := by
              constructor
              · intro h; have := pathPos_finAdd hK s r (by omega)
                rw [h, show pathPos hK s s = 0 by simp [pathPos, show s.1 + (K - s.1) = K by omega]] at this; omega
              · rintro rfl; exact finAdd_zero s
            have h2 : ((finAdd s r).1 = 0) ↔ r = K - j - 2 := by
              constructor
              · intro h; have hfin : finAdd s r = finAdd s (K - j - 2) := by rw [hzero_at]; exact Fin.ext h
                exact finAdd_inj_range hK s (by omega) (by omega) hfin
              · rintro rfl; rw [hzero_at]
            change (if finAdd s r = s then _ else 0) + (if (finAdd s r).1 = 0 then _ else 0) = _
            simp only [h1, h2]
            congr 1
            · split_ifs with h0
              · subst h0; rw [finAdd_zero, hsub_s]
              · rfl
            · split_ifs with hlast
              · subst hlast; rw [hzero_at]
              · rfl
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
              Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_range.mpr (by omega)),
              Finset.sum_ite_eq' _ (K - j - 2), if_pos (Finset.mem_range.mpr (by omega))]
        have hsub_jp1 : ∀ (inst : NeZero K), @finSub K inst ⟨j + 1, hdv⟩ 1 = ⟨j, by omega⟩ := fun _ => by
          ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
          rw [show j + 1 + (K - 1) = j + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hτsum, Finset.sum_coe_sort (Finset.univ.erase (⟨j + 1, hdv⟩ : Fin K))
              (fun k => ckSj_enc1 F K hK j hj2 hjhalf k (w k) (fun e => z e.1) 0),
            Finset.sum_erase_eq_sub (Finset.mem_univ _),
            ckSj_enc1_sum_all F K hK j hj2 hjhalf w z, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
        simp only [ckSj_enc1, show j + 1 ≠ 0 by omega, hd1, show j + 1 ≠ j by omega, ↓reduceIte,
          getCK, Matrix.cons_val_zero, hsub_jp1]
        ring
      · -- `d ∉ {1, j + 1}`: all `K - 1` surviving users send along chain starting at `s = finAdd d 1`!
        let s : Fin K := finAdd d 1
        have hmem_s : ∀ r ∈ Finset.range (K - 1), finAdd s r ∈ Finset.univ.erase d := by
          intro r hr; rw [Finset.mem_range] at hr
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq
          have hlast : finAdd s (K - 1) = d := by
            ext; simp only [finAdd, s]; rw [Nat.mod_add_mod, show d.1 + 1 + (K - 1) = d.1 + K by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt d.2]
          have h1 := pathPos_finAdd hK s r (by omega)
          rw [heq, ← hlast, pathPos_finAdd hK s (K - 1) (by omega)] at h1; omega
        refine ⟨fun p => ![(∑ k : ↥(Finset.univ.erase d), p.1 k 0) -
            ∑ r ∈ Finset.range (K - 1), if hr : r ∈ Finset.range (K - 1) then
              p.2 ⟨finAdd s r, hmem_s r hr⟩
                ⟨0, by simp [ckSj_yDim, findDropout_erase, hd1, hdjp1, (Finset.mem_erase.mp (hmem_s r hr)).1]⟩ else 0], fun ω => ?_⟩
        funext l; fin_cases l
        let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
        let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
        change (∑ k : ↥(Finset.univ.erase d), ckSj_enc1 F K hK j hj2 hjhalf k.1 (w k.1) (fun e => z e.1) 0) -
          (∑ r ∈ Finset.range (K - 1), if hr : r ∈ Finset.range (K - 1) then
            ckSj_enc2 F K hK j hj2 hjhalf (Finset.univ.erase d) (finAdd s r) (fun e => z e.1)
              ⟨0, by simp [ckSj_yDim, findDropout_erase, hd1, hdjp1, (Finset.mem_erase.mp (hmem_s r hr)).1]⟩ else 0) =
          ∑ k ∈ Finset.univ.erase d, w k 0
        let τ : Fin K → F := fun k => ckSj_tau F K hK j hj2 hjhalf d k (fun e => z e.1)
        let q : Fin K → F := fun u => z (cycleEdgeSub K hK u) 2
        have hYsum : (∑ r ∈ Finset.range (K - 1), if hr : r ∈ Finset.range (K - 1) then
            ckSj_enc2 F K hK j hj2 hjhalf (Finset.univ.erase d) (finAdd s r) (fun e => z e.1)
              ⟨0, by simp [ckSj_yDim, findDropout_erase, hd1, hdjp1, (Finset.mem_erase.mp (hmem_s r hr)).1]⟩ else 0) =
            ∑ k ∈ Finset.univ.erase d, τ k := by
          have hterm : ∀ r ∈ Finset.range (K - 1),
              (if hr : r ∈ Finset.range (K - 1) then
                ckSj_enc2 F K hK j hj2 hjhalf (Finset.univ.erase d) (finAdd s r) (fun e => z e.1)
                  ⟨0, by simp [ckSj_yDim, findDropout_erase, hd1, hdjp1, (Finset.mem_erase.mp (hmem_s r hr)).1]⟩ else 0) =
              τ (finAdd s r) + (if r < K - 2 then q (finAdd s r) else 0) -
                (if 0 < r then q (finSub (finAdd s r) 1) else 0) := fun r hr => by
            rw [dif_pos hr]
            have hpos := pathPos_finAdd hK s r (by rw [Finset.mem_range] at hr; omega)
            simp only [ckSj_enc2, ckSj_val, findDropout_erase, hd1, hdjp1, ↓reduceIte, getCK, τ, q]
            rw [if_pos (Finset.mem_erase.mp (hmem_s r hr)).1]
            dsimp only [s] at hpos ⊢; rw [hpos]
          rw [Finset.sum_congr rfl hterm]
          have hpc := pathChain_sum hK s (K - 2) (by omega) τ q
          rw [show K - 2 + 1 = K - 1 by omega] at hpc
          rw [hpc, sum_range_finAdd_erase hK d τ]
        rw [hYsum]
        have hsub1 : ∀ (inst : NeZero K), @finSub K inst ⟨1, by omega⟩ 1 = ⟨0, by omega⟩ := fun _ => by
          ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K), show 1 + (K - 1) = K by omega]
        by_cases hd0 : d.1 = 0
        · rcases d with ⟨dv, hdv⟩; dsimp only at hd1 hdjp1 hd0; subst hd0
          have h1in : (⟨1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨0, hdv⟩ := by simp [Fin.ext_iff]
          have hjin : (⟨j, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨0, hdv⟩ := by simp [Fin.ext_iff]; omega
          have hlin : (⟨K - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨0, hdv⟩ := by simp [Fin.ext_iff]; omega
          have hsplit : ∀ k ∈ Finset.univ.erase (⟨0, hdv⟩ : Fin K),
              τ k = (if k = ⟨1, by omega⟩ then z (cycleEdgeSub K hK ⟨0, hdv⟩) 0 else 0) +
                    (if k = ⟨j, by omega⟩ then -z (cycleEdgeSub K hK ⟨j, by omega⟩) 0 else 0) +
                    (if k = ⟨K - 1, by omega⟩ then z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 1 else 0) := by
            intro k _
            simp only [τ, ckSj_tau, hd1, hdjp1, ↓reduceIte, getCK, Fin.ext_iff]
            congr 1; congr 1
            · split_ifs with h1
              · have hk : k = ⟨1, by omega⟩ := Fin.ext h1; rw [hk, hsub1]
              · rfl
            · split_ifs with h2
              · have hk : k = ⟨j, by omega⟩ := Fin.ext h2; rw [hk]
              · rfl
            · split_ifs with h3
              · have hk : k = ⟨K - 1, by omega⟩ := Fin.ext h3; rw [hk]
              · rfl
          have hsub0 : ∀ (inst : NeZero K), @finSub K inst ⟨0, hdv⟩ 1 = ⟨K - 1, by omega⟩ :=
            fun inst => @finSub_mk_zero_one K inst hK hdv
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_ite_eq' _ (⟨1, by omega⟩ : Fin K), if_pos h1in,
              Finset.sum_ite_eq' _ (⟨j, by omega⟩ : Fin K), if_pos hjin,
              Finset.sum_ite_eq' _ (⟨K - 1, by omega⟩ : Fin K), if_pos hlin,
              Finset.sum_coe_sort (Finset.univ.erase (⟨0, hdv⟩ : Fin K))
                (fun k => ckSj_enc1 F K hK j hj2 hjhalf k (w k) (fun e => z e.1) 0),
              Finset.sum_erase_eq_sub (Finset.mem_univ _),
              ckSj_enc1_sum_all F K hK j hj2 hjhalf w z, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
          simp only [ckSj_enc1, ↓reduceIte, getCK, Matrix.cons_val_zero, hsub0]
          ring
        · by_cases hdj : d.1 = j
          · rcases d with ⟨dv, hdv⟩; dsimp only at hd1 hdjp1 hd0 hdj; subst dv
            have h1in : (⟨1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨j, hdv⟩ := by simp [Fin.ext_iff]; omega
            have hjp1_in : (⟨j + 1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨j, hdv⟩ := by simp [Fin.ext_iff]
            have hjm1_in : (⟨j - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨j, hdv⟩ := by simp [Fin.ext_iff]; omega
            have hsub_jp1 : ∀ (inst : NeZero K), @finSub K inst ⟨j + 1, by omega⟩ 1 = ⟨j, hdv⟩ := fun _ => by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [show j + 1 + (K - 1) = j + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hdv]
            have hsub_j : ∀ (inst : NeZero K), @finSub K inst ⟨j, hdv⟩ 1 = ⟨j - 1, by omega⟩ := fun _ => by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [show j + (K - 1) = (j - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsplit : ∀ k ∈ Finset.univ.erase (⟨j, hdv⟩ : Fin K),
                τ k = (if k = ⟨1, by omega⟩ then z (cycleEdgeSub K hK ⟨0, by omega⟩) 0 else 0) +
                      (if k = ⟨j + 1, by omega⟩ then -z (cycleEdgeSub K hK ⟨j, hdv⟩) 0 else 0) +
                      (if k = ⟨j - 1, by omega⟩ then z (cycleEdgeSub K hK ⟨j - 1, by omega⟩) 1 else 0) := by
              intro k _
              simp only [τ, ckSj_tau, hd1, hdjp1, hd0, ↓reduceIte, getCK, Fin.ext_iff]
              congr 1; congr 1
              · split_ifs with h1
                · have hk : k = ⟨1, by omega⟩ := Fin.ext h1; rw [hk, hsub1]
                · rfl
              · split_ifs with h2
                · have hk : k = ⟨j + 1, by omega⟩ := Fin.ext h2; rw [hk, hsub_jp1]
                · rfl
              · split_ifs with h3
                · have hk : k = ⟨j - 1, by omega⟩ := Fin.ext h3; rw [hk]
                · rfl
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_ite_eq' _ (⟨1, by omega⟩ : Fin K), if_pos h1in,
                Finset.sum_ite_eq' _ (⟨j + 1, by omega⟩ : Fin K), if_pos hjp1_in,
                Finset.sum_ite_eq' _ (⟨j - 1, by omega⟩ : Fin K), if_pos hjm1_in,
                Finset.sum_coe_sort (Finset.univ.erase (⟨j, hdv⟩ : Fin K))
                  (fun k => ckSj_enc1 F K hK j hj2 hjhalf k (w k) (fun e => z e.1) 0),
                Finset.sum_erase_eq_sub (Finset.mem_univ _),
                ckSj_enc1_sum_all F K hK j hj2 hjhalf w z, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
            simp only [ckSj_enc1, hd0, hd1, ↓reduceIte, getCK, Matrix.cons_val_zero, hsub_j]
            ring
          · have h1in : (⟨1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by simp [Fin.ext_iff]; omega
            have hjin : (⟨j, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by simp [Fin.ext_iff]; omega
            have hdp1_in : finAdd d 1 ∈ Finset.univ.erase d := by
              refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
              have hv := pathPos_finAdd hK d 1 (by omega)
              rw [h, show pathPos hK d d = 0 by simp [pathPos, show d.1 + (K - d.1) = K by omega]] at hv; omega
            have hdm1_in : finSub d 1 ∈ Finset.univ.erase d := by
              refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
              have h2 := congrArg Fin.val h; simp only [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)] at h2
              have hdK := d.2
              by_cases h0 : d.1 = 0
              · omega
              · rw [show d.1 + (K - 1) = (d.1 - 1) + K by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at h2; omega
            have hsub_dp1 : ∀ (inst : NeZero K), @finSub K inst (finAdd d 1) 1 = d := fun _ => by
              ext; simp only [finSub, finAdd, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [Nat.mod_add_mod, show d.1 + 1 + (K - 1) = d.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt d.2]
            have hsplit : ∀ k ∈ Finset.univ.erase d,
                τ k = (if k = ⟨1, by omega⟩ then z (cycleEdgeSub K hK ⟨0, by omega⟩) 0 else 0) +
                      (if k = ⟨j, by omega⟩ then -z (cycleEdgeSub K hK ⟨j, by omega⟩) 0 else 0) +
                      (if k = finAdd d 1 then -z (cycleEdgeSub K hK d) 1 else 0) +
                      (if k = finSub d 1 then z (cycleEdgeSub K hK (finSub d 1)) 1 else 0) := by
              intro k _
              simp only [τ, ckSj_tau, hd1, hdjp1, hd0, hdj, ↓reduceIte, getCK]
              congr 1; congr 1; congr 1
              · by_cases h1 : k.1 = 1
                · have hk : k = ⟨1, by omega⟩ := Fin.ext h1; simp [h1, hk, hsub1]
                · have hk : k ≠ ⟨1, by omega⟩ := fun h => h1 (congrArg Fin.val h); simp [h1, hk]
              · by_cases h2 : k.1 = j
                · have hk : k = ⟨j, by omega⟩ := Fin.ext h2; simp [h2, hk]
                · have hk : k ≠ ⟨j, by omega⟩ := fun h => h2 (congrArg Fin.val h); simp [h2, hk]
              · split_ifs with h3
                · subst h3; rw [hsub_dp1]
                · rfl
              · split_ifs with h4
                · subst h4; rfl
                · rfl
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_ite_eq' _ (⟨1, by omega⟩ : Fin K), if_pos h1in,
                Finset.sum_ite_eq' _ (⟨j, by omega⟩ : Fin K), if_pos hjin,
                Finset.sum_ite_eq' _ (finAdd d 1), if_pos hdp1_in,
                Finset.sum_ite_eq' _ (finSub d 1), if_pos hdm1_in,
                Finset.sum_coe_sort (Finset.univ.erase d)
                  (fun k => ckSj_enc1 F K hK j hj2 hjhalf k (w k) (fun e => z e.1) 0),
                Finset.sum_erase_eq_sub (Finset.mem_univ _),
                ckSj_enc1_sum_all F K hK j hj2 hjhalf w z, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
            simp only [ckSj_enc1, hd0, hd1, hdj, hdjp1, ↓reduceIte, getCK, Matrix.cons_val_zero]
            ring

lemma ckSj_keyShift (K : ℕ) (hK : 4 ≤ K) (j : ℕ) (hj2 : 2 ≤ j) (hjhalf : j ≤ K / 2) :
    ∀ (U1 C : Finset (Fin K)) (_hU1 : K - 1 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin K → Fin 1 → F),
        (∀ c ∈ C, Δw c = 0) →
        (∀ l : Fin 1, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ Δz : ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, Fin 3 → F,
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, ckSj_enc1 F K hK j hj2 hjhalf k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ _hk : k ∈ U1, ckSj_enc2 F K hK j hj2 hjhalf U1 k (fun e => Δz e.1) = 0) := by
  haveI : NeZero K := ⟨by omega⟩
  intro U1 C hU1 hC Δw _ hsum
  have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hC)
  subst hC0; simp only [Finset.sdiff_empty] at hsum
  have hs0 := hsum 0
  -- Universal Round-1 zeroing assignment:
  --   `c0 := -∑_{t=1}^{j} Δw t 0`
  --   `cj := (∑ k, Δw k 0) + c0` (= `c0` on `A = [K]`!)
  --   `slot0 u := if u.1 = j then cj else c0`
  --   `slot1 u := if 1 ≤ u.1 ∧ u.1 < j then -c0 - ∑_{t=1}^{u.1} Δw t 0
  --               else if j + 1 ≤ u.1 then cj - ∑_{t=j+1}^{u.1} Δw t 0
  --               else 0`
  let p1 (m : ℕ) : F := ∑ t ∈ Finset.range m, if ht : t + 1 < K then Δw ⟨t + 1, ht⟩ 0 else 0
  let p2 (m : ℕ) : F := ∑ t ∈ Finset.range m, if ht : j + 1 + t < K then Δw ⟨j + 1 + t, ht⟩ 0 else 0
  let c0 : F := -p1 j
  let cj : F := (∑ k : Fin K, Δw k 0) + c0
  let slot0 : Fin K → F := fun u => if u.1 = j then cj else c0
  let slot1 : Fin K → F := fun u =>
    if 1 ≤ u.1 ∧ u.1 < j then -c0 - p1 u.1
    else if j + 1 ≤ u.1 then cj - p2 (u.1 - j)
    else 0
  have hsum_all_eq : ∑ k : Fin K, Δw k 0 = Δw ⟨0, by omega⟩ 0 + p1 j + p2 (K - 1 - j) := by
    have hsr : ∑ k : Fin K, Δw k 0 = ∑ i ∈ Finset.range K, (if h : i < K then Δw ⟨i, h⟩ 0 else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < K then Δw ⟨i, h⟩ 0 else 0) K]
      exact Finset.sum_congr rfl fun k _ => by simp [k.2]
    have hKeq : Finset.range K = Finset.range ((j + 1) + (K - 1 - j)) := by congr 1; omega
    rw [hsr, hKeq, Finset.sum_range_add, Finset.sum_range_succ']
    simp only [show 0 < K by omega, ↓reduceDIte, p1, p2]
    ring
  have hbase_enc1 : ∀ (q : Fin K → F) (k : Fin K),
      ckSj_enc1 F K hK j hj2 hjhalf k (Δw k) (fun e => mkCK hK (fun u => ![slot0 u, slot1 u, q u]) e.1) = 0 := by
    intro q k; funext l; fin_cases l
    simp only [ckSj_enc1, getCK, mkCK_cycleEdge, Pi.zero_apply, Fin.zero_eta, Matrix.cons_val_zero]
    split_ifs with h0 h1 hj hjp1
    · have hsub : finSub k 1 = ⟨K - 1, by omega⟩ := by
        rw [show k = ⟨0, by omega⟩ from Fin.ext h0]; exact finSub_mk_zero_one hK (by omega)
      have hk0 : k = ⟨0, by omega⟩ := Fin.ext h0
      rw [hsub, hk0]
      simp only [slot1, show ¬(1 ≤ K - 1 ∧ K - 1 < j) by omega, show j + 1 ≤ K - 1 by omega,
        ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 : Δw ⟨0, by omega⟩ 0 - (cj - p2 (K - 1 - j)) = 0 := by
        dsimp only [cj, c0]; linear_combination -hsum_all_eq
      simpa using h1
    · have hk1 : k = ⟨1, by omega⟩ := Fin.ext h1
      have hsub : finSub (⟨1, by omega⟩ : Fin K) 1 = ⟨0, by omega⟩ := by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K), show 1 + (K - 1) = K by omega]
      rw [hk1, hsub]
      simp only [slot0, slot1, p1, Finset.sum_range_one, show (0 : ℕ) ≠ j by omega,
        show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) < j by omega, show (0 + 1 : ℕ) < K by omega,
        true_and, ↓reduceIte, ↓reduceDIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, show (⟨0 + 1, by omega⟩ : Fin K) = ⟨1, by omega⟩ from rfl]
      ring
    · have hkj : k = ⟨j, by omega⟩ := Fin.ext hj
      have hprev : finSub (⟨j, by omega⟩ : Fin K) 1 = ⟨j - 1, by omega⟩ := by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
        rw [show j + (K - 1) = (j - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hkj, hprev]
      simp only [slot1, show 1 ≤ j - 1 ∧ j - 1 < j by omega, true_and, ↓reduceIte,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      have hr : Finset.range j = Finset.range ((j - 1) + 1) := by congr 1; omega
      simp only [c0, p1, hr, Finset.sum_range_succ, show j - 1 + 1 < K by omega, ↓reduceDIte,
        show (⟨j - 1 + 1, by omega⟩ : Fin K) = ⟨j, by omega⟩ from Fin.ext (by dsimp; omega)]
      ring
    · have hkjp1 : k = ⟨j + 1, by omega⟩ := Fin.ext hjp1
      have hprev : finSub (⟨j + 1, by omega⟩ : Fin K) 1 = ⟨j, by omega⟩ := by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
        rw [show j + 1 + (K - 1) = j + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hkjp1, hprev]
      simp only [slot0, slot1, p2, show ¬(1 ≤ j + 1 ∧ j + 1 < j) by omega, show j + 1 ≤ j + 1 from le_rfl,
        show j + 1 - j = 1 by omega, Finset.sum_range_one, show j + 1 + 0 < K by omega,
        true_and, false_and, ↓reduceIte, ↓reduceDIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, show (⟨j + 1 + 0, by omega⟩ : Fin K) = ⟨j + 1, by omega⟩ from rfl]
      ring
    · have hkK := k.2
      have hprev : finSub k 1 = ⟨k.1 - 1, by omega⟩ := by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
        rw [show k.1 + (K - 1) = (k.1 - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hprev]
      by_cases hltj : k.1 < j
      · simp only [slot1, show 1 ≤ k.1 ∧ k.1 < j by omega, show 1 ≤ k.1 - 1 ∧ k.1 - 1 < j by omega,
          true_and, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hr : Finset.range k.1 = Finset.range ((k.1 - 1) + 1) := by congr 1; omega
        simp only [p1, hr, Finset.sum_range_succ, show k.1 - 1 + 1 < K by omega, ↓reduceDIte,
          show (⟨k.1 - 1 + 1, by omega⟩ : Fin K) = k from Fin.ext (by dsimp; omega)]
        ring
      · simp only [slot1, show ¬(1 ≤ k.1 ∧ k.1 < j) by omega, show ¬(1 ≤ k.1 - 1 ∧ k.1 - 1 < j) by omega,
          show j + 1 ≤ k.1 by omega, show j + 1 ≤ k.1 - 1 by omega,
          true_and, false_and, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hr : Finset.range (k.1 - j) = Finset.range ((k.1 - 1 - j) + 1) := by congr 1; omega
        simp only [p2, hr, Finset.sum_range_succ, show j + 1 + (k.1 - 1 - j) < K by omega, ↓reduceDIte,
          show (⟨j + 1 + (k.1 - 1 - j), by omega⟩ : Fin K) = k from Fin.ext (by dsimp; omega)]
        ring
  rcases finset_card_ge_pred_cases U1 hU1 with rfl | ⟨d, rfl⟩
  · -- `U1 = univ`: `cj = c0` by `hs0`, so `slot0` is constant and `Y_k = c0 - c0 = 0`!
    have hconst : ∀ u : Fin K, slot0 u = c0 := fun u => by
      simp only [slot0]; split_ifs
      · dsimp only [cj]; rw [hs0, zero_add]
      · rfl
    refine ⟨mkCK hK (fun u => ![slot0 u, slot1 u, 0]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
      hbase_enc1 0, fun k _ => ?_⟩
    funext l
    simp [ckSj_enc2, ckSj_val, findDropout_univ, getCK, mkCK_cycleEdge, hconst]
  · -- Dropout `U1 = univ.erase d`:
    let f0 (u : Fin K) : Fin 3 → F := ![slot0 u, slot1 u, 0]
    let τ : Fin K → F := fun k => ckSj_tau F K hK j hj2 hjhalf d k (fun e => mkCK hK f0 e.1)
    have hτ_indep : ∀ (q : Fin K → F) (k : Fin K),
        ckSj_tau F K hK j hj2 hjhalf d k (fun e => mkCK hK (fun u => ![slot0 u, slot1 u, q u]) e.1) = τ k := by
      intro q k; simp only [τ, ckSj_tau, getCK, mkCK_cycleEdge, f0]; rfl
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hs0
    by_cases hd1 : d.1 = 1
    · rcases d with ⟨dv, hdv⟩; dsimp only at hd1; subst hd1
      let s : Fin K := ⟨2, by omega⟩
      have hτsum0 : ∑ r ∈ Finset.range (j - 2 + 1), τ (finAdd s r) = 0 := by
        rw [show j - 2 + 1 = j - 1 by omega]
        have hsplit : ∀ r ∈ Finset.range (j - 1),
            τ (finAdd s r) =
              (if r = 0 then -slot1 ⟨1, hdv⟩ else 0) +
              (if r = j - 2 then -slot0 ⟨j, by omega⟩ else 0) := by
          intro r hr; rw [Finset.mem_range] at hr
          have hval : (finAdd s r).1 = 2 + r := by simp [finAdd, s, Nat.mod_eq_of_lt (by omega : 2 + r < K)]
          simp only [τ, ckSj_tau, ↓reduceIte, hval, getCK, mkCK_cycleEdge, f0, Matrix.cons_val_zero, Matrix.cons_val_one]
          have h1 : (2 + r = 2) ↔ r = 0 := by omega
          have h2 : (2 + r = j) ↔ r = j - 2 := by omega
          simp only [h1, h2]
          congr 1
          · split_ifs with h0
            · subst h0; congr 2; ext; simp [finSub, finAdd, s, Nat.mod_eq_of_lt (by omega : 1 < K),
                Nat.mod_eq_of_lt (by omega : 2 < K)]
              rw [show 2 + (K - 1) = 1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · rfl
          · split_ifs with hj2'
            · subst hj2'; have heq : finAdd s (j - 2) = ⟨j, by omega⟩ := Fin.ext (by
                simp [finAdd, s, Nat.mod_eq_of_lt (by omega : 2 + (j - 2) < K)]; omega)
              rw [heq]
            · rfl
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
            Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_range.mpr (by omega)),
            Finset.sum_ite_eq' _ (j - 2), if_pos (Finset.mem_range.mpr (by omega))]
        simp only [slot0, slot1, show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) < j by omega, true_and, ↓reduceIte,
          p1, Finset.sum_range_one, show (0 + 1 : ℕ) < K by omega, ↓reduceDIte,
          show (⟨0 + 1, by omega⟩ : Fin K) = ⟨1, hdv⟩ from rfl, cj]
        linear_combination -hs0
      let q : Fin K → F := fun u =>
        let r := pathPos hK s u
        if r < j - 2 then -(∑ t ∈ Finset.range (r + 1), τ (finAdd s t)) else 0
      have hpc := pathChain_zero_of_sum_zero hK s (j - 2) (by omega) τ hτsum0
      refine ⟨mkCK hK (fun u => ![slot0 u, slot1 u, q u]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
        hbase_enc1 q, fun k _ => ?_⟩
      funext l
      simp only [ckSj_enc2, ckSj_val, findDropout_erase, ↓reduceIte, Pi.zero_apply]
      by_cases hk : 2 ≤ k.1 ∧ k.1 ≤ j
      · rw [if_pos hk]
        simp only [hτ_indep q k, getCK, mkCK_cycleEdge, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        have hrle : pathPos hK s k ≤ j - 2 := by
          simp only [pathPos, s]; rw [show k.1 + (K - 2) = (k.1 - 2) + K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hzero := hpc (pathPos hK s k) hrle
        dsimp only at hzero; rw [finAdd_pathPos hK s k] at hzero
        dsimp only [q, s] at hzero ⊢; exact hzero
      · rw [if_neg hk]
    · by_cases hdjp1 : d.1 = j + 1
      · rcases d with ⟨dv, hdv⟩; dsimp only at hd1 hdjp1; subst hdjp1
        let s : Fin K := finAdd ⟨j + 1, hdv⟩ 1
        have hτsum0 : ∑ r ∈ Finset.range (K - j - 2 + 1), τ (finAdd s r) = 0 := by
          rw [show K - j - 2 + 1 = K - j - 1 by omega]
          have hsub_s : ∀ (inst : NeZero K), @finSub K inst s 1 = ⟨j + 1, hdv⟩ := fun _ => by
            ext; simp only [finSub, finAdd, s, Nat.mod_eq_of_lt (by omega : 1 < K)]
            rw [Nat.mod_add_mod, show j + 1 + 1 + (K - 1) = j + 1 + K by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hdv]
          have hzero_at : finAdd s (K - j - 2) = ⟨0, by omega⟩ := by
            ext; simp only [finAdd, s]
            rw [Nat.mod_add_mod, show j + 1 + 1 + (K - j - 2) = K by omega, Nat.mod_self]
          have hsplit : ∀ r ∈ Finset.range (K - j - 1),
              τ (finAdd s r) =
                (if r = 0 then -slot1 ⟨j + 1, hdv⟩ else 0) +
                (if r = K - j - 2 then slot0 ⟨0, by omega⟩ else 0) := by
            intro r hr; rw [Finset.mem_range] at hr
            simp only [τ, ckSj_tau, hd1, ↓reduceIte, getCK, mkCK_cycleEdge, f0, Matrix.cons_val_zero, Matrix.cons_val_one]
            have h1 : (finAdd s r = s) ↔ r = 0 := by
              constructor
              · intro h; have := pathPos_finAdd hK s r (by omega)
                rw [h, show pathPos hK s s = 0 by simp [pathPos, show s.1 + (K - s.1) = K by omega]] at this; omega
              · rintro rfl; exact finAdd_zero s
            have h2 : ((finAdd s r).1 = 0) ↔ r = K - j - 2 := by
              constructor
              · intro h; have hfin : finAdd s r = finAdd s (K - j - 2) := by rw [hzero_at]; exact Fin.ext h
                exact finAdd_inj_range hK s (by omega) (by omega) hfin
              · rintro rfl; rw [hzero_at]
            change (if finAdd s r = s then _ else 0) + (if (finAdd s r).1 = 0 then _ else 0) = _
            simp only [h1, h2]
            congr 1
            · split_ifs with h0
              · subst h0; rw [finAdd_zero, hsub_s]
              · rfl
            · split_ifs with hlast
              · subst hlast; rw [hzero_at]
              · rfl
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
              Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_range.mpr (by omega)),
              Finset.sum_ite_eq' _ (K - j - 2), if_pos (Finset.mem_range.mpr (by omega))]
          simp only [slot0, slot1, show (0 : ℕ) ≠ j by omega, show ¬(1 ≤ j + 1 ∧ j + 1 < j) by omega,
            le_refl, ↓reduceIte, show j + 1 - j = 1 by omega, p2, Finset.sum_range_one,
            Nat.add_zero, show j + 1 < K by omega, ↓reduceDIte, cj]
          linear_combination -hs0
        let q : Fin K → F := fun u =>
          let r := pathPos hK s u
          if r < K - j - 2 then -(∑ t ∈ Finset.range (r + 1), τ (finAdd s t)) else 0
        have hpc := pathChain_zero_of_sum_zero hK s (K - j - 2) (by omega) τ hτsum0
        refine ⟨mkCK hK (fun u => ![slot0 u, slot1 u, q u]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
          hbase_enc1 q, fun k _ => ?_⟩
        funext l
        simp only [ckSj_enc2, ckSj_val, findDropout_erase, hd1, ↓reduceIte, Pi.zero_apply]
        by_cases hk : pathPos hK s k ≤ K - j - 2
        · dsimp only [s] at hk; rw [if_pos hk]
          simp only [hτ_indep q k, getCK, mkCK_cycleEdge, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          have hzero := hpc (pathPos hK s k) hk
          dsimp only at hzero; rw [finAdd_pathPos hK s k] at hzero
          dsimp only [q, s] at hzero ⊢; exact hzero
        · dsimp only [s] at hk; rw [if_neg hk]
      · -- `d ∉ {1, j + 1}`: chain of length `K - 2` starting at `s = finAdd d 1`!
        let s : Fin K := finAdd d 1
        have hτsum0 : ∑ r ∈ Finset.range (K - 2 + 1), τ (finAdd s r) = 0 := by
          rw [show K - 2 + 1 = K - 1 by omega, sum_range_finAdd_erase hK d τ]
          -- Notice: `∑_{k ≠ d} τ k = (c0 - cj) - M_d(slot0, slot1) = (c0 - cj) + Δw d 0 = -(∑ k, Δw k 0) + Δw d 0 = -hs0 = 0`!
          have hsub1 : ∀ (inst : NeZero K), @finSub K inst ⟨1, by omega⟩ 1 = ⟨0, by omega⟩ := fun _ => by
            ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K), show 1 + (K - 1) = K by omega]
          by_cases hd0 : d.1 = 0
          · rcases d with ⟨dv, hdv⟩; dsimp only at hd1 hdjp1 hd0; subst hd0
            have h1in : (⟨1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨0, hdv⟩ := by simp [Fin.ext_iff]
            have hjin : (⟨j, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨0, hdv⟩ := by simp [Fin.ext_iff]; omega
            have hlin : (⟨K - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨0, hdv⟩ := by simp [Fin.ext_iff]; omega
            have hsplit : ∀ k ∈ Finset.univ.erase (⟨0, hdv⟩ : Fin K),
                τ k = (if k = ⟨1, by omega⟩ then slot0 ⟨0, hdv⟩ else 0) +
                      (if k = ⟨j, by omega⟩ then -slot0 ⟨j, by omega⟩ else 0) +
                      (if k = ⟨K - 1, by omega⟩ then slot1 ⟨K - 1, by omega⟩ else 0) := by
              intro k _
              simp only [τ, ckSj_tau, hd1, hdjp1, ↓reduceIte, getCK, mkCK_cycleEdge, f0,
                Matrix.cons_val_zero, Matrix.cons_val_one, Fin.ext_iff]
              congr 1; congr 1
              · split_ifs with h1
                · have hk : k = ⟨1, by omega⟩ := Fin.ext h1; rw [hk, hsub1]
                · rfl
              · split_ifs with h2
                · have hk : k = ⟨j, by omega⟩ := Fin.ext h2; rw [hk]
                · rfl
              · split_ifs with h3
                · have hk : k = ⟨K - 1, by omega⟩ := Fin.ext h3; rw [hk]
                · rfl
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_ite_eq' _ (⟨1, by omega⟩ : Fin K), if_pos h1in,
                Finset.sum_ite_eq' _ (⟨j, by omega⟩ : Fin K), if_pos hjin,
                Finset.sum_ite_eq' _ (⟨K - 1, by omega⟩ : Fin K), if_pos hlin]
            simp only [slot0, slot1, show (0 : ℕ) ≠ j by omega, show ¬(1 ≤ K - 1 ∧ K - 1 < j) by omega,
              show j + 1 ≤ K - 1 by omega, ↓reduceIte, cj, c0]
            linear_combination hsum_all_eq - hs0
          · by_cases hdj : d.1 = j
            · rcases d with ⟨dv, hdv⟩; dsimp only at hd1 hdjp1 hd0 hdj; subst dv
              have h1in : (⟨1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨j, hdv⟩ := by simp [Fin.ext_iff]; omega
              have hjp1_in : (⟨j + 1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨j, hdv⟩ := by simp [Fin.ext_iff]
              have hjm1_in : (⟨j - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨j, hdv⟩ := by simp [Fin.ext_iff]; omega
              have hsub_jp1 : ∀ (inst : NeZero K), @finSub K inst ⟨j + 1, by omega⟩ 1 = ⟨j, hdv⟩ := fun _ => by
                ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
                rw [show j + 1 + (K - 1) = j + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hdv]
              have hsplit : ∀ k ∈ Finset.univ.erase (⟨j, hdv⟩ : Fin K),
                  τ k = (if k = ⟨1, by omega⟩ then slot0 ⟨0, by omega⟩ else 0) +
                        (if k = ⟨j + 1, by omega⟩ then -slot0 ⟨j, hdv⟩ else 0) +
                        (if k = ⟨j - 1, by omega⟩ then slot1 ⟨j - 1, by omega⟩ else 0) := by
                intro k _
                simp only [τ, ckSj_tau, hd1, hdjp1, hd0, ↓reduceIte, getCK, mkCK_cycleEdge, f0,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Fin.ext_iff]
                congr 1; congr 1
                · split_ifs with h1
                  · have hk : k = ⟨1, by omega⟩ := Fin.ext h1; rw [hk, hsub1]
                  · rfl
                · split_ifs with h2
                  · have hk : k = ⟨j + 1, by omega⟩ := Fin.ext h2; rw [hk, hsub_jp1]
                  · rfl
                · split_ifs with h3
                  · have hk : k = ⟨j - 1, by omega⟩ := Fin.ext h3; rw [hk]
                  · rfl
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
                  Finset.sum_ite_eq' _ (⟨1, by omega⟩ : Fin K), if_pos h1in,
                  Finset.sum_ite_eq' _ (⟨j + 1, by omega⟩ : Fin K), if_pos hjp1_in,
                  Finset.sum_ite_eq' _ (⟨j - 1, by omega⟩ : Fin K), if_pos hjm1_in]
              simp only [slot0, slot1, show (0 : ℕ) ≠ j by omega, show 1 ≤ j - 1 ∧ j - 1 < j by omega,
                true_and, ↓reduceIte, cj]
              have hp : p1 j = p1 (j - 1) + Δw ⟨j, hdv⟩ 0 := by
                have hr : Finset.range j = Finset.range ((j - 1) + 1) := by congr 1; omega
                simp only [p1, hr, Finset.sum_range_succ, show j - 1 + 1 < K by omega, ↓reduceDIte,
                  show (⟨j - 1 + 1, by omega⟩ : Fin K) = ⟨j, hdv⟩ from Fin.ext (by dsimp; omega)]
              dsimp only [c0]; linear_combination hp - hs0
            · have h1in : (⟨1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by simp [Fin.ext_iff]; omega
              have hjin : (⟨j, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by simp [Fin.ext_iff]; omega
              have hdp1_in : finAdd d 1 ∈ Finset.univ.erase d := by
                refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
                have hv := pathPos_finAdd hK d 1 (by omega)
                rw [h, show pathPos hK d d = 0 by simp [pathPos, show d.1 + (K - d.1) = K by omega]] at hv; omega
              have hdm1_in : finSub d 1 ∈ Finset.univ.erase d := by
                refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
                have h2 := congrArg Fin.val h; simp only [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)] at h2
                have hdK := d.2
                rw [show d.1 + (K - 1) = (d.1 - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
              have hsub_dp1 : ∀ (inst : NeZero K), @finSub K inst (finAdd d 1) 1 = d := fun _ => by
                ext; simp only [finSub, finAdd, Nat.mod_eq_of_lt (by omega : 1 < K)]
                rw [Nat.mod_add_mod, show d.1 + 1 + (K - 1) = d.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt d.2]
              have hsplit : ∀ k ∈ Finset.univ.erase d,
                  τ k = (if k = ⟨1, by omega⟩ then slot0 ⟨0, by omega⟩ else 0) +
                        (if k = ⟨j, by omega⟩ then -slot0 ⟨j, by omega⟩ else 0) +
                        (if k = finAdd d 1 then -slot1 d else 0) +
                        (if k = finSub d 1 then slot1 (finSub d 1) else 0) := by
                intro k _
                simp only [τ, ckSj_tau, hd1, hdjp1, hd0, hdj, ↓reduceIte, getCK, mkCK_cycleEdge, f0,
                  Matrix.cons_val_zero, Matrix.cons_val_one]
                congr 1; congr 1; congr 1
                · by_cases h1 : k.1 = 1
                  · have hk : k = ⟨1, by omega⟩ := Fin.ext h1; simp [h1, hk, hsub1]
                  · have hk : k ≠ ⟨1, by omega⟩ := fun h => h1 (congrArg Fin.val h); simp [h1, hk]
                · by_cases h2 : k.1 = j
                  · have hk : k = ⟨j, by omega⟩ := Fin.ext h2; simp [h2, hk]
                  · have hk : k ≠ ⟨j, by omega⟩ := fun h => h2 (congrArg Fin.val h); simp [h2, hk]
                · split_ifs with h3
                  · subst h3; rw [hsub_dp1]
                  · rfl
                · split_ifs with h4
                  · subst h4; rfl
                  · rfl
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
                  Finset.sum_ite_eq' _ (⟨1, by omega⟩ : Fin K), if_pos h1in,
                  Finset.sum_ite_eq' _ (⟨j, by omega⟩ : Fin K), if_pos hjin,
                  Finset.sum_ite_eq' _ (finAdd d 1), if_pos hdp1_in,
                  Finset.sum_ite_eq' _ (finSub d 1), if_pos hdm1_in]
              have hdK := d.2
              have hprev_d : finSub d 1 = ⟨d.1 - 1, by omega⟩ := by
                ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
                rw [show d.1 + (K - 1) = (d.1 - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hprev_d]
              simp only [slot0, show (0 : ℕ) ≠ j by omega, ↓reduceIte, cj]
              by_cases hdlt : d.1 < j
              · simp only [slot1, show 1 ≤ d.1 ∧ d.1 < j by omega, show 1 ≤ d.1 - 1 ∧ d.1 - 1 < j by omega,
                  true_and, ↓reduceIte]
                have hp : p1 d.1 = p1 (d.1 - 1) + Δw d 0 := by
                  have hr : Finset.range d.1 = Finset.range ((d.1 - 1) + 1) := by congr 1; omega
                  simp only [p1, hr, Finset.sum_range_succ, show d.1 - 1 + 1 < K by omega, ↓reduceDIte,
                    show (⟨d.1 - 1 + 1, by omega⟩ : Fin K) = d from Fin.ext (by dsimp; omega)]
                linear_combination hp - hs0
              · simp only [slot1, show ¬(1 ≤ d.1 ∧ d.1 < j) by omega, show ¬(1 ≤ d.1 - 1 ∧ d.1 - 1 < j) by omega,
                  show j + 1 ≤ d.1 by omega, show j + 1 ≤ d.1 - 1 by omega, true_and, false_and, ↓reduceIte]
                have hp : p2 (d.1 - j) = p2 (d.1 - 1 - j) + Δw d 0 := by
                  have hr : Finset.range (d.1 - j) = Finset.range ((d.1 - 1 - j) + 1) := by congr 1; omega
                  simp only [p2, hr, Finset.sum_range_succ, show j + 1 + (d.1 - 1 - j) < K by omega, ↓reduceDIte,
                    show (⟨j + 1 + (d.1 - 1 - j), by omega⟩ : Fin K) = d from Fin.ext (by dsimp; omega)]
                linear_combination hp - hs0
        let q : Fin K → F := fun u =>
          let r := pathPos hK s u
          if r < K - 2 then -(∑ t ∈ Finset.range (r + 1), τ (finAdd s t)) else 0
        have hpc := pathChain_zero_of_sum_zero hK s (K - 2) (by omega) τ hτsum0
        refine ⟨mkCK hK (fun u => ![slot0 u, slot1 u, q u]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
          hbase_enc1 q, fun k hk => ?_⟩
        funext l
        have hkd : k ≠ d := (Finset.mem_erase.mp hk).1
        simp only [ckSj_enc2, ckSj_val, findDropout_erase, hd1, hdjp1, ↓reduceIte, Pi.zero_apply]
        rw [if_pos hkd]
        simp only [hτ_indep q k, getCK, mkCK_cycleEdge, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        have hrle : pathPos hK s k ≤ K - 2 := by
          have hlt := pathPos_lt hK s k
          by_contra hgt
          have hpos : pathPos hK s k = K - 1 := by omega
          have hlast : finAdd s (K - 1) = d := by
            ext; simp only [finAdd, s]; rw [Nat.mod_add_mod, show d.1 + 1 + (K - 1) = d.1 + K by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt d.2]
          have := finAdd_pathPos hK s k
          rw [hpos, hlast] at this; exact hkd this.symm
        have hzero := hpc (pathPos hK s k) hrle
        dsimp only at hzero; rw [finAdd_pathPos hK s k] at hzero
        dsimp only [q, s] at hzero ⊢; exact hzero

/-- Exact dihedral `yDim` of `ckSj` on `U1 = univ`: `2 * K`. -/
lemma ckSj_dihedral_yDim_univ (K : ℕ) (hK : 4 ≤ K) (j : ℕ) (hj2 : 2 ≤ j) (hjhalf : j ≤ K / 2)
    (hU1 : K - 1 ≤ (Finset.univ : Finset (Fin K)).card) (k : Fin K) :
    ((ckSj F K hK j hj2 hjhalf).dihedralSymm K hK).yDim Finset.univ hU1 k = 2 * K := by
  rw [dihedralSymm_yDim_univ K hK (ckSj F K hK j hj2 hjhalf) hU1 k]
  simp [ckSj_yDim, findDropout_univ]

/-- Exact dihedral `yDim` of `ckSj` on any dropout `U1 = univ.erase d` at any distance `1 ≤ r < K`:
    `2 * K - (2 + (if r = j then 1 else 0) + (if r = K - j then 1 else 0))`. -/
lemma ckSj_dihedral_yDim_erase (K : ℕ) (hK : 4 ≤ K) (j : ℕ) (hj2 : 2 ≤ j) (hjhalf : j ≤ K / 2)
    (d : Fin K) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < K) :
    haveI : NeZero K := ⟨by omega⟩
    have hU1 : K - 1 ≤ (Finset.univ.erase d).card := by simp
    ((ckSj F K hK j hj2 hjhalf).dihedralSymm K hK).yDim (Finset.univ.erase d) hU1 (finAdd d r) =
      2 * K - (2 + (if r = j then 1 else 0) + (if r = K - j then 1 else 0)) := by
  haveI : NeZero K := ⟨by omega⟩
  have hU1 : ∀ x : Fin K, K - 1 ≤ (Finset.univ.erase x).card := fun x => by simp
  dsimp only; rw [dihedralSymm_yDim_erase K hK (ckSj F K hK j hj2 hjhalf) d r hr1 hr2]
  have hterm : ∀ d' : Fin K,
      (ckSj F K hK j hj2 hjhalf).yDim (Finset.univ.erase d') (hU1 d') (finAdd d' r) +
      (ckSj F K hK j hj2 hjhalf).yDim (Finset.univ.erase d') (hU1 d') (finSub d' r) =
      if d' = ⟨1, by omega⟩ then (if r ≤ j - 1 then 1 else 0) + (if K - r ≤ j - 1 then 1 else 0)
      else if d' = ⟨j + 1, by omega⟩ then (if r ≤ K - j - 1 then 1 else 0) + (if K - r ≤ K - j - 1 then 1 else 0)
      else 2 := by
    intro d'
    have hne_add : finAdd d' r ≠ d' := by
      intro heq; have h1 := pathPos_finAdd hK d' r hr2
      rw [heq, show pathPos hK d' d' = 0 by simp [pathPos, show d'.1 + (K - d'.1) = K by omega]] at h1; omega
    have hne_sub : finSub d' r ≠ d' := by
      intro heq; have h2 := congrArg Fin.val heq
      simp only [finSub, Nat.mod_eq_of_lt hr2] at h2
      by_cases hle : d'.1 < r
      · rw [Nat.mod_eq_of_lt (by omega : d'.1 + (K - r) < K)] at h2; omega
      · rw [show d'.1 + (K - r) = (d'.1 - r) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
    by_cases h1 : d' = ⟨1, by omega⟩
    · subst h1
      simp only [ckSj_yDim, findDropout_erase, ↓reduceIte, finAdd, finSub, Nat.mod_eq_of_lt hr2]
      have hA : (2 ≤ (1 + r) % K ∧ (1 + r) % K ≤ j) ↔ r ≤ j - 1 := by
        by_cases hlt : 1 + r < K
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hEq : 1 + r = K := by omega
          rw [hEq, Nat.mod_self]; omega
      have hB : (2 ≤ (1 + (K - r)) % K ∧ (1 + (K - r)) % K ≤ j) ↔ K - r ≤ j - 1 := by
        by_cases hlt : 1 + (K - r) < K
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hEq : 1 + (K - r) = K := by omega
          rw [hEq, Nat.mod_self]; omega
      simp only [hA, hB]
    · by_cases hjp1 : d' = ⟨j + 1, by omega⟩
      · subst hjp1
        have hjp1_ne1 : (⟨j + 1, by omega⟩ : Fin K).1 ≠ 1 := by dsimp; omega
        simp only [ckSj_yDim, findDropout_erase, hjp1_ne1, ↓reduceIte, h1]
        have hposA : pathPos hK (finAdd ⟨j + 1, by omega⟩ 1) (finAdd ⟨j + 1, by omega⟩ r) = r - 1 := by
          have h1' : finAdd (⟨j + 1, by omega⟩ : Fin K) r = finAdd (finAdd ⟨j + 1, by omega⟩ 1) (r - 1) := by
            ext; simp only [finAdd]; rw [Nat.mod_add_mod, show j + 1 + 1 + (r - 1) = j + 1 + r by omega]
          rw [h1', pathPos_finAdd hK _ (r - 1) (by omega)]
        have hposB : pathPos hK (finAdd ⟨j + 1, by omega⟩ 1) (finSub ⟨j + 1, by omega⟩ r) = K - r - 1 := by
          have h1' : finSub (⟨j + 1, by omega⟩ : Fin K) r = finAdd (finAdd ⟨j + 1, by omega⟩ 1) (K - r - 1) := by
            ext; simp only [finSub, finAdd, Nat.mod_eq_of_lt hr2]
            rw [Nat.mod_add_mod, show j + 1 + 1 + (K - r - 1) = j + 1 + (K - r) by omega]
          rw [h1', pathPos_finAdd hK _ (K - r - 1) (by omega)]
        rw [hposA, hposB]
        have hA : (r - 1 ≤ K - j - 2) ↔ r ≤ K - j - 1 := by omega
        have hB : (K - r - 1 ≤ K - j - 2) ↔ K - r ≤ K - j - 1 := by omega
        simp only [hA, hB]
      · have hd1 : d'.1 ≠ 1 := fun h => h1 (Fin.ext h)
        have hdjp1 : d'.1 ≠ j + 1 := fun h => hjp1 (Fin.ext h)
        simp only [ckSj_yDim, findDropout_erase, hd1, hdjp1, h1, hjp1, ↓reduceIte]
        rw [if_pos hne_add, if_pos hne_sub]
  rw [Finset.sum_congr rfl (fun d' _ => hterm d')]
  let S2 : Finset (Fin K) := (Finset.univ.erase ⟨1, by omega⟩).erase ⟨j + 1, by omega⟩
  have hjp1_m : (⟨j + 1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨1, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨1, by omega⟩ : Fin K)),
      ← Finset.add_sum_erase (Finset.univ.erase _) _ hjp1_m]
  simp only [↓reduceIte, show (⟨j + 1, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff]; omega]
  have hrest : ∑ x ∈ S2,
      (if x = ⟨1, by omega⟩ then (if r ≤ j - 1 then 1 else 0) + (if K - r ≤ j - 1 then 1 else 0)
       else if x = ⟨j + 1, by omega⟩ then (if r ≤ K - j - 1 then 1 else 0) + (if K - r ≤ K - j - 1 then 1 else 0)
       else 2) = 2 * (K - 2) := by
    have hcongr : ∀ x ∈ S2,
        (if x = ⟨1, by omega⟩ then (if r ≤ j - 1 then 1 else 0) + (if K - r ≤ j - 1 then 1 else 0)
         else if x = ⟨j + 1, by omega⟩ then (if r ≤ K - j - 1 then 1 else 0) + (if K - r ≤ K - j - 1 then 1 else 0)
         else 2) = 2 := by
      intro x hx; simp only [S2, Finset.mem_erase, Finset.mem_univ, and_true] at hx
      simp only [hx.1, hx.2, ↓reduceIte]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    have hcard : S2.card = K - 2 := by
      dsimp only [S2]
      rw [Finset.card_erase_of_mem hjp1_m, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]; omega
    rw [hcard]; ring
  change _ + (_ + ∑ x ∈ S2, _) = _
  rw [hrest]
  split_ifs <;> omega

end CKSj

-- ============================================================================
-- Section 2: Parametric All-Field `C_K` (`K ≥ 4`) Theorem & Unified Theorem 9
-- ============================================================================

section GeneralCycleTheorem

/-- **Theorem 9 Part 1b (All-field `C_K`, `K ≥ 4`):** For every `K ≥ 4` and every finite field `F`,
    mixing `K` copies of `dihedralSymm ckP1Edge` with `K - 3` copies of the `(K - 1)`-layer
    two-component block (`ckP0` + `ckSj`, `2 ≤ j ≤ K / 2`) achieves
    `(1, (K^2 - 4K + 5)/(K^2 - 3K + 3)) ∈ CommCapacityRegion (cycleGraph K hK) (K - 1) 0`. -/
theorem thm_ck_all_field (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (K : ℕ) (hK : 4 ≤ K) :
    ((1 : ℝ), (((K : ℝ) ^ 2 - 4 * K + 5) / ((K : ℝ) ^ 2 - 3 * K + 3))) ∈
      CommCapacityRegion (Hypergraph.cycleGraph K hK) (K - 1) 0 := by
  haveI : NeZero K := ⟨by omega⟩
  -- For each `idx : Fin (K - 1)` (`m := idx.1 + 1 ∈ {1, ..., K - 1}`), pick `ckP0` if `j = 1`, else `ckSj`!
  let twoComp (idx : Fin (K - 1)) : LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0 :=
    let m := idx.1 + 1
    let j := min m (K - m)
    if hj : 2 ≤ j then
      (ckSj F K hK j hj (by have := idx.2; omega)).dihedralSymm K hK
    else
      (ckP0 F K hK).dihedralSymm K hK
  let fam : (Fin K) ⊕ (Fin (K - 3) × Fin (K - 1)) → LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0 :=
    fun x => match x with
    | Sum.inl _ => (ckP1Edge F K hK).dihedralSymm K hK
    | Sum.inr (_, idx) => twoComp idx
  have htwo_L : ∀ idx : Fin (K - 1), (twoComp idx).L = 2 * K := fun idx => by
    dsimp only [twoComp]; split_ifs <;> simp
  have htwo_xDim : ∀ (idx : Fin (K - 1)) (k : Fin K), (twoComp idx).xDim k = 2 * K := fun idx k => by
    dsimp only [twoComp]; split_ifs with hj
    · simpa using LinearSecAgg.dihedralSymm_xDim_const K hK (ckSj F K hK _ hj _) 1 (fun _ => rfl) k
    · simpa using LinearSecAgg.dihedralSymm_xDim_const K hK (ckP0 F K hK) 1 (fun _ => rfl) k
  have hL_eq_raw : ∑ x : (Fin K) ⊕ (Fin (K - 3) × Fin (K - 1)), (fam x).L =
      2 * K * (K + (K - 3) * (K - 1)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [fam, LinearSecAgg.dihedralSymm_L, ckP1Edge, mul_one, htwo_L, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hLpos : 0 < ∑ x : (Fin K) ⊕ (Fin (K - 3) × Fin (K - 1)), (fam x).L := by
    rw [hL_eq_raw]; positivity
  let S : LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0 := LinearSecAgg.directSum fam hLpos
  have hdec : S.toSecAggScheme.IsDecodable :=
    LinearSecAgg.directSum_isDecodable fam hLpos fun x => match x with
      | Sum.inl _ => LinearSecAgg.dihedralSymm_isDecodable K hK (ckP1Edge F K hK) (ckP1Edge_dec F K hK)
      | Sum.inr (_, idx) => by
          dsimp only [fam, twoComp]
          by_cases hj : 2 ≤ min (idx.1 + 1) (K - (idx.1 + 1))
          · rw [dif_pos hj]
            exact LinearSecAgg.dihedralSymm_isDecodable K hK (ckSj F K hK _ hj _) (ckSj_dec F K hK _ hj _)
          · rw [dif_neg hj]
            exact LinearSecAgg.dihedralSymm_isDecodable K hK (ckP0 F K hK) (ckP0_dec F K hK)
  have hsec : S.toSecAggScheme.IsSecure :=
    LinearSecAgg.directSum_isSecure fam hLpos fun x => match x with
      | Sum.inl _ => LinearSecAgg.dihedralSymm_isSecure K hK (ckP1Edge F K hK) (ckP1Edge_keyShift F K hK)
      | Sum.inr (_, idx) => by
          change _
          have htwo_sec : ∀ (idx' : Fin (K - 1)),
              ∀ (U1 C : Finset (Fin K)) (hU1 : K - 1 ≤ U1.card), C.card ≤ 0 →
                ∀ (Δw : Fin K → Fin (twoComp idx').L → F), (∀ k ∈ C, Δw k = 0) →
                  (∀ l, ∑ k ∈ U1 \ C, Δw k l = 0) →
                  ∃ Δz : ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, Fin ((twoComp idx').keyDim e) → F,
                    (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
                    (∀ k : Fin K, (twoComp idx').enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
                    (∀ k : Fin K, ∀ hk : k ∈ U1, (twoComp idx').enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) := by
            intro idx'
            by_cases hj : 2 ≤ min (idx'.1 + 1) (K - (idx'.1 + 1))
            · have heq : twoComp idx' = (ckSj F K hK (min (idx'.1 + 1) (K - (idx'.1 + 1))) hj (by have := idx'.2; omega)).dihedralSymm K hK := by
                dsimp only [twoComp]; exact dif_pos hj
              rw [heq]
              exact LinearSecAgg.dihedralSymm_isSecure K hK (ckSj F K hK _ hj _) (ckSj_keyShift F K hK _ hj _)
            · have heq : twoComp idx' = (ckP0 F K hK).dihedralSymm K hK := by
                dsimp only [twoComp]; exact dif_neg hj
              rw [heq]
              exact LinearSecAgg.dihedralSymm_isSecure K hK (ckP0 F K hK) (ckP0_keyShift F K hK)
          exact htwo_sec idx
  have hL_eq : S.L = 2 * K * (K + (K - 3) * (K - 1)) := hL_eq_raw
  have hX_eq : ∀ k : Fin K, S.xDim k = 2 * K * (K + (K - 3) * (K - 1)) := fun k => by
    change ∑ x, (fam x).xDim k = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hp1 : ((ckP1Edge F K hK).dihedralSymm K hK).xDim k = 2 * K := by
      simpa using LinearSecAgg.dihedralSymm_xDim_const K hK (ckP1Edge F K hK) 1 (fun _ => rfl) k
    simp only [fam, hp1, htwo_xDim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hY_le : ∀ (U1 : Finset (Fin K)) (hU1 : K - 1 ≤ U1.card) (k : Fin K), k ∈ U1 →
      S.yDim U1 hU1 k ≤ 2 * K * (2 + (K - 3) * (K - 1)) := by
    intro U1 hU1 k hk
    change ∑ x, (fam x).yDim U1 hU1 k ≤ _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rcases finset_card_ge_pred_cases U1 hU1 with rfl | ⟨d, rfl⟩
    · have h1 : ((ckP1Edge F K hK).dihedralSymm K hK).yDim Finset.univ hU1 k = 4 :=
        ckP1Edge_dihedral_yDim_univ F K hK hU1 k
      have h2 : ∀ idx : Fin (K - 1), (twoComp idx).yDim Finset.univ hU1 k = 2 * K := fun idx => by
        dsimp only [twoComp]; split_ifs with hj
        · exact ckSj_dihedral_yDim_univ F K hK _ hj _ hU1 k
        · exact ckP0_dihedral_yDim_univ F K hK hU1 k
      simp only [fam, h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hEq : K * 4 + (K - 3) * ((K - 1) * (2 * K)) = 2 * K * (2 + (K - 3) * (K - 1)) := by ring
      omega
    · have hkd : k ≠ d := (Finset.mem_erase.mp hk).1
      let r : ℕ := pathPos hK d k
      have hr1 : 1 ≤ r := by
        by_contra h0; have hr0 : r = 0 := by omega
        have := finAdd_pathPos hK d k; rw [show pathPos hK d k = 0 from hr0, finAdd_zero] at this
        exact hkd this.symm
      have hr2 : r < K := pathPos_lt hK d k
      have hkr : k = finAdd d r := (finAdd_pathPos hK d k).symm
      rw [hkr]
      have h1 : ((ckP1Edge F K hK).dihedralSymm K hK).yDim (Finset.univ.erase d) hU1 (finAdd d r) = 2 * K - 2 :=
        ckP1Edge_dihedral_yDim_erase F K hK d r hr1 hr2
      have h2_each : ∀ idx : Fin (K - 1),
          (twoComp idx).yDim (Finset.univ.erase d) hU1 (finAdd d r) =
            2 * K - 2 - (if r = idx.1 + 1 then 1 else 0) - (if r = K - (idx.1 + 1) then 1 else 0) := fun idx => by
        have hidx := idx.2
        dsimp only [twoComp]
        by_cases hj : 2 ≤ min (idx.1 + 1) (K - (idx.1 + 1))
        · rw [dif_pos hj, ckSj_dihedral_yDim_erase F K hK _ hj _ d r hr1 hr2]
          by_cases hle : idx.1 + 1 ≤ K - (idx.1 + 1)
          · have hmin : min (idx.1 + 1) (K - (idx.1 + 1)) = idx.1 + 1 := min_eq_left hle
            rw [hmin]; split_ifs <;> omega
          · have hmin : min (idx.1 + 1) (K - (idx.1 + 1)) = K - (idx.1 + 1) := min_eq_right (by omega)
            rw [hmin, show K - (K - (idx.1 + 1)) = idx.1 + 1 by omega]; split_ifs <;> omega
        · rw [dif_neg hj, ckP0_dihedral_yDim_erase F K hK d r hr1 hr2]
          have h1or : idx.1 + 1 = 1 ∨ idx.1 + 1 = K - 1 := by omega
          rcases h1or with h_eq | h_eq
          · rw [h_eq]; split_ifs <;> omega
          · rw [h_eq, show K - (K - 1) = 1 by omega]; split_ifs <;> omega
      -- Sum `h2_each` over `idx : Fin (K - 1)`: equals `2 * K * (K - 2)`!
      have h2_sum : ∑ idx : Fin (K - 1), (twoComp idx).yDim (Finset.univ.erase d) hU1 (finAdd d r) =
          2 * K * (K - 2) := by
        have hadd : ∀ idx : Fin (K - 1),
            (twoComp idx).yDim (Finset.univ.erase d) hU1 (finAdd d r) +
              ((if r = idx.1 + 1 then 1 else 0) + (if r = K - (idx.1 + 1) then 1 else 0)) = 2 * K - 2 := fun idx => by
          rw [h2_each idx]; split_ifs <;> omega
        have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (K - 1)))) rfl (fun idx _ => hadd idx)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
        have hhit1 : ∑ idx : Fin (K - 1), (if r = idx.1 + 1 then 1 else 0) = 1 := by
          have hrew : ∀ idx : Fin (K - 1), (if r = idx.1 + 1 then 1 else 0) =
              if idx = ⟨r - 1, by omega⟩ then 1 else 0 := fun idx => by
            simp only [Fin.ext_iff]; by_cases h : r = idx.1 + 1
            · rw [if_pos h, if_pos (by omega)]
            · rw [if_neg h, if_neg (by omega)]
          rw [Finset.sum_congr rfl (fun idx _ => hrew idx)]; simp
        have hhit2 : ∑ idx : Fin (K - 1), (if r = K - (idx.1 + 1) then 1 else 0) = 1 := by
          have hrew : ∀ idx : Fin (K - 1), (if r = K - (idx.1 + 1) then 1 else 0) =
              if idx = ⟨K - r - 1, by omega⟩ then 1 else 0 := fun idx => by
            have := idx.2
            simp only [Fin.ext_iff]; by_cases h : r = K - (idx.1 + 1)
            · rw [if_pos h, if_pos (by omega)]
            · rw [if_neg h, if_neg (by omega)]
          rw [Finset.sum_congr rfl (fun idx _ => hrew idx)]; simp
        rw [hhit1, hhit2] at htot
        have hEq : (K - 1) * (2 * K - 2) = 2 * K * (K - 2) + 2 := by
          zify [show 1 ≤ K by omega, show 2 ≤ K by omega, show 2 ≤ 2 * K by omega]; ring
        omega
      simp only [fam, h1, h2_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hEq : K * (2 * K - 2) + (K - 3) * (2 * K * (K - 2)) = 2 * K * (2 + (K - 3) * (K - 1)) := by
        zify [show 1 ≤ K by omega, show 2 ≤ K by omega, show 3 ≤ K by omega, show 2 ≤ 2 * K by omega]; ring
      omega
  have hvalid : S.toSecAggScheme.IsValid := ⟨hdec, hsec⟩
  have hach : S.toSecAggScheme.AchievesRates (1 : ℝ)
      (((K : ℝ) ^ 2 - 4 * K + 5) / ((K : ℝ) ^ 2 - 3 * K + 3))
      (fun e => (S.keyDim e : ℝ) / (S.L : ℝ)) := by
    refine S.achievesRates_of_valid hvalid (fun k => ?_) (fun U1 hU1 k hk => ?_) (fun _ => le_rfl)
    · rw [hX_eq k, hL_eq]
      have hne : ((2 * K * (K + (K - 3) * (K - 1)) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (show 0 < 2 * K * (K + (K - 3) * (K - 1)) by positivity).ne'
      exact (div_self hne).le
    · rw [hL_eq]
      have hLcast : ((2 * K * (K + (K - 3) * (K - 1)) : ℕ) : ℝ) =
          (2 * (K : ℝ)) * ((K : ℝ) ^ 2 - 3 * K + 3) := by
        have h3 : 3 ≤ K := by omega
        have h1 : 1 ≤ K := by omega
        push_cast [Nat.cast_sub h3, Nat.cast_sub h1]; ring
      have hYcast : ((2 * K * (2 + (K - 3) * (K - 1)) : ℕ) : ℝ) =
          (2 * (K : ℝ)) * ((K : ℝ) ^ 2 - 4 * K + 5) := by
        have h3 : 3 ≤ K := by omega
        have h1 : 1 ≤ K := by omega
        push_cast [Nat.cast_sub h3, Nat.cast_sub h1]; ring
      have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
      have hden_pos : (0 : ℝ) < (K : ℝ) ^ 2 - 3 * K + 3 := by
        have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        nlinarith
      calc (S.yDim U1 hU1 k : ℝ) / ((2 * K * (K + (K - 3) * (K - 1)) : ℕ) : ℝ)
          ≤ ((2 * K * (2 + (K - 3) * (K - 1)) : ℕ) : ℝ) / ((2 * K * (K + (K - 3) * (K - 1)) : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hY_le U1 hU1 k hk) (by positivity)
        _ = ((2 * (K : ℝ)) * ((K : ℝ) ^ 2 - 4 * K + 5)) / ((2 * (K : ℝ)) * ((K : ℝ) ^ 2 - 3 * K + 3)) := by
            rw [hLcast, hYcast]
        _ = ((K : ℝ) ^ 2 - 4 * K + 5) / ((K : ℝ) ^ 2 - 3 * K + 3) :=
            mul_div_mul_left _ _ (ne_of_gt h2K_pos)
  exact subset_closure ⟨S.toSecAggScheme, fun e => (S.keyDim e : ℝ) / (S.L : ℝ), hach⟩

/-- **Theorem 9 Part 1 (`thm_c5_k4e_part1`):** Cycle achievability on `C_5` and all `C_K` (`K ≥ 4`):
    1. On `C_5` (`U = 4, T = 0`), over every finite field `F` with `char(F) ≠ 2`,
       `(1, 51/73) ∈ CommCapacityRegion c5Graph 4 0`.
    2. On `C_K` (`K ≥ 4`, `U = K - 1, T = 0`), over every finite field `F`,
       `(1, (K^2 - 4K + 5)/(K^2 - 3K + 3)) ∈ CommCapacityRegion (cycleGraph K hK) (K - 1) 0`.
    3. For every `K ≥ 4` and every finite field `F`, `ckP1Edge` (`P_1edge_miracle`) is valid
       on `C_K` with `A = [K]` dihedral Round-2 rate `2 / K` and uniform dropout rate `(K - 1) / K`. -/
theorem thm_c5_k4e_part1 :
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [NeZero (2 : F)],
      ((1 : ℝ), (51 / 73 : ℝ)) ∈ CommCapacityRegion c5Graph 4 0) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (K : ℕ) (hK : 4 ≤ K),
      ((1 : ℝ), (((K : ℝ) ^ 2 - 4 * K + 5) / ((K : ℝ) ^ 2 - 3 * K + 3))) ∈
        CommCapacityRegion (Hypergraph.cycleGraph K hK) (K - 1) 0) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (K : ℕ) (hK : 4 ≤ K),
      let S := (ckP1Edge F K hK).dihedralSymm K hK
      S.toSecAggScheme.IsValid ∧
      S.L = 2 * K ∧
      (∀ (hU1 : K - 1 ≤ (Finset.univ : Finset (Fin K)).card) (k : Fin K), S.yDim Finset.univ hU1 k = 4)) := by
  refine ⟨fun F _ _ _ _ => thm_c5_51_73 F, fun F _ _ _ K hK => thm_ck_all_field F K hK,
    fun F _ _ _ K hK => ?_⟩
  refine ⟨⟨LinearSecAgg.isDecodable_of_decoder _
      (LinearSecAgg.dihedralSymm_isDecodable K hK _ (ckP1Edge_dec F K hK)),
    LinearSecAgg.isSecure_of_keyShift _
      (LinearSecAgg.dihedralSymm_isSecure K hK _ (ckP1Edge_keyShift F K hK))⟩,
    by simp, fun hU1 k => ckP1Edge_dihedral_yDim_univ F K hK hU1 k⟩

/-- **Theorem 9 (`thm:c5-k4e`, full unified statement):** Combines Parts 1, 2, and 3:
    1. Part 1: Cycle achievability on `C_5` (`(1, 51/73)` over `char ≠ 2`) and all `C_K` (`K ≥ 4`,
       `(1, (K^2 - 4K + 5)/(K^2 - 3K + 3))` over every finite field `F`, plus `P_1edge_miracle`).
    2. Part 2: `K_4 - e` (diamond) converses (`R1 ≥ 1`, `R2 ≥ 1/3`, `R1 + 3 R2 ≥ 5/2`,
       `R1 + 2 R2 ≥ 2`) and exact achievability of `(1, 1/2)` (all fields), `(3/2, 1/3)`
       (`char ≠ 2`), and `(5/3, 1/3)` (all fields).
    3. Part 3: Universal `R_2 = 1/3` zero-noise theorem, `K_4 - e` rigidity at `(4/3, 1/3)`,
       characteristic-dependent `char ≠ 2` Round-1 leak obstruction, and `F_2` `(4,4,4,4)` `L = 3`
       size-3 pass / `A = [4]` rank-17 < 18 obstruction. -/
theorem thm_c5_k4e :
    -- Part 1: C_5 (1, 51/73) over char ≠ 2, C_K all-field (1, (K^2-4K+5)/(K^2-3K+3)), P_1edge_miracle
    ((∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [NeZero (2 : F)],
        ((1 : ℝ), (51 / 73 : ℝ)) ∈ CommCapacityRegion c5Graph 4 0) ∧
     (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (K : ℕ) (hK : 4 ≤ K),
        ((1 : ℝ), (((K : ℝ) ^ 2 - 4 * K + 5) / ((K : ℝ) ^ 2 - 3 * K + 3))) ∈
          CommCapacityRegion (Hypergraph.cycleGraph K hK) (K - 1) 0) ∧
     (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (K : ℕ) (hK : 4 ≤ K),
        let S := (ckP1Edge F K hK).dihedralSymm K hK
        S.toSecAggScheme.IsValid ∧
        S.L = 2 * K ∧
        (∀ (hU1 : K - 1 ≤ (Finset.univ : Finset (Fin K)).card) (k : Fin K), S.yDim Finset.univ hU1 k = 4))) ∧
    -- Part 2: K_4 - e converses and all-field / char ≠ 2 achievability corners
    ((∀ (sch : SecAggScheme diamondGraph 3 0) {R1 R2 : ℝ} {Re : ↥diamondGraph.edges → ℝ},
        sch.AchievesRates R1 R2 Re →
        1 ≤ R1 ∧ (1 : ℝ) / 3 ≤ R2 ∧ 2 ≤ R1 + 2 * R2 ∧
        ∀ j : Fin 4, 1 ≤ Re (dEdge ⟨j.1, by omega⟩) ∧
          2 ≤ Re (dEdge ⟨j.1, by omega⟩) + Re (dEdge 4) + R2) ∧
     (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        (diamondCorner1 F).toSecAggScheme.AchievesRates 1 ((1 : ℝ) / 2) (fun _ => 1)) ∧
     (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [NeZero (2 : F)],
        ∃ Re : ↥diamondGraph.edges → ℝ,
          (diamondCorner2_charNe2 F).toSecAggScheme.AchievesRates ((3 : ℝ) / 2) ((1 : ℝ) / 3) Re) ∧
     (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        ∃ Re : ↥diamondGraph.edges → ℝ,
          (diamondCorner2_4545 F).toSecAggScheme.AchievesRates ((5 : ℝ) / 3) ((1 : ℝ) / 3) Re) ∧
     ((1 : ℝ), (1 : ℝ) / 2) ∈ CommCapacityRegion diamondGraph 3 0 ∧
     ((3 : ℝ) / 2, (1 : ℝ) / 3) ∈ CommCapacityRegion diamondGraph 3 0 ∧
     ((5 : ℝ) / 3, (1 : ℝ) / 3) ∈ CommCapacityRegion diamondGraph 3 0) ∧
    -- Part 3: R_2 = 1/3 zero-noise, K_4 - e rigidity, char ≠ 2 canonical leak, F_2 A=[4] rank obstruction
    ((∀ {H : Hypergraph 4} (sch : SecAggScheme H 3 0) (_ : sch.IsValid)
        {R1 : ℝ} {Re : ↥H.edges → ℝ} (_ : sch.AchievesRates R1 (1 / 3 : ℝ) Re),
        ∀ (A : Finset (Fin 4)) (hA : 3 ≤ A.card),
          HqCond sch.q sch.dist (sch.YSet A A hA Finset.Subset.rfl)
            (fun ω => (sch.XSet A ω, sch.Sigma A ω)) = 0) ∧
     (∀ (sch : SecAggScheme diamondGraph 3 0) (_ : sch.IsValid)
        {Re : ↥diamondGraph.edges → ℝ} (_ : sch.AchievesRates (4 / 3 : ℝ) (1 / 3 : ℝ) Re),
        Hq sch.q sch.dist (sch.X 0) = (4 / 3 : ℝ) * sch.L ∧
        HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 0)) = Hq sch.q sch.dist (sch.X 0) ∧
        HqCond sch.q sch.dist (sch.X 0) (sch.Z (dEdge 3)) = Hq sch.q sch.dist (sch.X 0) ∧
        HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 0) ω)) = (2 / 3 : ℝ) * sch.L ∧
        HqCond sch.q sch.dist (sch.X 0) (fun ω => (sch.W 0 ω, sch.Z (dEdge 3) ω)) = (2 / 3 : ℝ) * sch.L ∧
        HqCond sch.q sch.dist (sch.X 1) (fun ω => (sch.X 0 ω, sch.X 2 ω)) = Hq sch.q sch.dist (sch.X 1) ∧
        HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 1) ω)) = (sch.L : ℝ) ∧
        HqCond sch.q sch.dist (sch.W 1) (fun ω => (sch.X 1 ω, sch.Z (dEdge 0) ω)) = (sch.L : ℝ)) ∧
     (∀ (F : Type) [Field F] [NeZero (2 : F)] (μ1 ν1 μ3 ν3 α0 α1 α3 β0 β1 β3 : F),
        (∀ I : DiamondCanonicalInputs F,
          ∃ r_e12_e23 : F,
            ∀ I' : DiamondCanonicalInputs F,
              I'.bp2 = I.bp2 → I'.r12 = I.r12 → I'.cp2 = I.cp2 → I'.r23 = I.r23 →
              α0 * diamondCanonX1 μ1 ν1 I' 0 + α1 * diamondCanonX1 μ1 ν1 I' 1 + α3 * diamondCanonX1 μ1 ν1 I' 3 +
              β0 * diamondCanonX3 μ3 ν3 I' 0 + β1 * diamondCanonX3 μ3 ν3 I' 1 + β3 * diamondCanonX3 μ3 ν3 I' 3 =
              I'.w 1 2 + I'.w 3 2 + r_e12_e23) →
        ∃ γ : F, ∃ I : DiamondCanonicalInputs F,
          (diamondCanonX2 I 1 + diamondCanonX2 I 3) +
          γ⁻¹ * (diamondCanonX0 I 1 + diamondCanonX0 I 3) -
          (diamondCanonX1 μ1 ν1 I 3 - diamondCanonX1 μ1 ν1 I 0) -
          (diamondCanonX3 μ3 ν3 I 3 - diamondCanonX3 μ3 ν3 I 0) ≠ 0) ∧
     (Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (Matrix.transpose dF2_MX))) = 15 ∧
      Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (Matrix.transpose dF2_MXZ))) = 15 ∧
      Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (Matrix.transpose dF2_MXS))) = 18 ∧
      (∀ u : Fin 4, Nat.card {v : Fin 15 → ZMod 2 // v ∈ dF2_T4 ⊓ dF2_Zu u ∧ v ≠ 0} = ![1, 3, 1, 3] u))) :=
  ⟨thm_c5_k4e_part1, thm_c5_k4e_part2, thm_c5_k4e_part3⟩

end GeneralCycleTheorem

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
