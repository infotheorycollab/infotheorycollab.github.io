import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.CKCyclesCapacity

/-!
# Theorem 9 Part 1 (Two-Component `C_K` Layers `ckP0`, `ckSj`, All-Field `C_K` Achievability, and Full Unified Theorem 9)

This module completes Theorem 9 (`thm:c5-k4e`) of the manuscript:
1. All-field `C_K` (`K ≥ 4`) base layer `ckP0` (`j = 1`) with dihedral `A = [K]` send count `2K`
   and dropout send count `2K - (2 + 1_{r=1} + 1_{r=K-1})`.
2. All-field `C_K` (`K ≥ 4`, `2 ≤ j ≤ K / 2`) base layer `ckSj` with dihedral `A = [K]` send count `2K`
   and dropout send count `2K - (2 + 1_{r=j} + 1_{r=K-j})`.
3. `thm_ck_all_field`: mixing `K` copies of `dihedralSymm ckP1Edge` with `(K - 3)` copies of the
   `(K - 1)`-layer weighted combination of `ckP0` and `ckSj` (`2 ≤ j ≤ K / 2`) achieves
   `((1 : ℝ), ((K^2 - 4*K + 5 : ℝ) / (K^2 - 3*K + 3 : ℝ))) ∈ CommCapacityRegion (cycleGraph K hK) (K - 1) 0`
   over every finite field `F` and every `K ≥ 4`.
4. `thm_c5_k4e_part1` and unified `thm_c5_k4e` combining Parts 1, 2, and 3 of Theorem 9.
-/

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

open scoped BigOperators

-- ============================================================================
-- Section 1: All-Field `C_K` (`K ≥ 4`) Base Layer `ckP0` (`j = 1`)
-- ============================================================================

section CKP0

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- Active-sender specification for `ckP0` (`K ≥ 4`):
    - `U1 = univ`: all `K` users send
    - `U1 = univ.erase 0`: only `K - 1` sends
    - `U1 = univ.erase 1`: `{2, ..., K - 1}` send (`K - 2` users)
    - `U1 = univ.erase (K - 2)`: `{0, ..., K - 3}` send (`K - 2` users)
    - all other dropouts `d`: all `K - 1` surviving users send -/
def ckP0_yDim (K : ℕ) (_hK : 4 ≤ K) (U1 : Finset (Fin K)) (k : Fin K) : ℕ :=
  match findDropout U1 with
  | none => 1
  | some d =>
    if d.1 = 0 then if k.1 = K - 1 then 1 else 0
    else if d.1 = 1 then if 2 ≤ k.1 then 1 else 0
    else if d.1 = K - 2 then if k.1 ≤ K - 3 then 1 else 0
    else if k ≠ d then 1 else 0

/-- Round-1 masks of `ckP0` (`keyDim = 3`: slot 0 = `c_i`, slot 1 = `z_1..z_{K-3}, a`, slot 2 = `q_i`):
    `M_0 = a - c_{K-1}`, `M_1 = z_1`, `M_t = z_t - z_{t-1}` (`2 ≤ t ≤ K - 3`),
    `M_{K-2} = c_{K-2} - z_{K-3}`, `M_{K-1} = -a`. -/
def ckP0_enc1 (K : ℕ) (hK : 4 ≤ K) (k : Fin K) (w : Fin 1 → F)
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin 3 → F) : Fin 1 → F :=
  haveI : NeZero K := ⟨by omega⟩
  if k.1 = 0 then
    ![w 0 + getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1 - getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0]
  else if k.1 = 1 then
    ![w 0 + getCK hK z k (mem_cycleEdge_left hK k) 1]
  else if k.1 = K - 2 then
    ![w 0 + getCK hK z k (mem_cycleEdge_left hK k) 0 - getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1]
  else if k.1 = K - 1 then
    ![w 0 - getCK hK z k (mem_cycleEdge_left hK k) 1]
  else
    ![w 0 + getCK hK z k (mem_cycleEdge_left hK k) 1 - getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1]

/-- Local Round-2 target `τ_k` of `ckP0` for dropout `d` (`1 ≤ d < K`). -/
def ckP0_tau (K : ℕ) (hK : 4 ≤ K) (d k : Fin K)
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin 3 → F) : F :=
  haveI : NeZero K := ⟨by omega⟩
  if d.1 = 1 then
    (if k.1 = 2 then -getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1 else 0) +
    (if k.1 = K - 1 then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 - getCK hK z k (mem_cycleEdge_left hK k) 0 else 0)
  else if d.1 = K - 2 then
    (if k.1 = 0 then -getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 else 0) +
    (if k.1 = K - 3 then getCK hK z k (mem_cycleEdge_left hK k) 1 else 0)
  else if d.1 = K - 1 then
    (if k.1 = 0 then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1 - getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 else 0) +
    (if k.1 = K - 2 then getCK hK z k (mem_cycleEdge_left hK k) 0 else 0)
  else
    (if k.1 = d.1 + 1 then -getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1 else 0) +
    (if k.1 = K - 1 then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 - getCK hK z k (mem_cycleEdge_left hK k) 0 else 0) +
    (if k.1 = d.1 - 1 then getCK hK z k (mem_cycleEdge_left hK k) 1 else 0)

/-- Non-dependent scalar Round-2 value of `ckP0`. -/
def ckP0_val (K : ℕ) (hK : 4 ≤ K) (U1 : Finset (Fin K)) (k : Fin K)
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin 3 → F) : F :=
  haveI : NeZero K := ⟨by omega⟩
  match findDropout U1 with
  | none =>
    getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 - getCK hK z k (mem_cycleEdge_left hK k) 0
  | some d =>
    if d.1 = 0 then
      if k.1 = K - 1 then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 - getCK hK z k (mem_cycleEdge_left hK k) 1 else 0
    else if d.1 = 1 then
      if 2 ≤ k.1 then
        let r := pathPos hK ⟨2, by omega⟩ k
        ckP0_tau F K hK d k z +
          (if r < K - 3 then getCK hK z k (mem_cycleEdge_left hK k) 2 else 0) -
          (if 0 < r then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 2 else 0)
      else 0
    else if d.1 = K - 2 then
      if k.1 ≤ K - 3 then
        let r := pathPos hK ⟨0, by omega⟩ k
        ckP0_tau F K hK d k z +
          (if r < K - 3 then getCK hK z k (mem_cycleEdge_left hK k) 2 else 0) -
          (if 0 < r then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 2 else 0)
      else 0
    else if k ≠ d then
      let r := pathPos hK (finAdd d 1) k
      ckP0_tau F K hK d k z +
        (if r < K - 2 then getCK hK z k (mem_cycleEdge_left hK k) 2 else 0) -
        (if 0 < r then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 2 else 0)
    else 0

def ckP0_enc2 (K : ℕ) (hK : 4 ≤ K) (U1 : Finset (Fin K)) (k : Fin K)
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin 3 → F) :
    Fin (ckP0_yDim K hK U1 k) → F :=
  fun _ => ckP0_val F K hK U1 k z

abbrev ckP0 (K : ℕ) (hK : 4 ≤ K) : LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0 where
  L := 1
  hL := by omega
  xDim := fun _ => 1
  yDim := fun U1 _ k => ckP0_yDim K hK U1 k
  keyDim := fun _ => 3
  enc1 := ckP0_enc1 F K hK
  enc1_add := fun k w1 w2 z1 z2 => by
    funext l; fin_cases l
    simp only [ckP0_enc1, Pi.add_apply, getCK]
    split_ifs <;> (simp; ring)
  enc2 := fun U1 _ k _ _ z => ckP0_enc2 F K hK U1 k z
  enc2_add := fun U1 _ k _ _ _ z1 z2 => by
    funext _; simp only [ckP0_enc2, ckP0_val, Pi.add_apply]
    have htau_add : ∀ d : Fin K, ckP0_tau F K hK d k (z1 + z2) =
        ckP0_tau F K hK d k z1 + ckP0_tau F K hK d k z2 := fun d => by
      simp only [ckP0_tau, getCK, Pi.add_apply]
      by_cases h1 : d.1 = 1
      · simp only [h1, ↓reduceIte]; split_ifs <;> ring
      · simp only [h1, ↓reduceIte]
        by_cases h2 : d.1 = K - 2
        · simp only [h2, ↓reduceIte]; split_ifs <;> ring
        · simp only [h2, ↓reduceIte]
          by_cases h3 : d.1 = K - 1 <;> simp only [h3, ↓reduceIte] <;> split_ifs <;> ring
    cases findDropout U1 with
    | none => simp only [getCK, Pi.add_apply]; ring
    | some d =>
      dsimp only; split_ifs <;> (try simp only [htau_add d, getCK, Pi.add_apply]) <;> ring

/-- Exact Round-1 mask sum of `ckP0` over all `K` users: `∑ M_k = c_{K-2} - c_{K-1}`. -/
lemma ckP0_enc1_sum_all (K : ℕ) (hK : 4 ≤ K) (w : Fin K → Fin 1 → F)
    (z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F) :
    ∑ k : Fin K, ckP0_enc1 F K hK k (w k) (fun e => z e.1) 0 =
      (∑ k : Fin K, w k 0) + z (cycleEdgeSub K hK ⟨K - 2, by omega⟩) 0 - z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 := by
  haveI : NeZero K := ⟨by omega⟩
  let m : Fin K → F := fun k =>
    if k.1 = 0 then z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 1 - z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0
    else if k.1 = 1 then z (cycleEdgeSub K hK k) 1
    else if k.1 = K - 2 then z (cycleEdgeSub K hK k) 0 - z (cycleEdgeSub K hK (finSub k 1)) 1
    else if k.1 = K - 1 then -z (cycleEdgeSub K hK k) 1
    else z (cycleEdgeSub K hK k) 1 - z (cycleEdgeSub K hK (finSub k 1)) 1
  have hrew : ∀ k : Fin K, ckP0_enc1 F K hK k (w k) (fun e => z e.1) 0 = w k 0 + m k := by
    intro k; simp only [ckP0_enc1, m, getCK]
    split_ifs with h0 h1 h2 h3
    · have hsub_k : finSub k 1 = ⟨K - 1, by omega⟩ := by
        rw [show k = ⟨0, by omega⟩ from Fin.ext h0]; exact finSub_mk_zero_one hK (by omega)
      rw [hsub_k]; simp [Matrix.cons_val_zero]; ring
    · simp [Matrix.cons_val_zero]
    · simp [Matrix.cons_val_zero]; ring
    · simp [Matrix.cons_val_zero]; ring
    · simp [Matrix.cons_val_zero]; ring
  simp_rw [hrew, Finset.sum_add_distrib]
  suffices hm : ∑ k : Fin K, m k = z (cycleEdgeSub K hK ⟨K - 2, by omega⟩) 0 - z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 by
    rw [hm]; ring
  have hsr : ∑ k : Fin K, m k = ∑ i ∈ Finset.range K, (if h : i < K then m ⟨i, h⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < K then m ⟨i, h⟩ else 0) K]
    exact Finset.sum_congr rfl fun k _ => by simp [k.2]
  rw [hsr]
  have hsplit : ∑ i ∈ Finset.range K, (if h : i < K then m ⟨i, h⟩ else 0) =
      m ⟨0, by omega⟩ + (∑ i ∈ Finset.range (K - 3), (if h : i + 1 < K then m ⟨i + 1, h⟩ else 0)) +
      m ⟨K - 2, by omega⟩ + m ⟨K - 1, by omega⟩ := by
    have h1 : Finset.range K = Finset.range ((K - 1) + 1) := by congr 1; omega
    have h2 : Finset.range (K - 1) = Finset.range ((K - 2) + 1) := by congr 1; omega
    have h3 : Finset.range (K - 2) = Finset.range ((K - 3) + 1) := by congr 1; omega
    rw [h1, Finset.sum_range_succ, h2, Finset.sum_range_succ, h3, Finset.sum_range_succ']
    simp [show 0 < K by omega, show K - 2 < K by omega, show K - 1 < K by omega]; ring
  rw [hsplit]
  have htel : ∀ (n : ℕ) (_hn1 : 1 ≤ n) (hnK : n ≤ K - 3),
      ∑ i ∈ Finset.range n, (if h : i + 1 < K then m ⟨i + 1, h⟩ else 0) =
        z (cycleEdgeSub K hK ⟨n, by omega⟩) 1 := by
    intro n hn1 hnK
    induction n with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; simp [m, show (1 : ℕ) < K by omega]
      · rw [Finset.sum_range_succ, ih (by omega) (by omega)]
        have hrK : r + 1 < K := by omega
        rw [dif_pos hrK]
        simp only [m, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega,
          show r + 1 ≠ K - 2 by omega, show r + 1 ≠ K - 1 by omega, ↓reduceIte]
        have hprev : finSub (⟨r + 1, hrK⟩ : Fin K) 1 = ⟨r, by omega⟩ := by
          ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
          rw [show r + 1 + (K - 1) = r + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprev]; ring
  rw [htel (K - 3) (by omega) le_rfl]
  have hprev2 : finSub (⟨K - 2, by omega⟩ : Fin K) 1 = ⟨K - 3, by omega⟩ := by
    ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
    rw [show K - 2 + (K - 1) = (K - 3) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [m, show K - 2 ≠ 0 by omega, show K - 2 ≠ 1 by omega, show K - 1 ≠ 0 by omega,
    show K - 1 ≠ 1 by omega, show K - 1 ≠ K - 2 by omega, ↓reduceIte, hprev2]
  ring

/-- Helper: telescoping sum of `c_{k-1} - c_k` over all `k : Fin K` vanishes. -/
lemma cycle_diff_sum_zero {K : ℕ} [NeZero K] (hK : 4 ≤ K) (c : Fin K → F) :
    ∑ k : Fin K, (c (finSub k 1) - c k) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hbij : Function.Bijective (fun k : Fin K => finSub k 1) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro a b hab
    have h1 := congrArg (fun x => finAdd x 1) hab
    have hinv : ∀ x : Fin K, finAdd (finSub x 1) 1 = x := fun x => by
      ext; simp only [finAdd, finSub]
      rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod,
        show x.1 + (K - 1) + 1 = x.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
    rwa [hinv a, hinv b] at h1
  have hcomp := Equiv.sum_comp (Equiv.ofBijective _ hbij) c
  dsimp only [Equiv.ofBijective, Equiv.coe_fn_mk] at hcomp
  rw [hcomp, sub_self]

lemma ckP0_dec (K : ℕ) (hK : 4 ≤ K) :
    ∀ (U1 U2 : Finset (Fin K)) (hU1 : K - 1 ≤ U1.card) (hsub : U2 ⊆ U1), K - 1 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin 1 → F) × (∀ k : ↥U2, Fin (ckP0_yDim K hK U1 k.1) → F)) → (Fin 1 → F),
        ∀ ω : (ckP0 F K hK).toSecAggScheme.Omega,
          dec ((ckP0 F K hK).toSecAggScheme.XSet U1 ω, (ckP0 F K hK).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (ckP0 F K hK).toSecAggScheme.Sigma U1 ω := by
  haveI : NeZero K := ⟨by omega⟩
  intro U1 U2 hU1 hsub hU2
  rcases finset_card_ge_pred_cases U1 hU1 with rfl | ⟨d, rfl⟩
  · -- `U1 = univ`: either `K - 1 ∈ U2` (use `Y_{K-1}`) or `U2 = univ.erase (K - 1)` (use `-∑_{k ∈ U2} Y_k`)!
    have hK1 : K - 1 < K := Nat.sub_lt (by omega) Nat.one_pos
    by_cases hlast : (⟨K - 1, hK1⟩ : Fin K) ∈ U2
    · refine ⟨fun p => ![(∑ k : Fin K, p.1 ⟨k, Finset.mem_univ _⟩ 0) -
          p.2 ⟨⟨K - 1, hK1⟩, hlast⟩ ⟨0, by simp [ckP0_yDim, findDropout_univ]⟩], fun ω => ?_⟩
      funext l; fin_cases l
      let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
      let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
      change (∑ k : Fin K, ckP0_enc1 F K hK k (w k) (fun e => z e.1) 0) -
        ckP0_enc2 F K hK Finset.univ ⟨K - 1, hK1⟩ (fun e => z e.1)
          ⟨0, by simp [ckP0_yDim, findDropout_univ]⟩ = ∑ k : Fin K, w k 0
      rw [ckP0_enc1_sum_all F K hK w z]
      have hprev : ∀ (inst : NeZero K), @finSub K inst ⟨K - 1, hK1⟩ 1 = ⟨K - 2, by omega⟩ := fun _ => by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
        rw [show K - 1 + (K - 1) = (K - 2) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [ckP0_enc2, ckP0_val, findDropout_univ, getCK, hprev]
      ring
    · have hU2_eq : U2 = Finset.univ.erase ⟨K - 1, hK1⟩ := by
        have hsub' : U2 ⊆ Finset.univ.erase ⟨K - 1, hK1⟩ := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => hlast (h ▸ hx), Finset.mem_univ x⟩
        exact Finset.eq_of_subset_of_card_le hsub' (by simpa using hU2)
      subst hU2_eq
      refine ⟨fun p => ![(∑ k : Fin K, p.1 ⟨k, Finset.mem_univ _⟩ 0) +
          ∑ k : ↥(Finset.univ.erase (⟨K - 1, by omega⟩ : Fin K)),
            p.2 k ⟨0, by simp [ckP0_yDim, findDropout_univ]⟩], fun ω => ?_⟩
      funext l; fin_cases l
      let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
      let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
      change (∑ k : Fin K, ckP0_enc1 F K hK k (w k) (fun e => z e.1) 0) +
        (∑ k : ↥(Finset.univ.erase (⟨K - 1, by omega⟩ : Fin K)),
          ckP0_enc2 F K hK Finset.univ k.1 (fun e => z e.1) ⟨0, by simp [ckP0_yDim, findDropout_univ]⟩) =
        ∑ k : Fin K, w k 0
      rw [ckP0_enc1_sum_all F K hK w z,
          Finset.sum_coe_sort (Finset.univ.erase (⟨K - 1, by omega⟩ : Fin K))
            (fun k => ckP0_enc2 F K hK Finset.univ k (fun e => z e.1) ⟨0, by simp [ckP0_yDim, findDropout_univ]⟩),
          Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      have hcy : ∑ k : Fin K, ckP0_enc2 F K hK Finset.univ k (fun e => z e.1)
          ⟨0, by simp [ckP0_yDim, findDropout_univ]⟩ = 0 := by
        simp only [ckP0_enc2, ckP0_val, findDropout_univ, getCK]
        exact cycle_diff_sum_zero F hK (fun j => z (cycleEdgeSub K hK j) 0)
      rw [hcy, zero_sub]
      have hprev : ∀ (inst : NeZero K), @finSub K inst ⟨K - 1, by omega⟩ 1 = ⟨K - 2, by omega⟩ := fun _ => by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
        rw [show K - 1 + (K - 1) = (K - 2) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [ckP0_enc2, ckP0_val, findDropout_univ, getCK, hprev]
      ring
  · -- `U1 = univ.erase d`: `U2 = U1`!
    have hEq : U2 = Finset.univ.erase d := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    by_cases hd0 : d.1 = 0
    · rcases d with ⟨dv, hdv⟩; dsimp only at hd0; subst hd0
      have hlast_mem : (⟨K - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      refine ⟨fun p => ![(∑ k : ↥(Finset.univ.erase (⟨0, by omega⟩ : Fin K)), p.1 k 0) -
          p.2 ⟨⟨K - 1, by omega⟩, hlast_mem⟩ ⟨0, by simp [ckP0_yDim, findDropout_erase]⟩], fun ω => ?_⟩
      funext l; fin_cases l
      let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
      let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
      change (∑ k : ↥(Finset.univ.erase (⟨0, by omega⟩ : Fin K)), ckP0_enc1 F K hK k.1 (w k.1) (fun e => z e.1) 0) -
        ckP0_enc2 F K hK (Finset.univ.erase ⟨0, by omega⟩) ⟨K - 1, by omega⟩ (fun e => z e.1)
          ⟨0, by simp [ckP0_yDim, findDropout_erase]⟩ = ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin K), w k 0
      rw [Finset.sum_coe_sort (Finset.univ.erase (⟨0, by omega⟩ : Fin K))
            (fun k => ckP0_enc1 F K hK k (w k) (fun e => z e.1) 0),
          Finset.sum_erase_eq_sub (Finset.mem_univ _),
          ckP0_enc1_sum_all F K hK w z, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      have hsub : ∀ (inst : NeZero K), @finSub K inst 0 1 = ⟨K - 1, by omega⟩ := fun inst => @finSub_zero_one K inst hK
      have hprev : ∀ (inst : NeZero K), @finSub K inst ⟨K - 1, by omega⟩ 1 = ⟨K - 2, by omega⟩ := fun _ => by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
        rw [show K - 1 + (K - 1) = (K - 2) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp [ckP0_enc1, ckP0_enc2, ckP0_val, findDropout_erase, getCK, hsub, hprev]
      ring
    · by_cases hd1 : d.1 = 1
      · rcases d with ⟨dv, hdv⟩; dsimp only at hd0 hd1; subst hd1
        let s : Fin K := ⟨2, by omega⟩
        have hmem_s : ∀ r ∈ Finset.range (K - 2), finAdd s r ∈ Finset.univ.erase (⟨1, hdv⟩ : Fin K) := by
          intro r hr; rw [Finset.mem_range] at hr
          refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
          have hv := congrArg Fin.val h; simp only [finAdd, s] at hv
          rw [Nat.mod_eq_of_lt (by omega : 2 + r < K)] at hv; omega
        have hge2 : ∀ r ∈ Finset.range (K - 2), 2 ≤ (finAdd s r).1 := by
          intro r hr; rw [Finset.mem_range] at hr
          simp only [finAdd, s]; rw [Nat.mod_eq_of_lt (by omega : 2 + r < K)]; omega
        refine ⟨fun p => ![(∑ k : ↥(Finset.univ.erase (⟨1, hdv⟩ : Fin K)), p.1 k 0) -
            ∑ r ∈ Finset.range (K - 2), if hr : r ∈ Finset.range (K - 2) then
              p.2 ⟨finAdd s r, hmem_s r hr⟩ ⟨0, by simp [ckP0_yDim, findDropout_erase, hge2 r hr]⟩ else 0], fun ω => ?_⟩
        funext l; fin_cases l
        let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
        let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
        change (∑ k : ↥(Finset.univ.erase (⟨1, hdv⟩ : Fin K)), ckP0_enc1 F K hK k.1 (w k.1) (fun e => z e.1) 0) -
          (∑ r ∈ Finset.range (K - 2), if hr : r ∈ Finset.range (K - 2) then
            ckP0_enc2 F K hK (Finset.univ.erase ⟨1, hdv⟩) (finAdd s r) (fun e => z e.1)
              ⟨0, by simp [ckP0_yDim, findDropout_erase, hge2 r hr]⟩ else 0) =
          ∑ k ∈ Finset.univ.erase (⟨1, hdv⟩ : Fin K), w k 0
        let τ : Fin K → F := fun k => ckP0_tau F K hK ⟨1, hdv⟩ k (fun e => z e.1)
        let q : Fin K → F := fun j => z (cycleEdgeSub K hK j) 2
        have hYsum : (∑ r ∈ Finset.range (K - 2), if hr : r ∈ Finset.range (K - 2) then
            ckP0_enc2 F K hK (Finset.univ.erase ⟨1, hdv⟩) (finAdd s r) (fun e => z e.1)
              ⟨0, by simp [ckP0_yDim, findDropout_erase, hge2 r hr]⟩ else 0) =
            ∑ r ∈ Finset.range (K - 2), τ (finAdd s r) := by
          have hterm : ∀ r ∈ Finset.range (K - 2),
              (if hr : r ∈ Finset.range (K - 2) then
                ckP0_enc2 F K hK (Finset.univ.erase ⟨1, hdv⟩) (finAdd s r) (fun e => z e.1)
                  ⟨0, by simp [ckP0_yDim, findDropout_erase, hge2 r hr]⟩ else 0) =
              τ (finAdd s r) + (if r < K - 3 then q (finAdd s r) else 0) -
                (if 0 < r then q (finSub (finAdd s r) 1) else 0) := fun r hr => by
            rw [dif_pos hr]
            have hpos := pathPos_finAdd hK s r (by rw [Finset.mem_range] at hr; omega)
            simp only [ckP0_enc2, ckP0_val, findDropout_erase, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
              hge2 r hr, getCK, τ, q]
            dsimp only [s] at hpos ⊢; rw [hpos]
          rw [Finset.sum_congr rfl hterm]
          have hpc := pathChain_sum hK s (K - 3) (by omega) τ q
          rwa [show K - 3 + 1 = K - 2 by omega] at hpc
        rw [hYsum]
        have hτsum : ∑ r ∈ Finset.range (K - 2), τ (finAdd s r) =
            -z (cycleEdgeSub K hK ⟨1, hdv⟩) 1 +
            z (cycleEdgeSub K hK ⟨K - 2, by omega⟩) 0 - z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 := by
          have hprev : ∀ (inst : NeZero K), @finSub K inst ⟨K - 1, by omega⟩ 1 = ⟨K - 2, by omega⟩ := fun _ => by
            ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
            rw [show K - 1 + (K - 1) = (K - 2) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hsplit : ∀ r ∈ Finset.range (K - 2),
              τ (finAdd s r) =
                (if r = 0 then -z (cycleEdgeSub K hK ⟨1, hdv⟩) 1 else 0) +
                (if r = K - 3 then z (cycleEdgeSub K hK ⟨K - 2, by omega⟩) 0 -
                  z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 else 0) := by
            intro r hr; rw [Finset.mem_range] at hr
            have hval : (finAdd s r).1 = 2 + r := by
              simp [finAdd, s, Nat.mod_eq_of_lt (by omega : 2 + r < K)]
            simp only [τ, ckP0_tau, ↓reduceIte, hval, getCK]
            have h1 : (2 + r = 2) ↔ r = 0 := by omega
            have h2 : (2 + r = K - 1) ↔ r = K - 3 := by omega
            simp only [h1, h2]
            congr 1
            · split_ifs with h0
              · subst h0; congr 3; ext; simp [finSub, finAdd, s, Nat.mod_eq_of_lt (by omega : 1 < K),
                  Nat.mod_eq_of_lt (by omega : 2 < K)]
                rw [show 2 + (K - 1) = 1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rfl
            · split_ifs with hK3
              · subst hK3; have heq : finAdd s (K - 3) = ⟨K - 1, by omega⟩ := Fin.ext (by
                  simp [finAdd, s, Nat.mod_eq_of_lt (by omega : 2 + (K - 3) < K)]; omega)
                rw [heq, hprev]
              · rfl
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
              Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_range.mpr (by omega)),
              Finset.sum_ite_eq' _ (K - 3), if_pos (Finset.mem_range.mpr (by omega))]
          ring
        rw [hτsum, Finset.sum_coe_sort (Finset.univ.erase (⟨1, hdv⟩ : Fin K))
              (fun k => ckP0_enc1 F K hK k (w k) (fun e => z e.1) 0),
            Finset.sum_erase_eq_sub (Finset.mem_univ _),
            ckP0_enc1_sum_all F K hK w z, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
        simp only [ckP0_enc1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, getCK, Matrix.cons_val_zero]
        ring
      · by_cases hd2 : d.1 = K - 2
        · rcases d with ⟨dv, hdv⟩; dsimp only at hd0 hd1 hd2; subst hd2
          let s : Fin K := ⟨0, by omega⟩
          have hmem_s : ∀ r ∈ Finset.range (K - 2), finAdd s r ∈ Finset.univ.erase (⟨K - 2, hdv⟩ : Fin K) := by
            intro r hr; rw [Finset.mem_range] at hr
            refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
            have hv := congrArg Fin.val h; simp only [finAdd, s, Nat.zero_add] at hv
            rw [Nat.mod_eq_of_lt (by omega : r < K)] at hv; omega
          have hle3 : ∀ r ∈ Finset.range (K - 2), (finAdd s r).1 ≤ K - 3 := by
            intro r hr; rw [Finset.mem_range] at hr
            simp only [finAdd, s, Nat.zero_add]; rw [Nat.mod_eq_of_lt (by omega : r < K)]; omega
          refine ⟨fun p => ![(∑ k : ↥(Finset.univ.erase (⟨K - 2, hdv⟩ : Fin K)), p.1 k 0) -
              ∑ r ∈ Finset.range (K - 2), if hr : r ∈ Finset.range (K - 2) then
                p.2 ⟨finAdd s r, hmem_s r hr⟩
                  ⟨0, by simp [ckP0_yDim, findDropout_erase, hd0, hd1, hle3 r hr]⟩ else 0], fun ω => ?_⟩
          funext l; fin_cases l
          let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
          let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
          change (∑ k : ↥(Finset.univ.erase (⟨K - 2, hdv⟩ : Fin K)), ckP0_enc1 F K hK k.1 (w k.1) (fun e => z e.1) 0) -
            (∑ r ∈ Finset.range (K - 2), if hr : r ∈ Finset.range (K - 2) then
              ckP0_enc2 F K hK (Finset.univ.erase ⟨K - 2, hdv⟩) (finAdd s r) (fun e => z e.1)
                ⟨0, by simp [ckP0_yDim, findDropout_erase, hd0, hd1, hle3 r hr]⟩ else 0) =
            ∑ k ∈ Finset.univ.erase (⟨K - 2, hdv⟩ : Fin K), w k 0
          let τ : Fin K → F := fun k => ckP0_tau F K hK ⟨K - 2, hdv⟩ k (fun e => z e.1)
          let q : Fin K → F := fun j => z (cycleEdgeSub K hK j) 2
          have hYsum : (∑ r ∈ Finset.range (K - 2), if hr : r ∈ Finset.range (K - 2) then
              ckP0_enc2 F K hK (Finset.univ.erase ⟨K - 2, hdv⟩) (finAdd s r) (fun e => z e.1)
                ⟨0, by simp [ckP0_yDim, findDropout_erase, hd0, hd1, hle3 r hr]⟩ else 0) =
              ∑ r ∈ Finset.range (K - 2), τ (finAdd s r) := by
            have hterm : ∀ r ∈ Finset.range (K - 2),
                (if hr : r ∈ Finset.range (K - 2) then
                  ckP0_enc2 F K hK (Finset.univ.erase ⟨K - 2, hdv⟩) (finAdd s r) (fun e => z e.1)
                    ⟨0, by simp [ckP0_yDim, findDropout_erase, hd0, hd1, hle3 r hr]⟩ else 0) =
                τ (finAdd s r) + (if r < K - 3 then q (finAdd s r) else 0) -
                  (if 0 < r then q (finSub (finAdd s r) 1) else 0) := fun r hr => by
              rw [dif_pos hr]
              have hpos := pathPos_finAdd hK s r (by rw [Finset.mem_range] at hr; omega)
              simp only [ckP0_enc2, ckP0_val, findDropout_erase, hd0, hd1, ↓reduceIte, hle3 r hr, getCK, τ, q]
              dsimp only [s] at hpos ⊢; rw [hpos]
            rw [Finset.sum_congr rfl hterm]
            have hpc := pathChain_sum hK s (K - 3) (by omega) τ q
            rwa [show K - 3 + 1 = K - 2 by omega] at hpc
          rw [hYsum]
          have hτsum : ∑ r ∈ Finset.range (K - 2), τ (finAdd s r) =
              -z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 + z (cycleEdgeSub K hK ⟨K - 3, by omega⟩) 1 := by
            have hsub0 : ∀ (inst : NeZero K), @finSub K inst ⟨0, by omega⟩ 1 = ⟨K - 1, by omega⟩ :=
              fun inst => @finSub_mk_zero_one K inst hK (by omega)
            have hsplit : ∀ r ∈ Finset.range (K - 2),
                τ (finAdd s r) =
                  (if r = 0 then -z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 else 0) +
                  (if r = K - 3 then z (cycleEdgeSub K hK ⟨K - 3, by omega⟩) 1 else 0) := by
              intro r hr; rw [Finset.mem_range] at hr
              have hval : (finAdd s r).1 = r := by
                simp [finAdd, s, Nat.mod_eq_of_lt (by omega : r < K)]
              simp only [τ, ckP0_tau, hd1, ↓reduceIte, hval, getCK]
              congr 1
              · split_ifs with h0
                · subst h0; have heq : finAdd s 0 = ⟨0, by omega⟩ := Fin.ext (by simp [finAdd, s])
                  rw [heq, hsub0]
                · rfl
              · split_ifs with hK3
                · subst hK3; have heq : finAdd s (K - 3) = ⟨K - 3, by omega⟩ := Fin.ext (by
                    simp [finAdd, s, Nat.mod_eq_of_lt (by omega : K - 3 < K)])
                  rw [heq]
                · rfl
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
                Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_range.mpr (by omega)),
                Finset.sum_ite_eq' _ (K - 3), if_pos (Finset.mem_range.mpr (by omega))]
          have hprev2 : ∀ (inst : NeZero K), @finSub K inst ⟨K - 2, hdv⟩ 1 = ⟨K - 3, by omega⟩ := fun _ => by
            ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
            rw [show K - 2 + (K - 1) = (K - 3) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hτsum, Finset.sum_coe_sort (Finset.univ.erase (⟨K - 2, hdv⟩ : Fin K))
                (fun k => ckP0_enc1 F K hK k (w k) (fun e => z e.1) 0),
              Finset.sum_erase_eq_sub (Finset.mem_univ _),
              ckP0_enc1_sum_all F K hK w z, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
          simp only [ckP0_enc1, hd0, hd1, ↓reduceIte, getCK, Matrix.cons_val_zero, hprev2]
          ring
        · -- `d = K - 1` or `2 ≤ d ≤ K - 3`: all `K - 1` surviving users send along chain starting at `finAdd d 1`!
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
                  ⟨0, by simp [ckP0_yDim, findDropout_erase, hd0, hd1, hd2, (Finset.mem_erase.mp (hmem_s r hr)).1]⟩ else 0], fun ω => ?_⟩
          funext l; fin_cases l
          let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
          let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
          change (∑ k : ↥(Finset.univ.erase d), ckP0_enc1 F K hK k.1 (w k.1) (fun e => z e.1) 0) -
            (∑ r ∈ Finset.range (K - 1), if hr : r ∈ Finset.range (K - 1) then
              ckP0_enc2 F K hK (Finset.univ.erase d) (finAdd s r) (fun e => z e.1)
                ⟨0, by simp [ckP0_yDim, findDropout_erase, hd0, hd1, hd2, (Finset.mem_erase.mp (hmem_s r hr)).1]⟩ else 0) =
            ∑ k ∈ Finset.univ.erase d, w k 0
          let τ : Fin K → F := fun k => ckP0_tau F K hK d k (fun e => z e.1)
          let q : Fin K → F := fun j => z (cycleEdgeSub K hK j) 2
          have hYsum : (∑ r ∈ Finset.range (K - 1), if hr : r ∈ Finset.range (K - 1) then
              ckP0_enc2 F K hK (Finset.univ.erase d) (finAdd s r) (fun e => z e.1)
                ⟨0, by simp [ckP0_yDim, findDropout_erase, hd0, hd1, hd2, (Finset.mem_erase.mp (hmem_s r hr)).1]⟩ else 0) =
              ∑ k ∈ Finset.univ.erase d, τ k := by
            have hterm : ∀ r ∈ Finset.range (K - 1),
                (if hr : r ∈ Finset.range (K - 1) then
                  ckP0_enc2 F K hK (Finset.univ.erase d) (finAdd s r) (fun e => z e.1)
                    ⟨0, by simp [ckP0_yDim, findDropout_erase, hd0, hd1, hd2, (Finset.mem_erase.mp (hmem_s r hr)).1]⟩ else 0) =
                τ (finAdd s r) + (if r < K - 2 then q (finAdd s r) else 0) -
                  (if 0 < r then q (finSub (finAdd s r) 1) else 0) := fun r hr => by
              rw [dif_pos hr]
              have hpos := pathPos_finAdd hK s r (by rw [Finset.mem_range] at hr; omega)
              simp only [ckP0_enc2, ckP0_val, findDropout_erase, hd0, hd1, hd2, ↓reduceIte, getCK, τ, q]
              rw [if_pos (Finset.mem_erase.mp (hmem_s r hr)).1]
              dsimp only [s] at hpos ⊢; rw [hpos]
            rw [Finset.sum_congr rfl hterm]
            have hpc := pathChain_sum hK s (K - 2) (by omega) τ q
            rw [show K - 2 + 1 = K - 1 by omega] at hpc
            rw [hpc, sum_range_finAdd_erase hK d τ]
          rw [hYsum]
          by_cases hdlast : d.1 = K - 1
          · rcases d with ⟨dv, hdv⟩; dsimp only at hd0 hd1 hd2 hdlast; subst hdlast
            have h0in : (⟨0, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨K - 1, hdv⟩ := by simp [Fin.ext_iff]; omega
            have h2in : (⟨K - 2, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨K - 1, hdv⟩ := by simp [Fin.ext_iff]; omega
            have hsub0 : ∀ (inst : NeZero K), @finSub K inst ⟨0, by omega⟩ 1 = ⟨K - 1, hdv⟩ :=
              fun inst => @finSub_mk_zero_one K inst hK (by omega)
            have hsplit : ∀ k ∈ Finset.univ.erase (⟨K - 1, hdv⟩ : Fin K),
                τ k = (if k = ⟨0, by omega⟩ then z (cycleEdgeSub K hK ⟨K - 1, hdv⟩) 1 -
                        z (cycleEdgeSub K hK ⟨K - 1, hdv⟩) 0 else 0) +
                      (if k = ⟨K - 2, by omega⟩ then z (cycleEdgeSub K hK ⟨K - 2, by omega⟩) 0 else 0) := by
              intro k _
              simp only [τ, ckP0_tau, hd1, hd2, ↓reduceIte, getCK, Fin.ext_iff]
              congr 1
              · split_ifs with h0
                · have hk0 : k = ⟨0, by omega⟩ := Fin.ext h0; rw [hk0, hsub0]
                · rfl
              · split_ifs with h2
                · have hk2 : k = ⟨K - 2, by omega⟩ := Fin.ext h2; rw [hk2]
                · rfl
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
                Finset.sum_ite_eq' _ (⟨0, by omega⟩ : Fin K), if_pos h0in,
                Finset.sum_ite_eq' _ (⟨K - 2, by omega⟩ : Fin K), if_pos h2in,
                Finset.sum_coe_sort (Finset.univ.erase (⟨K - 1, hdv⟩ : Fin K)) (fun k => ckP0_enc1 F K hK k (w k) (fun e => z e.1) 0),
                Finset.sum_erase_eq_sub (Finset.mem_univ _),
                ckP0_enc1_sum_all F K hK w z, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
            simp only [ckP0_enc1, hd0, hd1, hd2, ↓reduceIte, getCK, Matrix.cons_val_zero]
            ring
          · have hdK := d.2
            have hdp1_in : (⟨d.1 + 1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by simp [Fin.ext_iff]
            have hlast_in : (⟨K - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by simp [Fin.ext_iff]; omega
            have hdm1_in : (⟨d.1 - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by simp [Fin.ext_iff]; omega
            have hsub_dp1 : ∀ (inst : NeZero K), @finSub K inst ⟨d.1 + 1, by omega⟩ 1 = d := fun _ => by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [show d.1 + 1 + (K - 1) = d.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt d.2]
            have hsub_last : ∀ (inst : NeZero K), @finSub K inst ⟨K - 1, by omega⟩ 1 = ⟨K - 2, by omega⟩ := fun _ => by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [show K - 1 + (K - 1) = (K - 2) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsub_d : ∀ (inst : NeZero K), @finSub K inst d 1 = ⟨d.1 - 1, by omega⟩ := fun _ => by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [show d.1 + (K - 1) = (d.1 - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsplit : ∀ k ∈ Finset.univ.erase d,
                τ k = (if k = ⟨d.1 + 1, by omega⟩ then -z (cycleEdgeSub K hK d) 1 else 0) +
                      (if k = ⟨K - 1, by omega⟩ then z (cycleEdgeSub K hK ⟨K - 2, by omega⟩) 0 -
                        z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 else 0) +
                      (if k = ⟨d.1 - 1, by omega⟩ then z (cycleEdgeSub K hK ⟨d.1 - 1, by omega⟩) 1 else 0) := by
              intro k _
              simp only [τ, ckP0_tau, hd1, hd2, hdlast, ↓reduceIte, getCK, Fin.ext_iff]
              congr 1; congr 1
              · split_ifs with h1
                · have hk : k = ⟨d.1 + 1, by omega⟩ := Fin.ext h1; rw [hk, hsub_dp1]
                · rfl
              · split_ifs with h2
                · have hk : k = ⟨K - 1, by omega⟩ := Fin.ext h2; rw [hk, hsub_last]
                · rfl
              · split_ifs with h3
                · have hk : k = ⟨d.1 - 1, by omega⟩ := Fin.ext h3; rw [hk]
                · rfl
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_ite_eq' _ (⟨d.1 + 1, by omega⟩ : Fin K), if_pos hdp1_in,
                Finset.sum_ite_eq' _ (⟨K - 1, by omega⟩ : Fin K), if_pos hlast_in,
                Finset.sum_ite_eq' _ (⟨d.1 - 1, by omega⟩ : Fin K), if_pos hdm1_in,
                Finset.sum_coe_sort (Finset.univ.erase d) (fun k => ckP0_enc1 F K hK k (w k) (fun e => z e.1) 0),
                Finset.sum_erase_eq_sub (Finset.mem_univ _),
                ckP0_enc1_sum_all F K hK w z, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
            simp only [ckP0_enc1, hd0, hd1, hd2, hdlast, ↓reduceIte, getCK, Matrix.cons_val_zero, hsub_d]
            ring

lemma ckP0_keyShift (K : ℕ) (hK : 4 ≤ K) :
    ∀ (U1 C : Finset (Fin K)) (_hU1 : K - 1 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin K → Fin 1 → F),
        (∀ c ∈ C, Δw c = 0) →
        (∀ l : Fin 1, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ Δz : ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, Fin 3 → F,
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, ckP0_enc1 F K hK k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ _hk : k ∈ U1, ckP0_enc2 F K hK U1 k (fun e => Δz e.1) = 0) := by
  haveI : NeZero K := ⟨by omega⟩
  intro U1 C hU1 hC Δw _ hsum
  have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hC)
  subst hC0; simp only [Finset.sdiff_empty] at hsum
  have hs0 := hsum 0
  -- Universal Round-1 zeroing assignment:
  --   slot1 (K - 1) = a := Δw (K - 1) 0
  --   slot1 j = z_j := -∑_{t=1}^{j} Δw t 0   (`1 ≤ j ≤ K - 3`)
  --   slot0 (K - 1) = c_{K-1} := Δw 0 0 + Δw (K - 1) 0
  --   slot0 (K - 2) = c_{K-2} := -∑_{t=1}^{K-2} Δw t 0
  --   slot0 j = c_{K-1} for all other j (so on `A = [K]`, `c_{K-2} = c_{K-1}` by `hs0` and EVERY `c_{k-1} - c_k = 0`!)
  let cLast : F := Δw ⟨0, by omega⟩ 0 + Δw ⟨K - 1, by omega⟩ 0
  let psum (m : ℕ) : F := ∑ t ∈ Finset.range m, if ht : t + 1 < K then Δw ⟨t + 1, ht⟩ 0 else 0
  let slot0 : Fin K → F := fun j => if j.1 = K - 2 then -psum (K - 2) else cLast
  let slot1 : Fin K → F := fun j =>
    if j.1 = K - 1 then Δw ⟨K - 1, by omega⟩ 0
    else if j.1 = 0 ∨ j.1 = K - 2 then 0
    else -psum j.1
  have hsum_all_eq : ∑ k : Fin K, Δw k 0 = cLast + psum (K - 2) := by
    have hsr : ∑ k : Fin K, Δw k 0 = ∑ i ∈ Finset.range K, (if h : i < K then Δw ⟨i, h⟩ 0 else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < K then Δw ⟨i, h⟩ 0 else 0) K]
      exact Finset.sum_congr rfl fun k _ => by simp [k.2]
    have h1 : Finset.range K = Finset.range ((K - 1) + 1) := by congr 1; omega
    have h2 : Finset.range (K - 1) = Finset.range ((K - 2) + 1) := by congr 1; omega
    rw [hsr, h1, Finset.sum_range_succ, h2, Finset.sum_range_succ']
    simp only [show 0 < K by omega, show K - 1 < K by omega, ↓reduceDIte, cLast, psum]
    ring
  have hbase_enc1 : ∀ (q : Fin K → F) (k : Fin K),
      ckP0_enc1 F K hK k (Δw k) (fun e => mkCK hK (fun j => ![slot0 j, slot1 j, q j]) e.1) = 0 := by
    intro q k; funext l; fin_cases l
    simp only [ckP0_enc1, getCK, mkCK_cycleEdge, Pi.zero_apply]
    split_ifs with h0 h1 h2 h3
    · have hsub : finSub k 1 = ⟨K - 1, by omega⟩ := by
        rw [show k = ⟨0, by omega⟩ from Fin.ext h0]; exact finSub_mk_zero_one hK (by omega)
      have hk0 : k = ⟨0, by omega⟩ := Fin.ext h0
      rw [hsub, hk0]; simp [slot0, slot1, cLast, show K - 1 ≠ K - 2 by omega]
    · have hk1 : k = ⟨1, by omega⟩ := Fin.ext h1
      rw [hk1]; simp [slot1, psum, show (1 : ℕ) ≠ K - 1 by omega, show (1 : ℕ) ≠ K - 2 by omega,
        show (1 : ℕ) < K by omega]
    · have hk2 : k = ⟨K - 2, by omega⟩ := Fin.ext h2
      have hprev : finSub (⟨K - 2, by omega⟩ : Fin K) 1 = ⟨K - 3, by omega⟩ := by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
        rw [show K - 2 + (K - 1) = (K - 3) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hk2, hprev]
      simp only [slot0, slot1, show K - 3 ≠ K - 1 by omega, show K - 3 ≠ 0 by omega,
        show K - 3 ≠ K - 2 by omega, or_self, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hr : Finset.range (K - 2) = Finset.range ((K - 3) + 1) := by congr 1; omega
      simp only [psum, hr, Finset.sum_range_succ, show K - 3 + 1 < K by omega, ↓reduceDIte,
        show (⟨K - 3 + 1, by omega⟩ : Fin K) = ⟨K - 2, by omega⟩ from Fin.ext (by dsimp; omega)]
      simp
    · have hk3 : k = ⟨K - 1, by omega⟩ := Fin.ext h3
      rw [hk3]; simp [slot1]
    · have hkK := k.2
      have hprev : finSub k 1 = ⟨k.1 - 1, by omega⟩ := by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
        rw [show k.1 + (K - 1) = (k.1 - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hprev]
      simp only [slot1, show k.1 ≠ K - 1 by omega, show k.1 ≠ 0 by omega, show k.1 ≠ K - 2 by omega,
        show k.1 - 1 ≠ K - 1 by omega, show k.1 - 1 ≠ 0 by omega, show k.1 - 1 ≠ K - 2 by omega,
        or_self, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hr : Finset.range k.1 = Finset.range ((k.1 - 1) + 1) := by congr 1; omega
      simp only [psum, hr, Finset.sum_range_succ, show k.1 - 1 + 1 < K by omega, ↓reduceDIte,
        show (⟨k.1 - 1 + 1, by omega⟩ : Fin K) = k from Fin.ext (by dsimp; omega)]
      simp
  rcases finset_card_ge_pred_cases U1 hU1 with rfl | ⟨d, rfl⟩
  · -- `U1 = univ`: `slot0 j = cLast` for ALL `j` (since `-psum (K - 2) = cLast` by `hs0`!)
    have hconst : ∀ j : Fin K, slot0 j = cLast := fun j => by
      simp only [slot0]; split_ifs
      · linear_combination hsum_all_eq - hs0
      · rfl
    refine ⟨mkCK hK (fun j => ![slot0 j, slot1 j, 0]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
      hbase_enc1 0, fun k _ => ?_⟩
    funext l
    simp [ckP0_enc2, ckP0_val, findDropout_univ, getCK, mkCK_cycleEdge, hconst]
  · by_cases hd0 : d.1 = 0
    · rcases d with ⟨dv, hdv⟩; dsimp only at hd0; subst hd0
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hs0
      refine ⟨mkCK hK (fun j => ![slot0 j, slot1 j, 0]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
        hbase_enc1 0, fun k _ => ?_⟩
      funext l
      simp only [ckP0_enc2, ckP0_val, findDropout_erase, ↓reduceIte, Pi.zero_apply]
      by_cases hk : k.1 = K - 1
      · rw [if_pos hk]
        have hkl : k = ⟨K - 1, by omega⟩ := Fin.ext hk
        have hprev : ∀ (inst : NeZero K), @finSub K inst ⟨K - 1, by omega⟩ 1 = ⟨K - 2, by omega⟩ := fun _ => by
          ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
          rw [show K - 1 + (K - 1) = (K - 2) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hkl]
        simp only [getCK, mkCK_cycleEdge, hprev, Matrix.cons_val_zero, Matrix.cons_val_one, slot0, slot1, ↓reduceIte]
        linear_combination hsum_all_eq - hs0
      · rw [if_neg hk]
    · let f0 (j : Fin K) : Fin 3 → F := ![slot0 j, slot1 j, 0]
      let τ : Fin K → F := fun k => ckP0_tau F K hK d k (fun e => mkCK hK f0 e.1)
      have hτ_indep : ∀ (q : Fin K → F) (k : Fin K),
          ckP0_tau F K hK d k (fun e => mkCK hK (fun j => ![slot0 j, slot1 j, q j]) e.1) = τ k := by
        intro q k; simp only [τ, ckP0_tau, getCK, mkCK_cycleEdge, f0]; rfl
      by_cases hd1 : d.1 = 1
      · rcases d with ⟨dv, hdv⟩; dsimp only at hd0 hd1; subst hd1
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hs0
        let s : Fin K := ⟨2, by omega⟩
        have hτsum0 : ∑ r ∈ Finset.range (K - 3 + 1), τ (finAdd s r) = 0 := by
          rw [show K - 3 + 1 = K - 2 by omega]
          have hprev : ∀ (inst : NeZero K), @finSub K inst ⟨K - 1, by omega⟩ 1 = ⟨K - 2, by omega⟩ := fun _ => by
            ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
            rw [show K - 1 + (K - 1) = (K - 2) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hsplit : ∀ r ∈ Finset.range (K - 2),
              τ (finAdd s r) =
                (if r = 0 then -slot1 ⟨1, hdv⟩ else 0) +
                (if r = K - 3 then slot0 ⟨K - 2, by omega⟩ - slot0 ⟨K - 1, by omega⟩ else 0) := by
            intro r hr; rw [Finset.mem_range] at hr
            have hval : (finAdd s r).1 = 2 + r := by simp [finAdd, s, Nat.mod_eq_of_lt (by omega : 2 + r < K)]
            simp only [τ, ckP0_tau, ↓reduceIte, hval, getCK, mkCK_cycleEdge, f0, Matrix.cons_val_zero, Matrix.cons_val_one]
            have h1 : (2 + r = 2) ↔ r = 0 := by omega
            have h2 : (2 + r = K - 1) ↔ r = K - 3 := by omega
            simp only [h1, h2]
            congr 1
            · split_ifs with h0
              · subst h0; congr 2; ext; simp [finSub, finAdd, s, Nat.mod_eq_of_lt (by omega : 1 < K),
                  Nat.mod_eq_of_lt (by omega : 2 < K)]
                rw [show 2 + (K - 1) = 1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rfl
            · split_ifs with hK3
              · subst hK3; have heq : finAdd s (K - 3) = ⟨K - 1, by omega⟩ := Fin.ext (by
                  simp [finAdd, s, Nat.mod_eq_of_lt (by omega : 2 + (K - 3) < K)]; omega)
                rw [heq, hprev]
              · rfl
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
              Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_range.mpr (by omega)),
              Finset.sum_ite_eq' _ (K - 3), if_pos (Finset.mem_range.mpr (by omega))]
          simp only [slot0, slot1, show (1 : ℕ) ≠ K - 1 by omega, show (1 : ℕ) ≠ 0 by omega,
            show (1 : ℕ) ≠ K - 2 by omega, show K - 1 ≠ K - 2 by omega, or_self, ↓reduceIte,
            psum, Finset.sum_range_one, show 0 + 1 < K by omega, ↓reduceDIte]
          linear_combination hsum_all_eq - hs0
        let q : Fin K → F := fun j =>
          let r := pathPos hK s j
          if r < K - 3 then -(∑ t ∈ Finset.range (r + 1), τ (finAdd s t)) else 0
        have hpc := pathChain_zero_of_sum_zero hK s (K - 3) (by omega) τ hτsum0
        refine ⟨mkCK hK (fun j => ![slot0 j, slot1 j, q j]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
          hbase_enc1 q, fun k _ => ?_⟩
        funext l
        simp only [ckP0_enc2, ckP0_val, findDropout_erase, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Pi.zero_apply]
        by_cases hk : 2 ≤ k.1
        · rw [if_pos hk]
          simp only [hτ_indep q k, getCK, mkCK_cycleEdge, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          have hrle : pathPos hK s k ≤ K - 3 := by
            simp only [pathPos, s]; rw [show k.1 + (K - 2) = (k.1 - 2) + K by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          have hzero := hpc (pathPos hK s k) hrle
          dsimp only at hzero; rw [finAdd_pathPos hK s k] at hzero
          dsimp only [q, s] at hzero ⊢; exact hzero
        · rw [if_neg hk]
      · by_cases hd2 : d.1 = K - 2
        · rcases d with ⟨dv, hdv⟩; dsimp only at hd0 hd1 hd2; subst hd2
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hs0
          let s : Fin K := ⟨0, by omega⟩
          have hτsum0 : ∑ r ∈ Finset.range (K - 3 + 1), τ (finAdd s r) = 0 := by
            rw [show K - 3 + 1 = K - 2 by omega]
            have hsub0 : ∀ (inst : NeZero K), @finSub K inst ⟨0, by omega⟩ 1 = ⟨K - 1, by omega⟩ :=
              fun inst => @finSub_mk_zero_one K inst hK (by omega)
            have hsplit : ∀ r ∈ Finset.range (K - 2),
                τ (finAdd s r) =
                  (if r = 0 then -slot0 ⟨K - 1, by omega⟩ else 0) +
                  (if r = K - 3 then slot1 ⟨K - 3, by omega⟩ else 0) := by
              intro r hr; rw [Finset.mem_range] at hr
              have hval : (finAdd s r).1 = r := by simp [finAdd, s, Nat.mod_eq_of_lt (by omega : r < K)]
              simp only [τ, ckP0_tau, hd1, ↓reduceIte, hval, getCK, mkCK_cycleEdge, f0, Matrix.cons_val_zero, Matrix.cons_val_one]
              congr 1
              · split_ifs with h0
                · subst h0; have heq : finAdd s 0 = ⟨0, by omega⟩ := Fin.ext (by simp [finAdd, s])
                  rw [heq, hsub0]
                · rfl
              · split_ifs with hK3
                · subst hK3; have heq : finAdd s (K - 3) = ⟨K - 3, by omega⟩ := Fin.ext (by
                    simp [finAdd, s, Nat.mod_eq_of_lt (by omega : K - 3 < K)])
                  rw [heq]
                · rfl
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
                Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_range.mpr (by omega)),
                Finset.sum_ite_eq' _ (K - 3), if_pos (Finset.mem_range.mpr (by omega))]
            simp only [slot0, slot1, show K - 1 ≠ K - 2 by omega, show K - 3 ≠ K - 1 by omega,
              show K - 3 ≠ 0 by omega, show K - 3 ≠ K - 2 by omega, or_self, ↓reduceIte]
            have hps : psum (K - 2) = psum (K - 3) + Δw ⟨K - 2, hdv⟩ 0 := by
              have hr : Finset.range (K - 2) = Finset.range ((K - 3) + 1) := by congr 1; omega
              simp only [psum, hr, Finset.sum_range_succ, show K - 3 + 1 < K by omega, ↓reduceDIte,
                show (⟨K - 3 + 1, by omega⟩ : Fin K) = ⟨K - 2, hdv⟩ from Fin.ext (by dsimp; omega)]
            linear_combination hps + hsum_all_eq - hs0
          let q : Fin K → F := fun j =>
            let r := pathPos hK s j
            if r < K - 3 then -(∑ t ∈ Finset.range (r + 1), τ (finAdd s t)) else 0
          have hpc := pathChain_zero_of_sum_zero hK s (K - 3) (by omega) τ hτsum0
          refine ⟨mkCK hK (fun j => ![slot0 j, slot1 j, q j]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
            hbase_enc1 q, fun k _ => ?_⟩
          funext l
          simp only [ckP0_enc2, ckP0_val, findDropout_erase, hd0, hd1, ↓reduceIte, Pi.zero_apply]
          by_cases hk : k.1 ≤ K - 3
          · rw [if_pos hk]
            simp only [hτ_indep q k, getCK, mkCK_cycleEdge, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            have hrle : pathPos hK s k ≤ K - 3 := by
              simp only [pathPos, s]; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]; exact hk
            have hzero := hpc (pathPos hK s k) hrle
            dsimp only at hzero; rw [finAdd_pathPos hK s k] at hzero
            dsimp only [q, s] at hzero ⊢; exact hzero
          · rw [if_neg hk]
        · -- `d = K - 1` or `2 ≤ d ≤ K - 3`
          let s : Fin K := finAdd d 1
          have hτsum0 : ∑ r ∈ Finset.range (K - 2 + 1), τ (finAdd s r) = 0 := by
            rw [show K - 2 + 1 = K - 1 by omega, sum_range_finAdd_erase hK d τ]
            rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hs0
            by_cases hdlast : d.1 = K - 1
            · rcases d with ⟨dv, hdv⟩; dsimp only at hd0 hd1 hd2 hdlast; subst hdlast
              have h0in : (⟨0, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨K - 1, hdv⟩ := by simp [Fin.ext_iff]; omega
              have h2in : (⟨K - 2, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨K - 1, hdv⟩ := by simp [Fin.ext_iff]; omega
              have hsub0 : ∀ (inst : NeZero K), @finSub K inst ⟨0, by omega⟩ 1 = ⟨K - 1, hdv⟩ :=
                fun inst => @finSub_mk_zero_one K inst hK (by omega)
              have hsplit : ∀ k ∈ Finset.univ.erase (⟨K - 1, hdv⟩ : Fin K),
                  τ k = (if k = ⟨0, by omega⟩ then slot1 ⟨K - 1, hdv⟩ - slot0 ⟨K - 1, hdv⟩ else 0) +
                        (if k = ⟨K - 2, by omega⟩ then slot0 ⟨K - 2, by omega⟩ else 0) := by
                intro k _
                simp only [τ, ckP0_tau, hd1, hd2, ↓reduceIte, getCK, mkCK_cycleEdge, f0,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Fin.ext_iff]
                congr 1
                · split_ifs with h0
                  · have hk0 : k = ⟨0, by omega⟩ := Fin.ext h0; rw [hk0, hsub0]
                  · rfl
                · split_ifs with h2
                  · have hk2 : k = ⟨K - 2, by omega⟩ := Fin.ext h2; rw [hk2]
                  · rfl
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
                  Finset.sum_ite_eq' _ (⟨0, by omega⟩ : Fin K), if_pos h0in,
                  Finset.sum_ite_eq' _ (⟨K - 2, by omega⟩ : Fin K), if_pos h2in]
              simp only [slot0, slot1, show K - 1 ≠ K - 2 by omega, ↓reduceIte]
              linear_combination hsum_all_eq - hs0
            · have hdK := d.2
              have hdp1_in : (⟨d.1 + 1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by simp [Fin.ext_iff]
              have hlast_in : (⟨K - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by simp [Fin.ext_iff]; omega
              have hdm1_in : (⟨d.1 - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by simp [Fin.ext_iff]; omega
              have hsub_dp1 : ∀ (inst : NeZero K), @finSub K inst ⟨d.1 + 1, by omega⟩ 1 = d := fun _ => by
                ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
                rw [show d.1 + 1 + (K - 1) = d.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt d.2]
              have hsub_last : ∀ (inst : NeZero K), @finSub K inst ⟨K - 1, by omega⟩ 1 = ⟨K - 2, by omega⟩ := fun _ => by
                ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
                rw [show K - 1 + (K - 1) = (K - 2) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hsplit : ∀ k ∈ Finset.univ.erase d,
                  τ k = (if k = ⟨d.1 + 1, by omega⟩ then -slot1 d else 0) +
                        (if k = ⟨K - 1, by omega⟩ then slot0 ⟨K - 2, by omega⟩ - slot0 ⟨K - 1, by omega⟩ else 0) +
                        (if k = ⟨d.1 - 1, by omega⟩ then slot1 ⟨d.1 - 1, by omega⟩ else 0) := by
                intro k _
                simp only [τ, ckP0_tau, hd1, hd2, hdlast, ↓reduceIte, getCK, mkCK_cycleEdge, f0,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Fin.ext_iff]
                congr 1; congr 1
                · split_ifs with h1
                  · have hk : k = ⟨d.1 + 1, by omega⟩ := Fin.ext h1; rw [hk, hsub_dp1]
                  · rfl
                · split_ifs with h2
                  · have hk : k = ⟨K - 1, by omega⟩ := Fin.ext h2; rw [hk, hsub_last]
                  · rfl
                · split_ifs with h3
                  · have hk : k = ⟨d.1 - 1, by omega⟩ := Fin.ext h3; rw [hk]
                  · rfl
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
                  Finset.sum_ite_eq' _ (⟨d.1 + 1, by omega⟩ : Fin K), if_pos hdp1_in,
                  Finset.sum_ite_eq' _ (⟨K - 1, by omega⟩ : Fin K), if_pos hlast_in,
                  Finset.sum_ite_eq' _ (⟨d.1 - 1, by omega⟩ : Fin K), if_pos hdm1_in]
              simp only [slot0, slot1, hd0, hd2, hdlast, show K - 1 ≠ K - 2 by omega,
                show d.1 - 1 ≠ K - 1 by omega, show d.1 - 1 ≠ 0 by omega, show d.1 - 1 ≠ K - 2 by omega,
                or_self, ↓reduceIte]
              have hps : psum d.1 = psum (d.1 - 1) + Δw d 0 := by
                have hr : Finset.range d.1 = Finset.range ((d.1 - 1) + 1) := by congr 1; omega
                simp only [psum, hr, Finset.sum_range_succ, show d.1 - 1 + 1 < K by omega, ↓reduceDIte,
                  show (⟨d.1 - 1 + 1, by omega⟩ : Fin K) = d from Fin.ext (by dsimp; omega)]
              linear_combination hps + hsum_all_eq - hs0
          let q : Fin K → F := fun j =>
            let r := pathPos hK s j
            if r < K - 2 then -(∑ t ∈ Finset.range (r + 1), τ (finAdd s t)) else 0
          have hpc := pathChain_zero_of_sum_zero hK s (K - 2) (by omega) τ hτsum0
          refine ⟨mkCK hK (fun j => ![slot0 j, slot1 j, q j]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
            hbase_enc1 q, fun k hk => ?_⟩
          funext l
          have hkd : k ≠ d := (Finset.mem_erase.mp hk).1
          simp only [ckP0_enc2, ckP0_val, findDropout_erase, hd0, hd1, hd2, ↓reduceIte, Pi.zero_apply]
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

/-- Exact dihedral `yDim` of `ckP0` on `U1 = univ`: `2 * K`. -/
lemma ckP0_dihedral_yDim_univ (K : ℕ) (hK : 4 ≤ K)
    (hU1 : K - 1 ≤ (Finset.univ : Finset (Fin K)).card) (k : Fin K) :
    ((ckP0 F K hK).dihedralSymm K hK).yDim Finset.univ hU1 k = 2 * K := by
  rw [dihedralSymm_yDim_univ K hK (ckP0 F K hK) hU1 k]
  simp [ckP0_yDim, findDropout_univ]

/-- Exact dihedral `yDim` of `ckP0` on any dropout `U1 = univ.erase d` at any distance `1 ≤ r < K`:
    `2 * K - (2 + (if r = 1 then 1 else 0) + (if r = K - 1 then 1 else 0))`. -/
lemma ckP0_dihedral_yDim_erase (K : ℕ) (hK : 4 ≤ K) (d : Fin K) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < K) :
    haveI : NeZero K := ⟨by omega⟩
    have hU1 : K - 1 ≤ (Finset.univ.erase d).card := by simp
    ((ckP0 F K hK).dihedralSymm K hK).yDim (Finset.univ.erase d) hU1 (finAdd d r) =
      2 * K - (2 + (if r = 1 then 1 else 0) + (if r = K - 1 then 1 else 0)) := by
  haveI : NeZero K := ⟨by omega⟩
  have hU1 : ∀ x : Fin K, K - 1 ≤ (Finset.univ.erase x).card := fun x => by simp
  dsimp only; rw [dihedralSymm_yDim_erase K hK (ckP0 F K hK) d r hr1 hr2]
  have hterm : ∀ d' : Fin K,
      (ckP0 F K hK).yDim (Finset.univ.erase d') (hU1 d') (finAdd d' r) +
      (ckP0 F K hK).yDim (Finset.univ.erase d') (hU1 d') (finSub d' r) =
      if d' = ⟨0, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 0)
      else if d' = ⟨1, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 2)
      else if d' = ⟨K - 2, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 2)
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
    by_cases h0 : d' = ⟨0, by omega⟩
    · subst h0
      simp only [ckP0_yDim, findDropout_erase, ↓reduceIte, finAdd, finSub,
        Nat.zero_add, Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt (by omega : K - r < K)]
      by_cases hr_1 : r = 1
      · subst hr_1; simp [show (1 : ℕ) ≠ K - 1 by omega]
      · by_cases hr_last : r = K - 1
        · subst hr_last; simp [show K - (K - 1) ≠ K - 1 by omega]
        · simp [hr_1, hr_last, show K - r ≠ K - 1 by omega]
    · by_cases h1 : d' = ⟨1, by omega⟩
      · subst h1
        have h10 : (⟨1, by omega⟩ : Fin K).1 ≠ 0 := by simp
        simp only [ckP0_yDim, findDropout_erase, h10, ↓reduceIte, h0, finAdd, finSub, Nat.mod_eq_of_lt hr2]
        by_cases hr_1 : r = 1
        · subst hr_1
          have hA : (1 + 1) % K = 2 := Nat.mod_eq_of_lt (by omega)
          have hB : (1 + (K - 1)) % K = 0 := by rw [show 1 + (K - 1) = K by omega, Nat.mod_self]
          simp [hA, hB]
        · by_cases hr_last : r = K - 1
          · subst hr_last
            have hA : (1 + (K - 1)) % K = 0 := by rw [show 1 + (K - 1) = K by omega, Nat.mod_self]
            have hB : (1 + (K - (K - 1))) % K = 2 := by rw [show 1 + (K - (K - 1)) = 2 by omega, Nat.mod_eq_of_lt (by omega)]
            simp [hA, hB]
          · have hA : 2 ≤ (1 + r) % K := by rw [Nat.mod_eq_of_lt (by omega : 1 + r < K)]; omega
            have hB : 2 ≤ (1 + (K - r)) % K := by rw [Nat.mod_eq_of_lt (by omega : 1 + (K - r) < K)]; omega
            simp [hr_1, hr_last, hA, hB]
      · by_cases h2 : d' = ⟨K - 2, by omega⟩
        · subst h2
          have h20 : (⟨K - 2, by omega⟩ : Fin K).1 ≠ 0 := by dsimp; omega
          have h21 : (⟨K - 2, by omega⟩ : Fin K).1 ≠ 1 := by dsimp; omega
          simp only [ckP0_yDim, findDropout_erase, h20, h21, ↓reduceIte, h0, h1, finAdd, finSub, Nat.mod_eq_of_lt hr2]
          by_cases hr_1 : r = 1
          · subst hr_1
            have hA : (K - 2 + 1) % K = K - 1 := by rw [show K - 2 + 1 = K - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            have hB : (K - 2 + (K - 1)) % K = K - 3 := by
              rw [show K - 2 + (K - 1) = (K - 3) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp [hA, hB, show ¬(K - 1 ≤ K - 3) by omega]
          · by_cases hr_last : r = K - 1
            · subst hr_last
              have hA : (K - 2 + (K - 1)) % K = K - 3 := by
                rw [show K - 2 + (K - 1) = (K - 3) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hB : (K - 2 + (K - (K - 1))) % K = K - 1 := by
                rw [show K - 2 + (K - (K - 1)) = K - 1 by omega, Nat.mod_eq_of_lt (by omega)]
              simp [hA, hB, show ¬(K - 1 ≤ K - 3) by omega]
            · have hA : (K - 2 + r) % K ≤ K - 3 := by
                rw [show K - 2 + r = (r - 2) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
              have hB : (K - 2 + (K - r)) % K ≤ K - 3 := by
                rw [show K - 2 + (K - r) = (K - 2 - r) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
              simp [hr_1, hr_last, hA, hB]
        · have hd0 : d'.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have hd1 : d'.1 ≠ 1 := fun h => h1 (Fin.ext h)
          have hd2 : d'.1 ≠ K - 2 := fun h => h2 (Fin.ext h)
          simp only [ckP0_yDim, findDropout_erase, hd0, hd1, hd2, h0, h1, h2, ↓reduceIte]
          rw [if_pos hne_add, if_pos hne_sub]
  rw [Finset.sum_congr rfl (fun d' _ => hterm d')]
  let S3 : Finset (Fin K) := ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase ⟨K - 2, by omega⟩
  have h01 : (⟨1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have h2m : (⟨K - 2, by omega⟩ : Fin K) ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin K)),
      ← Finset.add_sum_erase (Finset.univ.erase _) _ h01,
      ← Finset.add_sum_erase ((Finset.univ.erase _).erase _) _ h2m]
  simp only [↓reduceIte, show (⟨1, by omega⟩ : Fin K) ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff],
    show (⟨K - 2, by omega⟩ : Fin K) ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff]; omega,
    show (⟨K - 2, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff]; omega]
  have hrest : ∑ x ∈ S3,
      (if x = ⟨0, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 0)
       else if x = ⟨1, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 2)
       else if x = ⟨K - 2, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 2)
       else 2) = 2 * (K - 3) := by
    have hcongr : ∀ x ∈ S3,
        (if x = ⟨0, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 0)
         else if x = ⟨1, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 2)
         else if x = ⟨K - 2, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 2)
         else 2) = 2 := by
      intro x hx; simp only [S3, Finset.mem_erase, Finset.mem_univ, and_true] at hx
      simp only [hx.1, hx.2.1, hx.2.2, ↓reduceIte]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    have hcard : S3.card = K - 3 := by
      dsimp only [S3]
      rw [Finset.card_erase_of_mem h2m, Finset.card_erase_of_mem h01,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    rw [hcard]; ring
  change _ + (_ + (_ + ∑ x ∈ S3, _)) = _
  rw [hrest]
  by_cases hr_1 : r = 1 <;> by_cases hr_last : r = K - 1 <;> simp [hr_1, hr_last, show (1 : ℕ) ≠ K - 1 by omega, show K ≠ 2 by omega] <;> omega

end CKP0

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
