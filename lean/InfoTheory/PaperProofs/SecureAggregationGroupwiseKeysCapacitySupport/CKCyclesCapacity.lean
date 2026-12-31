import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.C5CyclesCapacity

/-!
# Theorem 9 Part 1 (General Cycles `C_K`, `K ≥ 4`) and Full Unified Theorem 9 (`thm:c5-k4e`)

This module formalizes the parametric all-field achievability on `C_K` (`K ≥ 4`) from
Theorem 9 Part 1 and Appendix C.2 of the manuscript, and exports the full unified
`thm_c5_k4e` combining Parts 1, 2, and 3:
1. Computable dropout detector `findDropout` and reusable oriented path noise chains
   (`pathChain_sum`, `pathChain_zero_of_sum_zero`) on `C_K`.
2. All-field base layers `ckP1Edge` (`A = [K]` dihedral rate `2/K`, uniform dropout `(K-1)/K`),
   `ckP0` (`j = 1`), and `ckSj` (`2 ≤ j ≤ K / 2`), all valid over every finite field `F`.
3. `thm_ck_all_field`: for every `K ≥ 4` and every finite field `F`,
   `((1 : ℝ), ((K^2 - 4*K + 5 : ℝ) / (K^2 - 3*K + 3 : ℝ))) ∈ CommCapacityRegion (cycleGraph K hK) (K - 1) 0`.
4. `thm_c5_k4e_part1` and unified `thm_c5_k4e` combining Parts 1, 2, and 3 of Theorem 9.
-/

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

open scoped BigOperators

-- ============================================================================
-- Section 1: Computable Dropout Detection & Oriented Path Noise Chains on `C_K`
-- ============================================================================

section CyclePathChains

/-- Computable dropout detector: returns the first `d : Fin K` not in `U1`, or `none`. -/
def findDropout {K : ℕ} (U1 : Finset (Fin K)) : Option (Fin K) :=
  (List.finRange K).find? (fun d => decide (d ∉ U1))

lemma findDropout_univ {K : ℕ} : findDropout (Finset.univ : Finset (Fin K)) = none := by
  simp [findDropout]

lemma findDropout_erase {K : ℕ} (d : Fin K) :
    findDropout (Finset.univ.erase d) = some d := by
  simp only [findDropout, List.find?_eq_some_iff_append]
  have hmem : d ∈ List.finRange K := List.mem_finRange d
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hmem
  refine ⟨by simp, l1, l2, hl, fun b hb => ?_⟩
  simp only [decide_eq_true_eq, Finset.mem_erase, Finset.mem_univ, and_true, not_not]
  by_contra hbd; simp at hbd; subst hbd
  have hnd : (List.finRange K).Nodup := List.nodup_finRange K
  rw [hl, List.nodup_append] at hnd
  exact hnd.2.2 b hb b (List.mem_cons_self ..) rfl

/-- Helper: access key coordinate on `cycleEdgeSub K hK j` from user `k`'s incident keys. -/
def getCK {F : Type} {K d : ℕ} (hK : 4 ≤ K) {k : Fin K}
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin d → F)
    (j : Fin K) (hj : k ∈ (cycleEdgeSub K hK j).1) : Fin d → F :=
  z ⟨cycleEdgeSub K hK j, hj⟩

lemma mem_cycleEdge_left {K : ℕ} (hK : 4 ≤ K) (j : Fin K) : j ∈ (cycleEdgeSub K hK j).1 :=
  Finset.mem_insert_self j _

lemma mem_cycleEdge_right {K : ℕ} (hK : 4 ≤ K) (j : Fin K) :
    haveI : NeZero K := ⟨by omega⟩
    j ∈ (cycleEdgeSub K hK (finSub j 1)).1 := by
  haveI : NeZero K := ⟨by omega⟩
  refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
  ext; simp only [finAdd, finSub]
  rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod]
  rw [show j.1 + (K - 1) + 1 = j.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

/-- Position of `k` along the cyclic walk starting at `s` (`0 ≤ pathPos < K`). -/
def pathPos {K : ℕ} (_hK : 4 ≤ K) (s k : Fin K) : ℕ :=
  (k.1 + (K - s.1)) % K

lemma pathPos_lt {K : ℕ} (hK : 4 ≤ K) (s k : Fin K) : pathPos hK s k < K :=
  Nat.mod_lt _ (by omega)

lemma pathPos_finAdd {K : ℕ} [NeZero K] (hK : 4 ≤ K) (s : Fin K) (r : ℕ) (hr : r < K) :
    pathPos hK s (finAdd s r) = r := by
  haveI : NeZero K := ⟨by omega⟩
  dsimp [pathPos, finAdd]
  have hs := s.2
  rw [Nat.mod_add_mod, show s.1 + r + (K - s.1) = r + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

lemma finAdd_pathPos {K : ℕ} [NeZero K] (hK : 4 ≤ K) (s k : Fin K) :
    finAdd s (pathPos hK s k) = k := by
  haveI : NeZero K := ⟨by omega⟩
  ext; dsimp [pathPos, finAdd]
  have hs := s.2; have hk := k.2
  rw [Nat.add_mod_mod, show s.1 + (k.1 + (K - s.1)) = k.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

lemma finSub_finAdd_one {K : ℕ} [NeZero K] (hK : 4 ≤ K) (s : Fin K) (r : ℕ) (hr : 0 < r) :
    finSub (finAdd s r) 1 = finAdd s (r - 1) := by
  haveI : NeZero K := ⟨by omega⟩
  ext; simp only [finSub, finAdd]
  rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod]
  rw [show s.1 + r + (K - 1) = s.1 + (r - 1) + K by omega, Nat.add_mod_right]

lemma finSub_zero_one {K : ℕ} [NeZero K] (hK : 4 ≤ K) :
    finSub (0 : Fin K) 1 = ⟨K - 1, by omega⟩ := by
  ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_eq_of_lt (by omega : K - 1 < K)]

lemma finSub_mk_zero_one {K : ℕ} [NeZero K] (hK : 4 ≤ K) (h0 : 0 < K) :
    finSub (⟨0, h0⟩ : Fin K) 1 = ⟨K - 1, by omega⟩ := finSub_zero_one hK

lemma finAdd_inj_range {K : ℕ} [NeZero K] (hK : 4 ≤ K) (s : Fin K) {r1 r2 : ℕ}
    (h1 : r1 < K) (h2 : r2 < K) (heq : finAdd s r1 = finAdd s r2) :
    r1 = r2 := by
  have := congrArg (pathPos hK s) heq
  rwa [pathPos_finAdd hK s r1 h1, pathPos_finAdd hK s r2 h2] at this

/-- Telescoping sum of a path noise chain of length `len < K` starting at `s`. -/
lemma pathChain_sum {F : Type} [Field F] {K : ℕ} [NeZero K] (hK : 4 ≤ K) (s : Fin K) (len : ℕ) (hlen : len < K)
    (τ : Fin K → F) (q : Fin K → F) :
    ∑ r ∈ Finset.range (len + 1),
      (τ (finAdd s r) + (if r < len then q (finAdd s r) else 0) -
        (if 0 < r then q (finSub (finAdd s r) 1) else 0)) =
    ∑ r ∈ Finset.range (len + 1), τ (finAdd s r) := by
  haveI : NeZero K := ⟨by omega⟩
  have hsplit : ∀ r ∈ Finset.range (len + 1),
      τ (finAdd s r) + (if r < len then q (finAdd s r) else 0) -
        (if 0 < r then q (finSub (finAdd s r) 1) else 0) =
      τ (finAdd s r) + ((if r < len then q (finAdd s r) else 0) -
        (if 0 < r then q (finAdd s (r - 1)) else 0)) := by
    intro r _
    by_cases h1 : r < len <;> by_cases h2 : 0 < r <;> simp only [h1, h2, ↓reduceIte]
    · rw [finSub_finAdd_one hK s r h2]; ring
    · ring
    · rw [finSub_finAdd_one hK s r h2]; ring
    · ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  suffices h0 : ∑ r ∈ Finset.range (len + 1),
      ((if r < len then q (finAdd s r) else 0) - (if 0 < r then q (finAdd s (r - 1)) else 0)) = 0 by
    rw [h0, add_zero]
  rw [Finset.sum_sub_distrib]
  have hA : ∑ r ∈ Finset.range (len + 1), (if r < len then q (finAdd s r) else 0) =
      ∑ r ∈ Finset.range len, q (finAdd s r) := by
    rw [Finset.sum_range_succ, if_neg (lt_irrefl len), add_zero]
    exact Finset.sum_congr rfl fun r hr => if_pos (Finset.mem_range.mp hr)
  have hB : ∑ r ∈ Finset.range (len + 1), (if 0 < r then q (finAdd s (r - 1)) else 0) =
      ∑ r ∈ Finset.range len, q (finAdd s r) := by
    rw [Finset.sum_range_succ', if_neg (lt_irrefl 0), add_zero]
    exact Finset.sum_congr rfl fun r _ => by simp only [Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel]
  rw [hA, hB, sub_self]

/-- Key-shift zeroing of a path noise chain: if `∑_{r ≤ len} τ(s + r) = 0`, setting
    `q(s + r) = -∑_{t ≤ r} τ(s + t)` (`r < len`) makes every chain output vanish! -/
lemma pathChain_zero_of_sum_zero {F : Type} [Field F] {K : ℕ} [NeZero K] (hK : 4 ≤ K) (s : Fin K) (len : ℕ) (hlen : len < K)
    (τ : Fin K → F) (hsum : ∑ r ∈ Finset.range (len + 1), τ (finAdd s r) = 0) :
    ∀ r ≤ len,
      let q : Fin K → F := fun j =>
        let p := pathPos hK s j
        if p < len then -(∑ t ∈ Finset.range (p + 1), τ (finAdd s t)) else 0
      τ (finAdd s r) + (if r < len then q (finAdd s r) else 0) -
        (if 0 < r then q (finSub (finAdd s r) 1) else 0) = 0 := by
  intro r hr
  dsimp only
  set q : Fin K → F := fun j => let p := pathPos hK s j; if p < len then -(∑ t ∈ Finset.range (p + 1), τ (finAdd s t)) else 0
  by_cases hlt : r < len
  · by_cases hpos : 0 < r
    · simp only [hlt, hpos, ↓reduceIte, finSub_finAdd_one hK s r hpos, q,
        pathPos_finAdd hK s r (by omega), pathPos_finAdd hK s (r - 1) (by omega),
        show r - 1 < len by omega]
      rw [show r + 1 = (r - 1 + 1) + 1 by omega, Finset.sum_range_succ, show r - 1 + 1 = r by omega]
      ring
    · have hr0 : r = 0 := by omega
      subst hr0
      have hps : pathPos hK s s = 0 := by simp [pathPos, show s.1 + (K - s.1) = K by omega]
      simp only [hlt, lt_irrefl, ↓reduceIte, finAdd_zero, q, hps, Nat.zero_add, Finset.sum_range_one]
      ring
  · have hrlen : r = len := by omega
    rw [hrlen]
    by_cases hpos : 0 < len
    · simp only [lt_irrefl, hpos, ↓reduceIte, finSub_finAdd_one hK s len hpos, q,
        pathPos_finAdd hK s (len - 1) (by omega), show len - 1 < len by omega]
      have h1 : ∑ t ∈ Finset.range (len - 1 + 1), τ (finAdd s t) + τ (finAdd s len) = 0 := by
        rw [show len - 1 + 1 = len by omega, ← Finset.sum_range_succ]; exact hsum
      linear_combination h1
    · have hlen0 : len = 0 := by omega
      rw [hlen0] at hsum ⊢
      simp only [lt_irrefl, ↓reduceIte, add_zero, sub_zero]
      simpa using hsum

/-- Helper: construct a key assignment on `(cycleGraph K hK).edges` from `f : Fin K → Fin d → F`. -/
noncomputable def mkCK {F : Type} {K d : ℕ} (hK : 4 ≤ K) (f : Fin K → Fin d → F) :
    ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, Fin d → F :=
  fun e => f ((cycleEdgeSub_bijective K hK).2 e).choose

lemma mkCK_cycleEdge {F : Type} {K d : ℕ} (hK : 4 ≤ K) (f : Fin K → Fin d → F) (j : Fin K) :
    mkCK hK f (cycleEdgeSub K hK j) = f j := by
  have hc : ((cycleEdgeSub_bijective K hK).2 (cycleEdgeSub K hK j)).choose = j :=
    (cycleEdgeSub_bijective K hK).1 ((cycleEdgeSub_bijective K hK).2 (cycleEdgeSub K hK j)).choose_spec
  simp only [mkCK, hc]

/-- Helper: sum over `Finset.range K` of `g (finAdd s r)` equals `∑ k : Fin K, g k`. -/
lemma sum_range_finAdd {M : Type*} [AddCommMonoid M] {K : ℕ} [NeZero K] (hK : 4 ≤ K) (s : Fin K) (g : Fin K → M) :
    ∑ r ∈ Finset.range K, g (finAdd s r) = ∑ k : Fin K, g k := by
  haveI : NeZero K := ⟨by omega⟩
  have hbij : Function.Bijective (fun r : Fin K => finAdd s r.1) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro r1 r2 heq; exact Fin.ext (finAdd_inj_range hK s r1.2 r2.2 heq)
  rw [← Fin.sum_univ_eq_sum_range (fun r => g (finAdd s r)) K]
  exact Equiv.sum_comp (Equiv.ofBijective _ hbij) g

/-- Helper: sum over `Finset.range (K - 1)` of `g (finAdd (finAdd d 1) r)` equals `∑ k ∈ univ.erase d, g k`. -/
lemma sum_range_finAdd_erase {M : Type*} [AddCommMonoid M] {K : ℕ} [NeZero K] (hK : 4 ≤ K) (d : Fin K) (g : Fin K → M) :
    ∑ r ∈ Finset.range (K - 1), g (finAdd (finAdd d 1) r) = ∑ k ∈ Finset.univ.erase d, g k := by
  haveI : NeZero K := ⟨by omega⟩
  have hlast : finAdd (finAdd d 1) (K - 1) = d := by
    ext; simp only [finAdd]; rw [Nat.mod_add_mod, show d.1 + 1 + (K - 1) = d.1 + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt d.2]
  symm
  refine Finset.sum_bij (fun k _ => pathPos hK (finAdd d 1) k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range]
    have hkd : k ≠ d := (Finset.mem_erase.mp hk).1
    have hlt := pathPos_lt hK (finAdd d 1) k
    by_contra hge
    have hpos : pathPos hK (finAdd d 1) k = K - 1 := by omega
    have := finAdd_pathPos hK (finAdd d 1) k
    rw [hpos, hlast] at this
    exact hkd this.symm
  · intro k1 _ k2 _ heq
    have h1 := finAdd_pathPos hK (finAdd d 1) k1
    have h2 := finAdd_pathPos hK (finAdd d 1) k2
    rw [← h1, ← h2, heq]
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨finAdd (finAdd d 1) r, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
      pathPos_finAdd hK (finAdd d 1) r (by omega)⟩
    intro heq
    have h1 := pathPos_finAdd hK (finAdd d 1) r (by omega)
    have h2 := pathPos_finAdd hK (finAdd d 1) (K - 1) (by omega)
    rw [hlast] at h2; rw [heq] at h1; omega
  · intro k _
    rw [finAdd_pathPos hK (finAdd d 1) k]

end CyclePathChains

-- ============================================================================
-- Section 2: All-Field `C_K` (`K ≥ 4`) Base Layer `ckP1Edge` (`P_1edge` / `P_1edge_miracle`)
-- ============================================================================

section CKP1Edge

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- Active-sender specification for `ckP1Edge`:
    - `U1 = univ`: `{0, K - 1}` (2 users)
    - `U1 = univ.erase 0`: `{K - 1}` (1 user)
    - `U1 = univ.erase 1`: `{2, ..., K - 1}` (`K - 2` users)
    - `U1 = univ.erase d` (`d ≥ 2`): `univ.erase d` (`K - 1` users) -/
def ckP1Edge_yDim (K : ℕ) (_hK : 4 ≤ K) (U1 : Finset (Fin K)) (k : Fin K) : ℕ :=
  match findDropout U1 with
  | none => if k.1 = 0 ∨ k.1 = K - 1 then 1 else 0
  | some d =>
    if d.1 = 0 then if k.1 = K - 1 then 1 else 0
    else if d.1 = 1 then if 2 ≤ k.1 then 1 else 0
    else if k ≠ d then 1 else 0

/-- Round-1 masks of `ckP1Edge`:
    `M_0 = b`, `M_1 = z_1`, `M_t = z_t - z_{t-1}` (`2 ≤ t ≤ K - 2`), `M_{K-1} = a - z_{K-2}`. -/
def ckP1Edge_enc1 (K : ℕ) (hK : 4 ≤ K) (k : Fin K) (w : Fin 1 → F)
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin 3 → F) : Fin 1 → F :=
  haveI : NeZero K := ⟨by omega⟩
  if k.1 = 0 then
    ![w 0 + getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1]
  else if k.1 = 1 then
    ![w 0 + getCK hK z k (mem_cycleEdge_left hK k) 0]
  else
    ![w 0 + getCK hK z k (mem_cycleEdge_left hK k) 0 - getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0]

/-- Local Round-2 target `τ_k` of `ckP1Edge` for dropout `d` (`1 ≤ d < K`). -/
def ckP1Edge_tau (K : ℕ) (hK : 4 ≤ K) (d k : Fin K)
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin 3 → F) : F :=
  haveI : NeZero K := ⟨by omega⟩
  if d.1 = K - 1 then
    (if k.1 = 0 then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1 else 0) +
    (if k.1 = K - 2 then getCK hK z k (mem_cycleEdge_left hK k) 0 else 0)
  else
    (if k.1 = d.1 + 1 then -getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 else 0) +
    (if k.1 = K - 1 then getCK hK z k (mem_cycleEdge_left hK k) 0 + getCK hK z k (mem_cycleEdge_left hK k) 1 else 0) +
    (if 2 ≤ d.1 ∧ k.1 = d.1 - 1 then getCK hK z k (mem_cycleEdge_left hK k) 0 else 0)

/-- Non-dependent scalar Round-2 value of `ckP1Edge` (since `yDim ∈ {0, 1}`). -/
def ckP1Edge_val (K : ℕ) (hK : 4 ≤ K) (U1 : Finset (Fin K)) (k : Fin K)
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin 3 → F) : F :=
  haveI : NeZero K := ⟨by omega⟩
  match findDropout U1 with
  | none =>
    if k.1 = 0 ∨ k.1 = K - 1 then
      if k.1 = 0 then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 0 + getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 1
      else getCK hK z k (mem_cycleEdge_left hK k) 0 + getCK hK z k (mem_cycleEdge_left hK k) 1
    else 0
  | some d =>
    if d.1 = 0 then (if k.1 = K - 1 then getCK hK z k (mem_cycleEdge_left hK k) 0 else 0)
    else if d.1 = 1 then
      if 2 ≤ k.1 then
        let r := pathPos hK ⟨2, by omega⟩ k
        ckP1Edge_tau F K hK d k z +
          (if r < K - 3 then getCK hK z k (mem_cycleEdge_left hK k) 2 else 0) -
          (if 0 < r then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 2 else 0)
      else 0
    else if k ≠ d then
      let r := pathPos hK (finAdd d 1) k
      ckP1Edge_tau F K hK d k z +
        (if r < K - 2 then getCK hK z k (mem_cycleEdge_left hK k) 2 else 0) -
        (if 0 < r then getCK hK z (finSub k 1) (mem_cycleEdge_right hK k) 2 else 0)
    else 0

def ckP1Edge_enc2 (K : ℕ) (hK : 4 ≤ K) (U1 : Finset (Fin K)) (k : Fin K)
    (z : ∀ e : {e : ↥(Hypergraph.cycleGraph K hK).edges // k ∈ e.1}, Fin 3 → F) :
    Fin (ckP1Edge_yDim K hK U1 k) → F :=
  fun _ => ckP1Edge_val F K hK U1 k z

/-- All-field `C_K` (`K ≥ 4`) base layer `ckP1Edge` (`L = 1`, `A = [K]` dihedral rate `2/K`,
    uniform dropout dihedral rate `(K - 1) / K`). -/
abbrev ckP1Edge (K : ℕ) (hK : 4 ≤ K) : LinearSecAgg F (Hypergraph.cycleGraph K hK) (K - 1) 0 where
  L := 1
  hL := by omega
  xDim := fun _ => 1
  yDim := fun U1 _ k => ckP1Edge_yDim K hK U1 k
  keyDim := fun _ => 3
  enc1 := ckP1Edge_enc1 F K hK
  enc1_add := fun k w1 w2 z1 z2 => by
    funext l; fin_cases l
    simp only [ckP1Edge_enc1, Pi.add_apply, getCK]
    split_ifs <;> (simp; ring)
  enc2 := fun U1 _ k _ _ z => ckP1Edge_enc2 F K hK U1 k z
  enc2_add := fun U1 _ k _ _ _ z1 z2 => by
    funext _; simp only [ckP1Edge_enc2, ckP1Edge_val, Pi.add_apply]
    have htau_add : ∀ d : Fin K, ckP1Edge_tau F K hK d k (z1 + z2) =
        ckP1Edge_tau F K hK d k z1 + ckP1Edge_tau F K hK d k z2 := fun d => by
      simp only [ckP1Edge_tau, getCK, Pi.add_apply]
      by_cases hlast : d.1 = K - 1 <;> simp only [hlast, ↓reduceIte] <;> split_ifs <;> ring
    cases findDropout U1 with
    | none =>
      dsimp only; split_ifs <;> (try simp only [getCK, Pi.add_apply]) <;> ring
    | some d =>
      dsimp only; split_ifs <;> (try simp only [htau_add d, getCK, Pi.add_apply]) <;> ring

/-- Exact Round-1 mask sum of `ckP1Edge` over all `K` users: `∑ M_k = a + b`. -/
lemma ckP1Edge_enc1_sum_all (K : ℕ) (hK : 4 ≤ K) (w : Fin K → Fin 1 → F)
    (z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F) :
    ∑ k : Fin K, ckP1Edge_enc1 F K hK k (w k) (fun e => z e.1) 0 =
      (∑ k : Fin K, w k 0) + z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 + z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 1 := by
  haveI : NeZero K := ⟨by omega⟩
  have hsub0 : finSub (⟨0, by omega⟩ : Fin K) 1 = ⟨K - 1, by omega⟩ := by
    ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_eq_of_lt (by omega : K - 1 < K)]
  let m : Fin K → F := fun k =>
    if k.1 = 0 then z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 1
    else if k.1 = 1 then z (cycleEdgeSub K hK k) 0
    else z (cycleEdgeSub K hK k) 0 - z (cycleEdgeSub K hK (finSub k 1)) 0
  have hrew : ∀ k : Fin K, ckP1Edge_enc1 F K hK k (w k) (fun e => z e.1) 0 = w k 0 + m k := by
    intro k; simp only [ckP1Edge_enc1, m, getCK]
    split_ifs with h0 h1
    · have hsub_k : finSub k 1 = ⟨K - 1, by omega⟩ := by
        rw [show k = ⟨0, by omega⟩ from Fin.ext h0]; exact finSub_mk_zero_one hK (by omega)
      rw [hsub_k]; simp [Matrix.cons_val_zero]
    · simp [Matrix.cons_val_zero]
    · simp [Matrix.cons_val_zero]; ring
  simp_rw [hrew, Finset.sum_add_distrib]
  suffices hm : ∑ k : Fin K, m k = z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 + z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 1 by
    rw [hm]; ring
  have hsum_range : ∑ k : Fin K, m k = ∑ i ∈ Finset.range K, (if h : i < K then m ⟨i, h⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < K then m ⟨i, h⟩ else 0) K]
    exact Finset.sum_congr rfl fun k _ => by simp [k.2]
  rw [hsum_range]
  -- Split `i = 0`, `i = 1`, ..., `i = K - 1` via `sum_range_succ'`
  have h0 : ∑ i ∈ Finset.range K, (if h : i < K then m ⟨i, h⟩ else 0) =
      z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 1 +
      ∑ i ∈ Finset.range (K - 1), (if h : i + 1 < K then m ⟨i + 1, h⟩ else 0) := by
    have hKeq : Finset.range K = Finset.range ((K - 1) + 1) := by congr 1; omega
    rw [hKeq, Finset.sum_range_succ', add_comm]
    simp [m, show (0 : ℕ) < K by omega]
  rw [h0]
  -- Telescoping sum of `i = 1 .. K - 1` equals `z (e_{K-1}) 0`!
  have htel : ∀ (n : ℕ) (_hn1 : 1 ≤ n) (hnK : n ≤ K - 1),
      ∑ i ∈ Finset.range n, (if h : i + 1 < K then m ⟨i + 1, h⟩ else 0) =
        z (cycleEdgeSub K hK ⟨n, by omega⟩) 0 := by
    intro n hn1 hnK
    induction n with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; simp [m, show (1 : ℕ) < K by omega]
      · rw [Finset.sum_range_succ, ih (by omega) (by omega)]
        have hrK : r + 1 < K := by omega
        rw [dif_pos hrK]
        simp only [m, show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega, ↓reduceIte]
        have hprev : finSub (⟨r + 1, by omega⟩ : Fin K) 1 = ⟨r, by omega⟩ := by
          ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
          rw [show r + 1 + (K - 1) = r + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprev]; ring
  rw [htel (K - 1) (by omega) le_rfl]; ring

lemma ckP1Edge_dec (K : ℕ) (hK : 4 ≤ K) :
    ∀ (U1 U2 : Finset (Fin K)) (hU1 : K - 1 ≤ U1.card) (hsub : U2 ⊆ U1), K - 1 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin 1 → F) × (∀ k : ↥U2, Fin (ckP1Edge_yDim K hK U1 k.1) → F)) → (Fin 1 → F),
        ∀ ω : (ckP1Edge F K hK).toSecAggScheme.Omega,
          dec ((ckP1Edge F K hK).toSecAggScheme.XSet U1 ω, (ckP1Edge F K hK).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (ckP1Edge F K hK).toSecAggScheme.Sigma U1 ω := by
  haveI : NeZero K := ⟨by omega⟩
  intro U1 U2 hU1 hsub hU2
  rcases finset_card_ge_pred_cases U1 hU1 with rfl | ⟨d, rfl⟩
  · -- `U1 = univ`: either `0 ∈ U2` or `K - 1 ∈ U2` (since `U2.card ≥ K - 1` and `0 ≠ K - 1`).
    have h0or : (⟨0, by omega⟩ : Fin K) ∈ U2 ∨ (⟨K - 1, by omega⟩ : Fin K) ∈ U2 := by
      by_contra hnot; push_neg at hnot
      have hsub2 : U2 ⊆ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨K - 1, by omega⟩ := by
        intro x hx; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hnot.2 (h ▸ hx), fun h => hnot.1 (h ▸ hx)⟩
      have hle := Finset.card_le_card hsub2
      have hne : (⟨K - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      rw [Finset.card_erase_of_mem hne, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at hle
      omega
    rcases h0or with h0in | hlastin
    · refine ⟨fun p => ![(∑ k : Fin K, p.1 ⟨k, Finset.mem_univ _⟩ 0) -
          p.2 ⟨⟨0, by omega⟩, h0in⟩ ⟨0, by simp [ckP1Edge_yDim, findDropout_univ]⟩], fun ω => ?_⟩
      funext l; fin_cases l
      let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
      let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
      change (∑ k : Fin K, ckP1Edge_enc1 F K hK k (w k) (fun e => z e.1) 0) -
        ckP1Edge_enc2 F K hK Finset.univ ⟨0, by omega⟩ (fun e => z e.1)
          ⟨0, by simp [ckP1Edge_yDim, findDropout_univ]⟩ = ∑ k : Fin K, w k 0
      rw [ckP1Edge_enc1_sum_all F K hK w z]
      simp [ckP1Edge_enc2, ckP1Edge_val, findDropout_univ, getCK]
      have hsub : ∀ (inst : NeZero K), @finSub K inst 0 1 = ⟨K - 1, by omega⟩ := fun inst => @finSub_zero_one K inst hK
      rw [hsub]; ring
    · refine ⟨fun p => ![(∑ k : Fin K, p.1 ⟨k, Finset.mem_univ _⟩ 0) -
          p.2 ⟨⟨K - 1, by omega⟩, hlastin⟩ ⟨0, by simp [ckP1Edge_yDim, findDropout_univ]⟩], fun ω => ?_⟩
      funext l; fin_cases l
      let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
      let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
      change (∑ k : Fin K, ckP1Edge_enc1 F K hK k (w k) (fun e => z e.1) 0) -
        ckP1Edge_enc2 F K hK Finset.univ ⟨K - 1, by omega⟩ (fun e => z e.1)
          ⟨0, by simp [ckP1Edge_yDim, findDropout_univ]⟩ = ∑ k : Fin K, w k 0
      rw [ckP1Edge_enc1_sum_all F K hK w z]
      simp [ckP1Edge_enc2, ckP1Edge_val, findDropout_univ, getCK]
      rw [if_neg (by omega : K - 1 ≠ 0)]; ring
  · -- `U1 = univ.erase d`: `U2 = U1`!
    have hEq : U2 = Finset.univ.erase d := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    by_cases hd0 : d.1 = 0
    · rcases d with ⟨dv, hdv⟩; dsimp only at hd0; subst hd0
      have hlast_mem : (⟨K - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      refine ⟨fun p => ![(∑ k : ↥(Finset.univ.erase (⟨0, by omega⟩ : Fin K)), p.1 k 0) -
          p.2 ⟨⟨K - 1, by omega⟩, hlast_mem⟩
            ⟨0, by simp [ckP1Edge_yDim, findDropout_erase]⟩], fun ω => ?_⟩
      funext l; fin_cases l
      let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
      let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
      change (∑ k : ↥(Finset.univ.erase (⟨0, by omega⟩ : Fin K)),
          ckP1Edge_enc1 F K hK k.1 (w k.1) (fun e => z e.1) 0) -
        ckP1Edge_enc2 F K hK (Finset.univ.erase ⟨0, by omega⟩) ⟨K - 1, by omega⟩ (fun e => z e.1)
          ⟨0, by simp [ckP1Edge_yDim, findDropout_erase]⟩ =
        ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin K), w k 0
      rw [Finset.sum_coe_sort (Finset.univ.erase (⟨0, by omega⟩ : Fin K))
            (fun k => ckP1Edge_enc1 F K hK k (w k) (fun e => z e.1) 0),
          Finset.sum_erase_eq_sub (Finset.mem_univ _),
          ckP1Edge_enc1_sum_all F K hK w z,
          Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      simp [ckP1Edge_enc1, ckP1Edge_enc2, ckP1Edge_val, findDropout_erase, getCK]
      have hsub : ∀ (inst : NeZero K), @finSub K inst 0 1 = ⟨K - 1, by omega⟩ := fun inst => @finSub_zero_one K inst hK
      rw [hsub]; ring
    · by_cases hd1 : d.1 = 1
      · rcases d with ⟨dv, hdv⟩; dsimp only at hd0 hd1; subst hd1
        let s : Fin K := ⟨2, by omega⟩
        have hmem_s : ∀ r ∈ Finset.range (K - 2), finAdd s r ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin K) := by
          intro r hr; rw [Finset.mem_range] at hr
          refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
          have hv := congrArg Fin.val h; simp only [finAdd, s] at hv
          rw [Nat.mod_eq_of_lt (by omega : 2 + r < K)] at hv; omega
        have hge2 : ∀ r ∈ Finset.range (K - 2), 2 ≤ (finAdd s r).1 := by
          intro r hr; rw [Finset.mem_range] at hr
          simp only [finAdd, s]; rw [Nat.mod_eq_of_lt (by omega : 2 + r < K)]; omega
        refine ⟨fun p => ![(∑ k : ↥(Finset.univ.erase (⟨1, by omega⟩ : Fin K)), p.1 k 0) -
            ∑ r ∈ Finset.range (K - 2),
              if hr : r ∈ Finset.range (K - 2) then
                p.2 ⟨finAdd s r, hmem_s r hr⟩
                  ⟨0, by simp [ckP1Edge_yDim, findDropout_erase, hge2 r hr]⟩
              else 0], fun ω => ?_⟩
        funext l; fin_cases l
        let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
        let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
        change (∑ k : ↥(Finset.univ.erase (⟨1, by omega⟩ : Fin K)),
            ckP1Edge_enc1 F K hK k.1 (w k.1) (fun e => z e.1) 0) -
          (∑ r ∈ Finset.range (K - 2), if hr : r ∈ Finset.range (K - 2) then
            ckP1Edge_enc2 F K hK (Finset.univ.erase ⟨1, by omega⟩) (finAdd s r) (fun e => z e.1)
              ⟨0, by simp [ckP1Edge_yDim, findDropout_erase, hge2 r hr]⟩ else 0) =
          ∑ k ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin K), w k 0
        let τ : Fin K → F := fun k => ckP1Edge_tau F K hK ⟨1, by omega⟩ k (fun e => z e.1)
        let q : Fin K → F := fun j => z (cycleEdgeSub K hK j) 2
        have hYsum : (∑ r ∈ Finset.range (K - 2), if hr : r ∈ Finset.range (K - 2) then
            ckP1Edge_enc2 F K hK (Finset.univ.erase ⟨1, by omega⟩) (finAdd s r) (fun e => z e.1)
              ⟨0, by simp [ckP1Edge_yDim, findDropout_erase, hge2 r hr]⟩ else 0) =
            ∑ r ∈ Finset.range (K - 2), τ (finAdd s r) := by
          have hterm : ∀ r ∈ Finset.range (K - 2),
              (if hr : r ∈ Finset.range (K - 2) then
                ckP1Edge_enc2 F K hK (Finset.univ.erase ⟨1, by omega⟩) (finAdd s r) (fun e => z e.1)
                  ⟨0, by simp [ckP1Edge_yDim, findDropout_erase, hge2 r hr]⟩ else 0) =
              τ (finAdd s r) + (if r < K - 3 then q (finAdd s r) else 0) -
                (if 0 < r then q (finSub (finAdd s r) 1) else 0) := by
            intro r hr
            rw [dif_pos hr]
            have hpos := pathPos_finAdd hK s r (by rw [Finset.mem_range] at hr; omega)
            simp only [ckP1Edge_enc2, ckP1Edge_val, findDropout_erase, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
              hge2 r hr, getCK, τ, q]
            dsimp only [s] at hpos ⊢; rw [hpos]
          rw [Finset.sum_congr rfl hterm]
          have hpc := pathChain_sum hK s (K - 3) (by omega) τ q
          rwa [show K - 3 + 1 = K - 2 by omega] at hpc
        rw [hYsum]
        -- Compute `∑_{r < K - 2} τ (finAdd s r)`: only `r = 0` (`k = 2`) and `r = K - 3` (`k = K - 1`) contribute!
        have hτsum : ∑ r ∈ Finset.range (K - 2), τ (finAdd s r) =
            -z (cycleEdgeSub K hK ⟨1, by omega⟩) 0 +
            z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 + z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 1 := by
          have hsplit : ∀ r ∈ Finset.range (K - 2),
              τ (finAdd s r) =
                (if r = 0 then -z (cycleEdgeSub K hK ⟨1, by omega⟩) 0 else 0) +
                (if r = K - 3 then z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 +
                  z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 1 else 0) := by
            intro r hr; rw [Finset.mem_range] at hr
            have hval : (finAdd s r).1 = 2 + r := by
              simp [finAdd, s, Nat.mod_eq_of_lt (by omega : 2 + r < K)]
            simp only [τ, ckP1Edge_tau, show (1 : ℕ) ≠ K - 1 by omega, ↓reduceIte, hval,
              show ¬(2 ≤ (1 : ℕ) ∧ 2 + r = 1 - 1) by omega, add_zero, getCK]
            have h1 : (2 + r = 2) ↔ r = 0 := by omega
            have h2 : (2 + r = K - 1) ↔ r = K - 3 := by omega
            simp only [h1, h2]
            congr 1
            · split_ifs with h0
              · subst h0; congr 3; ext; simp [finSub, finAdd, s, Nat.mod_eq_of_lt (by omega : 1 < K),
                  Nat.mod_eq_of_lt (by omega : 2 < K)]
                rw [show 2 + (K - 1) = 1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · simp
            · split_ifs with hK3
              · subst hK3; have heq : finAdd s (K - 3) = ⟨K - 1, by omega⟩ := Fin.ext (by
                  simp [finAdd, s, Nat.mod_eq_of_lt (by omega : 2 + (K - 3) < K)]; omega)
                rw [heq]
              · simp
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
          rw [Finset.sum_ite_eq' (Finset.range (K - 2)) 0, if_pos (Finset.mem_range.mpr (by omega)),
              Finset.sum_ite_eq' (Finset.range (K - 2)) (K - 3), if_pos (Finset.mem_range.mpr (by omega))]
          ring
        rw [hτsum]
        rw [Finset.sum_coe_sort (Finset.univ.erase (⟨1, by omega⟩ : Fin K))
              (fun k => ckP1Edge_enc1 F K hK k (w k) (fun e => z e.1) 0),
            Finset.sum_erase_eq_sub (Finset.mem_univ _),
            ckP1Edge_enc1_sum_all F K hK w z,
            Finset.sum_erase_eq_sub (Finset.mem_univ _)]
        simp only [ckP1Edge_enc1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, getCK, Matrix.cons_val_zero]
        ring
      · -- `2 ≤ d.1`: all `K - 1` surviving users send along the chain starting at `s = finAdd d 1`!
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
            ∑ r ∈ Finset.range (K - 1),
              if hr : r ∈ Finset.range (K - 1) then
                p.2 ⟨finAdd s r, hmem_s r hr⟩
                  ⟨0, by simp [ckP1Edge_yDim, findDropout_erase, hd0, hd1, (Finset.mem_erase.mp (hmem_s r hr)).1]⟩
              else 0], fun ω => ?_⟩
        funext l; fin_cases l
        let w : Fin K → Fin 1 → F := fun k => ω (Sum.inl k)
        let z : ↥(Hypergraph.cycleGraph K hK).edges → Fin 3 → F := fun e => ω (Sum.inr e)
        change (∑ k : ↥(Finset.univ.erase d),
            ckP1Edge_enc1 F K hK k.1 (w k.1) (fun e => z e.1) 0) -
          (∑ r ∈ Finset.range (K - 1), if hr : r ∈ Finset.range (K - 1) then
            ckP1Edge_enc2 F K hK (Finset.univ.erase d) (finAdd s r) (fun e => z e.1)
              ⟨0, by simp [ckP1Edge_yDim, findDropout_erase, hd0, hd1, (Finset.mem_erase.mp (hmem_s r hr)).1]⟩ else 0) =
          ∑ k ∈ Finset.univ.erase d, w k 0
        let τ : Fin K → F := fun k => ckP1Edge_tau F K hK d k (fun e => z e.1)
        let q : Fin K → F := fun j => z (cycleEdgeSub K hK j) 2
        have hYsum : (∑ r ∈ Finset.range (K - 1), if hr : r ∈ Finset.range (K - 1) then
            ckP1Edge_enc2 F K hK (Finset.univ.erase d) (finAdd s r) (fun e => z e.1)
              ⟨0, by simp [ckP1Edge_yDim, findDropout_erase, hd0, hd1, (Finset.mem_erase.mp (hmem_s r hr)).1]⟩ else 0) =
            ∑ k ∈ Finset.univ.erase d, τ k := by
          have hterm : ∀ r ∈ Finset.range (K - 1),
              (if hr : r ∈ Finset.range (K - 1) then
                ckP1Edge_enc2 F K hK (Finset.univ.erase d) (finAdd s r) (fun e => z e.1)
                  ⟨0, by simp [ckP1Edge_yDim, findDropout_erase, hd0, hd1, (Finset.mem_erase.mp (hmem_s r hr)).1]⟩ else 0) =
              τ (finAdd s r) + (if r < K - 2 then q (finAdd s r) else 0) -
                (if 0 < r then q (finSub (finAdd s r) 1) else 0) := by
            intro r hr
            rw [dif_pos hr]
            have hpos := pathPos_finAdd hK s r (by rw [Finset.mem_range] at hr; omega)
            simp only [ckP1Edge_enc2, ckP1Edge_val, findDropout_erase, hd0, hd1, ↓reduceIte, getCK, τ, q]
            rw [if_pos (Finset.mem_erase.mp (hmem_s r hr)).1]
            dsimp only [s] at hpos ⊢; rw [hpos]
          rw [Finset.sum_congr rfl hterm]
          have hpc := pathChain_sum hK s (K - 2) (by omega) τ q
          rw [show K - 2 + 1 = K - 1 by omega] at hpc
          rw [hpc, sum_range_finAdd_erase hK d τ]
        rw [hYsum]
        -- Evaluate `∑_{k ∈ univ.erase d} τ k` in both subcases `d = K - 1` and `2 ≤ d ≤ K - 2`!
        have hτsum : ∑ k ∈ Finset.univ.erase d, τ k =
            z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 + z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 1 -
              (z (cycleEdgeSub K hK d) 0 - z (cycleEdgeSub K hK (finSub d 1)) 0) := by
          by_cases hdlast : d.1 = K - 1
          · rcases d with ⟨dv, hdv⟩; dsimp only at hd0 hd1 hdlast; subst hdlast
            have h0in : (⟨0, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨K - 1, by omega⟩ := by
              simp [Fin.ext_iff]; omega
            have h2in : (⟨K - 2, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨K - 1, by omega⟩ := by
              simp [Fin.ext_iff]; omega
            have hsub0 : finSub (⟨0, by omega⟩ : Fin K) 1 = ⟨K - 1, by omega⟩ := by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_eq_of_lt (by omega : K - 1 < K)]
            have hsublast : finSub (⟨K - 1, by omega⟩ : Fin K) 1 = ⟨K - 2, by omega⟩ := by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [show K - 1 + (K - 1) = (K - 2) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsplit : ∀ k ∈ Finset.univ.erase (⟨K - 1, by omega⟩ : Fin K),
                τ k = (if k = ⟨0, by omega⟩ then z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 1 else 0) +
                      (if k = ⟨K - 2, by omega⟩ then z (cycleEdgeSub K hK ⟨K - 2, by omega⟩) 0 else 0) := by
              intro k _
              simp only [τ, ckP1Edge_tau, ↓reduceIte, getCK, Fin.ext_iff]
              congr 1
              · split_ifs with h0
                · have hk0 : k = ⟨0, by omega⟩ := Fin.ext h0; rw [hk0, finSub_mk_zero_one hK (by omega)]
                · simp
              · split_ifs with h2
                · have hk2 : k = ⟨K - 2, by omega⟩ := Fin.ext h2; rw [hk2]
                · simp
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
                Finset.sum_ite_eq' _ (⟨0, by omega⟩ : Fin K), if_pos h0in,
                Finset.sum_ite_eq' _ (⟨K - 2, by omega⟩ : Fin K), if_pos h2in, hsublast]
            ring
          · have hd2 : 2 ≤ d.1 := by omega
            have hdK := d.2
            have hdlt : d.1 < K - 1 := by omega
            have hdp1_in : (⟨d.1 + 1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by
              simp [Fin.ext_iff]
            have hlast_in : (⟨K - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by
              simp [Fin.ext_iff]; omega
            have hdm1_in : (⟨d.1 - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by
              simp [Fin.ext_iff]; omega
            have hsub_dp1 : finSub (⟨d.1 + 1, by omega⟩ : Fin K) 1 = d := by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [show d.1 + 1 + (K - 1) = d.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt d.2]
            have hsub_d : finSub d 1 = ⟨d.1 - 1, by omega⟩ := by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [show d.1 + (K - 1) = (d.1 - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsplit : ∀ k ∈ Finset.univ.erase d,
                τ k = (if k = ⟨d.1 + 1, by omega⟩ then -z (cycleEdgeSub K hK d) 0 else 0) +
                      (if k = ⟨K - 1, by omega⟩ then z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 0 +
                        z (cycleEdgeSub K hK ⟨K - 1, by omega⟩) 1 else 0) +
                      (if k = ⟨d.1 - 1, by omega⟩ then z (cycleEdgeSub K hK ⟨d.1 - 1, by omega⟩) 0 else 0) := by
              intro k _
              simp only [τ, ckP1Edge_tau, hdlast, ↓reduceIte, hd2, true_and, getCK, Fin.ext_iff]
              congr 1; congr 1
              · split_ifs with h1
                · have hk : k = ⟨d.1 + 1, by omega⟩ := Fin.ext h1; rw [hk]; rw [hsub_dp1]
                · simp
              · split_ifs with h2
                · have hk : k = ⟨K - 1, by omega⟩ := Fin.ext h2; rw [hk]
                · simp
              · split_ifs with h3
                · have hk : k = ⟨d.1 - 1, by omega⟩ := Fin.ext h3; rw [hk]
                · simp
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_ite_eq' _ (⟨d.1 + 1, by omega⟩ : Fin K), if_pos hdp1_in,
                Finset.sum_ite_eq' _ (⟨K - 1, by omega⟩ : Fin K), if_pos hlast_in,
                Finset.sum_ite_eq' _ (⟨d.1 - 1, by omega⟩ : Fin K), if_pos hdm1_in, hsub_d]
            ring
        rw [hτsum]
        rw [Finset.sum_coe_sort (Finset.univ.erase d)
              (fun k => ckP1Edge_enc1 F K hK k (w k) (fun e => z e.1) 0),
            Finset.sum_erase_eq_sub (Finset.mem_univ _),
            ckP1Edge_enc1_sum_all F K hK w z,
            Finset.sum_erase_eq_sub (Finset.mem_univ _)]
        simp only [ckP1Edge_enc1, hd0, hd1, ↓reduceIte, getCK, Matrix.cons_val_zero]
        ring

lemma ckP1Edge_keyShift (K : ℕ) (hK : 4 ≤ K) :
    ∀ (U1 C : Finset (Fin K)) (hU1 : K - 1 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin K → Fin 1 → F),
        (∀ c ∈ C, Δw c = 0) →
        (∀ l : Fin 1, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ Δz : ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, Fin 3 → F,
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin K, ckP1Edge_enc1 F K hK k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin K, ∀ _hk : k ∈ U1, ckP1Edge_enc2 F K hK U1 k (fun e => Δz e.1) = 0) := by
  haveI : NeZero K := ⟨by omega⟩
  intro U1 C hU1 hC Δw _ hsum
  have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hC)
  subst hC0; simp only [Finset.sdiff_empty] at hsum
  have hs0 := hsum 0
  -- Unique Round-1 zeroing assignment for slot 0 (`z_1..z_{K-2}, a`) and slot 1 (`b`):
  --   `b = -Δw 0 0` (slot 1 of `e_{K-1}`),
  --   `z_j = -∑_{t=1}^{j} Δw t 0` for `1 ≤ j ≤ K - 1` (slot 0 of `e_j`; note `a = z_{K-1} = -∑_{t=1}^{K-1} Δw t 0`!).
  let slot0 : Fin K → F := fun j =>
    if j.1 = 0 then 0 else -(∑ t ∈ Finset.range j.1, if ht : t + 1 < K then Δw ⟨t + 1, ht⟩ 0 else 0)
  let slot1 : Fin K → F := fun j => if j.1 = K - 1 then -Δw ⟨0, by omega⟩ 0 else 0
  have hsub0 : finSub (⟨0, by omega⟩ : Fin K) 1 = ⟨K - 1, by omega⟩ := by
    ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_eq_of_lt (by omega : K - 1 < K)]
  have hbase_enc1 : ∀ (q : Fin K → F) (k : Fin K),
      ckP1Edge_enc1 F K hK k (Δw k) (fun e => mkCK hK (fun j => ![slot0 j, slot1 j, q j]) e.1) = 0 := by
    intro q k; funext l; fin_cases l
    simp only [ckP1Edge_enc1, getCK, mkCK_cycleEdge, Pi.zero_apply]
    split_ifs with h0 h1
    · rcases k with ⟨kv, hkv⟩; dsimp only at h0; subst h0
      rw [finSub_mk_zero_one hK (by omega)]; simp [slot1, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rcases k with ⟨kv, hkv⟩; dsimp only at h0 h1; subst h1
      simp [slot0, Matrix.cons_val_zero, show (1 : ℕ) < K by omega]
    · have hk2 : 2 ≤ k.1 := by omega
      have hkK := k.2
      have hprev : finSub k 1 = ⟨k.1 - 1, by omega⟩ := by
        ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
        rw [show k.1 + (K - 1) = (k.1 - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hprev]
      simp only [slot0, show k.1 ≠ 0 by omega, show k.1 - 1 ≠ 0 by omega, ↓reduceIte, Matrix.cons_val_zero]
      have hk_range : Finset.range k.1 = Finset.range ((k.1 - 1) + 1) := by congr 1; omega
      rw [hk_range, Finset.sum_range_succ]
      have hlt : k.1 - 1 + 1 < K := by have := k.2; omega
      rw [dif_pos hlt]
      have hkeq : (⟨k.1 - 1 + 1, hlt⟩ : Fin K) = k := Fin.ext (by dsimp; omega)
      rw [hkeq]; simp
  -- Helper: `slot0 (K - 1) = -∑_{k ≠ 0} Δw k 0`
  have hslot0_last : slot0 ⟨K - 1, by omega⟩ = -(∑ k : Fin K, Δw k 0) + Δw ⟨0, by omega⟩ 0 := by
    simp only [slot0, show K - 1 ≠ 0 by omega, ↓reduceIte]
    have hsum_all : ∑ k : Fin K, Δw k 0 = Δw ⟨0, by omega⟩ 0 + ∑ t ∈ Finset.range (K - 1), (if ht : t + 1 < K then Δw ⟨t + 1, ht⟩ 0 else 0) := by
      have hsr : ∑ k : Fin K, Δw k 0 = ∑ i ∈ Finset.range K, (if h : i < K then Δw ⟨i, h⟩ 0 else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < K then Δw ⟨i, h⟩ 0 else 0) K]
        exact Finset.sum_congr rfl fun k _ => by simp [k.2]
      have hKeq : Finset.range K = Finset.range ((K - 1) + 1) := by congr 1; omega
      rw [hsr, hKeq, Finset.sum_range_succ', add_comm]
      simp [show 0 < K by omega]
    rw [hsum_all]; ring
  -- Now choose `q` according to `U1`!
  rcases finset_card_ge_pred_cases U1 hU1 with rfl | ⟨d, rfl⟩
  · -- `U1 = univ`: `a + b = -∑ Δw = 0`, so `q = 0` works!
    refine ⟨mkCK hK (fun j => ![slot0 j, slot1 j, 0]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
      hbase_enc1 0, fun k _ => ?_⟩
    funext l
    simp only [ckP1Edge_enc2, ckP1Edge_val, findDropout_univ, Pi.zero_apply]
    by_cases hk : k.1 = 0 ∨ k.1 = K - 1
    · rw [if_pos hk]
      by_cases h0 : k.1 = 0
      · rw [if_pos h0]
        rcases k with ⟨kv, hkv⟩; dsimp only at hk h0; subst h0
        simp only [getCK, mkCK_cycleEdge, finSub_mk_zero_one hK hkv, Matrix.cons_val_zero, Matrix.cons_val_one, slot1, ↓reduceIte, hslot0_last]
        linear_combination -hs0
      · rw [if_neg h0]
        have hk_last : k = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk_last]
        simp only [getCK, mkCK_cycleEdge, Matrix.cons_val_zero, Matrix.cons_val_one, slot1, ↓reduceIte, hslot0_last]
        linear_combination -hs0
    · rw [if_neg hk]
  · by_cases hd0 : d.1 = 0
    · -- `U1 = univ.erase 0`: `a = -∑_{k ≠ 0} Δw k 0 = 0`, so `q = 0` works!
      rcases d with ⟨dv, hdv⟩; dsimp only at hd0; subst hd0
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hs0
      refine ⟨mkCK hK (fun j => ![slot0 j, slot1 j, 0]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
        hbase_enc1 0, fun k _ => ?_⟩
      funext l
      simp only [ckP1Edge_enc2, ckP1Edge_val, findDropout_erase]; simp only [↓reduceIte]
      split_ifs with hk
      · rcases k with ⟨kv, hkv⟩; dsimp only at hk; subst hk
        simp only [getCK, mkCK_cycleEdge, Pi.zero_apply, Matrix.cons_val_zero, hslot0_last]
        linear_combination -hs0
      · simp
    · -- For `d ≥ 1`, use `pathChain_zero_of_sum_zero`!
      -- Notice that for ANY `q`, `τ_k` only depends on `slot0` and `slot1` (NOT on `q`!),
      -- and by `ckP1Edge_enc1_sum_all` + `hbase_enc1`, `∑_{chain} τ = 0` follows immediately from `hs0`!
      let f0 (j : Fin K) : Fin 3 → F := ![slot0 j, slot1 j, 0]
      let τ : Fin K → F := fun k => ckP1Edge_tau F K hK d k (fun e => mkCK hK f0 e.1)
      have hτ_indep : ∀ (q : Fin K → F) (k : Fin K),
          ckP1Edge_tau F K hK d k (fun e => mkCK hK (fun j => ![slot0 j, slot1 j, q j]) e.1) = τ k := by
        intro q k; simp only [τ, ckP1Edge_tau, getCK, mkCK_cycleEdge, f0]; rfl
      by_cases hd1 : d.1 = 1
      · rcases d with ⟨dv, hdv⟩; dsimp only at hd0 hd1; subst hd1
        let s : Fin K := ⟨2, by omega⟩
        have hτsum0 : ∑ r ∈ Finset.range (K - 3 + 1), τ (finAdd s r) = 0 := by
          rw [show K - 3 + 1 = K - 2 by omega]
          have hsplit : ∀ r ∈ Finset.range (K - 2),
              τ (finAdd s r) =
                (if r = 0 then -slot0 ⟨1, by omega⟩ else 0) +
                (if r = K - 3 then slot0 ⟨K - 1, by omega⟩ + slot1 ⟨K - 1, by omega⟩ else 0) := by
            intro r hr; rw [Finset.mem_range] at hr
            have hval : (finAdd s r).1 = 2 + r := by
              simp [finAdd, s, Nat.mod_eq_of_lt (by omega : 2 + r < K)]
            simp only [τ, ckP1Edge_tau, show (1 : ℕ) ≠ K - 1 by omega, ↓reduceIte, hval,
              show ¬(2 ≤ (1 : ℕ) ∧ 2 + r = 1 - 1) by omega, add_zero, getCK, mkCK_cycleEdge, f0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            have h1 : (2 + r = 2) ↔ r = 0 := by omega
            have h2 : (2 + r = K - 1) ↔ r = K - 3 := by omega
            simp only [h1, h2]
            congr 1
            · split_ifs with h0
              · subst h0; congr 2; ext; simp [finSub, finAdd, s, Nat.mod_eq_of_lt (by omega : 1 < K),
                  Nat.mod_eq_of_lt (by omega : 2 < K)]
                rw [show 2 + (K - 1) = 1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · simp
            · split_ifs with hK3
              · subst hK3; have heq : finAdd s (K - 3) = ⟨K - 1, by omega⟩ := Fin.ext (by
                  simp [finAdd, s, Nat.mod_eq_of_lt (by omega : 2 + (K - 3) < K)]; omega)
                rw [heq]
              · simp
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
              Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_range.mpr (by omega)),
              Finset.sum_ite_eq' _ (K - 3), if_pos (Finset.mem_range.mpr (by omega)),
              hslot0_last]
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hs0
          simp only [slot0, slot1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Finset.sum_range_one, show 0 + 1 < K by omega, ↓reduceDIte]
          linear_combination -hs0
        let q : Fin K → F := fun j =>
          let r := pathPos hK s j
          if r < K - 3 then -(∑ t ∈ Finset.range (r + 1), τ (finAdd s t)) else 0
        have hpc := pathChain_zero_of_sum_zero hK s (K - 3) (by omega) τ hτsum0
        refine ⟨mkCK hK (fun j => ![slot0 j, slot1 j, q j]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
          hbase_enc1 q, fun k _ => ?_⟩
        funext l
        simp only [ckP1Edge_enc2, ckP1Edge_val, findDropout_erase, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Pi.zero_apply]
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
      · -- `2 ≤ d.1`: chain of length `K - 2` starting at `s = finAdd d 1`!
        let s : Fin K := finAdd d 1
        have hτsum0 : ∑ r ∈ Finset.range (K - 2 + 1), τ (finAdd s r) = 0 := by
          rw [show K - 2 + 1 = K - 1 by omega, sum_range_finAdd_erase hK d τ]
          -- By `ckP1Edge_dec` formula for `∑_{k ∈ univ.erase d} τ k`:
          -- equals `a + b - (z_d - z_{d-1}) = -∑_{k} Δw k 0 + Δw d 0 = -∑_{k ≠ d} Δw k 0 = 0`!
          have hM_d : slot0 d - slot0 (finSub d 1) = -Δw d 0 := by
            have hd2 : 2 ≤ d.1 := by omega
            have hdK := d.2
            have hprev : finSub d 1 = ⟨d.1 - 1, by omega⟩ := by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [show d.1 + (K - 1) = (d.1 - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hprev]; simp only [slot0, show d.1 ≠ 0 by omega, show d.1 - 1 ≠ 0 by omega, ↓reduceIte]
            have hd_range : Finset.range d.1 = Finset.range ((d.1 - 1) + 1) := by congr 1; omega
            rw [hd_range, Finset.sum_range_succ]
            have hlt : d.1 - 1 + 1 < K := by have := d.2; omega
            rw [dif_pos hlt]
            have hdeq : (⟨d.1 - 1 + 1, hlt⟩ : Fin K) = d := Fin.ext (by dsimp; omega)
            rw [hdeq]; ring
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hs0
          by_cases hdlast : d.1 = K - 1
          · rcases d with ⟨dv, hdv⟩; dsimp only at hd0 hd1 hdlast; subst hdlast
            have h0in : (⟨0, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨K - 1, by omega⟩ := by
              simp [Fin.ext_iff]; omega
            have h2in : (⟨K - 2, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨K - 1, by omega⟩ := by
              simp [Fin.ext_iff]; omega
            have hsublast : finSub (⟨K - 1, by omega⟩ : Fin K) 1 = ⟨K - 2, by omega⟩ := by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [show K - 1 + (K - 1) = (K - 2) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsplit : ∀ k ∈ Finset.univ.erase (⟨K - 1, by omega⟩ : Fin K),
                τ k = (if k = ⟨0, by omega⟩ then slot1 ⟨K - 1, by omega⟩ else 0) +
                      (if k = ⟨K - 2, by omega⟩ then slot0 ⟨K - 2, by omega⟩ else 0) := by
              intro k _
              simp only [τ, ckP1Edge_tau, ↓reduceIte, getCK, mkCK_cycleEdge, f0, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.ext_iff]
              congr 1
              · split_ifs with h0
                · have hk0 : k = ⟨0, by omega⟩ := Fin.ext h0; rw [hk0, finSub_mk_zero_one hK (by omega)]
                · simp
              · split_ifs with h2
                · have hk2 : k = ⟨K - 2, by omega⟩ := Fin.ext h2; rw [hk2]
                · simp
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
                Finset.sum_ite_eq' _ (⟨0, by omega⟩ : Fin K), if_pos h0in,
                Finset.sum_ite_eq' _ (⟨K - 2, by omega⟩ : Fin K), if_pos h2in]
            rw [hsublast] at hM_d
            simp only [slot1, ↓reduceIte]
            linear_combination -hM_d + hslot0_last - hs0
          · have hd2 : 2 ≤ d.1 := by omega
            have hdK := d.2
            have hdp1_in : (⟨d.1 + 1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by
              simp [Fin.ext_iff]
            have hlast_in : (⟨K - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by
              simp [Fin.ext_iff]; omega
            have hdm1_in : (⟨d.1 - 1, by omega⟩ : Fin K) ∈ Finset.univ.erase d := by
              simp [Fin.ext_iff]; omega
            have hsub_dp1 : finSub (⟨d.1 + 1, by omega⟩ : Fin K) 1 = d := by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [show d.1 + 1 + (K - 1) = d.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt d.2]
            have hsub_d : finSub d 1 = ⟨d.1 - 1, by omega⟩ := by
              ext; simp [finSub, Nat.mod_eq_of_lt (by omega : 1 < K)]
              rw [show d.1 + (K - 1) = (d.1 - 1) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsplit : ∀ k ∈ Finset.univ.erase d,
                τ k = (if k = ⟨d.1 + 1, by omega⟩ then -slot0 d else 0) +
                      (if k = ⟨K - 1, by omega⟩ then slot0 ⟨K - 1, by omega⟩ + slot1 ⟨K - 1, by omega⟩ else 0) +
                      (if k = ⟨d.1 - 1, by omega⟩ then slot0 ⟨d.1 - 1, by omega⟩ else 0) := by
              intro k _
              simp only [τ, ckP1Edge_tau, hdlast, ↓reduceIte, hd2, true_and, getCK, mkCK_cycleEdge, f0, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.ext_iff]
              congr 1; congr 1
              · split_ifs with h1
                · have hk : k = ⟨d.1 + 1, by omega⟩ := Fin.ext h1; rw [hk]; rw [hsub_dp1]
                · simp
              · split_ifs with h2
                · have hk : k = ⟨K - 1, by omega⟩ := Fin.ext h2; rw [hk]
                · simp
              · split_ifs with h3
                · have hk : k = ⟨d.1 - 1, by omega⟩ := Fin.ext h3; rw [hk]
                · simp
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_ite_eq' _ (⟨d.1 + 1, by omega⟩ : Fin K), if_pos hdp1_in,
                Finset.sum_ite_eq' _ (⟨K - 1, by omega⟩ : Fin K), if_pos hlast_in,
                Finset.sum_ite_eq' _ (⟨d.1 - 1, by omega⟩ : Fin K), if_pos hdm1_in]
            rw [hsub_d] at hM_d
            simp only [slot1, ↓reduceIte]
            linear_combination -hM_d + hslot0_last - hs0
        let q : Fin K → F := fun j =>
          let r := pathPos hK s j
          if r < K - 2 then -(∑ t ∈ Finset.range (r + 1), τ (finAdd s t)) else 0
        have hpc := pathChain_zero_of_sum_zero hK s (K - 2) (by omega) τ hτsum0
        refine ⟨mkCK hK (fun j => ![slot0 j, slot1 j, q j]), fun _ h => (h (Finset.disjoint_empty_right _)).elim,
          hbase_enc1 q, fun k hk => ?_⟩
        funext l
        have hkd : k ≠ d := (Finset.mem_erase.mp hk).1
        simp only [ckP1Edge_enc2, ckP1Edge_val, findDropout_erase, hd0, hd1, ↓reduceIte, Pi.zero_apply]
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
        dsimp only at hzero; rw [finAdd_pathPos hK s k] at hzero; dsimp only [q, s] at hzero ⊢; exact hzero

/-- Exact dihedral `yDim` of `ckP1Edge` on `U1 = univ`: `4` (rate `2 / K`). -/
lemma ckP1Edge_dihedral_yDim_univ (K : ℕ) (hK : 4 ≤ K)
    (hU1 : K - 1 ≤ (Finset.univ : Finset (Fin K)).card) (k : Fin K) :
    ((ckP1Edge F K hK).dihedralSymm K hK).yDim Finset.univ hU1 k = 4 := by
  rw [dihedralSymm_yDim_univ K hK (ckP1Edge F K hK) hU1 k]
  have hsum : ∑ u : Fin K, (ckP1Edge F K hK).yDim Finset.univ hU1 u = 2 := by
    have hsplit : ∀ u : Fin K, (ckP1Edge F K hK).yDim Finset.univ hU1 u =
        (if u = ⟨0, by omega⟩ then 1 else 0) + (if u = ⟨K - 1, by omega⟩ then 1 else 0) := by
      intro u; simp only [ckP1Edge, ckP1Edge_yDim, findDropout_univ, Fin.ext_iff]
      by_cases h0 : u.1 = 0 <;> by_cases h1 : u.1 = K - 1 <;> simp [h0, h1] <;> omega
    rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib]
    simp
  rw [hsum]

/-- Exact dihedral `yDim` of `ckP1Edge` on any dropout `U1 = univ.erase d` at any distance `1 ≤ r < K`:
    uniformly `2 * K - 2` (rate `(K - 1) / K`)! -/
lemma ckP1Edge_dihedral_yDim_erase (K : ℕ) (hK : 4 ≤ K) (d : Fin K) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < K) :
    haveI : NeZero K := ⟨by omega⟩
    have hU1 : K - 1 ≤ (Finset.univ.erase d).card := by simp
    ((ckP1Edge F K hK).dihedralSymm K hK).yDim (Finset.univ.erase d) hU1 (finAdd d r) = 2 * K - 2 := by
  haveI : NeZero K := ⟨by omega⟩
  have hU1 : ∀ x : Fin K, K - 1 ≤ (Finset.univ.erase x).card := fun x => by simp
  dsimp only; rw [dihedralSymm_yDim_erase K hK (ckP1Edge F K hK) d r hr1 hr2]
  have hterm : ∀ d' : Fin K,
      (ckP1Edge F K hK).yDim (Finset.univ.erase d') (hU1 d') (finAdd d' r) +
      (ckP1Edge F K hK).yDim (Finset.univ.erase d') (hU1 d') (finSub d' r) =
      if d' = ⟨0, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 0)
      else if d' = ⟨1, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 2)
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
      · rw [show d'.1 + (K - r) = (d'.1 - r) + K by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h2; omega
    by_cases h0 : d' = ⟨0, by omega⟩
    · subst h0
      simp only [ckP1Edge, ckP1Edge_yDim, findDropout_erase, ↓reduceIte, finAdd, finSub,
        Nat.zero_add, Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt (by omega : K - r < K)]
      by_cases hr_1 : r = 1
      · subst hr_1; simp [show (1 : ℕ) ≠ K - 1 by omega]
      · by_cases hr_last : r = K - 1
        · subst hr_last; simp [show K - (K - 1) ≠ K - 1 by omega]
        · simp [hr_1, hr_last, show K - r ≠ K - 1 by omega]
    · by_cases h1 : d' = ⟨1, by omega⟩
      · subst h1
        have h10 : (⟨1, by omega⟩ : Fin K).1 ≠ 0 := by simp
        simp only [ckP1Edge, ckP1Edge_yDim, findDropout_erase, h10, ↓reduceIte, h0, finAdd, finSub,
          Nat.mod_eq_of_lt hr2]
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
          · have hA : 2 ≤ (1 + r) % K := by
              rw [Nat.mod_eq_of_lt (by omega : 1 + r < K)]; omega
            have hB : 2 ≤ (1 + (K - r)) % K := by
              rw [Nat.mod_eq_of_lt (by omega : 1 + (K - r) < K)]; omega
            simp [hr_1, hr_last, hA, hB]
      · have hd0 : d'.1 ≠ 0 := fun h => h0 (Fin.ext h)
        have hd1 : d'.1 ≠ 1 := fun h => h1 (Fin.ext h)
        simp only [ckP1Edge_yDim, findDropout_erase, hd0, hd1, h0, h1, ↓reduceIte]; rw [if_pos hne_add, if_pos hne_sub]
  rw [Finset.sum_congr rfl (fun d' _ => hterm d')]
  have hsplit : ∑ d' : Fin K,
      (if d' = ⟨0, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 0)
       else if d' = ⟨1, by omega⟩ then (if r = 1 ∨ r = K - 1 then 1 else 2)
       else 2) =
      (if r = 1 ∨ r = K - 1 then 1 else 0) + (if r = 1 ∨ r = K - 1 then 1 else 2) +
      ∑ d' ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin K)).erase ⟨1, by omega⟩, (2 : ℕ) := by
    have h01 : (⟨1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin K)),
        ← Finset.add_sum_erase (Finset.univ.erase _) _ h01]
    simp only [↓reduceIte, show (⟨1, by omega⟩ : Fin K) ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff]]
    rw [add_assoc]; congr 1; congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    simp only [hx.1, hx.2, ↓reduceIte]
  rw [hsplit, Finset.sum_const]
  have hcard : ((Finset.univ.erase (⟨0, by omega⟩ : Fin K)).erase ⟨1, by omega⟩).card = K - 2 := by
    have h01 : (⟨1, by omega⟩ : Fin K) ∈ Finset.univ.erase ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    rw [Finset.card_erase_of_mem h01, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]; omega
  rw [hcard, smul_eq_mul]
  split_ifs <;> omega

end CKP1Edge

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
