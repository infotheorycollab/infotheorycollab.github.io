import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.ClippedFano
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.EntropyHelpers
import Mathlib.Analysis.Convex.Integral

/-!
# Definition 1, Lemma 2, and Theorem 1: Interactive All-Reduce Converse

Formalizes:
- **Definition 1 (`def:protocol`):** `InteractiveAllReduceProtocol N G R` over any finite group
  `G` (`|G| ≥ 2`, not necessarily abelian) and `N ≥ 2` nodes.
- **Lemma 2 (`lem:rect`):**
  1. Multiparty rectangle property: conditioned on `R = r`, the inputs `X_1, ..., X_N` are
     mutually conditionally independent given the full transcript `Π`.
  2. Residual uncertainty lower bound: for any peer choice `w(v) ≠ v`,
     `H(Π | S, R = r) ≥ (N - 1) log₂|G| - ∑_v δ̄(ε_{w(v)}(r))`.
- **Theorem 1 (`thm:allreduce`):**
  For any `ε`-error interactive All-Reduce protocol (`ε ∈ [0, 1]`):
  - `∑_t H(M_t | R) ≥ 2(N - 1) log₂|G| - 2N δ̄(ε)`;
  - Fixed per-step bit budgets `|Msg t| ≤ 2^{b_t}` satisfy `∑_t b_t ≥ 2(N - 1) log₂|G| - 2N δ̄(ε)`;
  - Uniquely decodable (prefix-free) per-message encodings satisfy
    `∑_t E[len(M_t)] ≥ 2(N - 1) log₂|G| - 2N δ̄(ε)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

/-! ### 1. Target Group Product and Factorization -/

/-- Ordered group product `S(x) = x 0 * x 1 * ... * x (N - 1)` in any finite group `G`. -/
def targetProd {N : ℕ} {G : Type*} [Group G] (x : Fin N → G) : G :=
  (List.finRange N).foldl (fun acc i => acc * x i) 1

/-- Prefix product `x 0 * ... * x (v - 1)`. -/
def prodBefore {N : ℕ} {G : Type*} [Group G] (v : Fin N) (x : Fin N → G) : G :=
  ((List.finRange N).take v.val).foldl (fun acc i => acc * x i) 1

/-- Suffix product `x (v + 1) * ... * x (N - 1)`. -/
def prodAfter {N : ℕ} {G : Type*} [Group G] (v : Fin N) (x : Fin N → G) : G :=
  ((List.finRange N).drop (v.val + 1)).foldl (fun acc i => acc * x i) 1

private lemma foldl_mul_left {α G : Type*} [Group G] (f : α → G) (l : List α) (a : G) :
    l.foldl (fun acc i => acc * f i) a = a * l.foldl (fun acc i => acc * f i) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * f hd), ih (f hd), mul_assoc]

/-- Factorization `S(x) = prodBefore v x * x v * prodAfter v x` in any (possibly non-abelian) group. -/
lemma targetProd_split {N : ℕ} {G : Type*} [Group G] (v : Fin N) (x : Fin N → G) :
    targetProd x = prodBefore v x * x v * prodAfter v x := by
  unfold targetProd prodBefore prodAfter
  have hsplit : List.finRange N =
      (List.finRange N).take v.val ++ [v] ++ (List.finRange N).drop (v.val + 1) := by
    have hv : (List.finRange N)[v.val]'(by simp [v.isLt]) = v := by simp
    conv_lhs => rw [← List.take_append_drop v.val (List.finRange N)]
    have hdrop : (List.finRange N).drop v.val = v :: (List.finRange N).drop (v.val + 1) := by
      refine List.ext_getElem ?_ ?_
      · simp; omega
      · intro i h1 h2
        cases i with
        | zero => simp
        | succ j => simp [Nat.add_assoc, Nat.add_comm 1]
    rw [hdrop, List.append_assoc, List.singleton_append]
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact foldl_mul_left x ((List.finRange N).drop (v.val + 1)) _

/-- Inputs excluding coordinate `v`. -/
def dropCoord {N : ℕ} {G : Type*} (v : Fin N) (x : Fin N → G) : { u : Fin N // u ≠ v } → G :=
  fun u => x u.1

lemma prodBefore_eq_of_dropCoord {N : ℕ} {G : Type*} [Group G] (v : Fin N)
    {x y : Fin N → G} (h : dropCoord v x = dropCoord v y) :
    prodBefore v x = prodBefore v y := by
  unfold prodBefore
  have hmem : ∀ i ∈ (List.finRange N).take v.val, x i = y i := by
    intro i hi
    have hlt : i.val < v.val := by
      have hidx := List.mem_iff_getElem.mp hi
      rcases hidx with ⟨k, hk, hget⟩
      have hk_lt : k < v.val := by
        rw [List.length_take, List.length_finRange] at hk; omega
      rw [List.getElem_take, List.getElem_finRange] at hget
      rw [← hget]; exact hk_lt
    have hne : i ≠ v := fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
    exact congrFun h ⟨i, hne⟩
  have hfold : ∀ (l : List (Fin N)) (a : G), (∀ i ∈ l, x i = y i) →
      l.foldl (fun acc i => acc * x i) a = l.foldl (fun acc i => acc * y i) a := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
      intro a hxy
      simp only [List.foldl_cons, hxy hd (by simp)]
      exact ih _ fun i hi => hxy i (by simp [hi])
  exact hfold _ 1 hmem

lemma prodAfter_eq_of_dropCoord {N : ℕ} {G : Type*} [Group G] (v : Fin N)
    {x y : Fin N → G} (h : dropCoord v x = dropCoord v y) :
    prodAfter v x = prodAfter v y := by
  unfold prodAfter
  have hmem : ∀ i ∈ (List.finRange N).drop (v.val + 1), x i = y i := by
    intro i hi
    have hgt : v.val < i.val := by
      rcases List.mem_iff_getElem.mp hi with ⟨k, hk, hget⟩
      rw [List.getElem_drop, List.getElem_finRange] at hget
      rw [← hget]; simp; omega
    have hne : i ≠ v := fun heq => by rw [heq] at hgt; exact lt_irrefl _ hgt
    exact congrFun h ⟨i, hne⟩
  have hfold : ∀ (l : List (Fin N)) (a : G), (∀ i ∈ l, x i = y i) →
      l.foldl (fun acc i => acc * x i) a = l.foldl (fun acc i => acc * y i) a := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
      intro a hxy
      simp only [List.foldl_cons, hxy hd (by simp)]
      exact ih _ fun i hi => hxy i (by simp [hi])
  exact hfold _ 1 hmem

/-- Reconstruct `x : Fin N → G` from `(dropCoord v x, x v)`. -/
def insertCoord {N : ℕ} {G : Type*} (v : Fin N) (rest : { u : Fin N // u ≠ v } → G) (g : G) :
    Fin N → G :=
  fun u => if h : u = v then g else rest ⟨u, h⟩

/-- Bijection `x ↦ (dropCoord v x, targetProd x)` on `Fin N → G`. -/
def equivDropTarget {N : ℕ} {G : Type*} [Group G] (v : Fin N) :
    (Fin N → G) ≃ (({ u : Fin N // u ≠ v } → G) × G) where
  toFun x := (dropCoord v x, targetProd x)
  invFun p := insertCoord v p.1
    ((prodBefore v (insertCoord v p.1 1))⁻¹ * p.2 * (prodAfter v (insertCoord v p.1 1))⁻¹)
  left_inv x := by
    funext u
    simp only [insertCoord]
    split_ifs with hu
    · subst hu
      have hdrop : dropCoord u (insertCoord u (dropCoord u x) 1) = dropCoord u x := by
        funext w; simp [dropCoord, insertCoord, w.2]
      rw [prodBefore_eq_of_dropCoord u hdrop, prodAfter_eq_of_dropCoord u hdrop, targetProd_split u x]
      group
    · rfl
  right_inv p := by
    rcases p with ⟨rest, s⟩
    have hdrop1 : dropCoord v (insertCoord v rest
        ((prodBefore v (insertCoord v rest 1))⁻¹ * s * (prodAfter v (insertCoord v rest 1))⁻¹)) =
        rest := by
      funext w; simp [dropCoord, insertCoord, w.2]
    have hdrop2 : dropCoord v (insertCoord v rest 1) = rest := by
      funext w; simp [dropCoord, insertCoord, w.2]
    apply Prod.ext
    · exact hdrop1
    · dsimp only
      rw [targetProd_split v, prodBefore_eq_of_dropCoord v (hdrop1.trans hdrop2.symm),
        prodAfter_eq_of_dropCoord v (hdrop1.trans hdrop2.symm)]
      simp only [insertCoord, ↓reduceDIte]
      group

/-- Entropy of uniform distribution on `α` is `log₂ |α|`. -/
lemma shannonEntropy_uniform {α : Type*} [Fintype α] [Nonempty α] :
    shannonEntropy (ProbDist.uniform : ProbDist α) = log2 (Fintype.card α : ℝ) := by
  unfold shannonEntropy ProbDist.uniform negPLogP
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hinv_pos : (0 : ℝ) < 1 / (Fintype.card α : ℝ) := by positivity
  simp only [not_le.mpr hinv_pos, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [log2_div_pos zero_lt_one hpos]
  have hlog1 : log2 1 = 0 := by unfold log2; simp
  rw [hlog1]
  have hne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hpos
  field_simp
  ring

/-- Pushforward of `uniform` along a map with equal-size fibers is `uniform`. -/
lemma map_uniform_of_equiv_prod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ] (e : α ≃ β × γ) :
    (ProbDist.uniform : ProbDist α).map (fun a => (e a).2) = ProbDist.uniform := by
  classical
  have hcard : Fintype.card α = Fintype.card β * Fintype.card γ := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  cases h : (ProbDist.uniform : ProbDist α).map (fun a => (e a).2) with
  | mk pmf hnn hsum =>
    simp only [ProbDist.uniform, ProbDist.mk.injEq]
    funext c
    have hpmf : pmf c = ∑ a : α, if (e a).2 = c then (1 : ℝ) / (Fintype.card α : ℝ) else 0 := by
      have := congrArg ProbDist.pmf h
      exact (congrFun this c).symm
    rw [hpmf]
    have hre : (∑ a : α, if (e a).2 = c then (1 : ℝ) / (Fintype.card α : ℝ) else 0) =
        ∑ p : β × γ, if p.2 = c then (1 : ℝ) / (Fintype.card α : ℝ) else 0 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hre, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_mul]
      have hb : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hc : (Fintype.card γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
    · intro c' _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ c) hmem

/-- Under uniform i.i.d. inputs `X : Fin N → G` (`N ≥ 2`), `S(X)` is uniform on `G`,
    `X_v ⊥ S(X)`, and `H(X | S) = (N - 1) log₂|G|`. -/
lemma uniform_targetProd_entropies {N : ℕ} (hN : 2 ≤ N) {G : Type*} [Group G] [Fintype G] :
    let U : ProbDist (Fin N → G) := ProbDist.uniform
    ent U targetProd = log2 (Fintype.card G : ℝ) ∧
    cent U id targetProd = ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) ∧
    (∀ v : Fin N, cent U (fun x => x v) targetProd = log2 (Fintype.card G : ℝ) ∧
      cent U targetProd (fun x => x v) = log2 (Fintype.card G : ℝ)) := by
  intro U
  haveI : Nonempty G := ⟨1⟩
  have hU_ent : ent U id = (N : ℝ) * log2 (Fintype.card G : ℝ) := by
    have hid : U.map id = U := by
      classical
      cases U with
      | mk pmf hnn hsum =>
        simp [ProbDist.map]
    unfold ent
    rw [hid, shannonEntropy_uniform, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    unfold log2
    rw [Real.log_pow, mul_div_assoc]
  have hS_dist : U.map targetProd = ProbDist.uniform := by
    let v0 : Fin N := ⟨0, by omega⟩
    exact map_uniform_of_equiv_prod (equivDropTarget v0)
  have hS_ent : ent U targetProd = log2 (Fintype.card G : ℝ) := by
    unfold ent; rw [hS_dist, shannonEntropy_uniform]
  have hX_given_S : cent U id targetProd = ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) := by
    rw [cent_eq_sub]
    have hpair : ent U (fun x => (id x, targetProd x)) = ent U id := by
      have hsw := ent_congr_equiv U (fun x => (targetProd x, x)) (Equiv.prodComm G (Fin N → G))
      have heq : ((Equiv.prodComm G (Fin N → G)) ∘ fun x => (targetProd x, x)) =
          (fun x => (id x, targetProd x)) := rfl
      rw [heq] at hsw
      rw [hsw]
      exact ent_pair_of_det U targetProd (fun _ => rfl)
    rw [hpair, hU_ent, hS_ent]
    ring
  refine ⟨hS_ent, hX_given_S, fun v => ?_⟩
  -- Pick `w ≠ v` (exists since `N ≥ 2`), then `(x v, targetProd x)` is uniform on `G × G`!
  have hw_ex : ∃ w : Fin N, w ≠ v := by
    by_cases hv : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  obtain ⟨w, hwv⟩ := hw_ex
  -- Bijection `(Fin N → G) ≃ ({ u // u ≠ w ∧ u ≠ v } → G) × (G × G)` sending `x ↦ (rest, (x v, S x))`
  let e1 : (Fin N → G) ≃ (({ u : Fin N // u ≠ w } → G) × G) := equivDropTarget w
  let e2 : ({ u : Fin N // u ≠ w } → G) ≃ (({ u : Fin N // u ≠ w ∧ u ≠ v } → G) × G) :=
    { toFun := fun f => (fun u => f ⟨u.1, u.2.1⟩, f ⟨v, hwv.symm⟩)
      invFun := fun p u => if h : u.1 = v then p.2 else p.1 ⟨u.1, u.2, h⟩
      left_inv := fun f => by
        funext u; dsimp only; split_ifs with h
        · exact congrArg f (Subtype.ext h.symm)
        · rfl
      right_inv := fun p => by
        rcases p with ⟨r, g⟩; ext u
        · simp [u.2.2]
        · simp }
  let e : (Fin N → G) ≃ (({ u : Fin N // u ≠ w ∧ u ≠ v } → G) × (G × G)) :=
    { toFun := fun x => (fun u => x u.1, (x v, targetProd x))
      invFun := fun p => e1.symm (e2.symm (p.1, p.2.1), p.2.2)
      left_inv := fun x => by
        have h2 : e2.symm (fun u => x u.1, x v) = dropCoord w x := by
          funext u; change (if h : u.1 = v then x v else x u.1) = x u.1
          split_ifs with h
          · exact congrArg x h.symm
          · rfl
        simp only [h2]
        exact e1.left_inv x
      right_inv := fun p => by
        rcases p with ⟨r, g, s⟩
        have h1 := e1.right_inv (e2.symm (r, g), s)
        have hdrop : dropCoord w (e1.symm (e2.symm (r, g), s)) = e2.symm (r, g) :=
          congrArg Prod.fst h1
        have hS : targetProd (e1.symm (e2.symm (r, g), s)) = s :=
          congrArg Prod.snd h1
        ext u
        · have hu : dropCoord w (e1.symm (e2.symm (r, g), s)) ⟨u.1, u.2.1⟩ = r u := by
            rw [hdrop]; simp [e2, u.2.2]
          exact hu
        · have hv' : dropCoord w (e1.symm (e2.symm (r, g), s)) ⟨v, hwv.symm⟩ = g := by
            rw [hdrop]; simp [e2]
          exact hv'
        · exact hS }
  have hpair_dist : U.map (fun x => (x v, targetProd x)) = ProbDist.uniform :=
    map_uniform_of_equiv_prod e
  have hpair_ent : ent U (fun x => (x v, targetProd x)) = 2 * log2 (Fintype.card G : ℝ) := by
    unfold ent
    rw [hpair_dist, shannonEntropy_uniform, Fintype.card_prod, Nat.cast_mul,
      log2_mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)]
    ring
  have hxv_dist : U.map (fun x => x v) = ProbDist.uniform := by
    have := congrArg ProbDist.fst hpair_dist
    have hfst_map : (U.map (fun x => (x v, targetProd x))).fst = U.map (fun x => x v) :=
      probDist_mapPair_fst U (fun x => x v) targetProd
    rw [hfst_map] at this
    rw [this]
    -- `ProbDist.uniform.fst = ProbDist.uniform`
    cases h : (ProbDist.uniform : ProbDist (G × G)).fst with
    | mk pmf hnn hsum =>
      simp only [ProbDist.uniform, ProbDist.mk.injEq]
      funext g
      have hpmf : pmf g = ∑ _s : G, (1 : ℝ) / (Fintype.card (G × G) : ℝ) := by
        have := congrArg ProbDist.pmf h
        exact (congrFun this g).symm
      rw [hpmf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      have hne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
  have hxv_ent : ent U (fun x => x v) = log2 (Fintype.card G : ℝ) := by
    unfold ent; rw [hxv_dist, shannonEntropy_uniform]
  have hpair_swap : ent U (fun x => (targetProd x, x v)) = 2 * log2 (Fintype.card G : ℝ) := by
    rw [← hpair_ent]
    exact ent_congr_equiv U (fun x => (x v, targetProd x)) (Equiv.prodComm G G)
  constructor
  · rw [cent_eq_sub, hpair_ent, hS_ent]; ring
  · rw [cent_eq_sub, hpair_swap, hxv_ent]; ring

/-! ### 2. Definition 1: Interactive All-Reduce Protocol -/

/-- **Definition 1 (`def:protocol`):** An interactive All-Reduce protocol on `N` vertices over
    any finite group `G` with arbitrary randomness space `R` and arbitrary discrete message
    alphabets `Msg t`. -/
structure InteractiveAllReduceProtocol (N : ℕ) (G R : Type*)
    [Group G] [Fintype G] where
  T : ℕ
  sched : Fin T → Fin N × Fin N
  sched_ne : ∀ t, (sched t).1 ≠ (sched t).2
  Msg : Fin T → Type
  [msgDecEq : ∀ t, DecidableEq (Msg t)]
  enc : (t : Fin T) → G →
    ((s : { s : Fin T // s.val < t.val ∧ (sched s).2 = (sched t).1 }) → Msg s.1) → R → Msg t
  dec : (v : Fin N) → G →
    ((s : { s : Fin T // (sched s).2 = v }) → Msg s.1) → R → G

attribute [instance] InteractiveAllReduceProtocol.msgDecEq

namespace InteractiveAllReduceProtocol

variable {N : ℕ} {G R : Type*} [Group G] [Fintype G]

/-- Recursively execute step `t` of the protocol on inputs `x` and randomness `r`. -/
def runMsg (P : InteractiveAllReduceProtocol N G R) (x : Fin N → G) (r : R)
    (t : Fin P.T) : P.Msg t :=
  P.enc t (x (P.sched t).1) (fun s => P.runMsg x r s.1) r
termination_by t.val
decreasing_by exact s.2.1

/-- Full transcript `Π(x, r) = (M_1, ..., M_T)`. -/
def fullTranscript (P : InteractiveAllReduceProtocol N G R) (x : Fin N → G) (r : R) :
    (t : Fin P.T) → P.Msg t :=
  fun t => P.runMsg x r t

/-- Prefix transcript `M_{<k}(x, r)` for `k ∈ {0, ..., T}`. -/
def prefixTranscript (P : InteractiveAllReduceProtocol N G R) (k : ℕ) (x : Fin N → G) (r : R) :
    (t : { t : Fin P.T // t.val < k }) → P.Msg t.1 :=
  fun t => P.runMsg x r t.1

/-- Local knowledge `K_v(k)` of node `v` after the first `k` steps. -/
def localKnow (P : InteractiveAllReduceProtocol N G R) (v : Fin N) (k : ℕ)
    (x : Fin N → G) (r : R) :
    G × ((s : { s : Fin P.T // s.val < k ∧ (P.sched s).2 = v }) → P.Msg s.1) :=
  (x v, fun s => P.runMsg x r s.1)

/-- Decoded output `Ŝ_v(x, r)` of node `v`. -/
def decoded (P : InteractiveAllReduceProtocol N G R) (v : Fin N) (x : Fin N → G) (r : R) : G :=
  P.dec v (x v) (fun s => P.runMsg x r s.1) r

/-- Per-realization decoding error probability `ε_v(r) = P(Ŝ_v ≠ S | R = r)`. -/
noncomputable def errProbAt (P : InteractiveAllReduceProtocol N G R) (v : Fin N) (r : R) : ℝ := by
  classical
  letI : Nonempty G := ⟨1⟩
  exact ∑ x : Fin N → G,
    if P.decoded v x r = targetProd x then 0 else (ProbDist.uniform : ProbDist (Fin N → G)).pmf x

/-- Overall decoding error probability `P(Ŝ_v ≠ S)` under an arbitrary probability measure `μ`
    on the randomness space `R`. -/
noncomputable def errProb (P : InteractiveAllReduceProtocol N G R)
    [MeasurableSpace R] (μ : MeasureTheory.Measure R) (v : Fin N) : ℝ :=
  ∫ r, P.errProbAt v r ∂μ

/-- Per-realization message entropy `H(M_t | R = r)` on the finite reachable message set
    (valid for arbitrary discrete message alphabets `P.Msg t`). -/
noncomputable def entAt (P : InteractiveAllReduceProtocol N G R) (t : Fin P.T) (r : R) : ℝ :=
  letI : Nonempty G := ⟨1⟩
  InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity.entAt
    (ProbDist.uniform : ProbDist (Fin N → G)) (fun x => P.runMsg x r t)

/-- Per-realization expected codeword length `E_X[len(code (M_t(X, r)))]`. -/
noncomputable def expectedLenAt (P : InteractiveAllReduceProtocol N G R) (t : Fin P.T)
    (code : P.Msg t → List Bool) (r : R) : ℝ :=
  letI : Nonempty G := ⟨1⟩
  ∑ x : Fin N → G,
    (ProbDist.uniform : ProbDist (Fin N → G)).pmf x * ((code (P.runMsg x r t)).length : ℝ)

lemma errProbAt_nonneg (P : InteractiveAllReduceProtocol N G R) (v : Fin N) (r : R) :
    0 ≤ P.errProbAt v r := by
  classical
  letI : Nonempty G := ⟨1⟩
  unfold errProbAt
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact le_rfl
  · exact (ProbDist.uniform : ProbDist (Fin N → G)).nonneg x

lemma errProbAt_le_one (P : InteractiveAllReduceProtocol N G R) (v : Fin N) (r : R) :
    P.errProbAt v r ≤ 1 := by
  classical
  letI : Nonempty G := ⟨1⟩
  unfold errProbAt
  calc ∑ x : Fin N → G, (if P.decoded v x r = targetProd x then 0
        else (ProbDist.uniform : ProbDist (Fin N → G)).pmf x)
      ≤ ∑ x : Fin N → G, (ProbDist.uniform : ProbDist (Fin N → G)).pmf x := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs
        · exact (ProbDist.uniform : ProbDist (Fin N → G)).nonneg x
        · exact le_rfl
    _ = 1 := (ProbDist.uniform : ProbDist (Fin N → G)).sum_one

/-! ### 3. Lemma 2: Multiparty Rectangle Property and Residual Uncertainty -/

/-- Coordinate slice `A_v(m, r) ⊆ G` of inputs at node `v` compatible with transcript `m`. -/
def rectSlice (P : InteractiveAllReduceProtocol N G R) (v : Fin N)
    (m : (t : Fin P.T) → P.Msg t) (r : R) : Finset G :=
  Finset.univ.filter fun g =>
    ∀ t : Fin P.T, (h : (P.sched t).1 = v) →
      P.enc t g (fun s => m s.1) r = m t

/-- **Rectangle Characterization:** `Π(x, r) = m` iff `∀ v, x v ∈ rectSlice P v m r`. -/
lemma fullTranscript_eq_iff_rectSlice (P : InteractiveAllReduceProtocol N G R)
    (x : Fin N → G) (m : (t : Fin P.T) → P.Msg t) (r : R) :
    P.fullTranscript x r = m ↔ ∀ v : Fin N, x v ∈ P.rectSlice v m r := by
  constructor
  · intro h v
    simp only [rectSlice, Finset.mem_filter, Finset.mem_univ, true_and]
    intro t ht
    have hmt : P.runMsg x r t = m t := congrFun h t
    conv_rhs => rw [← hmt]
    rw [runMsg]
    have harg : (fun s : { s : Fin P.T // s.val < t.val ∧ (P.sched s).2 = (P.sched t).1 } =>
        m s.1) = (fun s : { s : Fin P.T // s.val < t.val ∧ (P.sched s).2 = (P.sched t).1 } =>
        P.runMsg x r s.1) := by
      funext s; exact (congrFun h s.1).symm
    have harg' : P.enc t (x (P.sched t).1) (fun s => m s.1) r =
        P.enc t (x (P.sched t).1) (fun s => P.runMsg x r s.1) r := congrArg (fun f => P.enc t (x (P.sched t).1) f r) harg
    rw [← ht]
    exact harg'
  · intro h
    funext t
    suffices ∀ (k : ℕ) (t : Fin P.T), t.val = k → P.runMsg x r t = m t from this t.val t rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht
      rw [runMsg]
      have hprev : (fun s : { s : Fin P.T // s.val < t.val ∧ (P.sched s).2 = (P.sched t).1 } =>
          P.runMsg x r s.1) = (fun s : { s : Fin P.T // s.val < t.val ∧ (P.sched s).2 = (P.sched t).1 } =>
          m s.1) := by
        funext s
        exact ih s.1.val (ht ▸ s.2.1) s.1 rfl
      rw [hprev]
      exact (Finset.mem_filter.mp (h (P.sched t).1)).2 t rfl

private lemma uniform_map_pmf_eq_card_div {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype α] [DecidableEq α] (f : Ω → α) (a : α) :
    ((ProbDist.uniform : ProbDist Ω).map f).pmf a =
      ((Finset.univ.filter (fun x : Ω => f x = a)).card : ℝ) / (Fintype.card Ω : ℝ) := by
  simp only [ProbDist.map, ProbDist.uniform]
  calc _
      = ∑ x ∈ Finset.univ.filter (fun x : Ω => f x = a), (1 : ℝ) / (Fintype.card Ω : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : f x = a <;> simp [hx]
    _ = ((Finset.univ.filter (fun x : Ω => f x = a)).card : ℝ) / (Fintype.card Ω : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Internal finite-alphabet version of Lemma 2, Part 1. -/
theorem rect_cond_indep_entropy_fin (P : InteractiveAllReduceProtocol N G R)
    [∀ t, Fintype (P.Msg t)]
    (v : Fin N) (r : R) :
    letI : Nonempty G := ⟨1⟩
    let U : ProbDist (Fin N → G) := ProbDist.uniform
    cent U (fun x => x v) (fun x => (P.fullTranscript x r, dropCoord v x)) =
      cent U (fun x => x v) (fun x => P.fullTranscript x r) := by
  classical
  intro U
  set M_tot : ℝ := (Fintype.card (Fin N → G) : ℝ)
  have hM_pos : 0 < M_tot := Nat.cast_pos.mpr Fintype.card_pos
  -- Count of `x` with `Π(x, r) = m` is `∏ u, |rectSlice P u m r|`.
  have hcount_m : ∀ m : (t : Fin P.T) → P.Msg t,
      (Finset.univ.filter (fun x : Fin N → G => P.fullTranscript x r = m)).card =
        ∏ u : Fin N, (P.rectSlice u m r).card := by
    intro m
    have hfilt : Finset.univ.filter (fun x : Fin N → G => P.fullTranscript x r = m) =
        Fintype.piFinset (fun u : Fin N => P.rectSlice u m r) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      exact P.fullTranscript_eq_iff_rectSlice x m r
    rw [hfilt, Fintype.card_piFinset]
  -- Count of `x` with `x v = g` and `Π(x, r) = m` is `(if g ∈ slice v then 1 else 0) * ∏_{u ≠ v} |slice u|`.
  have hcount_gm : ∀ (g : G) (m : (t : Fin P.T) → P.Msg t),
      (Finset.univ.filter (fun x : Fin N → G => x v = g ∧ P.fullTranscript x r = m)).card =
        (if g ∈ P.rectSlice v m r then 1 else 0) *
          ∏ u ∈ Finset.univ.erase v, (P.rectSlice u m r).card := by
    intro g m
    by_cases hg : g ∈ P.rectSlice v m r
    · simp only [hg, ↓reduceIte, one_mul]
      have hbij : (Finset.univ.filter (fun x : Fin N → G => x v = g ∧ P.fullTranscript x r = m)).card =
          (Fintype.piFinset (fun u : { u : Fin N // u ≠ v } => P.rectSlice u.1 m r)).card := by
        refine Finset.card_bij (fun x _ => dropCoord v x) ?_ ?_ ?_
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          rw [Fintype.mem_piFinset]
          intro u
          exact (P.fullTranscript_eq_iff_rectSlice x m r).mp hx'.2 u.1
        · intro x1 hx1 x2 hx2 hdrop
          have h1 := (Finset.mem_filter.mp hx1).2.1
          have h2 := (Finset.mem_filter.mp hx2).2.1
          funext u
          by_cases huv : u = v
          · rw [huv, h1, h2]
          · exact congrFun hdrop ⟨u, huv⟩
        · intro rest hrest
          refine ⟨insertCoord v rest g, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by simp [insertCoord], (P.fullTranscript_eq_iff_rectSlice _ m r).mpr fun u => ?_⟩
            simp only [insertCoord]
            split_ifs with huv
            · subst huv; exact hg
            · exact (Fintype.mem_piFinset.mp hrest) ⟨u, huv⟩
          · funext u; simp [dropCoord, insertCoord, u.2]
      rw [hbij, Fintype.card_piFinset]
      refine Finset.prod_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro u hu; exact ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    · simp only [hg, ↓reduceIte, zero_mul]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ ⟨hxv, htr⟩
      exact hg (hxv ▸ (P.fullTranscript_eq_iff_rectSlice x m r).mp htr v)
  -- Algebraic identity: `negPLogP (a / M) = (a / M) * log2 M - (a / M) * log2 a` for `a > 0`,
  -- so for any `k > 0`, `∑_{i ∈ s} negPLogP (c / M) - negPLogP (|s| * c / M) = (|s| * c / M) * log2 |s|`!
  have hblock : ∀ (s : Finset G) (c : ℝ), 0 ≤ c →
      (∑ g : G, negPLogP (if g ∈ s then c / M_tot else 0)) -
        negPLogP ((s.card : ℝ) * c / M_tot) =
      ((s.card : ℝ) * c / M_tot) * log2 (s.card : ℝ) := by
    intro s c hc
    by_cases hs : s.card = 0
    · have hse : s = ∅ := Finset.card_eq_zero.mp hs
      subst hse; simp [negPLogP_zero]
    · by_cases hc0 : c = 0
      · subst hc0; simp [negPLogP_zero]
      · have hs_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
        have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have hsum_s : ∑ g : G, negPLogP (if g ∈ s then c / M_tot else 0) =
            (s.card : ℝ) * negPLogP (c / M_tot) := by
          have h1 : ∀ g : G, negPLogP (if g ∈ s then c / M_tot else 0) =
              if g ∈ s then negPLogP (c / M_tot) else 0 := by
            intro g; split_ifs <;> simp [negPLogP_zero]
          simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
        rw [hsum_s]
        unfold negPLogP
        have hp1 : 0 < c / M_tot := div_pos hc_pos hM_pos
        have hp2 : 0 < (s.card : ℝ) * c / M_tot := div_pos (mul_pos hs_pos hc_pos) hM_pos
        rw [if_neg (not_le.mpr hp1), if_neg (not_le.mpr hp2)]
        have hlog : log2 ((s.card : ℝ) * c / M_tot) = log2 (s.card : ℝ) + log2 (c / M_tot) := by
          rw [mul_div_assoc, log2_mul_pos hs_pos hp1]
        rw [hlog]; ring
  -- Evaluate RHS: `cent U (x v) (Π r)`
  have hRHS : cent U (fun x => x v) (fun x => P.fullTranscript x r) =
      ∑ m : (t : Fin P.T) → P.Msg t,
        ((∏ u : Fin N, (P.rectSlice u m r).card : ℕ) : ℝ) / M_tot *
          log2 ((P.rectSlice v m r).card : ℝ) := by
    rw [cent_eq_sub]
    unfold ent shannonEntropy
    rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    set c : ℝ := ((∏ u ∈ Finset.univ.erase v, (P.rectSlice u m r).card : ℕ) : ℝ)
    have hpmf1 : ∀ g : G, (U.map (fun x => (x v, P.fullTranscript x r))).pmf (g, m) =
        if g ∈ P.rectSlice v m r then c / M_tot else 0 := by
      intro g
      rw [uniform_map_pmf_eq_card_div]
      have hfilt : (Finset.univ.filter (fun x : Fin N → G => (x v, P.fullTranscript x r) = (g, m))) =
          Finset.univ.filter (fun x : Fin N → G => x v = g ∧ P.fullTranscript x r = m) := by
        ext x; simp [Prod.mk.injEq]
      rw [hfilt, hcount_gm g m]
      split_ifs <;> simp [c, M_tot]
    have hpmf2 : (U.map (fun x => P.fullTranscript x r)).pmf m =
        ((P.rectSlice v m r).card : ℝ) * c / M_tot := by
      rw [uniform_map_pmf_eq_card_div, hcount_m m,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), Nat.cast_mul]
    simp_rw [hpmf1, hpmf2]
    rw [hblock (P.rectSlice v m r) c (Nat.cast_nonneg _),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), Nat.cast_mul]
  -- Evaluate LHS: `cent U (x v) (Π r, dropCoord v x)`
  have hLHS : cent U (fun x => x v) (fun x => (P.fullTranscript x r, dropCoord v x)) =
      ∑ m : (t : Fin P.T) → P.Msg t,
        ((∏ u : Fin N, (P.rectSlice u m r).card : ℕ) : ℝ) / M_tot *
          log2 ((P.rectSlice v m r).card : ℝ) := by
    rw [cent_eq_sub]
    unfold ent shannonEntropy
    rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hinner : ∀ rest : { u : Fin N // u ≠ v } → G,
        (∑ g : G, negPLogP ((U.map (fun x => (x v, P.fullTranscript x r, dropCoord v x))).pmf (g, m, rest))) -
          negPLogP ((U.map (fun x => (P.fullTranscript x r, dropCoord v x))).pmf (m, rest)) =
        if (∀ u : { u : Fin N // u ≠ v }, rest u ∈ P.rectSlice u.1 m r) then
          (((P.rectSlice v m r).card : ℝ) / M_tot) * log2 ((P.rectSlice v m r).card : ℝ)
        else 0 := by
      intro rest
      by_cases hrest : ∀ u : { u : Fin N // u ≠ v }, rest u ∈ P.rectSlice u.1 m r
      · simp only [hrest, ↓reduceIte]
        have hpmf1 : ∀ g : G,
            (U.map (fun x => (x v, P.fullTranscript x r, dropCoord v x))).pmf (g, m, rest) =
            if g ∈ P.rectSlice v m r then (1 : ℝ) / M_tot else 0 := by
          intro g
          rw [uniform_map_pmf_eq_card_div]
          by_cases hg : g ∈ P.rectSlice v m r
          · simp only [hg, ↓reduceIte]
            have hsing : Finset.univ.filter (fun x : Fin N → G =>
                (x v, P.fullTranscript x r, dropCoord v x) = (g, m, rest)) =
                {insertCoord v rest g} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Prod.mk.injEq]
              constructor
              · rintro ⟨hxv, _, hdrop⟩
                funext u; simp only [insertCoord]
                split_ifs with huv
                · rw [huv, hxv]
                · exact congrFun hdrop ⟨u, huv⟩
              · rintro rfl
                refine ⟨by simp [insertCoord], (P.fullTranscript_eq_iff_rectSlice _ m r).mpr fun u => ?_, ?_⟩
                · simp only [insertCoord]; split_ifs with huv
                  · subst huv; exact hg
                  · exact hrest ⟨u, huv⟩
                · funext u; simp [dropCoord, insertCoord, u.2]
            rw [hsing, Finset.card_singleton, Nat.cast_one]
          · simp only [hg, ↓reduceIte]
            have hemp : Finset.univ.filter (fun x : Fin N → G =>
                (x v, P.fullTranscript x r, dropCoord v x) = (g, m, rest)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro x _ heq
              have hxv : x v = g := (Prod.mk.inj heq).1
              have htr : P.fullTranscript x r = m := (Prod.mk.inj (Prod.mk.inj heq).2).1
              exact hg (hxv ▸ (P.fullTranscript_eq_iff_rectSlice x m r).mp htr v)
            rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        have hpmf2 : (U.map (fun x => (P.fullTranscript x r, dropCoord v x))).pmf (m, rest) =
            ((P.rectSlice v m r).card : ℝ) * 1 / M_tot := by
          rw [uniform_map_pmf_eq_card_div, mul_one]
          congr 1
          have hcard : (Finset.univ.filter (fun x : Fin N → G =>
              (P.fullTranscript x r, dropCoord v x) = (m, rest))).card =
              (P.rectSlice v m r).card := by
            refine Finset.card_bij (fun x _ => x v) ?_ ?_ ?_
            · intro x hx
              have htr := (Prod.mk.inj (Finset.mem_filter.mp hx).2).1
              exact (P.fullTranscript_eq_iff_rectSlice x m r).mp htr v
            · intro x1 hx1 x2 hx2 hxv
              have hd1 := (Prod.mk.inj (Finset.mem_filter.mp hx1).2).2
              have hd2 := (Prod.mk.inj (Finset.mem_filter.mp hx2).2).2
              funext u; by_cases huv : u = v
              · rw [huv, hxv]
              · exact (congrFun hd1 ⟨u, huv⟩).trans (congrFun hd2 ⟨u, huv⟩).symm
            · intro g hg
              refine ⟨insertCoord v rest g, ?_, by simp [insertCoord]⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
              refine ⟨(P.fullTranscript_eq_iff_rectSlice _ m r).mpr fun u => ?_, ?_⟩
              · simp only [insertCoord]; split_ifs with huv
                · subst huv; exact hg
                · exact hrest ⟨u, huv⟩
              · funext u; simp [dropCoord, insertCoord, u.2]
          exact_mod_cast hcard
        simp_rw [hpmf1, hpmf2]
        simpa using hblock (P.rectSlice v m r) 1 zero_le_one
      · simp only [hrest, ↓reduceIte]
        have hpmf1 : ∀ g : G,
            (U.map (fun x => (x v, P.fullTranscript x r, dropCoord v x))).pmf (g, m, rest) = 0 := by
          intro g; rw [uniform_map_pmf_eq_card_div]
          have hemp : Finset.univ.filter (fun x : Fin N → G =>
              (x v, P.fullTranscript x r, dropCoord v x) = (g, m, rest)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x _ heq
            have htr : P.fullTranscript x r = m := (Prod.mk.inj (Prod.mk.inj heq).2).1
            have hdrop : dropCoord v x = rest := (Prod.mk.inj (Prod.mk.inj heq).2).2
            exact hrest fun u => hdrop ▸ (P.fullTranscript_eq_iff_rectSlice x m r).mp htr u.1
          rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        have hpmf2 : (U.map (fun x => (P.fullTranscript x r, dropCoord v x))).pmf (m, rest) = 0 := by
          rw [uniform_map_pmf_eq_card_div]
          have hemp : Finset.univ.filter (fun x : Fin N → G =>
              (P.fullTranscript x r, dropCoord v x) = (m, rest)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x _ heq
            have htr : P.fullTranscript x r = m := (Prod.mk.inj heq).1
            have hdrop : dropCoord v x = rest := (Prod.mk.inj heq).2
            exact hrest fun u => hdrop ▸ (P.fullTranscript_eq_iff_rectSlice x m r).mp htr u.1
          rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        simp [hpmf1, hpmf2, negPLogP_zero]
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_rest : (Finset.univ.filter (fun rest : { u : Fin N // u ≠ v } → G =>
        ∀ u, rest u ∈ P.rectSlice u.1 m r)).card =
        ∏ u ∈ Finset.univ.erase v, (P.rectSlice u m r).card := by
      have hfilt : Finset.univ.filter (fun rest : { u : Fin N // u ≠ v } → G =>
          ∀ u, rest u ∈ P.rectSlice u.1 m r) =
          Fintype.piFinset (fun u : { u : Fin N // u ≠ v } => P.rectSlice u.1 m r) := by
        ext rest; simp [Fintype.mem_piFinset]
      rw [hfilt, Fintype.card_piFinset]
      refine Finset.prod_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro u hu; exact ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hcard_rest, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), Nat.cast_mul]
    ring
  rw [hLHS, hRHS]

/-- Internal finite-alphabet version of Lemma 2, Part 2. -/
theorem rect_residual_uncertainty_lb_fin (P : InteractiveAllReduceProtocol N G R)
    [∀ t, Fintype (P.Msg t)]
    (hN : 2 ≤ N) (hG : 2 ≤ Fintype.card G)
    (w : Fin N → Fin N) (hw : ∀ v, w v ≠ v) (r : R) :
    letI : Nonempty G := ⟨1⟩
    let U : ProbDist (Fin N → G) := ProbDist.uniform
    ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
      ∑ v : Fin N, clippedFano (Fintype.card G) (P.errProbAt (w v) r) ≤
      cent U (fun x => P.fullTranscript x r) targetProd := by
  intro U
  -- For each `v`, build the group-order-preserving estimator `est_v(Π, X_{-v})` of `X_v`.
  have hXv_le : ∀ v : Fin N,
      cent U (fun x => x v) (fun x => P.fullTranscript x r) ≤
        clippedFano (Fintype.card G) (P.errProbAt (w v) r) := by
    intro v
    rw [← P.rect_cond_indep_entropy_fin v r]
    -- Define `est : (((t : Fin P.T) → P.Msg t) × ({ u : Fin N // u ≠ v } → G)) → G`
    let est : (((t : Fin P.T) → P.Msg t) × ({ u : Fin N // u ≠ v } → G)) → G :=
      fun p =>
        let rest := p.2
        let m := p.1
        let sHat := P.dec (w v) (rest ⟨w v, hw v⟩) (fun s => m s.1) r
        (prodBefore v (insertCoord v rest 1))⁻¹ * sHat * (prodAfter v (insertCoord v rest 1))⁻¹
    have hfano := fano_inequality (U.mapPair (fun x => x v) (fun x => (P.fullTranscript x r, dropCoord v x)))
      est hG
    -- Verify `estErrorProb = P.errProbAt (w v) r`
    have herr_eq : estErrorProb
        (U.mapPair (fun x => x v) (fun x => (P.fullTranscript x r, dropCoord v x))) est =
        P.errProbAt (w v) r := by
      classical
      unfold estErrorProb errProbAt ProbDist.mapPair ProbDist.map
      rw [Fintype.sum_prod_type]
      -- Swap sums and collapse `a = x v`, `b = (Π(x, r), X_{-v})`
      trans (∑ a : G, ∑ b : ((t : Fin P.T) → P.Msg t) × ({ u : Fin N // u ≠ v } → G),
          ∑ x : Fin N → G,
            if (x v, (P.fullTranscript x r, dropCoord v x)) = (a, b) ∧ est b ≠ a
            then U.pmf x else 0)
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : est b = a
        · simp [h]
        · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, and_true]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : (x v, P.fullTranscript x r, dropCoord v x) = (a, b) <;> simp [hx]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (P.fullTranscript x r, dropCoord v x)]
      · rw [Finset.sum_eq_single (x v)]
        · have hiff : est (P.fullTranscript x r, dropCoord v x) = x v ↔
              P.decoded (w v) x r = targetProd x := by
            have hdrop : dropCoord v (insertCoord v (dropCoord v x) 1) = dropCoord v x := by
              funext u; simp [dropCoord, insertCoord, u.2]
            have hval : est (P.fullTranscript x r, dropCoord v x) =
                (prodBefore v x)⁻¹ * P.decoded (w v) x r * (prodAfter v x)⁻¹ := by
              simp only [est, decoded, fullTranscript, dropCoord]
              rw [prodBefore_eq_of_dropCoord v hdrop, prodAfter_eq_of_dropCoord v hdrop]
            rw [hval, targetProd_split v x]
            constructor
            · intro h
              calc P.decoded (w v) x r
                  = prodBefore v x * ((prodBefore v x)⁻¹ * P.decoded (w v) x r * (prodAfter v x)⁻¹) *
                      prodAfter v x := by group
                _ = prodBefore v x * x v * prodAfter v x := by rw [h]
            · intro h
              rw [h]; group
          by_cases hdec : P.decoded (w v) x r = targetProd x
          · have hest : est (P.fullTranscript x r, dropCoord v x) = x v := hiff.mpr hdec
            simp [hdec, hest]
          · have hest : est (P.fullTranscript x r, dropCoord v x) ≠ x v := fun h => hdec (hiff.mp h)
            simp [hdec, hest, U]
        · intro a _ hne
          have : (x v, P.fullTranscript x r, dropCoord v x) ≠ (a, P.fullTranscript x r, dropCoord v x) :=
            fun h => hne (Prod.mk.inj h).1.symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hne
        refine Finset.sum_eq_zero fun a _ => ?_
        have : (x v, P.fullTranscript x r, dropCoord v x) ≠ (a, b) :=
          fun h => hne (Prod.mk.inj h).2.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [herr_eq] at hfano
    have hclip := fanoDelta_le_clippedFano hG ⟨P.errProbAt_nonneg (w v) r, P.errProbAt_le_one (w v) r⟩
    exact le_trans hfano hclip
  -- Assemble `H(Π | S) ≥ I(Π; X | S) = H(X | S) - H(X | S, Π) ≥ (N-1)log|G| - ∑ H(X_v | Π)`
  have hXS := (uniform_targetProd_entropies (G := G) hN).2.1
  have hsub1 : cent U id (fun x => (P.fullTranscript x r, targetProd x)) ≤
      cent U id (fun x => P.fullTranscript x r) := by
    have hsw := cent_pair_le_right U id targetProd (fun x => P.fullTranscript x r)
    have heq : cent U id (fun x => (P.fullTranscript x r, targetProd x)) =
        cent U id (fun x => (targetProd x, P.fullTranscript x r)) := by
      rw [cent_eq_sub, cent_eq_sub]
      congr 1
      · let e : ((Fin N → G) × ((t : Fin P.T) → P.Msg t) × G) ≃
            ((Fin N → G) × G × ((t : Fin P.T) → P.Msg t)) :=
          Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)
        exact (ent_congr_equiv U (fun x => (x, (P.fullTranscript x r, targetProd x))) e).symm
      · exact (ent_congr_equiv U (fun x => (P.fullTranscript x r, targetProd x))
          (Equiv.prodComm _ _)).symm
    linarith
  have hsub2 : cent U id (fun x => P.fullTranscript x r) ≤
      ∑ v : Fin N, cent U (fun x => x v) (fun x => P.fullTranscript x r) :=
    cent_subadd_fin U (fun v x => x v) (fun x => P.fullTranscript x r)
  have hsum_le : ∑ v : Fin N, cent U (fun x => x v) (fun x => P.fullTranscript x r) ≤
      ∑ v : Fin N, clippedFano (Fintype.card G) (P.errProbAt (w v) r) :=
    Finset.sum_le_sum fun v _ => hXv_le v
  have hcmi_eq : cmi U (fun x => P.fullTranscript x r) id targetProd =
      cent U (fun x => P.fullTranscript x r) targetProd -
        cent U (fun x => P.fullTranscript x r) (fun x => (id x, targetProd x)) :=
    cmi_eq_cent_sub U _ _ _
  have hcmi_sym : cmi U (fun x => P.fullTranscript x r) id targetProd =
      cent U id targetProd - cent U id (fun x => (P.fullTranscript x r, targetProd x)) := by
    rw [cmi_symm, cmi_eq_cent_sub]
  have hdet0 : cent U (fun x => P.fullTranscript x r) (fun x => (id x, targetProd x)) = 0 :=
    cent_of_det U (fun p => P.fullTranscript p.1 r) (fun _ => rfl)
  linarith

/-! ### 4. Theorem 1: Nonlinear Interactive All-Reduce Converse -/

/-- Helper: telescoping sum over `Fin n`. -/
private lemma sum_fin_telescope_sub (f : ℕ → ℝ) (n : ℕ) :
    ∑ t : Fin n, (f t.val - f (t.val + 1)) = f 0 - f n := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f k - f (k + 1)) n]
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_fin_telescope_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ t : Fin n, (f (t.val + 1) - f t.val) = f n - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k) n]
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- Helper: prefix transcript at `t + 1` is in bijection with `(runMsg t, prefixTranscript t)`. -/
private def equivPrefixSucc (P : InteractiveAllReduceProtocol N G R) (t : Fin P.T) :
    ((s : { s : Fin P.T // s.val < t.val + 1 }) → P.Msg s.1) ≃
      (P.Msg t × ((s : { s : Fin P.T // s.val < t.val }) → P.Msg s.1)) where
  toFun f := (f ⟨t, Nat.lt_succ_self t.val⟩, fun s => f ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
  invFun p s :=
    if h : s.1 = t then h.symm ▸ p.1
    else p.2 ⟨s.1, by
      have h1 := s.2
      have h2 : s.1.val ≠ t.val := fun heq => h (Fin.ext heq)
      omega⟩
  left_inv f := by
    funext s
    rcases s with ⟨s1, hs⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨mt, prev⟩
    apply Prod.ext
    · simp
    · funext s
      have hne : s.1 ≠ t := fun h => by
        have hlt : s.1.val < t.val := s.2
        rw [h] at hlt
        exact lt_irrefl _ hlt
      simp [hne]

/-- Helper: local knowledge of `v` at `t + 1` when `v_t = v` is in bijection with
    `(runMsg t, localKnow v t)`. -/
private def equivLocalKnowSuccEq (P : InteractiveAllReduceProtocol N G R)
    (v : Fin N) (t : Fin P.T) (hvt : (P.sched t).2 = v) :
    (G × ((s : { s : Fin P.T // s.val < t.val + 1 ∧ (P.sched s).2 = v }) → P.Msg s.1)) ≃
      (P.Msg t × (G × ((s : { s : Fin P.T // s.val < t.val ∧ (P.sched s).2 = v }) → P.Msg s.1))) where
  toFun p := (p.2 ⟨t, Nat.lt_succ_self t.val, hvt⟩, (p.1, fun s => p.2 ⟨s.1, Nat.lt_succ_of_lt s.2.1, s.2.2⟩))
  invFun q := (q.2.1, fun s =>
    if h : s.1 = t then h.symm ▸ q.1
    else q.2.2 ⟨s.1, by
      have h1 := s.2.1
      have h2 : s.1.val ≠ t.val := fun heq => h (Fin.ext heq)
      omega, s.2.2⟩)
  left_inv p := by
    rcases p with ⟨g, f⟩
    apply Prod.ext
    · rfl
    · funext s; rcases s with ⟨s1, hs⟩; dsimp only; split_ifs with h
      · subst h; rfl
      · rfl
  right_inv q := by
    rcases q with ⟨mt, g, prev⟩
    apply Prod.ext
    · simp
    · apply Prod.ext
      · rfl
      · funext s
        have hne : s.1 ≠ t := fun h => by
          have hlt : s.1.val < t.val := s.2.1
          rw [h] at hlt
          exact lt_irrefl _ hlt
        simp [hne]

/-- Helper: local knowledge of `v` at `t + 1` when `v_t ≠ v` is in bijection with `localKnow v t`. -/
private def equivLocalKnowSuccNe (P : InteractiveAllReduceProtocol N G R)
    (v : Fin N) (t : Fin P.T) (hvt : (P.sched t).2 ≠ v) :
    (G × ((s : { s : Fin P.T // s.val < t.val + 1 ∧ (P.sched s).2 = v }) → P.Msg s.1)) ≃
      (G × ((s : { s : Fin P.T // s.val < t.val ∧ (P.sched s).2 = v }) → P.Msg s.1)) where
  toFun p := (p.1, fun s => p.2 ⟨s.1, Nat.lt_succ_of_lt s.2.1, s.2.2⟩)
  invFun q := (q.1, fun s => q.2 ⟨s.1, by
    have h1 := s.2.1
    have h2 : s.1.val ≠ t.val := fun heq => hvt (by rw [← Fin.ext heq]; exact s.2.2)
    omega, s.2.2⟩)
  left_inv p := by rcases p with ⟨g, f⟩; rfl
  right_inv q := by rcases q with ⟨g, f⟩; rfl

/-- Internal finite-alphabet version of Theorem 1 (per-realization bound). -/
theorem allreduce_per_r_converse_fin (P : InteractiveAllReduceProtocol N G R)
    [∀ t, Fintype (P.Msg t)]
    (hN : 2 ≤ N) (hG : 2 ≤ Fintype.card G)
    (w : Fin N → Fin N) (hw : ∀ v, w v ≠ v) (r : R) :
    letI : Nonempty G := ⟨1⟩
    let U : ProbDist (Fin N → G) := ProbDist.uniform
    2 * ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
      ∑ v : Fin N, (clippedFano (Fintype.card G) (P.errProbAt v r) +
        clippedFano (Fintype.card G) (P.errProbAt (w v) r)) ≤
      ∑ t : Fin P.T, ent U (fun x => P.runMsg x r t) := by
  intro U
  -- Helper: `cent U f (S, M_{<t+1}) = cent U f (M_t, (S, M_{<t}))`
  have hcent_pref_succ : ∀ {α : Type _} [Fintype α] (f : (Fin N → G) → α) (t : Fin P.T),
      cent U f (fun x => (targetProd x, P.prefixTranscript (t.val + 1) x r)) =
        cent U f (fun x => (P.runMsg x r t, (targetProd x, P.prefixTranscript t.val x r))) := by
    intro α _ f t
    let e : (G × ((s : { s : Fin P.T // s.val < t.val + 1 }) → P.Msg s.1)) ≃
        (P.Msg t × (G × ((s : { s : Fin P.T // s.val < t.val }) → P.Msg s.1))) :=
      (Equiv.prodCongr (Equiv.refl G) (P.equivPrefixSucc t)).trans
        { toFun := fun p => (p.2.1, (p.1, p.2.2))
          invFun := fun q => (q.2.1, (q.1, q.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [cent_eq_sub, cent_eq_sub]
    have h1 : ent U (fun x => (targetProd x, P.prefixTranscript (t.val + 1) x r)) =
        ent U (fun x => (P.runMsg x r t, (targetProd x, P.prefixTranscript t.val x r))) :=
      (ent_congr_equiv U (fun x => (targetProd x, P.prefixTranscript (t.val + 1) x r)) e).symm
    have h2 : ent U (fun x => (f x, (targetProd x, P.prefixTranscript (t.val + 1) x r))) =
        ent U (fun x => (f x, (P.runMsg x r t, (targetProd x, P.prefixTranscript t.val x r)))) :=
      (ent_congr_equiv U (fun x => (f x, (targetProd x, P.prefixTranscript (t.val + 1) x r)))
        (Equiv.prodCongr (Equiv.refl α) e)).symm
    rw [h1, h2]
  -- Step 1: Total-correlation potential `Ψ(k)`
  let Ψ : ℕ → ℝ := fun k =>
    (∑ v : Fin N, cent U (fun x => x v) (fun x => (targetProd x, P.prefixTranscript k x r))) -
      cent U id (fun x => (targetProd x, P.prefixTranscript k x r))
  have hΨ0 : Ψ 0 = log2 (Fintype.card G : ℝ) := by
    have hconst : ∀ {α : Type _} [Fintype α] (f : (Fin N → G) → α),
        cent U f (fun x => (targetProd x, P.prefixTranscript 0 x r)) = cent U f targetProd := by
      intro α _ f
      let e : (G × ((s : { s : Fin P.T // s.val < 0 }) → P.Msg s.1)) ≃ G :=
        { toFun := Prod.fst
          invFun := fun g => (g, fun s => absurd s.2 (Nat.not_lt_zero _))
          left_inv := fun p => by
            rcases p with ⟨g, h⟩; apply Prod.ext
            · rfl
            · funext s; exact absurd s.2 (Nat.not_lt_zero _)
          right_inv := fun _ => rfl }
      rw [cent_eq_sub, cent_eq_sub]
      have h1 := ent_congr_equiv U (fun x => (targetProd x, P.prefixTranscript 0 x r)) e
      have h2 := ent_congr_equiv U (fun x => (f x, (targetProd x, P.prefixTranscript 0 x r)))
        (Equiv.prodCongr (Equiv.refl α) e)
      rw [← h1, ← h2]; rfl
    dsimp only [Ψ]
    rw [hconst id]
    have hsum_v : ∑ v : Fin N, cent U (fun x => x v) (fun x => (targetProd x, P.prefixTranscript 0 x r)) =
        ∑ v : Fin N, cent U (fun x => x v) targetProd :=
      Finset.sum_congr rfl fun v _ => hconst (fun x => x v)
    rw [hsum_v]
    have hU := uniform_targetProd_entropies (G := G) hN
    have hU2 : ∀ v : Fin N, cent U (fun x => x v) targetProd = log2 (Fintype.card G : ℝ) :=
      fun v => (hU.2.2 v).1
    simp_rw [hU2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hU.2.1]
    ring
  have hΨT : 0 ≤ Ψ P.T := by
    dsimp only [Ψ]
    have hsub := cent_subadd_fin U (fun v x => x v) (fun x => (targetProd x, P.prefixTranscript P.T x r))
    change 0 ≤ (∑ v : Fin N, cent U (fun x => x v) (fun x => (targetProd x, P.prefixTranscript P.T x r))) -
      cent U (fun x v => x v) (fun x => (targetProd x, P.prefixTranscript P.T x r))
    linarith
  have hstep_Ψ : ∀ t : Fin P.T,
      cmi U (fun x => P.runMsg x r t) (fun x => x (P.sched t).2)
        (fun x => (targetProd x, P.prefixTranscript t.val x r)) ≤
      Ψ t.val - Ψ (t.val + 1) := by
    intro t
    have hdiff : Ψ t.val - Ψ (t.val + 1) =
        (∑ v : Fin N, cmi U (fun x => P.runMsg x r t) (fun x => x v)
          (fun x => (targetProd x, P.prefixTranscript t.val x r))) -
        cmi U (fun x => P.runMsg x r t) id (fun x => (targetProd x, P.prefixTranscript t.val x r)) := by
      dsimp only [Ψ]
      have h1 : ∀ v : Fin N,
          cent U (fun x => x v) (fun x => (targetProd x, P.prefixTranscript t.val x r)) -
          cent U (fun x => x v) (fun x => (targetProd x, P.prefixTranscript (t.val + 1) x r)) =
          cmi U (fun x => P.runMsg x r t) (fun x => x v)
            (fun x => (targetProd x, P.prefixTranscript t.val x r)) := by
        intro v
        rw [hcent_pref_succ (fun x => x v) t, cmi_symm, cmi_eq_cent_sub]
      have h2 : cent U id (fun x => (targetProd x, P.prefixTranscript t.val x r)) -
          cent U id (fun x => (targetProd x, P.prefixTranscript (t.val + 1) x r)) =
          cmi U (fun x => P.runMsg x r t) id
            (fun x => (targetProd x, P.prefixTranscript t.val x r)) := by
        rw [hcent_pref_succ id t, cmi_symm, cmi_eq_cent_sub]
      rw [← h2]
      have hsum_eq : ∑ v : Fin N, cmi U (fun x => P.runMsg x r t) (fun x => x v)
          (fun x => (targetProd x, P.prefixTranscript t.val x r)) =
          (∑ v : Fin N, cent U (fun x => x v) (fun x => (targetProd x, P.prefixTranscript t.val x r))) -
          (∑ v : Fin N, cent U (fun x => x v) (fun x => (targetProd x, P.prefixTranscript (t.val + 1) x r))) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => (h1 v).symm
      rw [hsum_eq]; ring
    rw [hdiff]
    -- `runMsg t` is deterministic given `(x u_t, S, M_{<t})` and given `(x, S, M_{<t})`
    have hdet_u : cent U (fun x => P.runMsg x r t)
        (fun x => (x (P.sched t).1, (targetProd x, P.prefixTranscript t.val x r))) = 0 :=
      cent_of_det U (fun p => P.enc t p.1 (fun s => p.2.2 ⟨s.1, s.2.1⟩) r)
        (fun x => by rw [runMsg]; rfl)
    have hdet_x : cent U (fun x => P.runMsg x r t)
        (fun x => (id x, (targetProd x, P.prefixTranscript t.val x r))) = 0 :=
      cent_of_det U (fun p => P.runMsg p.1 r t) (fun _ => rfl)
    have hcancel : cmi U (fun x => P.runMsg x r t) (fun x => x (P.sched t).1)
        (fun x => (targetProd x, P.prefixTranscript t.val x r)) =
        cmi U (fun x => P.runMsg x r t) id (fun x => (targetProd x, P.prefixTranscript t.val x r)) := by
      rw [cmi_eq_cent_sub, cmi_eq_cent_sub, hdet_u, hdet_x]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (P.sched t).1), hcancel]
    have hmem_vt : (P.sched t).2 ∈ Finset.univ.erase (P.sched t).1 :=
      Finset.mem_erase.mpr ⟨(P.sched_ne t).symm, Finset.mem_univ _⟩
    have hle := Finset.single_le_sum (f := fun v : Fin N =>
        cmi U (fun x => P.runMsg x r t) (fun x => x v)
          (fun x => (targetProd x, P.prefixTranscript t.val x r)))
      (fun v _ => cmi_nonneg U _ _ _) hmem_vt
    linarith
  have htele_Ψ : ∑ t : Fin P.T, cmi U (fun x => P.runMsg x r t) (fun x => x (P.sched t).2)
      (fun x => (targetProd x, P.prefixTranscript t.val x r)) ≤ log2 (Fintype.card G : ℝ) := by
    have hsum_le : ∑ t : Fin P.T, cmi U (fun x => P.runMsg x r t) (fun x => x (P.sched t).2)
        (fun x => (targetProd x, P.prefixTranscript t.val x r)) ≤
        ∑ t : Fin P.T, (Ψ t.val - Ψ (t.val + 1)) :=
      Finset.sum_le_sum fun t _ => hstep_Ψ t
    have htele : ∑ t : Fin P.T, (Ψ t.val - Ψ (t.val + 1)) = Ψ 0 - Ψ P.T := by
      have hrange : ∑ t : Fin P.T, (Ψ t.val - Ψ (t.val + 1)) =
          ∑ k ∈ Finset.range P.T, (Ψ k - Ψ (k + 1)) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => Ψ k - Ψ (k + 1)) P.T]
      rw [hrange]
      induction P.T with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    linarith
  -- Step 2: Chain rule for `H(Π | S)`
  have hchain_Pi : ∑ t : Fin P.T, cent U (fun x => P.runMsg x r t)
      (fun x => (targetProd x, P.prefixTranscript t.val x r)) =
      cent U (fun x => P.fullTranscript x r) targetProd := by
    have hstep : ∀ t : Fin P.T,
        cent U (fun x => P.runMsg x r t) (fun x => (targetProd x, P.prefixTranscript t.val x r)) =
        ent U (fun x => (targetProd x, P.prefixTranscript (t.val + 1) x r)) -
        ent U (fun x => (targetProd x, P.prefixTranscript t.val x r)) := by
      intro t
      rw [cent_eq_sub]
      congr 1
      let e : (G × ((s : { s : Fin P.T // s.val < t.val + 1 }) → P.Msg s.1)) ≃
          (P.Msg t × (G × ((s : { s : Fin P.T // s.val < t.val }) → P.Msg s.1))) :=
        (Equiv.prodCongr (Equiv.refl G) (P.equivPrefixSucc t)).trans
          { toFun := fun p => (p.2.1, (p.1, p.2.2))
            invFun := fun q => (q.2.1, (q.1, q.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      exact ent_congr_equiv U (fun x => (targetProd x, P.prefixTranscript (t.val + 1) x r)) e
    simp_rw [hstep]
    have htele : ∑ t : Fin P.T,
        (ent U (fun x => (targetProd x, P.prefixTranscript (t.val + 1) x r)) -
         ent U (fun x => (targetProd x, P.prefixTranscript t.val x r))) =
        ent U (fun x => (targetProd x, P.prefixTranscript P.T x r)) -
        ent U (fun x => (targetProd x, P.prefixTranscript 0 x r)) :=
      sum_fin_telescope_succ (fun k => ent U (fun x => (targetProd x, P.prefixTranscript k x r))) P.T
    rw [htele, cent_eq_sub]
    have h0 : ent U (fun x => (targetProd x, P.prefixTranscript 0 x r)) = ent U targetProd := by
      let e : (G × ((s : { s : Fin P.T // s.val < 0 }) → P.Msg s.1)) ≃ G :=
        { toFun := Prod.fst
          invFun := fun g => (g, fun s => absurd s.2 (Nat.not_lt_zero _))
          left_inv := fun p => by
            rcases p with ⟨g, h⟩; apply Prod.ext
            · rfl
            · funext s; exact absurd s.2 (Nat.not_lt_zero _)
          right_inv := fun _ => rfl }
      exact (ent_congr_equiv U (fun x => (targetProd x, P.prefixTranscript 0 x r)) e).symm
    have hT : ent U (fun x => (targetProd x, P.prefixTranscript P.T x r)) =
        ent U (fun x => (P.fullTranscript x r, targetProd x)) := by
      let e : (G × ((s : { s : Fin P.T // s.val < P.T }) → P.Msg s.1)) ≃
          (((t : Fin P.T) → P.Msg t) × G) :=
        { toFun := fun p => (fun t => p.2 ⟨t, t.isLt⟩, p.1)
          invFun := fun q => (q.2, fun s => q.1 s.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (ent_congr_equiv U (fun x => (targetProd x, P.prefixTranscript P.T x r)) e).symm
    rw [h0, hT]
  -- Step 2b: Receiver mutual-information telescoping
  have htele_recv : ∑ t : Fin P.T,
      cmi U targetProd (fun x => P.runMsg x r t) (fun x => P.localKnow (P.sched t).2 t.val x r) =
      ∑ v : Fin N, (log2 (Fintype.card G : ℝ) - cent U targetProd (fun x => P.localKnow v P.T x r)) := by
    have hstep_v : ∀ (t : Fin P.T) (v : Fin N),
        cent U targetProd (fun x => P.localKnow v t.val x r) -
        cent U targetProd (fun x => P.localKnow v (t.val + 1) x r) =
        if (P.sched t).2 = v then
          cmi U targetProd (fun x => P.runMsg x r t) (fun x => P.localKnow v t.val x r)
        else 0 := by
      intro t v
      split_ifs with hvt
      · rw [cmi_eq_cent_sub]
        congr 1
        rw [cent_eq_sub, cent_eq_sub]
        have h1 := ent_congr_equiv U (fun x => P.localKnow v (t.val + 1) x r)
          (P.equivLocalKnowSuccEq v t hvt)
        have h2 := ent_congr_equiv U (fun x => (targetProd x, P.localKnow v (t.val + 1) x r))
          (Equiv.prodCongr (Equiv.refl G) (P.equivLocalKnowSuccEq v t hvt))
        rw [← h1, ← h2]
        rfl
      · rw [cent_eq_sub, cent_eq_sub]
        have h1 := ent_congr_equiv U (fun x => P.localKnow v (t.val + 1) x r)
          (P.equivLocalKnowSuccNe v t hvt)
        have h2 := ent_congr_equiv U (fun x => (targetProd x, P.localKnow v (t.val + 1) x r))
          (Equiv.prodCongr (Equiv.refl G) (P.equivLocalKnowSuccNe v t hvt))
        rw [← h1, ← h2]
        change (ent U (fun x => (targetProd x, P.localKnow v t.val x r)) -
          ent U (fun x => P.localKnow v t.val x r)) -
          (ent U (fun x => (targetProd x, P.localKnow v t.val x r)) -
          ent U (fun x => P.localKnow v t.val x r)) = 0
        ring
    have hsum_t : ∑ t : Fin P.T,
        cmi U targetProd (fun x => P.runMsg x r t) (fun x => P.localKnow (P.sched t).2 t.val x r) =
        ∑ t : Fin P.T, ∑ v : Fin N,
          (cent U targetProd (fun x => P.localKnow v t.val x r) -
           cent U targetProd (fun x => P.localKnow v (t.val + 1) x r)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp_rw [hstep_v]
      rw [Finset.sum_eq_single (P.sched t).2]
      · simp
      · intro v _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_t, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have ht : ∑ t : Fin P.T,
        (cent U targetProd (fun x => P.localKnow v t.val x r) -
         cent U targetProd (fun x => P.localKnow v (t.val + 1) x r)) =
        cent U targetProd (fun x => P.localKnow v 0 x r) -
        cent U targetProd (fun x => P.localKnow v P.T x r) :=
      sum_fin_telescope_sub (fun k => cent U targetProd (fun x => P.localKnow v k x r)) P.T
    rw [ht]
    congr 1
    -- `localKnow v 0` is in bijection with `x v`
    let e0 : (G × ((s : { s : Fin P.T // s.val < 0 ∧ (P.sched s).2 = v }) → P.Msg s.1)) ≃ G :=
      { toFun := Prod.fst
        invFun := fun g => (g, fun s => absurd s.2.1 (Nat.not_lt_zero _))
        left_inv := fun p => by
          rcases p with ⟨g, h⟩; apply Prod.ext
          · rfl
          · funext s; exact absurd s.2.1 (Nat.not_lt_zero _)
        right_inv := fun _ => rfl }
    rw [cent_eq_sub, ← ent_congr_equiv U (fun x => P.localKnow v 0 x r) e0,
      ← ent_congr_equiv U (fun x => (targetProd x, P.localKnow v 0 x r))
        (Equiv.prodCongr (Equiv.refl G) e0)]
    have heq0 : cent U targetProd (fun x => x v) = log2 (Fintype.card G : ℝ) :=
      ((uniform_targetProd_entropies (G := G) hN).2.2 v).2
    rw [cent_eq_sub] at heq0
    exact heq0
  -- Step 2c: Fano bound on `H(S | K_v(T))`
  have hfano_v : ∀ v : Fin N,
      cent U targetProd (fun x => P.localKnow v P.T x r) ≤
        clippedFano (Fintype.card G) (P.errProbAt v r) := by
    intro v
    let est : (G × ((s : { s : Fin P.T // s.val < P.T ∧ (P.sched s).2 = v }) → P.Msg s.1)) → G :=
      fun p => P.dec v p.1 (fun s => p.2 ⟨s.1, s.1.isLt, s.2⟩) r
    have hf := fano_inequality (U.mapPair targetProd (fun x => P.localKnow v P.T x r)) est hG
    have herr : estErrorProb (U.mapPair targetProd (fun x => P.localKnow v P.T x r)) est =
        P.errProbAt v r := by
      classical
      unfold estErrorProb errProbAt ProbDist.mapPair ProbDist.map
      rw [Fintype.sum_prod_type]
      trans (∑ a : G, ∑ b : G × ((s : { s : Fin P.T // s.val < P.T ∧ (P.sched s).2 = v }) → P.Msg s.1),
          ∑ x : Fin N → G,
            if (targetProd x, P.localKnow v P.T x r) = (a, b) ∧ est b ≠ a then U.pmf x else 0)
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : est b = a
        · simp [h]
        · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, and_true]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : (targetProd x, P.localKnow v P.T x r) = (a, b) <;> simp [hx]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (P.localKnow v P.T x r)]
      · rw [Finset.sum_eq_single (targetProd x)]
        · have hest : est (P.localKnow v P.T x r) = P.decoded v x r := rfl
          rw [hest]
          by_cases h : P.decoded v x r = targetProd x <;> simp [h, U]
        · intro a _ hne
          have : (targetProd x, P.localKnow v P.T x r) ≠ (a, P.localKnow v P.T x r) :=
            fun h => hne (Prod.mk.inj h).1.symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hne
        refine Finset.sum_eq_zero fun a _ => ?_
        have : (targetProd x, P.localKnow v P.T x r) ≠ (a, b) :=
          fun h => hne (Prod.mk.inj h).2.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [herr] at hf
    exact le_trans hf (fanoDelta_le_clippedFano hG ⟨P.errProbAt_nonneg v r, P.errProbAt_le_one v r⟩)
  -- Step 2d: Per-step entropy decomposition
  have hstep_ent : ∀ t : Fin P.T,
      cmi U targetProd (fun x => P.runMsg x r t) (fun x => P.localKnow (P.sched t).2 t.val x r) +
      cent U (fun x => P.runMsg x r t) (fun x => (targetProd x, P.prefixTranscript t.val x r)) -
      cmi U (fun x => P.runMsg x r t) (fun x => x (P.sched t).2)
        (fun x => (targetProd x, P.prefixTranscript t.val x r)) ≤
      ent U (fun x => P.runMsg x r t) := by
    intro t
    have h1 : cent U (fun x => P.runMsg x r t) (fun x => P.localKnow (P.sched t).2 t.val x r) ≤
        ent U (fun x => P.runMsg x r t) := cent_le_ent U _ _
    have h2 : cent U (fun x => P.runMsg x r t) (fun x => P.localKnow (P.sched t).2 t.val x r) =
        cmi U targetProd (fun x => P.runMsg x r t) (fun x => P.localKnow (P.sched t).2 t.val x r) +
        cent U (fun x => P.runMsg x r t)
          (fun x => (targetProd x, P.localKnow (P.sched t).2 t.val x r)) := by
      rw [cmi_symm, cmi_eq_cent_sub]; ring
    -- `(S, K_{v_t}(t))` is a deterministic function of `(X_{v_t}, (S, M_{<t}))`
    let proj : (G × (G × ((s : { s : Fin P.T // s.val < t.val }) → P.Msg s.1))) →
        (G × (G × ((s : { s : Fin P.T // s.val < t.val ∧ (P.sched s).2 = (P.sched t).2 }) → P.Msg s.1))) :=
      fun p => (p.2.1, (p.1, fun s => p.2.2 ⟨s.1, s.2.1⟩))
    have h3 : cent U (fun x => P.runMsg x r t)
          (fun x => (x (P.sched t).2, (targetProd x, P.prefixTranscript t.val x r))) ≤
        cent U (fun x => P.runMsg x r t)
          (fun x => (targetProd x, P.localKnow (P.sched t).2 t.val x r)) :=
      cent_le_cent_comp U (fun x => P.runMsg x r t)
        (fun x => (x (P.sched t).2, (targetProd x, P.prefixTranscript t.val x r))) proj
    have h4 : cent U (fun x => P.runMsg x r t)
        (fun x => (x (P.sched t).2, (targetProd x, P.prefixTranscript t.val x r))) =
        cent U (fun x => P.runMsg x r t) (fun x => (targetProd x, P.prefixTranscript t.val x r)) -
        cmi U (fun x => P.runMsg x r t) (fun x => x (P.sched t).2)
          (fun x => (targetProd x, P.prefixTranscript t.val x r)) := by
      rw [cmi_eq_cent_sub]; ring
    linarith
  -- Sum `hstep_ent` over `t : Fin P.T` and combine all bounds!
  have hsum_step := Finset.sum_le_sum (s := Finset.univ) fun t _ => hstep_ent t
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, htele_recv, hchain_Pi] at hsum_step
  have hrect := P.rect_residual_uncertainty_lb_fin hN hG w hw r
  have hsum_fano : ∑ v : Fin N, (log2 (Fintype.card G : ℝ) -
      cent U targetProd (fun x => P.localKnow v P.T x r)) ≥
      (N : ℝ) * log2 (Fintype.card G : ℝ) -
        ∑ v : Fin N, clippedFano (Fintype.card G) (P.errProbAt v r) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle := Finset.sum_le_sum (s := Finset.univ) fun v _ => hfano_v v
    linarith
  have hsum_add : ∑ v : Fin N, (clippedFano (Fintype.card G) (P.errProbAt v r) +
      clippedFano (Fintype.card G) (P.errProbAt (w v) r)) =
      (∑ v : Fin N, clippedFano (Fintype.card G) (P.errProbAt v r)) +
      (∑ v : Fin N, clippedFano (Fintype.card G) (P.errProbAt (w v) r)) :=
    Finset.sum_add_distrib
  linarith

/-! ### 4. Generalization to Arbitrary Randomness Spaces and Discrete Message Alphabets -/

/-- Reachable messages at step `t` for fixed randomness realization `r : R` (finite, of size
    `≤ |G|^N`), padded with `none` for out-of-image transcripts. -/
abbrev restrictMsg (P : InteractiveAllReduceProtocol N G R) (r : R) (t : Fin P.T) : Type :=
  Option { m : P.Msg t // m ∈ Finset.univ.image (fun x : Fin N → G => P.runMsg x r t) }

instance restrictAt_msgFintype {P : InteractiveAllReduceProtocol N G R} {r : R}
    (t : Fin P.T) : Fintype (P.restrictMsg r t) :=
  inferInstance

/-- Finite-alphabet restriction of `P` at a fixed randomness realization `r : R`.
    For every input `x : Fin N → G`, `runMsg`, `decoded`, and `errProbAt` match `P` exactly. -/
@[reducible]
def restrictAt (P : InteractiveAllReduceProtocol N G R) (r : R) :
    InteractiveAllReduceProtocol N G Unit where
  T := P.T
  sched := P.sched
  sched_ne := P.sched_ne
  Msg := P.restrictMsg r
  enc t g recv _ :=
    if h : ∀ s : { s : Fin P.T // s.val < t.val ∧ (P.sched s).2 = (P.sched t).1 },
        (recv s).isSome then
      let m := P.enc t g (fun s => (Option.get (recv s) (h s)).1) r
      if hm : m ∈ Finset.univ.image (fun x : Fin N → G => P.runMsg x r t) then
        some ⟨m, hm⟩
      else none
    else none
  dec v g recv _ :=
    if h : ∀ s : { s : Fin P.T // (P.sched s).2 = v }, (recv s).isSome then
      P.dec v g (fun s => (Option.get (recv s) (h s)).1) r
    else 1

lemma restrictAt_runMsg (P : InteractiveAllReduceProtocol N G R) (r : R)
    (x : Fin N → G) (t : Fin P.T) :
    (P.restrictAt r).runMsg x () t =
      some ⟨P.runMsg x r t, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ := by
  suffices ∀ (k : ℕ) (t : Fin P.T), t.val = k →
      (P.restrictAt r).runMsg x () t =
        some ⟨P.runMsg x r t, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ from
    this t.val t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t ht
    conv_lhs => rw [runMsg.eq_1]; dsimp only [restrictAt]
    have hs : ∀ s : { s : Fin P.T // s.val < t.val ∧ (P.sched s).2 = (P.sched t).1 },
        (P.restrictAt r).runMsg x () s.1 =
          some ⟨P.runMsg x r s.1, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ :=
      fun s => ih s.1.val (ht ▸ s.2.1) s.1 rfl
    have hsome : ∀ s : { s : Fin P.T // s.val < t.val ∧ (P.sched s).2 = (P.sched t).1 },
        ((P.restrictAt r).runMsg x () s.1).isSome := fun s => by rw [hs s]; rfl
    rw [dite_eq_left_of_eq_true (eq_true hsome)]
    have harg : (fun s : { s : Fin P.T // s.val < t.val ∧ (P.sched s).2 = (P.sched t).1 } =>
        (Option.get ((P.restrictAt r).runMsg x () s.1) (hsome s)).1) =
        (fun s : { s : Fin P.T // s.val < t.val ∧ (P.sched s).2 = (P.sched t).1 } =>
          P.runMsg x r s.1) := by
      funext s
      simp only [hs s, Option.get_some]
    have hm_eq : P.enc t (x (P.sched t).1)
        (fun s => (Option.get ((P.restrictAt r).runMsg x () s.1) (hsome s)).1) r =
        P.runMsg x r t := by
      rw [harg, ← runMsg.eq_1]
    have hmem : P.enc t (x (P.sched t).1)
        (fun s => (Option.get ((P.restrictAt r).runMsg x () s.1) (hsome s)).1) r ∈
        Finset.univ.image (fun x : Fin N → G => P.runMsg x r t) := by
      rw [hm_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hmem)]
    exact congrArg some (Subtype.ext hm_eq)

lemma restrictAt_decoded (P : InteractiveAllReduceProtocol N G R) (r : R)
    (v : Fin N) (x : Fin N → G) :
    (P.restrictAt r).decoded v x () = P.decoded v x r := by
  unfold decoded
  dsimp only [restrictAt]
  have hsome : ∀ s : { s : Fin P.T // (P.sched s).2 = v },
      ((P.restrictAt r).runMsg x () s.1).isSome := fun s => by rw [P.restrictAt_runMsg r x s.1]; rfl
  rw [dite_eq_left_of_eq_true (eq_true hsome)]
  congr 1; funext s
  simp only [P.restrictAt_runMsg r x s.1, Option.get_some]

lemma restrictAt_errProbAt (P : InteractiveAllReduceProtocol N G R) (r : R) (v : Fin N) :
    (P.restrictAt r).errProbAt v () = P.errProbAt v r := by
  classical
  unfold errProbAt
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [P.restrictAt_decoded r v x]

/-- **Lemma 2, Part 1 (Multiparty Rectangle Conditional Independence, general alphabets):**
    For fixed `r : R` (with arbitrary randomness space `R` and arbitrary discrete message
    alphabets `P.Msg t`), `H(X_v | Π, X_{-v}, R = r) = H(X_v | Π, R = r)` for every `v`. -/
theorem rect_cond_indep_entropy (P : InteractiveAllReduceProtocol N G R)
    (v : Fin N) (r : R) :
    letI : Nonempty G := ⟨1⟩
    letI : DecidableEq G := Classical.decEq G
    let U : ProbDist (Fin N → G) := ProbDist.uniform
    centAt U (fun x => x v) (fun x => (P.fullTranscript x r, dropCoord v x)) =
      centAt U (fun x => x v) (fun x => P.fullTranscript x r) := by
  intro U
  letI : DecidableEq G := Classical.decEq G
  letI : ∀ t, Fintype ((P.restrictAt r).Msg t) := fun t => inferInstanceAs (Fintype (P.restrictMsg r t))
  have hfin : cent U (fun x => x v) (fun x => ((P.restrictAt r).fullTranscript x (), dropCoord v x)) =
      cent U (fun x => x v) (fun x => (P.restrictAt r).fullTranscript x ()) :=
    (P.restrictAt r).rect_cond_indep_entropy_fin v ()
  rw [← centAt_eq_cent, ← centAt_eq_cent] at hfin
  -- `fullTranscript` of `restrictAt r` is obtained by an injective post-composition on `fullTranscript` of `P`
  let liftT : ((t : Fin P.T) → P.restrictMsg r t) → ((t : Fin P.T) → Option (P.Msg t)) :=
    fun m t => (m t).map Subtype.val
  have hliftT_inj : Function.Injective liftT := by
    intro m₁ m₂ h
    funext t
    have ht := congrFun h t
    cases hm1 : m₁ t with
    | none =>
      cases hm2 : m₂ t with
      | none => rfl
      | some b => simp [liftT, hm1, hm2] at ht
    | some a =>
      cases hm2 : m₂ t with
      | none => simp [liftT, hm1, hm2] at ht
      | some b =>
        simp only [liftT, hm1, hm2, Option.map_some, Option.some.injEq] at ht
        exact congrArg some (Subtype.ext ht)
  let liftSome : ((t : Fin P.T) → P.Msg t) → ((t : Fin P.T) → Option (P.Msg t)) :=
    fun m t => some (m t)
  have hliftSome_inj : Function.Injective liftSome := fun m₁ m₂ h =>
    funext fun t => Option.some.inj (congrFun h t)
  have hcomp1 : liftT ∘ (fun x => (P.restrictAt r).fullTranscript x ()) =
      liftSome ∘ (fun x => P.fullTranscript x r) := by
    funext x t
    dsimp only [Function.comp_apply, liftT, liftSome, fullTranscript]
    rw [P.restrictAt_runMsg r x t]
    rfl
  have hpair_eq : (fun p : ((t : Fin P.T) → P.restrictMsg r t) × ({ u : Fin N // u ≠ v } → G) =>
        (liftT p.1, p.2)) ∘ (fun x => ((P.restrictAt r).fullTranscript x (), dropCoord v x)) =
      (fun p : ((t : Fin P.T) → P.Msg t) × ({ u : Fin N // u ≠ v } → G) =>
        (liftSome p.1, p.2)) ∘ (fun x => (P.fullTranscript x r, dropCoord v x)) := by
    funext x
    exact Prod.ext (congrFun hcomp1 x) rfl
  have h1 : centAt U (fun x => x v) (fun x => ((P.restrictAt r).fullTranscript x (), dropCoord v x)) =
      centAt U (fun x => x v) (fun x => (P.fullTranscript x r, dropCoord v x)) := by
    have ha := centAt_congr_comp_inj U (fun x => x v)
      (fun x => ((P.restrictAt r).fullTranscript x (), dropCoord v x))
      id Function.injective_id
      (fun p => (liftT p.1, p.2))
      (fun p q h => Prod.ext (hliftT_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    have hb := centAt_congr_comp_inj U (fun x => x v)
      (fun x => (P.fullTranscript x r, dropCoord v x))
      id Function.injective_id
      (fun p => (liftSome p.1, p.2))
      (fun p q h => Prod.ext (hliftSome_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    rw [← ha, ← hb, hpair_eq]
  have h2 : centAt U (fun x => x v) (fun x => (P.restrictAt r).fullTranscript x ()) =
      centAt U (fun x => x v) (fun x => P.fullTranscript x r) := by
    have ha := centAt_congr_comp_inj U (fun x => x v)
      (fun x => (P.restrictAt r).fullTranscript x ())
      id Function.injective_id liftT hliftT_inj
    have hb := centAt_congr_comp_inj U (fun x => x v)
      (fun x => P.fullTranscript x r)
      id Function.injective_id liftSome hliftSome_inj
    rw [← ha, ← hb, hcomp1]
  rw [← h1, ← h2]
  exact hfin

/-- **Lemma 2, Part 2 (Residual Uncertainty Lower Bound, general alphabets):**
    For any peer choice `w : Fin N → Fin N` with `∀ v, w v ≠ v`,
    `H(Π | S, R = r) ≥ (N - 1) log₂|G| - ∑ v, δ̄(ε_{w(v)}(r))`. -/
theorem rect_residual_uncertainty_lb (P : InteractiveAllReduceProtocol N G R)
    (hN : 2 ≤ N) (hG : 2 ≤ Fintype.card G)
    (w : Fin N → Fin N) (hw : ∀ v, w v ≠ v) (r : R) :
    letI : Nonempty G := ⟨1⟩
    letI : DecidableEq G := Classical.decEq G
    let U : ProbDist (Fin N → G) := ProbDist.uniform
    ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
      ∑ v : Fin N, clippedFano (Fintype.card G) (P.errProbAt (w v) r) ≤
      centAt U (fun x => P.fullTranscript x r) targetProd := by
  intro U
  letI : DecidableEq G := Classical.decEq G
  letI : ∀ t, Fintype ((P.restrictAt r).Msg t) := fun t => inferInstanceAs (Fintype (P.restrictMsg r t))
  have hfin : ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
      ∑ v : Fin N, clippedFano (Fintype.card G) ((P.restrictAt r).errProbAt (w v) ()) ≤
      cent U (fun x => (P.restrictAt r).fullTranscript x ()) targetProd :=
    (P.restrictAt r).rect_residual_uncertainty_lb_fin hN hG w hw ()
  simp_rw [P.restrictAt_errProbAt r] at hfin
  rw [← centAt_eq_cent] at hfin
  let liftT : ((t : Fin P.T) → P.restrictMsg r t) → ((t : Fin P.T) → Option (P.Msg t)) :=
    fun m t => (m t).map Subtype.val
  have hliftT_inj : Function.Injective liftT := by
    intro m₁ m₂ h
    funext t
    have ht := congrFun h t
    cases hm1 : m₁ t with
    | none => cases hm2 : m₂ t with
      | none => rfl
      | some b => simp [liftT, hm1, hm2] at ht
    | some a => cases hm2 : m₂ t with
      | none => simp [liftT, hm1, hm2] at ht
      | some b =>
        simp only [liftT, hm1, hm2, Option.map_some, Option.some.injEq] at ht
        exact congrArg some (Subtype.ext ht)
  let liftSome : ((t : Fin P.T) → P.Msg t) → ((t : Fin P.T) → Option (P.Msg t)) :=
    fun m t => some (m t)
  have hliftSome_inj : Function.Injective liftSome := fun m₁ m₂ h =>
    funext fun t => Option.some.inj (congrFun h t)
  have hcomp : liftT ∘ (fun x => (P.restrictAt r).fullTranscript x ()) =
      liftSome ∘ (fun x => P.fullTranscript x r) := by
    funext x t
    dsimp only [Function.comp_apply, liftT, liftSome, fullTranscript]
    rw [P.restrictAt_runMsg r x t]
    rfl
  have hcent_eq : centAt U (fun x => (P.restrictAt r).fullTranscript x ()) targetProd =
      centAt U (fun x => P.fullTranscript x r) targetProd := by
    have ha := centAt_congr_comp_inj U (fun x => (P.restrictAt r).fullTranscript x ()) targetProd
      liftT hliftT_inj id Function.injective_id
    have hb := centAt_congr_comp_inj U (fun x => P.fullTranscript x r) targetProd
      liftSome hliftSome_inj id Function.injective_id
    rw [← ha, ← hb, hcomp]
  rwa [← hcent_eq]

/-- **Theorem 1 (Per-Realization Bound, eq. (5), general alphabets):**
    For any fixed randomness `r : R` (no `[Fintype R]` or `[Fintype (Msg t)]` required) and any
    peer choice `w : Fin N → Fin N` with `∀ v, w v ≠ v`,
    `∑ t, H(M_t | R = r) ≥ 2(N - 1) log₂|G| - ∑ v, (δ̄(ε_v(r)) + δ̄(ε_{w(v)}(r)))`. -/
theorem allreduce_per_r_converse (P : InteractiveAllReduceProtocol N G R)
    (hN : 2 ≤ N) (hG : 2 ≤ Fintype.card G)
    (w : Fin N → Fin N) (hw : ∀ v, w v ≠ v) (r : R) :
    2 * ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
      ∑ v : Fin N, (clippedFano (Fintype.card G) (P.errProbAt v r) +
        clippedFano (Fintype.card G) (P.errProbAt (w v) r)) ≤
      ∑ t : Fin P.T, P.entAt t r := by
  letI : Nonempty G := ⟨1⟩
  letI : ∀ t, Fintype ((P.restrictAt r).Msg t) := fun t => inferInstanceAs (Fintype (P.restrictMsg r t))
  let U : ProbDist (Fin N → G) := ProbDist.uniform
  have hfin : 2 * ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
      ∑ v : Fin N, (clippedFano (Fintype.card G) ((P.restrictAt r).errProbAt v ()) +
        clippedFano (Fintype.card G) ((P.restrictAt r).errProbAt (w v) ())) ≤
      ∑ t : Fin P.T, ent U (fun x => (P.restrictAt r).runMsg x () t) :=
    (P.restrictAt r).allreduce_per_r_converse_fin hN hG w hw ()
  simp_rw [P.restrictAt_errProbAt r] at hfin
  have hent_eq : ∀ t : Fin P.T, ent U (fun x => (P.restrictAt r).runMsg x () t) = P.entAt t r := by
    intro t
    rw [← entAt_eq_ent]
    let liftM : P.restrictMsg r t → Option (P.Msg t) := Option.map Subtype.val
    have hliftM_inj : Function.Injective liftM := by
      intro a b h
      cases a with
      | none => cases b with
        | none => rfl
        | some _ => simp [liftM] at h
      | some a' => cases b with
        | none => simp [liftM] at h
        | some b' =>
          simp only [liftM, Option.map_some, Option.some.injEq] at h
          exact congrArg some (Subtype.ext h)
    have hcomp : liftM ∘ (fun x => (P.restrictAt r).runMsg x () t) =
        Option.some ∘ (fun x => P.runMsg x r t) := by
      funext x
      dsimp only [Function.comp_apply, liftM]
      rw [P.restrictAt_runMsg r x t]
      rfl
    have ha := entAt_congr_comp_inj U (fun x => (P.restrictAt r).runMsg x () t) liftM hliftM_inj
    have hb := entAt_congr_comp_inj U (fun x => P.runMsg x r t) Option.some (Option.some_injective _)
    unfold InteractiveAllReduceProtocol.entAt
    rw [← ha, ← hb, hcomp]
  exact le_trans hfin (le_of_eq (Finset.sum_congr rfl fun t _ => hent_eq t))

/-- Helper: finset sum of integrable functions is integrable. -/
private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MeasureTheory.integrable_zero α ℝ μ
  | insert i s hi ih =>
    have h1 : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: Bochner integral commutes with finite sums. -/
private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [h1, MeasureTheory.integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum' s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

/-- Helper: `clippedFano M ∘ f` is `AEMeasurable` whenever `f` is `AEMeasurable` and takes values
    in `[0, 1]`. -/
private lemma clippedFano_comp_aemeasurable {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {M : ℕ} (hM : 2 ≤ M) {f : α → ℝ}
    (hf : AEMeasurable f μ) (hmem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    AEMeasurable (fun x => clippedFano M (f x)) μ := by
  let g : ℝ → ℝ := fun t => clippedFano M (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hg_cont : Continuous g :=
    (clippedFano_continuousOn hM).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) (fun t => (Set.projIcc (0 : ℝ) 1 zero_le_one t).2)
  have heq : (fun x => clippedFano M (f x)) = g ∘ f := by
    funext x
    simp only [g, Function.comp_apply, Set.coe_projIcc,
      max_eq_right (hmem x).1, min_eq_right (hmem x).2]
  rw [heq]
  exact hg_cont.measurable.comp_aemeasurable hf

/-- Helper: Jensen's inequality on `clippedFano` over an arbitrary probability measure `μ` on `R`. -/
private lemma integral_clippedFano_errProbAt_le (P : InteractiveAllReduceProtocol N G R)
    [MeasurableSpace R] (μ : MeasureTheory.Measure R) [MeasureTheory.IsProbabilityMeasure μ]
    (hG : 2 ≤ Fintype.card G) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (v : Fin N) (hmeas : AEMeasurable (fun r => P.errProbAt v r) μ)
    (herr : P.errProb μ v ≤ ε) :
    (∫ r, clippedFano (Fintype.card G) (P.errProbAt v r) ∂μ) ≤
      clippedFano (Fintype.card G) ε := by
  have hint_err : MeasureTheory.Integrable (fun r => P.errProbAt v r) μ :=
    MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (P.errProbAt_nonneg v r)]
        exact P.errProbAt_le_one v r)
  have hcont := clippedFano_continuousOn (M := Fintype.card G) hG
  have hcf_aemeas : AEMeasurable (clippedFano (Fintype.card G) ∘ fun r => P.errProbAt v r) μ :=
    clippedFano_comp_aemeasurable hG hmeas fun r =>
      ⟨P.errProbAt_nonneg v r, P.errProbAt_le_one v r⟩
  have hcf_bound : ∀ r : R, ‖clippedFano (Fintype.card G) (P.errProbAt v r)‖ ≤
      log2 (Fintype.card G : ℝ) := by
    intro r
    have hmem : P.errProbAt v r ∈ Set.Icc 0 1 := ⟨P.errProbAt_nonneg v r, P.errProbAt_le_one v r⟩
    have hnn : 0 ≤ clippedFano (Fintype.card G) (P.errProbAt v r) := by
      have h0 := clippedFano_zero (M := Fintype.card G) hG
      have hmono := clippedFano_monotoneOn hG ⟨le_rfl, zero_le_one⟩ hmem (P.errProbAt_nonneg v r)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact clippedFano_le_log2 hG hmem
  have hint_cf : MeasureTheory.Integrable
      (clippedFano (Fintype.card G) ∘ fun r => P.errProbAt v r) μ :=
    MeasureTheory.Integrable.of_bound hcf_aemeas.aestronglyMeasurable
      (log2 (Fintype.card G : ℝ)) (Filter.Eventually.of_forall hcf_bound)
  have hjensen := (clippedFano_concaveOn hG).le_map_integral
    hcont isClosed_Icc
    (Filter.Eventually.of_forall fun r => ⟨P.errProbAt_nonneg v r, P.errProbAt_le_one v r⟩)
    hint_err hint_cf
  have herr_mem : P.errProb μ v ∈ Set.Icc 0 1 := by
    unfold errProb
    refine ⟨MeasureTheory.integral_nonneg fun r => P.errProbAt_nonneg v r, ?_⟩
    calc (∫ r, P.errProbAt v r ∂μ)
        ≤ ∫ _r, (1 : ℝ) ∂μ := MeasureTheory.integral_mono hint_err (MeasureTheory.integrable_const 1)
          (fun r => P.errProbAt_le_one v r)
      _ = 1 := by simp
  have hmono := clippedFano_monotoneOn hG herr_mem ⟨hε0, hε1⟩ herr
  exact le_trans hjensen hmono

/-- **Theorem 1 (Entropy Form, eq. (3), general probability space `(R, μ)` and discrete `Msg t`):**
    For any `ε`-error interactive All-Reduce protocol (`ε ∈ [0, 1]`, `N ≥ 2`, `|G| ≥ 2`) with
    arbitrary randomness probability space `(R, μ)` and arbitrary discrete message alphabets `Msg t`,
    `∑_t H(M_t | R) ≥ 2(N - 1) log₂|G| - 2N δ̄(ε)`. -/
theorem allreduce_entropy_converse (P : InteractiveAllReduceProtocol N G R)
    [MeasurableSpace R] (μ : MeasureTheory.Measure R) [MeasureTheory.IsProbabilityMeasure μ]
    (hN : 2 ≤ N) (hG : 2 ≤ Fintype.card G)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmeas_err : ∀ v : Fin N, AEMeasurable (fun r => P.errProbAt v r) μ)
    (hmeas_ent : ∀ t : Fin P.T, AEMeasurable (fun r => P.entAt t r) μ)
    (herr : ∀ v : Fin N, P.errProb μ v ≤ ε) :
    2 * ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
      2 * (N : ℝ) * clippedFano (Fintype.card G) ε ≤
      ∑ t : Fin P.T, ∫ r, P.entAt t r ∂μ := by
  letI : Nonempty G := ⟨1⟩
  let w : Fin N → Fin N := fun v => ⟨(v.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  have hw : ∀ v : Fin N, w v ≠ v := by
    intro v heq
    have hv := congrArg Fin.val heq
    dsimp only [w] at hv
    by_cases hlt : v.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have h1 : v.val + 1 = N := by omega
      rw [h1, Nat.mod_self] at hv; omega
  have hcont := clippedFano_continuousOn (M := Fintype.card G) hG
  have hint_cf : ∀ v : Fin N, MeasureTheory.Integrable
      (fun r => clippedFano (Fintype.card G) (P.errProbAt v r)) μ := by
    intro v
    have hcf_aemeas : AEMeasurable (fun r => clippedFano (Fintype.card G) (P.errProbAt v r)) μ :=
      clippedFano_comp_aemeasurable hG (hmeas_err v) fun r =>
        ⟨P.errProbAt_nonneg v r, P.errProbAt_le_one v r⟩
    refine MeasureTheory.Integrable.of_bound hcf_aemeas.aestronglyMeasurable
      (log2 (Fintype.card G : ℝ)) (Filter.Eventually.of_forall fun r => ?_)
    have hmem : P.errProbAt v r ∈ Set.Icc 0 1 := ⟨P.errProbAt_nonneg v r, P.errProbAt_le_one v r⟩
    have hnn : 0 ≤ clippedFano (Fintype.card G) (P.errProbAt v r) := by
      have h0 := clippedFano_zero (M := Fintype.card G) hG
      have hmono := clippedFano_monotoneOn hG ⟨le_rfl, zero_le_one⟩ hmem (P.errProbAt_nonneg v r)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact clippedFano_le_log2 hG hmem
  have hint_ent : ∀ t : Fin P.T, MeasureTheory.Integrable (fun r => P.entAt t r) μ := by
    intro t
    refine MeasureTheory.Integrable.of_bound (hmeas_ent t).aestronglyMeasurable
      (log2 (Fintype.card (Fin N → G) : ℝ)) (Filter.Eventually.of_forall fun r => ?_)
    unfold InteractiveAllReduceProtocol.entAt
    rw [Real.norm_eq_abs, abs_of_nonneg (entAt_nonneg _ _)]
    exact entAt_le_log2_card_domain _ _
  have hint_sum : MeasureTheory.Integrable (fun r =>
      ∑ v : Fin N, (clippedFano (Fintype.card G) (P.errProbAt v r) +
        clippedFano (Fintype.card G) (P.errProbAt (w v) r))) μ :=
    integrable_finset_sum' Finset.univ
      (f := fun v r => clippedFano (Fintype.card G) (P.errProbAt v r) +
        clippedFano (Fintype.card G) (P.errProbAt (w v) r))
      fun v _ => (hint_cf v).add (hint_cf (w v))
  have hint_lhs : MeasureTheory.Integrable (fun r =>
      2 * ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
        ∑ v : Fin N, (clippedFano (Fintype.card G) (P.errProbAt v r) +
          clippedFano (Fintype.card G) (P.errProbAt (w v) r))) μ :=
    (MeasureTheory.integrable_const _).sub hint_sum
  have hint_rhs : MeasureTheory.Integrable (fun r => ∑ t : Fin P.T, P.entAt t r) μ :=
    integrable_finset_sum' Finset.univ fun t _ => hint_ent t
  have hmono := MeasureTheory.integral_mono hint_lhs hint_rhs
    (fun r => P.allreduce_per_r_converse hN hG w hw r)
  rw [integral_finset_sum' Finset.univ (fun t _ => hint_ent t)] at hmono
  rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const _) hint_sum] at hmono
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hmono
  rw [integral_finset_sum' Finset.univ
    (f := fun v r => clippedFano (Fintype.card G) (P.errProbAt v r) +
      clippedFano (Fintype.card G) (P.errProbAt (w v) r))
    (fun v _ => (hint_cf v).add (hint_cf (w v)))] at hmono
  have hsum_j : ∑ v : Fin N, (∫ r, (clippedFano (Fintype.card G) (P.errProbAt v r) +
        clippedFano (Fintype.card G) (P.errProbAt (w v) r)) ∂μ) ≤
      2 * (N : ℝ) * clippedFano (Fintype.card G) ε := by
    calc ∑ v : Fin N, (∫ r, (clippedFano (Fintype.card G) (P.errProbAt v r) +
            clippedFano (Fintype.card G) (P.errProbAt (w v) r)) ∂μ)
        = ∑ v : Fin N, ((∫ r, clippedFano (Fintype.card G) (P.errProbAt v r) ∂μ) +
            (∫ r, clippedFano (Fintype.card G) (P.errProbAt (w v) r) ∂μ)) := by
          refine Finset.sum_congr rfl fun v _ =>
            MeasureTheory.integral_add (hint_cf v) (hint_cf (w v))
      _ ≤ ∑ _v : Fin N, (clippedFano (Fintype.card G) ε + clippedFano (Fintype.card G) ε) :=
          Finset.sum_le_sum fun v _ =>
            add_le_add
              (P.integral_clippedFano_errProbAt_le μ hG hε0 hε1 v (hmeas_err v) (herr v))
              (P.integral_clippedFano_errProbAt_le μ hG hε0 hε1 (w v) (hmeas_err (w v)) (herr (w v)))
      _ = 2 * (N : ℝ) * clippedFano (Fintype.card G) ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-- **Theorem 1 (Unified `StepBitCode` Converse, eqs. (4a)--(4b)):**
    Covers both fixed per-step bit budgets and expected codeword lengths of arbitrary injective
    uniquely decodable (prefix-free) binary codes, on arbitrary probability spaces `(R, μ)` and
    arbitrary discrete message alphabets `P.Msg t`. -/
theorem allreduce_stepBitCode_converse (P : InteractiveAllReduceProtocol N G R)
    [MeasurableSpace R] (μ : MeasureTheory.Measure R) [MeasureTheory.IsProbabilityMeasure μ]
    (hN : 2 ≤ N) (hG : 2 ≤ Fintype.card G)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmeas_err : ∀ v : Fin N, AEMeasurable (fun r => P.errProbAt v r) μ)
    (herr : ∀ v : Fin N, P.errProb μ v ≤ ε)
    (bitCode : (t : Fin P.T) → StepBitCode (P.Msg t))
    (hint_bits : ∀ t : Fin P.T,
      letI : Nonempty G := ⟨1⟩
      MeasureTheory.Integrable
        (fun r => (bitCode t).stepBitsAt (ProbDist.uniform : ProbDist (Fin N → G))
          (fun x => P.runMsg x r t)) μ) :
    letI : Nonempty G := ⟨1⟩
    2 * ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
      2 * (N : ℝ) * clippedFano (Fintype.card G) ε ≤
      ∑ t : Fin P.T, ∫ r,
        (bitCode t).stepBitsAt (ProbDist.uniform : ProbDist (Fin N → G))
          (fun x => P.runMsg x r t) ∂μ := by
  letI : Nonempty G := ⟨1⟩
  let w : Fin N → Fin N := fun v => ⟨(v.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  have hw : ∀ v : Fin N, w v ≠ v := by
    intro v heq
    have hv := congrArg Fin.val heq
    dsimp only [w] at hv
    by_cases hlt : v.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have h1 : v.val + 1 = N := by omega
      rw [h1, Nat.mod_self] at hv; omega
  have hcont := clippedFano_continuousOn (M := Fintype.card G) hG
  have hint_cf : ∀ v : Fin N, MeasureTheory.Integrable
      (fun r => clippedFano (Fintype.card G) (P.errProbAt v r)) μ := by
    intro v
    have hcf_aemeas : AEMeasurable (fun r => clippedFano (Fintype.card G) (P.errProbAt v r)) μ :=
      clippedFano_comp_aemeasurable hG (hmeas_err v) fun r =>
        ⟨P.errProbAt_nonneg v r, P.errProbAt_le_one v r⟩
    refine MeasureTheory.Integrable.of_bound hcf_aemeas.aestronglyMeasurable
      (log2 (Fintype.card G : ℝ)) (Filter.Eventually.of_forall fun r => ?_)
    have hmem : P.errProbAt v r ∈ Set.Icc 0 1 := ⟨P.errProbAt_nonneg v r, P.errProbAt_le_one v r⟩
    have hnn : 0 ≤ clippedFano (Fintype.card G) (P.errProbAt v r) := by
      have h0 := clippedFano_zero (M := Fintype.card G) hG
      have hmono := clippedFano_monotoneOn hG ⟨le_rfl, zero_le_one⟩ hmem (P.errProbAt_nonneg v r)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact clippedFano_le_log2 hG hmem
  have hint_sum : MeasureTheory.Integrable (fun r =>
      ∑ v : Fin N, (clippedFano (Fintype.card G) (P.errProbAt v r) +
        clippedFano (Fintype.card G) (P.errProbAt (w v) r))) μ :=
    integrable_finset_sum' Finset.univ
      (f := fun v r => clippedFano (Fintype.card G) (P.errProbAt v r) +
        clippedFano (Fintype.card G) (P.errProbAt (w v) r))
      fun v _ => (hint_cf v).add (hint_cf (w v))
  have hint_lhs : MeasureTheory.Integrable (fun r =>
      2 * ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
        ∑ v : Fin N, (clippedFano (Fintype.card G) (P.errProbAt v r) +
          clippedFano (Fintype.card G) (P.errProbAt (w v) r))) μ :=
    (MeasureTheory.integrable_const _).sub hint_sum
  have hint_rhs : MeasureTheory.Integrable (fun r =>
      ∑ t : Fin P.T, (bitCode t).stepBitsAt (ProbDist.uniform : ProbDist (Fin N → G))
        (fun x => P.runMsg x r t)) μ :=
    integrable_finset_sum' Finset.univ fun t _ => hint_bits t
  have hpt : ∀ r : R,
      2 * ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
        ∑ v : Fin N, (clippedFano (Fintype.card G) (P.errProbAt v r) +
          clippedFano (Fintype.card G) (P.errProbAt (w v) r)) ≤
      ∑ t : Fin P.T, (bitCode t).stepBitsAt (ProbDist.uniform : ProbDist (Fin N → G))
        (fun x => P.runMsg x r t) := fun r =>
    le_trans (P.allreduce_per_r_converse hN hG w hw r)
      (Finset.sum_le_sum fun t _ => entAt_le_stepBitsAt (bitCode t) _ _)
  have hmono := MeasureTheory.integral_mono hint_lhs hint_rhs hpt
  rw [integral_finset_sum' Finset.univ (fun t _ => hint_bits t)] at hmono
  rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const _) hint_sum] at hmono
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hmono
  rw [integral_finset_sum' Finset.univ
    (f := fun v r => clippedFano (Fintype.card G) (P.errProbAt v r) +
      clippedFano (Fintype.card G) (P.errProbAt (w v) r))
    (fun v _ => (hint_cf v).add (hint_cf (w v)))] at hmono
  have hsum_j : ∑ v : Fin N, (∫ r, (clippedFano (Fintype.card G) (P.errProbAt v r) +
        clippedFano (Fintype.card G) (P.errProbAt (w v) r)) ∂μ) ≤
      2 * (N : ℝ) * clippedFano (Fintype.card G) ε := by
    calc ∑ v : Fin N, (∫ r, (clippedFano (Fintype.card G) (P.errProbAt v r) +
            clippedFano (Fintype.card G) (P.errProbAt (w v) r)) ∂μ)
        = ∑ v : Fin N, ((∫ r, clippedFano (Fintype.card G) (P.errProbAt v r) ∂μ) +
            (∫ r, clippedFano (Fintype.card G) (P.errProbAt (w v) r) ∂μ)) := by
          refine Finset.sum_congr rfl fun v _ =>
            MeasureTheory.integral_add (hint_cf v) (hint_cf (w v))
      _ ≤ ∑ _v : Fin N, (clippedFano (Fintype.card G) ε + clippedFano (Fintype.card G) ε) :=
          Finset.sum_le_sum fun v _ =>
            add_le_add
              (P.integral_clippedFano_errProbAt_le μ hG hε0 hε1 v (hmeas_err v) (herr v))
              (P.integral_clippedFano_errProbAt_le μ hG hε0 hε1 (w v) (hmeas_err (w v)) (herr (w v)))
      _ = 2 * (N : ℝ) * clippedFano (Fintype.card G) ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-- **Theorem 1 (Fixed Per-Step Bit Budgets, eq. (4a), arbitrary probability space `(R, μ)`):**
    If `|Msg t| ≤ 2^{b_t}` for every step `t`, then
    `∑_t b_t ≥ 2(N - 1) log₂|G| - 2N δ̄(ε)`. -/
theorem allreduce_fixed_budget_converse (P : InteractiveAllReduceProtocol N G R)
    [MeasurableSpace R] (μ : MeasureTheory.Measure R) [MeasureTheory.IsProbabilityMeasure μ]
    (hN : 2 ≤ N) (hG : 2 ≤ Fintype.card G)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmeas_err : ∀ v : Fin N, AEMeasurable (fun r => P.errProbAt v r) μ)
    (herr : ∀ v : Fin N, P.errProb μ v ≤ ε)
    (b : Fin P.T → ℕ) (hfin : ∀ t, Fintype (P.Msg t))
    (hb : ∀ t, @Fintype.card (P.Msg t) (hfin t) ≤ 2 ^ (b t)) :
    2 * ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
      2 * (N : ℝ) * clippedFano (Fintype.card G) ε ≤
      ∑ t : Fin P.T, (b t : ℝ) := by
  let bitCode : (t : Fin P.T) → StepBitCode (P.Msg t) :=
    fun t => StepBitCode.fixed (b t) (hfin t) (hb t)
  have h := P.allreduce_stepBitCode_converse μ hN hG hε0 hε1 hmeas_err herr bitCode
    (fun t => by
      simp only [bitCode, StepBitCode.stepBitsAt_fixed]
      exact MeasureTheory.integrable_const _)
  simpa only [bitCode, StepBitCode.stepBitsAt_fixed, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul] using h

/-- **Theorem 1 (Self-Delimiting Prefix-Free / Uniquely Decodable Bit Count, eq. (4b)):**
    For arbitrary probability space `(R, μ)` and arbitrary discrete message alphabets `P.Msg t`,
    if each message `M_t` is encoded by an injective uniquely decodable binary code `code t`, then
    `∑_t E[len(code t (M_t))] ≥ 2(N - 1) log₂|G| - 2N δ̄(ε)`. -/
theorem allreduce_prefix_free_converse (P : InteractiveAllReduceProtocol N G R)
    [MeasurableSpace R] (μ : MeasureTheory.Measure R) [MeasureTheory.IsProbabilityMeasure μ]
    (hN : 2 ≤ N) (hG : 2 ≤ Fintype.card G)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmeas_err : ∀ v : Fin N, AEMeasurable (fun r => P.errProbAt v r) μ)
    (herr : ∀ v : Fin N, P.errProb μ v ≤ ε)
    (code : (t : Fin P.T) → P.Msg t → List Bool)
    (hinj : ∀ t, Function.Injective (code t))
    (hud : ∀ t, InformationTheory.IsUniquelyDecodable (Set.range (code t)))
    (hint_len : ∀ t : Fin P.T, MeasureTheory.Integrable (fun r => P.expectedLenAt t (code t) r) μ) :
    2 * ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
      2 * (N : ℝ) * clippedFano (Fintype.card G) ε ≤
      ∑ t : Fin P.T, ∫ r, P.expectedLenAt t (code t) r ∂μ := by
  let bitCode : (t : Fin P.T) → StepBitCode (P.Msg t) :=
    fun t => StepBitCode.ud (code t) (hinj t) (hud t)
  exact P.allreduce_stepBitCode_converse μ hN hG hε0 hε1 hmeas_err herr bitCode hint_len

end InteractiveAllReduceProtocol

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
