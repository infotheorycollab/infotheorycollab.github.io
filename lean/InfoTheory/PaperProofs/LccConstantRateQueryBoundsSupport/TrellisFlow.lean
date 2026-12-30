import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.IdealPortBarrier
import Mathlib.Tactic

/-!
# Trellis-Flow Packing for Bounded Cut-Width and Bounded-Pathwidth LCC Barrier (Theorem 4 & Corollary 1)

Formalizes Section 4.2 (`thm:trellis`, `cor:pathwidth-lcc`) of
`paper/lcc-constant-rate-query-bounds/main.tex`:
- `LayeredDAG`, `dag_max_flow_min_cut_nat`, `dag_flow_path_decomp_nat`:
  exact max-flow/min-cut and path decomposition on finite layered directed acyclic multigraphs
  with `ℕ`-valued capacities (via residual augmenting paths).
- `trellis_flow_packing` (**Theorem 4**): `w*(M([m], e); c) ≥ 2^(-w) * d_c(M([m], e))` for every
  nonnegative capacity vector `c ∈ ℝ_{≥ 0}^m`.
- `pathwidth_lcc_query_lb` (**Corollary 1**): adaptive bounded-pathwidth query lower bound
  `q = Ω(2^(-w) ln n ln ln n)`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical

/-! ### Finite Layered Directed Acyclic Multigraph: Max-Flow / Min-Cut & Path Decomposition -/

/-- A finite layered directed acyclic multigraph with `L + 1` layers `0, 1, …, L`,
where layer `0` has a single source vertex and layer `L` has a single sink vertex,
and arcs at step `t : Fin L` go from layer `t.castSucc` to layer `t.succ`. -/
structure LayeredDAG (L : ℕ) where
  State : Fin (L + 1) → Type
  instFintypeState : ∀ t, Fintype (State t)
  instDecEqState : ∀ t, DecidableEq (State t)
  src : State 0
  snk : State (Fin.last L)
  src_uniq : ∀ s : State 0, s = src
  snk_uniq : ∀ s : State (Fin.last L), s = snk
  Arc : Fin L → Type
  instFintypeArc : ∀ t, Fintype (Arc t)
  instDecEqArc : ∀ t, DecidableEq (Arc t)
  tail : ∀ t, Arc t → State t.castSucc
  head : ∀ t, Arc t → State t.succ

attribute [instance] LayeredDAG.instFintypeState LayeredDAG.instDecEqState
  LayeredDAG.instFintypeArc LayeredDAG.instDecEqArc

/-- A path from `src` to `snk` in a `LayeredDAG L` is a choice of one arc per layer `t : Fin L`
satisfying head-to-tail continuity. -/
def LayeredDAG.IsPath {L : ℕ} (G : LayeredDAG L) (P : ∀ t : Fin L, G.Arc t) : Prop :=
  ∀ (t : ℕ) (ht : t + 1 < L),
    G.head ⟨t, by omega⟩ (P ⟨t, by omega⟩) = G.tail ⟨t + 1, ht⟩ (P ⟨t + 1, ht⟩)

/-- A nonnegative `ℕ`-flow on `G` respecting capacity `cap`. -/
structure LayeredFlow {L : ℕ} (G : LayeredDAG L) (cap : ∀ t : Fin L, G.Arc t → ℕ) where
  val : ∀ t : Fin L, G.Arc t → ℕ
  le_cap : ∀ t a, val t a ≤ cap t a
  conserve : ∀ (t : ℕ) (ht : t + 1 < L) (s : G.State ⟨t + 1, by omega⟩),
    ∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨t, by omega⟩ => G.head ⟨t, by omega⟩ a = s),
      val ⟨t, by omega⟩ a =
    ∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨t + 1, ht⟩ => G.tail ⟨t + 1, ht⟩ a = s),
      val ⟨t + 1, ht⟩ a

/-- Total flow value leaving layer `0` (for `L ≥ 1`). -/
def LayeredFlow.total {L : ℕ} (hL : 1 ≤ L) {G : LayeredDAG L} {cap : ∀ t, G.Arc t → ℕ}
    (f : LayeredFlow G cap) : ℕ :=
  ∑ a : G.Arc ⟨0, hL⟩, f.val ⟨0, hL⟩ a

/-- A vertex cut `S` on `G` has cut capacity equal to the sum of `cap t a` over arcs leaving `S`. -/
def LayeredDAG.cutCap {L : ℕ} (G : LayeredDAG L) (cap : ∀ t, G.Arc t → ℕ)
    (S : ∀ t : Fin (L + 1), Finset (G.State t)) : ℕ :=
  ∑ t : Fin L, ∑ a ∈ Finset.univ.filter (fun a : G.Arc t =>
    G.tail t a ∈ S t.castSucc ∧ G.head t a ∉ S t.succ), cap t a

/-- Residual adjacency between vertices of `G` under flow `f`. -/
def LayeredFlow.ResStep {L : ℕ} {G : LayeredDAG L} {cap : ∀ t, G.Arc t → ℕ}
    (f : LayeredFlow G cap) (u v : Σ t : Fin (L + 1), G.State t) : Prop :=
  (∃ (t : Fin L) (a : G.Arc t),
    u = ⟨t.castSucc, G.tail t a⟩ ∧ v = ⟨t.succ, G.head t a⟩ ∧ f.val t a < cap t a) ∨
  (∃ (t : Fin L) (a : G.Arc t),
    u = ⟨t.succ, G.head t a⟩ ∧ v = ⟨t.castSucc, G.tail t a⟩ ∧ 0 < f.val t a)

/-- Augmenting a `LayeredFlow` along a simple residual path increases `f.total` by `1`. -/
lemma layeredFlow_augment_of_reachable {L : ℕ} (hL : 1 ≤ L) {G : LayeredDAG L}
    {cap : ∀ t, G.Arc t → ℕ} (f : LayeredFlow G cap)
    (hreach : Relation.ReflTransGen f.ResStep ⟨0, G.src⟩ ⟨Fin.last L, G.snk⟩) :
    ∃ f' : LayeredFlow G cap, f'.total hL = f.total hL + 1 := by
  have hex_list : ∃ p : List (Σ t : Fin (L + 1), G.State t),
      p.IsChain f.ResStep ∧ p.head? = some ⟨0, G.src⟩ ∧ p.getLast? = some ⟨Fin.last L, G.snk⟩ := by
    suffices hgen : ∀ v, Relation.ReflTransGen f.ResStep ⟨0, G.src⟩ v →
        ∃ p : List (Σ t : Fin (L + 1), G.State t),
          p.IsChain f.ResStep ∧ p.head? = some ⟨0, G.src⟩ ∧ p.getLast? = some v from
      hgen ⟨Fin.last L, G.snk⟩ hreach
    intro v hr
    induction hr with
    | refl => exact ⟨[⟨0, G.src⟩], by simp, rfl, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, hch, hhd, hlt⟩ := ih
      refine ⟨p ++ [c], ?_, ?_, ?_⟩
      · rw [List.isChain_append]
        refine ⟨hch, by simp, fun x hx y hy => ?_⟩
        have hxb : x = b := Option.some.inj (hx.symm.trans hlt)
        have hyc : y = c := by simp at hy; exact hy.symm
        rw [hxb, hyc]; exact hbc
      · cases p with
        | nil => simp at hhd
        | cons x xs => simpa using hhd
      · simp
  let P (k : ℕ) : Prop := ∃ p : List (Σ t : Fin (L + 1), G.State t),
    p.length = k ∧ p.IsChain f.ResStep ∧ p.head? = some ⟨0, G.src⟩ ∧ p.getLast? = some ⟨Fin.last L, G.snk⟩
  have hP : ∃ k, P k := by obtain ⟨p, hp⟩ := hex_list; exact ⟨p.length, p, rfl, hp⟩
  obtain ⟨p, hp_len, hp_ch, hp_hd, hp_lt⟩ := Nat.find_spec hP
  have hp_nodup : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have hlt_false : ∀ (i j : Fin p.length), p[i.1] = p[j.1] → i.1 < j.1 → False := by
      intro i j hij hlt_ij
      let p' := p.take (i.1 + 1) ++ p.drop (j.1 + 1)
      have hp'_lt : p'.length < p.length := by
        dsimp [p']; rw [List.length_append, List.length_take, List.length_drop]; omega
      have hp'_ch : p'.IsChain f.ResStep := by
        rw [List.isChain_append]
        refine ⟨hp_ch.take _, hp_ch.drop _, fun x hx y hy => ?_⟩
        have hx_eq : x = p[i.1] := by
          have hget : (p.take (i.1 + 1)).getLast? = some p[i.1] := by
            simp [List.getLast?_eq_getElem?, List.length_take_of_le (show i.1 + 1 ≤ p.length by omega),
              List.getElem?_eq_getElem (show i.1 < (p.take (i.1 + 1)).length by rw [List.length_take]; omega),
              List.getElem_take]
          exact Option.some.inj (hx.symm.trans hget)
        have hj1 : j.1 + 1 < p.length := by
          by_contra hge
          have hdrop : p.drop (j.1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [hdrop] at hy; simp at hy
        have hy_eq : y = p[j.1 + 1] := by
          have hget : (p.drop (j.1 + 1)).head? = some p[j.1 + 1] := by
            simp [List.head?_eq_getElem?,
              List.getElem?_eq_getElem (show 0 < (p.drop (j.1 + 1)).length by rw [List.length_drop]; omega),
              List.getElem_drop]
          exact Option.some.inj (hy.symm.trans hget)
        rw [hx_eq, hij, hy_eq]
        exact List.isChain_iff_getElem.mp hp_ch j.1 hj1
      have hp'_hd : p'.head? = some ⟨0, G.src⟩ := by
        dsimp [p']
        have hne1 : p.take (i.1 + 1) ≠ [] := by
          intro h; have := congrArg List.length h; rw [List.length_take] at this; simp at this
        rw [List.head?_append_of_ne_nil _ hne1]
        cases p with
        | nil => simp at hp_hd
        | cons a as => simpa using hp_hd
      have hp'_lt' : p'.getLast? = some ⟨Fin.last L, G.snk⟩ := by
        dsimp [p']
        by_cases hdrop_nil : p.drop (j.1 + 1) = []
        · rw [hdrop_nil, List.append_nil]
          have hj_last : j.1 = p.length - 1 := by
            have := List.drop_eq_nil_iff.mp hdrop_nil; omega
          have hget : (p.take (i.1 + 1)).getLast? = some p[i.1] := by
            simp [List.getLast?_eq_getElem?, List.length_take_of_le (show i.1 + 1 ≤ p.length by omega),
              List.getElem?_eq_getElem (show i.1 < (p.take (i.1 + 1)).length by rw [List.length_take]; omega),
              List.getElem_take]
          rw [hget, hij]
          have hlast : p.getLast? = some p[j.1] := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
            congr 2; omega
          exact hlast.symm.trans hp_lt
        · rw [List.getLast?_append_of_ne_nil _ hdrop_nil, List.getLast?_drop,
              if_neg (by intro hle; exact hdrop_nil (List.drop_eq_nil_of_le hle))]
          exact hp_lt
      exact Nat.find_min hP (show p'.length < Nat.find hP by omega) ⟨p', rfl, hp'_ch, hp'_hd, hp'_lt'⟩
    intro i j hij
    dsimp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hlt_false i j hij hlt
    · exact hlt_false j i hij.symm hlt
  have hp_len2 : 2 ≤ p.length := by
    by_contra hlt
    have hne : p ≠ [] := by intro h; rw [h] at hp_hd; simp at hp_hd
    have h1 : p.length = 1 := by have := List.length_pos_of_ne_nil hne; omega
    cases p with
    | nil => contradiction
    | cons a as =>
      have has : as = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
      subst has; simp at hp_hd hp_lt
      have heq : (⟨0, G.src⟩ : Σ t : Fin (L + 1), G.State t) = ⟨Fin.last L, G.snk⟩ := hp_hd.symm.trans hp_lt
      have := congrArg (fun x => x.1.1) heq; simp at this; omega
  let m := p.length - 1
  let stepDir (r : Fin m) : Bool :=
    decide (∃ (t : Fin L) (a : G.Arc t),
      p[r.1]'(by omega) = ⟨t.castSucc, G.tail t a⟩ ∧
      p[r.1 + 1]'(by omega) = ⟨t.succ, G.head t a⟩ ∧ f.val t a < cap t a)
  have hstep_arc : ∀ r : Fin m, ∃ (t : Fin L) (a : G.Arc t),
      (stepDir r = true ∧ p[r.1]'(by omega) = ⟨t.castSucc, G.tail t a⟩ ∧
        p[r.1 + 1]'(by omega) = ⟨t.succ, G.head t a⟩ ∧ f.val t a < cap t a) ∨
      (stepDir r = false ∧ p[r.1]'(by omega) = ⟨t.succ, G.head t a⟩ ∧
        p[r.1 + 1]'(by omega) = ⟨t.castSucc, G.tail t a⟩ ∧ 0 < f.val t a) := by
    intro r
    have hch := List.isChain_iff_getElem.mp hp_ch r.1 (by omega)
    by_cases hfwd : ∃ (t : Fin L) (a : G.Arc t),
        p[r.1]'(by omega) = ⟨t.castSucc, G.tail t a⟩ ∧
        p[r.1 + 1]'(by omega) = ⟨t.succ, G.head t a⟩ ∧ f.val t a < cap t a
    · obtain ⟨t, a, h1, h2, h3⟩ := hfwd
      exact ⟨t, a, Or.inl ⟨by simp [stepDir]; exact ⟨t, a, h1, h2, h3⟩, h1, h2, h3⟩⟩
    · rcases hch with h1 | ⟨t, a, h1, h2, h3⟩
      · exact absurd h1 hfwd
      · exact ⟨t, a, Or.inr ⟨by simp [stepDir, hfwd], h1, h2, h3⟩⟩
  choose stepT stepA hstep using hstep_arc
  have htail_heq : ∀ {t₁ t₂ : Fin L} {a₁ : G.Arc t₁} {a₂ : G.Arc t₂},
      t₁ = t₂ → HEq a₁ a₂ →
      (⟨t₁.castSucc, G.tail t₁ a₁⟩ : Σ t, G.State t) = ⟨t₂.castSucc, G.tail t₂ a₂⟩ := by
    rintro t _ a _ rfl h; cases h; rfl
  have hhead_heq : ∀ {t₁ t₂ : Fin L} {a₁ : G.Arc t₁} {a₂ : G.Arc t₂},
      t₁ = t₂ → HEq a₁ a₂ →
      (⟨t₁.succ, G.head t₁ a₁⟩ : Σ t, G.State t) = ⟨t₂.succ, G.head t₂ a₂⟩ := by
    rintro t _ a _ rfl h; cases h; rfl
  have hlt_heq : ∀ {t₁ t₂ : Fin L} {a₁ : G.Arc t₁} {a₂ : G.Arc t₂},
      t₁ = t₂ → HEq a₁ a₂ → f.val t₁ a₁ < cap t₁ a₁ → f.val t₂ a₂ < cap t₂ a₂ := by
    rintro t _ a _ rfl h hlt; cases h; exact hlt
  have hpos_heq : ∀ {t₁ t₂ : Fin L} {a₁ : G.Arc t₁} {a₂ : G.Arc t₂},
      t₁ = t₂ → HEq a₁ a₂ → 0 < f.val t₁ a₁ → 0 < f.val t₂ a₂ := by
    rintro t _ a _ rfl h hpos; cases h; exact hpos
  have hstep_inj : ∀ r₁ r₂ : Fin m, stepT r₁ = stepT r₂ →
      HEq (stepA r₁) (stepA r₂) → r₁ = r₂ := by
    intro r₁ r₂ ht ha
    by_contra hne
    have hnodup := List.nodup_iff_injective_getElem.mp hp_nodup
    rcases hstep r₁ with ⟨_, h1u, h1v, _⟩ | ⟨_, h1u, h1v, _⟩ <;>
    rcases hstep r₂ with ⟨_, h2u, h2v, _⟩ | ⟨_, h2u, h2v, _⟩
    · have hEq : (fun i : Fin p.length => p[i.1]) ⟨r₁.1, by omega⟩ = (fun i : Fin p.length => p[i.1]) ⟨r₂.1, by omega⟩ := by
        dsimp only; rw [h1u, h2u]; exact htail_heq ht ha
      exact hne (Fin.ext (congrArg (Fin.val (n := p.length)) (hnodup hEq)))
    · have hEq1 : (fun i : Fin p.length => p[i.1]) ⟨r₁.1, by omega⟩ = (fun i : Fin p.length => p[i.1]) ⟨r₂.1 + 1, by omega⟩ := by
        dsimp only; rw [h1u, h2v]; exact htail_heq ht ha
      have hEq2 : (fun i : Fin p.length => p[i.1]) ⟨r₁.1 + 1, by omega⟩ = (fun i : Fin p.length => p[i.1]) ⟨r₂.1, by omega⟩ := by
        dsimp only; rw [h1v, h2u]; exact hhead_heq ht ha
      have h1 := congrArg Fin.val (hnodup hEq1)
      have h2 := congrArg Fin.val (hnodup hEq2)
      dsimp at h1 h2; omega
    · have hEq1 : (fun i : Fin p.length => p[i.1]) ⟨r₁.1, by omega⟩ = (fun i : Fin p.length => p[i.1]) ⟨r₂.1 + 1, by omega⟩ := by
        dsimp only; rw [h1u, h2v]; exact hhead_heq ht ha
      have hEq2 : (fun i : Fin p.length => p[i.1]) ⟨r₁.1 + 1, by omega⟩ = (fun i : Fin p.length => p[i.1]) ⟨r₂.1, by omega⟩ := by
        dsimp only; rw [h1v, h2u]; exact htail_heq ht ha
      have h1 := congrArg Fin.val (hnodup hEq1)
      have h2 := congrArg Fin.val (hnodup hEq2)
      dsimp at h1 h2; omega
    · have hEq : (fun i : Fin p.length => p[i.1]) ⟨r₁.1, by omega⟩ = (fun i : Fin p.length => p[i.1]) ⟨r₂.1, by omega⟩ := by
        dsimp only; rw [h1u, h2u]; exact hhead_heq ht ha
      exact hne (Fin.ext (congrArg (Fin.val (n := p.length)) (hnodup hEq)))
  let fval : ∀ t : Fin L, G.Arc t → ℕ := fun t a =>
    if h : ∃ r : Fin m, stepT r = t ∧ HEq (stepA r) a then
      let r := h.choose
      if stepDir r then f.val t a + 1 else f.val t a - 1
    else f.val t a
  have hfval_cap : ∀ t a, fval t a ≤ cap t a := by
    intro t a; dsimp [fval]
    split_ifs with h hdir
    · obtain ⟨ht, ha⟩ := h.choose_spec
      rcases hstep h.choose with ⟨_, _, _, hlt⟩ | ⟨hf, _, _, _⟩
      · have := hlt_heq ht ha hlt; omega
      · rw [hf] at hdir; exact absurd hdir (by decide)
    · exact le_trans (Nat.sub_le _ 1) (f.le_cap t a)
    · exact f.le_cap t a
  have hdiff_int : ∀ (t : Fin L) (a : G.Arc t),
      (fval t a : ℤ) - (f.val t a : ℤ) =
        ∑ r : Fin m, if stepT r = t ∧ HEq (stepA r) a then (if stepDir r then (1 : ℤ) else -1) else 0 := by
    intro t a
    by_cases h : ∃ r : Fin m, stepT r = t ∧ HEq (stepA r) a
    · set r₀ := h.choose
      have hr₀ : stepT r₀ = t ∧ HEq (stepA r₀) a := h.choose_spec
      rw [Finset.sum_eq_single r₀]
      · simp only [fval, dif_pos h, hr₀, and_self, ↓reduceIte]
        split_ifs with hdir
        · push_cast; ring
        · rcases hstep r₀ with ⟨htr, _, _, _⟩ | ⟨_, _, _, hpos⟩
          · exact absurd htr hdir
          · have := hpos_heq hr₀.1 hr₀.2 hpos; omega
      · intro r _ hne; rw [if_neg]; rintro ⟨ht, ha⟩
        exact hne (hstep_inj r r₀ (ht.trans hr₀.1.symm) (ha.trans hr₀.2.symm))
      · intro hm; exact absurd (Finset.mem_univ r₀) hm
    · rw [Finset.sum_eq_zero]
      · simp [fval, dif_neg h]
      · intro r _; rw [if_neg]; intro h'; exact h ⟨r, h'⟩
  have hnet_change : ∀ (v : Σ t : Fin (L + 1), G.State t),
      (∑ t : Fin L, ∑ a : G.Arc t, if (⟨t.castSucc, G.tail t a⟩ : Σ t, G.State t) = v
        then (fval t a : ℤ) - (f.val t a : ℤ) else 0) -
      (∑ t : Fin L, ∑ a : G.Arc t, if (⟨t.succ, G.head t a⟩ : Σ t, G.State t) = v
        then (fval t a : ℤ) - (f.val t a : ℤ) else 0) =
      (if v = ⟨0, G.src⟩ then (1 : ℤ) else 0) - (if v = ⟨Fin.last L, G.snk⟩ then 1 else 0) := by
    intro v; simp_rw [hdiff_int]
    have h1 : (∑ t : Fin L, ∑ a : G.Arc t, if (⟨t.castSucc, G.tail t a⟩ : Σ t, G.State t) = v then
        ∑ r : Fin m, (if stepT r = t ∧ HEq (stepA r) a then (if stepDir r then (1 : ℤ) else -1) else 0) else 0) =
        ∑ r : Fin m, if (⟨(stepT r).castSucc, G.tail (stepT r) (stepA r)⟩ : Σ t, G.State t) = v
          then (if stepDir r then (1 : ℤ) else -1) else 0 := by
      have hpush : ∀ t a,
          (if (⟨t.castSucc, G.tail t a⟩ : Σ t, G.State t) = v then
            ∑ r : Fin m, (if stepT r = t ∧ HEq (stepA r) a then (if stepDir r then (1 : ℤ) else -1) else 0) else 0) =
          ∑ r : Fin m, if stepT r = t ∧ HEq (stepA r) a ∧ (⟨t.castSucc, G.tail t a⟩ : Σ t, G.State t) = v
            then (if stepDir r then (1 : ℤ) else -1) else 0 := by
        intro t a; by_cases hv : (⟨t.castSucc, G.tail t a⟩ : Σ t, G.State t) = v <;> simp [hv]
      simp_rw [hpush]
      conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single (stepT r)]
      · rw [Finset.sum_eq_single (stepA r)]
        · simp
        · intro a _ hne; simp [heq_iff_eq, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro t _ hne; refine Finset.sum_eq_zero fun a _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ t : Fin L, ∑ a : G.Arc t, if (⟨t.succ, G.head t a⟩ : Σ t, G.State t) = v then
        ∑ r : Fin m, (if stepT r = t ∧ HEq (stepA r) a then (if stepDir r then (1 : ℤ) else -1) else 0) else 0) =
        ∑ r : Fin m, if (⟨(stepT r).succ, G.head (stepT r) (stepA r)⟩ : Σ t, G.State t) = v
          then (if stepDir r then (1 : ℤ) else -1) else 0 := by
      have hpush : ∀ t a,
          (if (⟨t.succ, G.head t a⟩ : Σ t, G.State t) = v then
            ∑ r : Fin m, (if stepT r = t ∧ HEq (stepA r) a then (if stepDir r then (1 : ℤ) else -1) else 0) else 0) =
          ∑ r : Fin m, if stepT r = t ∧ HEq (stepA r) a ∧ (⟨t.succ, G.head t a⟩ : Σ t, G.State t) = v
            then (if stepDir r then (1 : ℤ) else -1) else 0 := by
        intro t a; by_cases hv : (⟨t.succ, G.head t a⟩ : Σ t, G.State t) = v <;> simp [hv]
      simp_rw [hpush]
      conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single (stepT r)]
      · rw [Finset.sum_eq_single (stepA r)]
        · simp
        · intro a _ hne; simp [heq_iff_eq, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro t _ hne; refine Finset.sum_eq_zero fun a _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, ← Finset.sum_sub_distrib]
    have hstep_tel : ∀ r : Fin m,
        (if (⟨(stepT r).castSucc, G.tail (stepT r) (stepA r)⟩ : Σ t, G.State t) = v
          then (if stepDir r then (1 : ℤ) else -1) else 0) -
        (if (⟨(stepT r).succ, G.head (stepT r) (stepA r)⟩ : Σ t, G.State t) = v
          then (if stepDir r then (1 : ℤ) else -1) else 0) =
        (if p[r.1]'(by omega) = v then (1 : ℤ) else 0) -
        (if p[r.1 + 1]'(by omega) = v then 1 else 0) := by
      intro r
      rcases hstep r with ⟨htr, hu, hv, _⟩ | ⟨hf, hu, hv, _⟩
      · rw [htr, hu, hv]; simp
      · rw [hf, ← hu, ← hv]
        by_cases h1' : p[r.1]'(by omega) = v <;> by_cases h2' : p[r.1 + 1]'(by omega) = v <;> simp [h1', h2']
    simp_rw [hstep_tel]
    have htel : ∑ r : Fin m, ((if p[r.1]'(by omega) = v then (1 : ℤ) else 0) -
        (if p[r.1 + 1]'(by omega) = v then 1 else 0)) =
        (if p[0]'(by omega) = v then (1 : ℤ) else 0) - (if p[m]'(by omega) = v then 1 else 0) := by
      let g : ℕ → ℤ := fun i => if h : i < p.length then (if p[i] = v then 1 else 0) else 0
      have hcongr : ∑ r : Fin m, ((if p[r.1]'(by omega) = v then (1 : ℤ) else 0) -
          (if p[r.1 + 1]'(by omega) = v then 1 else 0)) =
          ∑ r ∈ Finset.range m, (g r - g (r + 1)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ => by simp [g, show r.1 < p.length by omega, show r.1 + 1 < p.length by omega]
      rw [hcongr, Finset.sum_range_sub' g m]
      simp [g, show 0 < p.length by omega, show m < p.length by omega]
    rw [htel]
    have hp0 : p[0]'(by omega) = ⟨0, G.src⟩ := by
      have := p.head?_eq_getElem?
      rw [hp_hd, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    have hpm : p[m]'(by omega) = ⟨Fin.last L, G.snk⟩ := by
      have := p.getLast?_eq_getElem?
      rw [hp_lt, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    rw [hp0, hpm]
    by_cases h1' : v = ⟨0, G.src⟩ <;> by_cases h2' : v = ⟨Fin.last L, G.snk⟩ <;> simp [h1', h2', eq_comm]
  have hfval_cons : ∀ (k : ℕ) (hk : k + 1 < L) (s : G.State ⟨k + 1, by omega⟩),
      ∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k, by omega⟩ => G.head ⟨k, by omega⟩ a = s),
        fval ⟨k, by omega⟩ a =
      ∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k + 1, hk⟩ => G.tail ⟨k + 1, hk⟩ a = s),
        fval ⟨k + 1, hk⟩ a := by
    intro k hk s
    have hnet := hnet_change ⟨⟨k + 1, by omega⟩, s⟩
    have hne0 : (⟨⟨k + 1, by omega⟩, s⟩ : Σ t : Fin (L + 1), G.State t) ≠ ⟨0, G.src⟩ := by
      intro h; have := congrArg (fun x => x.1.1) h; simp at this
    have hneL : (⟨⟨k + 1, by omega⟩, s⟩ : Σ t : Fin (L + 1), G.State t) ≠ ⟨Fin.last L, G.snk⟩ := by
      intro h; have := congrArg (fun x => x.1.1) h; simp at this; omega
    rw [if_neg hne0, if_neg hneL, sub_self] at hnet
    have hout : (∑ t : Fin L, ∑ a : G.Arc t,
        if (⟨t.castSucc, G.tail t a⟩ : Σ t, G.State t) = ⟨⟨k + 1, by omega⟩, s⟩
        then (fval t a : ℤ) - (f.val t a : ℤ) else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k + 1, hk⟩ => G.tail ⟨k + 1, hk⟩ a = s),
          ((fval ⟨k + 1, hk⟩ a : ℤ) - (f.val ⟨k + 1, hk⟩ a : ℤ)) := by
      rw [Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin L)]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hiff : ((⟨(⟨k + 1, hk⟩ : Fin L).castSucc, G.tail ⟨k + 1, hk⟩ a⟩ : Σ t, G.State t) = ⟨⟨k + 1, by omega⟩, s⟩) ↔
            G.tail ⟨k + 1, hk⟩ a = s := by simp
        by_cases h : G.tail ⟨k + 1, hk⟩ a = s
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
      · intro t _ hne; refine Finset.sum_eq_zero fun a _ => ?_
        rw [if_neg]; intro h; have := congrArg (fun x => x.1.1) h; simp at this
        exact hne (Fin.ext this)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hin : (∑ t : Fin L, ∑ a : G.Arc t,
        if (⟨t.succ, G.head t a⟩ : Σ t, G.State t) = ⟨⟨k + 1, by omega⟩, s⟩
        then (fval t a : ℤ) - (f.val t a : ℤ) else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k, by omega⟩ => G.head ⟨k, by omega⟩ a = s),
          ((fval ⟨k, by omega⟩ a : ℤ) - (f.val ⟨k, by omega⟩ a : ℤ)) := by
      rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin L)]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hiff : ((⟨(⟨k, by omega⟩ : Fin L).succ, G.head ⟨k, by omega⟩ a⟩ : Σ t, G.State t) = ⟨⟨k + 1, by omega⟩, s⟩) ↔
            G.head ⟨k, by omega⟩ a = s := by simp
        by_cases h : G.head ⟨k, by omega⟩ a = s
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
      · intro t _ hne; refine Finset.sum_eq_zero fun a _ => ?_
        rw [if_neg]; intro h; have := congrArg (fun x => x.1.1) h; simp at this
        exact hne (Fin.ext (by omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hout, hin, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hnet
    have hcons_f : (∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k, by omega⟩ => G.head ⟨k, by omega⟩ a = s),
          (f.val ⟨k, by omega⟩ a : ℤ)) =
        (∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k + 1, hk⟩ => G.tail ⟨k + 1, hk⟩ a = s),
          (f.val ⟨k + 1, hk⟩ a : ℤ)) := by exact_mod_cast f.conserve k hk s
    have hcons_f' : (∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k, by omega⟩ => G.head ⟨k, by omega⟩ a = s),
          (fval ⟨k, by omega⟩ a : ℤ)) =
        (∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k + 1, hk⟩ => G.tail ⟨k + 1, hk⟩ a = s),
          (fval ⟨k + 1, hk⟩ a : ℤ)) := by linarith
    exact_mod_cast hcons_f'
  refine ⟨⟨fval, hfval_cap, hfval_cons⟩, ?_⟩
  have hnet0 := hnet_change ⟨0, G.src⟩
  have hneL : (⟨0, G.src⟩ : Σ t : Fin (L + 1), G.State t) ≠ ⟨Fin.last L, G.snk⟩ := by
    intro h; have := congrArg (fun x => x.1.1) h; simp at this; omega
  rw [if_pos rfl, if_neg hneL, sub_zero] at hnet0
  have hin0 : (∑ t : Fin L, ∑ a : G.Arc t,
      if (⟨t.succ, G.head t a⟩ : Σ t, G.State t) = ⟨0, G.src⟩
      then (fval t a : ℤ) - (f.val t a : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]; intro h; have := congrArg (fun x => x.1.1) h; simp at this
  have hout0 : (∑ t : Fin L, ∑ a : G.Arc t,
      if (⟨t.castSucc, G.tail t a⟩ : Σ t, G.State t) = ⟨0, G.src⟩
      then (fval t a : ℤ) - (f.val t a : ℤ) else 0) =
      ∑ a : G.Arc ⟨0, hL⟩, ((fval ⟨0, hL⟩ a : ℤ) - (f.val ⟨0, hL⟩ a : ℤ)) := by
    rw [Finset.sum_eq_single (⟨0, hL⟩ : Fin L)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [if_pos]; exact Sigma.ext rfl (heq_of_eq (G.src_uniq _))
    · intro t _ hne; refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg]; intro h; have := congrArg (fun x => x.1.1) h; simp at this
      exact hne (Fin.ext this)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hin0, sub_zero, hout0, Finset.sum_sub_distrib] at hnet0
  have htot_int : ((∑ a : G.Arc ⟨0, hL⟩, fval ⟨0, hL⟩ a : ℕ) : ℤ) =
      ((∑ a : G.Arc ⟨0, hL⟩, f.val ⟨0, hL⟩ a : ℕ) : ℤ) + 1 := by push_cast; linarith
  exact_mod_cast htot_int

/-- **Max-Flow / Min-Cut Theorem for `LayeredDAG` with `ℕ` capacities:** -/
theorem dag_max_flow_min_cut_nat {L : ℕ} (hL : 1 ≤ L) (G : LayeredDAG L)
    (cap : ∀ t : Fin L, G.Arc t → ℕ) :
    ∃ (f : LayeredFlow G cap) (S : ∀ t : Fin (L + 1), Finset (G.State t)),
      G.src ∈ S 0 ∧ G.snk ∉ S (Fin.last L) ∧ f.total hL = G.cutCap cap S := by
  let maxVal := ∑ a : G.Arc ⟨0, hL⟩, cap ⟨0, hL⟩ a
  let achievable := (Finset.range (maxVal + 1)).filter (fun v => ∃ f : LayeredFlow G cap, f.total hL = v)
  have hach_ne : achievable.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, fun _ _ _ => by simp⟩, by simp [LayeredFlow.total]⟩⟩
  obtain ⟨vstar, hvstar_mem, hvstar_max⟩ := achievable.exists_max_image id hach_ne
  obtain ⟨f, hf_tot⟩ := (Finset.mem_filter.mp hvstar_mem).2
  let S : ∀ t : Fin (L + 1), Finset (G.State t) := fun t =>
    Finset.univ.filter (fun s => Relation.ReflTransGen f.ResStep ⟨0, G.src⟩ ⟨t, s⟩)
  have hsrc : G.src ∈ S 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hsnk : G.snk ∉ S (Fin.last L) := by
    intro hmem
    obtain ⟨f', hf'⟩ := layeredFlow_augment_of_reachable hL f (Finset.mem_filter.mp hmem).2
    have hle_max : f'.total hL ≤ maxVal := Finset.sum_le_sum fun a _ => f'.le_cap ⟨0, hL⟩ a
    have hge := hvstar_max (f'.total hL)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_max), f', rfl⟩)
    dsimp at hge; omega
  have hsat : ∀ (t : Fin L) (a : G.Arc t), G.tail t a ∈ S t.castSucc → G.head t a ∉ S t.succ →
      f.val t a = cap t a := by
    intro t a ht hh
    apply le_antisymm (f.le_cap t a)
    by_contra hlt; push Not at hlt
    apply hh; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Relation.ReflTransGen.tail (Finset.mem_filter.mp ht).2 (Or.inl ⟨t, a, rfl, rfl, hlt⟩)⟩
  have hzero : ∀ (t : Fin L) (a : G.Arc t), G.tail t a ∉ S t.castSucc → G.head t a ∈ S t.succ →
      f.val t a = 0 := by
    intro t a ht hh
    by_contra hne0
    apply ht; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Relation.ReflTransGen.tail (Finset.mem_filter.mp hh).2 (Or.inr ⟨t, a, rfl, rfl, Nat.pos_of_ne_zero hne0⟩)⟩
  -- Define outF t = ∑_{tail ∈ S} f.val t a and inF t = ∑_{head ∈ S} f.val t a
  let outF (t : Fin L) : ℤ :=
    ∑ a ∈ Finset.univ.filter (fun a : G.Arc t => G.tail t a ∈ S t.castSucc), (f.val t a : ℤ)
  let inF (t : Fin L) : ℤ :=
    ∑ a ∈ Finset.univ.filter (fun a : G.Arc t => G.head t a ∈ S t.succ), (f.val t a : ℤ)
  have hdiff_t : ∀ t : Fin L, outF t - inF t =
      ∑ a ∈ Finset.univ.filter (fun a : G.Arc t => G.tail t a ∈ S t.castSucc ∧ G.head t a ∉ S t.succ),
        (cap t a : ℤ) := by
    intro t
    dsimp [outF, inF]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ht : G.tail t a ∈ S t.castSucc <;> by_cases hh : G.head t a ∈ S t.succ
    · simp [ht, hh]
    · simp only [ht, hh, not_false_eq_true, and_self, ↓reduceIte, sub_zero]
      exact_mod_cast hsat t a ht hh
    · simp only [ht, hh, false_and, ↓reduceIte, zero_sub, neg_eq_zero]
      exact_mod_cast hzero t a ht hh
    · simp [ht, hh]
  have hcons_layer : ∀ (k : ℕ) (hk : k + 1 < L), inF ⟨k, by omega⟩ = outF ⟨k + 1, hk⟩ := by
    intro k hk
    have h1 : inF ⟨k, by omega⟩ =
        ∑ s ∈ S ⟨k + 1, by omega⟩, ∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k, by omega⟩ => G.head ⟨k, by omega⟩ a = s),
          (f.val ⟨k, by omega⟩ a : ℤ) := by
      dsimp [inF]
      rw [← Finset.sum_fiberwise_of_maps_to (g := G.head ⟨k, by omega⟩)
        (fun a ha => (Finset.mem_filter.mp ha).2)]
      refine Finset.sum_congr rfl fun s hs => ?_
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hs, h⟩⟩
    have h2 : outF ⟨k + 1, hk⟩ =
        ∑ s ∈ S ⟨k + 1, by omega⟩, ∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k + 1, hk⟩ => G.tail ⟨k + 1, hk⟩ a = s),
          (f.val ⟨k + 1, hk⟩ a : ℤ) := by
      dsimp [outF]
      rw [← Finset.sum_fiberwise_of_maps_to (g := G.tail ⟨k + 1, hk⟩)
        (fun a ha => (Finset.mem_filter.mp ha).2)]
      refine Finset.sum_congr rfl fun s hs => ?_
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hs, h⟩⟩
    rw [h1, h2]
    refine Finset.sum_congr rfl fun s _ => by exact_mod_cast f.conserve k hk s
  have hout0 : outF ⟨0, hL⟩ = (f.total hL : ℤ) := by
    change (∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨0, hL⟩ =>
        G.tail ⟨0, hL⟩ a ∈ S (⟨0, hL⟩ : Fin L).castSucc), (f.val ⟨0, hL⟩ a : ℤ)) =
      ((∑ a : G.Arc ⟨0, hL⟩, f.val ⟨0, hL⟩ a : ℕ) : ℤ)
    rw [Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_pos (by change G.tail ⟨0, hL⟩ a ∈ S 0; rw [G.src_uniq (G.tail ⟨0, hL⟩ a)]; exact hsrc)]
  have hinL : inF ⟨L - 1, by omega⟩ = 0 := by
    dsimp [inF]
    refine Finset.sum_eq_zero fun a ha => ?_
    exfalso
    have hlast : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp; omega)
    have hnot : ∀ (t : Fin (L + 1)), t = Fin.last L → ∀ s : G.State t, s ∉ S t := by
      rintro _ rfl s hs; rw [G.snk_uniq s] at hs; exact hsnk hs
    exact hnot _ hlast _ (Finset.mem_filter.mp ha).2
  -- Telescope ∑ t : Fin L, (outF t - inF t) = outF 0 - inF (L - 1)
  have htel : ∑ t : Fin L, (outF t - inF t) = outF ⟨0, hL⟩ - inF ⟨L - 1, by omega⟩ := by
    let g : ℕ → ℤ := fun k => if hk : k < L then outF ⟨k, hk⟩ else inF ⟨L - 1, by omega⟩
    have hsum_eq : ∑ t : Fin L, (outF t - inF t) = ∑ k ∈ Finset.range L, (g k - g (k + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => g k - g (k + 1)) L]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp [g]; simp only [t.2, ↓reduceIte, ↓reduceDIte]
      by_cases ht1 : t.1 + 1 < L
      · rw [dif_pos ht1, hcons_layer t.1 ht1]
      · rw [dif_neg ht1]
        have hteq : t = ⟨L - 1, by omega⟩ := Fin.ext (by show t.1 = L - 1; have := t.2; omega)
        rw [hteq]
    rw [hsum_eq, Finset.sum_range_sub' g L]
    simp [g, show 0 < L by omega, lt_irrefl L]
  have hcut_int : (f.total hL : ℤ) = (G.cutCap cap S : ℤ) := by
    rw [← sub_zero (f.total hL : ℤ), ← hout0, ← hinL, ← htel]
    simp_rw [hdiff_t]
    unfold LayeredDAG.cutCap
    push_cast; rfl
  exact ⟨f, S, hsrc, hsnk, by exact_mod_cast hcut_int⟩

/-- **Path decomposition of any `ℕ`-flow on a `LayeredDAG`:**
Every `LayeredFlow f` decomposes into nonnegative `ℕ`-weights `y` on `src → snk` paths `P`
with `∑_P y P = f.total` and `∀ t a, ∑_{P : P t = a} y P ≤ f.val t a`. -/
theorem dag_flow_path_decomp_nat {L : ℕ} (hL : 1 ≤ L) (G : LayeredDAG L)
    {cap : ∀ t : Fin L, G.Arc t → ℕ} :
    ∀ (v : ℕ) (f : LayeredFlow G cap), f.total hL = v →
      ∃ y : (∀ t : Fin L, G.Arc t) → ℕ,
        (∀ P, 0 < y P → G.IsPath P) ∧
        (∑ P : (∀ t : Fin L, G.Arc t), y P = v) ∧
        (∀ (t : Fin L) (a : G.Arc t),
          ∑ P ∈ Finset.univ.filter (fun P : (∀ t : Fin L, G.Arc t) => P t = a), y P ≤ f.val t a) := by
  intro v
  induction v with
  | zero =>
    intro f _
    exact ⟨fun _ => 0, fun _ h => absurd h (lt_irrefl _), by simp, fun _ _ => by simp⟩
  | succ v ih =>
    intro f htot
    -- Greedily build a positive-flow path P from layer 0 to layer L - 1
    have hstep0 : ∃ a : G.Arc ⟨0, hL⟩, 0 < f.val ⟨0, hL⟩ a := by
      by_contra h0; push Not at h0
      have : f.total hL = 0 := Finset.sum_eq_zero fun a _ => Nat.eq_zero_of_le_zero (h0 a)
      omega
    have hstep_next : ∀ (k : ℕ) (hk : k + 1 < L) (a : G.Arc ⟨k, by omega⟩),
        0 < f.val ⟨k, by omega⟩ a →
        ∃ a' : G.Arc ⟨k + 1, hk⟩, G.head ⟨k, by omega⟩ a = G.tail ⟨k + 1, hk⟩ a' ∧ 0 < f.val ⟨k + 1, hk⟩ a' := by
      intro k hk a hpos
      set s := G.head ⟨k, by omega⟩ a
      have hcons := f.conserve k hk s
      have hsum_pos : 0 < ∑ a' ∈ Finset.univ.filter (fun a' : G.Arc ⟨k + 1, hk⟩ => G.tail ⟨k + 1, hk⟩ a' = s),
          f.val ⟨k + 1, hk⟩ a' := by
        rw [← hcons]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩))
      by_contra h0; push Not at h0
      have hzero : ∑ a' ∈ Finset.univ.filter (fun a' : G.Arc ⟨k + 1, hk⟩ => G.tail ⟨k + 1, hk⟩ a' = s),
          f.val ⟨k + 1, hk⟩ a' = 0 :=
        Finset.sum_eq_zero fun a' ha' => Nat.eq_zero_of_le_zero (h0 a' (Finset.mem_filter.mp ha').2.symm)
      omega
    -- Build the full path P₀ by induction on prefix length
    have hbuild : ∀ (r : ℕ) (hr : r < L),
        ∃ P : (∀ t : Fin (r + 1), G.Arc ⟨t.1, by omega⟩),
          (∀ t, 0 < f.val ⟨t.1, by omega⟩ (P t)) ∧
          (∀ (k : ℕ) (hk : k + 1 < r + 1),
            G.head ⟨k, by omega⟩ (P ⟨k, by omega⟩) = G.tail ⟨k + 1, by omega⟩ (P ⟨k + 1, hk⟩)) := by
      intro r
      induction r with
      | zero =>
        intro hr
        obtain ⟨a0, ha0⟩ := hstep0
        refine ⟨fun t => (Fin.ext (show (0 : ℕ) = t.1 by omega) : (⟨0, hL⟩ : Fin L) = ⟨t.1, by omega⟩) ▸ a0,
          fun t => by
            have ht0 : t.1 = 0 := by omega
            cases t with | mk tv ht => subst ht0; exact ha0,
          fun k hk => by omega⟩
      | succ r ihr =>
        intro hr
        obtain ⟨Pprev, hpos_prev, hpath_prev⟩ := ihr (by omega)
        obtain ⟨anext, hconn, hpos_next⟩ := hstep_next r hr (Pprev ⟨r, by omega⟩) (hpos_prev ⟨r, by omega⟩)
        let Pnew : ∀ t : Fin (r + 2), G.Arc ⟨t.1, by omega⟩ := fun t =>
          if ht : t.1 < r + 1 then Pprev ⟨t.1, ht⟩
          else (Fin.ext (show r + 1 = t.1 by omega) : (⟨r + 1, hr⟩ : Fin L) = ⟨t.1, by omega⟩) ▸ anext
        refine ⟨Pnew, fun t => ?_, fun k hk => ?_⟩
        · dsimp [Pnew]; split_ifs with ht
          · exact hpos_prev ⟨t.1, ht⟩
          · have hteq : t.1 = r + 1 := by omega
            cases t with | mk tv htv => subst hteq; exact hpos_next
        · dsimp [Pnew]
          by_cases hk1 : k + 1 < r + 1
          · rw [dif_pos (by omega), dif_pos hk1]
            exact hpath_prev k hk1
          · have hkr : k = r := by omega
            subst hkr
            rw [dif_pos (by omega), dif_neg (by omega)]
            exact hconn
    obtain ⟨Pfull, hPfull_pos, hPfull_path⟩ := hbuild (L - 1) (by omega)
    let P₀ : ∀ t : Fin L, G.Arc t := fun t => Pfull ⟨t.1, by omega⟩
    have hP₀_pos : ∀ t : Fin L, 0 < f.val t (P₀ t) := fun t => hPfull_pos ⟨t.1, by omega⟩
    have hP₀_path : G.IsPath P₀ := fun k hk => hPfull_path k (by omega)
    -- Subtract 1 along P₀ to obtain f' with f'.total = v
    let f' : LayeredFlow G cap :=
      { val := fun t a => if a = P₀ t then f.val t a - 1 else f.val t a
        le_cap := fun t a => by split_ifs; exact le_trans (Nat.sub_le _ 1) (f.le_cap t a); exact f.le_cap t a
        conserve := fun k hk s => by
          have hk0 : k < L := Nat.lt_of_succ_lt hk
          have hcons := f.conserve k hk s
          have h1 : ∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k, hk0⟩ => G.head ⟨k, hk0⟩ a = s),
              (if a = P₀ ⟨k, hk0⟩ then f.val ⟨k, hk0⟩ a - 1 else f.val ⟨k, hk0⟩ a) +
              (if G.head ⟨k, hk0⟩ (P₀ ⟨k, hk0⟩) = s then 1 else 0) =
              ∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k, hk0⟩ => G.head ⟨k, hk0⟩ a = s),
                f.val ⟨k, hk0⟩ a := by
            by_cases hs : G.head ⟨k, hk0⟩ (P₀ ⟨k, hk0⟩) = s
            · rw [if_pos hs]
              have hmem : P₀ ⟨k, hk0⟩ ∈ Finset.univ.filter (fun a : G.Arc ⟨k, hk0⟩ => G.head ⟨k, hk0⟩ a = s) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
              rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
              have hrest : ∑ a ∈ (Finset.univ.filter (fun a : G.Arc ⟨k, hk0⟩ => G.head ⟨k, hk0⟩ a = s)).erase (P₀ ⟨k, hk0⟩),
                  (if a = P₀ ⟨k, hk0⟩ then f.val ⟨k, hk0⟩ a - 1 else f.val ⟨k, hk0⟩ a) =
                  ∑ a ∈ (Finset.univ.filter (fun a : G.Arc ⟨k, hk0⟩ => G.head ⟨k, hk0⟩ a = s)).erase (P₀ ⟨k, hk0⟩),
                    f.val ⟨k, hk0⟩ a :=
                Finset.sum_congr rfl fun a ha => by rw [if_neg (Finset.ne_of_mem_erase ha)]
              rw [hrest, if_pos rfl]
              have := hP₀_pos ⟨k, hk0⟩; omega
            · rw [if_neg hs, add_zero]
              refine Finset.sum_congr rfl fun a ha => ?_
              have hne : a ≠ P₀ ⟨k, hk0⟩ := fun heq => hs (heq ▸ (Finset.mem_filter.mp ha).2)
              rw [if_neg hne]
          have h2 : ∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k + 1, hk⟩ => G.tail ⟨k + 1, hk⟩ a = s),
              (if a = P₀ ⟨k + 1, hk⟩ then f.val ⟨k + 1, hk⟩ a - 1 else f.val ⟨k + 1, hk⟩ a) +
              (if G.tail ⟨k + 1, hk⟩ (P₀ ⟨k + 1, hk⟩) = s then 1 else 0) =
              ∑ a ∈ Finset.univ.filter (fun a : G.Arc ⟨k + 1, hk⟩ => G.tail ⟨k + 1, hk⟩ a = s),
                f.val ⟨k + 1, hk⟩ a := by
            by_cases hs : G.tail ⟨k + 1, hk⟩ (P₀ ⟨k + 1, hk⟩) = s
            · rw [if_pos hs]
              have hmem : P₀ ⟨k + 1, hk⟩ ∈ Finset.univ.filter (fun a : G.Arc ⟨k + 1, hk⟩ => G.tail ⟨k + 1, hk⟩ a = s) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
              rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
              have hrest : ∑ a ∈ (Finset.univ.filter (fun a : G.Arc ⟨k + 1, hk⟩ => G.tail ⟨k + 1, hk⟩ a = s)).erase (P₀ ⟨k + 1, hk⟩),
                  (if a = P₀ ⟨k + 1, hk⟩ then f.val ⟨k + 1, hk⟩ a - 1 else f.val ⟨k + 1, hk⟩ a) =
                  ∑ a ∈ (Finset.univ.filter (fun a : G.Arc ⟨k + 1, hk⟩ => G.tail ⟨k + 1, hk⟩ a = s)).erase (P₀ ⟨k + 1, hk⟩),
                    f.val ⟨k + 1, hk⟩ a :=
                Finset.sum_congr rfl fun a ha => by rw [if_neg (Finset.ne_of_mem_erase ha)]
              rw [hrest, if_pos rfl]
              have := hP₀_pos ⟨k + 1, hk⟩; omega
            · rw [if_neg hs, add_zero]
              refine Finset.sum_congr rfl fun a ha => ?_
              have hne : a ≠ P₀ ⟨k + 1, hk⟩ := fun heq => hs (heq ▸ (Finset.mem_filter.mp ha).2)
              rw [if_neg hne]
          rw [hP₀_path k hk] at h1
          omega }
    have hf'_tot : f'.total hL = v := by
      unfold LayeredFlow.total at htot ⊢
      have hadd : (∑ a : G.Arc ⟨0, hL⟩, f'.val ⟨0, hL⟩ a) + 1 = ∑ a : G.Arc ⟨0, hL⟩, f.val ⟨0, hL⟩ a := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (P₀ ⟨0, hL⟩)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (P₀ ⟨0, hL⟩))]
        have hrest : ∑ a ∈ Finset.univ.erase (P₀ ⟨0, hL⟩), f'.val ⟨0, hL⟩ a =
            ∑ a ∈ Finset.univ.erase (P₀ ⟨0, hL⟩), f.val ⟨0, hL⟩ a :=
          Finset.sum_congr rfl fun a ha => by dsimp [f']; rw [if_neg (Finset.ne_of_mem_erase ha)]
        rw [hrest]; dsimp [f']; rw [if_pos rfl]
        have := hP₀_pos ⟨0, hL⟩; omega
      omega
    obtain ⟨y', hy'_path, hy'_sum, hy'_load⟩ := ih f' hf'_tot
    refine ⟨fun P => y' P + if P = P₀ then 1 else 0, ?_, ?_, ?_⟩
    · intro P hpos
      dsimp only at hpos
      by_cases hP : P = P₀
      · exact hP ▸ hP₀_path
      · rw [if_neg hP, add_zero] at hpos; exact hy'_path P hpos
    · rw [Finset.sum_add_distrib, hy'_sum]
      simp
    · intro t a
      rw [Finset.sum_add_distrib]
      have h1 := hy'_load t a
      dsimp [f'] at h1
      by_cases ha : a = P₀ t
      · have h2 : ∑ P ∈ Finset.univ.filter (fun P : (∀ t : Fin L, G.Arc t) => P t = a),
            (if P = P₀ then 1 else 0) = 1 := by
          simp [ha]
        rw [if_pos ha] at h1
        have := hP₀_pos t
        rw [h2]; subst ha; omega
      · have h2 : ∑ P ∈ Finset.univ.filter (fun P : (∀ t : Fin L, G.Arc t) => P t = a),
            (if P = P₀ then 1 else 0) = 0 := by
          simp [Ne.symm ha]
        rw [if_neg ha] at h1; rw [h2]; omega

/-- Any `src → snk` path in a `LayeredDAG` crosses every `s-t` cut `S`. -/
private lemma LayeredDAG.exists_crossing_of_path {L : ℕ} (G : LayeredDAG L)
    (S : ∀ t : Fin (L + 1), Finset (G.State t))
    (hsrc : G.src ∈ S 0) (hsnk : G.snk ∉ S (Fin.last L))
    (P : ∀ t : Fin L, G.Arc t) (hP : G.IsPath P) :
    ∃ t₀ : Fin L, G.tail t₀ (P t₀) ∈ S t₀.castSucc ∧ G.head t₀ (P t₀) ∉ S t₀.succ := by
  by_contra hno; push Not at hno
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · have hsnk0 : G.snk ∉ S 0 := hsnk
    rw [G.src_uniq G.snk] at hsnk0
    exact hsnk0 hsrc
  · have hhead_mem : ∀ (k : ℕ) (hk : k < L),
        G.head ⟨k, hk⟩ (P ⟨k, hk⟩) ∈ S (⟨k, hk⟩ : Fin L).succ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have ht0 : G.tail ⟨0, hk⟩ (P ⟨0, hk⟩) ∈ S (⟨0, hk⟩ : Fin L).castSucc := by
          change G.tail ⟨0, hk⟩ (P ⟨0, hk⟩) ∈ S 0
          rw [G.src_uniq (G.tail ⟨0, hk⟩ (P ⟨0, hk⟩))]
          exact hsrc
        exact hno ⟨0, hk⟩ ht0
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.lt_of_succ_lt hk)
        have hcont := hP k hk
        have ht : G.tail ⟨k + 1, hk⟩ (P ⟨k + 1, hk⟩) ∈ S (⟨k + 1, hk⟩ : Fin L).castSucc := by
          rw [← hcont]; exact hprev
        exact hno ⟨k + 1, hk⟩ ht
    have hlast := hhead_mem (L - 1) (Nat.sub_lt hLpos Nat.one_pos)
    have hidx : (⟨L - 1, Nat.sub_lt hLpos Nat.one_pos⟩ : Fin L).succ = Fin.last L :=
      Fin.ext (by simp; omega)
    have hnot : ∀ (t : Fin (L + 1)), t = Fin.last L → ∀ s : G.State t, s ∉ S t := by
      rintro _ rfl s hs; rw [G.snk_uniq s] at hs; exact hsnk hs
    exact hnot _ hidx _ hlast

private local instance instFiniteDualZMod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Finite (Module.Dual (ZMod 2) V) :=
  Finite.of_injective (fun f : Module.Dual (ZMod 2) V => (f : V → ZMod 2)) DFunLike.coe_injective

private noncomputable local instance instFintypeDualZMod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Fintype (Module.Dual (ZMod 2) V) :=
  Fintype.ofFinite _

/-! ### Theorem 4: Dual-Trellis Max-Flow Packing for Bounded Cut-Width -/

/-- Prefix span `U_t = span(v₀, …, v_{t-1})` for an ordering `v : Fin L → (Fin k → ZMod 2)`. -/
def prefixSpan {L k : ℕ} (v : Fin L → (Fin k → ZMod 2)) (t : Fin (L + 1)) :
    Submodule (ZMod 2) (Fin k → ZMod 2) :=
  Submodule.span (ZMod 2) (v '' {j : Fin L | j.1 < t.1})

/-- Suffix span `V_t = span(v_t, …, v_{L-1})`. -/
def suffixSpan {L k : ℕ} (v : Fin L → (Fin k → ZMod 2)) (t : Fin (L + 1)) :
    Submodule (ZMod 2) (Fin k → ZMod 2) :=
  Submodule.span (ZMod 2) (v '' {j : Fin L | t.1 ≤ j.1})

/-- Cut-width of an ordering `v : Fin L → (Fin k → ZMod 2)` is at most `w` if
`dim(U_t ∩ V_t) ≤ w` for every cut `t : Fin (L + 1)`. -/
def HasCutWidthLe {L k : ℕ} (v : Fin L → (Fin k → ZMod 2)) (w : ℕ) : Prop :=
  ∀ t : Fin (L + 1), Module.finrank (ZMod 2) (prefixSpan v t ⊓ suffixSpan v t : Submodule (ZMod 2) _) ≤ w

set_option maxHeartbeats 800000 in
/-- **Theorem 4 (Trellis-Flow Packing for Bounded Cut-Width, eq. (16)):**
Let `g : Fin m → (Fin k → ZMod 2)` span a nonzero target `e : Fin k → ZMod 2`.
Suppose there is an ordering `v : Fin (m + 1) → (Fin k → ZMod 2)` consisting of the `m`
unmarked columns `g` (via an embedding `pos : Fin m ↪ Fin (m + 1)`) together with the marked
copy `v r* = e` (where `r* ∉ range pos`), of cut-width at most `w`.
Then for every nonnegative capacity vector `c : Fin m → ℝ`:
`2^(-w) * d_c(M([m], e)) ≤ w*(M([m], e); c)`. -/
theorem trellis_flow_packing {m k w : ℕ} (g : Fin m → (Fin k → ZMod 2))
    (e : Fin k → ZMod 2) (he_ne : e ≠ 0)
    (hspan : ∃ S : Finset (Fin m), ∑ j ∈ S, g j = e)
    (v : Fin (m + 1) → (Fin k → ZMod 2))
    (rStar : Fin (m + 1)) (hrStar : v rStar = e)
    (pos : Fin m ↪ Fin (m + 1))
    (hpos_ne : ∀ j : Fin m, pos j ≠ rStar)
    (hpos_eq : ∀ j : Fin m, v (pos j) = g j)
    (hcw : HasCutWidthLe v w)
    (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j) :
    ((2 : ℝ) ^ w)⁻¹ * minRecoveryCost g e c ≤ wStar g e c := by
  -- Helper: every t : Fin (m + 1) is either rStar or pos j for a unique j : Fin m
  have hcover : ∀ t : Fin (m + 1), t = rStar ∨ ∃ j : Fin m, pos j = t := by
    intro t
    by_cases ht : t = rStar
    · exact Or.inl ht
    · right
      have hcard : (Finset.univ.image pos).card = m := by
        rw [Finset.card_image_of_injective Finset.univ pos.injective, Finset.card_univ, Fintype.card_fin]
      have hsub : Finset.univ.image pos ⊆ Finset.univ.erase rStar := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hpos_ne j, Finset.mem_univ _⟩
      have heq : Finset.univ.image pos = Finset.univ.erase rStar :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
      have hmem : t ∈ Finset.univ.image pos := by rw [heq]; exact Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
  -- Define boundary subspaces B_t = U_t ∩ V_t and local subspaces L_t = U_{t+1} ∩ V_t
  let B (t : Fin (m + 2)) : Submodule (ZMod 2) (Fin k → ZMod 2) := prefixSpan v t ⊓ suffixSpan v t
  let Lsub (t : Fin (m + 1)) : Submodule (ZMod 2) (Fin k → ZMod 2) :=
    prefixSpan v t.succ ⊓ suffixSpan v t.castSucc
  have hB0 : B 0 = ⊥ := by
    dsimp [B, prefixSpan]; simp
  have hBL : B (Fin.last (m + 1)) = ⊥ := by
    dsimp [B]
    have hempty : {j : Fin (m + 1) | (Fin.last (m + 1)).1 ≤ j.1} = ∅ := by
      ext j; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact j.2
    have hzero : suffixSpan v (Fin.last (m + 1)) = ⊥ := by
      unfold suffixSpan; rw [hempty, Set.image_empty, Submodule.span_empty]
    rw [hzero, inf_bot_eq]
  have hv_mem_L : ∀ t : Fin (m + 1), v t ∈ Lsub t := fun t =>
    ⟨Submodule.subset_span ⟨t, by simp, rfl⟩, Submodule.subset_span ⟨t, by simp, rfl⟩⟩
  have hB_le_L_left : ∀ t : Fin (m + 1), B t.castSucc ≤ Lsub t := fun t =>
    inf_le_inf_right _ (Submodule.span_mono (Set.image_mono fun j hj => Nat.lt_succ_of_lt hj))
  have hB_le_L_right : ∀ t : Fin (m + 1), B t.succ ≤ Lsub t := fun t =>
    inf_le_inf_left _ (Submodule.span_mono (Set.image_mono fun j hj => Nat.le_of_succ_le hj))
  -- dim L_t ≤ dim B_t + 1 ≤ w + 1
  have hdim_L : ∀ t : Fin (m + 1), Module.finrank (ZMod 2) (Lsub t) ≤ w + 1 := by
    intro t
    -- U_{t+1} = U_t + span{v t}, so finrank(L_t / B_t) ≤ 1
    have hsup : prefixSpan v t.succ = prefixSpan v t.castSucc ⊔ Submodule.span (ZMod 2) {v t} := by
      unfold prefixSpan
      rw [← Submodule.span_union]
      congr 1; ext x; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hlt : j.1 < t.1
        · left; exact ⟨j, hlt, rfl⟩
        · right; have heq : j = t := Fin.ext (by simp at hj; omega); rw [heq]
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, by simp only [Fin.val_succ, Fin.val_castSucc] at hj ⊢; omega, rfl⟩
        · exact ⟨t, by simp, rfl⟩
    -- Map Lsub t →ₗ (Fin k → ZMod 2) ⧸ prefixSpan v t.castSucc has kernel B t.castSucc and range ≤ span{mkQ (v t)}
    let qmap : Lsub t →ₗ[ZMod 2] ((Fin k → ZMod 2) ⧸ prefixSpan v t.castSucc) :=
      (Submodule.mkQ (prefixSpan v t.castSucc)).comp (Lsub t).subtype
    have hker : LinearMap.ker qmap = (B t.castSucc).comap (Lsub t).subtype := by
      ext ⟨x, hx⟩
      simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, qmap, B, Submodule.mem_inf]
      exact ⟨fun h => ⟨h, hx.2⟩, fun h => h.1⟩
    have hker_rk : Module.finrank (ZMod 2) (LinearMap.ker qmap) = Module.finrank (ZMod 2) (B t.castSucc) := by
      rw [hker]
      exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (hB_le_L_left t))
    have hrange_le : LinearMap.range qmap ≤ Submodule.span (ZMod 2) {Submodule.mkQ (prefixSpan v t.castSucc) (v t)} := by
      rintro y ⟨⟨x, hx⟩, rfl⟩
      have hxU : x ∈ prefixSpan v t.castSucc ⊔ Submodule.span (ZMod 2) {v t} := hsup ▸ hx.1
      rw [Submodule.mem_sup] at hxU
      obtain ⟨u, hu, z, hz, rfl⟩ := hxU
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨a, rfl⟩ := hz
      change Submodule.mkQ (prefixSpan v t.castSucc) (u + a • v t) ∈ _
      rw [map_add, map_smul]
      have hu0 : (prefixSpan v t.castSucc).mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
      rw [hu0, zero_add]
      exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _))
    have hrange_rk : Module.finrank (ZMod 2) (LinearMap.range qmap) ≤ 1 := by
      calc Module.finrank (ZMod 2) (LinearMap.range qmap)
          ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {Submodule.mkQ (prefixSpan v t.castSucc) (v t)}) :=
              Submodule.finrank_mono hrange_le
        _ ≤ 1 := le_trans (finrank_span_le_card _) (by rw [Set.toFinset_singleton, Finset.card_singleton])
    have hrn := LinearMap.finrank_range_add_finrank_ker qmap
    rw [hker_rk] at hrn
    have hcw_t : Module.finrank (ZMod 2) (B t.castSucc) ≤ w := hcw t.castSucc
    omega
  -- Construct the dual-trellis LayeredDAG (m + 1)
  let ArcType (t : Fin (m + 1)) : Type :=
    if t = rStar then {ψ : Module.Dual (ZMod 2) (Lsub t) // ψ ⟨v t, hv_mem_L t⟩ = 1}
    else Module.Dual (ZMod 2) (Lsub t)
  let arcDual (t : Fin (m + 1)) (a : ArcType t) : Module.Dual (ZMod 2) (Lsub t) :=
    if h : t = rStar then (cast (by dsimp [ArcType]; rw [if_pos h]) a : {ψ : Module.Dual (ZMod 2) (Lsub t) // ψ ⟨v t, hv_mem_L t⟩ = 1}).1
    else cast (by dsimp [ArcType]; rw [if_neg h]) a
  let restrictL (t : Fin (m + 1)) (ψ : Module.Dual (ZMod 2) (Lsub t)) : Module.Dual (ZMod 2) (B t.castSucc) :=
    ψ.comp (Submodule.inclusion (hB_le_L_left t))
  let restrictR (t : Fin (m + 1)) (ψ : Module.Dual (ZMod 2) (Lsub t)) : Module.Dual (ZMod 2) (B t.succ) :=
    ψ.comp (Submodule.inclusion (hB_le_L_right t))
  let G : LayeredDAG (m + 1) :=
    { State := fun t => Module.Dual (ZMod 2) (B t)
      instFintypeState := fun _ => Fintype.ofFinite _
      instDecEqState := fun _ => inferInstance
      src := 0
      snk := 0
      src_uniq := fun s => by
        ext ⟨x, hx⟩
        have hx0 : x = 0 := (Submodule.mem_bot (ZMod 2)).mp (hB0 ▸ hx)
        subst hx0; exact map_zero s
      snk_uniq := fun s => by
        ext ⟨x, hx⟩
        have hx0 : x = 0 := (Submodule.mem_bot (ZMod 2)).mp (hBL ▸ hx)
        subst hx0; exact map_zero s
      Arc := ArcType
      instFintypeArc := fun t => by dsimp [ArcType]; split_ifs <;> exact Fintype.ofFinite _
      instDecEqArc := fun t => by dsimp [ArcType]; split_ifs <;> infer_instance
      tail := fun t a => restrictL t (arcDual t a)
      head := fun t a => restrictR t (arcDual t a) }
  letI : ∀ t, Fintype (G.Arc t) := G.instFintypeArc
  letI : ∀ t, DecidableEq (G.Arc t) := G.instDecEqArc
  letI : ∀ t, Fintype (G.State t) := G.instFintypeState
  letI : ∀ t, DecidableEq (G.State t) := G.instDecEqState
  -- Path–functional gluing: every path P in G glues to a global functional f ∈ (prefixSpan v (last))^*
  -- with f(v t) = (arcDual t (P t)) (v t) for all t, and f(e) = 1!
  have hpath_blocker : ∀ P : (∀ t : Fin (m + 1), G.Arc t), G.IsPath P →
      let B_P : Finset (Fin m) := Finset.univ.filter (fun j => arcDual (pos j) (P (pos j)) ⟨v (pos j), hv_mem_L _⟩ = 1)
      e ∉ Submodule.span (ZMod 2) (g '' ((Finset.univ \ B_P : Finset (Fin m)) : Set (Fin m))) := by
    intro P hP B_P
    -- Inductively glue f_k : Module.Dual (ZMod 2) (prefixSpan v ⟨k, _⟩) agreeing with arcDual t (P t) on Lsub t for t < k
    have hglue : ∀ (r : ℕ) (hr : r ≤ m + 1),
        ∃ f : Module.Dual (ZMod 2) (prefixSpan v ⟨r, by omega⟩),
          (∀ (t : Fin (m + 1)) (ht : t.1 < r),
            f ⟨v t, Submodule.subset_span ⟨t, ht, rfl⟩⟩ = arcDual t (P t) ⟨v t, hv_mem_L t⟩) ∧
          (∀ (hr' : 1 ≤ r) (x : Fin k → ZMod 2) (hx : x ∈ B ⟨r, by omega⟩),
            f ⟨x, hx.1⟩ = arcDual ⟨r - 1, by omega⟩ (P ⟨r - 1, by omega⟩)
              ⟨x, (hB_le_L_right ⟨r - 1, by omega⟩) (by convert hx using 2; ext; simp; omega)⟩) := by
      intro r
      induction r with
      | zero =>
        intro _
        exact ⟨0, fun t ht => absurd ht (Nat.not_lt_zero _), fun hr' => absurd hr' (by omega)⟩
      | succ r ihr =>
        intro hr
        obtain ⟨f_prev, hf_val, hf_bdry⟩ := ihr (by omega)
        let t0 : Fin (m + 1) := ⟨r, by omega⟩
        let ψ := arcDual t0 (P t0)
        -- f_prev on U_r and ψ on L_r agree on U_r ∩ L_r = B_r!
        have hagree : ∀ (x : Fin k → ZMod 2) (hxU : x ∈ prefixSpan v t0.castSucc) (hxL : x ∈ Lsub t0),
            f_prev ⟨x, hxU⟩ = ψ ⟨x, hxL⟩ := by
          intro x hxU hxL
          have hxB : x ∈ B t0.castSucc := ⟨hxU, hxL.2⟩
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · have hx0 : x = 0 := (Submodule.mem_bot (ZMod 2)).mp (hB0 ▸ hxB)
            subst hx0; exact (map_zero f_prev).trans (map_zero ψ).symm
          · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
            have hb := hf_bdry hrpos x hxB
            have hcont := hP r' (by omega)
            have hEq := LinearMap.ext_iff.mp hcont ⟨x, hxB⟩
            simpa [G, restrictL, restrictR, t0, ψ, Submodule.inclusion_apply] using hb.trans hEq
        -- Glue f_prev and ψ on U_{r+1} = U_r + L_r (since v t0 ∈ L_r ⊆ U_{r+1})
        have hsum_eq : prefixSpan v t0.succ = prefixSpan v t0.castSucc ⊔ Lsub t0 := by
          apply le_antisymm
          · unfold prefixSpan; rw [Submodule.span_le]
            rintro x ⟨j, hj, rfl⟩
            by_cases hlt : j.1 < r
            · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, hlt, rfl⟩)
            · have hj' : j.1 < r + 1 := hj
              have hjeq : j = t0 := Fin.ext (by dsimp [t0]; omega)
              rw [hjeq]; exact Submodule.mem_sup_right (hv_mem_L t0)
          · exact sup_le (Submodule.span_mono (Set.image_mono fun j hj => Nat.lt_succ_of_lt hj)) inf_le_left
        -- Define f_next on U_{r+1} by picking a decomposition u + z ∈ U_r + L_r
        have hdecomp : ∀ x : prefixSpan v t0.succ,
            ∃ u : prefixSpan v t0.castSucc, ∃ z : Lsub t0, u.1 + z.1 = x.1 := fun x => by
          have hx' : x.1 ∈ prefixSpan v t0.castSucc ⊔ Lsub t0 := hsum_eq ▸ x.2
          rw [Submodule.mem_sup] at hx'
          obtain ⟨u, hu, z, hz, heq⟩ := hx'
          exact ⟨⟨u, hu⟩, ⟨z, hz⟩, heq⟩
        have hwelldef : ∀ (u1 u2 : prefixSpan v t0.castSucc) (z1 z2 : Lsub t0),
            u1.1 + z1.1 = u2.1 + z2.1 → f_prev u1 + ψ z1 = f_prev u2 + ψ z2 := by
          intro u1 u2 z1 z2 heq
          have hdiff : u1.1 + u2.1 = z1.1 + z2.1 := by
            have h1 := congrArg (· + u2.1 + z1.1) heq
            have hL : u1.1 + z1.1 + u2.1 + z1.1 = u1.1 + u2.1 := by
              have hzz : z1.1 + z1.1 = 0 := by funext i; exact InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self _
              calc u1.1 + z1.1 + u2.1 + z1.1 = u1.1 + u2.1 + (z1.1 + z1.1) := by abel
                _ = u1.1 + u2.1 := by rw [hzz, add_zero]
            have hR : u2.1 + z2.1 + u2.1 + z1.1 = z1.1 + z2.1 := by
              have huu : u2.1 + u2.1 = 0 := by funext i; exact InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self _
              calc u2.1 + z2.1 + u2.1 + z1.1 = z1.1 + z2.1 + (u2.1 + u2.1) := by abel
                _ = z1.1 + z2.1 := by rw [huu, add_zero]
            rw [hL, hR] at h1; exact h1
          have hmemU : u1.1 + u2.1 ∈ prefixSpan v t0.castSucc := (prefixSpan v t0.castSucc).add_mem u1.2 u2.2
          have hmemL : u1.1 + u2.1 ∈ Lsub t0 := hdiff ▸ (Lsub t0).add_mem z1.2 z2.2
          have hag := hagree (u1.1 + u2.1) hmemU hmemL
          have hL' : f_prev ⟨u1.1 + u2.1, hmemU⟩ = f_prev u1 + f_prev u2 := map_add f_prev u1 u2
          have hR' : ψ ⟨u1.1 + u2.1, hmemL⟩ = ψ z1 + ψ z2 := by
            have : (⟨u1.1 + u2.1, hmemL⟩ : Lsub t0) = z1 + z2 := Subtype.ext hdiff
            rw [this, map_add]
          rw [hL', hR'] at hag
          -- Over ZMod 2, a + b = c + d ↔ a + c = b + d
          revert hag; generalize f_prev u1 = a; generalize f_prev u2 = b; generalize ψ z1 = c; generalize ψ z2 = d; decide +revert
        let f_next : Module.Dual (ZMod 2) (prefixSpan v t0.succ) :=
          { toFun := fun x => f_prev (hdecomp x).choose + ψ (hdecomp x).choose_spec.choose
            map_add' := fun x y => by
              set u1 := (hdecomp x).choose; set z1 := (hdecomp x).choose_spec.choose
              set u2 := (hdecomp y).choose; set z2 := (hdecomp y).choose_spec.choose
              set u3 := (hdecomp (x + y)).choose; set z3 := (hdecomp (x + y)).choose_spec.choose
              have h1 := (hdecomp x).choose_spec.choose_spec
              have h2 := (hdecomp y).choose_spec.choose_spec
              have h3 := (hdecomp (x + y)).choose_spec.choose_spec
              have heq : u3.1 + z3.1 = (u1 + u2).1 + (z1 + z2).1 := by
                change u3.1 + z3.1 = (u1.1 + u2.1) + (z1.1 + z2.1)
                rw [h3]; change x.1 + y.1 = _; rw [← h1, ← h2]; abel
              have hw := hwelldef u3 (u1 + u2) z3 (z1 + z2) heq
              rw [hw, map_add, map_add]; ring
            map_smul' := fun a x => by
              rcases zmod2_zero_or_one a with rfl | rfl
              · simp only [zero_smul, RingHom.id_apply]
                have h0 := hwelldef (hdecomp 0).choose 0 (hdecomp 0).choose_spec.choose 0
                  (by simpa using (hdecomp 0).choose_spec.choose_spec)
                simpa using h0
              · simp }
        have hf_on_U : ∀ u : prefixSpan v t0.castSucc,
            f_next ⟨u.1, Submodule.span_mono (Set.image_mono fun j hj => Nat.lt_succ_of_lt hj) u.2⟩ = f_prev u := by
          intro u
          let xU : prefixSpan v t0.succ := ⟨u.1, Submodule.span_mono (Set.image_mono fun j hj => Nat.lt_succ_of_lt hj) u.2⟩
          have := hwelldef (hdecomp xU).choose u (hdecomp xU).choose_spec.choose 0
            (by simpa [xU] using (hdecomp xU).choose_spec.choose_spec)
          simpa [f_next, xU] using this
        have hf_on_L : ∀ z : Lsub t0, f_next ⟨z.1, z.2.1⟩ = ψ z := by
          intro z
          let xL : prefixSpan v t0.succ := ⟨z.1, z.2.1⟩
          have := hwelldef (hdecomp xL).choose 0 (hdecomp xL).choose_spec.choose z
            (by simpa [xL] using (hdecomp xL).choose_spec.choose_spec)
          simpa [f_next, xL] using this
        refine ⟨f_next, ?_, ?_⟩
        · intro t ht
          by_cases hlt : t.1 < r
          · rw [← hf_val t hlt]
            exact hf_on_U ⟨v t, Submodule.subset_span ⟨t, hlt, rfl⟩⟩
          · have hteq : t = t0 := Fin.ext (by dsimp [t0]; omega)
            subst hteq
            exact hf_on_L ⟨v t0, hv_mem_L t0⟩
        · intro _ x hx
          exact hf_on_L ⟨x, hB_le_L_right t0 hx⟩
    -- Evaluate at r = m + 1: f ∈ (prefixSpan v (last))^* has f(v t) = arcDual t (P t) (v t) for all t!
    obtain ⟨f, hf_val, _⟩ := hglue (m + 1) le_rfl
    have hfe : f ⟨e, hrStar ▸ Submodule.subset_span ⟨rStar, rStar.2, rfl⟩⟩ = 1 := by
      have := hf_val rStar rStar.2
      have h1 : arcDual rStar (P rStar) ⟨v rStar, hv_mem_L rStar⟩ = 1 := by
        dsimp [arcDual]; rw [dif_pos rfl]
        exact (cast (show ArcType rStar = {ψ : Module.Dual (ZMod 2) (Lsub rStar) // ψ ⟨v rStar, hv_mem_L rStar⟩ = 1} by
          dsimp [ArcType]; rw [if_pos rfl]) (P rStar)).2
      have he_mem : e ∈ prefixSpan v ⟨m + 1, by omega⟩ := hrStar ▸ Submodule.subset_span ⟨rStar, rStar.2, rfl⟩
      have h2 : (⟨e, he_mem⟩ : prefixSpan v ⟨m + 1, by omega⟩) =
          ⟨v rStar, Submodule.subset_span ⟨rStar, rStar.2, rfl⟩⟩ := Subtype.ext hrStar.symm
      rw [h2, this, h1]
    -- Extend f to all of Fin k → ZMod 2 via LinearMap.exists_extend
    obtain ⟨F, hF⟩ := LinearMap.exists_extend f
    intro hmem
    rw [show e ∈ _ ↔ InColumnSpan g e (Finset.univ \ B_P) from Iff.rfl,
        inColumnSpan_iff_exists_recovery] at hmem
    obtain ⟨R, hRsub, hRrec⟩ := hmem
    have hFe1 : F e = 1 := by
      have := LinearMap.ext_iff.mp hF ⟨e, hrStar ▸ Submodule.subset_span ⟨rStar, rStar.2, rfl⟩⟩
      exact this.trans hfe
    have hFR0 : F e = 0 := by
      rw [← hRrec, map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_notB : j ∉ B_P := (Finset.mem_sdiff.mp (hRsub hj)).2
      have hj_ne1 : arcDual (pos j) (P (pos j)) ⟨v (pos j), hv_mem_L _⟩ ≠ 1 := by
        intro h1; exact hj_notB (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
      have hj_0 : arcDual (pos j) (P (pos j)) ⟨v (pos j), hv_mem_L _⟩ = 0 := by
        revert hj_ne1; generalize arcDual (pos j) (P (pos j)) ⟨v (pos j), hv_mem_L _⟩ = a; decide +revert
      have hFg := LinearMap.ext_iff.mp hF ⟨v (pos j), Submodule.subset_span ⟨pos j, (pos j).2, rfl⟩⟩
      rw [← hpos_eq j]
      exact hFg.trans ((hf_val (pos j) (pos j).2).trans hj_0)
    rw [hFe1] at hFR0; exact one_ne_zero hFR0
  -- Conversely, every functional f : (Fin k → ZMod 2) →ₗ ZMod 2 with f e = 1 induces a valid path in G!
  have hfunc_path : ∀ (F : Module.Dual (ZMod 2) (Fin k → ZMod 2)), F e = 1 →
      ∃ P : (∀ t : Fin (m + 1), G.Arc t), G.IsPath P ∧
        ∀ t : Fin (m + 1), arcDual t (P t) ⟨v t, hv_mem_L t⟩ = F (v t) := by
    intro F hFe
    let P : ∀ t : Fin (m + 1), G.Arc t := fun t =>
      if h : t = rStar then
        cast (by dsimp [G, ArcType]; rw [if_pos h])
          (⟨F.comp (Lsub t).subtype, by simp [h, hrStar, hFe]⟩ :
            {ψ : Module.Dual (ZMod 2) (Lsub t) // ψ ⟨v t, hv_mem_L t⟩ = 1})
      else cast (by dsimp [G, ArcType]; rw [if_neg h]) (F.comp (Lsub t).subtype)
    have hP_dual : ∀ t : Fin (m + 1), arcDual t (P t) = F.comp (Lsub t).subtype := by
      intro t; dsimp [arcDual, P]
      split_ifs with h <;> simp [h]
    refine ⟨P, ?_, fun t => by rw [hP_dual t]; rfl⟩
    intro k hk
    dsimp [G, restrictL, restrictR]
    rw [hP_dual, hP_dual]
    ext ⟨x, hx⟩; rfl
  -- Count label-1 arcs at each unmarked layer pos j: at most 2^w!
  have hcount_label1 : ∀ j : Fin m,
      (Finset.univ.filter (fun a : G.Arc (pos j) =>
        arcDual (pos j) a ⟨v (pos j), hv_mem_L _⟩ = 1)).card ≤ 2 ^ w := by
    intro j
    have hne : pos j ≠ rStar := hpos_ne j
    by_cases hgj : g j = 0
    · have h0 : Finset.univ.filter (fun a : G.Arc (pos j) =>
          arcDual (pos j) a ⟨v (pos j), hv_mem_L _⟩ = 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a _
        have hzero : (⟨v (pos j), hv_mem_L _⟩ : Lsub (pos j)) = 0 :=
          Subtype.ext (by change v (pos j) = 0; rw [hpos_eq j, hgj])
        rw [hzero, map_zero]; decide
      rw [h0, Finset.card_empty]; exact Nat.zero_le _
    · -- Nonzero vector g j ∈ Lsub (pos j): evaluation at g j is a surjective linear map on Dual(Lsub)
      -- so exactly half of Dual(Lsub) evaluates to 1, giving 2^(dim Lsub - 1) ≤ 2^w!
      let ev : Module.Dual (ZMod 2) (Lsub (pos j)) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun ψ => ψ ⟨v (pos j), hv_mem_L _⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hne_v : v (pos j) ≠ 0 := by rwa [hpos_eq j]
      obtain ⟨r₀, hr₀⟩ : ∃ r : Fin k, v (pos j) r ≠ 0 := by
        by_contra hall; push Not at hall; exact hne_v (funext hall)
      let ψ₀ : Module.Dual (ZMod 2) (Lsub (pos j)) := (LinearMap.proj r₀).comp (Lsub (pos j)).subtype
      have hψ₀1 : ev ψ₀ = 1 := zmod2_eq_one_of_ne_zero hr₀
      -- Pairing ψ ↔ ψ + ψ₀ shows |{ev = 1}| = |{ev = 0}| = |Dual(Lsub)| / 2
      have hbij_card : 2 * (Finset.univ.filter (fun ψ : Module.Dual (ZMod 2) (Lsub (pos j)) => ev ψ = 1)).card =
          Fintype.card (Module.Dual (ZMod 2) (Lsub (pos j))) := by
        set A := Finset.univ.filter (fun ψ : Module.Dual (ZMod 2) (Lsub (pos j)) => ev ψ = 1)
        set B' := Finset.univ.filter (fun ψ : Module.Dual (ZMod 2) (Lsub (pos j)) => ¬ ev ψ = 1)
        have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun ψ : Module.Dual (ZMod 2) (Lsub (pos j)) => ev ψ = 1)
        have hAB : A.card = B'.card := by
          refine Finset.card_nbij' (· + ψ₀) (· + ψ₀) ?_ ?_ ?_ ?_
          · intro ψ hψ; rw [Finset.mem_coe, Finset.mem_filter] at hψ ⊢
            refine ⟨Finset.mem_univ _, ?_⟩; rw [map_add, hψ.2, hψ₀1]; decide
          · intro ψ hψ; rw [Finset.mem_coe, Finset.mem_filter] at hψ ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have h0 : ev ψ = 0 := by
              rcases zmod2_zero_or_one (ev ψ) with h | h
              · exact h
              · exact absurd h hψ.2
            rw [map_add, h0, hψ₀1, zero_add]
          · intro ψ _; ext x; simp [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self]
          · intro ψ _; ext x; simp [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self]
        have htot : A.card + B'.card = Fintype.card (Module.Dual (ZMod 2) (Lsub (pos j))) :=
          hsplit.trans Finset.card_univ
        omega
      have hcard_dual : Fintype.card (Module.Dual (ZMod 2) (Lsub (pos j))) =
          2 ^ Module.finrank (ZMod 2) (Lsub (pos j)) := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), Subspace.dual_finrank_eq, ZMod.card 2]
      have hcard_arc : (Finset.univ.filter (fun a : G.Arc (pos j) =>
            arcDual (pos j) a ⟨v (pos j), hv_mem_L _⟩ = 1)).card =
          (Finset.univ.filter (fun ψ : Module.Dual (ZMod 2) (Lsub (pos j)) => ev ψ = 1)).card := by
        let eA : G.Arc (pos j) ≃ Module.Dual (ZMod 2) (Lsub (pos j)) :=
          Equiv.cast (by simp [G, ArcType, hne])
        refine Finset.card_bij (fun a _ => eA a) ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_filter] at ha ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [ev, eA, arcDual, dif_neg hne] using ha.2
        · intro a1 _ a2 _ h; exact eA.injective h
        · intro ψ hψ
          refine ⟨eA.symm ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eA.apply_symm_apply ψ⟩
          have h2 := (Finset.mem_filter.mp hψ).2
          dsimp [arcDual]; rw [dif_neg hne]
          have hcast : cast (show ArcType (pos j) = Module.Dual (ZMod 2) (Lsub (pos j)) by
              dsimp [ArcType]; rw [if_neg hne]) (eA.symm ψ) = ψ := by
            dsimp [eA, Equiv.cast]; rw [cast_cast]; rfl
          rw [hcast]; exact h2
      rw [hcard_arc]
      have hdim := hdim_L (pos j)
      have hpow : 2 ^ Module.finrank (ZMod 2) (Lsub (pos j)) ≤ 2 * 2 ^ w := by
        calc 2 ^ Module.finrank (ZMod 2) (Lsub (pos j))
            ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by norm_num) hdim
          _ = 2 * 2 ^ w := by rw [pow_succ']
      omega
  -- Now prove the scaled ℕ-capacity version for any N ≥ 1, then take N → ∞!
  suffices hscaled : ∀ (N : ℕ), 1 ≤ N →
      ((2 : ℝ) ^ w)⁻¹ * (minRecoveryCost g e c - (m : ℝ) / (N : ℝ)) ≤ wStar g e c by
    by_contra hlt; push Not at hlt
    set δ := ((2 : ℝ) ^ w)⁻¹ * minRecoveryCost g e c - wStar g e c
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (((m : ℝ) + 1) / (δ * (2 : ℝ) ^ w)))
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      exact_mod_cast this.le
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hsc := hscaled N hN1
    have hsmall : ((2 : ℝ) ^ w)⁻¹ * ((m : ℝ) / (N : ℝ)) < δ := by
      have h1 : ((m : ℝ) + 1) / (δ * (2 : ℝ) ^ w) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      have h2 := (div_lt_iff₀ (mul_pos hδ (by positivity : (0 : ℝ) < (2 : ℝ) ^ w))).mp h1
      have h3 : (m : ℝ) / (N : ℝ) < δ * (2 : ℝ) ^ w := by
        rw [div_lt_iff₀ hN_pos]; linarith
      rw [inv_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ w)]
      exact h3
    dsimp [δ] at hsmall; linarith
  intro N hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let cN : Fin m → ℕ := fun j => Nat.floor ((N : ℝ) * c j)
  let M_inf : ℕ := 1 + 2 ^ w * ∑ j : Fin m, cN j
  let cap : ∀ t : Fin (m + 1), G.Arc t → ℕ := fun t a =>
    if h : ∃ j : Fin m, pos j = t then
      if arcDual t a ⟨v t, hv_mem_L t⟩ = 1 then cN h.choose else M_inf
    else M_inf
  -- Apply dag_max_flow_min_cut_nat on G with cap
  obtain ⟨f, S, hsrc, hsnk, hflow_eq⟩ := dag_max_flow_min_cut_nat (Nat.succ_pos m) G cap
  -- Show cutCap cap S < M_inf (by exhibiting the cut of all unmarked label-1 arcs? Wait:
  -- actually we just need: if some arc in cut S has cap = M_inf, then cutCap ≥ M_inf > 2^w ∑ cN,
  -- Wait: if cutCap ≥ M_inf, then f.total ≥ M_inf ≥ ∑ cN ≥ d_{cN} ALREADY!
  -- EVEN BETTER!! Look at that:
  -- Case 1: cutCap cap S ≥ M_inf: then f.total ≥ 1 + 2^w * ∑ cN ≥ ∑ cN ≥ d_{cN} (since any recovery S ⊆ univ has cost ≤ ∑ cN)!
  -- Case 2: cutCap cap S < M_inf: then EVERY arc crossing S has cap < M_inf, hence is an unmarked label-1 arc!
  -- Let R = {j : Fin m | some arc at pos j crosses S}. Every functional F with F e = 1 induces a path crossing S,
  -- so F cannot vanish on R! Thus e ∈ span(G_R), so R contains a recovery of e, giving cutCap cap S ≥ ∑_{j ∈ R} cN j ≥ d_{cN}!
  -- OMG!! That completely avoids constructing a separate blocking vertex cut for M_inf!!
  have hcut_ge : (minRecoveryCost g e c - (m : ℝ) / (N : ℝ)) * (N : ℝ) ≤ (f.total (Nat.succ_pos m) : ℝ) := by
    have hR_bound : ∀ R : Finset (Fin m), InColumnSpan g e R →
        (minRecoveryCost g e c - (m : ℝ) / (N : ℝ)) * (N : ℝ) ≤ (∑ j ∈ R, cN j : ℕ) := by
      intro R hR
      obtain ⟨R₀, hR₀sub, hR₀rec⟩ := (inColumnSpan_iff_exists_recovery g e R).mp hR
      have hbdd : BddBelow {cost : ℝ | ∃ S : Finset (Fin m), ∑ j ∈ S, g j = e ∧ cost = ∑ j ∈ S, c j} :=
        ⟨0, by rintro _ ⟨S, _, rfl⟩; exact Finset.sum_nonneg fun j _ => hc j⟩
      have hd_le : minRecoveryCost g e c ≤ ∑ j ∈ R₀, c j := csInf_le hbdd ⟨R₀, hR₀rec, rfl⟩
      have hR₀_le : ∑ j ∈ R₀, c j ≤ ∑ j ∈ R, c j := Finset.sum_le_sum_of_subset_of_nonneg hR₀sub (fun j _ _ => hc j)
      have hfloor : ∀ j : Fin m, (N : ℝ) * c j - 1 ≤ (cN j : ℝ) := fun j => by
        dsimp [cN]; linarith [Nat.lt_floor_add_one ((N : ℝ) * c j)]
      have hsum_fl : (N : ℝ) * (∑ j ∈ R, c j) - (R.card : ℝ) ≤ ((∑ j ∈ R, cN j : ℕ) : ℝ) := by
        rw [Finset.mul_sum, Nat.cast_sum]
        calc ∑ j ∈ R, (N : ℝ) * c j - (R.card : ℝ)
            = ∑ j ∈ R, ((N : ℝ) * c j - 1) := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ j ∈ R, (cN j : ℝ) := Finset.sum_le_sum fun j _ => hfloor j
      have hRcard : (R.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by simpa using Finset.card_le_univ R : R.card ≤ m)
      have hmul : (minRecoveryCost g e c - (m : ℝ) / (N : ℝ)) * (N : ℝ) =
          (N : ℝ) * minRecoveryCost g e c - (m : ℝ) := by field_simp [hN_pos.ne']
      rw [hmul]
      nlinarith
    rw [hflow_eq]
    by_cases hbig : M_inf ≤ G.cutCap cap S
    · -- Case 1: cutCap ≥ M_inf ≥ ∑_{j : Fin m} cN j, and univ spans e!
      have huniv_span : InColumnSpan g e Finset.univ :=
        (inColumnSpan_iff_exists_recovery g e Finset.univ).mpr (by obtain ⟨R, hR⟩ := hspan; exact ⟨R, Finset.subset_univ _, hR⟩)
      have h1 := hR_bound Finset.univ huniv_span
      have h2 : ∑ j : Fin m, cN j ≤ G.cutCap cap S := by
        have h2w : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num)
        dsimp [M_inf] at hbig
        calc ∑ j : Fin m, cN j = 1 * ∑ j : Fin m, cN j := (one_mul _).symm
          _ ≤ 2 ^ w * ∑ j : Fin m, cN j := Nat.mul_le_mul_right _ h2w
          _ ≤ G.cutCap cap S := by omega
      exact le_trans h1 (by exact_mod_cast h2)
    · -- Case 2: cutCap < M_inf, so every crossing arc is an unmarked label-1 arc!
      push Not at hbig
      let R : Finset (Fin m) := Finset.univ.filter (fun j : Fin m =>
        ∃ a : G.Arc (pos j), G.tail (pos j) a ∈ S (pos j).castSucc ∧ G.head (pos j) a ∉ S (pos j).succ)
      have hR_span : InColumnSpan g e R := by
        rw [inColumnSpan_iff_forall_ortho]
        intro x hx
        by_contra hxe
        have hxe1 : dot2 x e = 1 := zmod2_eq_one_of_ne_zero hxe
        let F : Module.Dual (ZMod 2) (Fin k → ZMod 2) :=
          { toFun := fun u => dot2 x u
            map_add' := fun a b => dot2_add_right x a b
            map_smul' := fun a u => by simp [dot2, mul_left_comm, Finset.mul_sum] }
        obtain ⟨P, hP_path, hP_val⟩ := hfunc_path F hxe1
        -- Every path from src ∈ S 0 to snk ∉ S (last) must cross S at some layer t₀!
        have hcross := G.exists_crossing_of_path S hsrc hsnk P hP_path
        obtain ⟨t₀, ht₀_in, ht₀_out⟩ := hcross
        -- Arc (t₀, P t₀) crosses S, so cap t₀ (P t₀) ≤ cutCap cap S < M_inf!
        have hcap_lt : cap t₀ (P t₀) < M_inf := by
          have hle1 : cap t₀ (P t₀) ≤
              ∑ a ∈ Finset.univ.filter (fun a : G.Arc t₀ => G.tail t₀ a ∈ S t₀.castSucc ∧ G.head t₀ a ∉ S t₀.succ), cap t₀ a :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀_in, ht₀_out⟩)
          have hle2 : (∑ a ∈ Finset.univ.filter (fun a : G.Arc t₀ => G.tail t₀ a ∈ S t₀.castSucc ∧ G.head t₀ a ∉ S t₀.succ), cap t₀ a) ≤
              G.cutCap cap S := by
            unfold LayeredDAG.cutCap
            exact Finset.single_le_sum
              (f := fun t : Fin (m + 1) => ∑ a ∈ Finset.univ.filter (fun a : G.Arc t => G.tail t a ∈ S t.castSucc ∧ G.head t a ∉ S t.succ), cap t a)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ t₀)
          omega
        -- Therefore t₀ = pos j for some j ∈ R, AND arcDual t₀ (P t₀) (v t₀) = 1!
        have hex_j : ∃ j : Fin m, pos j = t₀ := by
          by_contra hno; dsimp [cap] at hcap_lt; rw [dif_neg hno] at hcap_lt; omega
        obtain ⟨j, hj_eq⟩ := hex_j
        have hlab1 : arcDual t₀ (P t₀) ⟨v t₀, hv_mem_L t₀⟩ = 1 := by
          by_contra hne1
          dsimp [cap] at hcap_lt
          rw [dif_pos ⟨j, hj_eq⟩, if_neg hne1] at hcap_lt; omega
        have hjR : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by subst hj_eq; exact ⟨P (pos j), ht₀_in, ht₀_out⟩⟩
        have hFx0 : F (v t₀) = 0 := by rw [← hj_eq, hpos_eq j]; exact hx j hjR
        have hval := hP_val t₀
        rw [hlab1, hFx0] at hval; exact one_ne_zero hval
      -- Lower bound cutCap cap S ≥ ∑ j ∈ R, cN j
      have hcut_R : ∑ j ∈ R, cN j ≤ G.cutCap cap S := by
        unfold LayeredDAG.cutCap
        calc ∑ j ∈ R, cN j
            ≤ ∑ j ∈ R, ∑ a ∈ Finset.univ.filter (fun a : G.Arc (pos j) =>
                G.tail (pos j) a ∈ S (pos j).castSucc ∧ G.head (pos j) a ∉ S (pos j).succ), cap (pos j) a := by
              refine Finset.sum_le_sum fun j hj => ?_
              obtain ⟨a₀, ha₀_in, ha₀_out⟩ := (Finset.mem_filter.mp hj).2
              have hcap_ge : cN j ≤ cap (pos j) a₀ := by
                dsimp [cap]
                rw [dif_pos ⟨j, rfl⟩]
                have hch : (⟨j, rfl⟩ : ∃ j' : Fin m, pos j' = pos j).choose = j :=
                  pos.injective (⟨j, rfl⟩ : ∃ j' : Fin m, pos j' = pos j).choose_spec
                rw [hch]
                split_ifs
                · exact le_rfl
                · have h2w : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num)
                  dsimp [M_inf]
                  calc cN j ≤ ∑ i : Fin m, cN i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                    _ ≤ 2 ^ w * ∑ i : Fin m, cN i := Nat.le_mul_of_pos_left _ (by positivity)
                    _ ≤ 1 + 2 ^ w * ∑ i : Fin m, cN i := Nat.le_add_left _ _
              exact le_trans hcap_ge (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀_in, ha₀_out⟩))
          _ = ∑ t ∈ R.image pos, ∑ a ∈ Finset.univ.filter (fun a : G.Arc t =>
                G.tail t a ∈ S t.castSucc ∧ G.head t a ∉ S t.succ), cap t a := by
              rw [Finset.sum_image (fun a _ b _ h => pos.injective h)]
          _ ≤ ∑ t : Fin (m + 1), ∑ a ∈ Finset.univ.filter (fun a : G.Arc t =>
                G.tail t a ∈ S t.castSucc ∧ G.head t a ∉ S t.succ), cap t a :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      exact le_trans (hR_bound R hR_span) (by exact_mod_cast hcut_R)
  -- Decompose flow f into paths y : (∀ t, G.Arc t) → ℕ
  obtain ⟨y, hy_path, hy_sum, hy_load⟩ := dag_flow_path_decomp_nat (Nat.succ_pos m) G (f.total (Nat.succ_pos m)) f rfl
  -- Map path weights to blocker packing x(B) = (2^w * N)⁻¹ * ∑_{P : B(P) = B} y P
  let suppP (P : ∀ t : Fin (m + 1), G.Arc t) : Finset (Fin m) :=
    Finset.univ.filter (fun j => arcDual (pos j) (P (pos j)) ⟨v (pos j), hv_mem_L _⟩ = 1)
  let x : Finset (Fin m) → ℝ := fun B =>
    ((2 : ℝ) ^ w * (N : ℝ))⁻¹ *
      ∑ P ∈ Finset.univ.filter (fun P : (∀ t : Fin (m + 1), G.Arc t) => suppP P = B), (y P : ℝ)
  have hx_pack : IsFracPacking g e c x := by
    refine ⟨fun B => by positivity, fun B hB => ?_, fun j => ?_⟩
    · -- Some P with suppP P = B has y P > 0, so P is a path and B is a blocker!
      have hsum_pos : 0 < ∑ P ∈ Finset.univ.filter (fun P : (∀ t : Fin (m + 1), G.Arc t) => suppP P = B), (y P : ℝ) := by
        dsimp [x] at hB
        exact pos_of_mul_pos_right hB (by positivity)
      obtain ⟨P, hPmem, hPy_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
      have hPy_nat : 0 < y P := Nat.pos_of_ne_zero (by exact_mod_cast hPy_pos)
      rw [← (Finset.mem_filter.mp hPmem).2]
      exact hpath_blocker P (hy_path P hPy_nat)
    · -- Coordinate load at j is ≤ c j
      have hload_j : ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin m) => j ∈ B), x B =
          ((2 : ℝ) ^ w * (N : ℝ))⁻¹ *
            ∑ P ∈ Finset.univ.filter (fun P : (∀ t : Fin (m + 1), G.Arc t) =>
              arcDual (pos j) (P (pos j)) ⟨v (pos j), hv_mem_L _⟩ = 1), (y P : ℝ) := by
        dsimp [x]
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_biUnion]
        · congr 1; ext P
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, suppP]
          constructor
          · rintro ⟨B, hjB, rfl⟩; exact (Finset.mem_filter.mp hjB).2
          · intro h1; exact ⟨suppP P, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩, rfl⟩
        · intro B1 _ B2 _ hne
          rw [Function.onFun, Finset.disjoint_left]; intro P h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hload_j]
      -- Partition {P | label1 at pos j} by the label-1 arc a = P (pos j)
      set A1 := Finset.univ.filter (fun a : G.Arc (pos j) => arcDual (pos j) a ⟨v (pos j), hv_mem_L _⟩ = 1)
      have hsum_arc : ∑ P ∈ Finset.univ.filter (fun P : (∀ t : Fin (m + 1), G.Arc t) =>
            arcDual (pos j) (P (pos j)) ⟨v (pos j), hv_mem_L _⟩ = 1), (y P : ℝ) ≤
          (2 : ℝ) ^ w * (cN j : ℝ) := by
        have hpart : ∑ P ∈ Finset.univ.filter (fun P : (∀ t : Fin (m + 1), G.Arc t) =>
              arcDual (pos j) (P (pos j)) ⟨v (pos j), hv_mem_L _⟩ = 1), y P =
            ∑ a ∈ A1, ∑ P ∈ Finset.univ.filter (fun P : (∀ t : Fin (m + 1), G.Arc t) => P (pos j) = a), y P := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter (fun P : (∀ t : Fin (m + 1), G.Arc t) =>
              arcDual (pos j) (P (pos j)) ⟨v (pos j), hv_mem_L _⟩ = 1))
            (t := A1)
            (g := fun P : (∀ t : Fin (m + 1), G.Arc t) => P (pos j))
            (fun P hP => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2⟩)]
          refine Finset.sum_congr rfl fun a ha => ?_
          congr 1; ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.mp ha).2, h⟩⟩
        have hnat : ∑ P ∈ Finset.univ.filter (fun P : (∀ t : Fin (m + 1), G.Arc t) =>
              arcDual (pos j) (P (pos j)) ⟨v (pos j), hv_mem_L _⟩ = 1), y P ≤
            2 ^ w * cN j := by
          rw [hpart]
          calc ∑ a ∈ A1, ∑ P ∈ Finset.univ.filter (fun P : (∀ t : Fin (m + 1), G.Arc t) => P (pos j) = a), y P
              ≤ ∑ a ∈ A1, f.val (pos j) a := Finset.sum_le_sum fun a _ => hy_load (pos j) a
            _ ≤ ∑ a ∈ A1, cap (pos j) a := Finset.sum_le_sum fun a _ => f.le_cap (pos j) a
            _ = ∑ _a ∈ A1, cN j := Finset.sum_congr rfl fun a ha => by
                  dsimp [cap]
                  rw [dif_pos ⟨j, rfl⟩, if_pos (Finset.mem_filter.mp ha).2]
                  have hch : (⟨j, rfl⟩ : ∃ j' : Fin m, pos j' = pos j).choose = j :=
                    pos.injective (⟨j, rfl⟩ : ∃ j' : Fin m, pos j' = pos j).choose_spec
                  rw [hch]
            _ = A1.card * cN j := by simp [Finset.sum_const, smul_eq_mul]
            _ ≤ 2 ^ w * cN j := Nat.mul_le_mul_right _ (hcount_label1 j)
        exact_mod_cast hnat
      have hcN_le : (cN j : ℝ) ≤ (N : ℝ) * c j := Nat.floor_le (mul_nonneg hN_pos.le (hc j))
      calc ((2 : ℝ) ^ w * (N : ℝ))⁻¹ *
            ∑ P ∈ Finset.univ.filter (fun P : (∀ t : Fin (m + 1), G.Arc t) =>
              arcDual (pos j) (P (pos j)) ⟨v (pos j), hv_mem_L _⟩ = 1), (y P : ℝ)
          ≤ ((2 : ℝ) ^ w * (N : ℝ))⁻¹ * ((2 : ℝ) ^ w * (cN j : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_arc (by positivity)
        _ ≤ ((2 : ℝ) ^ w * (N : ℝ))⁻¹ * ((2 : ℝ) ^ w * ((N : ℝ) * c j)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcN_le (by positivity)) (by positivity)
        _ = c j := by field_simp [(by positivity : (2 : ℝ) ^ w ≠ 0), hN_pos.ne']
  have hx_sum : ∑ B : Finset (Fin m), x B = ((2 : ℝ) ^ w * (N : ℝ))⁻¹ * (f.total (Nat.succ_pos m) : ℝ) := by
    dsimp [x]
    rw [← Finset.mul_sum]
    congr 1
    rw [← hy_sum, Nat.cast_sum]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hbdd_pack : BddAbove {val : ℝ | ∃ x' : Finset (Fin m) → ℝ, IsFracPacking g e c x' ∧ val = ∑ B, x' B} := by
    obtain ⟨S₀, hS₀⟩ := hspan
    exact ⟨∑ j ∈ S₀, c j, by rintro _ ⟨x', hx', rfl⟩; exact fracPacking_le_recoveryCost g e c hx' hS₀⟩
  have hle_wStar : ((2 : ℝ) ^ w * (N : ℝ))⁻¹ * (f.total (Nat.succ_pos m) : ℝ) ≤ wStar g e c := by
    rw [← hx_sum]; exact le_csSup hbdd_pack ⟨x, hx_pack, rfl⟩
  calc ((2 : ℝ) ^ w)⁻¹ * (minRecoveryCost g e c - (m : ℝ) / (N : ℝ))
      = ((2 : ℝ) ^ w * (N : ℝ))⁻¹ * ((minRecoveryCost g e c - (m : ℝ) / (N : ℝ)) * (N : ℝ)) := by
          field_simp [(by positivity : (2 : ℝ) ^ w ≠ 0), hN_pos.ne']
    _ ≤ ((2 : ℝ) ^ w * (N : ℝ))⁻¹ * (f.total (Nat.succ_pos m) : ℝ) :=
          mul_le_mul_of_nonneg_left hcut_ge (by positivity)
    _ ≤ wStar g e c := hle_wStar

/-- **Corollary 1 (Adaptive Bounded-Pathwidth Query Lower Bound):**
If every spanning punctured local view `Q' = Q \ H_i` has cut-width at most `w` and minimum
recovery length at least `t + 1`, then by Theorem 4 `w*(M(Q', e)) ≥ 2^(-w) * (t + 1) =: L`,
so Theorem 1 gives `2ε - 2 exp(-c₀ n) ≤ exp(-L * b_α^(q / L))`, which implies
`q ≥ (L / ln(1 / b_α)) * (ln L - ln ln(1 / ε)) = Ω(2^(-w) ln n ln ln n)`. -/
theorem pathwidth_lcc_query_lb {w q t : ℕ} {bα ε : ℝ}
    (hb0 : 0 < bα) (hb1 : bα < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hexp : ε ≤ Real.exp (-(((2 : ℝ) ^ w)⁻¹ * ((t : ℝ) + 1)) *
      bα ^ ((q : ℝ) / (((2 : ℝ) ^ w)⁻¹ * ((t : ℝ) + 1))))) :
    let L := ((2 : ℝ) ^ w)⁻¹ * ((t : ℝ) + 1)
    (L / Real.log (1 / bα)) * (Real.log L - Real.log (Real.log (1 / ε))) ≤ (q : ℝ) := by
  intro L
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hlogb_pos : 0 < Real.log (1 / bα) := Real.log_pos ((one_lt_div hb0).mpr hb1)
  have hlogε_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  have h1 : Real.log ε ≤ -L * bα ^ ((q : ℝ) / L) := by
    have := Real.log_le_log hε0 hexp
    rwa [Real.log_exp] at this
  have hlog_inv : Real.log ε = -Real.log (1 / ε) := by rw [one_div, Real.log_inv, neg_neg]
  rw [hlog_inv] at h1
  have h2 : L * bα ^ ((q : ℝ) / L) ≤ Real.log (1 / ε) := by linarith
  have h3 := Real.log_le_log (mul_pos hL_pos (Real.rpow_pos_of_pos hb0 _)) h2
  rw [Real.log_mul hL_pos.ne' (Real.rpow_pos_of_pos hb0 _).ne', Real.log_rpow hb0] at h3
  have hlogb_neg : Real.log bα = -Real.log (1 / bα) := by rw [one_div, Real.log_inv, neg_neg]
  rw [hlogb_neg] at h3
  have h4 : Real.log L - Real.log (Real.log (1 / ε)) ≤ ((q : ℝ) / L) * Real.log (1 / bα) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (div_nonneg hL_pos.le hlogb_pos.le)
  refine le_trans h5 (le_of_eq ?_)
  field_simp [hL_pos.ne', hlogb_pos.ne']

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
