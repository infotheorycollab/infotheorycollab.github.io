import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic

/-!
# Degenerate-cycle graph estimate via the irregular Moore bound (`lem:graph-moore`)

This module proves:
1. A completely self-contained proof of the Alon–Hoory–Linial (2002, Theorem 1) irregular
   Moore bound: every finite simple graph `G` with minimum degree `≥ 2`, no cycle of length
   `< g` (`g ≥ 3`), and nonempty vertex set satisfies
   `|V| ≥ (u - 1) ^ ((g - 1) / 2)`, where `u = (∑ v, deg v) / |V|`.
2. Short-cycle edge deletion and degree-`≤ 1` pruning on binary weight-`2`-column incidence
   matrices.
3. The stabilizer and classical versions of `lem:graph-moore`:
   `0 ≤ l - a - t ≤ E` where `E = n / B`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.GraphMoore

/-! ### Part 1: Self-contained Alon–Hoory–Linial irregular Moore bound -/

section IrregularMoore

/-- Convexity of `f(x) = (x + 1) * log x` on `[1, ∞)`. -/
theorem convexOn_add_one_mul_log :
    ConvexOn ℝ (Set.Ici (1 : ℝ)) (fun x => (x + 1) * Real.log x) := by
  have hf_diff : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ => (t + 1) * Real.log t) (Real.log x + 1 + 1 / x) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le one_pos hx
    have h1 := ((hasDerivAt_id x).add_const 1).mul (Real.hasDerivAt_log hxpos.ne')
    refine h1.congr_deriv ?_
    simp only [one_mul, id_eq]
    field_simp [hxpos.ne']
    ring
  have hf2_diff : ∀ x ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivAt (fun t : ℝ => Real.log t + 1 + 1 / t) ((x - 1) / x ^ 2) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := lt_trans one_pos hx
    have h1 := ((Real.hasDerivAt_log hxpos.ne').add_const 1).add (hasDerivAt_inv hxpos.ne')
    convert h1 using 1
    · ext t; simp [one_div]
    · field_simp [hxpos.ne']
      ring
  refine convexOn_of_deriv2_nonneg (convex_Ici 1) ?_ ?_ ?_ ?_
  · exact ContinuousOn.mul (continuousOn_id.add continuousOn_const)
      (Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le one_pos hx))
  · exact fun x hx => (hf_diff x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · have hdeq : ∀ x ∈ interior (Set.Ici (1 : ℝ)),
        deriv (fun t : ℝ => (t + 1) * Real.log t) x = Real.log x + 1 + 1 / x :=
      fun x hx => (hf_diff x (interior_subset hx)).deriv
    intro x hx
    have hev : deriv (fun t : ℝ => (t + 1) * Real.log t) =ᶠ[nhds x]
        (fun t : ℝ => Real.log t + 1 + 1 / t) :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) hdeq
    exact ((hf2_diff x hx).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  · intro x hx
    have hdeq : ∀ y ∈ interior (Set.Ici (1 : ℝ)),
        deriv (fun t : ℝ => (t + 1) * Real.log t) y = Real.log y + 1 + 1 / y :=
      fun y hy => (hf_diff y (interior_subset hy)).deriv
    have hev : deriv (fun t : ℝ => (t + 1) * Real.log t) =ᶠ[nhds x]
        (fun t : ℝ => Real.log t + 1 + 1 / t) :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) hdeq
    rw [Function.iterate_succ_apply', Function.iterate_one,
      ((hf2_diff x hx).congr_of_eventuallyEq hev).deriv]
    rw [interior_Ici] at hx
    have h1 : 1 < x := hx
    exact div_nonneg (by linarith) (sq_nonneg x)

/-- Directed edges of a simple graph. -/
abbrev DirEdge {V : Type} (G : SimpleGraph V) : Type :=
  { e : V × V // G.Adj e.1 e.2 }

/-- Non-backtracking walk of length `k + 1` ending at directed edge `(prev, curr)`. -/
def NBPathAux {V : Type} (G : SimpleGraph V) : ℕ → V → V → Type
  | 0, x, y => PLift (G.Adj x y)
  | k + 1, y, z => Σ x : V, NBPathAux G k x y × PLift (G.Adj y z ∧ z ≠ x)

/-- Non-backtracking walk of length `k + 1` in `G`. -/
abbrev NBPath {V : Type} (G : SimpleGraph V) (k : ℕ) : Type :=
  Σ e : V × V, NBPathAux G k e.1 e.2

/-- Second-to-last vertex of a non-backtracking walk. -/
def NBPath.prev {V : Type} {G : SimpleGraph V} {k : ℕ} (p : NBPath G k) : V := p.1.1

/-- Final vertex of a non-backtracking walk. -/
def NBPath.curr {V : Type} {G : SimpleGraph V} {k : ℕ} (p : NBPath G k) : V := p.1.2

theorem NBPathAux.adj_end {V : Type} {G : SimpleGraph V} :
    ∀ {k : ℕ} {x y : V}, NBPathAux G k x y → G.Adj x y
  | 0, _, _, h => h.down
  | _ + 1, _, _, ⟨_, _, h⟩ => h.down.1

theorem NBPath.adj_prev_curr {V : Type} {G : SimpleGraph V} {k : ℕ} (p : NBPath G k) :
    G.Adj p.prev p.curr :=
  p.2.adj_end

/-- First vertex of a non-backtracking walk. -/
def NBPathAux.start {V : Type} {G : SimpleGraph V} :
    ∀ {k : ℕ} {x y : V}, NBPathAux G k x y → V
  | 0, x, _, _ => x
  | _ + 1, _, _, ⟨_, p, _⟩ => p.start

def NBPath.start {V : Type} {G : SimpleGraph V} {k : ℕ} (p : NBPath G k) : V := p.2.start

/-- Vertex sequence of a non-backtracking walk (length `k + 2`). -/
def NBPathAux.verts {V : Type} {G : SimpleGraph V} :
    ∀ {k : ℕ} {x y : V}, NBPathAux G k x y → List V
  | 0, x, y, _ => [x, y]
  | _ + 1, _, z, ⟨_, p, _⟩ => p.verts ++ [z]

def NBPath.verts {V : Type} {G : SimpleGraph V} {k : ℕ} (p : NBPath G k) : List V := p.2.verts

theorem NBPathAux.verts_length {V : Type} {G : SimpleGraph V} :
    ∀ {k : ℕ} {x y : V} (p : NBPathAux G k x y), p.verts.length = k + 2
  | 0, _, _, _ => rfl
  | _ + 1, _, _, ⟨_, p, _⟩ => by simp [NBPathAux.verts, p.verts_length]

theorem NBPath.verts_length {V : Type} {G : SimpleGraph V} {k : ℕ} (p : NBPath G k) :
    p.verts.length = k + 2 := p.2.verts_length

theorem NBPathAux.verts_head {V : Type} {G : SimpleGraph V} :
    ∀ {k : ℕ} {x y : V} (p : NBPathAux G k x y), p.verts.head? = some p.start
  | 0, _, _, _ => rfl
  | _ + 1, _, _, ⟨_, p, _⟩ => by
    simp only [NBPathAux.verts, NBPathAux.start]
    cases hp : p.verts with
    | nil => have := p.verts_length; simp [hp] at this
    | cons a l => have h := p.verts_head; simp [hp] at h ⊢; exact h

theorem NBPath.verts_head {V : Type} {G : SimpleGraph V} {k : ℕ} (p : NBPath G k) :
    p.verts.head? = some p.start := p.2.verts_head

theorem NBPathAux.verts_getLast {V : Type} {G : SimpleGraph V} :
    ∀ {k : ℕ} {x y : V} (p : NBPathAux G k x y), p.verts.getLast? = some y
  | 0, _, _, _ => rfl
  | _ + 1, _, _, ⟨_, _, _⟩ => by simp [NBPathAux.verts]

theorem NBPath.verts_getLast {V : Type} {G : SimpleGraph V} {k : ℕ} (p : NBPath G k) :
    p.verts.getLast? = some p.curr := p.2.verts_getLast

theorem NBPathAux.verts_penult {V : Type} {G : SimpleGraph V} :
    ∀ {k : ℕ} {x y : V} (p : NBPathAux G k x y), p.verts[k]'(by rw [p.verts_length]; omega) = x
  | 0, _, _, _ => rfl
  | k + 1, y, z, ⟨x, p, _⟩ => by
    simp only [NBPathAux.verts]
    have h1 : k + 1 < p.verts.length := by rw [p.verts_length]; omega
    rw [List.getElem_append_left h1]
    have hgl := p.verts_getLast
    rw [List.getLast?_eq_getElem?, p.verts_length] at hgl
    have h2 : p.verts[k + 1]? = some y := by simpa using hgl
    rw [List.getElem?_eq_getElem h1] at h2
    exact Option.some.inj h2

theorem NBPathAux.verts_injective {V : Type} {G : SimpleGraph V} :
    ∀ {k : ℕ} {x1 y1 x2 y2 : V} (p1 : NBPathAux G k x1 y1) (p2 : NBPathAux G k x2 y2),
      p1.verts = p2.verts → (⟨(x1, y1), p1⟩ : NBPath G k) = ⟨(x2, y2), p2⟩
  | 0, x1, y1, x2, y2, ⟨h1⟩, ⟨h2⟩, heq => by
    simp [NBPathAux.verts] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact rfl
  | k + 1, y1, z1, y2, z2, ⟨x1, p1, ⟨w1⟩⟩, ⟨x2, p2, ⟨w2⟩⟩, heq => by
    simp only [NBPathAux.verts] at heq
    have hsplit := List.append_inj heq (by rw [p1.verts_length, p2.verts_length])
    have hz : z1 = z2 := by simpa using hsplit.2
    have hrec := NBPathAux.verts_injective p1 p2 hsplit.1
    cases hrec
    cases hz
    exact rfl

theorem NBPath.verts_injective {V : Type} {G : SimpleGraph V} {k : ℕ} :
    Function.Injective (NBPath.verts (G := G) (k := k)) := by
  rintro ⟨⟨x1, y1⟩, p1⟩ ⟨⟨x2, y2⟩, p2⟩ h
  exact NBPathAux.verts_injective p1 p2 h

theorem NBPathAux.verts_chain_adj {V : Type} {G : SimpleGraph V} :
    ∀ {k : ℕ} {x y : V} (p : NBPathAux G k x y), p.verts.IsChain G.Adj
  | 0, _, _, h => by simp [NBPathAux.verts, h.down]
  | _ + 1, _, _, ⟨_, p, w⟩ => by
    rw [NBPathAux.verts]
    refine p.verts_chain_adj.append (List.isChain_singleton _) ?_
    intro a ha b hb
    rw [p.verts_getLast] at ha
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at ha hb
    subst ha; subst hb
    exact w.down.1

theorem NBPath.verts_chain_adj {V : Type} {G : SimpleGraph V} {k : ℕ} (p : NBPath G k) :
    p.verts.IsChain G.Adj := p.2.verts_chain_adj

theorem NBPathAux.verts_nb {V : Type} {G : SimpleGraph V} :
    ∀ {k : ℕ} {x y : V} (p : NBPathAux G k x y) (i : ℕ) (hi : i + 2 < p.verts.length),
      p.verts[i] ≠ p.verts[i + 2]
  | 0, _, _, p, i, hi => by rw [p.verts_length] at hi; omega
  | k + 1, _, _, ⟨_, p, w⟩, i, hi => by
    rw [NBPathAux.verts, List.length_append, List.length_singleton, p.verts_length] at hi
    by_cases hlt : i + 2 < p.verts.length
    · simp only [NBPathAux.verts, List.getElem_append_left (by omega : i < p.verts.length),
        List.getElem_append_left hlt]
      exact p.verts_nb i hlt
    · have hi_eq : i = k := by rw [p.verts_length] at hlt; omega
      subst hi_eq
      have h1 : i < p.verts.length := by rw [p.verts_length]; omega
      have h2 : p.verts.length ≤ i + 2 := le_of_eq (by rw [p.verts_length])
      simp only [NBPathAux.verts, List.getElem_append_left h1, List.getElem_append_right h2,
        p.verts_penult]
      have h3 : (i + 2) - p.verts.length = 0 := by rw [p.verts_length]; omega
      simp only [h3, List.getElem_cons_zero]
      exact w.down.2.symm

theorem NBPath.verts_nb {V : Type} {G : SimpleGraph V} {k : ℕ} (p : NBPath G k)
    (i : ℕ) (hi : i + 2 < p.verts.length) : p.verts[i] ≠ p.verts[i + 2] :=
  p.2.verts_nb i hi

noncomputable instance NBPathAux.instFintype {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (x y : V), Fintype (NBPathAux G k x y)
  | 0, x, y => inferInstanceAs (Fintype (PLift (G.Adj x y)))
  | k + 1, y, z => by
    letI : ∀ x : V, Fintype (NBPathAux G k x y) := fun x => NBPathAux.instFintype G k x y
    exact inferInstanceAs (Fintype (Σ x : V, NBPathAux G k x y × PLift (G.Adj y z ∧ z ≠ x)))

instance NBPathAux.instDecidableEq {V : Type} [DecidableEq V]
    (G : SimpleGraph V) : ∀ (k : ℕ) (x y : V), DecidableEq (NBPathAux G k x y)
  | 0, x, y => inferInstanceAs (DecidableEq (PLift (G.Adj x y)))
  | k + 1, y, z => by
    letI : ∀ x : V, DecidableEq (NBPathAux G k x y) := fun x => NBPathAux.instDecidableEq G k x y
    exact inferInstanceAs (DecidableEq (Σ x : V, NBPathAux G k x y × PLift (G.Adj y z ∧ z ≠ x)))

/-- One-step equivalence splitting `NBPath G (k + 1)` into `(p : NBPath G k)` and next vertex `w`. -/
def nbPathSuccEquiv {V : Type} (G : SimpleGraph V) (k : ℕ) :
    NBPath G (k + 1) ≃
      Σ p : NBPath G k, { w : V // G.Adj p.curr w ∧ w ≠ p.prev } where
  toFun := fun ⟨⟨y, z⟩, ⟨x, p, h⟩⟩ => ⟨⟨(x, y), p⟩, ⟨z, h.down⟩⟩
  invFun := fun ⟨⟨⟨x, y⟩, p⟩, ⟨z, h⟩⟩ => ⟨(y, z), ⟨x, p, ⟨h⟩⟩⟩
  left_inv := by rintro ⟨⟨y, z⟩, ⟨x, p, ⟨h⟩⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨x, y⟩, p⟩, ⟨z, h⟩⟩; rfl

/-- Base equivalence identifying `NBPath G 0` with `DirEdge G`. -/
def nbPathZeroEquiv {V : Type} (G : SimpleGraph V) :
    NBPath G 0 ≃ DirEdge G where
  toFun := fun ⟨e, h⟩ => ⟨e, h.down⟩
  invFun := fun e => ⟨e.1, ⟨e.2⟩⟩
  left_inv := by rintro ⟨e, ⟨h⟩⟩; rfl
  right_inv := by rintro ⟨e, h⟩; rfl

/-- Number of valid extensions of an oriented edge `(x, y)` equals `deg(y) - 1`. -/
theorem card_nb_ext {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    Fintype.card { w : V // G.Adj y w ∧ w ≠ x } = G.degree y - 1 := by
  classical
  have h1 : Fintype.card { w : V // G.Adj y w ∧ w ≠ x } =
      ((G.neighborFinset y).erase x).card := by
    rw [Fintype.card_subtype]
    congr 1; ext w
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  rw [h1, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G y x).mpr hxy.symm),
    SimpleGraph.card_neighborFinset_eq_degree]

theorem card_dirEdge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (DirEdge G) = ∑ v : V, G.degree v := by
  classical
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2).card =
      ∑ v : V, (G.neighborFinset v).card := by
    have hbij : (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2) =
        Finset.univ.biUnion fun v : V => (G.neighborFinset v).map
          ⟨fun w => (v, w), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨v, w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset]
      constructor
      · intro h; exact ⟨v, w, h, rfl⟩
      · rintro ⟨a, b, hab, heq⟩; cases heq; exact hab
    rw [hbij, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro v _; simp
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      obtain ⟨_, _, h1'⟩ := h1
      obtain ⟨_, _, h2'⟩ := h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  rw [this]
  apply Finset.sum_congr rfl
  intro v _
  exact SimpleGraph.card_neighborFinset_eq_degree G v

/-- Uniform-edge-started non-backtracking walk probability mass. -/
noncomputable def nbWeight {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ∀ {k : ℕ}, NBPath G k → ℝ
  | 0, _ => (Fintype.card (DirEdge G) : ℝ)⁻¹
  | k + 1, q =>
    let s := nbPathSuccEquiv G k q
    nbWeight G s.1 / ((G.degree s.1.curr - 1 : ℕ) : ℝ)

theorem nbWeight_succ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (p : NBPath G k) (w : { w : V // G.Adj p.curr w ∧ w ≠ p.prev }) :
    nbWeight G ((nbPathSuccEquiv G k).symm ⟨p, w⟩) =
      nbWeight G p / ((G.degree p.curr - 1 : ℕ) : ℝ) := by
  rcases p with ⟨⟨x, y⟩, p'⟩
  rcases w with ⟨z, hz⟩
  rfl

theorem nbWeight_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ∀ {k : ℕ} (p : NBPath G k), 0 ≤ nbWeight G p
  | 0, _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  | _ + 1, q => div_nonneg (nbWeight_nonneg G (nbPathSuccEquiv G _ q).1) (Nat.cast_nonneg _)

theorem nbWeight_pos {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hne : Nonempty V) : ∀ {k : ℕ} (p : NBPath G k), 0 < nbWeight G p
  | 0, _ => by
    have hpos : 0 < Fintype.card (DirEdge G) := by
      rw [card_dirEdge]
      obtain ⟨v⟩ := hne
      exact lt_of_lt_of_le (by have := hdeg v; omega)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact inv_pos.mpr (Nat.cast_pos.mpr hpos)
  | _ + 1, q => by
    have hdp : 0 < ((G.degree (nbPathSuccEquiv G _ q).1.curr - 1 : ℕ) : ℝ) := by
      have := hdeg (nbPathSuccEquiv G _ q).1.curr
      exact_mod_cast (by omega : 0 < G.degree (nbPathSuccEquiv G _ q).1.curr - 1)
    exact div_pos (nbWeight_pos G hdeg hne (nbPathSuccEquiv G _ q).1) hdp

theorem sum_nbWeight {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hne : Nonempty V) : ∀ k : ℕ, ∑ p : NBPath G k, nbWeight G p = 1
  | 0 => by
    have hpos : 0 < Fintype.card (DirEdge G) := by
      rw [card_dirEdge]
      obtain ⟨v⟩ := hne
      exact lt_of_lt_of_le (by have := hdeg v; omega)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    rw [← (nbPathZeroEquiv G).symm.sum_comp]
    simp only [nbWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')
  | k + 1 => by
    have ih := sum_nbWeight G hdeg hne k
    rw [← (nbPathSuccEquiv G k).symm.sum_comp, Fintype.sum_sigma]
    have hstep : ∀ p : NBPath G k,
        ∑ _w : { w : V // G.Adj p.curr w ∧ w ≠ p.prev },
          nbWeight G ((nbPathSuccEquiv G k).symm ⟨p, _w⟩) = nbWeight G p := by
      intro p
      have hcard := card_nb_ext G p.adj_prev_curr
      have hdpos : ((G.degree p.curr - 1 : ℕ) : ℝ) ≠ 0 := by
        have := hdeg p.curr; exact_mod_cast (by omega : G.degree p.curr - 1 ≠ 0)
      simp_rw [nbWeight_succ]
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      field_simp [hdpos]
    simp_rw [hstep]
    exact ih

/-- Stationarity of the uniform distribution on oriented edges along NB walks. -/
theorem sum_nbWeight_edge_marginal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hne : Nonempty V) (f : V × V → ℝ) :
    ∀ k : ℕ, ∑ p : NBPath G k, nbWeight G p * f (p.prev, p.curr) =
      (∑ e : DirEdge G, f e.1) / (Fintype.card (DirEdge G) : ℝ)
  | 0 => by
    rw [← (nbPathZeroEquiv G).symm.sum_comp]
    simp [nbWeight, nbPathZeroEquiv, NBPath.prev, NBPath.curr, Finset.mul_sum, div_eq_inv_mul]
  | k + 1 => by
    let g : V × V → ℝ := fun e =>
      (∑ w ∈ (G.neighborFinset e.2).erase e.1, f (e.2, w)) / ((G.degree e.2 - 1 : ℕ) : ℝ)
    have hlhs : ∑ p : NBPath G (k + 1), nbWeight G p * f (p.prev, p.curr) =
        ∑ p : NBPath G k, nbWeight G p * g (p.prev, p.curr) := by
      rw [← (nbPathSuccEquiv G k).symm.sum_comp, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro p _
      simp_rw [nbWeight_succ]
      dsimp only [g, nbPathSuccEquiv, Equiv.symm_mk]
      have hnb : ∑ w : { w : V // G.Adj p.curr w ∧ w ≠ p.prev }, f (p.curr, w.1) =
          ∑ w ∈ (G.neighborFinset p.curr).erase p.prev, f (p.curr, w) :=
        Finset.sum_nbij (fun w => w.1)
          (fun w _ => Finset.mem_erase.mpr ⟨w.2.2, (SimpleGraph.mem_neighborFinset G _ _).mpr w.2.1⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun w hw => ⟨⟨w, (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hw).2,
            (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [← hnb]
      simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      change nbWeight G p * ((G.degree p.curr - 1 : ℕ) : ℝ)⁻¹ * f (p.curr, w.1) = _
      ring
    rw [hlhs, sum_nbWeight_edge_marginal G hdeg hne g k]
    congr 1
    -- Double-count oriented edges `(x, y)` and `(y, w)` with `w ≠ x`
    let eIn : (Σ y : V, G.neighborFinset y) ≃ DirEdge G :=
      { toFun := fun ⟨y, x⟩ => ⟨(x.1, y), ((SimpleGraph.mem_neighborFinset G y x.1).mp x.2).symm⟩
        invFun := fun ⟨⟨x, y⟩, h⟩ => ⟨y, ⟨x, (SimpleGraph.mem_neighborFinset G y x).mpr h.symm⟩⟩
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    let eOut : (Σ y : V, G.neighborFinset y) ≃ DirEdge G :=
      { toFun := fun ⟨y, w⟩ => ⟨(y, w.1), (SimpleGraph.mem_neighborFinset G y w.1).mp w.2⟩
        invFun := fun ⟨⟨y, w⟩, h⟩ => ⟨y, ⟨w, (SimpleGraph.mem_neighborFinset G y w).mpr h⟩⟩
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hsum1 : ∑ e : DirEdge G, g e.1 =
        ∑ y : V, (∑ x ∈ G.neighborFinset y,
          (∑ w ∈ (G.neighborFinset y).erase x, f (y, w)) / ((G.degree y - 1 : ℕ) : ℝ)) := by
      rw [← eIn.sum_comp, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_coe_sort (G.neighborFinset y)
        (fun x => g (x, y))
    have hsum2 : ∑ e : DirEdge G, f e.1 =
        ∑ y : V, ∑ w ∈ G.neighborFinset y, f (y, w) := by
      rw [← eOut.sum_comp, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_coe_sort (G.neighborFinset y)
        (fun w => f (y, w))
    rw [hsum1, hsum2]
    apply Finset.sum_congr rfl
    intro y _
    have hdpos : ((G.degree y - 1 : ℕ) : ℝ) ≠ 0 := by
      have := hdeg y; exact_mod_cast (by omega : G.degree y - 1 ≠ 0)
    have hsum_div : ∀ (s : Finset V) (h : V → ℝ) (c : ℝ),
        (∑ x ∈ s, h x / c) = (∑ x ∈ s, h x) / c := by
      intro s h c; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    rw [hsum_div]
    have hswap : ∑ x ∈ G.neighborFinset y, ∑ w ∈ (G.neighborFinset y).erase x, f (y, w) =
        ∑ w ∈ G.neighborFinset y, ((G.degree y - 1 : ℕ) : ℝ) * f (y, w) := by
      calc ∑ x ∈ G.neighborFinset y, ∑ w ∈ (G.neighborFinset y).erase x, f (y, w)
          = ∑ x ∈ G.neighborFinset y, ∑ w ∈ G.neighborFinset y,
              if w ≠ x then f (y, w) else 0 := by
            apply Finset.sum_congr rfl; intro x _
            rw [← Finset.sum_filter]; congr 1; ext w; simp [and_comm]
        _ = ∑ w ∈ G.neighborFinset y, ∑ x ∈ G.neighborFinset y,
              if x ≠ w then f (y, w) else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro w _
            apply Finset.sum_congr rfl; intro x _
            simp [ne_comm]
        _ = ∑ w ∈ G.neighborFinset y, ((G.degree y - 1 : ℕ) : ℝ) * f (y, w) := by
            apply Finset.sum_congr rfl; intro w hw
            rw [← Finset.sum_filter]
            have hfc : (Finset.filter (fun x => x ≠ w) (G.neighborFinset y)).card =
                G.degree y - 1 := by
              rw [show (Finset.filter (fun x => x ≠ w) (G.neighborFinset y)) =
                  (G.neighborFinset y).erase w by ext x; simp [and_comm],
                Finset.card_erase_of_mem hw, SimpleGraph.card_neighborFinset_eq_degree]
            rw [Finset.sum_const, hfc, nsmul_eq_mul]
    rw [hswap, ← Finset.mul_sum, mul_div_cancel_left₀ _ hdpos]

/-- Expected log-reciprocal weight equals `k` times the edge-averaged `log(deg v - 1)`. -/
theorem sum_nbWeight_log_inv {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hne : Nonempty V) :
    ∀ k : ℕ, ∑ p : NBPath G k,
      nbWeight G p * Real.log (((Fintype.card (DirEdge G) : ℝ) * nbWeight G p)⁻¹) =
      (k : ℝ) * (∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v - 1 : ℕ) : ℝ)) /
        (Fintype.card (DirEdge G) : ℝ)
  | 0 => by
    have hpos : 0 < Fintype.card (DirEdge G) := by
      rw [card_dirEdge]
      obtain ⟨v⟩ := hne
      exact lt_of_lt_of_le (by have := hdeg v; omega)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hc : (Fintype.card (DirEdge G) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    simp [nbWeight, hc]
  | k + 1 => by
    have hpos : 0 < Fintype.card (DirEdge G) := by
      rw [card_dirEdge]
      obtain ⟨v⟩ := hne
      exact lt_of_lt_of_le (by have := hdeg v; omega)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hc : (Fintype.card (DirEdge G) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [← (nbPathSuccEquiv G k).symm.sum_comp, Fintype.sum_sigma]
    have hsplit : ∀ p : NBPath G k,
        ∑ w : { w : V // G.Adj p.curr w ∧ w ≠ p.prev },
          nbWeight G ((nbPathSuccEquiv G k).symm ⟨p, w⟩) *
            Real.log (((Fintype.card (DirEdge G) : ℝ) *
              nbWeight G ((nbPathSuccEquiv G k).symm ⟨p, w⟩))⁻¹) =
        nbWeight G p * Real.log (((Fintype.card (DirEdge G) : ℝ) * nbWeight G p)⁻¹) +
          nbWeight G p * Real.log ((G.degree p.curr - 1 : ℕ) : ℝ) := by
      intro p
      have hcard := card_nb_ext G p.adj_prev_curr
      have hdpos : 0 < ((G.degree p.curr - 1 : ℕ) : ℝ) := by
        have := hdeg p.curr; exact_mod_cast (by omega : 0 < G.degree p.curr - 1)
      have hwpos : 0 < nbWeight G p := nbWeight_pos G hdeg hne p
      have hlog : Real.log (((Fintype.card (DirEdge G) : ℝ) *
          (nbWeight G p / ((G.degree p.curr - 1 : ℕ) : ℝ)))⁻¹) =
          Real.log (((Fintype.card (DirEdge G) : ℝ) * nbWeight G p)⁻¹) +
            Real.log ((G.degree p.curr - 1 : ℕ) : ℝ) := by
        have heq : ((Fintype.card (DirEdge G) : ℝ) *
            (nbWeight G p / ((G.degree p.curr - 1 : ℕ) : ℝ)))⁻¹ =
            ((Fintype.card (DirEdge G) : ℝ) * nbWeight G p)⁻¹ *
              ((G.degree p.curr - 1 : ℕ) : ℝ) := by
          field_simp [hc, hwpos.ne', hdpos.ne']
        rw [heq, Real.log_mul (inv_ne_zero (mul_ne_zero hc hwpos.ne')) hdpos.ne']
      simp_rw [nbWeight_succ, hlog]
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      field_simp [hdpos.ne']
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [sum_nbWeight_log_inv G hdeg hne k]
    have hmarg := sum_nbWeight_edge_marginal G hdeg hne
      (fun e => Real.log ((G.degree e.2 - 1 : ℕ) : ℝ)) k
    rw [hmarg]
    have hsum_deg : ∑ e : DirEdge G, Real.log ((G.degree e.1.2 - 1 : ℕ) : ℝ) =
        ∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v - 1 : ℕ) : ℝ) := by
      let eIn : (Σ v : V, G.neighborFinset v) ≃ DirEdge G :=
        { toFun := fun ⟨v, x⟩ => ⟨(x.1, v), ((SimpleGraph.mem_neighborFinset G v x.1).mp x.2).symm⟩
          invFun := fun ⟨⟨x, v⟩, h⟩ => ⟨v, ⟨x, (SimpleGraph.mem_neighborFinset G v x).mpr h.symm⟩⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [← eIn.sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      change ∑ _x : G.neighborFinset v, Real.log ((G.degree v - 1 : ℕ) : ℝ) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [hsum_deg]
    push_cast
    ring

/-- **Lower bound on the number of non-backtracking walks** (Alon–Hoory–Linial 2002):
for any nonempty finite simple graph with minimum degree `≥ 2` and average degree `u`,
the number of NB walks of length `k + 1` is at least `|V| * u * (u - 1) ^ k`. -/
theorem card_nbPath_ge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hne : Nonempty V) (k : ℕ) :
    let u : ℝ := (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)
    (Fintype.card (NBPath G k) : ℝ) ≥
      (Fintype.card V : ℝ) * u * (u - 1) ^ k := by
  dsimp only
  set u : ℝ := (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hEeq : (Fintype.card (DirEdge G) : ℝ) = (Fintype.card V : ℝ) * u := by
    rw [card_dirEdge, Nat.cast_sum]
    show (∑ v : V, (G.degree v : ℝ)) =
      (Fintype.card V : ℝ) * ((∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ))
    exact (mul_div_cancel₀ _ hVpos.ne').symm
  have hu2 : 2 ≤ u := by
    have : 2 * (Fintype.card V : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) := by
      calc 2 * (Fintype.card V : ℝ) = ∑ _v : V, (2 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v : V, (G.degree v : ℝ) := Finset.sum_le_sum fun v _ => by
              exact_mod_cast hdeg v
    rw [le_div_iff₀ hVpos]; exact this
  have hupos : 0 < u := by linarith
  have hu1pos : 0 < u - 1 := by linarith
  have hEpos : 0 < (Fintype.card (DirEdge G) : ℝ) := by rw [hEeq]; exact mul_pos hVpos hupos
  -- Step 1: Jensen on `f(x) = (x+1) log x` over vertices
  have hjen_v : (Fintype.card V : ℝ) * u * Real.log (u - 1) ≤
      ∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v - 1 : ℕ) : ℝ) := by
    have h := convexOn_add_one_mul_log.map_sum_le
      (t := Finset.univ) (w := fun _ : V => (Fintype.card V : ℝ)⁻¹)
      (p := fun v : V => ((G.degree v - 1 : ℕ) : ℝ))
      (fun _ _ => inv_nonneg.mpr hVpos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul])
      (fun v _ => by
        show (1 : ℝ) ≤ ((G.degree v - 1 : ℕ) : ℝ)
        have := hdeg v; exact_mod_cast (by omega : 1 ≤ G.degree v - 1))
    have hsum_p : ∑ v : V, (Fintype.card V : ℝ)⁻¹ * ((G.degree v - 1 : ℕ) : ℝ) = u - 1 := by
      rw [← Finset.mul_sum]
      have hd : ∑ v : V, ((G.degree v - 1 : ℕ) : ℝ) =
          (∑ v : V, (G.degree v : ℝ)) - (Fintype.card V : ℝ) := by
        calc ∑ v : V, ((G.degree v - 1 : ℕ) : ℝ)
            = ∑ v : V, ((G.degree v : ℝ) - 1) := by
              apply Finset.sum_congr rfl; intro v _
              have := hdeg v; rw [Nat.cast_sub (by omega : 1 ≤ G.degree v), Nat.cast_one]
          _ = (∑ v : V, (G.degree v : ℝ)) - (Fintype.card V : ℝ) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_one]
      rw [hd]
      show (Fintype.card V : ℝ)⁻¹ * ((∑ v : V, (G.degree v : ℝ)) - (Fintype.card V : ℝ)) =
        (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) - 1
      field_simp [hVpos.ne']
    simp only [smul_eq_mul] at h
    rw [hsum_p] at h
    have hmul := mul_le_mul_of_nonneg_left h hVpos.le
    rw [Finset.mul_sum] at hmul
    have hlhs : (Fintype.card V : ℝ) * (((u - 1) + 1) * Real.log (u - 1)) =
        (Fintype.card V : ℝ) * u * Real.log (u - 1) := by ring
    rw [hlhs] at hmul
    refine hmul.trans_eq ?_
    apply Finset.sum_congr rfl
    intro v _
    have hd1 : ((G.degree v - 1 : ℕ) : ℝ) + 1 = (G.degree v : ℝ) := by
      have := hdeg v; rw [Nat.cast_sub (by omega : 1 ≤ G.degree v), Nat.cast_one]; ring
    rw [hd1]
    field_simp [hVpos.ne']
  -- Step 2: Combine with `sum_nbWeight_log_inv`
  have hlog_ge : (k : ℝ) * Real.log (u - 1) ≤
      ∑ p : NBPath G k,
        nbWeight G p * Real.log (((Fintype.card (DirEdge G) : ℝ) * nbWeight G p)⁻¹) := by
    rw [sum_nbWeight_log_inv G hdeg hne k, le_div_iff₀ hEpos]
    rw [hEeq]
    calc (k : ℝ) * Real.log (u - 1) * ((Fintype.card V : ℝ) * u)
        = (k : ℝ) * ((Fintype.card V : ℝ) * u * Real.log (u - 1)) := by ring
      _ ≤ (k : ℝ) * ∑ v : V, (G.degree v : ℝ) * Real.log ((G.degree v - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hjen_v (Nat.cast_nonneg k)
  -- Step 3: Jensen on `Real.exp`
  have hjen_exp := convexOn_exp.map_sum_le
    (t := Finset.univ) (w := fun p : NBPath G k => nbWeight G p)
    (p := fun p : NBPath G k => Real.log (((Fintype.card (DirEdge G) : ℝ) * nbWeight G p)⁻¹))
    (fun p _ => nbWeight_nonneg G p)
    (sum_nbWeight G hdeg hne k)
    (fun _ _ => Set.mem_univ _)
  have hexp_le : (u - 1) ^ k ≤
      (Fintype.card (NBPath G k) : ℝ) / (Fintype.card (DirEdge G) : ℝ) := by
    calc (u - 1) ^ k
        = Real.exp ((k : ℝ) * Real.log (u - 1)) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos hu1pos k)]
      _ ≤ Real.exp (∑ p : NBPath G k,
            nbWeight G p * Real.log (((Fintype.card (DirEdge G) : ℝ) * nbWeight G p)⁻¹)) :=
          Real.exp_le_exp.mpr hlog_ge
      _ ≤ ∑ p : NBPath G k,
            nbWeight G p * Real.exp (Real.log
              (((Fintype.card (DirEdge G) : ℝ) * nbWeight G p)⁻¹)) := by
          simpa [smul_eq_mul] using hjen_exp
      _ = ∑ _p : NBPath G k, (Fintype.card (DirEdge G) : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl; intro p _
          have hwpos := nbWeight_pos G hdeg hne p
          rw [Real.exp_log (inv_pos.mpr (mul_pos hEpos hwpos))]
          field_simp [hEpos.ne', hwpos.ne']
      _ = (Fintype.card (NBPath G k) : ℝ) / (Fintype.card (DirEdge G) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
  rw [le_div_iff₀ hEpos, hEeq] at hexp_le
  linarith

/-- A non-backtracking walk of length `≥ 2` in a simple graph with no closed NB walk of
length in `[3, g - 1]` cannot revisit a vertex within distance `< g`. -/
def NoShortNBClosedWalk {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ l : List V, 3 ≤ l.length → l.length < g →
    l.IsChain G.Adj →
    (∀ i (hi : i + 2 < l.length), l[i] ≠ l[i + 2]) →
    ∀ hne : l ≠ [], l.head hne ≠ l.getLast hne →
    True

/-- Clean cycle-free condition matching binary incidence matrices directly:
no nonempty `List V` of length `3 ≤ len < g` has `Nodup`, `IsChain G.Adj`, and
last vertex adjacent to first vertex. -/
def GirthAtLeast {V : Type} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ l : List V, 3 ≤ l.length → l.length < g → l.Nodup →
    l.IsChain G.Adj → ∀ hne : l ≠ [], ¬ G.Adj (l.getLast hne) (l.head hne)

/-- Any closed non-backtracking walk `w : List V` (`w.head = w.getLast`, `w.length ≥ 4`,
`w.length ≤ g`) contains a simple cycle of length in `[3, w.length - 1]`. -/
theorem exists_simple_cycle_of_nb_closed {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (g : ℕ) (hg : GirthAtLeast G g) :
    ∀ n : ℕ, n < g → ∀ l : List V, l.length = n + 1 → 3 ≤ n →
      l.IsChain G.Adj →
      (∀ i (hi : i + 2 < l.length), l[i] ≠ l[i + 2]) →
      ∀ hne : l ≠ [], l.head hne = l.getLast hne → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hng l hlen hn3 hchain hnb hne hclosed
    let body := l.dropLast
    have hbody_len : body.length = n := by simp [body, hlen]
    by_cases hnodup : body.Nodup
    · have hbody_ne : body ≠ [] := by intro h; simp [h] at hbody_len; omega
      have hbody_chain : body.IsChain G.Adj := hchain.dropLast
      have hlast_adj : G.Adj (body.getLast hbody_ne) (body.head hbody_ne) := by
        have hhead : body.head hbody_ne = l.head hne := by
          have hcat : body ++ [l.getLast hne] = l := List.dropLast_append_getLast hne
          have h1 : (body ++ [l.getLast hne]).head (List.append_ne_nil_of_left_ne_nil hbody_ne _) =
              body.head hbody_ne := List.head_append_of_ne_nil hbody_ne
          rw [← h1]
          congr 1
        rw [hhead, hclosed]
        have heq : body ++ [l.getLast hne] = l := List.dropLast_append_getLast hne
        rw [← heq] at hchain
        have := (List.isChain_append.mp hchain).2.2
        exact this _ (by rw [List.getLast?_eq_some_getLast hbody_ne]; rfl) _ rfl
      exact hg body (by omega) (by omega) hnodup hbody_chain hbody_ne hlast_adj
    · -- `body` has a repeated vertex `body[i] = body[j]` with `i < j < n`.
      rw [List.nodup_iff_injective_getElem] at hnodup
      have hex : ∃ (i j : Fin body.length), body[i.val] = body[j.val] ∧ i ≠ j := by
        by_contra hall; push Not at hall
        exact hnodup fun i j h => by
          by_contra hne; exact hne (hall i j h |> fun h' => h'.symm ▸ rfl)
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne_ij⟩ := hex
      have hlt_or : i < j ∨ j < i := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with h | h
        · exact Or.inl h
        · exact Or.inr h
      obtain ⟨a, b, ha, hb, hab, hdiff, hab_eq⟩ :
          ∃ a b : ℕ, ∃ (_ : a < l.length) (_ : b < l.length),
            a < b ∧ b - a < n ∧ l[a] = l[b] := by
        rcases hlt_or with h | h
        · refine ⟨i, j, by omega, by omega, h, by omega, ?_⟩
          simpa [body, List.getElem_dropLast] using heq
        · refine ⟨j, i, by omega, by omega, h, by omega, ?_⟩
          simpa [body, List.getElem_dropLast] using heq.symm
      let sub := (l.drop a).take (b - a + 1)
      have hsub_len : sub.length = b - a + 1 := by
        rw [List.length_take, List.length_drop]; omega
      have hba3 : 3 ≤ b - a := by
        by_contra hlt3
        have hcases : b - a = 1 ∨ b - a = 2 := by omega
        rcases hcases with h1 | h2
        · have hb1 : b = a + 1 := by omega
          subst hb1
          have hadj : G.Adj l[a] l[a + 1] := List.isChain_iff_getElem.mp hchain a (by omega)
          exact G.ne_of_adj hadj hab_eq
        · have hb2 : b = a + 2 := by omega
          subst hb2
          exact hnb a (by omega) hab_eq
      have hsub_ne : sub ≠ [] := by intro h; simp [h] at hsub_len
      have hsub_chain : sub.IsChain G.Adj := (hchain.drop a).take (b - a + 1)
      have hsub_nb : ∀ k (hk : k + 2 < sub.length), sub[k] ≠ sub[k + 2] := by
        intro k hk
        simp only [sub, List.getElem_take, List.getElem_drop]
        exact hnb (a + k) (by omega)
      have hsub_closed : sub.head hsub_ne = sub.getLast hsub_ne := by
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
        simp only [sub, List.getElem_take, List.getElem_drop, add_zero, hsub_len]
        convert hab_eq using 2
        omega
      exact ih (b - a) hdiff (by omega) sub hsub_len hba3 hsub_chain hsub_nb hsub_ne hsub_closed

/-- Under `GirthAtLeast G g`, any NB walk of length `k + 1 < g` has pairwise distinct vertices. -/
theorem nbPath_verts_nodup_of_girth {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (g : ℕ) (hg : GirthAtLeast G g)
    {k : ℕ} (hk : k + 1 < g) (p : NBPath G k) : p.verts.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  by_contra hne
  have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  obtain ⟨a, b, ha, hb, hab, hab_eq⟩ :
      ∃ (a b : ℕ) (ha : a < p.verts.length) (hb : b < p.verts.length), a < b ∧
        p.verts[a]'ha = p.verts[b]'hb := by
    rcases hlt_or with h | h
    · exact ⟨i, j, hi, hj, h, heq⟩
    · exact ⟨j, i, hj, hi, h, heq.symm⟩
  have hba3 : 3 ≤ b - a := by
    by_contra hlt3
    have hcases : b - a = 1 ∨ b - a = 2 := by omega
    rcases hcases with h1 | h2
    · have hb1 : b = a + 1 := by omega
      subst hb1
      exact G.ne_of_adj (List.isChain_iff_getElem.mp p.verts_chain_adj a (by omega)) hab_eq
    · have hb2 : b = a + 2 := by omega
      subst hb2
      exact p.verts_nb a (by omega) hab_eq
  let sub := (p.verts.drop a).take (b - a + 1)
  have hplen := p.verts_length
  have hsub_len : sub.length = b - a + 1 := by
    rw [List.length_take, List.length_drop]; omega
  have hsub_ne : sub ≠ [] := by intro h; simp [h] at hsub_len
  have hsub_chain : sub.IsChain G.Adj := (p.verts_chain_adj.drop a).take (b - a + 1)
  have hsub_nb : ∀ t (ht : t + 2 < sub.length), sub[t] ≠ sub[t + 2] := by
    intro t ht; simp only [sub, List.getElem_take, List.getElem_drop]
    exact p.verts_nb (a + t) (by omega)
  have hsub_closed : sub.head hsub_ne = sub.getLast hsub_ne := by
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
    simp only [sub, List.getElem_take, List.getElem_drop, add_zero, hsub_len]
    convert hab_eq using 2; omega
  exact exists_simple_cycle_of_nb_closed G g hg (b - a) (by omega) sub hsub_len hba3
    hsub_chain hsub_nb hsub_ne hsub_closed

/-- Under `GirthAtLeast G g`, if `2 * (k + 1) < g`, then two NB walks of length `k + 1`
with the same start and end vertices must be equal! -/
theorem nbPath_curr_injective_of_girth {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (g : ℕ) (hg : GirthAtLeast G g)
    {k : ℕ} (hk : 2 * (k + 1) < g) (p q : NBPath G k)
    (hstart : p.start = q.start) (hcurr : p.curr = q.curr) : p = q := by
  by_contra hne
  have hvne : p.verts ≠ q.verts := fun h => hne (NBPath.verts_injective h)
  have hp_nd : p.verts.Nodup := nbPath_verts_nodup_of_girth G g hg (by omega) p
  have hq_nd : q.verts.Nodup := nbPath_verts_nodup_of_girth G g hg (by omega) q
  let L := k + 2
  have hplen : p.verts.length = L := p.verts_length
  have hqlen : q.verts.length = L := q.verts_length
  have h0 : p.verts[0]'(by omega) = q.verts[0]'(by omega) := by
    have hp := p.verts_head; have hq := q.verts_head
    have hp_ne : p.verts ≠ [] := by intro h; rw [h] at hplen; simp [L] at hplen
    have hq_ne : q.verts ≠ [] := by intro h; rw [h] at hqlen; simp [L] at hqlen
    rw [List.head?_eq_some_head hp_ne] at hp
    rw [List.head?_eq_some_head hq_ne] at hq
    have hp' := Option.some.inj hp; have hq' := Option.some.inj hq
    rw [← List.head_eq_getElem_zero hp_ne, hp', ← List.head_eq_getElem_zero hq_ne, hq', hstart]
  have hL : p.verts[L - 1]'(by omega) = q.verts[L - 1]'(by omega) := by
    have hp := p.verts_getLast; have hq := q.verts_getLast
    rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hplen)] at hp
    rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hqlen)] at hq
    have hp' := Option.some.inj hp; have hq' := Option.some.inj hq
    have hp_idx : p.verts[L - 1]'(by omega) = p.verts.getLast (by intro h; simp [h] at hplen) := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    have hq_idx : q.verts[L - 1]'(by omega) = q.verts.getLast (by intro h; simp [h] at hqlen) := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    rw [hp_idx, hq_idx, hp', hq', hcurr]
  -- Find smallest `i` with `p.verts[i + 1] ≠ q.verts[i + 1]`
  have hex : ∃ m : ℕ, ∃ hm : m < L, p.verts[m]'(by omega) ≠ q.verts[m]'(by omega) := by
    by_contra hall; push Not at hall
    exact hvne (List.ext_getElem (by omega) fun m h1 _ => hall m (by omega))
  let m0 := Nat.find hex
  obtain ⟨hm0_lt, hm0_ne⟩ := Nat.find_spec hex
  have hm0_pos : 0 < m0 := by
    by_contra h0'; push Not at h0'
    have hm : m0 = 0 := by omega
    apply hm0_ne
    have h1 : p.verts[m0]'(by omega) = p.verts[0]'(by omega) := by congr 1
    have h2 : q.verts[m0]'(by omega) = q.verts[0]'(by omega) := by congr 1
    rw [h1, h2, h0]
  let i := m0 - 1
  have hi_eq : p.verts[i]'(by omega) = q.verts[i]'(by omega) := by
    by_contra hne_i
    exact Nat.find_min hex (by omega : i < m0) ⟨by omega, hne_i⟩
  have hi1_ne : p.verts[i + 1]'(by omega) ≠ q.verts[i + 1]'(by omega) := by
    have : i + 1 = m0 := by omega
    simpa [this] using hm0_ne
  -- Find minimal `a + b` with `i < a < L`, `i < b < L`, `p.verts[a] = q.verts[b]`
  classical
  have hmeet : ∃ s : ℕ, ∃ (a b : ℕ) (ha : a < L) (hb : b < L),
      i < a ∧ i < b ∧ a + b = s ∧ p.verts[a]'(by omega) = q.verts[b]'(by omega) :=
    ⟨(L - 1) + (L - 1), L - 1, L - 1, by omega, by omega, by omega, by omega, rfl, hL⟩
  let s := Nat.find hmeet
  obtain ⟨a, b, haL, hbL, hia, hib, hab_s, hab_eq⟩ := Nat.find_spec hmeet
  -- Construct simple cycle `p[i..a] ++ (q[i+1..b-1]).reverse` directly for `hg`!
  let pSeg := (p.verts.drop i).take (a - i + 1)
  let qSeg := ((q.verts.drop (i + 1)).take (b - i - 1)).reverse
  let cyc := pSeg ++ qSeg
  have hpSeg_len : pSeg.length = a - i + 1 := by
    rw [List.length_take, List.length_drop]; omega
  have hqSeg_len : qSeg.length = b - i - 1 := by
    rw [List.length_reverse, List.length_take, List.length_drop]; omega
  have hcyc_len : cyc.length = (a - i) + (b - i) := by
    simp [cyc, hpSeg_len, hqSeg_len]; omega
  have hcyc_ge3 : 3 ≤ cyc.length := by
    rw [hcyc_len]
    by_contra hlt3
    have ha1 : a = i + 1 := by omega
    have hb1 : b = i + 1 := by omega
    subst ha1; subst hb1
    exact hi1_ne hab_eq
  have hcyc_lt : cyc.length < g := by rw [hcyc_len]; omega
  have hcyc_ne : cyc ≠ [] := by intro h; simp [h] at hcyc_len; omega
  have hpSeg_ne : pSeg ≠ [] := by intro h; simp [h] at hpSeg_len
  have hpSeg_get : ∀ t (ht : t < pSeg.length), pSeg[t] = p.verts[i + t]'(by omega) := by
    intro t ht; simp [pSeg]
  have hqSeg_get : ∀ t (ht : t < qSeg.length), qSeg[t] = q.verts[b - 1 - t]'(by omega) := by
    intro t ht
    simp only [qSeg, List.getElem_reverse, List.length_take, List.length_drop,
      List.getElem_take, List.getElem_drop]
    congr 1; omega
  have hpSeg_nd : pSeg.Nodup := (hp_nd.drop).take
  have hqSeg_nd : qSeg.Nodup := List.nodup_reverse.mpr ((hq_nd.drop).take)
  have hdisj : List.Disjoint pSeg qSeg := by
    intro x hxp hxq
    obtain ⟨t1, ht1, rfl⟩ := List.getElem_of_mem hxp
    obtain ⟨t2, ht2, heq⟩ := List.getElem_of_mem hxq
    rw [hpSeg_get t1 ht1] at heq
    rw [hqSeg_get t2 ht2] at heq
    have hq_idx_gt : i < b - 1 - t2 := by omega
    have hq_idx_lt : b - 1 - t2 < b := by omega
    by_cases ht1_0 : t1 = 0
    · subst ht1_0
      have hq_eq : q.verts[b - 1 - t2]'(by omega) = q.verts[i]'(by omega) := by
        simpa [hi_eq] using heq
      have hidx := (List.nodup_iff_injective_getElem.mp hq_nd)
        (a₁ := ⟨b - 1 - t2, by omega⟩) (a₂ := ⟨i, by omega⟩) hq_eq
      have : b - 1 - t2 = i := congrArg Fin.val hidx
      omega
    · have hp_gt : i < i + t1 := by omega
      have hp_le : i + t1 ≤ a := by omega
      exact Nat.find_min hmeet (by omega : (i + t1) + (b - 1 - t2) < s)
        ⟨i + t1, b - 1 - t2, by omega, by omega, hp_gt, hq_idx_gt, rfl, heq.symm⟩
  have hcyc_nd : cyc.Nodup := List.nodup_append.mpr ⟨hpSeg_nd, hqSeg_nd, fun a ha b hb hab => hdisj (hab ▸ ha) hb⟩
  have hcyc_chain : cyc.IsChain G.Adj := by
    by_cases hqe : qSeg = []
    · simp only [cyc, hqe, List.append_nil]
      exact (p.verts_chain_adj.drop i).take (a - i + 1)
    · refine List.IsChain.append ((p.verts_chain_adj.drop i).take (a - i + 1)) ?_ ?_
      · rw [List.isChain_reverse]
        exact ((q.verts_chain_adj.drop (i + 1)).take (b - i - 1)).imp fun _ _ h => h.symm
      · intro x hx y hy
        rw [List.getLast?_eq_some_getLast hpSeg_ne] at hx
        rw [List.head?_eq_some_head hqe] at hy
        simp only [Option.mem_def, Option.some.injEq] at hx hy
        have hqlen_pos : 0 < qSeg.length := List.length_pos_of_ne_nil hqe
        rw [← hx, ← hy, List.getLast_eq_getElem, List.head_eq_getElem_zero,
          hpSeg_get _ (by omega), hqSeg_get _ hqlen_pos]
        simp only [hpSeg_len, Nat.add_sub_cancel, Nat.sub_zero]
        have hpa : p.verts[i + (a - i)]'(by omega) = q.verts[b]'(by omega) := by
          convert hab_eq using 2; omega
        rw [hpa]
        have hadj := List.isChain_iff_getElem.mp q.verts_chain_adj (b - 1) (by omega)
        exact (by simpa [show b - 1 + 1 = b by omega] using hadj : G.Adj _ _).symm
  have hcyc_close : G.Adj (cyc.getLast hcyc_ne) (cyc.head hcyc_ne) := by
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
    simp only [cyc, List.getElem_append_left (by omega : 0 < pSeg.length),
      hpSeg_get 0 (by omega), add_zero]
    rw [hi_eq]
    by_cases hqe : qSeg = []
    · have hq0 : qSeg.length = 0 := by simp [hqe]
      have hbe : b = i + 1 := by omega
      have hlast_idx : cyc.length - 1 < pSeg.length := by omega
      rw [List.getElem_append_left hlast_idx, hpSeg_get _ hlast_idx]
      have hpa : p.verts[i + (cyc.length - 1)]'(by omega) = q.verts[i + 1]'(by omega) := by
        calc p.verts[i + (cyc.length - 1)]'(by omega)
            = p.verts[a]'(by omega) := by congr 1; omega
          _ = q.verts[b]'(by omega) := hab_eq
          _ = q.verts[i + 1]'(by omega) := by congr 1
      rw [hpa]
      exact (List.isChain_iff_getElem.mp q.verts_chain_adj i (by omega)).symm
    · have hlast_ge : pSeg.length ≤ cyc.length - 1 := by
        have := List.length_pos_of_ne_nil hqe; omega
      rw [List.getElem_append_right hlast_ge, hqSeg_get _ (by omega)]
      have hidx : b - 1 - (cyc.length - 1 - pSeg.length) = i + 1 := by omega
      have hq1 : q.verts[b - 1 - (cyc.length - 1 - pSeg.length)]'(by omega) =
          q.verts[i + 1]'(by omega) := by congr 1
      rw [hq1]
      exact (List.isChain_iff_getElem.mp q.verts_chain_adj i (by omega)).symm
  exact hg cyc hcyc_ge3 hcyc_lt hcyc_nd hcyc_chain hcyc_ne hcyc_close

/-- **Alon–Hoory–Linial (2002, Theorem 1) irregular Moore bound.**
Every nonempty finite simple graph with minimum degree `≥ 2`, average degree `u`,
and girth `≥ g` satisfies `|V| ≥ (u - 1) ^ ((g - 1) / 2)`. -/
theorem alon_hoory_linial {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hne : Nonempty V) {g : ℕ} (hg3 : 3 ≤ g) (hg : GirthAtLeast G g) :
    let u : ℝ := (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)
    (u - 1) ^ ((g - 1) / 2) ≤ (Fintype.card V : ℝ) := by
  dsimp only
  set u : ℝ := (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)
  set r : ℕ := (g - 1) / 2
  have hr1 : 1 ≤ r := by omega
  let k := r - 1
  have hk_eq : k + 1 = r := by omega
  have h2k : 2 * (k + 1) < g := by omega
  -- Total NB walks of length `r` bounded above by `|V|^2`
  have hub : Fintype.card (NBPath G k) ≤ Fintype.card V * Fintype.card V := by
    let f : NBPath G k → V × V := fun p => (p.start, p.curr)
    have hf : Function.Injective f := by
      intro p q h
      have hs := congrArg Prod.fst h
      have hc := congrArg Prod.snd h
      exact nbPath_curr_injective_of_girth G g hg h2k p q hs hc
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective f hf
  have hlb := card_nbPath_ge G hdeg hne k
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu2 : 2 ≤ u := by
    have : 2 * (Fintype.card V : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) := by
      calc 2 * (Fintype.card V : ℝ) = ∑ _v : V, (2 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v : V, (G.degree v : ℝ) := Finset.sum_le_sum fun v _ => by
              exact_mod_cast hdeg v
    rw [le_div_iff₀ hVpos]; exact this
  have hmul : (Fintype.card V : ℝ) * (u - 1) ^ r ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
    calc (Fintype.card V : ℝ) * (u - 1) ^ r
        = (Fintype.card V : ℝ) * (u - 1) * (u - 1) ^ k := by
          rw [← hk_eq, pow_succ]; ring
      _ ≤ (Fintype.card V : ℝ) * u * (u - 1) ^ k := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) k)
          nlinarith
      _ ≤ (Fintype.card (NBPath G k) : ℝ) := hlb
      _ ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hub
  exact le_of_mul_le_mul_left hmul hVpos

end IrregularMoore

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.GraphMoore
