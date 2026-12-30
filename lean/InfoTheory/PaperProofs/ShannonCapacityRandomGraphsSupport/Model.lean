import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Janson
import InfoTheory.Known.ZeroError
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Data.Sym.Card
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The random graph `G(n,p)` and independent codes in its strong powers

Mathlib's measure `SimpleGraph.binomialRandom` is rewritten as a finite Bernoulli expectation over
sets of vertex pairs.
-/

open scoped BigOperators
open MeasureTheory

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

open InfoTheory InfoTheory.Known

/-- All unordered pairs of distinct vertices. -/
def pairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter fun e => ¬ e.IsDiag

/-- The probability under `G(V,p)` of a graph property. -/
noncomputable def GP (V : Type*) (p : unitInterval) (Q : SimpleGraph V → Prop) : ℝ :=
  (SimpleGraph.binomialRandom V p).real {G | Q G}

/-- "With high probability" for `G(n,p)`: the probability tends to one. -/
def Whp (p : unitInterval) (Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  Filter.Tendsto (fun n : ℕ => GP (Fin n) p (Q n)) Filter.atTop (nhds 1)

/-- The graph with a prescribed set of edges. -/
def graphOf {V : Type*} (X : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (X : Set (Sym2 V))

lemma graphOf_adj {V : Type*} {X : Finset (Sym2 V)} {u v : V} :
    (graphOf X).Adj u v ↔ s(u, v) ∈ X ∧ u ≠ v := by
  simp [graphOf]

section bridge
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma card_pairs : (pairs V).card = (Fintype.card V).choose 2 := by
  rw [← Sym2.card_diagSet_compl, ← Set.toFinset_card]
  congr 1
  ext e
  simp [pairs]

lemma GP_eq (p : unitInterval) (Q : SimpleGraph V → Prop) :
    GP V p Q = Pr (p : ℝ) (pairs V) (fun X => Q (graphOf X)) := by
  classical
  haveI : MeasurableSingletonClass (SimpleGraph V) := ⟨fun G => by
    have h : ({G} : Set (SimpleGraph V)) = SimpleGraph.edgeSet ⁻¹' {G.edgeSet} := by
      ext H; simp
    rw [h]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)⟩
  unfold GP Pr Ex
  have h1 : (SimpleGraph.binomialRandom V p).real {G | Q G} =
      ∑ G ∈ Finset.univ.filter Q, (SimpleGraph.binomialRandom V p).real {G} := by
    rw [sum_measureReal_singleton]
    congr 1
    ext G; simp
  rw [h1, Finset.sum_filter]
  refine Finset.sum_bij' (fun G _ => G.edgeFinset) (fun X _ => graphOf X) ?_ ?_ ?_ ?_ ?_
  · intro G _
    rw [Finset.mem_powerset]
    intro e he
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.not_isDiag_of_mem_edgeFinset he
  · intro X _; exact Finset.mem_univ _
  · intro G _; simp [graphOf]
  · intro X hX
    ext e
    have : e ∈ X → ¬ e.IsDiag := fun h => by
      simpa [pairs] using (Finset.mem_powerset.1 hX) h
    rw [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, graphOf_adj]
      exact ⟨fun h => h.1, fun h => ⟨h, by simpa using this h⟩⟩
  · intro G _
    have hG : graphOf G.edgeFinset = G := by simp [graphOf]
    simp only [hG]
    by_cases hq : Q G
    · rw [ite_eq_left hq, ind_true hq, mul_one, measureReal_def, SimpleGraph.binomialRandom_singleton]
      unfold wt
      rw [card_pairs, Nat.card_eq_fintype_card,
        show G.edgeSet.ncard = G.edgeFinset.card by
          rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]]
      simp
    · rw [ite_eq_right hq, ind_false hq, mul_zero]

lemma GP_nonneg (p : unitInterval) (Q : SimpleGraph V → Prop) : 0 ≤ GP V p Q := measureReal_nonneg

lemma GP_le_one (p : unitInterval) (Q : SimpleGraph V → Prop) : GP V p Q ≤ 1 := by
  rw [GP_eq, Pr, ← Ex_const (p := (p : ℝ)) (g := pairs V) 1]
  exact Ex_mono p.2.1 p.2.2 fun _ _ => ind_le_one _

lemma GP_mono (p : unitInterval) {Q Q' : SimpleGraph V → Prop} (h : ∀ G, Q G → Q' G) :
    GP V p Q ≤ GP V p Q' := by
  rw [GP_eq, GP_eq]; exact Pr_mono p.2.1 p.2.2 fun X _ => h _

lemma GP_not (p : unitInterval) (Q : SimpleGraph V → Prop) :
    GP V p (fun G => ¬ Q G) = 1 - GP V p Q := by
  rw [GP_eq, GP_eq, Pr_not]

lemma GP_exists_le (p : unitInterval) {α : Type*} (s : Finset α)
    (Q : α → SimpleGraph V → Prop) :
    GP V p (fun G => ∃ i ∈ s, Q i G) ≤ ∑ i ∈ s, GP V p (Q i) := by
  simp only [GP_eq]
  exact Pr_exists_le p.2.1 p.2.2 s fun i X => Q i (graphOf X)

lemma GP_or_le (p : unitInterval) (Q Q' : SimpleGraph V → Prop) :
    GP V p (fun G => Q G ∨ Q' G) ≤ GP V p Q + GP V p Q' := by
  have h := GP_exists_le p (Finset.univ : Finset Bool) (fun b G => if b then Q G else Q' G)
  simpa [add_comm, or_comm] using h

end bridge

section whp
variable {p : unitInterval}

lemma Whp.mono {Q Q' : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (h : Whp p Q)
    (hQ : ∀ᶠ n in Filter.atTop, ∀ G, Q n G → Q' n G) : Whp p Q' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (hQ.mono fun _ hn => GP_mono p hn) (Filter.Eventually.of_forall fun _ => GP_le_one p _)

/-- It suffices to bound the failure probability by a null sequence. -/
lemma whp_of_le {Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (b : ℕ → ℝ)
    (hb : Filter.Tendsto b Filter.atTop (nhds 0))
    (h : ∀ᶠ n in Filter.atTop, GP (Fin n) p (fun G => ¬ Q n G) ≤ b n) : Whp p Q := by
  have h1 : Filter.Tendsto (fun n => 1 - b n) Filter.atTop (nhds 1) := by
    simpa using hb.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    (h.mono fun n hn => ?_) (Filter.Eventually.of_forall fun _ => GP_le_one p _)
  rw [GP_not] at hn; linarith

lemma Whp.not_tendsto {Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (h : Whp p Q) :
    Filter.Tendsto (fun n => GP (Fin n) p (fun G => ¬ Q n G)) Filter.atTop (nhds 0) := by
  simp only [GP_not]
  simpa using h.const_sub 1

lemma Whp.and {Q Q' : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (h : Whp p Q) (h' : Whp p Q') :
    Whp p (fun n G => Q n G ∧ Q' n G) := by
  refine whp_of_le _ (by simpa using h.not_tendsto.add h'.not_tendsto)
    (Filter.Eventually.of_forall fun n => ?_)
  refine le_trans (GP_mono p fun G hG => ?_) (GP_or_le p _ _)
  tauto

lemma whp_true : Whp p (fun _ _ => True) := by
  refine whp_of_le (fun _ => 0) tendsto_const_nhds (Filter.Eventually.of_forall fun n => ?_)
  rw [GP_eq, Pr, ← Ex_const (p := (p : ℝ)) (g := pairs (Fin n)) 0]
  exact Ex_mono p.2.1 p.2.2 fun _ _ => by rw [ind_false (by simp)]

lemma whp_forall_lt {Q : ℕ → ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (J : ℕ)
    (h : ∀ j < J, Whp p (Q j)) : Whp p (fun n G => ∀ j < J, Q j n G) := by
  induction J with
  | zero => exact whp_true.mono (Filter.Eventually.of_forall fun n G _ j hj => absurd hj (by simp))
  | succ J ih =>
    refine ((ih fun j hj => h j (by omega)).and (h J (by omega))).mono
      (Filter.Eventually.of_forall fun n G hG j hj => ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact hG.1 j hj
    · exact hG.2

end whp

section words
variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- Two letters are compatible when they are equal or adjacent. -/
def Compat (G : SimpleGraph V) (u v : V) : Prop := u = v ∨ G.Adj u v

omit [DecidableEq V] in
lemma Compat.symm {G : SimpleGraph V} {u v : V} (h : Compat G u v) : Compat G v u :=
  h.imp Eq.symm fun h => h.symm

/-- The set of vertex pairs queried by a pair of words. -/
def query (x y : Fin k → V) : Finset (Sym2 V) :=
  (Finset.univ.filter fun t => x t ≠ y t).image fun t => s(x t, y t)

lemma mem_query {x y : Fin k → V} {e : Sym2 V} :
    e ∈ query x y ↔ ∃ t, x t ≠ y t ∧ s(x t, y t) = e := by
  simp [query]

lemma query_comm (x y : Fin k → V) : query x y = query y x := by
  ext e
  simp only [mem_query]
  exact exists_congr fun t => by rw [ne_comm, Sym2.eq_swap]

lemma card_query_le (x y : Fin k → V) : (query x y).card ≤ k :=
  Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

lemma query_subset_pairs [Fintype V] (x y : Fin k → V) : query x y ⊆ pairs V := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := mem_query.1 he
  simpa [pairs] using ht

/-- Distinct words are adjacent in the strong power exactly when all queried pairs are edges. -/
lemma strongPower_graphOf_adj {X : Finset (Sym2 V)} {x y : Fin k → V} (hxy : x ≠ y) :
    (strongPower (graphOf X) k).Adj x y ↔ query x y ⊆ X := by
  constructor
  · rintro ⟨-, h⟩ e he
    obtain ⟨t, ht, rfl⟩ := mem_query.1 he
    exact (graphOf_adj.1 ((h t).resolve_left ht)).1
  · intro h
    refine ⟨hxy, fun t => ?_⟩
    by_cases ht : x t = y t
    · exact Or.inl ht
    · exact Or.inr (graphOf_adj.2 ⟨h (mem_query.2 ⟨t, ht, rfl⟩), ht⟩)

/-- An independent code: distinct words are incompatible in some coordinate. -/
lemma isIndepSet_iff {G : SimpleGraph V} {C : Finset (Fin k → V)} :
    IsIndepSet (strongPower G k) C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ t, ¬ Compat G (x t) (y t) := by
  constructor
  · intro h x hx y hy hxy
    by_contra! hc
    exact h x hx y hy ⟨hxy, hc⟩
  · intro h x hx y hy hadj
    obtain ⟨t, ht⟩ := h x hx y hy hadj.1
    exact ht (hadj.2 t)

/-- Words that are pairwise compatible on the coordinates in `S` project injectively to an
independent code on the remaining coordinates. -/
lemma card_le_of_compat [Fintype V] {G : SimpleGraph V} {C : Finset (Fin k → V)}
    (hC : IsIndepSet (strongPower G k) C) (S : Finset (Fin k))
    (hS : ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ S, Compat G (x t) (y t)) :
    C.card ≤ indepNumber (strongPower G (k - S.card)) := by
  rw [isIndepSet_iff] at hC
  have hcard : (Sᶜ).card = k - S.card := by simp [Finset.card_compl]
  let φ : Fin (k - S.card) ↪o Fin k := (Sᶜ).orderEmbOfFin hcard
  have hφ : ∀ t, t ∉ S → ∃ i, φ i = t := fun t ht => by
    have : t ∈ Set.range φ := by
      rw [Finset.range_orderEmbOfFin]; simpa using ht
    exact this
  let π : (Fin k → V) → (Fin (k - S.card) → V) := fun x i => x (φ i)
  have hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i, ¬ Compat G (π x i) (π y i) := by
    intro x hx y hy hxy
    obtain ⟨t, ht⟩ := hC x hx y hy hxy
    have htS : t ∉ S := fun h => ht (hS x hx y hy t h)
    obtain ⟨i, rfl⟩ := hφ t htS
    exact ⟨i, ht⟩
  have hinj : Set.InjOn π C := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨i, hi⟩ := hsep x hx y hy hne
    exact hi (Or.inl (congrFun hxy i))
  rw [← Finset.card_image_of_injOn hinj]
  apply card_le_indepNumber
  rw [isIndepSet_iff]
  intro x' hx' y' hy' hne
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
  exact hsep x hx y hy fun h => hne (h ▸ rfl)

end words

/-- Base-two logarithm of the number of vertices. -/
noncomputable def lg (n : ℕ) : ℝ := Real.logb 2 n

lemma one_le_lg {n : ℕ} (hn : 2 ≤ n) : 1 ≤ lg n := by
  unfold lg
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  simpa using (by exact_mod_cast hn : (2 : ℝ) ≤ n)

lemma two_rpow_lg {n : ℕ} (hn : 0 < n) : (2 : ℝ) ^ lg n = n :=
  Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn)

lemma exp_lg {n : ℕ} (hn : 0 < n) : Real.exp (Real.log 2 * lg n) = n := by
  rw [← Real.rpow_def_of_pos (by norm_num)]; exact two_rpow_lg hn

lemma tendsto_lg : Filter.Tendsto lg Filter.atTop Filter.atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- The uniform measure on graphs, `p = 1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
