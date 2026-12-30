import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ENat.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Core Definitions for Coded Caching Subpacketization Bounds

Defines placement delivery arrays (PDAs), the minimum subpacketization function
`FStar`, Ruzsa–Szemerédi graphs (`RSGraph`), bipartite induced-matching graphs
(`BipartiteInducedMatchingGraph`), and basic information-theoretic quantities.
-/

namespace InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds

open scoped BigOperators

/-- Asymptotic uncoded-placement rate boundary `c₀(γ) = (1 - γ) / γ`. -/
noncomputable def c0 (γ : ℝ) : ℝ := (1 - γ) / γ

/-- Finite-`K` Maddah-Ali–Niesen rate `R_MAN(K, γ) = K(1 - γ) / (1 + Kγ)`. -/
noncomputable def Rman (K : ℕ) (γ : ℝ) : ℝ :=
  (K : ℝ) * (1 - γ) / (1 + (K : ℝ) * γ)

/-- Binary entropy in nats `h(x) = -x log x - (1 - x) log (1 - x)` (with `0 log 0 = 0`). -/
noncomputable def hNat (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- Binary entropy in bits `h₂(x) = h(x) / log 2`. -/
noncomputable def h2 (x : ℝ) : ℝ := hNat x / Real.log 2

lemma hNat_symm (x : ℝ) : hNat (1 - x) = hNat x := by
  unfold hNat
  have : 1 - (1 - x) = x := by ring
  rw [this]
  ring

lemma h2_symm (x : ℝ) : h2 (1 - x) = h2 x := by
  unfold h2
  rw [hNat_symm]

lemma hNat_zero : hNat 0 = 0 := by
  simp [hNat]

lemma hNat_one : hNat 1 = 0 := by
  simp [hNat]

/-- Definition 1: A `(K, F, Z, S)` placement delivery array (PDA).
`entry j k = none` represents `*` and `entry j k = some s` represents symbol `s ∈ [S]`. -/
structure PDA (K F Z S : ℕ) where
  hK : 0 < K
  hF : 0 < F
  hS : 0 < S
  hZ : Z < F
  entry : Fin F → Fin K → Option (Fin S)
  surj : ∀ s : Fin S, ∃ j k, entry j k = some s
  c1 : ∀ k : Fin K, (Finset.univ.filter fun j => entry j k = none).card = Z
  c2 : ∀ j₁ k₁ j₂ k₂ s,
    (j₁, k₁) ≠ (j₂, k₂) →
    entry j₁ k₁ = some s →
    entry j₂ k₂ = some s →
    j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ entry j₁ k₂ = none ∧ entry j₂ k₁ = none

/-- Existence of a `(K, F, Z, S)` PDA with cache ratio `Z/F ≤ γ` and rate `S/F ≤ c`. -/
def HasPDA (γ c : ℝ) (K F : ℕ) : Prop :=
  0 < F ∧ ∃ Z S, Nonempty (PDA K F Z S) ∧ (Z : ℝ) / F ≤ γ ∧ (S : ℝ) / F ≤ c

/-- Minimum subpacketization `F*_{γ, c}(K) ∈ ℕ ∪ {∞}`. -/
noncomputable def FStar (γ c : ℝ) (K : ℕ) : ENat :=
  sInf { f : ENat | ∃ F : ℕ, f = (F : ENat) ∧ HasPDA γ c K F }

lemma FStar_le_of_hasPDA {γ c : ℝ} {K F : ℕ} (h : HasPDA γ c K F) :
    FStar γ c K ≤ (F : ENat) :=
  sInf_le ⟨F, rfl, h⟩

lemma le_FStar_of_forall {γ c : ℝ} {K : ℕ} {b : ENat}
    (h : ∀ F : ℕ, HasPDA γ c K F → b ≤ (F : ENat)) :
    b ≤ FStar γ c K := by
  apply le_sInf
  rintro _ ⟨F, rfl, hF⟩
  exact h F hF

lemma FStar_eq_top_of_not_exists {γ c : ℝ} {K : ℕ}
    (h : ∀ F : ℕ, ¬ HasPDA γ c K F) :
    FStar γ c K = ⊤ := by
  apply eq_top_iff.mpr
  apply le_FStar_of_forall
  intro F hF
  exact (h F hF).elim

lemma exists_hasPDA_of_FStar_ne_top {γ c : ℝ} {K : ℕ} (hne : FStar γ c K ≠ ⊤) :
    ∃ F : ℕ, FStar γ c K = (F : ENat) ∧ HasPDA γ c K F := by
  classical
  have hex : ∃ F : ℕ, HasPDA γ c K F := by
    by_contra hall
    push_neg at hall
    exact hne (FStar_eq_top_of_not_exists hall)
  let F₀ := Nat.find hex
  have hF₀ : HasPDA γ c K F₀ := Nat.find_spec hex
  refine ⟨F₀, ?_, hF₀⟩
  apply le_antisymm
  · exact FStar_le_of_hasPDA hF₀
  · apply le_FStar_of_forall
    intro F hF
    exact ENat.coe_le_coe.mpr (Nat.find_min' hex hF)

/-- Definition 2: An `(r, t)`-Ruzsa–Szemerédi (RS) graph on vertex type `V`. -/
structure RSGraph (V : Type*) [Fintype V] [DecidableEq V] (r t : ℕ) where
  hr : 0 < r
  ht : 0 < t
  G : SimpleGraph V
  matchings : Fin t → Finset (Sym2 V)
  mem_iff : ∀ u v, G.Adj u v ↔ ∃ i, s(u, v) ∈ matchings i
  disjoint : Pairwise fun i j => Disjoint (matchings i) (matchings j)
  card_eq : ∀ i, (matchings i).card = r
  is_matching : ∀ i, ∀ e₁ ∈ matchings i, ∀ e₂ ∈ matchings i,
    e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂
  is_induced : ∀ i, ∀ e₁ ∈ matchings i, ∀ e₂ ∈ matchings i,
    ∀ u ∈ e₁, ∀ v ∈ e₂, G.Adj u v → s(u, v) ∈ matchings i

/-- A bipartite graph on `X ⊕ Y` whose edge set decomposes into `K` edge-disjoint
induced matchings (possibly of unequal sizes or empty, as in Section 4). -/
structure BipartiteInducedMatchingGraph (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (K : ℕ) where
  matchings : Fin K → Finset (X × Y)
  disjoint : Pairwise fun i j => Disjoint (matchings i) (matchings j)
  left_unique : ∀ i x y₁ y₂, (x, y₁) ∈ matchings i → (x, y₂) ∈ matchings i → y₁ = y₂
  right_unique : ∀ i x₁ x₂ y, (x₁, y) ∈ matchings i → (x₂, y) ∈ matchings i → x₁ = x₂
  induced : ∀ i j x₁ y₁ x₂ y₂,
    (x₁, y₁) ∈ matchings i → (x₂, y₂) ∈ matchings i → (x₁, y₂) ∈ matchings j → j = i

/-- A bipartite `(r, t)`-RS graph on bipartition `(X, Y)`: every matching has size `r > 0`
and `t > 0`. -/
structure BipartiteRSGraph (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (r t : ℕ) extends BipartiteInducedMatchingGraph X Y t where
  hr : 0 < r
  ht : 0 < t
  card_eq : ∀ i, (matchings i).card = r

namespace BipartiteInducedMatchingGraph

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {K : ℕ}

/-- Total edge set `E ⊆ X × Y`. -/
def edgeSet (H : BipartiteInducedMatchingGraph X Y K) : Finset (X × Y) :=
  Finset.univ.biUnion H.matchings

lemma mem_edgeSet (H : BipartiteInducedMatchingGraph X Y K) {e : X × Y} :
    e ∈ H.edgeSet ↔ ∃ i, e ∈ H.matchings i := by
  simp [edgeSet]

lemma card_edgeSet (H : BipartiteInducedMatchingGraph X Y K) :
    H.edgeSet.card = ∑ i : Fin K, (H.matchings i).card := by
  unfold edgeSet
  exact Finset.card_biUnion fun i _ j _ hij => H.disjoint hij

/-- Underlying simple graph on `X ⊕ Y`. -/
def toSimpleGraph (H : BipartiteInducedMatchingGraph X Y K) : SimpleGraph (X ⊕ Y) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr y => (x, y) ∈ H.edgeSet
    | Sum.inr y, Sum.inl x => (x, y) ∈ H.edgeSet
    | _, _ => False
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simpa using h⟩
  loopless := ⟨fun u h => by
    cases u <;> exact h⟩

end BipartiteInducedMatchingGraph

namespace BipartiteRSGraph

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {r t : ℕ}

/-- Every bipartite `(r, t)`-RS graph is an `(r, t)`-RS graph on `X ⊕ Y`. -/
def toRSGraph (H : BipartiteRSGraph X Y r t) : RSGraph (X ⊕ Y) r t where
  hr := H.hr
  ht := H.ht
  G := H.toSimpleGraph
  matchings i := (H.matchings i).image (fun p => s(Sum.inl p.1, Sum.inr p.2))
  mem_iff u v := by
    cases u with
    | inl x =>
      cases v with
      | inl x' =>
        simp [BipartiteInducedMatchingGraph.toSimpleGraph]
      | inr y =>
        simp only [BipartiteInducedMatchingGraph.toSimpleGraph,
          BipartiteInducedMatchingGraph.mem_edgeSet, Finset.mem_image, Sym2.eq_iff,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i, (x, y), hi, rfl, rfl⟩
        · rintro ⟨i, ⟨x', y'⟩, hi, rfl, rfl⟩
          exact ⟨i, hi⟩
    | inr y =>
      cases v with
      | inl x =>
        simp only [BipartiteInducedMatchingGraph.toSimpleGraph,
          BipartiteInducedMatchingGraph.mem_edgeSet, Finset.mem_image, Sym2.eq_iff,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_or]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i, (x, y), hi, rfl, rfl⟩
        · rintro ⟨i, ⟨x', y'⟩, hi, rfl, rfl⟩
          exact ⟨i, hi⟩
      | inr y' =>
        simp [BipartiteInducedMatchingGraph.toSimpleGraph]
  disjoint i j hij := by
    dsimp only
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨⟨x₁, y₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨x₂, y₂⟩, h₂, hEq⟩
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact Finset.disjoint_left.mp (H.disjoint hij) h₁ h₂
  card_eq i := by
    rw [Finset.card_image_of_injective]
    · exact H.card_eq i
    · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
      simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      rfl
  is_matching i e₁ he₁ e₂ he₂ hne v hv₁ hv₂ := by
    rcases Finset.mem_image.mp he₁ with ⟨⟨x₁, y₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨x₂, y₂⟩, h₂, rfl⟩
    simp only [Sym2.mem_iff] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
    · cases h
      have := H.left_unique i x₁ y₁ y₂ h₁ h₂
      subst this
      exact hne rfl
    · cases h
    · cases h
    · cases h
      have := H.right_unique i x₁ x₂ y₁ h₁ h₂
      subst this
      exact hne rfl
  is_induced i e₁ he₁ e₂ he₂ u hu v hv hadj := by
    rcases Finset.mem_image.mp he₁ with ⟨⟨x₁, y₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨x₂, y₂⟩, h₂, rfl⟩
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim hadj
    · rw [BipartiteInducedMatchingGraph.toSimpleGraph] at hadj
      rcases H.mem_edgeSet.mp hadj with ⟨j, hj⟩
      have hji := H.induced i j x₁ y₁ x₂ y₂ h₁ h₂ hj
      subst hji
      exact Finset.mem_image.mpr ⟨(x₁, y₂), hj, rfl⟩
    · rw [BipartiteInducedMatchingGraph.toSimpleGraph] at hadj
      rcases H.mem_edgeSet.mp hadj with ⟨j, hj⟩
      have hji := H.induced i j x₂ y₂ x₁ y₁ h₂ h₁ hj
      subst hji
      exact Finset.mem_image.mpr ⟨(x₂, y₁), hj, Sym2.eq_swap⟩
    · exact False.elim hadj

end BipartiteRSGraph

end InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds
