import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.Uniform
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Kneser
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# Basic facts about Kneser graphs

* `α(KG(n,k)) = C(n-1,k-1)` for `n ≥ 2k ≥ 2` (Erdős–Ko–Rado, from Mathlib, plus a star);
* `α(KG(n,k)ᶜ) = ⌊n/k⌋` (pairwise disjoint `k`-sets);
* the complement of a vertex-transitive graph is vertex-transitive;
* set representations over any small ground type embed into `KG(n,k)`.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
  (KneserVertices kneserGraph VertexTransitive kneser_vertexTransitive)
open InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
  (kneserGraph_card kneserGraph_nonempty kneserStar kneserStar_card kneserStar_independent
    mem_kneserStar)
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

theorem kneser_adj_iff {n k : ℕ} (hk : 0 < k) (x y : KneserVertices n k) :
    (kneserGraph n k).Adj x y ↔ Disjoint x.val y.val := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  have hz : x.val = ∅ := disjoint_self.mp h
  have hc := congrArg Finset.card hz
  rw [x.property, Finset.card_empty] at hc
  omega

theorem vertexTransitive_compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : VertexTransitive G) : VertexTransitive Gᶜ := by
  intro v w
  obtain ⟨e, he⟩ := hG v w
  refine ⟨⟨e.toEquiv, fun {a b} => ?_⟩, he⟩
  simp only [SimpleGraph.compl_adj]
  change (e a ≠ e b ∧ ¬ G.Adj (e a) (e b)) ↔ (a ≠ b ∧ ¬ G.Adj a b)
  rw [e.map_adj_iff, e.injective.ne_iff]

/-- **Erdős–Ko–Rado** in graph form: `α(KG(n,k)) = C(n-1,k-1)` for `n ≥ 2k ≥ 2`. -/
theorem indepNumber_kneser {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) :
    indepNumber (kneserGraph n k) = (n - 1).choose (k - 1) := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := exists_indepSet_card_eq_indepNumber (kneserGraph n k)
    rw [← hc]
    let 𝒜 : Finset (Finset (Fin n)) := S.map (Function.Embedding.subtype _)
    have hI : (𝒜 : Set (Finset (Fin n))).Intersecting := by
      intro a ha b hb hab
      simp only [𝒜, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coe_subtype] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact hS x hx y hy ((kneser_adj_iff hk x y).2 hab)
    have hsz : (𝒜 : Set (Finset (Fin n))).Sized k := by
      intro a ha
      simp only [𝒜, Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coe_subtype] at ha
      obtain ⟨x, -, rfl⟩ := ha
      exact x.property
    have h := Finset.erdos_ko_rado hI hsz (by omega)
    simpa [𝒜] using h
  · have hn0 : 0 < n := by omega
    let a : Fin n := ⟨0, hn0⟩
    have h := card_le_indepNumber (G := kneserGraph n k) (S := kneserStar k a)
      (fun x hx y hy => kneserStar_independent a x hx y hy)
    rwa [kneserStar_card hk] at h

/-- Independent sets of the complement are pairwise disjoint families. -/
theorem card_le_of_compl_indep {n k : ℕ} (hk : 0 < k) {S : Finset (KneserVertices n k)}
    (hS : IsIndepSet (kneserGraph n k)ᶜ S) : S.card * k ≤ n := by
  classical
  have hdisj : (S : Set (KneserVertices n k)).PairwiseDisjoint (fun x => x.val) := by
    intro x hx y hy hxy
    have h := hS x hx y hy
    simp only [SimpleGraph.compl_adj, not_and, not_not] at h
    exact (kneser_adj_iff hk x y).1 (h hxy)
  have hcard := Finset.card_biUnion hdisj
  have hle : (S.biUnion fun x => x.val).card ≤ n := by
    simpa using Finset.card_le_univ (S.biUnion fun x => x.val)
  rw [hcard] at hle
  have hs : ∑ x ∈ S, x.val.card = S.card * k := by
    rw [Finset.sum_congr rfl fun x _ => x.property]; simp
  rw [hs] at hle
  exact hle

/-- The embedding `j ↦ ik + j` of `[k]` into `[n]`. -/
def blockEmb {n k : ℕ} (i : ℕ) (hi : (i + 1) * k ≤ n) : Fin k ↪ Fin n :=
  ⟨fun j => ⟨i * k + j.val, by have := j.isLt; rw [add_mul, one_mul] at hi; omega⟩,
    fun a b h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega)⟩

/-- The `i`-th consecutive block `{ik, …, ik+k-1}` of `[n]`. -/
def kneserBlock {n k : ℕ} (i : ℕ) (hi : (i + 1) * k ≤ n) : KneserVertices n k :=
  ⟨(Finset.univ : Finset (Fin k)).map (blockEmb i hi), by simp⟩

theorem mem_kneserBlock {n k i : ℕ} {hi : (i + 1) * k ≤ n} {a : Fin n} :
    a ∈ (kneserBlock i hi).val ↔ i * k ≤ a.val ∧ a.val < i * k + k := by
  simp only [kneserBlock, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    change i * k ≤ i * k + j.val ∧ i * k + j.val < i * k + k
    exact ⟨Nat.le_add_right _ _, by have := j.isLt; omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨a.val - i * k, by omega⟩, Fin.ext ?_⟩
    change i * k + (a.val - i * k) = a.val
    omega

theorem block_bound {n k : ℕ} (i : Fin (n / k)) : (i.val + 1) * k ≤ n :=
  le_trans (Nat.mul_le_mul_right k i.isLt) (Nat.div_mul_le_self n k)

theorem kneserBlock_disjoint {n k : ℕ} {i j : ℕ} (hi : (i + 1) * k ≤ n)
    (hj : (j + 1) * k ≤ n) (hij : i < j) :
    Disjoint (kneserBlock i hi).val (kneserBlock j hj).val := by
  refine Finset.disjoint_left.2 fun a ha hb => ?_
  have h1 := mem_kneserBlock.1 ha
  have h2 := mem_kneserBlock.1 hb
  have hmul : (i + 1) * k ≤ j * k := Nat.mul_le_mul_right _ hij
  rw [add_mul, one_mul] at hmul
  exact absurd (lt_of_lt_of_le h1.2 (le_trans hmul h2.1)) (lt_irrefl _)

/-- `α(KG(n,k)ᶜ) = ⌊n/k⌋`. -/
theorem indepNumber_kneser_compl {n k : ℕ} (hk : 0 < k) :
    indepNumber (kneserGraph n k)ᶜ = n / k := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := exists_indepSet_card_eq_indepNumber (kneserGraph n k)ᶜ
    rw [← hc]
    exact (Nat.le_div_iff_mul_le hk).2 (card_le_of_compl_indep hk hS)
  · let f : Fin (n / k) → KneserVertices n k := fun i => kneserBlock i.val (block_bound i)
    have hdis : ∀ i j : Fin (n / k), i ≠ j → Disjoint (f i).val (f j).val := by
      intro i j hij
      have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
      rcases Nat.lt_or_gt_of_ne hij' with hlt | hlt
      · exact kneserBlock_disjoint _ _ hlt
      · exact (kneserBlock_disjoint _ _ hlt).symm
    have hf : Function.Injective f := by
      intro i j h
      by_contra hij
      have hd := hdis i j hij
      rw [h, disjoint_self, Finset.bot_eq_empty] at hd
      have hc := congrArg Finset.card hd
      rw [(f j).property, Finset.card_empty] at hc
      omega
    have hS : IsIndepSet (kneserGraph n k)ᶜ (Finset.univ.image f) := by
      intro x hx y hy hadj
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      have hadj' := (SimpleGraph.compl_adj _ _ _).1 hadj
      have hne : i ≠ j := fun e => hadj'.1 (by rw [e])
      exact hadj'.2 ((kneser_adj_iff hk _ _).2 (hdis i j hne))
    have h := card_le_indepNumber hS
    rwa [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at h

/-! ## Set representations -/

/-- A `k`-uniform set representation of `J` over a ground type `β` with at most `n`
elements yields an induced embedding of `J` into `KG(n,k)`. -/
noncomputable def kneserEmbeddingOfRep {W β : Type*} [Fintype W] [Fintype β] [DecidableEq β]
    {J : SimpleGraph W} {n k : ℕ} (hk : 0 < k) (hβ : Fintype.card β ≤ n)
    (A : W → Finset β) (hcard : ∀ w, (A w).card = k) (hinj : Function.Injective A)
    (hadj : ∀ u v, J.Adj u v ↔ Disjoint (A u) (A v)) :
    InducedEmbedding J (kneserGraph n k) where
  toFun w :=
    ⟨(A w).map ((Fintype.equivFin β).toEmbedding.trans (Fin.castLEEmb hβ)), by
      rw [Finset.card_map, hcard]⟩
  inj u v h := by
    apply hinj
    have := congrArg Subtype.val h
    exact Finset.map_injective _ this
  adj_iff u v := by
    rw [kneser_adj_iff hk, hadj]
    simp only [Finset.disjoint_map]

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
