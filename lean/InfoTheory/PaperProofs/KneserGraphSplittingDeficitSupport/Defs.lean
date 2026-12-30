import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.PackingEntropy
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.OneSided
import InfoTheory.Bridge.Mathlib

/-!
# Graph-entropy splitting deficit and the imperfection ratio

Definitions for the Kneser-graph splitting-deficit paper:

* `qstab G` is the clique-constrained fractional stable-set polytope `QSTAB(G)`;
* `impRatio G` is the bilinear form `max {x · y : x ∈ QSTAB(G), y ∈ QSTAB(Ḡ)}` of the
  Gerke–McDiarmid imperfection ratio;
* `deficitAt G P = H(G,P) + H(Ḡ,P) - H(P)` with Körner's graph entropy from the core
  library, and `splittingDeficit G` is its supremum over all source laws.

The basic order facts about `impRatio` (bounds, complement symmetry, monotonicity under
induced embeddings, and the uniform lower bound `|V|/(αω)`) are proved here.
-/

open InfoTheory InfoTheory.Known
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

section Basic

variable {V : Type*} [Fintype V]

/-- The clique-constrained fractional stable-set polytope `QSTAB(G)`: nonnegative vectors
whose sum over every clique of `G` is at most one. -/
def qstab (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, x v ≤ 1}

/-- The values of the bilinear form `x · y` over `QSTAB(G) × QSTAB(Ḡ)`. -/
def impValues (G : SimpleGraph V) : Set ℝ :=
  {t | ∃ x ∈ qstab G, ∃ y ∈ qstab Gᶜ, t = ∑ v, x v * y v}

/-- The imperfection ratio in its bilinear form
`imp(G) = max {x · y : x ∈ QSTAB(G), y ∈ QSTAB(Ḡ)}`
(Gerke and McDiarmid, J. Combin. Theory Ser. B 83 (2001), Theorem 2.1, eq. (4)). -/
noncomputable def impRatio (G : SimpleGraph V) : ℝ := sSup (impValues G)

theorem qstab_nonneg {G : SimpleGraph V} {x : V → ℝ} (hx : x ∈ qstab G) (v : V) :
    0 ≤ x v := hx.1 v

theorem qstab_le_one {G : SimpleGraph V} {x : V → ℝ} (hx : x ∈ qstab G) (v : V) :
    x v ≤ 1 := by
  have h := hx.2 {v} (by simp)
  simpa using h

theorem zero_mem_qstab (G : SimpleGraph V) : (0 : V → ℝ) ∈ qstab G :=
  ⟨fun _ => le_rfl, fun K _ => by simp⟩

theorem impValues_nonempty (G : SimpleGraph V) : (impValues G).Nonempty :=
  ⟨0, 0, zero_mem_qstab G, 0, zero_mem_qstab _, by simp⟩

theorem impValues_bddAbove (G : SimpleGraph V) : BddAbove (impValues G) := by
  refine ⟨Fintype.card V, ?_⟩
  rintro t ⟨x, hx, y, hy, rfl⟩
  calc ∑ v, x v * y v ≤ ∑ _v : V, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ => by
          have h1 := qstab_le_one hx v
          have h2 := qstab_le_one hy v
          nlinarith [qstab_nonneg hx v, qstab_nonneg hy v]
    _ = Fintype.card V := by simp

theorem dot_le_impRatio {G : SimpleGraph V} {x y : V → ℝ} (hx : x ∈ qstab G)
    (hy : y ∈ qstab Gᶜ) : ∑ v, x v * y v ≤ impRatio G :=
  le_csSup (impValues_bddAbove G) ⟨x, hx, y, hy, rfl⟩

theorem impRatio_le_of_forall {G : SimpleGraph V} {b : ℝ}
    (h : ∀ x ∈ qstab G, ∀ y ∈ qstab Gᶜ, ∑ v, x v * y v ≤ b) : impRatio G ≤ b :=
  csSup_le (impValues_nonempty G) (by rintro t ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy)

theorem impRatio_compl (G : SimpleGraph V) : impRatio Gᶜ = impRatio G := by
  apply le_antisymm
  · refine impRatio_le_of_forall fun x hx y hy => ?_
    rw [compl_compl] at hy
    calc ∑ v, x v * y v = ∑ v, y v * x v := by simp [mul_comm]
      _ ≤ impRatio G := dot_le_impRatio hy hx
  · refine impRatio_le_of_forall fun x hx y hy => ?_
    have hx' : x ∈ qstab Gᶜᶜ := by rwa [compl_compl]
    calc ∑ v, x v * y v = ∑ v, y v * x v := by simp [mul_comm]
      _ ≤ impRatio Gᶜ := dot_le_impRatio hy hx'

/-- The coordinate vector of a vertex lies in every `QSTAB`. -/
theorem single_mem_qstab [DecidableEq V] (G : SimpleGraph V) (v : V) :
    (Pi.single v 1 : V → ℝ) ∈ qstab G := by
  refine ⟨fun w => ?_, fun K _ => ?_⟩
  · by_cases h : w = v
    · subst h; simp
    · simp [Pi.single_apply, h]
  · calc ∑ w ∈ K, (Pi.single v 1 : V → ℝ) w ≤ ∑ w, (Pi.single v 1 : V → ℝ) w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
            (fun w _ _ => by by_cases h : w = v <;> simp [Pi.single_apply, h])
      _ = 1 := by simp

theorem one_le_impRatio [Nonempty V] (G : SimpleGraph V) : 1 ≤ impRatio G := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := dot_le_impRatio (single_mem_qstab G v) (single_mem_qstab Gᶜ v)
  have hs : ∑ w, (Pi.single v 1 : V → ℝ) w * (Pi.single v 1 : V → ℝ) w = 1 := by
    rw [Finset.sum_eq_single v (fun w _ hw => by simp [Pi.single_apply, hw]) (by simp)]
    simp
  linarith

theorem impRatio_pos [Nonempty V] (G : SimpleGraph V) : 0 < impRatio G :=
  lt_of_lt_of_le one_pos (one_le_impRatio G)

/-- **Uniform lower bound.** If every clique of `G` has at most `w` vertices and every
independent set of `G` has at most `a` vertices, then `imp(G) ≥ |V|/(a w)`. -/
theorem card_div_le_impRatio (G : SimpleGraph V) {a w : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hclique : ∀ K : Finset V, G.IsClique (K : Set V) → (K.card : ℝ) ≤ w)
    (hindep : ∀ S : Finset V, Gᶜ.IsClique (S : Set V) → (S.card : ℝ) ≤ a) :
    (Fintype.card V : ℝ) / (a * w) ≤ impRatio G := by
  have hx : (fun _ : V => 1 / w) ∈ qstab G := by
    refine ⟨fun _ => by positivity, fun K hK => ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one hw]
    exact hclique K hK
  have hy : (fun _ : V => 1 / a) ∈ qstab Gᶜ := by
    refine ⟨fun _ => by positivity, fun K hK => ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one ha]
    exact hindep K hK
  have h := dot_le_impRatio hx hy
  have he : ∑ _v : V, 1 / w * (1 / a) = (Fintype.card V : ℝ) / (a * w) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  linarith

end Basic

section Embedding

variable {V W : Type*} [Fintype V] [Fintype W]

/-- An induced embedding of `H` into `G`: an injective vertex map preserving and
reflecting adjacency. -/
structure InducedEmbedding (H : SimpleGraph W) (G : SimpleGraph V) where
  toFun : W → V
  inj : Function.Injective toFun
  adj_iff : ∀ a b, H.Adj a b ↔ G.Adj (toFun a) (toFun b)

/-- Compose an induced embedding with another. -/
def InducedEmbedding.comp {U : Type*} [Fintype U] {F : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} (e₂ : InducedEmbedding H G) (e₁ : InducedEmbedding F H) :
    InducedEmbedding F G where
  toFun := e₂.toFun ∘ e₁.toFun
  inj := e₂.inj.comp e₁.inj
  adj_iff a b := (e₁.adj_iff a b).trans (e₂.adj_iff _ _)

/-- A graph isomorphism is an induced embedding. -/
def InducedEmbedding.ofIso {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
    InducedEmbedding H G where
  toFun := e
  inj := e.injective
  adj_iff a b := e.map_adj_iff.symm

/-- Zero padding of a vector along an injective map. -/
noncomputable def padVec (f : W → V) (x : W → ℝ) : V → ℝ := Function.extend f x 0

theorem padVec_apply {f : W → V} (hf : Function.Injective f) (x : W → ℝ) (a : W) :
    padVec f x (f a) = x a := hf.extend_apply _ _ _

theorem padVec_of_not_mem {f : W → V} (x : W → ℝ) {v : V} (hv : v ∉ Set.range f) :
    padVec f x v = 0 := by
  unfold padVec
  rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hv)]
  rfl

theorem sum_padVec [DecidableEq V] {f : W → V} (hf : Function.Injective f) (g : V → ℝ)
    (hg : ∀ v, v ∉ Set.range f → g v = 0) (K : Finset V) :
    ∑ a ∈ K.preimage f hf.injOn, g (f a) = ∑ v ∈ K, g v :=
  Finset.sum_preimage f K hf.injOn g (fun v _ hv => hg v hv)

theorem padVec_mem_qstab {H : SimpleGraph W} {G : SimpleGraph V}
    (e : InducedEmbedding H G) {x : W → ℝ} (hx : x ∈ qstab H) :
    padVec e.toFun x ∈ qstab G := by
  classical
  refine ⟨fun v => ?_, fun K hK => ?_⟩
  · by_cases hv : v ∈ Set.range e.toFun
    · obtain ⟨a, rfl⟩ := hv
      rw [padVec_apply e.inj]; exact hx.1 a
    · rw [padVec_of_not_mem x hv]
  · rw [← sum_padVec e.inj _ (fun v hv => padVec_of_not_mem x hv) K]
    simp only [padVec_apply e.inj]
    apply hx.2
    intro a ha b hb hab
    simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe] at ha hb
    exact (e.adj_iff a b).2 (hK ha hb (e.inj.ne hab))

/-- The complement of an induced embedding is an induced embedding of complements. -/
def InducedEmbedding.compl {H : SimpleGraph W} {G : SimpleGraph V}
    (e : InducedEmbedding H G) : InducedEmbedding Hᶜ Gᶜ where
  toFun := e.toFun
  inj := e.inj
  adj_iff a b := by
    simp only [SimpleGraph.compl_adj, e.adj_iff, e.inj.ne_iff]

/-- **Monotonicity (Proposition 1(3), imperfection-ratio form).** -/
theorem impRatio_le_of_embedding {H : SimpleGraph W} {G : SimpleGraph V}
    (e : InducedEmbedding H G) : impRatio H ≤ impRatio G := by
  classical
  refine impRatio_le_of_forall fun x hx y hy => ?_
  have hx' := padVec_mem_qstab e hx
  have hy' := padVec_mem_qstab e.compl hy
  have h := dot_le_impRatio hx' hy'
  have hsum : ∑ v, padVec e.toFun x v * padVec e.toFun y v = ∑ a, x a * y a := by
    rw [← sum_padVec e.inj (fun v => padVec e.toFun x v * padVec e.toFun y v)
      (fun v hv => by simp [padVec_of_not_mem x hv]) Finset.univ]
    simp only [padVec_apply e.inj]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  change ∑ v, padVec e.toFun x v * padVec e.toFun y v ≤ impRatio G at h
  linarith

end Embedding

section Deficit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The splitting deficit `D_G(P) = H(G,P) + H(Ḡ,P) - H(P)` (bits). -/
noncomputable def deficitAt (G : SimpleGraph V) (P : ProbDist V) : ℝ :=
  kornerGraphEntropy G P + kornerGraphEntropy Gᶜ P - shannonEntropy P

/-- The worst-case splitting deficit `Δ(G) = sup_P D_G(P)`. -/
noncomputable def splittingDeficit (G : SimpleGraph V) : ℝ :=
  sSup (Set.range (deficitAt G))

end Deficit

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
