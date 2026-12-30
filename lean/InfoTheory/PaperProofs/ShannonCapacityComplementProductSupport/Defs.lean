import InfoTheory.Core.ZeroError
import InfoTheory.Known.ZeroError
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Shared Definitions for `shannon-capacity-complement-product`

Core definitions of the subpolynomial scales `T2`, `T3`, generalized Johnson graphs
`J(r,k,D)`, Hamming distance graphs `H(k,q,D)`, modular-intersection graphs `G(r,k,p)`,
induced subgraphs, block-fitting matrices, Eberlein polynomials, Hamming eigenvalues,
binary Krawtchouk eigenvalues, and basic monotonicity lemmas.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known

/-! ## Subpolynomial Scales -/

/-- Logarithmic scale `T_2(N) = √(ln N · ln ln N)`. -/
noncomputable def T2 (N : ℕ) : ℝ :=
  Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))

/-- Logarithmic scale `T_3(N) = (ln N)^{2/3} (ln ln N)^{1/3}`. -/
noncomputable def T3 (N : ℕ) : ℝ :=
  (Real.log (N : ℝ)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)

/-! ## Association-Scheme Graphs -/

/-- Vertex type of the Johnson layer `binom([r], k)`. -/
abbrev JohnsonVertex (r k : ℕ) := { U : Finset (Fin r) // U.card = k }

/-- Generalized Johnson graph `J(r, k, D)` on `k`-subsets of `Fin r`, where distinct
`U, V` are adjacent iff `k - |U ∩ V| ∈ D`. -/
def johnsonGraph (r k : ℕ) (D : Finset ℕ) : SimpleGraph (JohnsonVertex r k) where
  Adj U V := U ≠ V ∧ (k - (U.1 ∩ V.1).card) ∈ D
  symm := ⟨fun _ _ ⟨hne, hmem⟩ => ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Hamming distance between two words in `Fin k → Fin q`. -/
def hammingDist {k q : ℕ} (x y : Fin k → Fin q) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => x i ≠ y i)).card

lemma hammingDist_comm {k q : ℕ} (x y : Fin k → Fin q) :
    hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

lemma hammingDist_self {k q : ℕ} (x : Fin k → Fin q) :
    hammingDist x x = 0 := by
  simp [hammingDist]

lemma hammingDist_le {k q : ℕ} (x y : Fin k → Fin q) :
    hammingDist x y ≤ k := by
  unfold hammingDist
  simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i => x i ≠ y i)

/-- Hamming distance graph `H(k, q, D)` on `Fin k → Fin q`, where distinct `x, y`
are adjacent iff `d_H(x, y) ∈ D`. -/
def hammingGraph (k q : ℕ) (D : Finset ℕ) : SimpleGraph (Fin k → Fin q) where
  Adj x y := x ≠ y ∧ hammingDist x y ∈ D
  symm := ⟨fun _ _ ⟨hne, hmem⟩ => ⟨hne.symm, by rwa [hammingDist_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Modular distance set `D_p = { s ∈ {1, ..., k} | p ∣ s }`. -/
def modDistSet (k p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter (fun s => p ∣ s)

/-- Modular-intersection graph `G(r, k, p) = J(r, k, D_p)`. -/
def modIntGraph (r k p : ℕ) : SimpleGraph (JohnsonVertex r k) :=
  johnsonGraph r k (modDistSet k p)

/-- Induced subgraph `G[W]` on a finite vertex subset `W : Finset V`. -/
def inducedSubgraph {V : Type*} (G : SimpleGraph V) (W : Finset V) :
    SimpleGraph { v : V // v ∈ W } where
  Adj u v := G.Adj u.1 v.1
  symm := ⟨fun _ _ h => (G.adj_comm _ _).mp h⟩
  loopless := ⟨fun u h => G.loopless.irrefl u.1 h⟩

/-! ## Induced-Subgraph Monotonicity of `α` and `ϑ` -/

/-- `α(G[W]) ≤ α(G)` for any subset `W`. -/
theorem indepNumber_inducedSubgraph_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (W : Finset V) :
    indepNumber (inducedSubgraph G W) ≤ indepNumber G :=
  indepNumber_le_of_injective Subtype.val Subtype.val_injective (fun _ _ h => h)

/-- `ϑ(G[W]) ≤ ϑ(G)` for any nonempty subset `W` (restricting orthonormal reps). -/
theorem lovaszTheta_inducedSubgraph_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (W : Finset V) (hW : W.Nonempty) :
    lovaszTheta (inducedSubgraph G W) ≤ lovaszTheta G := by
  have : Nonempty { v : V // v ∈ W } := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  have : Nonempty V := ⟨hW.choose⟩
  refine le_csInf (lovaszTheta_set_nonempty G) ?_
  rintro t ⟨d, u, c, hu, hc, ht⟩
  refine csInf_le (lovaszTheta_set_bddBelow (inducedSubgraph G W)) ?_
  refine ⟨d, fun v => u v.1, c, ⟨fun v => hu.1 v.1, ?_⟩, hc, fun v => ht v.1⟩
  intro v w hvw hnadj
  exact hu.2 v.1 w.1 (fun h => hvw (Subtype.ext h)) hnadj

/-- Monotonicity of `ϑ` under injective graph embeddings (maps preserving non-edges). -/
theorem lovaszTheta_le_of_embedding {V W : Type*} [Fintype V] [Fintype W] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W) (hf : Function.Injective f)
    (hnonadj : ∀ u v, ¬ G.Adj u v → ¬ H.Adj (f u) (f v)) :
    lovaszTheta G ≤ lovaszTheta H := by
  have : Nonempty W := ⟨f (Classical.arbitrary V)⟩
  refine le_csInf (lovaszTheta_set_nonempty H) ?_
  rintro t ⟨d, u, c, hu, hc, ht⟩
  refine csInf_le (lovaszTheta_set_bddBelow G) ?_
  refine ⟨d, fun v => u (f v), c, ⟨fun v => hu.1 (f v), ?_⟩, hc, fun v => ht (f v)⟩
  intro v w hvw hnadj
  exact hu.2 (f v) (f w) (hf.ne hvw) (hnonadj v w hnadj)

/-- Cardinality of `JohnsonVertex r k` is `Nat.choose r k`. -/
lemma card_johnsonVertex (r k : ℕ) :
    Fintype.card (JohnsonVertex r k) = Nat.choose r k := by
  have h1 : Fintype.card (JohnsonVertex r k) =
      (Finset.powersetCard k (Finset.univ : Finset (Fin r))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨U, hU⟩ => ⟨U, Finset.mem_powersetCard.2 ⟨Finset.subset_univ U, hU⟩⟩
        invFun := fun ⟨U, hU⟩ => ⟨U, (Finset.mem_powersetCard.1 hU).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## Block-Fitting Matrices and `minrank` -/

/-- A `b`-block fitting matrix for `G` over a field `F`: a `(V × Fin b) × (V × Fin b)` matrix
whose diagonal blocks are `I_b` and whose off-diagonal blocks vanish on non-edges of `G`. -/
def IsBlockFittingMatrix {V : Type*} (G : SimpleGraph V) (F : Type*) [Field F]
    (b : ℕ) (M : Matrix (V × Fin b) (V × Fin b) F) : Prop :=
  (∀ v : V, ∀ i j : Fin b, M (v, i) (v, j) = if i = j then 1 else 0) ∧
  (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∀ i j : Fin b, M (u, i) (v, j) = 0)

/-- Intersection-invariance of a `b`-block matrix on `JohnsonVertex r k`. -/
def IsIntersectionInvariant {r k b : ℕ} {F : Type*}
    (M : Matrix (JohnsonVertex r k × Fin b) (JohnsonVertex r k × Fin b) F) : Prop :=
  ∃ f : ℕ → Matrix (Fin b) (Fin b) F,
    ∀ U V : JohnsonVertex r k, ∀ i j : Fin b,
      M (U, i) (V, j) = f (U.1 ∩ V.1).card i j

/-- Scalar fitting matrix for `G` over a field `F` (`b = 1` with nonzero diagonal). -/
def IsScalarFittingMatrix {V : Type*} (G : SimpleGraph V) (F : Type*) [Field F]
    (M : Matrix V V F) : Prop :=
  (∀ v : V, M v v ≠ 0) ∧
  (∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0)

/-- Minimum rank `minrank_F(G)` over scalar fitting matrices over `F`. -/
noncomputable def minrank {V : Type*} [Fintype V] (F : Type*) [Field F]
    (G : SimpleGraph V) : ℕ :=
  sInf { r : ℕ | ∃ M : Matrix V V F, IsScalarFittingMatrix G F M ∧ M.rank = r }

/-! ## Association-Scheme Eigenvalues and Constants -/

/-- Eberlein polynomial `E_t(s)` in the Johnson scheme `J(r, k)`. -/
noncomputable def eberlein (r k t s : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (min t s + 1),
    ((-1 : ℝ) ^ u) * (Nat.choose t u : ℝ) * (Nat.choose (k - t) (s - u) : ℝ) *
      (Nat.choose (r - k - t) (s - u) : ℝ)

/-- Valency `v_s = choose k s * choose (r - k) s` in `J(r, k)`. -/
noncomputable def johnsonValency (r k s : ℕ) : ℝ :=
  (Nat.choose k s : ℝ) * (Nat.choose (r - k) s : ℝ)

/-- Normalized Eberlein polynomial `P_{t,s} = E_t(s) / v_s`. -/
noncomputable def normEberlein (r k t s : ℕ) : ℝ :=
  eberlein r k t s / johnsonValency r k s

/-- Hamming scheme eigenvalue `F_d(s)` for alphabet `Q = q - 1`. -/
noncomputable def hammingEig (k : ℕ) (Q : ℝ) (d s : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc (d - s) (min d (k - s)),
    ((-1 : ℝ) ^ u) * (Nat.choose s (d - u) : ℝ) * (Nat.choose (k - s) u : ℝ) * Q⁻¹ ^ u

/-- Normalized binary Krawtchouk eigenvalue `P_d(t) = choose(k,d)^{-1} F_d(k - t)` with `Q = 1`. -/
noncomputable def krawtchouk (k d t : ℕ) : ℝ :=
  hammingEig k 1 d (k - t) / (Nat.choose k d : ℝ)

/-- Combinatorial constant `c(k, p)` from eq. (18) for `k = (m + 1)p - 1`. -/
noncomputable def ckp (m p : ℕ) : ℝ :=
  (∏ t ∈ Finset.Icc 2 (m + 1), (Nat.choose (t * p - 1) (p - 1) : ℝ)) /
    (∏ j ∈ Finset.Icc 1 m, ((j * (m + 1 - j) * p ^ 2 : ℕ) : ℝ))

/-- Balanced cutoff parameter `ρ_ℓ = ((√ℓ + 1) / (2ℓ))^{2/3}`. -/
noncomputable def rhoEll (ℓ : ℕ) : ℝ :=
  ((Real.sqrt (ℓ : ℝ) + 1) / (2 * (ℓ : ℝ))) ^ ((2 : ℝ) / 3)

/-- Sharp fixed-characteristic constant `c_ℓ^*`. -/
noncomputable def cEllStar (ℓ : ℕ) : ℝ :=
  (4 / (3 * (ℓ : ℝ))) ^ ((1 : ℝ) / 3) *
    ((ℓ : ℝ) + Real.sqrt (ℓ : ℝ) + 1) / ((Real.sqrt (ℓ : ℝ) + 1) ^ ((2 : ℝ) / 3))

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct
