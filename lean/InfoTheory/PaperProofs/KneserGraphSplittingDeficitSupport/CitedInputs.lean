import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.Defs
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.TransitiveFractional
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Published theorems used as explicit hypotheses

Every result in this file is a published theorem that the manuscript cites and does not
reprove.  Each is stated in its published generality, as a `Prop`, and appears as an explicit
hypothesis of the Lean theorems that use it.  One input is reused from an earlier module:
`CKLMSPacking` (Csiszár–Körner–Lovász–Marton–Simonyi 1990, Lemma 8 and eq. (4)): Körner's
graph entropy is the minimum of `-∑ p_v log₂ a_v` over the vertex-packing polytope.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity (CKLMSPacking)
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

/-- The vertex-packing formula of Csiszár, Körner, Lovász, Marton and Simonyi (Combinatorica
10 (1990); Lemma 3.1 in the authors' copy) on every finite vertex type. -/
def CKLMSPackingAll : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V], CKLMSPacking V


/-- **Cited input (Simonyi; Gerke–McDiarmid).** For every finite graph `G` on a nonempty
vertex set,
`max_P [H(G,P) + H(Ḡ,P) - H(P)] = log₂ imp(G)`,
the maximum being attained.  Source: G. Simonyi, "Perfect graphs and graph entropy. An
updated survey," in *Perfect Graphs* (Wiley, 2001), Theorem 6; read as restated in
G. Simonyi, *Entropies, Capacities, and Colorings of Graphs*, D.Sc. dissertation (Budapest,
2006), Theorem 1.2.6.  The imperfection ratio there is written in the bilinear form
`imp(G) = max {x · y : x ∈ FVP(G), y ∈ FVP(Ḡ)}` (dissertation Theorem 1.2.5; S. Gerke and
C. McDiarmid, J. Combin. Theory Ser. B 83 (2001), Theorem 2.1, eq. (4)), where
`FVP(G) = QSTAB(G)` is `qstab G`. -/
def SimonyiImperfectionIdentity : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
    (∀ P : ProbDist V, deficitAt G P ≤ log2 (impRatio G)) ∧
      ∃ P : ProbDist V, deficitAt G P = log2 (impRatio G)

/-! ## Random-graph inputs for Theorem 3

The Erdős–Rényi graph `G(m, 1/2)` is the uniform law on `SimpleGraph (Fin m)`; `graphProb m E`
is the probability of the event `E`. "With high probability" is written out as
`∀ δ > 0, ∃ M, ∀ m ≥ M, 1 - δ ≤ graphProb m E`. -/

/-- The probability of the event `E` under `G(m, 1/2)`. -/
noncomputable def graphProb (m : ℕ) (E : SimpleGraph (Fin m) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / Fintype.card (SimpleGraph (Fin m))

/-- `G` has an edge clique cover by `t` cliques, i.e. `θ₁(G) ≤ t`. -/
def HasEdgeCliqueCover {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ C : Fin t → Finset V, (∀ i, G.IsClique (C i : Set V)) ∧
    ∀ u v, G.Adj u v → ∃ i, u ∈ C i ∧ v ∈ C i

/-- **Cited input (Frieze–Reed).** A. Frieze and B. Reed, "Covering the edges of a random graph
by cliques," *Combinatorica* 15 (1995), 489–497, Theorem 1 (upper bound), at `p = 1/2`: there is
a constant `c₂ > 0` such that whp `θ₁(G_{m,1/2}) ≤ c₂ m² / (ln m)²`.  Read in the authors'
corrected copy dated 27 February 2011. -/
def FriezeReedCover : Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m ≥ M,
    1 - δ ≤ graphProb m (fun G => ∃ t : ℕ, (t : ℝ) ≤ c₂ * (m : ℝ) ^ 2 / Real.log m ^ 2 ∧
      HasEdgeCliqueCover G t)

/-- **Cited input (Bollobás).** B. Bollobás, "The chromatic number of random graphs,"
*Combinatorica* 8 (1988), 49–55: for constant `p`, whp `χ(G_{m,p}) ∼ m / (2 log_b m)` with
`b = 1/(1-p)`; at `p = 1/2` the upper half reads: for every `ε > 0`, whp
`χ(G_{m,1/2}) ≤ (1 + ε) m / (2 log₂ m)`.  Read as restated in A. Heckel and O. Riordan, "How
does the chromatic number of a random graph vary?", arXiv:2103.14014, Theorem 1. -/
def BollobasChromatic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m ≥ M,
    1 - δ ≤ graphProb m (fun G => ∃ t : ℕ, (t : ℝ) ≤ (1 + ε) * m / (2 * log2 m) ∧ G.Colorable t)

/-- The Matula–Bollobás–Erdős centre `α₀(m) = 2 log₂ m - 2 log₂ log₂ m + 2 log₂ (e/2) + 1`. -/
noncomputable def matulaAlpha0 (m : ℕ) : ℝ :=
  2 * log2 m - 2 * log2 (log2 m) + 2 * log2 (Real.exp 1 / 2) + 1

/-- **Cited input (Matula; Bollobás–Erdős).** D. W. Matula (1970, 1972) and B. Bollobás and
P. Erdős, "Cliques in random graphs," *Math. Proc. Cambridge Philos. Soc.* 80 (1976), 419–427:
for constant `p`, whp `α(G_{m,p}) = ⌊α₀ + o(1)⌋`.  At `p = 1/2` the upper half reads: for every
`ε > 0`, whp `α(G_{m,1/2}) ≤ α₀(m) + ε`.  Read as restated in Heckel–Riordan,
arXiv:2103.14014, eq. (2) and the sentence following it. -/
def MatulaIndependence : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m ≥ M,
    1 - δ ≤ graphProb m (fun G => ∀ S : Finset (Fin m), IsIndepSet G S →
      (S.card : ℝ) ≤ matulaAlpha0 m + ε)

/-! ## Gerke–McDiarmid inputs for Proposition 2 -/

/-- **Cited input (Gerke–McDiarmid, Prop. 3.4).** S. Gerke and C. McDiarmid, "Graph
imperfection," *J. Combin. Theory Ser. B* 83 (2001), 58–78, Proposition 3.4: for any graph `G`
with at least one edge, `imp(G) ≤ χ_f(G)/2`.  Read in the version of record; `imp` is the
bilinear form of their Theorem 2.1, eq. (4), i.e. `impRatio`. -/
def GMFractionalBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), (∃ u v, G.Adj u v) →
    impRatio G ≤ InfoTheory.PaperProofs.WitsenhausenForestSubadditivity.fractionalChromatic G / 2

/-- **Cited input (Gerke–McDiarmid, Prop. 3.8, second part).** Same paper, Proposition 3.8: if
the line graph `G = L(H)` has odd holes and the minimum length of an odd hole is `g`, then
`imp(G) = g/(g-1)`.  An odd hole is an induced cycle of odd length at least `5`.  Stated for
line graphs of simple graphs `H`. -/
def GMLineGraph : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (g : ℕ),
    Odd g → 5 ≤ g → Nonempty (InducedEmbedding (cycleGraph g) H.lineGraph) →
    (∀ h : ℕ, Odd h → 5 ≤ h → h < g → IsEmpty (InducedEmbedding (cycleGraph h) H.lineGraph)) →
    impRatio H.lineGraph = (g : ℝ) / (g - 1)

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
