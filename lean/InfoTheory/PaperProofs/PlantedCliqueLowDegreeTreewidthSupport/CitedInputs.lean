import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Treewidth

/-! Published results assumed as explicit hypotheses (never as axioms). -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

/-- **Baste, Noy and Sau**, "On the number of labeled graphs of bounded treewidth",
Eur. J. Combin. 71 (2018) 12–21 (read: arXiv:1604.07273v1), Eq. (2): for integers `0 < k ≤ n`, the
number `T_{n,k}` of labelled graphs on `n` vertices of treewidth at most `k` satisfies
`T_{n,k} ≤ (k 2^k n)^n 2^{-k(k+1)/2} k^{-k}`.  It follows from the Beineke–Pippert count of labelled
`k`-trees and the identification of treewidth-`≤ k` graphs with partial `k`-trees.  Stated here for
every `1 ≤ w ≤ v`, with `N(v,w) = labelledTwCount v w` defined from tree decompositions. -/
def BasteNoySauBound : Prop :=
  ∀ v w : ℕ, 1 ≤ w → w ≤ v →
    (labelledTwCount v w : ℝ) ≤ ((w:ℝ) * 2^w * v)^v / ((2:ℝ)^(w*(w+1)/2) * (w:ℝ)^w)

theorem simpleGraph_finite (v : ℕ) : Finite (SimpleGraph (Fin v)) :=
  Finite.of_injective _ SimpleGraph.adj_injective

/-- Non-vacuity check: the cited bound holds (with equality) at `v = w = 1`. -/
theorem basteNoySau_instance :
    (labelledTwCount 1 1 : ℝ) ≤ ((1:ℕ) * (2:ℝ)^1 * (1:ℕ))^1 / ((2:ℝ)^(1*(1+1)/2) * ((1:ℕ):ℝ)^1) := by
  haveI := simpleGraph_finite 1
  have hs : Subsingleton (SimpleGraph (Fin 1)) := by
    constructor
    intro G H
    ext x y
    have : x = y := Subsingleton.elim x y
    subst this
    simp
  have h1 : labelledTwCount 1 1 ≤ 1 :=
    (Finite.card_subtype_le _).trans (Finite.card_le_one_iff_subsingleton.2 hs)
  have : (labelledTwCount 1 1 : ℝ) ≤ 1 := by exact_mod_cast h1
  norm_num
  first | exact this | exact h1

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
