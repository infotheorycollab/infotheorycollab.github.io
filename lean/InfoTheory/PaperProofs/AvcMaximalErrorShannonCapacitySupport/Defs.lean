import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.Known.ZeroError
import InfoTheory.Problems.AvcDeterministicMaximalError
import Mathlib.Analysis.Convex.Topology

/-!
# Deterministic maximal-error capacity of AVCs: the objects

The operational capacity is `avcDetMaxCapacity` (deterministic encoder and decoder, error at most
`ε` for every message and every state sequence).  Here we define the row hulls, their intersection
graph, the row-convex mutual information, and the Csiszár–Körner composition-restricted capacity
of a graph.
-/

open scoped BigOperators
open Filter InfoTheory InfoTheory.Bridge InfoTheory.Problems.AvcDeterministicMaximalError

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

/-- `K_x`: the convex hull of the output rows the jammer can produce at input `x`. -/
def rowHull (W : AVC S X Y) (x : X) : Set (Y → ℝ) :=
  convexHull ℝ (Set.range fun s => (W s).trans x)

/-- `G_W`: two distinct inputs are joined when their row hulls meet. -/
def hullGraph (W : AVC S X Y) : SimpleGraph X where
  Adj x x' := x ≠ x' ∧ (rowHull W x ∩ rowHull W x').Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `V` picks one point of the row hull at each input. -/
def IsRowSelection (W : AVC S X Y) (V : DMC X Y) : Prop := ∀ x, V.trans x ∈ rowHull W x

/-- `J_W(P) = min I(P, V)` over row selections `V` (bits). -/
noncomputable def rowConvexInfo (W : AVC S X Y) (P : ProbDist X) : ℝ :=
  sInf { r : ℝ | ∃ V : DMC X Y, IsRowSelection W V ∧ r = mutualInfo (V.joint P) }

/-- Words of length `k` whose empirical distribution is within `ℓ₁` distance `δ` of `P`. -/
def typeBall (P : ProbDist X) (δ : ℝ) (k : ℕ) : Set (Fin k → X) :=
  { x | ∑ a, |(typeCount x a : ℝ) / (k : ℝ) - P.pmf a| ≤ δ }

/-- Largest independent set of `G^{⊠k}` inside the type ball. -/
noncomputable def ballIndep (G : SimpleGraph X) (P : ProbDist X) (δ : ℝ) (k : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ C : Finset (Fin k → X),
    IsIndepSet (strongPower G k) C ∧ (∀ x ∈ C, x ∈ typeBall P δ k) ∧ C.card = m }

/-- `A(G, P) = inf_{δ>0} limsup_k (1/k) log₂ α(G^{⊠k}[T_{[P]_δ}])`.  The infimum is a limit as
`δ ↓ 0` because the balls are nested. -/
noncomputable def typeCapacity (G : SimpleGraph X) (P : ProbDist X) : ℝ :=
  ⨅ δ : { δ : ℝ // 0 < δ }, limsup (fun k : ℕ => log2 (ballIndep G P δ k : ℝ) / (k : ℝ)) atTop

/-- The Csiszár–Körner bound at `P`. -/
noncomputable def ckValue (W : AVC S X Y) (P : ProbDist X) : ℝ :=
  min (rowConvexInfo W P) (typeCapacity (hullGraph W) P)

/-- Output law over a finite index set of channel uses. -/
def outLaw {ι : Type*} [Fintype ι] (W : AVC S X Y) (x : ι → X) (s : ι → S) (y : ι → Y) : ℝ :=
  ∏ i, (W (s i)).trans (x i) (y i)

lemma outLaw_nonneg {ι : Type*} [Fintype ι] (W : AVC S X Y) (x : ι → X) (s : ι → S) (y : ι → Y) :
    0 ≤ outLaw W x s y := Finset.prod_nonneg fun i _ => (W (s i)).nonneg _ _

lemma outLaw_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (W : AVC S X Y) (x : ι → X)
    (s : ι → S) : ∑ y, outLaw W x s y = 1 := by
  unfold outLaw
  rw [← Fintype.prod_sum]
  simp [(W _).sum_one]

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
