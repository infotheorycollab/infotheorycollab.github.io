import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.GraphEntropy
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! # The one published theorem used as a hypothesis -/

open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {X : Type*} [Fintype X]

/-- Every induced subgraph has chromatic number equal to its clique number. -/
def IsPerfectGraph (G : SimpleGraph X) : Prop :=
  ∀ S : Set X, (G.induce S).chromaticNumber = (G.induce S).cliqueNum

/-- Csiszár, Körner, Lovász, Marton and Simonyi, "Entropy splitting for antiblocking corners and
perfect graphs", Combinatorica 10(1), 1990, pp. 27–40: a graph splits entropy for every
probability distribution if and only if it is perfect.  Only the direction from perfect graphs is
assumed.  Statement as restated in arXiv:1311.5632v1, Theorem 3.9.3. -/
def EntropySplitting (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∀ G : SimpleGraph X, IsPerfectGraph G → ∀ P : ProbDist X,
    shannonEntropy P = kornerGraphEntropy G P + kornerGraphEntropy Gᶜ P

/-- Edgeless graphs have zero graph entropy. -/
theorem korner_edgeless [DecidableEq X] (P : ProbDist X) :
    kornerGraphEntropy (⊥ : SimpleGraph X) P = 0 := by
  classical
  -- the coupling with the full alphabet has zero information
  let Q : ProbDist (X × Finset X) :=
    { pmf := fun p => if p.2 = Finset.univ then P.pmf p.1 else 0
      nonneg := fun p => by split_ifs; exacts [P.nonneg _, le_rfl]
      sum_one := by rw [Fintype.sum_prod_type]; simp [P.sum_one] }
  have hQ : IsGraphCoupling (⊥ : SimpleGraph X) P Q := by
    refine ⟨probDist_ext fun x => ?_, fun v S h => ?_⟩
    · change ∑ S : Finset X, (if S = Finset.univ then P.pmf x else 0) = _
      simp
    · change (if S = Finset.univ then P.pmf v else 0) > 0 at h
      split_ifs at h with hS
      · subst hS; exact ⟨Finset.mem_univ _, fun u _ w _ h => h⟩
      · exact absurd h (lt_irrefl _)
  have h0 : mutualInfo Q = 0 := by
    have h1 : shannonEntropy Q = shannonEntropy P := by
      rw [Known.shannonEntropy_eq_sum_negMulLog, Known.shannonEntropy_eq_sum_negMulLog,
        Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      change ∑ S : Finset X, Real.negMulLog (if S = Finset.univ then P.pmf x else 0) = _
      rw [Finset.sum_eq_single (Finset.univ : Finset X)] <;> simp +contextual
    have h2 : shannonEntropy Q.snd = 0 := by
      rw [Known.shannonEntropy_eq_sum_negMulLog]
      have : ∀ S, Real.negMulLog (Q.snd.pmf S) = 0 := by
        intro S
        change Real.negMulLog (∑ x, (if S = Finset.univ then P.pmf x else 0)) = 0
        by_cases hS : S = Finset.univ <;> simp [hS, P.sum_one]
      simp [this]
    unfold mutualInfo
    rw [hQ.1, h1, h2]; ring
  exact le_antisymm ((korner_le hQ).trans h0.le) (le_korner fun Q _ => mutualInfo_nonneg Q)

/-- The splitting identity for edgeless graphs on every finite alphabet, proved directly. -/
theorem splitting_edgeless [DecidableEq X] (P : ProbDist X) :
    shannonEntropy P = kornerGraphEntropy (⊥ : SimpleGraph X) P +
      kornerGraphEntropy (⊥ : SimpleGraph X)ᶜ P := by
  have hbot := korner_edgeless P
  have hle : kornerGraphEntropy (⊥ : SimpleGraph X)ᶜ P ≤ shannonEntropy P := by
    refine (korner_le (singleCoupling_ok _ P)).trans ?_
    have := Known.mutualInfo_le_entropy_fst (singleCoupling P)
    rwa [(singleCoupling_ok (⊥ : SimpleGraph X) P).1] at this
  have h := typeCapacity_sandwich (⊥ : SimpleGraph X) P
  rw [hbot] at h ⊢
  linarith [h.1, h.2]

/-- The hypothesis is a genuine theorem already on a one-point alphabet. -/
theorem entropySplitting_unit : EntropySplitting Unit := by
  intro G _ P
  have : G = ⊥ := by
    ext a b
    simp only [SimpleGraph.bot_adj, iff_false]
    exact fun h => h.ne (Subsingleton.elim a b)
  rw [this]
  exact splitting_edgeless P

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
