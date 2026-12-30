import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropySourceVisit

/-! # Timed fixed-alphabet source entropy traversal with exact accumulators -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyLayout

open RationalRegisters
open scoped BigOperators
open ReducerEntropyQueries (Query)
open ReducerEntropyMassVisit (RoundField)

variable {k l : ℕ}

def sumIndex : Query k l → Fin 3
  | .joint _ => 0
  | .col _ => 1
  | .row _ => 2

def outward : Query k l → Bool
  | .joint _ => true
  | .col _ | .row _ => false

abbrev stamp (I : RationalTwoWayInput) (q : Query I.k I.l) : ℚ :=
  ReducerEntropyQueries.contribution I.p (truncationBits I) (outward q) q

def sourceTraversal (solver : KhachiyanBinarySolver) (queries : List (Query k l)) :
    Routine (Alphabet solver (Register k l)) :=
  Routine.sequence (fun q => sourceRoutine solver q (sumIndex q) (outward q)) queries

noncomputable def sourceTraversalResult (I : RationalTwoWayInput) (queries : List (Query I.k I.l))
    (s : RegisterState (Register I.k I.l)) : RegisterState (Register I.k I.l) :=
  queries.foldl (fun v q => sourceResult I q (sumIndex q) (outward q) v) s

/-- The annotation tracks the exact sum of per-query transition budgets and
the current width bound. The actual routine's labels depend only on the fixed
alphabet shape and the ordered queries. -/
def traversalBudget (solver : KhachiyanBinarySolver) (H bits : ℕ) :
    List (Query k l) → ℕ → ℕ × ℕ
  | [], C => (1, C)
  | q :: rest, C =>
    let next := traversalBudget solver H bits rest (sourceWidth q C H bits)
    (sourceTime solver q C H bits + next.1, next.2)

private theorem sourceWords_next (I : RationalTwoWayInput) (q : Query I.k I.l)
    (s : RegisterState (Register I.k I.l)) (h : SourceWords I s) :
    SourceWords I (sourceResult I q (sumIndex q) (outward q) s) := by
  have keepConstant (i : Fin 6) :=
    source_other I q (sumIndex q) (outward q) s (r := constant i) (by rintro ⟨⟩) (by intro f; rintro ⟨⟩)
  exact ⟨fun z => (source_other I q (sumIndex q) (outward q) s (r := probability z)
    (by rintro ⟨⟩) (by intro f; rintro ⟨⟩)).trans (h.probabilityWord z),
    (keepConstant 0).trans h.zeroWord, (keepConstant 1).trans h.oneWord, (keepConstant 2).trans h.twoWord,
    (keepConstant 3).trans h.alphabetWord, (keepConstant 4).trans h.termsWord, (keepConstant 5).trans h.heightWord⟩

theorem sourceTraversal_other (I : RationalTwoWayInput) (queries : List (Query I.k I.l))
    (s : RegisterState (Register I.k I.l)) {f : Register I.k I.l}
    (keep : ∀ q ∈ queries, f ≠ sum (sumIndex q) ∧ ∀ g, f ≠ localAt q g) :
    (sourceTraversalResult I queries s).bank f = s.bank f := by
  induction queries generalizing s with
  | nil => rfl
  | cons q rest ih =>
    change (sourceTraversalResult I rest (sourceResult I q (sumIndex q) (outward q) s)).bank f = _
    rw [ih _ (fun j hj => keep j (List.mem_cons_of_mem _ hj))]
    exact source_other I q (sumIndex q) (outward q) s
      (keep q (List.mem_cons_self ..)).1 (keep q (List.mem_cons_self ..)).2

structure TraversalCertificate (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (queries : List (Query I.k I.l)) (start : RegisterState (Register I.k I.l)) (C : ℕ) where
  run : (sourceTraversal solver queries).Runs (memory solver start) (memory solver (sourceTraversalResult I queries start))
    (traversalBudget solver I.cutSetWordHeight (truncationBits I) queries C).1
  finalWidth : BankFits (traversalBudget solver I.cutSetWordHeight (truncationBits I) queries C).2
    (sourceTraversalResult I queries start)
  source : SourceWords I (sourceTraversalResult I queries start)
  accumulator : ∀ j, (sourceTraversalResult I queries start).bank (sum j) = start.bank (sum j) +
    ((queries.filter (fun q => sumIndex q = j)).map (stamp I)).sum

/-- Each query consumes the original source and its own fresh workspace. The
three registers record exactly the ordered upper joint and lower marginal sums. -/
noncomputable def traversalInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (queries : List (Query I.k I.l)) (s : RegisterState (Register I.k I.l)) {C : ℕ}
    (hk : 0 < I.k) (hl : 0 < I.l) (hγ : 0 < I.tolerance)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (loaded : SourceWords I s) (fit : BankFits C s) (distinct : queries.Nodup)
    (fresh : ∀ q ∈ queries, ∀ f : RoundField, s.bank (localAt q (.inr (.inl f))) = 0) :
    TraversalCertificate solver I queries s C := by
  induction queries generalizing s C with
  | nil =>
    exact ⟨Routine.idleInTime (memory solver s), fit, loaded, fun _ => (add_zero _).symm⟩
  | cons q rest ih =>
    let next := sourceResult I q (sumIndex q) (outward q) s
    have hDistinct := List.nodup_cons.mp distinct
    have nowFresh := fresh q (List.mem_cons_self ..)
    have stage := sourceInTime solver I q (sumIndex q) (outward q) s hk hl hγ hP0 hP1 loaded fit nowFresh
    have hFresh (t : Query I.k I.l) (ht : t ∈ rest) (f : RoundField) :
        next.bank (localAt t (.inr (.inl f))) = 0 := by
      have hKeep := source_other I q (sumIndex q) (outward q) s (r := localAt t (.inr (.inl f)))
        (by rintro ⟨⟩) (by
          intro u he
          have hEq : t = q := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj he))
          exact hDistinct.1 (hEq ▸ ht))
      exact hKeep.trans (fresh t (List.mem_cons_of_mem _ ht) f)
    have tail := ih next (sourceWords_next I q s loaded) stage.2.down hDistinct.2 hFresh
    refine ⟨Routine.followedByInTime _ _ stage.1 tail.run, tail.finalWidth, tail.source, ?_⟩
    intro j
    change (sourceTraversalResult I rest next).bank (sum j) = _
    rw [tail.accumulator j]
    by_cases he : sumIndex q = j
    · subst j
      change (sourceResult I q (sumIndex q) (outward q) s).bank (sum (sumIndex q)) + _ = _
      rw [source_value solver I q (sumIndex q) (outward q) s hk hl hP0 hP1 loaded nowFresh]
      simp [add_assoc]
    · have keep : next.bank (sum j) = s.bank (sum j) :=
        source_other I q (sumIndex q) (outward q) s
          (by intro e; exact he (Sum.inl.inj (Sum.inr.inj e)).symm) (by intro f; rintro ⟨⟩)
      rw [keep]
      simp [he]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyLayout
