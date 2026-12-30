import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalEntropyVisit
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCutSetExecution

/-! # Three exact entropy enclosures for the Bernstein terminal reward -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalEntropy

open ReducerEntropyLayout
open ReducerEntropyQueries (Query joint columns rows)
open ReducerEntropyMassVisit (RoundField)

variable {k l : ℕ}

noncomputable def finish (queries : List (Query k l)) (s : RegisterState (Register k l)) (H bits : ℕ) :
    RegisterState (Register k l) := queries.foldl (fun bank q => result q bank H bits) s

structure FoldExecution (solver : KhachiyanBinarySolver) (queries : List (Query k l)) (w : Fin k → Fin l → ℚ)
    (s : RegisterState (Register k l)) (C H bits : ℕ) where
  run : (sourceTraversal solver queries).Runs (memory solver s) (memory solver (finish queries s H bits))
    (traversalBudget solver H bits queries C).1
  fits : BankFits (traversalBudget solver H bits queries C).2 (finish queries s H bits)
  values : ∀ j, (finish queries s H bits).bank (sum j) = s.bank (sum j) +
    ((queries.filter (fun q => sumIndex q = j)).map (contribution w bits)).sum
  retains : Inputs w (finish queries s H bits) H bits

noncomputable def foldInTime (solver : KhachiyanBinarySolver) (queries : List (Query k l))
    (w : Fin k → Fin l → ℚ) (s : RegisterState (Register k l)) {C H bits : ℕ}
    (load : Inputs w s H bits) (fit : BankFits C s) (hTerms : bits + 2 ≤ H)
    (bound : ∀ q, BernsteinRatHeight (mass w q) H ∧ 0 ≤ mass w q ∧ mass w q ≤ 1)
    (distinct : queries.Nodup) (fresh : ∀ q ∈ queries, ∀ f : RoundField, s.bank (localAt q (.inr (.inl f))) = 0) :
    FoldExecution solver queries w s C H bits := by
  induction queries generalizing s C with
  | nil => exact ⟨Routine.idleInTime _, fit, fun _ => (add_zero _).symm, load⟩
  | cons q rest ih =>
    let next := result q s H bits
    have hd := List.nodup_cons.mp distinct
    have first := inTime solver q w s load fit hTerms (bound q).1 (bound q).2.1 (bound q).2.2
      (fresh q (List.mem_cons_self ..))
    have later (p : Query k l) (hp : p ∈ rest) (f : RoundField) : next.bank (localAt p (.inr (.inl f))) = 0 := by
      apply (result_other q s H bits (by rintro ⟨⟩) ?_).trans (fresh p (List.mem_cons_of_mem _ hp) f)
      intro u he
      have same : p = q := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj he))
      exact hd.1 (same ▸ hp)
    have tail := ih next (result_inputs q s w load) first.fits hd.2 later
    refine ⟨Routine.followedByInTime _ _ first.run tail.run, tail.fits, ?_, tail.retains⟩
    intro j
    change (finish rest next H bits).bank (sum j) = _
    rw [tail.values j]
    by_cases h : sumIndex q = j
    · subst j
      change (result q s H bits).bank (sum (sumIndex q)) + _ = _
      rw [first.value]
      simp [add_assoc]
    · have keep : next.bank (sum j) = s.bank (sum j) :=
        result_other q s H bits (by intro he; exact h (Sum.inl.inj (Sum.inr.inj he)).symm)
          (fun _ he => Sum.inl_ne_inr (Sum.inr.inj he))
      rw [keep]
      simp [h]

private theorem selectKind (qs : List (Query k l)) (i j : Fin 3) (kind : ∀ q ∈ qs, sumIndex q = i) :
    qs.filter (fun q => sumIndex q = j) = if i = j then qs else [] := by
  induction qs with
  | nil => split <;> rfl
  | cons q rest ih =>
    have hi := kind q (List.mem_cons_self ..)
    have hr := ih (fun p hp => kind p (List.mem_cons_of_mem _ hp))
    by_cases h : i = j <;> simp [hi, hr, h]

private theorem jointKind {q : Query k l} (h : q ∈ joint k l) : sumIndex q = 0 := by
  obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h
  rfl

private theorem colKind {q : Query k l} (h : q ∈ columns k l) : sumIndex q = 1 := by
  obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h
  rfl

private theorem rowKind {q : Query k l} (h : q ∈ rows k l) : sumIndex q = 2 := by
  obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h
  rfl

theorem exact_sums (solver : KhachiyanBinarySolver) (w : Fin k → Fin l → ℚ)
    (s : RegisterState (Register k l)) {C H bits : ℕ} (zero : ∀ i : Fin 3, s.bank (sum i) = 0)
    (run : FoldExecution solver (cutSetQueries k l) w s C H bits) :
    let final := (finish (cutSetQueries k l) s H bits).bank
    final (sum 0) = finiteEntropyUpper bits (rationalJoint w) ∧
      final (sum 1) = finiteEntropyLower bits (rationalCol w) ∧
      final (sum 2) = finiteEntropyLower bits (rationalRow w) := by
  have filtered (j : Fin 3) :=
    (run.values j).trans (by
      rw [zero, zero_add, cutSetQueries, List.filter_append, List.filter_append,
        selectKind _ 0 j (fun _ => jointKind), selectKind _ 1 j (fun _ => colKind),
        selectKind _ 2 j (fun _ => rowKind)])
  refine ⟨?_, ?_, ?_⟩
  · rw [filtered 0]
    simp only [ite_true, ite_eq_right (by decide : (1 : Fin 3) ≠ 0),
      ite_eq_right (by decide : (2 : Fin 3) ≠ 0), List.append_nil, joint, List.map_ofFn, List.sum_ofFn,
      Function.comp_def, contribution, outward, mass, finiteEntropyUpper]
    exact Equiv.sum_comp (finProdFinEquiv : Fin k × Fin l ≃ Fin (k * l)).symm
      (fun z => entropyTermUpper bits (rationalJoint w z))
  · rw [filtered 1]
    simp [columns, List.map_ofFn, List.sum_ofFn, Function.comp_def, contribution, outward, mass, finiteEntropyLower]
  · rw [filtered 2]
    simp [rows, List.map_ofFn, List.sum_ofFn, Function.comp_def, contribution, outward, mass, finiteEntropyLower]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalEntropy
