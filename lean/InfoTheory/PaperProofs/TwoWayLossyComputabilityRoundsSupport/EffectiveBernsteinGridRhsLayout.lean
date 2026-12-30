import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinGridRhs
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldRowView

/-! # Wire the majorant evaluator directly to the shared LP row bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminal

abbrev MajorantExtra (k l : ℕ) := Register k l ⊕ ((Fin k ⊕ Fin l) ⊕ (Fin k × Fin l))
abbrev MajorantBank (k l : ℕ) := BernsteinFieldBank.Register k l ⊕ MajorantExtra k l

abbrev core (k l : ℕ) : BernsteinFieldBank.Register k l ↪ MajorantBank k l :=
  BernsteinFieldBank.pad k l (MajorantExtra k l)

abbrev terminalSlot {k l : ℕ} (r : Register k l) : MajorantBank k l := .inr (.inl r)
abbrev sourceSlot {k l : ℕ} (p : Fin k × Fin l) : MajorantBank k l := .inr (.inr (.inr p))

private def terminalView {k l : ℕ} : Register k l ↪ MajorantBank k l :=
  Function.Embedding.inl.trans Function.Embedding.inr

private def lookupSlot {k l : ℕ} : BernsteinLikelihoodExecution.Field k l → MajorantBank k l
  | .inl (.inl i) => .inr (.inr (.inl i))
  | .inl (.inr (.inl p)) => sourceSlot p
  | .inl (.inr (.inr p)) => terminalSlot (likelihood p)
  | .inr (.inl i) => .inl (.simplexDigit i)
  | .inr (.inr false) => .inl (.persistent .grid)
  | .inr (.inr true) => .inl (.persistent .one)

private def lookupView {k l : ℕ} : BernsteinLikelihoodExecution.Field k l ↪ MajorantBank k l :=
  ⟨lookupSlot, by
    rintro ((p | (s | w)) | (i | (_ | _))) ((q | (t | v)) | (j | (_ | _))) h <;>
      simp_all [lookupSlot, core, BernsteinFieldBank.pad, BernsteinFieldBank.persistent, likelihood,
        entropy, ReducerEntropyLayout.probability]⟩

private def finishSlot {k l : ℕ} : BernsteinBoxFields.Register → MajorantBank k l
  | .joint => terminalSlot (entropy (ReducerEntropyLayout.sum 0))
  | .columnEntropy => terminalSlot (entropy (ReducerEntropyLayout.sum 1))
  | .rowEntropy => terminalSlot (entropy (ReducerEntropyLayout.sum 2))
  | .loss₁ => terminalSlot lossLeft
  | .loss₂ => terminalSlot lossRight
  | r => BernsteinFieldBank.boxView (core k l) r

private def finishView {k l : ℕ} : BernsteinBoxFields.Register ↪ MajorantBank k l :=
  ⟨finishSlot, by
    intro a b h
    cases a <;> cases b <;> first
    | rfl
    | have absurd := (BernsteinFieldBank.boxView (core k l)).injective h; cases absurd
    | cases h⟩

def gridLayout {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R) : GridLayout k l R where
  likelihoodFields := lookupView.trans e
  rightHandSide :=
    ⟨terminalView.trans e, finishView.trans e, rfl, rfl, rfl, rfl, rfl⟩
  table := fun _ _ => rfl

@[simp] theorem grid_output {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R) :
    (gridLayout e).rightHandSide.finish .output = BernsteinFieldBank.output ((core k l).trans e) := rfl

@[simp] theorem grid_probability {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R) (p : Fin k × Fin l) :
    (gridLayout e).likelihoodFields (BernsteinLikelihoodExecution.probability p) = e (sourceSlot p) := rfl

@[simp] theorem grid_numerator {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R)
    (i : Fin ((k - 1) + (l - 1))) :
    (gridLayout e).likelihoodFields (BernsteinLikelihoodExecution.numerator i) =
      (BernsteinFieldBank.rowView ((core k l).trans e)).simplexDigit i := rfl

section
variable {k l : ℕ} {R : Type} [DecidableEq R]

/-- All read-only core words survive the likelihood, entropy and Bayes routines. -/
theorem gridRhs_core_preserved (e : MajorantBank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (s : RegisterState R) (H bits : ℕ) (r : BernsteinFieldBank.Register k l)
    (hWrites : ∀ x ∈ finishWrites, r ≠ BernsteinFieldBank.boxView
      (Function.Embedding.refl (BernsteinFieldBank.Register k l)) x) :
    (gridRhsOutput (gridLayout e) (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt)
      s ix iy H bits).bank (e (.inl r)) = s.bank (e (.inl r)) := by
  let a := gridLayout e
  let hk := Nat.zero_lt_of_lt ix.isLt
  let hl := Nat.zero_lt_of_lt iy.isLt
  let z := BernsteinLikelihoodExecution.result a.likelihoodFields hk hl s
  have tail : (rhsOutput a.rightHandSide z ix iy H bits).bank (e (.inl r)) = z.bank (e (.inl r)) := by
    apply rhsOutput_other
    · rintro ⟨q, eq⟩
      cases e.injective eq
    · intro hm
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp hm
      have coreEq : finishSlot x = Sum.inl r := e.injective eq
      change x ∈ [BernsteinBoxFields.Register.reward, .productWork, .rankDifference, .output] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact hWrites _ (by decide) (Sum.inl.inj coreEq).symm
  refine tail.trans ?_
  by_cases used : ∃ f : BernsteinLikelihoodExecution.Field k l, lookupSlot f = .inl r
  · obtain ⟨f, eq⟩ := used
    have atSlot : a.likelihoodFields f = e (.inl r) := congrArg e eq
    rw [← atSlot]
    rcases f with ((i | (p | q)) | (d | (_ | _)))
    · cases eq
    · cases eq
    · cases eq
    · exact (BernsteinLikelihoodExecution.result_grid_words a.likelihoodFields hk hl s).1 d
    · exact (BernsteinLikelihoodExecution.result_grid_words a.likelihoodFields hk hl s).2
    · exact BernsteinLikelihoodExecution.result_one a.likelihoodFields hk hl s
  · exact BernsteinLikelihoodExecution.result_preservesOutside a.likelihoodFields hk hl s _
      (fun f eq => used ⟨f, (e.injective eq).symm⟩)

theorem gridRhs_preservesOutside (e : MajorantBank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (s : RegisterState R) (H bits : ℕ) (r : R) (outside : r ∉ Set.range e) :
    (gridRhsOutput (gridLayout e) (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt)
      s ix iy H bits).bank r = s.bank r := by
  apply gridRhsOutput_other
  · intro f h
    exact outside ⟨lookupSlot f, h.symm⟩
  · rintro ⟨f, h⟩
    exact outside ⟨terminalView f, h⟩
  · intro h
    obtain ⟨f, _, eq⟩ := List.mem_map.mp h
    exact outside ⟨finishSlot f, eq⟩

/-- Preserve a core word that is disjoint from both likelihood inputs and arithmetic writes. -/
theorem gridRhs_core_other (e : MajorantBank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (s : RegisterState R) (H bits : ℕ) (r : BernsteinFieldBank.Register k l)
    (_hLookup : ∀ i, r ≠ .simplexDigit i)
    (_hGrid : r ≠ .persistent .grid) (_hOne : r ≠ .persistent .one)
    (hWrites : ∀ x ∈ finishWrites, r ≠ BernsteinFieldBank.boxView
      (Function.Embedding.refl (BernsteinFieldBank.Register k l)) x) :
    (gridRhsOutput (gridLayout e) (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt)
      s ix iy H bits).bank (e (.inl r)) = s.bank (e (.inl r)) :=
  gridRhs_core_preserved e ix iy s H bits r hWrites

end

private def extraIsScratch {k l : ℕ} : MajorantExtra k l → Bool
  | .inl (.inl (.inl (.inr _))) => false
  | .inl (.inr (.inl (.inl _))) => false
  | .inl (.inr (.inr (.inl _))) => false
  | .inr (.inr _) => false
  | _ => true

noncomputable def majorantScratch {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R) : List R := by
  classical
  letI : Fintype (MajorantExtra k l) := inferInstanceAs
    (Fintype (Register k l ⊕ ((Fin k ⊕ Fin l) ⊕ (Fin k × Fin l))))
  exact (Finset.univ.filter (fun r : MajorantExtra k l => extraIsScratch r = true)).toList.map (e ∘ Sum.inr)

theorem mem_majorantScratch {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R) (r : R) :
    r ∈ majorantScratch e ↔ ∃ x : MajorantExtra k l, extraIsScratch x = true ∧ e (.inr x) = r := by
  classical
  simp [majorantScratch, Function.comp_def]

theorem core_outside_majorantScratch {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R)
    (r : BernsteinFieldBank.Register k l) : e (.inl r) ∉ majorantScratch e := by
  rintro h
  obtain ⟨x, _, eq⟩ := (mem_majorantScratch e _).mp h
  exact Sum.inr_ne_inl (e.injective eq)

theorem probability_outside_majorantScratch {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R)
    (p : Fin k × Fin l) : e (sourceSlot p) ∉ majorantScratch e := by
  rintro h
  obtain ⟨x, hx, eq⟩ := (mem_majorantScratch e _).mp h
  obtain rfl := Sum.inr.inj (e.injective eq)
  cases hx

theorem leftDistortion_outside_majorantScratch {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R)
    (p : Fin k × Fin k) : e (terminalSlot (distortionLeft p)) ∉ majorantScratch e := by
  rintro h
  obtain ⟨x, hx, eq⟩ := (mem_majorantScratch e _).mp h
  obtain rfl := Sum.inr.inj (e.injective eq)
  cases hx

theorem rightDistortion_outside_majorantScratch {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R)
    (p : Fin l × Fin l) : e (terminalSlot (distortionRight p)) ∉ majorantScratch e := by
  rintro h
  obtain ⟨x, hx, eq⟩ := (mem_majorantScratch e _).mp h
  obtain rfl := Sum.inr.inj (e.injective eq)
  cases hx

theorem entropyConstant_outside_majorantScratch {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R)
    (j : Fin 6) : e (terminalSlot (entropy (ReducerEntropyLayout.constant j))) ∉ majorantScratch e := by
  rintro h
  obtain ⟨x, hx, eq⟩ := (mem_majorantScratch e _).mp h
  obtain rfl := Sum.inr.inj (e.injective eq)
  cases hx

theorem likelihood_in_majorantScratch {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R)
    (p : Fin k × Fin l) : e (terminalSlot (likelihood p)) ∈ majorantScratch e :=
  (mem_majorantScratch e _).mpr ⟨.inl (likelihood p), rfl, rfl⟩

theorem entropySum_in_majorantScratch {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R)
    (j : Fin 3) : e (terminalSlot (entropy (ReducerEntropyLayout.sum j))) ∈ majorantScratch e :=
  (mem_majorantScratch e _).mpr ⟨.inl (entropy (ReducerEntropyLayout.sum j)), rfl, rfl⟩

theorem entropyQuery_in_majorantScratch {R : Type} {k l : ℕ} (e : MajorantBank k l ↪ R)
    (q : ReducerEntropyQueries.Query k l) (f : ReducerEntropyLayout.Local) :
    e (terminalSlot (entropy (ReducerEntropyLayout.localAt q f))) ∈ majorantScratch e :=
  (mem_majorantScratch e _).mpr ⟨.inl (entropy (ReducerEntropyLayout.localAt q f)), rfl, rfl⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminal
