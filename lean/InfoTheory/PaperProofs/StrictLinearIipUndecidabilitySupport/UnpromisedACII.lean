import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.ShannonDecision
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Hierarchy

/-! The ACII hierarchy bounds on the whole input space. A failed Shannon-domain
test is a negative answer, even when the underlying semantic implication is vacuous. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

private theorem re_guard {α : Type} [Primcodable α] {p : α → Prop} {f : α → IneqCode}
    (hp : REPred p) (hf : Computable f) : REPred fun x => IsShannonCode (f x) ∧ p x := by
  obtain ⟨b, hb, he⟩ := ComputablePred.computable_iff.mp computable_shannonCode
  unfold REPred at *
  rw [he]
  refine (Partrec.cond (hb.comp hf) hp Partrec.none).of_eq fun x => Part.ext fun a => ?_
  cases a
  cases h : b (f x) <;> simp [h]

private theorem core_guard {α : Type} [Primcodable α] {p : α → Prop} {f : α → IneqCode}
    (hp : CoREPred p) (hf : Computable f) : CoREPred fun x => IsShannonCode (f x) ∧ p x := by
  obtain ⟨b, hb, he⟩ := ComputablePred.computable_iff.mp computable_shannonCode
  unfold CoREPred REPred at *
  rw [he]
  refine (Partrec.cond (hb.comp hf) hp (Partrec.const' (Part.some ()))).of_eq
    fun x => Part.ext fun a => ?_
  cases a
  cases h : b (f x) <;> simp [h]

private theorem antecedent_valid {c : ConditionalCode} (h : IsShannonCode c.antecedent) :
    IIP c.antecedent :=
  (weak_iff_dual _).mpr (shannonDual_subset_dual _ h)

theorem acii_piTwo (hs : REPred SIIP) : PiTwo ACII := by
  have hr : Computable (fun x : (ConditionalCode × ℕ) × ℕ =>
      (x.1.1, x.1.2 + 1, x.2)) :=
    ((Computable.fst.comp Computable.fst).pair
      ((Computable.succ.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))
  have hq := ConditionalCode.prim_combine.to_comp.comp hr
  have hf : Computable (fun x : ConditionalCode × ℕ => x.1.antecedent) :=
    Computable.fst.comp Computable.fst
  refine ⟨_, re_guard (re_exists_nat (re_preimage hs hq)) hf, fun c => ?_⟩
  constructor
  · rintro ⟨hd, hp⟩ m
    exact ⟨hd, (ACIIConclusion_iff_penalties c (antecedent_valid hd)).2.mp hp m⟩
  · intro h
    have hd := (h 0).1
    exact ⟨hd, (ACIIConclusion_iff_penalties c (antecedent_valid hd)).2.mpr fun m => (h m).2⟩

theorem acii_piThree (hw : CoREPred IIP) : PiThree ACII := by
  have hr : Computable (fun x : ConditionalCode × ℕ × ℕ =>
      (x.1, x.2.1 + 1, x.2.2)) :=
    (Computable.fst.pair
      ((Computable.succ.comp (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd)))
  have hq := ConditionalCode.prim_combine.to_comp.comp hr
  have hf : Computable (fun x : ConditionalCode × ℕ × ℕ => x.1.antecedent) :=
    Computable.fst.comp Computable.fst
  refine ⟨_, core_guard (p := fun x : ConditionalCode × ℕ × ℕ =>
    IIP (x.1.combine (x.2.1 + 1) x.2.2)) (re_preimage hw hq) hf, fun c => ?_⟩
  constructor
  · rintro ⟨hd, hp⟩ m
    obtain ⟨k, hk⟩ := (ACIIConclusion_iff_penalties c (antecedent_valid hd)).1.mp hp m
    exact ⟨k, hd, hk⟩
  · intro h
    obtain ⟨_, hd, _⟩ := h 0
    refine ⟨hd, (ACIIConclusion_iff_penalties c (antecedent_valid hd)).1.mpr fun m => ?_⟩
    obtain ⟨k, _, hk⟩ := h m
    exact ⟨k, hk⟩

theorem acii_piTwo_of_weak_computable (h : ComputablePred IIP) : PiTwo ACII :=
  acii_piTwo (strict_re_of_weak_computable h)

theorem weak_undecidable_of_acii_not_piTwo (h : ¬ PiTwo ACII) : ¬ ComputablePred IIP :=
  mt acii_piTwo_of_weak_computable h

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.acii_piTwo,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.acii_piThree,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.acii_piTwo_of_weak_computable,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.weak_undecidable_of_acii_not_piTwo] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
