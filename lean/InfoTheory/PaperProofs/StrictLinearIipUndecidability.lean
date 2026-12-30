import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.EncodedDowling
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.HausdorffGrid
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.VamosBounds
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.FanoBounds
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.ManuscriptAlignment
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.UnpromisedACII
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.InnerHausdorff
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.CanonicalBound
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.DiscreteCutoffs
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.WeakValidity

/-! # Strict linear information inequalities

The margin is the minimum of a linear functional on the normalized almost-entropic
slice. Connected matroid rank vectors admit exact Shannon-type face penalties
with rank-dependent stability. The minimum margin of a valid disjoint sum is the
minimum of its summands' margins. For arbitrary rank-at-most-three lists the
raw-table compiler uses all one-element increments. Unequal singleton weights
force a split into representable rank-at-most-two summands.

The computability theorems preserve the frozen bit-mask inequality predicate.
A primitive recursive Fourier–Motzkin test checks Shannon-type antecedents
for ACII on the full input space. The Dowling reduction explicitly takes the external group and matroid source
hypotheses as inputs. The six effective conditions include finite rational
Hausdorff approximation, obtained by testing a finite primal grid against a
bounded integer grid of linear objectives, then contracting the accepted points
into the normalized slice by an exact rational map. The finite-group cutoff
search uses symmetric group stabilizers. Type-class limits give density,
and weak invalidity is semidecided by an integer product comparison.

The exact Vamós certificate uses 207 integral Shannon
multipliers and the Zhang–Yeung inequality on four blocks. The uniform binary
and ternary linear laws certify dual-boundary points for the two Fano ranks.
-/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

/-- The six conditions in Theorem 3(b), with finite rational outputs inside the slice.
The weak-validity co-enumerability theorem remains an explicit literature input. -/
theorem strict_hierarchy_inner (hw : AboKhamisWeakValidity) :
    (REPred SIIP ↔ CoREPred AMEM) ∧
    (REPred SIIP ↔ CompleteRESystem) ∧
    (REPred SIIP ↔ UniformRationalSupportApproximation) ∧
    (REPred SIIP ↔ UniformInnerHausdorff) ∧
    (REPred SIIP ↔ OffBoundaryDecision) := by
  obtain ⟨h₂,h₃,h₄,h₆⟩ := strict_hierarchy_effective_equivalences hw
  exact ⟨h₂,h₃,h₄,strict_iff_innerHausdorff hw,h₆⟩

theorem acii_piTwo_of_any_condition (hw : AboKhamisWeakValidity)
    (h : REPred SIIP ∨ CoREPred AMEM ∨ CompleteRESystem ∨ UniformRationalSupportApproximation ∨
      UniformInnerHausdorff ∨ OffBoundaryDecision) : PiTwo ACII := by
  obtain ⟨h₂,h₃,h₄,h₅,h₆⟩ := strict_hierarchy_inner hw
  apply acii_piTwo
  rcases h with h|h|h|h|h|h
  · exact h
  · exact h₂.mpr h
  · exact h₃.mpr h
  · exact h₄.mpr h
  · exact h₅.mpr h
  · exact h₆.mpr h

theorem full_collapse_of_weak_computable (h : ComputablePred IIP) :
    REPred SIIP ∧ CoREPred AMEM ∧ CompleteRESystem ∧ UniformRationalSupportApproximation ∧
      UniformInnerHausdorff ∧ OffBoundaryDecision ∧ PiTwo ACII := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := six_way_collapse_of_weak_computable h
  exact ⟨h₁,h₂,h₃,h₄,innerHausdorff_of_ambient h₅,h₆,acii_piTwo h₁⟩

theorem weak_undecidable_of_hierarchy_obstruction
    (h : ¬ REPred SIIP ∨ ¬ CoREPred AMEM ∨ ¬ PiTwo ACII) : ¬ ComputablePred IIP := by
  intro hw
  obtain ⟨h₁,h₂,_,_,_,_,ha⟩ := full_collapse_of_weak_computable hw
  exact h.elim (fun hn => hn h₁) fun h' => h'.elim (fun hn => hn h₂) (fun hn => hn ha)

/-- The weak-validity input on this code domain follows from the integer
product comparison and density of the rational laws. -/
theorem weak_validity : AboKhamisWeakValidity := Cutoff.weak_validity_core

theorem hierarchy_bounds : CoREPred IIP ∧ SigmaTwo SIIP ∧ PiThree ACII :=
  ⟨weak_validity,strict_sigmaTwo weak_validity,acii_piThree weak_validity⟩

theorem strict_hierarchy_unconditional :
    (REPred SIIP ↔ CoREPred AMEM) ∧
    (REPred SIIP ↔ CompleteRESystem) ∧
    (REPred SIIP ↔ UniformRationalSupportApproximation) ∧
    (REPred SIIP ↔ UniformInnerHausdorff) ∧
    (REPred SIIP ↔ OffBoundaryDecision) :=
  strict_hierarchy_inner weak_validity

theorem strict_hierarchy_cutoffs :
    (REPred SIIP ↔ Cutoff.RationalCutoff Cutoff.lawLevels) ∧
    (REPred SIIP ↔ Cutoff.RationalCutoff Cutoff.groupLevels) :=
  ⟨strict_hierarchy_unconditional.2.2.2.1.trans Cutoff.rational_cutoffs.1,
    strict_hierarchy_unconditional.2.2.2.1.trans Cutoff.rational_cutoffs.2⟩

theorem acii_piTwo_collapse
    (h : REPred SIIP ∨ CoREPred AMEM ∨ CompleteRESystem ∨ UniformRationalSupportApproximation ∨
      UniformInnerHausdorff ∨ OffBoundaryDecision) : PiTwo ACII :=
  acii_piTwo_of_any_condition weak_validity h

theorem canonical_unbounded {Word : Type} [Primcodable Word] {wp : Word → Prop}
    (D : RawRank.WordSource wp) (hre : REPred wp) (hu : ¬ ComputablePred wp) :
    (¬ ∃ B : IneqCode → ℕ, Computable B ∧ RawRank.OnSimplifications D B) ∧
    (¬ ∃ b : ℕ → ℕ, Computable b ∧ RawRank.OnSimplifications D (fun c => b c.arity)) :=
  ⟨RawRank.no_computable_canonical_bound D hre hu weak_validity,
    RawRank.no_computable_canonical_arity_bound D hre hu weak_validity⟩

/-- Condition (3) with a common positive denominator per inequality.
The second field stores that denominator minus one. -/
def CompleteRationalRESystem : Prop :=
  ∃ system : RationalEntropyCode → Prop, REPred system ∧
    (∀ c d, system (c,d) → ∀ h, InAlmostEntropicCone c.arity h →
      0 ≤ c.evaluate h / ((d+1:ℕ):ℝ)) ∧
    ∀ n : ℕ, 0 < n → ∀ x : Vector n, ¬ InAlmostEntropicCone n x →
      ∃ c : IneqCode, ∃ d : ℕ, ∃ e : c.arity = n, system (c,d) ∧
        c.evaluate (fun S => x (S.map (finCongr e).toEmbedding)) / ((d+1:ℕ):ℝ) < 0

theorem rational_re_system_iff : CompleteRationalRESystem ↔ CompleteRESystem := by
  constructor
  · rintro ⟨P,hP,hv,hs⟩
    refine ⟨_,re_exists_nat hP,?_,?_⟩
    · rintro c ⟨d,hd⟩
      apply (weak_iff_dual c).mpr
      intro h hh
      rw [IneqCode.pairing_vector]
      simpa only [le_div_iff₀ (show (0:ℝ) < ((d+1:ℕ):ℝ) by positivity),zero_mul]
        using hv c d hd h hh
    · intro n hn x hx
      obtain ⟨c,d,e,hc,ht⟩ := hs n hn x hx
      refine ⟨c,e,⟨d,hc⟩,?_⟩
      simpa only [div_lt_iff₀ (show (0:ℝ) < ((d+1:ℕ):ℝ) by positivity),zero_mul] using ht
  · rintro ⟨P,hP,hv,hs⟩
    refine ⟨fun p => P p.1,re_preimage hP Computable.fst,?_,?_⟩
    · intro c d hc h hh
      have ht := (weak_iff_dual c).mp (hv c hc) h hh
      rw [IneqCode.pairing_vector] at ht
      exact div_nonneg ht (by positivity)
    · intro n hn x hx
      obtain ⟨c,e,hc,ht⟩ := hs n hn x hx
      exact ⟨c,0,e,hc,by simpa using ht⟩

theorem strict_iff_complete_rational_re_system : REPred SIIP ↔ CompleteRationalRESystem :=
  re_strict_iff_complete_system.trans rational_re_system_iff.symm

theorem conditional_strict_complexity {Word : Type} [Primcodable Word] {wp : Word → Prop}
    (D : RawRank.WordSource wp) (hre : REPred wp) (hu : ¬ ComputablePred wp)
    (h : ComputablePred IIP) : REPred SIIP ∧ ¬ CoREPred SIIP ∧ ¬ ComputablePred SIIP :=
  ⟨strict_re_of_weak_computable h,(RawRank.raw_dowling_undecidability D hre hu).1,
    (RawRank.raw_dowling_not_decidable D hre hu).1⟩

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `InfoTheory.PaperProofs.StrictLinearIipUndecidability
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on nonstandard axiom {dependency}"
  unless count > 0 do
    throwError "The strict inequality axiom guard found no public theorems"
  logInfo m!"Strict inequality axiom guard checked {count} theorems"
