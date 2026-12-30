import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedProfileInput
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedProfileStageBounds
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileBracketConvergence
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalChannelCoverage
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.UniformBracketSearch

/-! A single terminating rational bracket algorithm for the continuum profile bound. -/

open Filter InfoTheory InfoTheory.Problems.PartiallyAsynchronousMac
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.MacMaxErrorSwitching (WeightTable)
open InfoTheory.PaperProofs.MacMaxErrorSwitching.FiniteErrorTables (encodeWeights)
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant (decodeBudgetRational)

private def profileCode (f : WeightTable →
    (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (q : CodedProfileInput × ℕ) : ℕ :=
  f q.1.table q.1.2.1 q.1.w₁ q.1.w₂ q.1.a q.1.b (rationalProfileStageIndex q.1.b q.2)

private theorem profileCode_primrec
    {f : WeightTable → (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : ∀ {v shape w₁ w₂ a b t}, Primrec (α := CodedProfileInput × ℕ) v →
      Primrec shape → Primrec w₁ → Primrec w₂ → Primrec a → Primrec b → Primrec t →
      Primrec (fun q => f (v q) (shape q) (w₁ q) (w₂ q) (a q) (b q) (t q))) :
    Primrec (profileCode f) := by
  have hshape : Primrec (fun q : CodedProfileInput × ℕ => q.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hfrac : Primrec (fun q : CodedProfileInput × ℕ => q.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hweights : Primrec (fun q : CodedProfileInput × ℕ => q.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hb : Primrec (fun q : CodedProfileInput × ℕ => q.1.b) := Primrec.snd.comp hfrac
  have ht : Primrec (fun q : CodedProfileInput × ℕ => rationalProfileStageIndex q.1.b q.2) :=
    Primrec.succ.comp (Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hb) (Primrec.const 3)))
  exact hf (CodedProfileInput.table_primrec.comp Primrec.fst) hshape
    (Primrec.fst.comp hweights) (Primrec.snd.comp hweights) (Primrec.fst.comp hfrac) hb ht

private noncomputable def profileTarget (z : CodedProfileInput) : ℝ :=
  if h : z.Valid then
    profileUpperBound (macOfWeights z.weights ((CodedProfileInput.valid_iff z).1 h).2.2.2.2.2.1)
      ((z.a : ℝ) / z.b) (decodeBudgetRational z.w₁) (decodeBudgetRational z.w₂)
  else 0

private theorem profileCode_brackets (z : CodedProfileInput) (hz : z.Valid) :
    let l := fun k => (decodeBudgetRational (profileCode codedProfileStageLower (z, k)) : ℝ)
    let u := fun k => (decodeBudgetRational (profileCode codedProfileStageUpper (z, k)) : ℝ)
    (∀ k, l k ≤ profileTarget z ∧ profileTarget z ≤ u k) ∧
      Tendsto (fun k => u k - l k) atTop (𝓝 0) := by
  obtain ⟨hk₁, hk₂, hkY, ha, hab, hv, hw₁, hw₂⟩ := (CodedProfileInput.valid_iff z).1 hz
  let : Nonempty (Fin z.k₁) := ⟨⟨0, hk₁⟩⟩
  let : Nonempty (Fin z.k₂) := ⟨⟨0, hk₂⟩⟩
  let : Nonempty (Fin z.kY) := ⟨⟨0, hkY⟩⟩
  let W := macOfWeights z.weights hv
  have hb := ha.trans hab
  have h₁ : (0 : ℝ) < decodeBudgetRational z.w₁ := by exact_mod_cast hw₁
  have h₂ : (0 : ℝ) < decodeBudgetRational z.w₂ := by exact_mod_cast hw₂
  have hW : ∀ i j y, W.trans (i, j) y =
      (z.weights i j y : ℝ) / ∑ v, (z.weights i j v : ℝ) := fun _ _ _ => rfl
  simp only [profileTarget, dite_eq_left hz]
  refine profileStageBrackets_of_bounds W h₁ h₂ ha hab _ _ (fun k => ?_) (fun k => ?_)
  · simpa only [profileCode, CodedProfileInput.table_eq_encodeWeights, profileStageLowerValue] using
      codedProfileStageLower_bounds W z.weights hv hW hw₁ hw₂ hb
        (rationalProfileStageIndex_pos z.b k) (a := z.a)
  · have ht := rationalProfileStageIndex_pos z.b k
    have hne := profileUpperBins_nonempty ha hb ht (rationalProfileStageIndex_large ha hb k)
    simpa only [profileCode, CodedProfileInput.table_eq_encodeWeights, profileStageUpperValue] using
      codedProfileStageUpper_bounds W z.weights hv hW hw₁ hw₂ hb ht hne

private theorem codedProfileBrackets :
    ∃ solve : CodedProfileInput × ℕ → ℕ × ℕ, Computable solve ∧
      ∀ z ε, z.Valid → 0 < decodeBudgetRational ε →
        (decodeBudgetRational (solve (z, ε)).1 : ℝ) ≤ profileTarget z ∧
        profileTarget z ≤ (decodeBudgetRational (solve (z, ε)).2 : ℝ) ∧
        decodeBudgetRational (solve (z, ε)).2 - decodeBudgetRational (solve (z, ε)).1 <
          decodeBudgetRational ε := by
  have hL := profileCode_primrec (f := codedProfileStageLower) codedProfileStageLower_primrec
  have hU := profileCode_primrec (f := codedProfileStageUpper) codedProfileStageUpper_primrec
  obtain ⟨solve, hsolve, h⟩ :=
    uniform_computable_rational_brackets (fun z : CodedProfileInput => decide z.Valid)
    CodedProfileInput.valid_primrec.decide.to_comp profileTarget _ _ hL.to_comp hU.to_comp
    (fun z h => (profileCode_brackets z (of_decide_eq_true h)).1)
    (fun z h => (profileCode_brackets z (of_decide_eq_true h)).2)
  exact ⟨solve, hsolve, fun z ε hz hε => h z ε (decide_eq_true hz) hε⟩

/-- The same algorithm encloses the profile bound of every rational MAC to any
positive rational tolerance, with both ray weights supplied in the input. -/
theorem uniform_coded_profile_brackets :
    ∃ solve : CodedProfileInput × ℕ → ℕ × ℕ, Computable solve ∧
      ∀ {k₁ k₂ kY a b w₁ w₂ ε : ℕ}
        (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY))
        (p : (Fin k₁ × Fin k₂) → Fin kY → ℚ),
        (∀ x y, (p x y : ℝ) = W.trans x y) →
        0 < k₁ → 0 < k₂ → 0 < kY → 0 < a → a < b →
        0 < decodeBudgetRational w₁ → 0 < decodeBudgetRational w₂ →
        0 < decodeBudgetRational ε →
        let z : CodedProfileInput :=
          (encodeWeights (rationalTransitionWeights p), (k₁, k₂, kY), (a, b), (w₁, w₂))
        let u := profileUpperBound W ((a : ℝ) / b) (decodeBudgetRational w₁) (decodeBudgetRational w₂)
        (decodeBudgetRational (solve (z, ε)).1 : ℝ) ≤ u ∧
          u ≤ (decodeBudgetRational (solve (z, ε)).2 : ℝ) ∧
          decodeBudgetRational (solve (z, ε)).2 - decodeBudgetRational (solve (z, ε)).1 <
            decodeBudgetRational ε := by
  obtain ⟨solve, hsolve, hok⟩ := codedProfileBrackets
  refine ⟨solve, hsolve, ?_⟩
  intro k₁ k₂ kY a b w₁ w₂ ε W p hp hk₁ hk₂ hkY ha hab h₁ h₂ hε
  let v := rationalTransitionWeights p
  let z : CodedProfileInput := (encodeWeights v, (k₁, k₂, kY), (a, b), (w₁, w₂))
  have hv : z.weights = v := CodedProfileInput.weights_encoded v a b w₁ w₂
  have hRows : ∀ i j, 0 < ∑ y, z.weights i j y := by
    rw [hv]
    exact rationalTransitionWeights_pos W p hp
  have hz : z.Valid := (CodedProfileInput.valid_iff z).2
    ⟨hk₁, hk₂, hkY, ha, hab, hRows, h₁, h₂⟩
  have hTrans (hh : ∀ i j, 0 < ∑ y, z.weights i j y) : macOfWeights z.weights hh = W := by
    revert hh
    rw [hv]
    intro hh
    exact macOfWeights_rationalTransitionWeights_eq W p hp
  have htarget : profileTarget z =
      profileUpperBound W ((a : ℝ) / b) (decodeBudgetRational w₁) (decodeBudgetRational w₂) := by
    rw [profileTarget, dite_eq_left hz, hTrans]
  simpa only [htarget] using hok z ε hz hε

run_cmd do
  let axioms ← Lean.collectAxioms ``uniform_coded_profile_brackets
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "uniform_coded_profile_brackets uses nonstandard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
