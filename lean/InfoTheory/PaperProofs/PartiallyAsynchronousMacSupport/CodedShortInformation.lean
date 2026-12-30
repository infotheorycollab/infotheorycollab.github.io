import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedShortJoint
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedTripleInformation

/-! The coded triple entropy evaluator specialized to the short MAC experiment. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.MacMaxErrorSwitching.FiniteErrorTables
open InfoTheory.PaperProofs.MacMaxErrorSwitching (WeightTable)
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant (decodeBudgetRational)

private theorem entropy_map_relabel {A A' B B' : Type}
    [Fintype A] [Fintype A'] [Fintype B] [Fintype B']
    (P : ProbDist A) (e : A ≃ A') (e' : B ≃ B') (f : A → B) (f' : A' → B')
    (h : f' ∘ e = e' ∘ f) :
    shannonEntropy ((P.map e).map f') = shannonEntropy (P.map f) := by
  rw [map_comp_eq, h, ← map_comp_eq]
  exact shannonEntropy_map_equiv e' (P.map f)

private theorem pmf_map_equiv {A B : Type} [Fintype A] [Fintype B]
    (P : ProbDist A) (e : A ≃ B) (b : B) :
    (P.map e).pmf b = P.pmf (e.symm b) := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha
    have hne : e a ≠ b := fun heq => ha (e.symm_apply_eq.mpr heq.symm).symm
    simp [hne]
  · simp

/-- The three numbered MAC facets have a fixed order in the coded evaluator. -/
def codedShortSubset : SubsetId → ℕ
  | .s1 => 0
  | .s2 => 1
  | .s12 => 2

private theorem tripleInformation_map_words
    {A B Y A' B' Y' : Type} [Fintype A] [Fintype B] [Fintype Y]
    [Fintype A'] [Fintype B'] [Fintype Y']
    (P : ProbDist (A × B × Y)) (ea : A ≃ A') (eb : B ≃ B') (ey : Y ≃ Y')
    (S : SubsetId) :
    let e := (Equiv.prodAssoc A B Y).symm.trans ((ea.prodCongr eb).prodCongr ey)
    tripleInformation (P.map e) (codedShortSubset S) =
      match S with
      | .s1 => condMutualInfo (P.map fun t => (t.1, t.2.2, t.2.1))
      | .s2 => condMutualInfo (P.map fun t => (t.2.1, t.2.2, t.1))
      | .s12 => mutualInfo (P.map fun t => ((t.1, t.2.1), t.2.2)) := by
  let e := (Equiv.prodAssoc A B Y).symm.trans ((ea.prodCongr eb).prodCongr ey)
  have hA := entropy_map_relabel P e ea (fun p => p.1) (fun p => p.1.1) rfl
  have hB := entropy_map_relabel P e eb (fun p => p.2.1) (fun p => p.1.2) rfl
  have hY := entropy_map_relabel P e ey (fun p => p.2.2) Prod.snd rfl
  have hAB := entropy_map_relabel P e (ea.prodCongr eb) (fun p => (p.1, p.2.1)) Prod.fst rfl
  have hBA := entropy_map_relabel P e (eb.prodCongr ea) (fun p => (p.2.1, p.1))
    (fun p => (p.1.2, p.1.1)) rfl
  have hYB := entropy_map_relabel P e (ey.prodCongr eb) (fun p => (p.2.2, p.2.1))
    (fun p => (p.2, p.1.2)) rfl
  have hYA := entropy_map_relabel P e (ey.prodCongr ea) (fun p => (p.2.2, p.1))
    (fun p => (p.2, p.1.1)) rfl
  have hAYB := entropy_map_relabel P e (ea.prodCongr (ey.prodCongr eb))
    (fun p => (p.1, p.2.2, p.2.1)) (fun p => (p.1.1, p.2, p.1.2)) rfl
  have hBYA := entropy_map_relabel P e (eb.prodCongr (ey.prodCongr ea))
    (fun p => (p.2.1, p.2.2, p.1)) (fun p => (p.1.2, p.2, p.1.1)) rfl
  have hAll := entropy_map_relabel P e ((ea.prodCongr eb).prodCongr ey)
    (fun p => ((p.1, p.2.1), p.2.2)) id rfl
  rw [show (P.map e).map id = P.map e by
    simp only [map_comp_eq, Function.id_comp]] at hAll
  change tripleInformation (P.map e) (codedShortSubset S) = _
  cases S with
  | s1 =>
    simp only [codedShortSubset, tripleInformation, ↓reduceIte, condMutualInfo,
      map_comp_eq, Function.comp_def] at *
    rw [hAB, hYB, hAYB, hB]
  | s2 =>
    simp only [codedShortSubset, tripleInformation, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceIte, condMutualInfo, map_comp_eq, Function.comp_def] at *
    rw [hBA, hYA, hBYA, hA]
  | s12 =>
    simp only [codedShortSubset, tripleInformation, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, mutualInfo, ← probDist_map_fst,
      ← probDist_map_snd, map_comp_eq, Function.comp_def] at *
    rw [hAB, hY, hAll]

/-- Coded information for a delay pair and a specified short-block subset constraint. -/
def codedShortInformation (n : ℕ) (v : WeightTable) (k₁ k₂ kY N m d e₁ e₂ p₁ p₂ subset : ℕ) : ℕ :=
  codedTripleInformation n (k₁ ^ m, k₂ ^ m, kY ^ (m + d))
    (codedShortJointDenominator v k₁ k₂ kY N m d)
    (fun t => codedShortJointNumerator v k₁ k₂ kY N m d e₁ e₂ p₁ p₂ t.1 t.2.1 t.2.2) subset

theorem codedShortInformation_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {n k₁ k₂ kY N m d e₁ e₂ p₁ p₂ subset : A → ℕ}
    (hv : Primrec v) (hn : Primrec n) (hk₁ : Primrec k₁) (hk₂ : Primrec k₂) (hkY : Primrec kY)
    (hN : Primrec N) (hm : Primrec m) (hd : Primrec d) (he₁ : Primrec e₁) (he₂ : Primrec e₂)
    (hp₁ : Primrec p₁) (hp₂ : Primrec p₂) (hs : Primrec subset) :
    Primrec (fun x => codedShortInformation (n x) (v x) (k₁ x) (k₂ x) (kY x)
      (N x) (m x) (d x) (e₁ x) (e₂ x) (p₁ x) (p₂ x) (subset x)) := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have shape := (pow.comp hk₁ hm).pair
    ((pow.comp hk₂ hm).pair (pow.comp hkY (Primrec.nat_add.comp hm hd)))
  have den := codedShortJointDenominator_primrec hv hk₁ hk₂ hkY hN hm hd
  have mass := codedShortJointNumerator_primrec (hv.comp Primrec.fst)
    (hk₁.comp Primrec.fst) (hk₂.comp Primrec.fst) (hkY.comp Primrec.fst)
    (hN.comp Primrec.fst) (hm.comp Primrec.fst) (hd.comp Primrec.fst)
    (he₁.comp Primrec.fst) (he₂.comp Primrec.fst) (hp₁.comp Primrec.fst) (hp₂.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact codedTripleInformation_primrec hn shape den mass.to₂ hs

theorem codedShortInformation_error {k₁ k₂ kY n N m d p₁ p₂ : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hn : 0 < n) (hd : d < m) (e₁ e₂ : Fin (d + 1))
    (h₁ : codedDyadicCountsValid (k₁ ^ m) N p₁) (h₂ : codedDyadicCountsValid (k₂ ^ m) N p₂)
    (S : SubsetId) :
    |(decodeBudgetRational (codedShortInformation n (encodeWeights v) k₁ k₂ kY N m d e₁.val e₂.val
      p₁ p₂ (codedShortSubset S)) : ℝ) -
      shortJ_S (macOfWeights v hv) hd (codedDyadicInputDist h₁) (codedDyadicInputDist h₂)
        S e₁.val e₂.val (Nat.le_of_lt_succ e₁.isLt) (Nat.le_of_lt_succ e₂.isLt)| ≤ 4 * (1 / (n : ℝ)) := by
  let J := shortBlockJoint (macOfWeights v hv) hd (codedDyadicInputDist h₁) (codedDyadicInputDist h₂)
    e₁.val e₂.val (Nat.le_of_lt_succ e₁.isLt) (Nat.le_of_lt_succ e₂.isLt)
  let ea : (Fin m → Fin k₁) ≃ Fin (k₁ ^ m) := finFunctionFinEquiv
  let eb : (Fin m → Fin k₂) ≃ Fin (k₂ ^ m) := finFunctionFinEquiv
  let ey : (Fin (m + d) → Fin kY) ≃ Fin (kY ^ (m + d)) := finFunctionFinEquiv
  let e := (Equiv.prodAssoc (Fin m → Fin k₁) (Fin m → Fin k₂) (Fin (m + d) → Fin kY)).symm.trans
    ((ea.prodCongr eb).prodCongr ey)
  let mass (t : ℕ × ℕ × ℕ) :=
    codedShortJointNumerator (encodeWeights v) k₁ k₂ kY N m d e₁.val e₂.val p₁ p₂ t.1 t.2.1 t.2.2
  have hm (x₁ : Fin (k₁ ^ m)) (x₂ : Fin (k₂ ^ m)) (z : Fin (kY ^ (m + d))) :
      (mass (x₁.val, x₂.val, z.val) : ℝ) / codedShortJointDenominator (encodeWeights v) k₁ k₂ kY N m d =
        (J.map e).pmf ((x₁, x₂), z) := by
    rw [pmf_map_equiv]
    exact codedShortJointFraction_eq_real v hv hd e₁ e₂ h₁ h₂ x₁ x₂ z
  have he := codedTripleInformation_error (J.map e) mass
    (codedShortJointDenominator_pos v hv N m d) hm hn (codedShortSubset S)
  rw [show tripleInformation (J.map e) (codedShortSubset S) =
    shortJ_S (macOfWeights v hv) hd (codedDyadicInputDist h₁) (codedDyadicInputDist h₂)
      S e₁.val e₂.val (Nat.le_of_lt_succ e₁.isLt) (Nat.le_of_lt_succ e₂.isLt) by
    exact tripleInformation_map_words J ea eb ey S] at he
  exact he

open Lean Elab Command in
run_cmd do
  for decl in #[``codedShortInformation_primrec, ``codedShortInformation_error] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on non-standard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
