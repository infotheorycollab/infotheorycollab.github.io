import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedChannelRows
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeFiniteSum
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeStrictOrder

/-! Finite input encoding and validation for the profile algorithm. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.MacMaxErrorSwitching (WeightTable)
open InfoTheory.PaperProofs.MacMaxErrorSwitching.FiniteErrorTables (encodeWeights weight weight_encodeWeights)
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (decodeBudgetRational decode_natRationalCode natRationalCode rationalCodeLT
    rationalCodeLT_correct rationalCodeLT_primrec)

/-- Channel table, alphabet sizes, delay fraction, and two rational ray weights. -/
abbrev CodedProfileInput := WeightTable × (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

namespace CodedProfileInput

abbrev k₁ (z : CodedProfileInput) := z.2.1.1
abbrev k₂ (z : CodedProfileInput) := z.2.1.2.1
abbrev kY (z : CodedProfileInput) := z.2.1.2.2
abbrev a (z : CodedProfileInput) := z.2.2.1.1
abbrev b (z : CodedProfileInput) := z.2.2.1.2
abbrev w₁ (z : CodedProfileInput) := z.2.2.2.1
abbrev w₂ (z : CodedProfileInput) := z.2.2.2.2

def weights (z : CodedProfileInput) (i : Fin z.k₁) (j : Fin z.k₂) (y : Fin z.kY) : ℕ :=
  weight z.1 i j y

/-- Read only entries in the stated shape. -/
def table (z : CodedProfileInput) : WeightTable :=
  (List.range z.k₁).map fun i =>
    (List.range z.k₂).map fun j =>
      (List.range z.kY).map fun y => weight z.1 i j y

theorem table_primrec : Primrec table := by
  unfold table
  have hk₁ : Primrec k₁ := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hk₂ : Primrec k₂ := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hkY : Primrec kY := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  apply Primrec.list_map (Primrec.list_range.comp hk₁)
  unfold Primrec₂
  apply Primrec.list_map (Primrec.list_range.comp (hk₂.comp Primrec.fst))
  unfold Primrec₂
  apply Primrec.list_map (Primrec.list_range.comp (hkY.comp (Primrec.fst.comp Primrec.fst)))
  unfold Primrec₂
  let T := ((CodedProfileInput × ℕ) × ℕ) × ℕ
  have hZ : Primrec (fun x : T => x.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hI : Primrec (fun x : T => x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hJ : Primrec (fun x : T => x.1.2) := Primrec.snd.comp Primrec.fst
  exact (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp
    ((Primrec.list_getD []).comp hZ hI) hJ) Primrec.snd

private theorem map_range_eq_ofFn {A : Type*} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem table_eq_encodeWeights (z : CodedProfileInput) : z.table = encodeWeights z.weights := by
  unfold table encodeWeights weights
  rw [map_range_eq_ofFn]
  congr 1
  funext i
  rw [map_range_eq_ofFn]
  congr 1
  funext j
  exact map_range_eq_ofFn _ _

def Valid (z : CodedProfileInput) : Prop :=
  0 < z.k₁ ∧ 0 < z.k₂ ∧ 0 < z.kY ∧ 0 < z.a ∧ z.a < z.b ∧
  0 < codedChannelDenominator z.table z.k₁ z.k₂ z.kY ∧
  rationalCodeLT (natRationalCode 0, z.w₁) ∧ rationalCodeLT (natRationalCode 0, z.w₂)

instance (z : CodedProfileInput) : Decidable z.Valid := by
  unfold Valid
  infer_instance

theorem valid_primrec : PrimrecPred Valid := by
  have hk₁ : Primrec k₁ := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hk₂ : Primrec k₂ := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hkY : Primrec kY := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have ha : Primrec a := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec b := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hw₁ : Primrec w₁ := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hw₂ : Primrec w₂ := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.nat_lt.comp (Primrec.const 0) hk₁).and
    ((Primrec.nat_lt.comp (Primrec.const 0) hk₂).and
    ((Primrec.nat_lt.comp (Primrec.const 0) hkY).and
    ((Primrec.nat_lt.comp (Primrec.const 0) ha).and
    ((Primrec.nat_lt.comp ha hb).and
    ((Primrec.nat_lt.comp (Primrec.const 0)
      (codedChannelDenominator_primrec table_primrec hk₁ hk₂ hkY)).and
    ((rationalCodeLT_primrec.comp ((Primrec.const _).pair hw₁)).and
      (rationalCodeLT_primrec.comp ((Primrec.const _).pair hw₂))))))))

theorem valid_iff (z : CodedProfileInput) : z.Valid ↔
    0 < z.k₁ ∧ 0 < z.k₂ ∧ 0 < z.kY ∧ 0 < z.a ∧ z.a < z.b ∧
    (∀ i j, 0 < ∑ y, z.weights i j y) ∧
    0 < decodeBudgetRational z.w₁ ∧ 0 < decodeBudgetRational z.w₂ := by
  unfold Valid
  simp only [rationalCodeLT_correct, decode_natRationalCode, Nat.cast_zero]
  rw [table_eq_encodeWeights, codedChannelDenominator_eq]
  have hprod : 0 < (∏ i : Fin z.k₁, ∏ j : Fin z.k₂, ∑ y, z.weights i j y) ↔
      ∀ i j, 0 < ∑ y, z.weights i j y := by
    simp only [Nat.pos_iff_ne_zero, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]
  rw [hprod]

theorem weights_encoded {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (a b w₁ w₂ : ℕ) :
    weights (encodeWeights v, (k₁, k₂, kY), (a, b), (w₁, w₂)) = v := by
  funext i j y
  exact weight_encodeWeights v i j y

end CodedProfileInput

run_cmd do
  for decl in #[``CodedProfileInput.table_primrec, ``CodedProfileInput.table_eq_encodeWeights,
      ``CodedProfileInput.valid_primrec, ``CodedProfileInput.valid_iff,
      ``CodedProfileInput.weights_encoded] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on nonstandard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
