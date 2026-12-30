import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.FiniteErrorTables
import Mathlib.Data.Rat.BigOperators

/-! A common integer denominator for the rows of a rational multiple-access channel. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.MacMaxErrorSwitching
open FiniteErrorTables (encodeWeights weight weight_encodeWeights rowWeight rowWeight_primrec rowWeight_eq_sum)

/-- Product of the values on the bounded interval `[0, bound)`. -/
def codedNatProduct (bound : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range bound).map f).prod

theorem codedNatProduct_eq (bound : ℕ) (f : ℕ → ℕ) :
    codedNatProduct bound f = ∏ x : Fin bound, f x := by
  have heq : (List.range bound).map f = List.ofFn (fun i : Fin bound => f i) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  rw [codedNatProduct, heq, List.prod_ofFn]

private theorem codedListNatProduct_primrec : Primrec (List.prod : List ℕ → ℕ) := by
  have step : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 * p.2) :=
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr Primrec.id (Primrec.const 1) step).of_eq (by simp [List.prod_eq_foldr])

theorem codedNatProduct_primrec {A : Type*} [Primcodable A] {bound : A → ℕ}
    {f : A → ℕ → ℕ} (hb : Primrec bound) (hf : Primrec₂ f) :
    Primrec (fun x => codedNatProduct (bound x) (f x)) :=
  codedListNatProduct_primrec.comp (Primrec.list_map (Primrec.list_range.comp hb) hf)

/-- Sum the values on the bounded interval `[0, bound)`. -/
def codedNatSum (bound : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range bound).map f).sum

theorem codedNatSum_eq (bound : ℕ) (f : ℕ → ℕ) :
    codedNatSum bound f = ∑ x : Fin bound, f x := by
  have heq : (List.range bound).map f = List.ofFn (fun i : Fin bound => f i) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  rw [codedNatSum, heq, List.sum_ofFn]

theorem codedNatSum_primrec {A : Type*} [Primcodable A] {bound : A → ℕ}
    {f : A → ℕ → ℕ} (hb : Primrec bound) (hf : Primrec₂ f) :
    Primrec (fun x => codedNatSum (bound x) (f x)) :=
  Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp hb) hf)

/-- Every row total divides this product of all channel row totals. -/
def codedChannelDenominator (v : WeightTable) (k₁ k₂ kY : ℕ) : ℕ :=
  codedNatProduct k₁ fun x₁ => codedNatProduct k₂ fun x₂ => rowWeight v kY x₁ x₂

theorem codedChannelDenominator_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {k₁ k₂ kY : A → ℕ}
    (hv : Primrec v) (h₁ : Primrec k₁) (h₂ : Primrec k₂) (hY : Primrec kY) :
    Primrec (fun x => codedChannelDenominator (v x) (k₁ x) (k₂ x) (kY x)) := by
  apply codedNatProduct_primrec h₁
  unfold Primrec₂
  apply codedNatProduct_primrec (h₂.comp Primrec.fst)
  have p : Primrec (fun x : (A × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
  exact (rowWeight_primrec (hv.comp p) (hY.comp p)
    (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

theorem codedChannelDenominator_eq {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) :
    codedChannelDenominator (encodeWeights v) k₁ k₂ kY =
      ∏ x₁ : Fin k₁, ∏ x₂ : Fin k₂, ∑ y : Fin kY, v x₁ x₂ y := by
  unfold codedChannelDenominator
  simp_rw [codedNatProduct_eq, rowWeight_eq_sum]
  simp only [weight_encodeWeights]

/-- Unnormalized output mass over the common positive denominator. -/
def codedChannelNumerator (v : WeightTable) (k₁ k₂ kY x₁ x₂ y : ℕ) : ℕ :=
  weight v x₁ x₂ y * (codedChannelDenominator v k₁ k₂ kY / rowWeight v kY x₁ x₂)

theorem codedChannelNumerator_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {k₁ k₂ kY x₁ x₂ y : A → ℕ}
    (hv : Primrec v) (hk₁ : Primrec k₁) (hk₂ : Primrec k₂) (hkY : Primrec kY)
    (h₁ : Primrec x₁) (h₂ : Primrec x₂) (hy : Primrec y) :
    Primrec (fun t => codedChannelNumerator (v t) (k₁ t) (k₂ t) (kY t) (x₁ t) (x₂ t) (y t)) := by
  have hweight : Primrec (fun t => weight (v t) (x₁ t) (x₂ t) (y t)) :=
    (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp
      ((Primrec.list_getD []).comp hv h₁) h₂) hy
  exact Primrec.nat_mul.comp hweight (Primrec.nat_div.comp
    (codedChannelDenominator_primrec hv hk₁ hk₂ hkY) (rowWeight_primrec hv hkY h₁ h₂))

theorem codedChannelDenominator_pos {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y) :
    0 < codedChannelDenominator (encodeWeights v) k₁ k₂ kY := by
  rw [codedChannelDenominator_eq]
  exact Finset.prod_pos fun x₁ _ => Finset.prod_pos fun x₂ _ => hv x₁ x₂

theorem codedChannelFraction_eq {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y) (x₁ : Fin k₁) (x₂ : Fin k₂) (y : Fin kY) :
    (codedChannelNumerator (encodeWeights v) k₁ k₂ kY x₁ x₂ y : ℚ) /
      codedChannelDenominator (encodeWeights v) k₁ k₂ kY =
      (v x₁ x₂ y : ℚ) / ∑ z : Fin kY, (v x₁ x₂ z : ℚ) := by
  let C := codedChannelDenominator (encodeWeights v) k₁ k₂ kY
  let D := ∑ z : Fin kY, v x₁ x₂ z
  have hD : 0 < D := hv x₁ x₂
  have hC : 0 < C := codedChannelDenominator_pos v hv
  have hdivides : D ∣ C := by
    dsimp only [C]
    rw [codedChannelDenominator_eq]
    have hin : D ∣ ∏ i : Fin k₂, ∑ j : Fin kY, v x₁ i j :=
      Finset.dvd_prod_of_mem (fun i : Fin k₂ => ∑ j : Fin kY, v x₁ i j) (Finset.mem_univ x₂)
    have hout : (∏ i : Fin k₂, ∑ j : Fin kY, v x₁ i j) ∣
        ∏ r : Fin k₁, ∏ i : Fin k₂, ∑ j : Fin kY, v r i j :=
      Finset.dvd_prod_of_mem (fun r : Fin k₁ => ∏ i : Fin k₂, ∑ j : Fin kY, v r i j)
        (Finset.mem_univ x₁)
    exact hin.trans hout
  have hrow : rowWeight (encodeWeights v) kY x₁ x₂ = D := by
    rw [rowWeight_eq_sum]
    simp only [weight_encodeWeights, D]
  unfold codedChannelNumerator
  rw [weight_encodeWeights, hrow]
  push_cast
  have hmul : ((C / D : ℕ) : ℚ) * (D : ℚ) = C := by exact_mod_cast Nat.div_mul_cancel hdivides
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hCq : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
  rw [show (∑ z : Fin kY, (v x₁ x₂ z : ℚ)) = (D : ℚ) by simp [D, Nat.cast_sum]]
  change (v x₁ x₂ y : ℚ) * ((C / D : ℕ) : ℚ) / (C : ℚ) = (v x₁ x₂ y : ℚ) / (D : ℚ)
  field_simp [hDq, hCq]
  linear_combination (v x₁ x₂ y : ℚ) * hmul

open Lean Elab Command in
run_cmd do
  for decl in #[``codedNatSum_eq, ``codedNatSum_primrec, ``codedNatProduct_eq, ``codedNatProduct_primrec,
      ``codedChannelDenominator_primrec, ``codedChannelNumerator_primrec,
      ``codedChannelDenominator_pos, ``codedChannelFraction_eq] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on non-standard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
