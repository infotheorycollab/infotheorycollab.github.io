import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedChannelRows
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalEntropyArray

/-! Integer pushforward tables and coded entropy approximation for three finite variables. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant (decodeBudgetRational)

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- Sum the joint numerators in one fiber of a marginal label. -/
def codedTripleFiber (shape : ℕ × ℕ × ℕ) (mass label : (ℕ × ℕ × ℕ) → ℕ) (z : ℕ) : ℕ :=
  codedNatSum shape.1 fun i =>
    codedNatSum shape.2.1 fun j =>
      codedNatSum shape.2.2 fun y =>
        if label (i, j, y) = z then mass (i, j, y) else 0

theorem codedTripleFiber_primrec {A : Type*} [Primcodable A]
    {shape : A → ℕ × ℕ × ℕ} {mass label : A → (ℕ × ℕ × ℕ) → ℕ} {z : A → ℕ}
    (hs : Primrec shape) (hm : Primrec₂ mass) (hl : Primrec₂ label) (hz : Primrec z) :
    Primrec (fun a => codedTripleFiber (shape a) (mass a) (label a) (z a)) := by
  unfold codedTripleFiber
  apply codedNatSum_primrec (Primrec.fst.comp hs)
  unfold Primrec₂
  apply codedNatSum_primrec ((Primrec.fst.comp Primrec.snd).comp (hs.comp Primrec.fst))
  unfold Primrec₂
  apply codedNatSum_primrec ((Primrec.snd.comp Primrec.snd).comp (hs.comp (Primrec.fst.comp Primrec.fst)))
  let B := ((A × ℕ) × ℕ) × ℕ
  have hbase : Primrec (fun s : B => s.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun s : B => s.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hj : Primrec (fun s : B => s.1.2) := Primrec.snd.comp Primrec.fst
  have hk : Primrec (fun s : B => s.2) := Primrec.snd
  have hxyz := hi.pair (hj.pair hk)
  exact (Primrec.ite (Primrec.eq.comp (hl.comp hbase hxyz) (hz.comp hbase))
    (hm.comp hbase hxyz) (Primrec.const 0)).to₂

/-- Integer-fraction mass table of a marginal, with entries in label order. -/
def codedTripleMarginal (shape : ℕ × ℕ × ℕ) (den size : ℕ)
    (mass label : (ℕ × ℕ × ℕ) → ℕ) : List (ℕ × ℕ) :=
  (List.range size).map fun z => (codedTripleFiber shape mass label z, den)

theorem codedTripleMarginal_primrec {A : Type*} [Primcodable A]
    {shape : A → ℕ × ℕ × ℕ} {den size : A → ℕ} {mass label : A → (ℕ × ℕ × ℕ) → ℕ}
    (hs : Primrec shape) (hd : Primrec den) (hb : Primrec size) (hm : Primrec₂ mass)
    (hl : Primrec₂ label) :
    Primrec (fun a => codedTripleMarginal (shape a) (den a) (size a) (mass a) (label a)) := by
  have hfst : Primrec (Prod.fst : A × ℕ → A) := Primrec.fst
  have hf := codedTripleFiber_primrec (hs.comp hfst)
    (hm.comp (hfst.comp Primrec.fst) Primrec.snd).to₂
    (hl.comp (hfst.comp Primrec.fst) Primrec.snd).to₂ Primrec.snd
  exact Primrec.list_map (Primrec.list_range.comp hb) (hf.pair (hd.comp hfst)).to₂

/-- A rational fraction in a coded marginal equals the mass of the corresponding pushforward. -/
theorem codedTripleFiber_fraction_eq {k₁ k₂ kY b den : ℕ}
    (J : ProbDist ((Fin k₁ × Fin k₂) × Fin kY)) (mass label : (ℕ × ℕ × ℕ) → ℕ)
    (f : ((Fin k₁ × Fin k₂) × Fin kY) → Fin b)
    (hm : ∀ i : Fin k₁, ∀ j : Fin k₂, ∀ y : Fin kY,
      (mass (i.val, j.val, y.val) : ℝ) / den = J.pmf ((i, j), y))
    (hl : ∀ i : Fin k₁, ∀ j : Fin k₂, ∀ y : Fin kY,
      label (i.val, j.val, y.val) = (f ((i, j), y)).val)
    (z : Fin b) :
    (codedTripleFiber (k₁, k₂, kY) mass label z.val : ℝ) / den = (J.map f).pmf z := by
  unfold codedTripleFiber ProbDist.map
  simp only [Prod.fst, Prod.snd]
  simp_rw [codedNatSum_eq, Nat.cast_sum, Finset.sum_div]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases heq : f ((i, j), y) = z
  · have hval := (hl i j y).trans (congrArg Fin.val heq)
    simp only [heq, hval, ↓reduceIte]
    exact hm i j y
  · have hne : label (i.val, j.val, y.val) ≠ z.val := by
      rw [hl]
      exact fun h => heq (Fin.ext h)
    simp [heq, hne]

/-- Decoded entropy approximation for any finite marginal of a three-variable law. -/
theorem codedTripleMarginalEntropy_error {k₁ k₂ kY b den : ℕ} {A : Type*} [Fintype A]
    (J : ProbDist ((Fin k₁ × Fin k₂) × Fin kY)) (mass label : (ℕ × ℕ × ℕ) → ℕ)
    (f : ((Fin k₁ × Fin k₂) × Fin kY) → A) (e : A ≃ Fin b)
    (hd : 0 < den)
    (hm : ∀ i : Fin k₁, ∀ j : Fin k₂, ∀ y : Fin kY,
      (mass (i.val, j.val, y.val) : ℝ) / den = J.pmf ((i, j), y))
    (hl : ∀ i : Fin k₁, ∀ j : Fin k₂, ∀ y : Fin kY,
      label (i.val, j.val, y.val) = (e (f ((i, j), y))).val)
    {n : ℕ} (hn : 0 < n) :
    |(decodeBudgetRational (codedEntropyApprox n
        (codedTripleMarginal (k₁, k₂, kY) den b mass label)) : ℝ) -
      shannonEntropy (J.map f)| ≤ 1 / (n : ℝ) := by
  let P := J.map (e ∘ f)
  let L := fun z : Fin b => (codedTripleFiber (k₁, k₂, kY) mass label z.val, den)
  let r := fun z : Fin b => ((L z).1 : ℚ) / (L z).2
  have hlist : codedTripleMarginal (k₁, k₂, kY) den b mass label = List.ofFn L := by
    apply List.ext_getElem
    · simp [codedTripleMarginal]
    · intro i h₁ h₂
      simp [codedTripleMarginal, L]
  have hr (z : Fin b) : (r z : ℝ) = P.pmf z := by
    simpa only [r, L, Rat.cast_div, Rat.cast_natCast, P] using
      (codedTripleFiber_fraction_eq J mass label (e ∘ f) hm hl z)
  have hL (z : Fin b) : 0 < (L z).2 ∧ (L z).1 ≤ (L z).2 := by
    have hD : 0 < (L z).2 := hd
    refine ⟨hD, ?_⟩
    have hpmf : P.pmf z ≤ 1 := by
      rw [← P.sum_one]
      exact Finset.single_le_sum (fun i _ => P.nonneg i) (Finset.mem_univ z)
    have hratio : ((L z).1 : ℝ) / (L z).2 ≤ 1 := by
      simpa only [← hr z, r, Rat.cast_div, Rat.cast_natCast] using hpmf
    exact_mod_cast (div_le_one (Nat.cast_pos.mpr hD : (0 : ℝ) < (L z).2)).mp hratio
  have hent : shannonEntropy P = shannonEntropy (J.map f) := by
    change shannonEntropy (J.map (e ∘ f)) = _
    rw [← map_comp_eq]
    exact shannonEntropy_map_equiv e (J.map f)
  rw [hlist, ← hent]
  exact codedEntropyApprox_ofFn_error hn L hL P hr

open Lean in
run_cmd do
  for decl in [``codedTripleFiber_primrec, ``codedTripleMarginal_primrec,
      ``codedTripleFiber_fraction_eq, ``codedTripleMarginalEntropy_error] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
