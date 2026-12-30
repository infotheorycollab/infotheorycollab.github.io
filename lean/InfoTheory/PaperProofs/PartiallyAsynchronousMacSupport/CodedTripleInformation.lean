import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedTripleMarginals
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProbHelpers

/-! Coded information evaluation of a three-variable law with a common denominator. -/

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (decodeBudgetRational addRationalCode addRationalCode_primrec decode_addRationalCode
    negateRationalCode negateRationalCode_primrec decode_negateRationalCode)

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

private def codedEntropyAt (n : ℕ) (shape : ℕ × ℕ × ℕ) (den size : ℕ)
    (mass label : (ℕ × ℕ × ℕ) → ℕ) : ℕ :=
  codedEntropyApprox n (codedTripleMarginal shape den size mass label)

private theorem codedEntropyAt_primrec {A : Type*} [Primcodable A]
    {n : A → ℕ} {shape : A → ℕ × ℕ × ℕ} {den size : A → ℕ}
    {mass label : A → (ℕ × ℕ × ℕ) → ℕ}
    (hn : Primrec n) (hs : Primrec shape) (hd : Primrec den) (hb : Primrec size)
    (hm : Primrec₂ mass) (hl : Primrec₂ label) :
    Primrec (fun a => codedEntropyAt (n a) (shape a) (den a) (size a) (mass a) (label a)) :=
  codedEntropyApprox_primrec.comp hn (codedTripleMarginal_primrec hs hd hb hm hl)

private def codedEntropySub (x y : ℕ) : ℕ := addRationalCode (x, negateRationalCode y)

private theorem codedEntropySub_primrec : Primrec₂ codedEntropySub :=
  (addRationalCode_primrec.comp
    (Primrec.fst.pair (negateRationalCode_primrec.comp Primrec.snd))).to₂

@[simp] private theorem decode_codedEntropySub (x y : ℕ) :
    decodeBudgetRational (codedEntropySub x y) = decodeBudgetRational x - decodeBudgetRational y := by
  simp only [codedEntropySub, decode_addRationalCode, decode_negateRationalCode, sub_eq_add_neg]

/-- Labels 0, 1, and 2 select `I(X₁;Y|X₂)`, `I(X₂;Y|X₁)`, and
    `I((X₁,X₂);Y)` from the same triple mass function. -/
def codedTripleInformation (n : ℕ) (shape : ℕ × ℕ × ℕ) (den : ℕ)
    (mass : (ℕ × ℕ × ℕ) → ℕ) (s : ℕ) : ℕ :=
  let H := fun size => codedEntropyAt n shape den size mass
  let k₁ := shape.1
  let k₂ := shape.2.1
  let kY := shape.2.2
  let h12 := H (k₁ * k₂) (fun p => p.2.1 + k₂ * p.1)
  let hAll := H (k₁ * k₂ * kY) (fun p => p.2.2 + kY * (p.2.1 + k₂ * p.1))
  let hBase := codedEntropySub h12 hAll
  if s = 0 then
    let hY2 := H (kY * k₂) (fun p => p.2.1 + k₂ * p.2.2)
    let h2 := H k₂ (fun p => p.2.1)
    addRationalCode (hBase, codedEntropySub hY2 h2)
  else if s = 1 then
    let hY1 := H (kY * k₁) (fun p => p.1 + k₁ * p.2.2)
    let h1 := H k₁ Prod.fst
    addRationalCode (hBase, codedEntropySub hY1 h1)
  else
    let hY := H kY (fun p => p.2.2)
    addRationalCode (hBase, hY)

theorem codedTripleInformation_primrec {A : Type*} [Primcodable A]
    {n : A → ℕ} {shape : A → ℕ × ℕ × ℕ} {den s : A → ℕ}
    {mass : A → (ℕ × ℕ × ℕ) → ℕ} (hn : Primrec n) (hs : Primrec shape)
    (hd : Primrec den) (hm : Primrec₂ mass) (hslot : Primrec s) :
    Primrec (fun a => codedTripleInformation (n a) (shape a) (den a) (mass a) (s a)) := by
  let B := A × (ℕ × ℕ × ℕ)
  have hk₁ := Primrec.fst.comp hs
  have hk₂ := Primrec.fst.comp (Primrec.snd.comp hs)
  have hkY := Primrec.snd.comp (Primrec.snd.comp hs)
  have hA : Primrec (Prod.fst : B → A) := Primrec.fst
  have hx₁ : Primrec (fun z : B => z.2.1) := Primrec.fst.comp Primrec.snd
  have hx₂ : Primrec (fun z : B => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hy : Primrec (fun z : B => z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hsize12 := Primrec.nat_mul.comp hk₁ hk₂
  have hlabel12 := Primrec.nat_add.comp hx₂ (Primrec.nat_mul.comp (hk₂.comp hA) hx₁)
  have hlabelAll := Primrec.nat_add.comp hy (Primrec.nat_mul.comp (hkY.comp hA) hlabel12)
  have h12 := codedEntropyAt_primrec hn hs hd hsize12 hm hlabel12.to₂
  have hAll := codedEntropyAt_primrec hn hs hd
    (Primrec.nat_mul.comp hsize12 hkY) hm hlabelAll.to₂
  have hbase := codedEntropySub_primrec.comp h12 hAll
  have hY1 := codedEntropyAt_primrec hn hs hd (Primrec.nat_mul.comp hkY hk₁) hm
    (Primrec.nat_add.comp hx₁ (Primrec.nat_mul.comp (hk₁.comp hA) hy)).to₂
  have hY2 := codedEntropyAt_primrec hn hs hd (Primrec.nat_mul.comp hkY hk₂) hm
    (Primrec.nat_add.comp hx₂ (Primrec.nat_mul.comp (hk₂.comp hA) hy)).to₂
  have h1 := codedEntropyAt_primrec hn hs hd hk₁ hm hx₁.to₂
  have h2 := codedEntropyAt_primrec hn hs hd hk₂ hm hx₂.to₂
  have hY := codedEntropyAt_primrec hn hs hd hkY hm hy.to₂
  exact Primrec.ite (Primrec.eq.comp hslot (Primrec.const 0))
    (addRationalCode_primrec.comp (hbase.pair (codedEntropySub_primrec.comp hY2 h2)))
    (Primrec.ite (Primrec.eq.comp hslot (Primrec.const 1))
      (addRationalCode_primrec.comp (hbase.pair (codedEntropySub_primrec.comp hY1 h1)))
      (addRationalCode_primrec.comp (hbase.pair hY)))

/-- The real information target associated with a coded facet label. -/
noncomputable def tripleInformation {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
    (J : ProbDist ((A × B) × Y)) (s : ℕ) : ℝ :=
  if s = 0 then condMutualInfo (J.map fun t => (t.1.1, t.2, t.1.2))
  else if s = 1 then condMutualInfo (J.map fun t => (t.1.2, t.2, t.1.1))
  else mutualInfo J

theorem codedTripleInformation_error {k₁ k₂ kY den : ℕ}
    (J : ProbDist ((Fin k₁ × Fin k₂) × Fin kY)) (mass : (ℕ × ℕ × ℕ) → ℕ)
    (hd : 0 < den)
    (hm : ∀ i : Fin k₁, ∀ j : Fin k₂, ∀ y : Fin kY,
      (mass (i.val, j.val, y.val) : ℝ) / den = J.pmf ((i, j), y))
    {n : ℕ} (hn : 0 < n) (s : ℕ) :
    |(decodeBudgetRational (codedTripleInformation n (k₁, k₂, kY) den mass s) : ℝ) -
      tripleInformation J s| ≤ 4 * (1 / (n : ℝ)) := by
  let A := Fin k₁
  let B := Fin k₂
  let Y := Fin kY
  let eAll : ((A × B) × Y) ≃ Fin (k₁ * k₂ * kY) :=
    (finProdFinEquiv.prodCongr (Equiv.refl Y)).trans finProdFinEquiv
  have h12 := codedTripleMarginalEntropy_error J mass (fun p => p.2.1 + k₂ * p.1)
    Prod.fst finProdFinEquiv hd hm (fun _ _ _ => rfl) hn
  have hAll := codedTripleMarginalEntropy_error J mass (fun p => p.2.2 + kY * (p.2.1 + k₂ * p.1))
    id eAll hd hm (fun _ _ _ => rfl) hn
  have hId : shannonEntropy (J.map id) = shannonEntropy J :=
    shannonEntropy_map_equiv (Equiv.refl _) J
  rw [hId] at hAll
  have hY2 := codedTripleMarginalEntropy_error J mass (fun p => p.2.1 + k₂ * p.2.2)
    (fun t => (t.2, t.1.2)) finProdFinEquiv hd hm (fun _ _ _ => rfl) hn
  have hY1 := codedTripleMarginalEntropy_error J mass (fun p => p.1 + k₁ * p.2.2)
    (fun t => (t.2, t.1.1)) finProdFinEquiv hd hm (fun _ _ _ => rfl) hn
  have h1 := codedTripleMarginalEntropy_error J mass Prod.fst
    (fun t => t.1.1) (Equiv.refl A) hd hm (fun _ _ _ => rfl) hn
  have h2 := codedTripleMarginalEntropy_error J mass (fun p => p.2.1)
    (fun t => t.1.2) (Equiv.refl B) hd hm (fun _ _ _ => rfl) hn
  have hY := codedTripleMarginalEntropy_error J mass (fun p => p.2.2)
    Prod.snd (Equiv.refl Y) hd hm (fun _ _ _ => rfl) hn
  let e1 : ((A × B) × Y) ≃ A × Y × B :=
    ⟨fun t => (t.1.1, t.2, t.1.2), fun t => ((t.1, t.2.2), t.2.1),
      fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  let e2 : ((A × B) × Y) ≃ B × Y × A :=
    ⟨fun t => (t.1.2, t.2, t.1.1), fun t => ((t.2.2, t.1), t.2.1),
      fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  have he1 : shannonEntropy (J.map fun t => (t.1.1, t.2, t.1.2)) = shannonEntropy J :=
    shannonEntropy_map_equiv e1 J
  have he2 : shannonEntropy (J.map fun t => (t.1.2, t.2, t.1.1)) = shannonEntropy J :=
    shannonEntropy_map_equiv e2 J
  have hswap : shannonEntropy (J.map fun t => (t.1.2, t.1.1)) = shannonEntropy (J.map Prod.fst) := by
    change shannonEntropy (J.map ((Equiv.prodComm A B) ∘ Prod.fst)) = _
    rw [← map_comp_eq]
    exact shannonEntropy_map_equiv _ _
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [codedTripleInformation, tripleInformation, ↓reduceIte, condMutualInfo,
      decode_addRationalCode, decode_codedEntropySub, Rat.cast_add, Rat.cast_sub,
      he1, map_comp_eq, Function.comp_def, codedEntropyAt, abs_le] at *
    exact ⟨by linarith only [h12.1, hY2.1, hAll.2, h2.2],
      by linarith only [h12.2, hY2.2, hAll.1, h2.1]⟩
  rcases eq_or_ne s 1 with rfl | hs1
  · simp only [codedTripleInformation, tripleInformation, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceIte, condMutualInfo, decode_addRationalCode, decode_codedEntropySub,
      Rat.cast_add, Rat.cast_sub, he2, map_comp_eq, Function.comp_def, hswap,
      codedEntropyAt, abs_le] at *
    exact ⟨by linarith only [h12.1, hY1.1, hAll.2, h1.2],
      by linarith only [h12.2, hY1.2, hAll.1, h1.1]⟩
  · have hnonneg : 0 ≤ (1 : ℝ) / n := by positivity
    simp only [codedTripleInformation, tripleInformation, hs0, hs1, ↓reduceIte,
      mutualInfo, decode_addRationalCode, decode_codedEntropySub, Rat.cast_add,
      Rat.cast_sub, codedEntropyAt, probDist_map_fst, probDist_map_snd, abs_le] at *
    exact ⟨by linarith only [h12.1, hY.1, hAll.2, hnonneg],
      by linarith only [h12.2, hY.2, hAll.1, hnonneg]⟩

open Lean in
run_cmd do
  for decl in [``codedTripleInformation_primrec, ``codedTripleInformation_error] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
