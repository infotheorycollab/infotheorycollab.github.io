import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedProfileAverages
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedProfileExtrema
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileRationalObjectives

/-! Uniform primitive-recursive lower and upper profile stages. -/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.MacMaxErrorSwitching (WeightTable)
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (decodeBudgetRational addRationalCode addRationalCode_primrec decode_addRationalCode
    negateRationalCode negateRationalCode_primrec)

def codedProfileSubsetWeight (w₁ w₂ s : ℕ) : ℕ :=
  if s = 0 then w₁ else if s = 1 then w₂ else addRationalCode (w₁, w₂)

theorem codedProfileSubsetWeight_primrec {A : Type*} [Primcodable A] {w₁ w₂ s : A → ℕ}
    (h₁ : Primrec w₁) (h₂ : Primrec w₂) (hs : Primrec s) :
    Primrec (fun a => codedProfileSubsetWeight (w₁ a) (w₂ a) (s a)) :=
  Primrec.ite (Primrec.eq.comp hs (Primrec.const 0)) h₁
    (Primrec.ite (Primrec.eq.comp hs (Primrec.const 1)) h₂ (addRationalCode_primrec.comp (h₁.pair h₂)))

theorem decode_codedProfileSubsetWeight (w₁ w₂ : ℕ) (S : SubsetId) :
    decodeBudgetRational (codedProfileSubsetWeight w₁ w₂ (profileSubsetCode S)) =
      rationalProfileWeight S (decodeBudgetRational w₁) (decodeBudgetRational w₂) := by
  cases S <;> simp [codedProfileSubsetWeight, profileSubsetCode, rationalProfileWeight, decode_addRationalCode]

def codedProfileSubsetMin (f : ℕ → ℕ) : ℕ := codedProfileMin ([0, 1, 2].map f)

theorem codedProfileSubsetMin_primrec {A : Type*} [Primcodable A] {f : A → ℕ → ℕ}
    (hf : Primrec₂ f) : Primrec (fun x => codedProfileSubsetMin (f x)) :=
  codedProfileMin_primrec.comp (Primrec.list_map (Primrec.const [0, 1, 2]) hf)

def codedProfilePairs (m k₁ k₂ denominator : ℕ) : List (ℕ × ℕ) :=
  (codedPhaseProfiles m k₁ denominator).flatMap fun p =>
    (codedPhaseProfiles m k₂ denominator).map fun q => (p, q)

theorem codedProfilePairs_primrec {A : Type*} [Primcodable A] {m k₁ k₂ denominator : A → ℕ}
    (hm : Primrec m) (h₁ : Primrec k₁) (h₂ : Primrec k₂) (hd : Primrec denominator) :
    Primrec (fun a => codedProfilePairs (m a) (k₁ a) (k₂ a) (denominator a)) :=
  Primrec.list_flatMap (codedPhaseProfiles_primrec hm h₁ hd)
    (Primrec.list_map (codedPhaseProfiles_primrec (hm.comp Primrec.fst) (h₂.comp Primrec.fst)
      (hd.comp Primrec.fst)) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

/-- One lower-grid profile score for a fixed subset. -/
def codedProfileLowerSubset (n : ℕ) (v : WeightTable) (shape : ℕ × ℕ × ℕ)
    (m k p q w₁ w₂ d s : ℕ) : ℕ :=
  codedProfileMin ((List.range (2 * d + 1)).map fun r =>
    codedProfileDivide (codedProfileLowerDelay n v shape m k p q s d r) (codedProfileSubsetWeight w₁ w₂ s))

theorem codedProfileLowerSubset_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape : A → ℕ × ℕ × ℕ} {n m k p q w₁ w₂ d s : A → ℕ}
    (hn : Primrec n) (hv : Primrec v) (hshape : Primrec shape) (hm : Primrec m)
    (hk : Primrec k) (hp : Primrec p) (hq : Primrec q) (hw₁ : Primrec w₁) (hw₂ : Primrec w₂)
    (hd : Primrec d) (hs : Primrec s) :
    Primrec (fun a => codedProfileLowerSubset (n a) (v a) (shape a) (m a) (k a) (p a) (q a)
      (w₁ a) (w₂ a) (d a) (s a)) := by
  have hf := codedProfileLowerDelay_primrec (hn.comp Primrec.fst) (hv.comp Primrec.fst)
    (hshape.comp Primrec.fst) (hm.comp Primrec.fst) (hk.comp Primrec.fst) (hp.comp Primrec.fst)
    (hq.comp Primrec.fst) (hs.comp Primrec.fst) (hd.comp Primrec.fst) Primrec.snd
  have hw := codedProfileSubsetWeight_primrec (A := A × ℕ) (hw₁.comp Primrec.fst) (hw₂.comp Primrec.fst) (hs.comp Primrec.fst)
  exact codedProfileMin_primrec.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hd)))
    (codedProfileDivide_primrec hf hw).to₂)

/-- The lower finite maximum before outward rounding. -/
def codedProfileLowerMaximum (n : ℕ) (v : WeightTable) (shape : ℕ × ℕ × ℕ) (w₁ w₂ a b t : ℕ) : ℕ :=
  let m := profileLowerCells b t
  let d := profileLowerRadius a b t
  codedProfileMax ((codedProfilePairs m shape.1 shape.2.1 t).map fun pq =>
    codedProfileSubsetMin (codedProfileLowerSubset n v shape m t pq.1 pq.2 w₁ w₂ d))

theorem codedProfileLowerMaximum_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape : A → ℕ × ℕ × ℕ} {n w₁ w₂ a b t : A → ℕ}
    (hn : Primrec n) (hv : Primrec v) (hshape : Primrec shape) (hw₁ : Primrec w₁) (hw₂ : Primrec w₂)
    (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) :
    Primrec (fun x => codedProfileLowerMaximum (n x) (v x) (shape x) (w₁ x) (w₂ x) (a x) (b x) (t x)) := by
  let B := A × (ℕ × ℕ)
  have hA : Primrec (Prod.fst : B → A) := Primrec.fst
  have hB : Primrec (Prod.fst : B × ℕ → B) := Primrec.fst
  have hp : Primrec (fun x : B => x.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun x : B => x.2.2) := Primrec.snd.comp Primrec.snd
  have ht2 := Primrec.nat_mul.comp (Primrec.const 2) ht
  have hm : Primrec (fun x => profileLowerCells (b x) (t x)) := Primrec.nat_mul.comp ht2 hb
  have hd : Primrec (fun x => profileLowerRadius (a x) (b x) (t x)) :=
    Primrec.nat_min.comp (Primrec.nat_mul.comp ht2 ha) (Primrec.nat_mul.comp ht hb)
  have hstep := codedProfileLowerSubset_primrec
    (hn.comp (hA.comp hB)) (hv.comp (hA.comp hB)) (hshape.comp (hA.comp hB))
    (hm.comp (hA.comp hB)) (ht.comp (hA.comp hB)) (hp.comp hB) (hq.comp hB)
    (hw₁.comp (hA.comp hB)) (hw₂.comp (hA.comp hB)) (hd.comp (hA.comp hB)) Primrec.snd
  exact codedProfileMax_primrec.comp (Primrec.list_map
    (codedProfilePairs_primrec hm (Primrec.fst.comp hshape) (Primrec.fst.comp (Primrec.snd.comp hshape)) ht)
    (codedProfileSubsetMin_primrec hstep.to₂).to₂)

/-- Logarithmic correction in the continuous upper approximation. -/
def codedProfileUpperCorrection (n t kY : ℕ) : ℕ :=
  codedProfileScale 4 t (codedProfileAlphabetLog n kY)

theorem codedProfileUpperCorrection_primrec {A : Type*} [Primcodable A] {n t kY : A → ℕ}
    (hn : Primrec n) (ht : Primrec t) (hY : Primrec kY) :
    Primrec (fun a => codedProfileUpperCorrection (n a) (t a) (kY a)) :=
  codedProfileScale_primrec (Primrec.const 4) ht (codedProfileAlphabetLog_primrec hn hY)

/-- One upper-grid profile score for a fixed subset. -/
def codedProfileUpperSubset (n : ℕ) (v : WeightTable) (shape : ℕ × ℕ × ℕ)
    (t k p q w₁ w₂ a b s : ℕ) : ℕ :=
  let c := codedProfileUpperCorrection n t shape.2.2
  codedProfileMin ((codedProfileBins a b t).map fun z =>
    codedProfileDivide (addRationalCode (codedProfileUpperBin n v shape t k p q s z, c))
      (codedProfileSubsetWeight w₁ w₂ s))

theorem codedProfileUpperSubset_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape : A → ℕ × ℕ × ℕ} {n t k p q w₁ w₂ a b s : A → ℕ}
    (hn : Primrec n) (hv : Primrec v) (hshape : Primrec shape) (ht : Primrec t)
    (hk : Primrec k) (hp : Primrec p) (hq : Primrec q) (hw₁ : Primrec w₁) (hw₂ : Primrec w₂)
    (ha : Primrec a) (hb : Primrec b) (hs : Primrec s) :
    Primrec (fun x => codedProfileUpperSubset (n x) (v x) (shape x) (t x) (k x) (p x) (q x)
      (w₁ x) (w₂ x) (a x) (b x) (s x)) := by
  have hf := codedProfileUpperBin_primrec (hn.comp Primrec.fst) (hv.comp Primrec.fst)
    (hshape.comp Primrec.fst) (ht.comp Primrec.fst) (hk.comp Primrec.fst) (hp.comp Primrec.fst)
    (hq.comp Primrec.fst) (hs.comp Primrec.fst) Primrec.snd
  have hc := codedProfileUpperCorrection_primrec hn ht (Primrec.snd.comp (Primrec.snd.comp hshape))
  have hw := codedProfileSubsetWeight_primrec (A := A × ℕ) (hw₁.comp Primrec.fst) (hw₂.comp Primrec.fst) (hs.comp Primrec.fst)
  exact codedProfileMin_primrec.comp (Primrec.list_map (codedProfileBins_primrec ha hb ht)
    (codedProfileDivide_primrec (addRationalCode_primrec.comp (hf.pair (hc.comp Primrec.fst))) hw).to₂)

theorem profileUpperMeshDenom_primrec {A : Type*} [Primcodable A] {k₁ k₂ kY n : A → ℕ}
    (h₁ : Primrec k₁) (h₂ : Primrec k₂) (hY : Primrec kY) (hn : Primrec n) :
    Primrec (fun x => profileUpperMeshDenom (k₁ x) (k₂ x) (kY x) (n x)) := by
  let hp := Primrec.nat_mul.comp (Primrec.nat_mul.comp h₁ h₂) hY
  let hB := Primrec.nat_add.comp (Primrec.const 32) (Primrec.nat_mul.comp (Primrec.const 8) hp)
  let hscale := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hB) hn
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_max.comp h₁ h₂))
    ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hscale (Primrec.const 2))

/-- The upper finite maximum before outward rounding. Mesh and entropy precisions are `n`. -/
def codedProfileUpperMaximum (n : ℕ) (v : WeightTable) (shape : ℕ × ℕ × ℕ) (w₁ w₂ a b t : ℕ) : ℕ :=
  let k := profileUpperMeshDenom shape.1 shape.2.1 shape.2.2 n
  codedProfileMax ((codedProfilePairs (t * t) shape.1 shape.2.1 k).map fun pq =>
    codedProfileSubsetMin (codedProfileUpperSubset n v shape t k pq.1 pq.2 w₁ w₂ a b))

theorem codedProfileUpperMaximum_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape : A → ℕ × ℕ × ℕ} {n w₁ w₂ a b t : A → ℕ}
    (hn : Primrec n) (hv : Primrec v) (hshape : Primrec shape) (hw₁ : Primrec w₁) (hw₂ : Primrec w₂)
    (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) :
    Primrec (fun x => codedProfileUpperMaximum (n x) (v x) (shape x) (w₁ x) (w₂ x) (a x) (b x) (t x)) := by
  let B := A × (ℕ × ℕ)
  have hA : Primrec (Prod.fst : B → A) := Primrec.fst
  have hB : Primrec (Prod.fst : B × ℕ → B) := Primrec.fst
  have hp : Primrec (fun x : B => x.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun x : B => x.2.2) := Primrec.snd.comp Primrec.snd
  have h₁ := Primrec.fst.comp hshape
  have h₂ := Primrec.fst.comp (Primrec.snd.comp hshape)
  have hY := Primrec.snd.comp (Primrec.snd.comp hshape)
  have hk := profileUpperMeshDenom_primrec h₁ h₂ hY hn
  have hstep := codedProfileUpperSubset_primrec
    (hn.comp (hA.comp hB)) (hv.comp (hA.comp hB)) (hshape.comp (hA.comp hB))
    (ht.comp (hA.comp hB)) (hk.comp (hA.comp hB)) (hp.comp hB) (hq.comp hB)
    (hw₁.comp (hA.comp hB)) (hw₂.comp (hA.comp hB)) (ha.comp (hA.comp hB)) (hb.comp (hA.comp hB)) Primrec.snd
  exact codedProfileMax_primrec.comp (Primrec.list_map
    (codedProfilePairs_primrec (Primrec.nat_mul.comp ht ht) h₁ h₂ hk)
    (codedProfileSubsetMin_primrec hstep.to₂).to₂)

/-- An outward-rounded lower profile stage. -/
def codedProfileStageLower (v : WeightTable) (shape : ℕ × ℕ × ℕ) (w₁ w₂ a b t : ℕ) : ℕ :=
  addRationalCode (codedProfileLowerMaximum (codedProfilePrecision w₁ w₂ t) v shape w₁ w₂ a b t,
    negateRationalCode (encodeEntropyFraction (1, 4 * t)))

/-- An outward-rounded upper profile stage. -/
def codedProfileStageUpper (v : WeightTable) (shape : ℕ × ℕ × ℕ) (w₁ w₂ a b t : ℕ) : ℕ :=
  addRationalCode (codedProfileUpperMaximum (codedProfilePrecision w₁ w₂ t) v shape w₁ w₂ a b t,
    encodeEntropyFraction (3, 4 * t))

theorem codedProfileStageLower_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape : A → ℕ × ℕ × ℕ} {w₁ w₂ a b t : A → ℕ}
    (hv : Primrec v) (hshape : Primrec shape) (hw₁ : Primrec w₁) (hw₂ : Primrec w₂)
    (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) :
    Primrec (fun x => codedProfileStageLower (v x) (shape x) (w₁ x) (w₂ x) (a x) (b x) (t x)) :=
  addRationalCode_primrec.comp
    ((codedProfileLowerMaximum_primrec (codedProfilePrecision_primrec hw₁ hw₂ ht) hv hshape hw₁ hw₂ ha hb ht).pair
      (negateRationalCode_primrec.comp (encodeEntropyFraction_primrec.comp
        ((Primrec.const 1).pair (Primrec.nat_mul.comp (Primrec.const 4) ht)))))

theorem codedProfileStageUpper_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape : A → ℕ × ℕ × ℕ} {w₁ w₂ a b t : A → ℕ}
    (hv : Primrec v) (hshape : Primrec shape) (hw₁ : Primrec w₁) (hw₂ : Primrec w₂)
    (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) :
    Primrec (fun x => codedProfileStageUpper (v x) (shape x) (w₁ x) (w₂ x) (a x) (b x) (t x)) :=
  addRationalCode_primrec.comp
    ((codedProfileUpperMaximum_primrec (codedProfilePrecision_primrec hw₁ hw₂ ht) hv hshape hw₁ hw₂ ha hb ht).pair
      (encodeEntropyFraction_primrec.comp ((Primrec.const 3).pair (Primrec.nat_mul.comp (Primrec.const 4) ht))))

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileStageLower_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileStageUpper_primrec] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
