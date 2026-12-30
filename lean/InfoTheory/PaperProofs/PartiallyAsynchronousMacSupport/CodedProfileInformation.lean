import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedProfileCounts
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedChannelRows
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedTripleInformation

/-! Pointwise evaluation of the profile information integrand from natural codes. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.MacMaxErrorSwitching (WeightTable)
open InfoTheory.PaperProofs.MacMaxErrorSwitching.FiniteErrorTables (encodeWeights)
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant (decodeBudgetRational)

def profileSubsetCode : SubsetId → ℕ
  | .s1 => 0
  | .s2 => 1
  | .s12 => 2

/-- A common denominator for the joint probability law at any pair of profile cells. -/
def codedProfileJointDenominator (v : WeightTable) (shape : ℕ × ℕ × ℕ) (k : ℕ) : ℕ :=
  k * k * codedChannelDenominator v shape.1 shape.2.1 shape.2.2

theorem codedProfileJointDenominator_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape : A → ℕ × ℕ × ℕ} {k : A → ℕ}
    (hv : Primrec v) (hs : Primrec shape) (hk : Primrec k) :
    Primrec (fun a => codedProfileJointDenominator (v a) (shape a) (k a)) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp hk hk) (codedChannelDenominator_primrec hv
    (Primrec.fst.comp hs) (Primrec.fst.comp (Primrec.snd.comp hs)) (Primrec.snd.comp (Primrec.snd.comp hs)))

/-- Unnormalized joint mass at cells `i,j` for profiles with codes `p,q`. -/
def codedProfileJointMass (v : WeightTable) (shape : ℕ × ℕ × ℕ) (k p q i j : ℕ)
    (xyz : ℕ × ℕ × ℕ) : ℕ :=
  codedProfileCount shape.1 k p i xyz.1 * codedProfileCount shape.2.1 k q j xyz.2.1 *
    codedChannelNumerator v shape.1 shape.2.1 shape.2.2 xyz.1 xyz.2.1 xyz.2.2

theorem codedProfileJointMass_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape xyz : A → ℕ × ℕ × ℕ} {k p q i j : A → ℕ}
    (hv : Primrec v) (hs : Primrec shape) (hk : Primrec k) (hp : Primrec p) (hq : Primrec q)
    (hi : Primrec i) (hj : Primrec j) (hxyz : Primrec xyz) :
    Primrec (fun a => codedProfileJointMass (v a) (shape a) (k a) (p a) (q a) (i a) (j a) (xyz a)) := by
  have hs₁ := Primrec.fst.comp hs
  have hs₂ := Primrec.fst.comp (Primrec.snd.comp hs)
  have hsY := Primrec.snd.comp (Primrec.snd.comp hs)
  have h₁ := Primrec.fst.comp hxyz
  have h₂ := Primrec.fst.comp (Primrec.snd.comp hxyz)
  have hY := Primrec.snd.comp (Primrec.snd.comp hxyz)
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (codedProfileCount_primrec hs₁ hk hp hi h₁)
      (codedProfileCount_primrec hs₂ hk hq hj h₂))
    (codedChannelNumerator_primrec hv hs₁ hs₂ hsY h₁ h₂ hY)

/-- Evaluate one subset's information quantity in the selected pair of cells. -/
def codedProfileInformation (n : ℕ) (v : WeightTable) (shape : ℕ × ℕ × ℕ)
    (k p q i j s : ℕ) : ℕ :=
  codedTripleInformation n shape (codedProfileJointDenominator v shape k)
    (codedProfileJointMass v shape k p q i j) s

theorem codedProfileInformation_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {shape : A → ℕ × ℕ × ℕ} {n k p q i j s : A → ℕ}
    (hn : Primrec n) (hv : Primrec v) (hs : Primrec shape) (hk : Primrec k) (hp : Primrec p)
    (hq : Primrec q) (hi : Primrec i) (hj : Primrec j) (hslot : Primrec s) :
    Primrec (fun a => codedProfileInformation (n a) (v a) (shape a) (k a) (p a) (q a) (i a) (j a) (s a)) :=
  codedTripleInformation_primrec hn hs (codedProfileJointDenominator_primrec hv hs hk)
    (codedProfileJointMass_primrec (hv.comp Primrec.fst) (hs.comp Primrec.fst) (hk.comp Primrec.fst)
      (hp.comp Primrec.fst) (hq.comp Primrec.fst) (hi.comp Primrec.fst) (hj.comp Primrec.fst) Primrec.snd).to₂ hslot

theorem codedProfileInformation_error {k₁ k₂ kY m k n : ℕ}
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hw : ∀ x₁ x₂ y, W.trans (x₁, x₂) y = (v x₁ x₂ y : ℝ) / ∑ z, (v x₁ x₂ z : ℝ))
    (hk : 0 < k) (hn : 0 < n) (p : Fin m → SimplexCounts (Fin k₁) k)
    (q : Fin m → SimplexCounts (Fin k₂) k) (i j : Fin m) (S : SubsetId) :
    |(decodeBudgetRational (codedProfileInformation n (encodeWeights v) (k₁, k₂, kY) k
        (encodeCodedPhaseProfile p).val (encodeCodedPhaseProfile q).val i.val j.val (profileSubsetCode S)) : ℝ) -
      macF_S W S ((p i).toProbDist hk) ((q j).toProbDist hk)| ≤ 4 * (1 / (n : ℝ)) := by
  let C := codedChannelDenominator (encodeWeights v) k₁ k₂ kY
  let den := codedProfileJointDenominator (encodeWeights v) (k₁, k₂, kY) k
  let mass := codedProfileJointMass (encodeWeights v) (k₁, k₂, kY) k
    (encodeCodedPhaseProfile p).val (encodeCodedPhaseProfile q).val i.val j.val
  let J := W.joint (((p i).toProbDist hk).prod ((q j).toProbDist hk))
  have hC : 0 < C := codedChannelDenominator_pos v hv
  have hd : 0 < den := by change 0 < k * k * C; positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hm (x₁ : Fin k₁) (x₂ : Fin k₂) (y : Fin kY) :
      (mass (x₁.val, x₂.val, y.val) : ℝ) / den = J.pmf ((x₁, x₂), y) := by
    have hchan : (codedChannelNumerator (encodeWeights v) k₁ k₂ kY x₁ x₂ y : ℝ) / C =
        W.trans (x₁, x₂) y := by
      rw [hw]
      simpa only [C, Rat.cast_div, Rat.cast_natCast, Rat.cast_sum] using
        congrArg ((↑) : ℚ → ℝ) (codedChannelFraction_eq v hv x₁ x₂ y)
    unfold mass codedProfileJointMass J DMC.joint ProbDist.prod SimplexCounts.toProbDist
    simp only [codedProfileCount_encode, Nat.cast_mul]
    rw [← hchan]
    change _ / ((k * k * C : ℕ) : ℝ) = _
    push_cast
    field_simp
  have h := codedTripleInformation_error J mass hd hm hn (profileSubsetCode S)
  cases S <;> simpa [codedProfileInformation, den, mass, tripleInformation, profileSubsetCode, macF_S, J] using h

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileInformation_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileInformation_error] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
