import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.BoundB1
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.GGKSense

/-!
# Published theorems that are assumed, not proved

Each input is a named `Prop` about arbitrary finite sources, to be passed as an explicit hypothesis.
None mentions the paper's constructions. The capacity is Core's `secretKeyCapacity`, i.e. the
paper's definition (1).

* `GA_blocks`, `GA_publicMessage`, `GA_randomize`: Gohari–Anantharam, "Information-theoretic key
  agreement of multiple terminals—Part I", *IEEE Trans. Inf. Theory* 56(8), 2010, Theorem 1,
  properties 1, 2 and 5, for two terminals; the theorem states that the secret-key capacity itself
  satisfies them. Version read: authors' preprint of January 23, 2008.
* `MW_oneWay`: Maurer–Wolf, *IEEE Trans. Inf. Theory* 45(2), 1999, Theorem 1 (also property 4 of the
  Gohari–Anantharam theorem).
* `GGK_theorem3`, `GGK_corollary1`: Gohari–Günlü–Kramer, "Coding for positive rate in the source
  model key agreement problem", *IEEE Trans. Inf. Theory* 66(10), 2020, Theorem 3 and Corollary 1
  (with eq. (43), `n = 1`). Version read: arXiv:1709.05174v7. Stated for `GGKPositive`, i.e. for the
  definition of achievability used in that paper.
* `GA_boundB1`: the bound `S ≤ B₁` of Gohari–Anantharam, in the form [GGK, eq. (31)].

The section `Instances` proves an instance of each input, so none is vacuous or contradictory on
these sources.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! ## Derived sources -/

section Derived

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- `n` i.i.d. copies, viewed as one source `(Xⁿ, Yⁿ, Zⁿ)`. -/
noncomputable def blockSource (P : ProbDist (X × Y × Z)) (n : ℕ) :
    ProbDist ((Fin n → X) × (Fin n → Y) × (Fin n → Z)) :=
  (sourcePower P n).map fun s => (fun i => (s i).1, fun i => (s i).2.1, fun i => (s i).2.2)

/-- Alice announces `F = f(X)`: the source `(X, (Y, F), (Z, F))`. -/
noncomputable def announceA {F : Type*} [Fintype F] (P : ProbDist (X × Y × Z)) (f : X → F) :
    ProbDist ((X × F) × (Y × F) × (Z × F)) :=
  P.map fun w => ((w.1, f w.1), (w.2.1, f w.1), (w.2.2, f w.1))

/-- Bob announces `F = f(Y)`. -/
noncomputable def announceB {F : Type*} [Fintype F] (P : ProbDist (X × Y × Z)) (f : Y → F) :
    ProbDist ((X × F) × (Y × F) × (Z × F)) :=
  P.map fun w => ((w.1, f w.2.1), (w.2.1, f w.2.1), (w.2.2, f w.2.1))

/-- Alice and Bob receive independent private randomness `M_A ~ Pa`, `M_B ~ Pb`. -/
noncomputable def randomized {A B : Type*} [Fintype A] [Fintype B] (P : ProbDist (X × Y × Z))
    (Pa : ProbDist A) (Pb : ProbDist B) : ProbDist ((X × A) × (Y × B) × Z) :=
  (P.prod (Pa.prod Pb)).map fun w => ((w.1.1, w.2.1), (w.1.2.1, w.2.2), w.1.2.2)

end Derived

/-! ## The inputs -/

/-- [Gohari–Anantharam 2010, Th. 1, property 1] `S(Xⁿ; Yⁿ ‖ Zⁿ) ≤ n S(X; Y ‖ Z)`. -/
def GA_blocks : Prop :=
  ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] (P : ProbDist (X × Y × Z)) (n : ℕ),
    1 ≤ n → secretKeyCapacity (blockSource P n) ≤ n * secretKeyCapacity P

/-- [Gohari–Anantharam 2010, Th. 1, property 2] A public message `F`, a function of `X` or of `Y`,
    does not increase the capacity: `S(XF; YF ‖ ZF) ≤ S(X; Y ‖ Z)`. -/
def GA_publicMessage : Prop :=
  ∀ (X Y Z F : Type) [Fintype X] [Fintype Y] [Fintype Z] [Fintype F] (P : ProbDist (X × Y × Z)),
    (∀ f : X → F, secretKeyCapacity (announceA P f) ≤ secretKeyCapacity P) ∧
    (∀ f : Y → F, secretKeyCapacity (announceB P f) ≤ secretKeyCapacity P)

/-- [Gohari–Anantharam 2010, Th. 1, property 5] Independent private randomness does not increase the
    capacity: `S(X M_A; Y M_B ‖ Z) ≤ S(X; Y ‖ Z)`. -/
def GA_randomize : Prop :=
  ∀ (X Y Z A B : Type) [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
    (P : ProbDist (X × Y × Z)) (Pa : ProbDist A) (Pb : ProbDist B),
    secretKeyCapacity (randomized P Pa Pb) ≤ secretKeyCapacity P

/-- [Maurer–Wolf 1999, Th. 1] `S(X; Y ‖ Z) ≥ max(I(X;Y) − I(X;Z), I(X;Y) − I(Y;Z))`. -/
def MW_oneWay : Prop :=
  ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] (P : ProbDist (X × Y × Z)),
    mutualInfo (P.map fun w => (w.1, w.2.1)) - mutualInfo (P.map fun w => (w.1, w.2.2)) ≤
        secretKeyCapacity P ∧
    mutualInfo (P.map fun w => (w.1, w.2.1)) - mutualInfo (P.map fun w => (w.2.1, w.2.2)) ≤
        secretKeyCapacity P

/-- [Gohari–Günlü–Kramer 2020, Th. 3] If `q_XY = a(x) b(y) p_XY` with `a, b ≥ 0` and the capacity
    under `q_XY p_{Z|XY}` is positive, so is the capacity under `p_XY p_{Z|XY}`. -/
def GGK_theorem3 : Prop :=
  ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] (P Q : ProbDist (X × Y × Z))
    (a : X → ℝ) (b : Y → ℝ), (∀ x, 0 ≤ a x) → (∀ y, 0 ≤ b y) →
    (∀ x y z, Q.pmf (x, y, z) = a x * b y * P.pmf (x, y, z)) → GGKPositive Q → GGKPositive P

/-- [Gohari–Günlü–Kramer 2020, Cor. 1, in the form (43) with `n = 1`] A one-copy test for a positive
    capacity. -/
def GGK_corollary1 : Prop :=
  ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] (P : ProbDist (X × Y × Z))
    (x₁ x₂ : X) (y₁ y₂ : Y), x₁ ≠ x₂ → y₁ ≠ y₂ →
    0 < pxy P (x₁, y₁) → 0 < pxy P (x₂, y₂) → 0 < pxy P (x₁, y₂) → 0 < pxy P (x₂, y₁) →
    Real.sqrt (pxy P (x₁, y₂) * pxy P (x₂, y₁)) <
      ∑ z, Real.sqrt (P.pmf (x₁, y₁, z) * P.pmf (x₂, y₂, z)) →
    GGKPositive P

/-- [Gohari–Anantharam 2010, in the form Gohari–Günlü–Kramer 2020, eq. (31)] `S ≤ B₁`. -/
def GA_boundB1 : Prop :=
  ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] (P : ProbDist (X × Y × Z)),
    secretKeyCapacity P ≤ boundB1 P

/-! ## Proved instances -/

section Instances

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- `GA_blocks` for `n = 1` and every source. -/
theorem GA_blocks_one (P : ProbDist (X × Y × Z)) :
    secretKeyCapacity (blockSource P 1) ≤ (1 : ℕ) * secretKeyCapacity P := by
  classical
  have h := secretKeyCapacity_map_le P (fun x (_ : Fin 1) => x) (fun y (_ : Fin 1) => y)
    (fun z (_ : Fin 1) => z) (fun z => z 0) (fun z => rfl)
  have e : blockSource P 1 = P.map (fun w => ((fun _ : Fin 1 => w.1), (fun _ : Fin 1 => w.2.1),
      (fun _ : Fin 1 => w.2.2))) := by
    refine Known.Operational.probDist_eq_of_pmf fun c => ?_
    refine ivsk_map_pmf_equiv (Equiv.funUnique (Fin 1) (X × Y × Z)) _ _ (fun s => ?_) _ _
      (fun s => ?_) c
    · show ∏ i, P.pmf (s i) = P.pmf (s default)
      simp
    · have : ∀ i : Fin 1, i = default := fun i => Subsingleton.elim _ _
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
        · rw [this i]; rfl
  rw [e]; simpa using h

/-- `GA_publicMessage` for a constant message and every source. -/
theorem GA_publicMessage_const {F : Type*} [Fintype F] (P : ProbDist (X × Y × Z)) (c : F) :
    secretKeyCapacity (announceA P fun _ => c) ≤ secretKeyCapacity P ∧
      secretKeyCapacity (announceB P fun _ => c) ≤ secretKeyCapacity P :=
  ⟨secretKeyCapacity_map_le P (fun x => (x, c)) (fun y => (y, c)) (fun z => (z, c)) Prod.fst
      fun _ => rfl,
    secretKeyCapacity_map_le P (fun x => (x, c)) (fun y => (y, c)) (fun z => (z, c)) Prod.fst
      fun _ => rfl⟩

/-- `GA_randomize` for deterministic private randomness and every source. -/
theorem GA_randomize_unit (P : ProbDist (X × Y × Z)) (Pa Pb : ProbDist Unit) :
    secretKeyCapacity (randomized P Pa Pb) ≤ secretKeyCapacity P := by
  classical
  have h := secretKeyCapacity_map_le P (fun x => (x, ())) (fun y => (y, ())) (fun z => z)
    (fun z => z) fun _ => rfl
  have e : randomized P Pa Pb = P.map (fun w => ((w.1, ()), (w.2.1, ()), w.2.2)) := by
    unfold randomized
    refine Known.Operational.probDist_eq_of_pmf fun c => ?_
    refine ivsk_map_pmf_equiv (Equiv.prodPUnit (X × Y × Z) |>.symm.trans
      ((Equiv.refl _).prodCongr (Equiv.prodPUnit Unit).symm)).symm _ _ (fun s => ?_) _ _
      (fun s => ?_) c
    swap
    · rfl
    have ha := Pa.sum_one
    have hb := Pb.sum_one
    simp at ha hb
    show P.pmf s.1 * (Pa.pmf s.2.1 * Pb.pmf s.2.2) = P.pmf s.1
    rw [show s.2.1 = () from rfl, show s.2.2 = () from rfl]
    have ha' : Pa.pmf () = 1 := ha
    have hb' : Pb.pmf () = 1 := hb
    rw [ha', hb']; ring
  rw [e]; exact h

/-- `MW_oneWay` for the perfect bit: `I(X;Y) − I(X;Z) ≤ 1 ≤ S`. -/
theorem MW_oneWay_perfectBit :
    mutualInfo (perfectBit.map fun w => (w.1, w.2.1)) -
      mutualInfo (perfectBit.map fun w => (w.1, w.2.2)) ≤ secretKeyCapacity perfectBit := by
  have h1 := mutualInfo_nonneg (perfectBit.map fun w => (w.1, w.2.2))
  have h2 := mutualInfo_eq_sub (perfectBit.map fun w => (w.1, w.2.1))
  have h3 := condEntropy_nonneg (perfectBit.map fun w => (w.1, w.2.1))
  have h4 := shannonEntropy_le_log2_card (perfectBit.map fun w => (w.1, w.2.1)).fst
  have h5 : log2 (Fintype.card (Fin 2) : ℝ) = 1 := by
    unfold log2; rw [Fintype.card_fin]; push_cast
    exact div_self (Real.log_pos one_lt_two).ne'
  linarith [one_le_perfectBit]

/-- `GGK_theorem3` when the filtered-from source is the perfect bit. -/
theorem GGK_theorem3_perfectBit : GGKPositive perfectBit :=
  ggkPositive_of_pos _ (lt_of_lt_of_le one_pos one_le_perfectBit)

/-- A perfect bit together with an independent pair of correlated bits `(U, V)`,
    `P(U = V) = 3/4`. -/
noncomputable def bitAndNoise :
    ProbDist ((Fin 2 × Fin 2) × (Fin 2 × Fin 2) × Fin 1) where
  pmf w := if w.1.1 = w.2.1.1 then (if w.1.2 = w.2.1.2 then 3 / 16 else 1 / 16) else 0
  nonneg w := by split_ifs <;> norm_num
  sum_one := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
    norm_num

/-- `GGK_corollary1` for `bitAndNoise` at `x₁ = y₁ = (0,0)`, `x₂ = y₂ = (0,1)`: the premises hold and
    so does the conclusion. -/
theorem GGK_corollary1_bitAndNoise :
    (0 < pxy bitAndNoise ((0, 0), (0, 0)) ∧ 0 < pxy bitAndNoise ((0, 1), (0, 1)) ∧
      0 < pxy bitAndNoise ((0, 0), (0, 1)) ∧ 0 < pxy bitAndNoise ((0, 1), (0, 0)) ∧
      Real.sqrt (pxy bitAndNoise ((0, 0), (0, 1)) * pxy bitAndNoise ((0, 1), (0, 0))) <
        ∑ z, Real.sqrt (bitAndNoise.pmf ((0, 0), (0, 0), z) *
          bitAndNoise.pmf ((0, 1), (0, 1), z))) ∧
    GGKPositive bitAndNoise := by
  classical
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · norm_num [pxy, bitAndNoise]
    · norm_num [pxy, bitAndNoise]
    · norm_num [pxy, bitAndNoise]
    · norm_num [pxy, bitAndNoise]
    · simp only [Finset.univ_unique, Finset.sum_singleton, pxy]
      refine Real.sqrt_lt_sqrt (by norm_num [bitAndNoise]) (by norm_num [bitAndNoise])
  · refine ggkPositive_of_pos _ (lt_of_lt_of_le one_pos (one_le_perfectBit.trans ?_))
    have h := secretKeyCapacity_map_le bitAndNoise (Prod.fst : Fin 2 × Fin 2 → Fin 2)
      (Prod.fst : Fin 2 × Fin 2 → Fin 2) (fun z : Fin 1 => z) (fun z => z) fun _ => rfl
    have e : bitAndNoise.map (fun w => (w.1.1, w.2.1.1, w.2.2)) = perfectBit := by
      refine Known.Operational.probDist_eq_of_pmf fun ⟨x, y, z⟩ => ?_
      rw [ivsk_map_pmf]
      fin_cases x <;> fin_cases y <;> fin_cases z <;>
        simp [Fintype.sum_prod_type, Fin.sum_univ_two, bitAndNoise, perfectBit] <;> norm_num
    rw [e] at h
    exact h

/-- `GA_boundB1` for every source with a less-noisy decoupling certificate (both sides are zero). -/
theorem GA_boundB1_of_certificate (P : ProbDist (X × Y × Z)) {k : ℕ} (V : DMC (X × Y) (Fin k))
    (hV : IsCertificate P V) : secretKeyCapacity P ≤ boundB1 P := by
  rw [secretKeyCapacity_eq_zero_of_certificate P V hV, boundB1_eq_zero_of_certificate P V hV]

end Instances

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
