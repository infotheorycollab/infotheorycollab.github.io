import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedChannelRows
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedShortWords
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalShortJoint

/-! Integer masses for the three-block MAC experiment. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.Problems.PartiallyAsynchronousMac
open InfoTheory.PaperProofs.MacMaxErrorSwitching

/-- The numerator contributed by the three words of one sender. -/
def codedTripleCount (N code : ℕ) (u : ℕ × ℕ × ℕ) : ℕ :=
  let base := 2 ^ N + 1
  codedWordDigit base code u.1 * (codedWordDigit base code u.2.1 * codedWordDigit base code u.2.2)

theorem codedTripleCount_primrec {A : Type*} [Primcodable A]
    {N code : A → ℕ} {u : A → ℕ × ℕ × ℕ}
    (hN : Primrec N) (hc : Primrec code) (hu : Primrec u) :
    Primrec (fun x => codedTripleCount (N x) (code x) (u x)) := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hb : Primrec (fun x => 2 ^ N x + 1) := Primrec.succ.comp (pow.comp (Primrec.const 2) hN)
  have first := codedWordDigit_primrec hb hc (Primrec.fst.comp hu)
  have current := codedWordDigit_primrec hb hc (Primrec.fst.comp (Primrec.snd.comp hu))
  have last := codedWordDigit_primrec hb hc (Primrec.snd.comp (Primrec.snd.comp hu))
  exact Primrec.nat_mul.comp first (Primrec.nat_mul.comp current last)

/-- Common denominator of every complete short-experiment probability. -/
def codedShortJointDenominator (v : WeightTable) (k₁ k₂ kY N m d : ℕ) : ℕ :=
  (2 ^ N) ^ 6 * codedChannelDenominator v k₁ k₂ kY ^ (m + d)

theorem codedShortJointDenominator_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {k₁ k₂ kY N m d : A → ℕ}
    (hv : Primrec v) (hk₁ : Primrec k₁) (hk₂ : Primrec k₂) (hkY : Primrec kY)
    (hN : Primrec N) (hm : Primrec m) (hd : Primrec d) :
    Primrec (fun x => codedShortJointDenominator (v x) (k₁ x) (k₂ x) (kY x) (N x) (m x) (d x)) := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact Primrec.nat_mul.comp
    (pow.comp (pow.comp (Primrec.const 2) hN) (Primrec.const 6))
    (pow.comp (codedChannelDenominator_primrec hv hk₁ hk₂ hkY) (Primrec.nat_add.comp hm hd))

/-- Integer mass for six words and their output. The channel factors share one denominator. -/
def codedShortFullJointNumerator (v : WeightTable) (k₁ k₂ kY N m d e₁ e₂ p₁ p₂ : ℕ)
    (u₁ u₂ : ℕ × ℕ × ℕ) (z : ℕ) : ℕ :=
  codedTripleCount N p₁ u₁ * codedTripleCount N p₂ u₂ *
    codedNatProduct (m + d) fun j =>
      codedChannelNumerator v k₁ k₂ kY
        (codedShiftedDigit k₁ m e₁ j u₁.1 u₁.2.1 u₁.2.2)
        (codedShiftedDigit k₂ m e₂ j u₂.1 u₂.2.1 u₂.2.2)
        (codedWordDigit kY z j)

theorem codedShortFullJointNumerator_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {k₁ k₂ kY N m d e₁ e₂ p₁ p₂ z : A → ℕ}
    {u₁ u₂ : A → ℕ × ℕ × ℕ}
    (hv : Primrec v) (hk₁ : Primrec k₁) (hk₂ : Primrec k₂) (hkY : Primrec kY)
    (hN : Primrec N) (hm : Primrec m) (hd : Primrec d) (he₁ : Primrec e₁) (he₂ : Primrec e₂)
    (hp₁ : Primrec p₁) (hp₂ : Primrec p₂) (hu₁ : Primrec u₁) (hu₂ : Primrec u₂) (hz : Primrec z) :
    Primrec (fun x => codedShortFullJointNumerator (v x) (k₁ x) (k₂ x) (kY x)
      (N x) (m x) (d x) (e₁ x) (e₂ x) (p₁ x) (p₂ x) (u₁ x) (u₂ x) (z x)) := by
  have hj : Primrec (Prod.snd : A × ℕ → ℕ) := Primrec.snd
  have hprev₁ := Primrec.fst.comp hu₁
  have hcurr₁ := Primrec.fst.comp (Primrec.snd.comp hu₁)
  have hnext₁ := Primrec.snd.comp (Primrec.snd.comp hu₁)
  have hprev₂ := Primrec.fst.comp hu₂
  have hcurr₂ := Primrec.fst.comp (Primrec.snd.comp hu₂)
  have hnext₂ := Primrec.snd.comp (Primrec.snd.comp hu₂)
  have htx₁ := codedShiftedDigit_primrec (hk₁.comp Primrec.fst) (hm.comp Primrec.fst)
    (he₁.comp Primrec.fst) hj (hprev₁.comp Primrec.fst) (hcurr₁.comp Primrec.fst) (hnext₁.comp Primrec.fst)
  have htx₂ := codedShiftedDigit_primrec (hk₂.comp Primrec.fst) (hm.comp Primrec.fst)
    (he₂.comp Primrec.fst) hj (hprev₂.comp Primrec.fst) (hcurr₂.comp Primrec.fst) (hnext₂.comp Primrec.fst)
  have hchannel := codedChannelNumerator_primrec (hv.comp Primrec.fst)
    (hk₁.comp Primrec.fst) (hk₂.comp Primrec.fst) (hkY.comp Primrec.fst) htx₁ htx₂
    (codedWordDigit_primrec (hkY.comp Primrec.fst) (hz.comp Primrec.fst) hj)
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (codedTripleCount_primrec hN hp₁ hu₁) (codedTripleCount_primrec hN hp₂ hu₂))
    (codedNatProduct_primrec (Primrec.nat_add.comp hm hd) hchannel.to₂)

/-- Marginalize the two neighboring codewords per sender by bounded sums. -/
def codedShortJointNumerator (v : WeightTable) (k₁ k₂ kY N m d e₁ e₂ p₁ p₂ u₁ u₂ z : ℕ) : ℕ :=
  codedNatSum (k₁ ^ m) fun prev₁ =>
    codedNatSum (k₁ ^ m) fun next₁ =>
      codedNatSum (k₂ ^ m) fun prev₂ =>
        codedNatSum (k₂ ^ m) fun next₂ =>
          codedShortFullJointNumerator v k₁ k₂ kY N m d e₁ e₂ p₁ p₂
            (prev₁, u₁, next₁) (prev₂, u₂, next₂) z


theorem codedShortJointNumerator_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {k₁ k₂ kY N m d e₁ e₂ p₁ p₂ z u₁ u₂ : A → ℕ}
    (hv : Primrec v) (hk₁ : Primrec k₁) (hk₂ : Primrec k₂) (hkY : Primrec kY)
    (hN : Primrec N) (hm : Primrec m) (hd : Primrec d) (he₁ : Primrec e₁) (he₂ : Primrec e₂)
    (hp₁ : Primrec p₁) (hp₂ : Primrec p₂) (hu₁ : Primrec u₁) (hu₂ : Primrec u₂) (hz : Primrec z) :
    Primrec (fun x => codedShortJointNumerator (v x) (k₁ x) (k₂ x) (kY x)
      (N x) (m x) (d x) (e₁ x) (e₂ x) (p₁ x) (p₂ x) (u₁ x) (u₂ x) (z x)) := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have bound₁ := pow.comp hk₁ hm
  have bound₂ := pow.comp hk₂ hm
  apply codedNatSum_primrec bound₁
  unfold Primrec₂
  apply codedNatSum_primrec (bound₁.comp Primrec.fst)
  unfold Primrec₂
  apply codedNatSum_primrec (bound₂.comp (Primrec.fst.comp Primrec.fst))
  unfold Primrec₂
  apply codedNatSum_primrec (bound₂.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  let T := (((A × ℕ) × ℕ) × ℕ) × ℕ
  have p : Primrec (fun x : T => x.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have prev₁ : Primrec (fun x : T => x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have next₁ : Primrec (fun x : T => x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have prev₂ : Primrec (fun x : T => x.1.2) := Primrec.snd.comp Primrec.fst
  exact (codedShortFullJointNumerator_primrec (hv.comp p) (hk₁.comp p) (hk₂.comp p)
    (hkY.comp p) (hN.comp p) (hm.comp p) (hd.comp p) (he₁.comp p) (he₂.comp p)
    (hp₁.comp p) (hp₂.comp p) (prev₁.pair ((hu₁.comp p).pair next₁))
    (prev₂.pair ((hu₂.comp p).pair Primrec.snd)) (hz.comp p)).to₂

/-- Decode a dyadic count vector into rational input masses on length-`m` words. -/
def codedDyadicInputMass {k m : ℕ} (N code : ℕ) (u : Fin m → Fin k) : ℚ :=
  (codedWordDigit (2 ^ N + 1) code (finFunctionFinEquiv u).val : ℚ) / (2 : ℚ) ^ N


/-- Every finite dyadic input law has an encoding accepted by the count-vector check. -/
theorem exists_codedDyadicInputMass {k m N : ℕ} (f : (Fin m → Fin k) → ℕ)
    (hf : ∑ u, f u = 2 ^ N) :
    ∃ code : ℕ, codedDyadicCountsValid (k ^ m) N code ∧
      ∀ u, codedDyadicInputMass N code u = (f u : ℚ) / (2 : ℚ) ^ N := by
  let e : (Fin m → Fin k) ≃ Fin (k ^ m) := finFunctionFinEquiv
  let t (i : Fin (k ^ m)) : Fin (2 ^ N + 1) := ⟨f (e.symm i), by
    have h := Finset.single_le_sum (s := Finset.univ) (fun u _ => Nat.zero_le (f u))
      (Finset.mem_univ (e.symm i))
    omega⟩
  let code := finFunctionFinEquiv t
  refine ⟨code.val, (codedDyadicCountsValid_iff code).2 ?_, ?_⟩
  · simp only [code, Equiv.symm_apply_apply]
    change (∑ i, f (e.symm i)) = 2 ^ N
    rw [Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    exact hf
  · intro u
    unfold codedDyadicInputMass
    change (codedWordDigit (2 ^ N + 1) code.val (e u).val : ℚ) / (2 : ℚ) ^ N =
      (f u : ℚ) / (2 : ℚ) ^ N
    rw [codedWordDigit_eq code (e u)]
    simp [code, t]

/-- Decoding a valid input count vector yields masses of a probability distribution. -/
def codedDyadicInputDist {k m N code : ℕ}
    (h : codedDyadicCountsValid (k ^ m) N code) : InfoTheory.ProbDist (Fin m → Fin k) where
  pmf u := (codedDyadicInputMass N code u : ℝ)
  nonneg u := by
    unfold codedDyadicInputMass
    exact_mod_cast (show (0 : ℚ) ≤ (codedWordDigit (2 ^ N + 1) code
      (finFunctionFinEquiv u).val : ℚ) / (2 : ℚ) ^ N by positivity)
  sum_one := by
    have hsum : ∑ x : Fin (k ^ m), codedWordDigit (2 ^ N + 1) code x.val = 2 ^ N := by
      rw [← codedNatSum_eq]
      exact h.2
    unfold codedDyadicInputMass
    push_cast
    rw [← Finset.sum_div]
    rw [Fintype.sum_equiv (finFunctionFinEquiv : (Fin m → Fin k) ≃ Fin (k ^ m))
      (fun i => (codedWordDigit (2 ^ N + 1) code (finFunctionFinEquiv i).val : ℝ))
      (fun x => (codedWordDigit (2 ^ N + 1) code x.val : ℝ)) (fun _ => rfl)]
    rw [show (∑ x : Fin (k ^ m), (codedWordDigit (2 ^ N + 1) code x.val : ℝ)) = (2 : ℝ) ^ N by
      exact_mod_cast hsum, div_self (by positivity)]

private theorem codedTripleCount_fraction {k m N code : ℕ}
    (u : Fin (k ^ m) × Fin (k ^ m) × Fin (k ^ m)) :
    (codedTripleCount N code (u.1.val, u.2.1.val, u.2.2.val) : ℚ) / ((2 : ℚ) ^ N) ^ 3 =
      codedDyadicInputMass N code (finFunctionFinEquiv.symm u.1) *
        (codedDyadicInputMass N code (finFunctionFinEquiv.symm u.2.1) *
          codedDyadicInputMass N code (finFunctionFinEquiv.symm u.2.2)) := by
  simp only [codedTripleCount, codedDyadicInputMass, Equiv.apply_symm_apply, Nat.cast_mul]
  field_simp

theorem codedShortFullJointFraction_eq {k₁ k₂ kY N m d : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hd : d < m) (e₁ e₂ : Fin (d + 1)) (p₁ p₂ : ℕ)
    (u₁ : Fin (k₁ ^ m) × Fin (k₁ ^ m) × Fin (k₁ ^ m))
    (u₂ : Fin (k₂ ^ m) × Fin (k₂ ^ m) × Fin (k₂ ^ m)) (z : Fin (kY ^ (m + d))) :
    (codedShortFullJointNumerator (FiniteErrorTables.encodeWeights v) k₁ k₂ kY N m d e₁.val e₂.val
      p₁ p₂ (u₁.1.val, u₁.2.1.val, u₁.2.2.val) (u₂.1.val, u₂.2.1.val, u₂.2.2.val) z.val : ℚ) /
        codedShortJointDenominator (FiniteErrorTables.encodeWeights v) k₁ k₂ kY N m d =
      rationalShortFullJoint (rationalMacOfWeights v) (codedDyadicInputMass N p₁)
        (codedDyadicInputMass N p₂) hd e₁ e₂
        (finFunctionFinEquiv.symm u₁.1, finFunctionFinEquiv.symm u₁.2.1, finFunctionFinEquiv.symm u₁.2.2)
        (finFunctionFinEquiv.symm u₂.1, finFunctionFinEquiv.symm u₂.2.1, finFunctionFinEquiv.symm u₂.2.2)
        (finFunctionFinEquiv.symm z) := by
  let C := codedChannelDenominator (FiniteErrorTables.encodeWeights v) k₁ k₂ kY
  let cn (j : ℕ) := codedChannelNumerator (FiniteErrorTables.encodeWeights v) k₁ k₂ kY
    (codedShiftedDigit k₁ m e₁.val j u₁.1.val u₁.2.1.val u₁.2.2.val)
    (codedShiftedDigit k₂ m e₂.val j u₂.1.val u₂.2.1.val u₂.2.2.val) (codedWordDigit kY z.val j)
  have hC : (C : ℚ) ≠ 0 := by exact_mod_cast (codedChannelDenominator_pos v hv).ne'
  unfold codedShortFullJointNumerator codedShortJointDenominator rationalShortFullJoint
  dsimp only
  push_cast
  rw [codedNatProduct_eq, Nat.cast_prod]
  change ((codedTripleCount N p₁ (u₁.1.val, u₁.2.1.val, u₁.2.2.val) : ℚ) *
    (codedTripleCount N p₂ (u₂.1.val, u₂.2.1.val, u₂.2.2.val) : ℚ) *
    ∏ j : Fin (m + d), (cn j.val : ℚ)) / (((2 : ℚ) ^ N) ^ 6 * (C : ℚ) ^ (m + d)) = _
  calc
    _ = ((codedTripleCount N p₁ (u₁.1.val, u₁.2.1.val, u₁.2.2.val) : ℚ) / ((2 : ℚ) ^ N) ^ 3) *
        ((codedTripleCount N p₂ (u₂.1.val, u₂.2.1.val, u₂.2.2.val) : ℚ) / ((2 : ℚ) ^ N) ^ 3) *
          ((∏ j : Fin (m + d), (cn j.val : ℚ)) / (C : ℚ) ^ (m + d)) := by
      field_simp [hC]
      <;> ring
    _ = _ := by
      rw [codedTripleCount_fraction u₁, codedTripleCount_fraction u₂]
      congr 1
      rw [show (C : ℚ) ^ (m + d) = ∏ _ : Fin (m + d), (C : ℚ) by simp,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [cn, C]
      rw [codedShiftedDigit_eq hd (Nat.le_of_lt_succ e₁.isLt) u₁.1 u₁.2.1 u₁.2.2 j,
        codedShiftedDigit_eq hd (Nat.le_of_lt_succ e₂.isLt) u₂.1 u₂.2.1 u₂.2.2 j,
        codedWordDigit_eq z j, codedChannelFraction_eq v hv] <;> rfl

private theorem rationalShortJoint_eq_neighbors
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y] {m d : ℕ}
    (w : X₁ × X₂ → Y → ℚ) (p₁ : (Fin m → X₁) → ℚ) (p₂ : (Fin m → X₂) → ℚ)
    (hd : d < m) (e₁ e₂ : Fin (d + 1))
    (cur₁ : Fin m → X₁) (cur₂ : Fin m → X₂) (y : Fin (m + d) → Y) :
    rationalShortJoint w p₁ p₂ hd e₁ e₂ (cur₁, cur₂, y) =
      ∑ prev₁, ∑ next₁, ∑ prev₂, ∑ next₂,
        rationalShortFullJoint w p₁ p₂ hd e₁ e₂ (prev₁, cur₁, next₁) (prev₂, cur₂, next₂) y := by
  unfold rationalShortJoint
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun prev₁ _ => ?_
  rw [Finset.sum_eq_single cur₁]
  · refine Finset.sum_congr rfl fun next₁ _ => Finset.sum_congr rfl fun prev₂ _ => ?_
    rw [Finset.sum_eq_single cur₂]
    · refine Finset.sum_congr rfl fun next₂ _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hn
        simp [hn]
      · simp
    · intro cur₂' _ hn
      simp [hn]
    · simp
  · intro cur₁' _ hn
    simp [hn]
  · simp

theorem codedShortJointFraction_eq {k₁ k₂ kY N m d : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hd : d < m) (e₁ e₂ : Fin (d + 1)) (p₁ p₂ : ℕ)
    (u₁ : Fin (k₁ ^ m)) (u₂ : Fin (k₂ ^ m)) (z : Fin (kY ^ (m + d))) :
    (codedShortJointNumerator (FiniteErrorTables.encodeWeights v) k₁ k₂ kY N m d e₁.val e₂.val
      p₁ p₂ u₁.val u₂.val z.val : ℚ) /
        codedShortJointDenominator (FiniteErrorTables.encodeWeights v) k₁ k₂ kY N m d =
      rationalShortJoint (rationalMacOfWeights v) (codedDyadicInputMass N p₁)
        (codedDyadicInputMass N p₂) hd e₁ e₂
        (finFunctionFinEquiv.symm u₁, finFunctionFinEquiv.symm u₂, finFunctionFinEquiv.symm z) := by
  rw [rationalShortJoint_eq_neighbors, codedShortJointNumerator]
  simp only [codedNatSum_eq, Nat.cast_sum, Finset.sum_div]
  refine Fintype.sum_equiv finFunctionFinEquiv.symm _ _ fun prev₁ => ?_
  refine Fintype.sum_equiv finFunctionFinEquiv.symm _ _ fun next₁ => ?_
  refine Fintype.sum_equiv finFunctionFinEquiv.symm _ _ fun prev₂ => ?_
  refine Fintype.sum_equiv finFunctionFinEquiv.symm _ _ fun next₂ => ?_
  exact codedShortFullJointFraction_eq v hv hd e₁ e₂ p₁ p₂ (prev₁, u₁, next₁) (prev₂, u₂, next₂) z


theorem codedShortJointDenominator_pos {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y) (N m d : ℕ) :
    0 < codedShortJointDenominator (FiniteErrorTables.encodeWeights v) k₁ k₂ kY N m d := by
  unfold codedShortJointDenominator
  exact Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos N)) (Nat.pow_pos (codedChannelDenominator_pos v hv))

theorem codedShortJointFraction_eq_real {k₁ k₂ kY N m d : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hd : d < m) (e₁ e₂ : Fin (d + 1)) {p₁ p₂ : ℕ}
    (h₁ : codedDyadicCountsValid (k₁ ^ m) N p₁) (h₂ : codedDyadicCountsValid (k₂ ^ m) N p₂)
    (u₁ : Fin (k₁ ^ m)) (u₂ : Fin (k₂ ^ m)) (z : Fin (kY ^ (m + d))) :
    (codedShortJointNumerator (FiniteErrorTables.encodeWeights v) k₁ k₂ kY N m d e₁.val e₂.val
      p₁ p₂ u₁.val u₂.val z.val : ℝ) /
        codedShortJointDenominator (FiniteErrorTables.encodeWeights v) k₁ k₂ kY N m d =
      (shortBlockJoint (macOfWeights v hv) hd (codedDyadicInputDist h₁) (codedDyadicInputDist h₂)
        e₁.val e₂.val (Nat.le_of_lt_succ e₁.isLt) (Nat.le_of_lt_succ e₂.isLt)).pmf
        (finFunctionFinEquiv.symm u₁, finFunctionFinEquiv.symm u₂, finFunctionFinEquiv.symm z) := by
  have h := congrArg (fun r : ℚ => (r : ℝ))
    (codedShortJointFraction_eq (N := N) v hv hd e₁ e₂ p₁ p₂ u₁ u₂ z)
  simp only [Rat.cast_div, Rat.cast_natCast] at h
  rw [h]
  exact rationalShortJoint_cast (macOfWeights v hv) (codedDyadicInputDist h₁) (codedDyadicInputDist h₂)
    (rationalMacOfWeights v) (codedDyadicInputMass N p₁) (codedDyadicInputMass N p₂)
    (rationalMacOfWeights_cast v hv) (fun _ => rfl) (fun _ => rfl) hd e₁ e₂ _

open Lean Elab Command in
run_cmd do
  for decl in #[``codedTripleCount_primrec, ``codedShortJointDenominator_primrec,
      ``codedShortFullJointNumerator_primrec, ``codedShortFullJointFraction_eq,
      ``codedShortJointNumerator_primrec, ``codedShortJointFraction_eq, ``exists_codedDyadicInputMass,
      ``codedDyadicInputDist, ``codedShortJointDenominator_pos, ``codedShortJointFraction_eq_real] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on non-standard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
