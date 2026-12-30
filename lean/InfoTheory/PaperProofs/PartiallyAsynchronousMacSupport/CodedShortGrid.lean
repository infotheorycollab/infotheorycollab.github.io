import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedShortRate
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterExact2
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalChannelCoverage
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.UniformLowerNames

/-! A single coded enumeration of all rational short-block candidates. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.PartiallyAsynchronousMac Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.MacMaxErrorSwitching (WeightTable)
open InfoTheory.PaperProofs.MacMaxErrorSwitching.FiniteErrorTables (encodeWeights)
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (decodeBudgetRational decode_maxRationalCode decode_natRationalCode maxRationalCode
  natRationalCode runningMaxRationalCode runningMaxRationalCode_mono)

/-- Channel entries and alphabet sizes, rational delay numerator and denominator, and weight codes. -/
abbrev CodedShortRayInput := WeightTable × (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

private def codedGridCandidate (I : CodedShortRayInput) (N k p₁ p₂ : ℕ) : ℕ :=
  let alphabet := I.2.1
  let delay := I.2.2.1
  let weights := I.2.2.2
  let m := k * delay.2
  if codedDyadicCountsValid (alphabet.1 ^ m) N p₁ ∧ codedDyadicCountsValid (alphabet.2.1 ^ m) N p₂ then
    codedShortRate I.1 alphabet.1 alphabet.2.1 alphabet.2.2 N m (k * delay.1) p₁ p₂ weights.1 weights.2
  else natRationalCode 0

set_option maxHeartbeats 700000 in
private theorem codedGridCandidate_primrec {A : Type*} [Primcodable A]
    {I : A → CodedShortRayInput} {N k p₁ p₂ : A → ℕ}
    (hI : Primrec I) (hN : Primrec N) (hk : Primrec k) (hp₁ : Primrec p₁) (hp₂ : Primrec p₂) :
    Primrec (fun x => codedGridCandidate (I x) (N x) (k x) (p₁ x) (p₂ x)) := by
  have hv := Primrec.fst.comp hI
  have alphabet := Primrec.fst.comp (Primrec.snd.comp hI)
  have k₁ := Primrec.fst.comp alphabet
  have k₂ := Primrec.fst.comp (Primrec.snd.comp alphabet)
  have kY := Primrec.snd.comp (Primrec.snd.comp alphabet)
  have delays := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hI))
  have weights := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hI))
  have hm := Primrec.nat_mul.comp hk (Primrec.snd.comp delays)
  have hd := Primrec.nat_mul.comp hk (Primrec.fst.comp delays)
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  unfold codedGridCandidate
  exact Primrec.ite
    ((codedDyadicCountsValid_primrec (pow.comp k₁ hm) hN hp₁).and
      (codedDyadicCountsValid_primrec (pow.comp k₂ hm) hN hp₂))
    (codedShortRate_primrec hv k₁ k₂ kY hN hm hd hp₁ hp₂
      (Primrec.fst.comp weights) (Primrec.snd.comp weights))
    (Primrec.const (natRationalCode 0))

private def codedGridOptions (I : CodedShortRayInput) (N : ℕ) : List ℕ :=
  (List.range (N + 1)).flatMap fun j =>
    let m := (j + 1) * I.2.2.1.2
    let base := 2 ^ N + 1
    (codedRangePairs (base ^ (I.2.1.1 ^ m)) (base ^ (I.2.1.2.1 ^ m))).map
      (fun p => codedGridCandidate I N (j + 1) p.1 p.2)

set_option maxHeartbeats 700000 in
private theorem codedGridOptions_primrec : Primrec
    (fun z : CodedShortRayInput × ℕ => codedGridOptions z.1 z.2) := by
  let T := CodedShortRayInput × ℕ
  let U := (T × ℕ) × (ℕ × ℕ)
  have hI : Primrec (fun z : T × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  have hN : Primrec (fun z : T × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  have hK : Primrec (fun z : T × ℕ => z.2 + 1) := Primrec.succ.comp Primrec.snd
  have hsize := Primrec.fst.comp (Primrec.snd.comp hI)
  have hden := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hI)))
  have hm := Primrec.nat_mul.comp hK hden
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hb := Primrec.succ.comp (pow.comp (Primrec.const 2) hN)
  have hq₁ := pow.comp hb (pow.comp (Primrec.fst.comp hsize) hm)
  have hq₂ := pow.comp hb (pow.comp (Primrec.fst.comp (Primrec.snd.comp hsize)) hm)
  have hc : Primrec (fun z : U => codedGridCandidate z.1.1.1 z.1.1.2 (z.1.2 + 1) z.2.1 z.2.2) :=
    codedGridCandidate_primrec (hI.comp Primrec.fst) (hN.comp Primrec.fst) (hK.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  unfold codedGridOptions
  exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    (Primrec.list_map (codedRangePairs_primrec hq₁ hq₂) hc.to₂).to₂

/-- Stage `N` maximizes over the admissible dyadic laws and the first `N + 1` lengths. -/
def codedShortGridStage (z : CodedShortRayInput × ℕ) : ℕ :=
  maxRationalCodeList (natRationalCode 0, codedGridOptions z.1 z.2)

theorem codedShortGridStage_primrec : Primrec codedShortGridStage :=
  maxRationalCodeList_primrec.comp ((Primrec.const (natRationalCode 0)).pair codedGridOptions_primrec)

private theorem decodedMax_ge_seed (seed : ℕ) (l : List ℕ) :
    (decodeBudgetRational seed : ℝ) ≤ (decodeBudgetRational (maxRationalCodeList (seed, l)) : ℝ) := by
  induction l generalizing seed with
  | nil => exact le_rfl
  | cons x xs ih =>
    change _ ≤ (decodeBudgetRational (maxRationalCodeList (maxRationalCode (seed, x), xs)) : ℝ)
    refine le_trans ?_ (ih _)
    rw [decode_maxRationalCode, Rat.cast_max]
    exact le_max_left _ _

private theorem decodedMax_ge_of_mem (seed : ℕ) {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    (decodeBudgetRational x : ℝ) ≤ (decodeBudgetRational (maxRationalCodeList (seed, l)) : ℝ) := by
  induction l generalizing seed with
  | nil => simp at hx
  | cons y ys ih =>
    change _ ≤ (decodeBudgetRational (maxRationalCodeList (maxRationalCode (seed, y), ys)) : ℝ)
    rcases List.mem_cons.mp hx with rfl | h
    · refine le_trans ?_ (decodedMax_ge_seed _ _)
      rw [decode_maxRationalCode, Rat.cast_max]
      exact le_max_right _ _
    · exact ih (maxRationalCode (seed, y)) h

private theorem decodedMax_le {upper : ℝ} (seed : ℕ) (l : List ℕ)
    (hseed : (decodeBudgetRational seed : ℝ) ≤ upper)
    (hl : ∀ x ∈ l, (decodeBudgetRational x : ℝ) ≤ upper) :
    (decodeBudgetRational (maxRationalCodeList (seed, l)) : ℝ) ≤ upper := by
  induction l generalizing seed with
  | nil => exact hseed
  | cons x xs ih =>
    change (decodeBudgetRational (maxRationalCodeList (maxRationalCode (seed, x), xs)) : ℝ) ≤ _
    apply ih
    · rw [decode_maxRationalCode, Rat.cast_max]
      exact max_le hseed (hl x (List.mem_cons.mpr (Or.inl rfl)))
    · exact fun y hy => hl y (List.mem_cons_of_mem _ hy)

private theorem probDist_eq_of_pmf {A : Type} [Fintype A] {P Q : ProbDist A}
    (h : P.pmf = Q.pmf) : P = Q := by
  cases P
  cases Q
  simpa only [ProbDist.mk.injEq] using h

private theorem codedDist_mem_dyadicProbDists {k m N p : ℕ}
    (hp : codedDyadicCountsValid (k ^ m) N p) :
    codedDyadicInputDist hp ∈ dyadicProbDists (Fin m → Fin k) N := by
  classical
  let e : (Fin m → Fin k) ≃ Fin (k ^ m) := finFunctionFinEquiv
  let f (u : Fin m → Fin k) := codedWordDigit (2 ^ N + 1) p (e u).val
  have hsum : (∑ u, f u) = 2 ^ N := by
    rw [Fintype.sum_equiv e f (fun x => codedWordDigit (2 ^ N + 1) p x.val) (fun _ => rfl),
      ← codedNatSum_eq]
    exact hp.2
  have hf : f ∈ dyadicCounts (Fin m → Fin k) N := by
    rw [dyadicCounts, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun u => Finset.mem_range.mpr ?_, hsum⟩
    exact Nat.mod_lt _ (by positivity)
  apply Finset.mem_image.mpr
  refine ⟨⟨f, hf⟩, Finset.mem_attach _ _, ?_⟩
  apply probDist_eq_of_pmf
  funext u
  simp [dyadicProbDist, codedDyadicInputDist, codedDyadicInputMass, e, f]

private theorem exists_codedDist_of_mem {k m N : ℕ} {P : ProbDist (Fin m → Fin k)}
    (hP : P ∈ dyadicProbDists (Fin m → Fin k) N) :
    ∃ (p : ℕ) (hp : codedDyadicCountsValid (k ^ m) N p), P = codedDyadicInputDist hp := by
  classical
  obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨p, hp, heq⟩ := exists_codedDyadicInputMass (N := N) f (Finset.mem_filter.mp hf).2
  refine ⟨p, hp, ?_⟩
  apply probDist_eq_of_pmf
  funext u
  simp [dyadicProbDist, codedDyadicInputDist, heq]

private theorem realRayCapacity_nonneg {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (α w₁ w₂ : ℝ) :
    0 ≤ partAsyncMacRayCapacity W α w₁ w₂ :=
  Real.sSup_nonneg (fun _ hx => hx.1)

set_option maxHeartbeats 800000 in
theorem codedShortGridStage_bounds (hmc : McDiarmid1989Input) {k₁ k₂ kY : ℕ}
    [Nonempty (Fin k₁)] [Nonempty (Fin k₂)] [Nonempty (Fin kY)]
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (a b : ℕ) (ha : 0 < a) (hab : a < b) {w₁ w₂ : ℕ}
    (hw₁ : 0 < decodeBudgetRational w₁) (hw₂ : 0 < decodeBudgetRational w₂) (N : ℕ) :
    let I : CodedShortRayInput := (encodeWeights v, (k₁, k₂, kY), (a, b), (w₁, w₂))
    let W := macOfWeights v hv
    let w₁R := (decodeBudgetRational w₁ : ℝ)
    let w₂R := (decodeBudgetRational w₂ : ℝ)
    let G := multiLetterGridLower W a b hab w₁R w₂R N
    let C := partAsyncMacRayCapacity W ((a : ℝ) / b) w₁R w₂R
    G - 8 / ((N + 1 : ℕ) * min w₁R w₂R) ≤ (decodeBudgetRational (codedShortGridStage (I, N)) : ℝ) ∧
      (decodeBudgetRational (codedShortGridStage (I, N)) : ℝ) ≤ C := by
  classical
  let I : CodedShortRayInput := (encodeWeights v, (k₁, k₂, kY), (a, b), (w₁, w₂))
  let W := macOfWeights v hv
  let w₁R := (decodeBudgetRational w₁ : ℝ)
  let w₂R := (decodeBudgetRational w₂ : ℝ)
  let C := partAsyncMacRayCapacity W ((a : ℝ) / b) w₁R w₂R
  let δ := 8 / ((N + 1 : ℕ) * min w₁R w₂R)
  let L := (decodeBudgetRational (codedShortGridStage (I, N)) : ℝ)
  have hw₁R : (0 : ℝ) < (decodeBudgetRational w₁ : ℝ) := by exact_mod_cast hw₁
  have hw₂R : (0 : ℝ) < (decodeBudgetRational w₂ : ℝ) := by exact_mod_cast hw₂
  have hC : 0 ≤ C := realRayCapacity_nonneg _ _ _ _
  obtain ⟨_, hG, _, _⟩ := theorem1_lower_semicomputable hmc W a b ha hab hw₁R hw₂R
  have hcandidate (k : ℕ) (hk : 1 ≤ k) {p₁ p₂ : ℕ}
      (h₁ : codedDyadicCountsValid (k₁ ^ (k * b)) N p₁)
      (h₂ : codedDyadicCountsValid (k₂ ^ (k * b)) N p₂) :
      let hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
      let R := Finset.univ.inf' Finset.univ_nonempty fun S : SubsetId =>
        (1 / (((k * b : ℕ) : ℝ) * weightSum S w₁R w₂R)) *
          shortMinJ_S W hd (codedDyadicInputDist h₁) (codedDyadicInputDist h₂) S
      R - δ ≤ (decodeBudgetRational (codedGridCandidate I N k p₁ p₂) : ℝ) ∧
        (decodeBudgetRational (codedGridCandidate I N k p₁ p₂) : ℝ) ≤ R := by
    have hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
    simp only [codedGridCandidate, I, h₁, h₂, and_self, ↓reduceIte]
    exact codedShortRate_bounds v hv hd h₁ h₂ w₁ w₂ hw₁ hw₂
  constructor
  · change multiLetterGridLower W a b hab w₁R w₂R N - δ ≤ L
    dsimp only [multiLetterGridLower]
    rw [sub_le_iff_le_add]
    apply Finset.max'_le
    intro x hx
    obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    let j := k - 1
    have hj : j < N + 1 := by dsimp [j]; omega
    have hjk : j + 1 = k := by dsimp [j]; omega
    unfold multiLetterGridAtK
    apply Finset.max'_le
    intro y hy
    obtain ⟨⟨P, Q⟩, hPQ, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hP, hQ⟩ := Finset.mem_product.mp hPQ
    obtain ⟨p₁, h₁, rfl⟩ := exists_codedDist_of_mem hP
    obtain ⟨p₂, h₂, rfl⟩ := exists_codedDist_of_mem hQ
    have hmem : codedGridCandidate I N k p₁ p₂ ∈ codedGridOptions I N := by
      unfold codedGridOptions
      apply List.mem_flatMap.mpr
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [hjk]
      exact List.mem_map.mpr ⟨(p₁, p₂), (mem_codedRangePairs _ _ _ _).mpr ⟨h₁.1, h₂.1⟩, rfl⟩
    have hL := decodedMax_ge_of_mem (natRationalCode 0) hmem
    exact sub_le_iff_le_add.mp ((hcandidate k hk₁ h₁ h₂).1.trans hL)
  · change (decodeBudgetRational (maxRationalCodeList (natRationalCode 0, codedGridOptions I N)) : ℝ) ≤ C
    apply decodedMax_le
    · simpa [decode_natRationalCode] using hC
    · intro y hy
      unfold codedGridOptions at hy
      obtain ⟨j, hj, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨⟨p₁, p₂⟩, _, rfl⟩ := List.mem_map.mp hy
      let k := j + 1
      have hk₁ : 1 ≤ k := Nat.succ_pos j
      have hk₂ : k ≤ N + 1 := List.mem_range.mp hj
      have hGk : multiLetterGridAtK W a b hab w₁R w₂R N k hk₁ ≤ C := by
        apply le_trans _ (hG N)
        unfold multiLetterGridLower
        apply Finset.le_max'
        exact Finset.mem_image.mpr ⟨⟨k, Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩⟩, Finset.mem_attach _ _, rfl⟩
      change (decodeBudgetRational (codedGridCandidate I N k p₁ p₂) : ℝ) ≤ C
      by_cases h : codedDyadicCountsValid (k₁ ^ (k * b)) N p₁ ∧ codedDyadicCountsValid (k₂ ^ (k * b)) N p₂
      · apply (hcandidate k hk₁ h.1 h.2).2.trans
        apply le_trans _ hGk
        unfold multiLetterGridAtK
        apply Finset.le_max'
        exact Finset.mem_image.mpr ⟨⟨_, _⟩, Finset.mem_product.mpr
          ⟨codedDist_mem_dyadicProbDists h.1, codedDist_mem_dyadicProbDists h.2⟩, rfl⟩
      · simpa [codedGridCandidate, I, h, decode_natRationalCode] using hC

/-- A monotone rational lower name for a fixed encoded instance and target value. -/
def CodedShortLowerName (q : CodedShortRayInput × ℕ → ℕ) (I : CodedShortRayInput) (C : ℝ) : Prop :=
  Monotone (fun N => decodeBudgetRational (q (I, N))) ∧
    (∀ N, (decodeBudgetRational (q (I, N)) : ℝ) ≤ C) ∧
    Tendsto (fun N => (decodeBudgetRational (q (I, N)) : ℝ)) atTop (𝓝 C)

/-- One uniform lower name for the ray capacity of every valid finite rational MAC instance. -/
theorem theorem1_uniform_lower_semicomputable (hmc : McDiarmid1989Input) :
    ∃ q : CodedShortRayInput × ℕ → ℕ, Computable q ∧
      ∀ {k₁ k₂ kY : ℕ} [Nonempty (Fin k₁)] [Nonempty (Fin k₂)] [Nonempty (Fin kY)]
        (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
        (a b : ℕ) (ha : 0 < a) (hab : a < b) {w₁ w₂ : ℕ}
        (hw₁ : 0 < decodeBudgetRational w₁) (hw₂ : 0 < decodeBudgetRational w₂),
        let I : CodedShortRayInput := (encodeWeights v, (k₁, k₂, kY), (a, b), (w₁, w₂))
        let C := partAsyncMacRayCapacity (macOfWeights v hv) ((a : ℝ) / b)
          (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ)
        CodedShortLowerName q I C := by
  refine ⟨fun z => runningMaxRationalCode (fun N => codedShortGridStage (z.1, N)) z.2,
    computable_uniform_runningMax codedShortGridStage_primrec.to_comp, ?_⟩
  intro k₁ k₂ kY hk₁ hk₂ hkY v hv a b ha hab w₁ w₂ hw₁ hw₂
  let I : CodedShortRayInput := (encodeWeights v, (k₁, k₂, kY), (a, b), (w₁, w₂))
  let W := macOfWeights v hv
  let w₁R := (decodeBudgetRational w₁ : ℝ)
  let w₂R := (decodeBudgetRational w₂ : ℝ)
  let C := partAsyncMacRayCapacity W ((a : ℝ) / b) w₁R w₂R
  let f (N : ℕ) := codedShortGridStage (I, N)
  let q := runningMaxRationalCode f
  have hw₁R : (0 : ℝ) < (decodeBudgetRational w₁ : ℝ) := by exact_mod_cast hw₁
  have hw₂R : (0 : ℝ) < (decodeBudgetRational w₂ : ℝ) := by exact_mod_cast hw₂
  obtain ⟨_, _, hG, _⟩ := theorem1_lower_semicomputable hmc W a b ha hab hw₁R hw₂R
  have hN : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hδ : Tendsto (fun N : ℕ => 8 / ((N + 1 : ℕ) * min w₁R w₂R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hN.atTop_mul_const (lt_min hw₁R hw₂R))
  have hstage N := codedShortGridStage_bounds hmc v hv a b ha hab hw₁ hw₂ N
  have hsafe (N : ℕ) : (decodeBudgetRational (q N) : ℝ) ≤ C := by
    induction N with
    | zero => exact (hstage 0).2
    | succ N ih =>
      change (decodeBudgetRational (maxRationalCode (q N, f (N + 1))) : ℝ) ≤ C
      rw [decode_maxRationalCode, Rat.cast_max]
      exact max_le ih (hstage (N + 1)).2
  have hpoint (N : ℕ) : (decodeBudgetRational (f N) : ℝ) ≤ (decodeBudgetRational (q N) : ℝ) := by
    cases N with
    | zero => exact le_rfl
    | succ N =>
      change _ ≤ (decodeBudgetRational (maxRationalCode (q N, f (N + 1))) : ℝ)
      rw [decode_maxRationalCode, Rat.cast_max]
      exact le_max_right _ _
  refine ⟨runningMaxRationalCode_mono f, hsafe, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using hG.sub hδ) tendsto_const_nhds
    (fun N => (hstage N).1.trans (hpoint N)) hsafe

private theorem decode_nonnegativeWeightCode (w : ℚ) (hw : 0 ≤ w) :
    decodeBudgetRational (encodeEntropyFraction (w.num.toNat, w.den)) = w := by
  rw [decode_encodeEntropyFraction (w.num.toNat, w.den) w.den_pos]
  have hnum : (w.num.toNat : ℚ) = (w.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hw)
  rw [hnum, Rat.num_div_den]

set_option maxHeartbeats 900000 in
/-- The same uniform lower name accepts arbitrary rational transition tables and positive rational weights. -/
theorem theorem1_uniform_lower_semicomputable_rational (hmc : McDiarmid1989Input) :
    ∃ q : CodedShortRayInput × ℕ → ℕ, Computable q ∧
      ∀ {k₁ k₂ kY : ℕ} [Nonempty (Fin k₁)] [Nonempty (Fin k₂)] [Nonempty (Fin kY)]
        (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (p : (Fin k₁ × Fin k₂) → Fin kY → ℚ)
        (hp : ∀ x y, (p x y : ℝ) = W.trans x y) (a b : ℕ) (ha : 0 < a) (hab : a < b)
        (w₁ w₂ : ℚ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂),
        let I : CodedShortRayInput := (encodeWeights (rationalTransitionWeights p),
          (k₁, k₂, kY), (a, b),
          (encodeEntropyFraction (w₁.num.toNat, w₁.den), encodeEntropyFraction (w₂.num.toNat, w₂.den)))
        let C := partAsyncMacRayCapacity W ((a : ℝ) / b) (w₁ : ℝ) (w₂ : ℝ)
        CodedShortLowerName q I C := by
  obtain ⟨q, hq, h⟩ := theorem1_uniform_lower_semicomputable hmc
  refine ⟨q, hq, ?_⟩
  intro k₁ k₂ kY hk₁ hk₂ hkY W p hp a b ha hab w₁ w₂ hw₁ hw₂
  let c₁ := encodeEntropyFraction (w₁.num.toNat, w₁.den)
  let c₂ := encodeEntropyFraction (w₂.num.toNat, w₂.den)
  let v := rationalTransitionWeights p
  have hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y := rationalTransitionWeights_pos W p hp
  have he₁ : decodeBudgetRational c₁ = w₁ := decode_nonnegativeWeightCode w₁ hw₁.le
  have he₂ : decodeBudgetRational c₂ = w₂ := decode_nonnegativeWeightCode w₂ hw₂.le
  have h₁ : 0 < decodeBudgetRational c₁ := by rw [he₁]; exact hw₁
  have h₂ : 0 < decodeBudgetRational c₂ := by rw [he₂]; exact hw₂
  let I : CodedShortRayInput := (encodeWeights v, (k₁, k₂, kY), (a, b), (c₁, c₂))
  let C' := partAsyncMacRayCapacity (macOfWeights v hv) ((a : ℝ) / b)
    (decodeBudgetRational c₁ : ℝ) (decodeBudgetRational c₂ : ℝ)
  have hW : macOfWeights v hv = W := macOfWeights_rationalTransitionWeights_eq W p hp
  have hC : C' = partAsyncMacRayCapacity W ((a : ℝ) / b) (w₁ : ℝ) (w₂ : ℝ) := by
    dsimp only [C']
    rw [hW, he₁, he₂]
  change CodedShortLowerName q I (partAsyncMacRayCapacity W ((a : ℝ) / b) (w₁ : ℝ) (w₂ : ℝ))
  rw [← hC]
  exact h (k₁ := k₁) (k₂ := k₂) (kY := kY) v hv a b ha hab (w₁ := c₁) (w₂ := c₂) h₁ h₂

open Lean Elab Command in
run_cmd do
  for decl in #[``codedShortGridStage_primrec, ``codedShortGridStage_bounds,
      ``theorem1_uniform_lower_semicomputable, ``theorem1_uniform_lower_semicomputable_rational] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on non-standard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
