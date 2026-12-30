import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedStationaryMarginals
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedTripleInformation
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalListExtrema
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeInverse
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeMultiplication

/-! Primitive-recursive evaluation of the stationary MAC ray on a finite simplex mesh. -/

open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.PartiallyAsynchronousMac (macOfWeights)
open InfoTheory.PaperProofs.MacMaxErrorSwitching
open FiniteErrorTables (encodeWeights)
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (decodeBudgetRational addRationalCode addRationalCode_primrec decode_addRationalCode
    negateRationalCode negateRationalCode_primrec decode_negateRationalCode
    inverseRationalCode inverseRationalCode_primrec decode_inverseRationalCode
    mulRationalCode mulRationalCode_primrec decode_mulRationalCode minRationalCode
    minRationalCode_primrec decode_minRationalCode maxRationalCode decode_maxRationalCode
    natRationalCode decode_natRationalCode)

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- Integer channel table and alphabet sizes, followed by two signed rational weight codes. -/
abbrev CodedAsyncRayInput := (WeightTable × ℕ × ℕ × ℕ) × (ℕ × ℕ)

private def codedAsyncRayDen (x : CodedAsyncRayInput) (n : ℕ) : ℕ :=
  asyncRayGridDen x.1.2.1 x.1.2.2.1 n

private theorem codedAsyncRayDen_primrec : Primrec₂ codedAsyncRayDen := by
  let D := CodedAsyncRayInput × ℕ
  change Primrec (fun a : D => codedAsyncRayDen a.1 a.2)
  have hc := (Primrec.snd.comp (Primrec.fst.comp Primrec.fst) :
    Primrec (fun a : D => a.1.1.2))
  have hm := Primrec.nat_max.comp (Primrec.fst.comp hc) (Primrec.fst.comp (Primrec.snd.comp hc))
  have hn := (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
    (Primrec.snd : Primrec (Prod.snd : D → ℕ)) (Primrec.const 2)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.succ.comp hm)) hn

private def codedStationaryFacet (d : CodedStationaryLaw) (n s : ℕ) : ℕ :=
  codedTripleInformation n d.1.2 (codedStationaryDen d) (codedStationaryNumerator d) s

private theorem codedStationaryFacet_primrec {A : Type*} [Primcodable A]
    {d : A → CodedStationaryLaw} {n s : A → ℕ} (hd : Primrec d) (hn : Primrec n) (hs : Primrec s) :
    Primrec (fun a => codedStationaryFacet (d a) (n a) (s a)) :=
  codedTripleInformation_primrec hn (Primrec.snd.comp (Primrec.fst.comp hd))
    (codedStationaryDen_primrec.comp hd)
    (codedStationaryNumerator_primrec.comp (hd.comp Primrec.fst) Primrec.snd).to₂ hs

private def codedRayRatio (f w : ℕ) : ℕ := mulRationalCode (f, inverseRationalCode w)

private theorem codedRayRatio_primrec : Primrec₂ codedRayRatio :=
  (mulRationalCode_primrec.comp
    (Primrec.fst.pair (inverseRationalCode_primrec.comp Primrec.snd))).to₂

@[simp] private theorem decode_codedRayRatio (f w : ℕ) :
    decodeBudgetRational (codedRayRatio f w) = decodeBudgetRational f / decodeBudgetRational w := by
  simp [codedRayRatio, decode_mulRationalCode, decode_inverseRationalCode, div_eq_mul_inv]

/-- Evaluate the three weighted constraints for one pair of code words. Off-mesh
    words have value zero and cannot increase a positive capacity estimate. -/
def codedAsyncRayCandidate (x : CodedAsyncRayInput) (n i j : ℕ) : ℕ :=
  let t := codedAsyncRayDen x n
  if codedCountsValid x.1.2.1 t i ∧ codedCountsValid x.1.2.2.1 t j then
    let d : CodedStationaryLaw := (x.1, t, i, j)
    let r₁ := codedRayRatio (codedStationaryFacet d n 0) x.2.1
    let r₂ := codedRayRatio (codedStationaryFacet d n 1) x.2.2
    let r₁₂ := codedRayRatio (codedStationaryFacet d n 2) (addRationalCode x.2)
    minRationalCode (r₁, minRationalCode (r₂, r₁₂))
  else 0

theorem codedAsyncRayCandidate_primrec {A : Type*} [Primcodable A]
    {x : A → CodedAsyncRayInput} {n i j : A → ℕ}
    (hx : Primrec x) (hn : Primrec n) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => codedAsyncRayCandidate (x a) (n a) (i a) (j a)) := by
  have ht := codedAsyncRayDen_primrec.comp hx hn
  have hc := Primrec.snd.comp (Primrec.fst.comp hx)
  have hgood := (codedCountsValid_primrec (Primrec.fst.comp hc) ht hi).and
    (codedCountsValid_primrec (Primrec.fst.comp (Primrec.snd.comp hc)) ht hj)
  have hd := (Primrec.fst.comp hx).pair (ht.pair (hi.pair hj))
  have hw := Primrec.snd.comp hx
  have h₁ := codedRayRatio_primrec.comp (codedStationaryFacet_primrec hd hn (Primrec.const 0))
    (Primrec.fst.comp hw)
  have h₂ := codedRayRatio_primrec.comp (codedStationaryFacet_primrec hd hn (Primrec.const 1))
    (Primrec.snd.comp hw)
  have h₁₂ := codedRayRatio_primrec.comp (codedStationaryFacet_primrec hd hn (Primrec.const 2))
    (addRationalCode_primrec.comp hw)
  exact Primrec.ite hgood (minRationalCode_primrec.comp
    (h₁.pair (minRationalCode_primrec.comp (h₂.pair h₁₂)))) (Primrec.const 0)

/-- Take the coded maximum over both finite grids, seeded by zero. -/
def codedAsyncRayGrid (x : CodedAsyncRayInput) (n : ℕ) : ℕ :=
  let t := codedAsyncRayDen x n
  maxRationalCodeList (0, (List.range ((t + 1) ^ x.1.2.1)).map fun i =>
    maxRationalCodeList (0, (List.range ((t + 1) ^ x.1.2.2.1)).map fun j =>
      codedAsyncRayCandidate x n i j))

theorem codedAsyncRayGrid_primrec : Primrec₂ codedAsyncRayGrid := by
  let A := CodedAsyncRayInput × ℕ
  have hx : Primrec (Prod.fst : A → CodedAsyncRayInput) := Primrec.fst
  have hn : Primrec (Prod.snd : A → ℕ) := Primrec.snd
  have ht := Primrec.succ.comp (codedAsyncRayDen_primrec.comp hx hn)
  have hc := Primrec.snd.comp (Primrec.fst.comp hx)
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hL := Primrec.list_range.comp (hpow.comp ht (Primrec.fst.comp hc))
  have hR := Primrec.list_range.comp (hpow.comp ht (Primrec.fst.comp (Primrec.snd.comp hc)))
  let B := A × ℕ
  let D := B × ℕ
  have hA : Primrec (fun a : D => a.1.1) := Primrec.fst.comp Primrec.fst
  have hi : Primrec (fun a : D => a.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun a : D => a.2) := Primrec.snd
  have hf := codedAsyncRayCandidate_primrec (hx.comp hA) (hn.comp hA) hi hj
  have hlist := Primrec.list_map (hR.comp (Primrec.fst : Primrec (Prod.fst : B → A))) hf.to₂
  have hinner := maxRationalCodeList_primrec.comp ((Primrec.const 0).pair hlist)
  exact (maxRationalCodeList_primrec.comp
    ((Primrec.const 0).pair (Primrec.list_map hL hinner.to₂))).to₂

/-- Supply the exact integer row table and the two already encoded rational weights. -/
def encodeCodedAsyncRayInput {k₁ k₂ kY : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (w₁ w₂ : ℕ) : CodedAsyncRayInput :=
  ((encodeWeights v, k₁, k₂, kY), w₁, w₂)

private def stationaryFacetIndex : SubsetId → ℕ
  | .s1 => 0
  | .s2 => 1
  | .s12 => 2

private theorem codedStationaryFacet_error {k₁ k₂ kY t : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ i j, 0 < ∑ y, v i j y) (ht : 0 < t)
    (p : SimplexCounts (Fin k₁) t) (q : SimplexCounts (Fin k₂) t) {n : ℕ} (hn : 0 < n)
    (S : SubsetId) :
    |(decodeBudgetRational
        (codedStationaryFacet (encodeCodedStationaryLaw v p q) n (stationaryFacetIndex S)) : ℝ) -
      macF_S (macOfWeights v hv) S (p.toProbDist ht) (q.toProbDist ht)| ≤ 4 * (1 / (n : ℝ)) := by
  let d := encodeCodedStationaryLaw v p q
  let J := (macOfWeights v hv).joint ((p.toProbDist ht).prod (q.toProbDist ht))
  have hm (i : Fin k₁) (j : Fin k₂) (y : Fin kY) :
      (codedStationaryNumerator d (i.val, j.val, y.val) : ℝ) / codedStationaryDen d =
        J.pmf ((i, j), y) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (codedStationaryFraction_eq v hv ht p q i j y)
    simpa [d, J, Rat.cast_natCast, Rat.cast_div, Rat.cast_mul, asyncRayGridMass, asyncRayChannelMass,
      SimplexCounts.toProbDist, macOfWeights, DMC.joint, ProbDist.prod] using h
  have herr := codedTripleInformation_error J _ (codedStationaryDen_encode_pos v hv ht p q) hm hn
  cases S <;> exact herr _

private theorem codedAsyncRayCandidate_error {k₁ k₂ kY : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ i j, 0 < ∑ y, v i j y)
    {w₁ w₂ n : ℕ} (hn : 0 < n) (h₁ : 0 < (decodeBudgetRational w₁ : ℝ))
    (h₂ : 0 < (decodeBudgetRational w₂ : ℝ))
    (p : SimplexCounts (Fin k₁) (asyncRayGridDen k₁ k₂ n))
    (q : SimplexCounts (Fin k₂) (asyncRayGridDen k₁ k₂ n)) :
    let t := asyncRayGridDen k₁ k₂ n
    let ht : 0 < t := asyncRayGridDen_pos _ _ hn
    |(decodeBudgetRational (codedAsyncRayCandidate (encodeCodedAsyncRayInput v w₁ w₂) n
        (finFunctionFinEquiv p.val).val (finFunctionFinEquiv q.val).val) : ℝ) -
      asyncRayObjective (macOfWeights v hv) (decodeBudgetRational w₁) (decodeBudgetRational w₂)
        (p.toProbDist ht) (q.toProbDist ht)| ≤
      (4 * (1 / (n : ℝ))) / min (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) := by
  dsimp only
  have hvalid₁ := (codedCountsValid_iff (finFunctionFinEquiv p.val)).2 (by simpa using p.property)
  have hvalid₂ := (codedCountsValid_iff (finFunctionFinEquiv q.val)).2 (by simpa using q.property)
  let d := encodeCodedStationaryLaw v p q
  let f := fun S => (decodeBudgetRational (codedStationaryFacet d n (stationaryFacetIndex S)) : ℝ)
  have heval : (decodeBudgetRational (codedAsyncRayCandidate (encodeCodedAsyncRayInput v w₁ w₂) n
        (finFunctionFinEquiv p.val).val (finFunctionFinEquiv q.val).val) : ℝ) =
      asyncRayMinimum f (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) := by
    unfold codedAsyncRayCandidate encodeCodedAsyncRayInput codedAsyncRayDen
    dsimp only [Prod.fst, Prod.snd]
    rw [if_pos ⟨hvalid₁, hvalid₂⟩]
    simp only [decode_minRationalCode, decode_codedRayRatio, decode_addRationalCode,
      Rat.cast_min, Rat.cast_div, Rat.cast_add, asyncRayMinimum, f, d, encodeCodedStationaryLaw,
      stationaryFacetIndex]
  rw [heval]
  exact asyncRayMinimum_error h₁ h₂ (codedStationaryFacet_error v hv (asyncRayGridDen_pos _ _ hn) p q hn)

private theorem decodeBudgetRational_zero : decodeBudgetRational 0 = 0 := by
  simpa [natRationalCode, Nat.pair] using decode_natRationalCode 0

private theorem codedMax_le {u : ℝ} {seed : ℕ} {l : List ℕ}
    (hseed : (decodeBudgetRational seed : ℝ) ≤ u)
    (hl : ∀ a ∈ l, (decodeBudgetRational a : ℝ) ≤ u) :
    (decodeBudgetRational (maxRationalCodeList (seed, l)) : ℝ) ≤ u := by
  induction l generalizing seed with
  | nil => exact hseed
  | cons a l ih =>
    change (decodeBudgetRational (maxRationalCodeList (maxRationalCode (seed, a), l)) : ℝ) ≤ u
    apply ih
    · rw [decode_maxRationalCode, Rat.cast_max]
      exact max_le hseed (hl a List.mem_cons_self)
    · intro b hb
      exact hl b (List.mem_cons_of_mem _ hb)

private theorem codedMax_seed_le (seed : ℕ) (l : List ℕ) :
    (decodeBudgetRational seed : ℝ) ≤ (decodeBudgetRational (maxRationalCodeList (seed, l)) : ℝ) := by
  induction l generalizing seed with
  | nil => rfl
  | cons a l ih =>
    change (decodeBudgetRational seed : ℝ) ≤
      (decodeBudgetRational (maxRationalCodeList (maxRationalCode (seed, a), l)) : ℝ)
    refine le_trans ?_ (ih _)
    rw [decode_maxRationalCode, Rat.cast_max]
    exact le_max_left _ _

private theorem codedMax_mem_le (seed : ℕ) {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    (decodeBudgetRational a : ℝ) ≤ (decodeBudgetRational (maxRationalCodeList (seed, l)) : ℝ) := by
  induction l generalizing seed with
  | nil => simp at ha
  | cons b l ih =>
    change (decodeBudgetRational a : ℝ) ≤
      (decodeBudgetRational (maxRationalCodeList (maxRationalCode (seed, b), l)) : ℝ)
    rcases List.mem_cons.mp ha with rfl | ha
    · refine le_trans ?_ (codedMax_seed_le _ _)
      rw [decode_maxRationalCode, Rat.cast_max]
      exact le_max_right _ _
    · exact ih _ ha

private theorem simplexRound_toProbDist_congr {X : Type*} [Fintype X] [DecidableEq X]
    (x : X) (p : ProbDist X) {t t' : ℕ} (heq : t = t') (ht : 0 < t) (ht' : 0 < t') :
    (simplexRound x p t).toProbDist ht = (simplexRound x p t').toProbDist ht' := by
  subst t'
  rfl

set_option maxHeartbeats 800000 in
/-- The coded grid maximum approximates the same ray capacity as the rational
    evaluator, with a uniformly explicit error. -/
theorem codedAsyncRayGrid_error {k₁ k₂ kY : ℕ} [NeZero k₁] [NeZero k₂] [NeZero kY]
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ i j, 0 < ∑ y, v i j y)
    {w₁ w₂ n : ℕ} (hn : 0 < n) (h₁ : 0 < (decodeBudgetRational w₁ : ℝ))
    (h₂ : 0 < (decodeBudgetRational w₂ : ℝ)) :
    |(decodeBudgetRational (codedAsyncRayGrid (encodeCodedAsyncRayInput v w₁ w₂) n) : ℝ) -
      cAsyncRay (macOfWeights v hv) (decodeBudgetRational w₁) (decodeBudgetRational w₂)| ≤
      ((asyncRayGridError k₁ k₂ kY : ℝ) + 4) /
        ((n : ℝ) * min (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ)) := by
  let W := macOfWeights v hv
  let x := encodeCodedAsyncRayInput v w₁ w₂
  let t := asyncRayGridDen k₁ k₂ n
  have ht : 0 < t := asyncRayGridDen_pos _ _ hn
  let w₁' := (decodeBudgetRational w₁ : ℝ)
  let w₂' := (decodeBudgetRational w₂ : ℝ)
  let μ := min w₁' w₂'
  let C := cAsyncRay W w₁' w₂'
  let B := asyncRayGridError k₁ k₂ kY
  let f := fun i j => codedAsyncRayCandidate x n i j
  let L₁ := List.range ((t + 1) ^ k₁)
  let L₂ := List.range ((t + 1) ^ k₂)
  let F := fun i => maxRationalCodeList (0, L₂.map (f i))
  let U := (decodeBudgetRational (maxRationalCodeList (0, L₁.map F)) : ℝ)
  let ε := (4 * (1 / (n : ℝ))) / μ
  let η := ((B : ℝ) / (n : ℝ)) / μ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hμ : 0 < μ := lt_min h₁ h₂
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hη : 0 ≤ η := by unfold η; positivity
  have hmax := cAsyncRay_isGreatest_objective W h₁ h₂
  have hC₀ : 0 ≤ C := by
    have hpos : 0 ≤ asyncRayObjective W w₁' w₂' ProbDist.uniform ProbDist.uniform := by
      rw [asyncRayObjective, le_asyncRayMinimum_iff h₁ h₂]
      intro S
      rw [zero_mul]
      exact macF_S_nonneg _ _ _ _
    exact hpos.trans (hmax.2 ⟨_, _, rfl⟩)
  have hobj (p : ProbDist (Fin k₁)) (q : ProbDist (Fin k₂)) :
      asyncRayObjective W w₁' w₂' p q ≤ C := hmax.2 ⟨p, q, rfl⟩
  have hu i j (hi : i ∈ L₁) (hj : j ∈ L₂) : (decodeBudgetRational (f i j) : ℝ) ≤ C + ε := by
    by_cases hvalid : codedCountsValid k₁ t i ∧ codedCountsValid k₂ t j
    · have hi' : i < (t + 1) ^ k₁ := List.mem_range.mp hi
      have hj' : j < (t + 1) ^ k₂ := List.mem_range.mp hj
      let i' : Fin ((t + 1) ^ k₁) := ⟨i, hi'⟩
      let j' : Fin ((t + 1) ^ k₂) := ⟨j, hj'⟩
      let p : SimplexCounts (Fin k₁) t :=
        ⟨finFunctionFinEquiv.symm i', (codedCountsValid_iff i').1 hvalid.1⟩
      let q : SimplexCounts (Fin k₂) t :=
        ⟨finFunctionFinEquiv.symm j', (codedCountsValid_iff j').1 hvalid.2⟩
      have hp : (finFunctionFinEquiv p.val).val = i := by simp [p, i']
      have hq : (finFunctionFinEquiv q.val).val = j := by simp [q, j']
      have herr := codedAsyncRayCandidate_error v hv hn h₁ h₂ p q
      rw [hp, hq] at herr
      change |(decodeBudgetRational (f i j) : ℝ) - asyncRayObjective W w₁' w₂'
        (p.toProbDist ht) (q.toProbDist ht)| ≤ ε at herr
      linarith only [(abs_le.mp herr).2, hobj (p.toProbDist ht) (q.toProbDist ht)]
    · have hf : f i j = 0 := by
        unfold f codedAsyncRayCandidate x encodeCodedAsyncRayInput codedAsyncRayDen
        dsimp only [Prod.fst, Prod.snd]
        exact if_neg hvalid
      rw [hf, decodeBudgetRational_zero, Rat.cast_zero]
      exact add_nonneg hC₀ hε
  have hU : U ≤ C + ε := by
    apply codedMax_le
    · rw [decodeBudgetRational_zero, Rat.cast_zero]
      exact add_nonneg hC₀ hε
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      apply codedMax_le
      · rw [decodeBudgetRational_zero, Rat.cast_zero]
        exact add_nonneg hC₀ hε
      · intro y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        exact hu i j hi hj
  obtain ⟨p, q, hC⟩ := hmax.1
  let cp := simplexRound (0 : Fin k₁) p t
  let cq := simplexRound (0 : Fin k₂) q t
  let i := (finFunctionFinEquiv cp.val).val
  let j := (finFunctionFinEquiv cq.val).val
  have hi : i ∈ L₁ := List.mem_range.mpr (finFunctionFinEquiv cp.val).isLt
  have hj : j ∈ L₂ := List.mem_range.mpr (finFunctionFinEquiv cq.val).isLt
  have hf : (decodeBudgetRational (f i j) : ℝ) ≤ U :=
    (codedMax_mem_le 0 (l := L₂.map (f i)) (List.mem_map.mpr ⟨j, hj, rfl⟩)).trans
      (codedMax_mem_le 0 (l := L₁.map F) (List.mem_map.mpr ⟨i, hi, rfl⟩))
  have herr := codedAsyncRayCandidate_error v hv hn h₁ h₂ cp cq
  change |(decodeBudgetRational (f i j) : ℝ) - asyncRayObjective W w₁' w₂'
      (cp.toProbDist ht) (cq.toProbDist ht)| ≤ ε at herr
  have hround : |C - asyncRayObjective W w₁' w₂' (cp.toProbDist ht) (cq.toProbDist ht)| ≤ η := by
    change C = _ at hC
    rw [hC]
    change |asyncRayMinimum (fun S => macF_S W S p q) w₁' w₂' -
        asyncRayMinimum (fun S => macF_S W S (cp.toProbDist ht) (cq.toProbDist ht)) w₁' w₂'| ≤ η
    refine asyncRayMinimum_error (e := (B : ℝ) / (n : ℝ)) h₁ h₂ ?_
    intro S
    let t' := asyncRayGridDen (Fintype.card (Fin k₁)) (Fintype.card (Fin k₂)) n
    have ht' : 0 < t' := asyncRayGridDen_pos _ _ hn
    have hT : t' = t := by simp [t', t]
    have hP : (simplexRound (0 : Fin k₁) p t').toProbDist ht' = cp.toProbDist ht :=
      simplexRound_toProbDist_congr 0 p hT ht' ht
    have hQ : (simplexRound (0 : Fin k₂) q t').toProbDist ht' = cq.toProbDist ht :=
      simplexRound_toProbDist_congr 0 q hT ht' ht
    have hmesh := asyncRay_macF_grid_error W p q 0 0 hn S
    change |macF_S W S p q - macF_S W S
      ((simplexRound (0 : Fin k₁) p t').toProbDist ht')
      ((simplexRound (0 : Fin k₂) q t').toProbDist ht')| ≤ _ at hmesh
    rw [hP, hQ] at hmesh
    simpa only [Fintype.card_fin, B] using hmesh
  have hsum : ε + η = ((B : ℝ) + 4) / ((n : ℝ) * μ) := by
    unfold ε η
    field_simp [hμ.ne', hn'.ne'] <;> ring
  change |U - C| ≤ ((B : ℝ) + 4) / ((n : ℝ) * μ)
  rw [← hsum, abs_le]
  exact ⟨by linarith only [(abs_le.mp herr).1, (abs_le.mp hround).2, hf],
    by linarith only [hU, hη]⟩

private def codedAsyncRayErrorRadius (x : CodedAsyncRayInput) (n : ℕ) : ℕ :=
  codedRayRatio
    (encodeEntropyFraction
      (asyncRayGridError x.1.2.1 x.1.2.2.1 x.1.2.2.2 + 4, n))
    (minRationalCode x.2)

private theorem codedAsyncRayErrorRadius_primrec : Primrec₂ codedAsyncRayErrorRadius := by
  let D := CodedAsyncRayInput × ℕ
  have hc : Primrec (fun a : D => a.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hk₁ := Primrec.fst.comp hc
  have hk₂ := Primrec.fst.comp (Primrec.snd.comp hc)
  have hkY := Primrec.snd.comp (Primrec.snd.comp hc)
  have hprod := Primrec.nat_mul.comp (Primrec.nat_mul.comp hk₁ hk₂) hkY
  have hnum := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 24)
    (Primrec.nat_mul.comp (Primrec.const 8) hprod)) (Primrec.const 4)
  have hden := (Primrec.snd : Primrec (Prod.snd : D → ℕ))
  have hw := minRationalCode_primrec.comp (Primrec.snd.comp (Primrec.fst : Primrec (Prod.fst : D → _)))
  exact (codedRayRatio_primrec.comp (encodeEntropyFraction_primrec.comp (hnum.pair hden)) hw).to₂

/-- The pair of signed rational codes bracketing the asynchronous ray at
    accuracy index `stage + 1`. -/
def codedAsyncRayBrackets (x : CodedAsyncRayInput) (stage : ℕ) : ℕ × ℕ :=
  let n := stage + 1
  let c := codedAsyncRayGrid x n
  let r := codedAsyncRayErrorRadius x n
  (addRationalCode (c, negateRationalCode r), addRationalCode (c, r))

theorem codedAsyncRayBrackets_primrec : Primrec₂ codedAsyncRayBrackets := by
  let D := CodedAsyncRayInput × ℕ
  have hx : Primrec (Prod.fst : D → CodedAsyncRayInput) := Primrec.fst
  have hn : Primrec (fun x : D => x.2 + 1) := Primrec.succ.comp Primrec.snd
  have hc := codedAsyncRayGrid_primrec.comp hx hn
  have hr := codedAsyncRayErrorRadius_primrec.comp hx hn
  exact ((addRationalCode_primrec.comp (hc.pair (negateRationalCode_primrec.comp hr))).pair
    (addRationalCode_primrec.comp (hc.pair hr))).to₂

private theorem decode_codedAsyncRayErrorRadius (x : CodedAsyncRayInput) (stage : ℕ) :
    (decodeBudgetRational (codedAsyncRayErrorRadius x (stage + 1)) : ℝ) =
      ((asyncRayGridError x.1.2.1 x.1.2.2.1 x.1.2.2.2 : ℝ) + 4) /
        (((stage + 1 : ℕ) : ℝ) *
          min (decodeBudgetRational x.2.1 : ℝ) (decodeBudgetRational x.2.2 : ℝ)) := by
  unfold codedAsyncRayErrorRadius
  rw [decode_codedRayRatio, decode_minRationalCode,
    decode_encodeEntropyFraction (_, stage + 1) (Nat.succ_pos stage)]
  push_cast
  rw [div_div]

/-- Exact width of the coded grid bracket. -/
theorem codedAsyncRayBrackets_width (x : CodedAsyncRayInput) (stage : ℕ) :
    (decodeBudgetRational (codedAsyncRayBrackets x stage).2 : ℝ) -
      (decodeBudgetRational (codedAsyncRayBrackets x stage).1 : ℝ) =
      2 * ((asyncRayGridError x.1.2.1 x.1.2.2.1 x.1.2.2.2 : ℝ) + 4) /
        (((stage + 1 : ℕ) : ℝ) *
          min (decodeBudgetRational x.2.1 : ℝ) (decodeBudgetRational x.2.2 : ℝ)) := by
  simp only [codedAsyncRayBrackets, Prod.fst, Prod.snd, decode_addRationalCode,
    decode_negateRationalCode, Rat.cast_add, Rat.cast_neg, decode_codedAsyncRayErrorRadius]
  ring

/-- The decoded brackets contain the real ray capacity of every valid encoded instance. -/
theorem codedAsyncRayBrackets_sound {k₁ k₂ kY : ℕ} [NeZero k₁] [NeZero k₂] [NeZero kY]
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ i j, 0 < ∑ y, v i j y)
    {w₁ w₂ : ℕ} (h₁ : 0 < (decodeBudgetRational w₁ : ℝ))
    (h₂ : 0 < (decodeBudgetRational w₂ : ℝ)) (stage : ℕ) :
    let bracket := codedAsyncRayBrackets (encodeCodedAsyncRayInput v w₁ w₂) stage
    let C := cAsyncRay (macOfWeights v hv) (decodeBudgetRational w₁) (decodeBudgetRational w₂)
    (decodeBudgetRational bracket.1 : ℝ) ≤ C ∧ C ≤ (decodeBudgetRational bracket.2 : ℝ) := by
  have herr := abs_le.mp (codedAsyncRayGrid_error v hv (Nat.succ_pos stage) h₁ h₂)
  dsimp only
  simp only [codedAsyncRayBrackets, Prod.fst, Prod.snd, decode_addRationalCode,
    decode_negateRationalCode, Rat.cast_add, Rat.cast_neg, decode_codedAsyncRayErrorRadius]
  dsimp only [encodeCodedAsyncRayInput]
  simp only [Nat.succ_eq_add_one, encodeCodedAsyncRayInput] at herr
  exact ⟨by linarith only [herr.2], by linarith only [herr.1]⟩

open Lean in
run_cmd do
  for decl in [``codedAsyncRayCandidate_primrec, ``codedAsyncRayGrid_primrec,
      ``codedAsyncRayGrid_error, ``codedAsyncRayBrackets_primrec, ``codedAsyncRayBrackets_width,
      ``codedAsyncRayBrackets_sound] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
