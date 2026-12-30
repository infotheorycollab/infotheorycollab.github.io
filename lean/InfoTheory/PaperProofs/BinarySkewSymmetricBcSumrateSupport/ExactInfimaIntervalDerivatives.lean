import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaIntervals
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaStationarity

/-! # Forward interval differentiation for the BSSC root certificates -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

/-- The arithmetic and entropy operations occurring in the BSSC residuals. -/
inductive RootExpression (n : ℕ)
  | constant (q : ℚ)
  | coordinate (i : Fin n)
  | add (a b : RootExpression n)
  | sub (a b : RootExpression n)
  | mul (a b : RootExpression n)
  | div (a b : RootExpression n)
  | neg (a : RootExpression n)
  | entropy (a : RootExpression n)
  | slope (a : RootExpression n)

namespace RootExpression

variable {n : ℕ}

instance : Add (RootExpression n) := ⟨add⟩
instance : Sub (RootExpression n) := ⟨sub⟩
instance : Mul (RootExpression n) := ⟨mul⟩
instance : Div (RootExpression n) := ⟨div⟩
instance : Neg (RootExpression n) := ⟨neg⟩
instance (k : ℕ) : OfNat (RootExpression n) k := ⟨constant k⟩

noncomputable def value (z : Fin n → ℝ) : RootExpression n → ℝ
  | .constant q => (q : ℝ)
  | .coordinate i => z i
  | .add a b => value z a + value z b
  | .sub a b => value z a - value z b
  | .mul a b => value z a * value z b
  | .div a b => value z a / value z b
  | .neg a => -value z a
  | .entropy a => binaryEntropy (value z a)
  | .slope a => log2 ((1 - value z a) / value z a)

/-- Enclose the value and first directional derivative together. Failing a
strict domain test yields no interval. -/
def intervals (X V : Fin n → RootInterval) : RootExpression n → Option (RootInterval × RootInterval)
  | .constant q => some (RootInterval.point q, RootInterval.point 0)
  | .coordinate i => some (X i, V i)
  | .add a b => do
    let A ← intervals X V a
    let B ← intervals X V b
    return (A.1.add B.1, A.2.add B.2)
  | .sub a b => do
    let A ← intervals X V a
    let B ← intervals X V b
    return (A.1.sub B.1, A.2.sub B.2)
  | .mul a b => do
    let A ← intervals X V a
    let B ← intervals X V b
    return (A.1.mul B.1, (A.2.mul B.1).add (A.1.mul B.2))
  | .div a b => do
    let A ← intervals X V a
    let B ← intervals X V b
    if 0 < B.1.lower ∧ 0 < (B.1.mul B.1).lower then
      return (A.1.div B.1, ((A.2.mul B.1).sub (A.1.mul B.2)).div (B.1.mul B.1))
    else none
  | .neg a => do
    let A ← intervals X V a
    return (A.1.neg, A.2.neg)
  | .entropy a => do
    let A ← intervals X V a
    if 0 < A.1.lower ∧ A.1.upper < 1 ∧ 0 < A.1.slopeRatio.lower then
      return (A.1.entropy, A.1.entropySlope.mul A.2)
    else none
  | .slope a => do
    let A ← intervals X V a
    if 0 < A.1.lower ∧ A.1.upper < 1 ∧ 0 < A.1.slopeRatio.lower ∧ 0 < A.1.curvatureDenominator.lower then
      return (A.1.entropySlope, A.1.entropyCurvature.mul A.2)
    else none

private noncomputable def along (z v : Fin n → ℝ) (e : RootExpression n) (t : ℝ) : ℝ :=
  e.value (fun i => z i + t * v i)

@[simp] private theorem along_zero (z v : Fin n → ℝ) (e : RootExpression n) : along z v e 0 = e.value z := by
  simp [along]

private theorem interior_of_contains {A : RootInterval} {x : ℝ} (hx : A.Contains x)
    (hL : 0 < A.lower) (hU : A.upper < 1) : x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(Rat.cast_pos.mpr hL).trans_le hx.1, hx.2.trans_lt (by exact_mod_cast hU)⟩

/-- Successful interval evaluation bounds the real residual and its actual
directional derivative. Every composition is justified by its Lean derivative. -/
theorem intervals_sound (X V : Fin n → RootInterval) (z v : Fin n → ℝ)
    (hX : ∀ i, (X i).Contains (z i)) (hV : ∀ i, (V i).Contains (v i))
    (e : RootExpression n) {R D : RootInterval} (h : intervals X V e = some (R, D)) :
    R.Contains (e.value z) ∧
      ∃ d, D.Contains d ∧ HasDerivAt (fun t : ℝ => e.value (fun i => z i + t * v i)) d 0 := by
  change R.Contains (e.value z) ∧ ∃ d, D.Contains d ∧ HasDerivAt (along z v e) d 0
  induction e generalizing R D with
  | constant q =>
    simp only [intervals, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨RootInterval.point_contains q, 0, ?_, ?_⟩
    · exact ⟨le_rfl, le_rfl⟩
    · exact hasDerivAt_const 0 (q : ℝ)
  | coordinate i =>
    simp only [intervals, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨hX i, v i, hV i, ?_⟩
    rw [show along z v (.coordinate i) = (fun t => z i + t * v i) from rfl]
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (z i)
  | add a b ha hb =>
    cases hA : intervals X V a with
    | none => simp [intervals, hA] at h
    | some A =>
      cases hB : intervals X V b with
      | none => simp [intervals, hA, hB] at h
      | some B =>
        rcases ha hA with ⟨hAv, a', hAd, hDa⟩
        rcases hb hB with ⟨hBv, b', hBd, hDb⟩
        simp [intervals, hA, hB] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨RootInterval.add_contains hAv hBv, a' + b',
          RootInterval.add_contains hAd hBd, hDa.add hDb⟩
  | sub a b ha hb =>
    cases hA : intervals X V a with
    | none => simp [intervals, hA] at h
    | some A =>
      cases hB : intervals X V b with
      | none => simp [intervals, hA, hB] at h
      | some B =>
        rcases ha hA with ⟨hAv, a', hAd, hDa⟩
        rcases hb hB with ⟨hBv, b', hBd, hDb⟩
        simp [intervals, hA, hB] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨RootInterval.sub_contains hAv hBv, a' - b',
          RootInterval.sub_contains hAd hBd, hDa.sub hDb⟩
  | mul a b ha hb =>
    cases hA : intervals X V a with
    | none => simp [intervals, hA] at h
    | some A =>
      cases hB : intervals X V b with
      | none => simp [intervals, hA, hB] at h
      | some B =>
        rcases ha hA with ⟨hAv, a', hAd, hDa⟩
        rcases hb hB with ⟨hBv, b', hBd, hDb⟩
        simp [intervals, hA, hB] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨RootInterval.mul_contains hAv hBv, a' * b.value z + a.value z * b',
          RootInterval.add_contains (RootInterval.mul_contains hAd hBv)
            (RootInterval.mul_contains hAv hBd), ?_⟩
        rw [show along z v (.mul a b) = along z v a * along z v b from rfl]
        simpa only [along_zero] using hDa.mul hDb
  | div a b ha hb =>
    cases hA : intervals X V a with
    | none => simp [intervals, hA] at h
    | some A =>
      cases hB : intervals X V b with
      | none => simp [intervals, hA, hB] at h
      | some B =>
        rcases ha hA with ⟨hAv, a', hAd, hDa⟩
        rcases hb hB with ⟨hBv, b', hBd, hDb⟩
        by_cases hpos : 0 < B.1.lower ∧ 0 < (B.1.mul B.1).lower
        · simp [intervals, hA, hB, hpos] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨RootInterval.div_contains hAv hBv hpos.1,
            (a' * b.value z - a.value z * b') / b.value z ^ 2, ?_, ?_⟩
          · rw [pow_two]
            exact RootInterval.div_contains
              (RootInterval.sub_contains (RootInterval.mul_contains hAd hBv) (RootInterval.mul_contains hAv hBd))
              (RootInterval.mul_contains hBv hBv) hpos.2
          · have hb0 : 0 < b.value z := (Rat.cast_pos.mpr hpos.1).trans_le hBv.1
            have hb0' : along z v b 0 ≠ 0 := by simpa using hb0.ne'
            rw [show along z v (.div a b) = along z v a / along z v b from rfl]
            simpa only [along_zero] using hDa.div hDb hb0'
        · simp [intervals, hA, hB, hpos] at h
  | neg a ha =>
    cases hA : intervals X V a with
    | none => simp [intervals, hA] at h
    | some A =>
      rcases ha hA with ⟨hAv, a', hAd, hDa⟩
      simp [intervals, hA] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨RootInterval.neg_contains hAv, -a', RootInterval.neg_contains hAd, hDa.neg⟩
  | entropy a ha =>
    cases hA : intervals X V a with
    | none => simp [intervals, hA] at h
    | some A =>
      rcases ha hA with ⟨hAv, a', hAd, hDa⟩
      by_cases hp : 0 < A.1.lower ∧ A.1.upper < 1 ∧ 0 < A.1.slopeRatio.lower
      · simp [intervals, hA, hp] at h
        rcases h with ⟨rfl, rfl⟩
        have hi := interior_of_contains hAv hp.1 hp.2.1
        refine ⟨RootInterval.entropy_contains hAv hp.1 hp.2.1, _, RootInterval.mul_contains
          (RootInterval.entropySlope_contains hAv hp.1 hp.2.2) hAd, ?_⟩
        exact (hasDerivAt_binaryEntropy hi.1 hi.2).comp_of_eq 0 hDa (along_zero z v a).symm
      · simp [intervals, hA, hp] at h
  | slope a ha =>
    cases hA : intervals X V a with
    | none => simp [intervals, hA] at h
    | some A =>
      rcases ha hA with ⟨hAv, a', hAd, hDa⟩
      by_cases hp : 0 < A.1.lower ∧ A.1.upper < 1 ∧ 0 < A.1.slopeRatio.lower ∧ 0 < A.1.curvatureDenominator.lower
      · simp [intervals, hA, hp] at h
        rcases h with ⟨rfl, rfl⟩
        have hi := interior_of_contains hAv hp.1 hp.2.1
        refine ⟨RootInterval.entropySlope_contains hAv hp.1 hp.2.2.1, _, RootInterval.mul_contains
          (RootInterval.entropyCurvature_contains hAv hp.2.2.2) hAd, ?_⟩
        exact (entropySlope_hasDerivAt hi).comp_of_eq 0 hDa (along_zero z v a).symm
      · simp [intervals, hA, hp] at h

/-- Freeze the other coordinates to their prescribed parameter boxes and vary
one scalar coordinate over a rational interval. -/
def boxValue (X : Fin n → RootInterval) (j : Fin n) (e : RootExpression n)
    (l u : ℚ) : Option RootInterval :=
  (intervals (Function.update X j ⟨l, u⟩) (fun _ => RootInterval.point 0) e).map Prod.fst

theorem boxValue_sound (X : Fin n → RootInterval) (z : Fin n → ℝ) (j : Fin n) (e : RootExpression n)
    (hX : ∀ i, (X i).Contains (z i)) (l u : ℚ) (I : RootInterval) (hI : boxValue X j e l u = some I)
    (x : ℝ) (hx : x ∈ Set.Icc (l : ℝ) (u : ℝ)) :
    I.Contains (e.value (Function.update z j x)) := by
  let Y := Function.update X j (⟨l, u⟩ : RootInterval)
  let y := Function.update z j x
  have hY (i : Fin n) : (Y i).Contains (y i) := by
    by_cases hi : i = j
    · subst i
      simpa only [Y, y, Function.update_self, RootInterval.Contains, Set.mem_Icc] using hx
    · simpa only [Y, y, Function.update_of_ne hi] using hX i
  change (intervals Y (fun _ => RootInterval.point 0) e).map Prod.fst = some I at hI
  cases h : intervals Y (fun _ => RootInterval.point 0) e with
  | none => simp [h] at hI
  | some p =>
    simp [h] at hI
    subst I
    exact (intervals_sound Y (fun _ => RootInterval.point 0) y (fun _ => 0) hY
      (fun _ => ⟨le_rfl, le_rfl⟩) e h).1

/-- A computed positive bisection proves the claimed inequality uniformly
over all remaining real parameters in the given optimizer box. -/
theorem positiveAlongBox (X : Fin n → RootInterval) (z : Fin n → ℝ) (j : Fin n)
    (e : RootExpression n) (hX : ∀ i, (X i).Contains (z i)) {fuel : ℕ} {l u : ℚ}
    (hCheck : positiveByBisection (boxValue X j e) fuel l u = true) :
    ∀ t ∈ Set.Icc (l : ℝ) (u : ℝ), 0 < e.value (Function.update z j t) :=
  positiveByBisection_sound _ _ (boxValue_sound X z j e hX) hCheck

end RootExpression

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootExpression.intervals_sound,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootExpression.positiveAlongBox] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
