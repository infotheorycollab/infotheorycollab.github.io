import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaRootData
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaRootExpressions

/-! # Applying rational interval certificates to the concrete Krawczyk maps -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open scoped BigOperators NNReal
open RootExpression RootInterval

variable {n : ℕ}

private def expressionSum : (k : ℕ) → (Fin k → RootExpression n) → RootExpression n
  | 0, _ => .constant 0
  | k + 1, f => f 0 + expressionSum k (fun j => f j.succ)

private theorem expressionSum_value (z : Fin n → ℝ) (k : ℕ) (f : Fin k → RootExpression n) :
    (expressionSum k f).value z = ∑ j, (f j).value z := by
  induction k with
  | zero => simp [expressionSum, RootExpression.value]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    change (f 0).value z + (expressionSum k (fun j => f j.succ)).value z = _
    rw [ih]

private def preconditionedExpression (F : Fin n → RootExpression n) (M : Fin n → Fin n → ℤ)
    (i : Fin n) : RootExpression n :=
  expressionSum n (fun j => .constant ((M i j : ℚ) / 2 ^ 160) * F j)

private theorem preconditionedExpression_value (F : Fin n → RootExpression n)
    (M : Fin n → Fin n → ℤ) (i : Fin n) (z : Fin n → ℝ) :
    (preconditionedExpression F M i).value z =
      makeOptimizerPreconditioner M (fun j => (F j).value z) i := by
  rw [preconditionedExpression, expressionSum_value]
  change (∑ j, (((M i j : ℚ) / 2 ^ 160 : ℚ) : ℝ) * (F j).value z) =
    ∑ j, ((M i j : ℝ) / optimizerBoxScale) * (F j).value z
  push_cast <;> rfl

private def correctionExpression (F : Fin n → RootExpression n) (M : Fin n → Fin n → ℤ)
    (i : Fin n) : RootExpression n := .coordinate i - preconditionedExpression F M i

private def magnitude (I : RootInterval) : ℚ := max |I.lower| |I.upper|

private theorem abs_le_magnitude {I : RootInterval} {x : ℝ} (h : I.Contains x) :
    |x| ≤ (magnitude I : ℝ) := by
  unfold magnitude
  push_cast
  refine (abs_le).mpr ⟨?_, ?_⟩
  · exact (neg_le_neg ((neg_le_abs _).trans (le_max_left _ _))).trans (by simpa using h.1)
  · exact h.2.trans ((le_abs_self _).trans (le_max_right _ _))

private def intervalBox (c : Fin n → ℚ) (i : Fin n) : RootInterval :=
  let D : ℚ := 2 ^ 160
  let r : ℚ := 1 / 10 ^ 22
  ⟨(⌊(c i - r) * D⌋ : ℚ) / D, (⌈(c i + r) * D⌉ : ℚ) / D⟩

private theorem intervalBox_contains (c : Fin n → ℚ) {z : Fin n → ℝ}
    (hz : z ∈ optimizerBox (fun i => (c i : ℝ))) (i : Fin n) : (intervalBox c i).Contains (z i) := by
  obtain ⟨hL, hU⟩ := hz
  have hl := hL i
  have hu := hU i
  simp only [optimizerBoxLower, optimizerBoxUpper, optimizerBoxScale, optimizerBoxRadius] at hl hu
  unfold intervalBox RootInterval.Contains
  push_cast
  rw [← Rat.floor_cast (α := ℝ), ← Rat.ceil_cast (α := ℝ)]
  push_cast
  exact ⟨hl, hu⟩

private def coordinateDirection (j i : Fin n) : RootInterval := point (if i = j then 1 else 0)

private theorem coordinateDirection_contains (j i : Fin n) :
    (coordinateDirection j i).Contains ((Pi.single j 1 : Fin n → ℝ) i) := by
  rcases eq_or_ne i j with rfl | h
  · simp [coordinateDirection, point, RootInterval.Contains]
  · simp [coordinateDirection, point, RootInterval.Contains, Pi.single_apply, h, h.symm]

private def centerOutput (F : Fin n → RootExpression n) (M : Fin n → Fin n → ℤ)
    (c : Fin n → ℚ) (i : Fin n) : Option (RootInterval × RootInterval) :=
  intervals (fun k => point (c k)) (fun _ => point 0) (preconditionedExpression F M i)

private def jacobianOutput (F : Fin n → RootExpression n) (M : Fin n → Fin n → ℤ)
    (c : Fin n → ℚ) (i j : Fin n) : Option (RootInterval × RootInterval) :=
  intervals (intervalBox c) (coordinateDirection j) (correctionExpression F M i)

/-- The finite checks only compare rational endpoints of the actual residual
and Jacobian computations with the prescribed center and contraction budgets. -/
def RootIntervalCertificate (F : Fin n → RootExpression n) (M : Fin n → Fin n → ℤ)
    (c : Fin n → ℚ) : Prop :=
  (∀ i, (centerOutput F M c i).isSome = true ∧
    ((centerOutput F M c i).map (fun q => magnitude q.1)).getD 0 ≤ 1 / 10 ^ 24) ∧
  (∀ i, (∀ j, (jacobianOutput F M c i j).isSome = true) ∧
    (∑ j, ((jacobianOutput F M c i j).map (fun q => magnitude q.2)).getD 0) ≤ 1 / 10 ^ 18)

instance (F : Fin n → RootExpression n) (M : Fin n → Fin n → ℤ) (c : Fin n → ℚ) :
    Decidable (RootIntervalCertificate F M c) := by unfold RootIntervalCertificate; infer_instance

private theorem derivativeAlongDirection (z v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => (fun i => z i + t * v i)) v 0 := by
  refine hasDerivAt_pi.mpr fun i => ?_
  simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (z i)

private theorem correctionDerivative_identified (Q : (Fin n → ℝ) → (Fin n → ℝ))
    {z v : Fin n → ℝ} (hQ : DifferentiableAt ℝ Q z) (i : Fin n) {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => Q (fun k => z k + t * v k) i) d 0) :
    d = fderiv ℝ Q z v i := by
  have hProj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := Q z)
  have hf := hProj.comp z hQ.hasFDerivAt
  have hChain : HasDerivAt (fun t : ℝ => Q (fun k => z k + t * v k) i) (fderiv ℝ Q z v i) 0 :=
    hf.comp_hasDerivAt_of_eq 0 (derivativeAlongDirection z v) (by funext j; simp)
  exact h.unique hChain

/-- A rational interval certificate for the stated residual function proves the
existence and uniqueness of an exact root in its dyadic optimizer box. -/
theorem optimizerBox_root_of_interval_certificate (F : (Fin n → ℝ) → (Fin n → ℝ))
    (E : Fin n → RootExpression n) (M : Fin n → Fin n → ℤ) (c : Fin n → ℚ)
    (hExpr : ∀ z i, (E i).value z = F z i)
    (hDiff : ∀ z ∈ optimizerBox (fun i => (c i : ℝ)), DifferentiableAt ℝ F z)
    (hCert : RootIntervalCertificate E M c) :
    ∃! z, z ∈ optimizerBox (fun i => (c i : ℝ)) ∧ F z = 0 := by
  let A := makeOptimizerPreconditioner M
  let C : Fin n → ℝ := fun i => (c i : ℝ)
  let q : ℝ≥0 := 1 / 10 ^ 18
  let e : ℝ := 1 / 10 ^ 24
  have hFun (z : Fin n → ℝ) : (fun j => (E j).value z) = F z := funext (hExpr z)
  have he : 0 ≤ e := by norm_num [e]
  have hCenter : ‖A (F C)‖ ≤ e := by
    refine (pi_norm_le_iff_of_nonneg he).mpr fun i => ?_
    obtain ⟨hSome, hMagnitude⟩ := hCert.1 i
    cases hI : centerOutput E M c i with
    | none => simp [hI] at hSome
    | some I =>
      have hVal := (intervals_sound (fun k => point (c k)) (fun _ => point 0) C (fun _ => 0)
        (fun k => point_contains (c k)) (fun _ => ⟨le_rfl, le_rfl⟩) _ hI).1
      rw [preconditionedExpression_value, hFun] at hVal
      rw [Real.norm_eq_abs]
      refine (abs_le_magnitude hVal).trans ?_
      simpa [e, hI] using (Rat.cast_le (K := ℝ)).mpr hMagnitude
  have hRows (z : Fin n → ℝ) (hz : z ∈ optimizerBox C) (i : Fin n) :
      ∑ j, |optimizerCorrectionJacobian F A z i j| ≤ q := by
    obtain ⟨hSome, hMagnitude⟩ := hCert.2 i
    let G := fun w : Fin n → ℝ => w - A (F w)
    have hG : DifferentiableAt ℝ G z :=
      differentiableAt_id.sub (A.toContinuousLinearMap.differentiableAt.comp z (hDiff z hz))
    have hGExpr (w : Fin n → ℝ) : (correctionExpression E M i).value w = G w i := by
      change w i - (preconditionedExpression E M i).value w = _
      rw [preconditionedExpression_value, hFun]
      rfl
    have hEntry (j : Fin n) : |optimizerCorrectionJacobian F A z i j| ≤
        ((((jacobianOutput E M c i j).map (fun I => magnitude I.2)).getD 0 : ℚ) : ℝ) := by
      cases hI : jacobianOutput E M c i j with
      | none =>
        have hj := hSome j
        simp [hI] at hj
      | some I =>
        obtain ⟨d, hD, hDeriv⟩ := (intervals_sound (intervalBox c) (coordinateDirection j)
          z (Pi.single j 1) (intervalBox_contains c hz) (coordinateDirection_contains j) _ hI).2
        have hd : d = optimizerCorrectionJacobian F A z i j :=
          correctionDerivative_identified G hG i (by simpa only [hGExpr] using hDeriv)
        simpa [hI, hd] using abs_le_magnitude hD
    exact (Finset.sum_le_sum fun j _ => hEntry j).trans (by
      have h := (Rat.cast_le (K := ℝ)).mpr hMagnitude
      push_cast at h
      simpa [q] using h)
  refine optimizerBox_has_unique_root_of_verified_rows F A C q (by norm_num [q]) e hDiff hCenter hRows ?_
  norm_num [q, e, optimizerBoxRadius, optimizerBoxScale]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let result := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.optimizerBox_root_of_interval_certificate
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
