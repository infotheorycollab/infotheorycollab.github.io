import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyWholeClock
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyMeshClock

/-! # The two printed classes of fixed-alphabet binary running-time bounds -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyFromSource

open RationalRegisters RationalRegisters.BernsteinTiming
open scoped BigOperators

private theorem cast_eval {σ : Type} (p : MvPolynomial σ ℕ) (x : σ → ℕ) :
    (MvPolynomial.eval x p : ℝ) = MvPolynomial.eval₂ (Nat.castRingHom ℝ) (fun i => (x i : ℝ)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [MvPolynomial.eval₂_mul, hp]

private theorem eval_cast_mono {σ : Type} (p : MvPolynomial σ ℕ) {x y : σ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    0 ≤ MvPolynomial.eval₂ (Nat.castRingHom ℝ) x p ∧
      MvPolynomial.eval₂ (Nat.castRingHom ℝ) x p ≤ MvPolynomial.eval₂ (Nat.castRingHom ℝ) y p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simpa only [MvPolynomial.eval₂_add] using
      And.intro (add_nonneg hp.1 hq.1) (add_le_add hp.2 hq.2)
  | mul_X p i hp =>
    simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using
      And.intro (mul_nonneg hp.1 (hx i)) (mul_le_mul hp.2 (hxy i) (hx i) (hp.1.trans hp.2))

/-- Compose the verified natural clock with any real polynomial mesh bound.
Its final variable is the original, complete binary input length. -/
noncomputable def substituteMesh {n : ℕ} (base : Poly) (mesh : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp (Nat.castRingHom ℝ))
    ![MvPolynomial.rename Fin.castSucc mesh, MvPolynomial.X (Fin.last n)] base

private theorem substituteMesh_eval {n : ℕ} (base : Poly) (mesh : MvPolynomial (Fin n) ℝ)
    (x : Fin (n + 1) → ℝ) :
    MvPolynomial.eval x (substituteMesh base mesh) = MvPolynomial.eval₂ (Nat.castRingHom ℝ)
      ![MvPolynomial.eval (x ∘ Fin.castSucc) mesh, x (Fin.last n)] base := by
  rw [substituteMesh, MvPolynomial.eval_eval₂]
  have h : (MvPolynomial.eval x).comp (MvPolynomial.C.comp (Nat.castRingHom ℝ)) =
      Nat.castRingHom ℝ := by
    apply RingHom.ext
    intro q
    simp
  rw [h]
  congr 1
  funext i
  fin_cases i <;> simp [MvPolynomial.eval_rename]

variable {W : Type} [DecidableEq W] [Fintype W] {Ω : W → Type}

/-- The manuscript's input hypotheses for the ordinary rate-estimator path. -/
structure ValidData (I : RationalTwoWayInput) : Prop where
  nonnegative : ∀ z, 0 ≤ I.p z
  mass : ∑ z, I.p z = 1
  distortion₁ : ∀ x x', 0 ≤ I.d₁ x x'
  distortion₂ : ∀ y y', 0 ≤ I.d₂ y y'
  diagonal₁ : ∀ x, I.d₁ x x = 0
  diagonal₂ : ∀ y, I.d₂ y y = 0
  targets : 0 ≤ I.D
  tolerance : 0 < I.tolerance
  tolerance_le : I.tolerance ≤ 1

def visitFor (solver : KhachiyanBinarySolver) {k l : ℕ}
    (implementation : Routine (Alphabet solver k l Ω)) (I : RationalTwoWayInput) (hkI : I.k = k) (hlI : I.l = l) :
    Routine (Alphabet solver I.k I.l Ω) := by
  rw [hkI, hlI]
  exact implementation

private theorem deadline {n k l : ℕ} (solver : KhachiyanBinarySolver)
    (implementation : Routine (Alphabet solver k l Ω)) (visit : Poly) (scale : MvPolynomial (Fin n) ℝ)
    (I : RationalTwoWayInput) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hkI : I.k = k) (hlI : I.l = l) (hk : 0 < k) (hl : 0 < l) (hd : 1 ≤ (k - 1) + (l - 1))
    (data : ValidData I) (S visitTime : ℕ) (grid : I.GridMeshBound S)
    (hVisit : visitTime ≤ MvPolynomial.eval ![S, I.binaryEncoding.length] visit)
    (x : Fin (n + 1) → ℝ) (hScale : (S : ℝ) ≤ MvPolynomial.eval (x ∘ Fin.castSucc) scale)
    (hLength : x (Fin.last n) = I.binaryEncoding.length) :
    (outputTime solver I (visitFor solver implementation I hkI hlI) S
      (I.gridFoldOperandHeight solver S) visitTime : ℝ) ≤
      MvPolynomial.eval x (substituteMesh (wholeClock solver k l implementation (MvPolynomial.X 0)
        (MvPolynomial.X 1) visit) scale) := by
  subst k
  subst l
  let a : Fin 2 → ℕ := ![S, I.binaryEncoding.length]
  let p := wholeClock solver I.k I.l implementation (MvPolynomial.X 0) (MvPolynomial.X 1) visit
  have h := RateReplyReduce.height_of_grid solver I grid hk hl hd data.nonnegative data.mass data.distortion₁
    data.distortion₂ data.diagonal₁ data.diagonal₂ data.targets data.tolerance data.tolerance_le
  have timeBound : outputTime solver I implementation S (I.gridFoldOperandHeight solver S) visitTime ≤ MvPolynomial.eval a p := by
    have main := outputTime_le solver I implementation a (MvPolynomial.X 0) (MvPolynomial.X 1) visit visitTime
      (by simp [a]) hVisit (by simpa [a] using grid) (by simpa [a] using h) hk hl data.tolerance
      data.targets data.nonnegative data.mass
    simpa [a, p] using main
  have timeReal : (outputTime solver I implementation S (I.gridFoldOperandHeight solver S) visitTime : ℝ) ≤
      (MvPolynomial.eval a p : ℝ) := by exact_mod_cast timeBound
  have adjust (i : Fin 2) : (a i : ℝ) ≤
      (![MvPolynomial.eval (x ∘ Fin.castSucc) scale, x (Fin.last n)] : Fin 2 → ℝ) i := by
    fin_cases i
    · exact hScale
    · simpa [a, hLength]
  rw [substituteMesh_eval]
  exact timeReal.trans ((cast_eval p a).le.trans (eval_cast_mono p (fun _ => Nat.cast_nonneg _) adjust).2)

/-- Theorem 5(a). The whole machine clock uses inverse tolerance, the original
distortion ratio, and the input bit length. -/
theorem positiveDeadline (solver : KhachiyanBinarySolver) {k l : ℕ}
    (implementation : Routine (Alphabet solver k l Ω)) (visit : Poly) (hk : 0 < k) (hl : 0 < l)
    (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ p : MvPolynomial (Fin 3) ℝ,
      ∀ (I : RationalTwoWayInput) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
      (hkI : I.k = k) (hlI : I.l = l), ValidData I → 0 < I.D.1 → 0 < I.D.2 →
      ∃ S : ℕ, I.GridMeshBound S ∧ ∀ visitTime : ℕ,
        visitTime ≤ MvPolynomial.eval ![S, I.binaryEncoding.length] visit →
        (outputTime solver I (visitFor solver implementation I hkI hlI) S
          (I.gridFoldOperandHeight solver S) visitTime : ℝ) ≤
          MvPolynomial.eval ![(I.tolerance : ℝ)⁻¹, (I.Dmax : ℝ) / min (I.D.1 : ℝ) (I.D.2 : ℝ),
            (I.binaryEncoding.length : ℝ)] p := by
  obtain ⟨scale, bound⟩ := RateReplyMeshClock.positiveScale hk hl hd
  refine ⟨substituteMesh (wholeClock solver k l implementation (MvPolynomial.X 0) (MvPolynomial.X 1) visit)
    scale, ?_⟩
  intro I _ _ hkI hlI data h₁ h₂
  obtain ⟨S, grid, hScale⟩ := bound I hkI hlI h₁ h₂ data.tolerance data.tolerance_le
  refine ⟨S, grid, fun visitTime hVisit => ?_⟩
  let x : Fin 3 → ℝ :=
    ![(I.tolerance : ℝ)⁻¹, (I.Dmax : ℝ) / min (I.D.1 : ℝ) (I.D.2 : ℝ), (I.binaryEncoding.length : ℝ)]
  have projection : x ∘ Fin.castSucc =
      ![(I.tolerance : ℝ)⁻¹, (I.Dmax : ℝ) / min (I.D.1 : ℝ) (I.D.2 : ℝ)] := by
    funext i
    fin_cases i <;> rfl
  exact deadline solver implementation visit scale I hkI hlI hk hl hd data S visitTime grid hVisit x
    (by rw [projection]; exact hScale) rfl

/-- Theorem 5(b). Four explicit inverse or distortion parameters and the input
bit length control the whole machine clock. -/
theorem zeroFaceDeadline (solver : KhachiyanBinarySolver) {k l : ℕ}
    (implementation : Routine (Alphabet solver k l Ω)) (visit : Poly) (hk : 0 < k) (hl : 0 < l)
    (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ p : MvPolynomial (Fin 5) ℝ,
      ∀ (I : RationalTwoWayInput) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
      (hkI : I.k = k) (hlI : I.l = l), ValidData I → 0 < rationalHardZeroCount I.D →
      ∃ S : ℕ, I.GridMeshBound S ∧ ∀ visitTime : ℕ,
        visitTime ≤ MvPolynomial.eval ![S, I.binaryEncoding.length] visit →
        (outputTime solver I (visitFor solver implementation I hkI hlI) S
          (I.gridFoldOperandHeight solver S) visitTime : ℝ) ≤
          MvPolynomial.eval ![(I.tolerance : ℝ)⁻¹, (I.pmin : ℝ)⁻¹, (I.Dmax : ℝ) / (I.dmin : ℝ),
            RateReplyMeshClock.remainingTargetRatio I, (I.binaryEncoding.length : ℝ)] p := by
  obtain ⟨scale, bound⟩ := RateReplyMeshClock.zeroFaceScale hk hl hd
  refine ⟨substituteMesh (wholeClock solver k l implementation (MvPolynomial.X 0) (MvPolynomial.X 1) visit)
    scale, ?_⟩
  intro I _ _ hkI hlI data hJ
  obtain ⟨S, grid, hScale⟩ := bound I hkI hlI data.targets data.tolerance data.tolerance_le hJ
  refine ⟨S, grid, fun visitTime hVisit => ?_⟩
  let x : Fin 5 → ℝ := ![(I.tolerance : ℝ)⁻¹, (I.pmin : ℝ)⁻¹, (I.Dmax : ℝ) / (I.dmin : ℝ),
    RateReplyMeshClock.remainingTargetRatio I, (I.binaryEncoding.length : ℝ)]
  have projection : x ∘ Fin.castSucc = ![(I.tolerance : ℝ)⁻¹, (I.pmin : ℝ)⁻¹,
      (I.Dmax : ℝ) / (I.dmin : ℝ), RateReplyMeshClock.remainingTargetRatio I] := by
    funext i
    fin_cases i <;> rfl
  exact deadline solver implementation visit scale I hkI hlI hk hl hd data S visitTime grid hVisit x
    (by rw [projection]; exact hScale) rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyFromSource
