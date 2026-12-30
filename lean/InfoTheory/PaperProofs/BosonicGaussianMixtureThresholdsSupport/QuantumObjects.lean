import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.IntertwiningConverse
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Density operators, von Neumann entropy, Weyl operators, Gaussian states and
the Stinespring dilations of the three phase-insensitive channels, on the actual
Hilbert spaces L²(ℝⁿ). Everything here is a definition or a proved basic fact. -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace

noncomputable section

/-! ### 1. Traces on an arbitrary complex Hilbert space -/

section Hilbert

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Index set of a fixed Hilbert basis of `H`. -/
def stdIndex (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Set H := (exists_hilbertBasis ℂ H).choose

/-- A fixed Hilbert basis of `H`. All traces below are independent of this choice. -/
def stdBasis (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    HilbertBasis (stdIndex H) ℂ H := (exists_hilbertBasis ℂ H).choose_spec.choose

/-- Trace of a positive operator, `∑ᵢ ⟨bᵢ, A bᵢ⟩ ∈ [0, ∞]`. -/
def posTrace (A : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (⟪stdBasis H i, A (stdBasis H i)⟫_ℂ).re

/-- Complex trace `∑ᵢ ⟨bᵢ, A bᵢ⟩`; used only for trace-class `A = ρ ∘ X`. -/
def opTrace (A : H →L[ℂ] H) : ℂ := ∑' i, ⟪stdBasis H i, A (stdBasis H i)⟫_ℂ

omit [CompleteSpace H] in
/-- Parseval in `[0, ∞]`. -/
theorem parseval_ennreal {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    ∑' i, ENNReal.ofReal (‖⟪b i, x⟫_ℂ‖ ^ 2) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  have h2 : HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have h3 := Complex.hasSum_re h
    convert h3 using 1
    · ext i
      rw [← inner_conj_symm x (b i), ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    · rw [inner_self_eq_norm_sq_to_K]
      norm_cast
  rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h2.summable]

/-- The Hilbert-Schmidt sum is the same for every pair of bases, up to adjoints. -/
theorem hilbertSchmidt_swap {ι κ : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ K)
    (T : H →L[ℂ] K) :
    ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2) =
      ∑' j, ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (c j)‖ ^ 2) := by
  calc ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2)
      = ∑' i, ∑' j, ENNReal.ofReal (‖⟪c j, T (b i)⟫_ℂ‖ ^ 2) := by
        simp_rw [parseval_ennreal c]
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖⟪c j, T (b i)⟫_ℂ‖ ^ 2) := tsum_comm
    _ = ∑' j, ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (c j)‖ ^ 2) := by
        refine tsum_congr fun j => ?_
        rw [← parseval_ennreal b]
        refine tsum_congr fun i => ?_
        rw [← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]

/-- The trace of a positive operator does not depend on the basis. -/
theorem posTrace_eq_of_basis {ι : Type*} (b : HilbertBasis ι ℂ H) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    ∑' i, ENNReal.ofReal (⟪b i, A (b i)⟫_ℂ).re = posTrace A := by
  have hsa : ContinuousLinearMap.adjoint (CFC.sqrt A) = CFC.sqrt A :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).adjoint_eq
  have hs : ∀ x : H, (⟪x, A x⟫_ℂ).re = ‖CFC.sqrt A x‖ ^ 2 := by
    intro x
    have hsq : A x = CFC.sqrt A (CFC.sqrt A x) := by
      conv_lhs => rw [← CFC.sqrt_mul_sqrt_self A hA]
      rfl
    rw [hsq, ← ContinuousLinearMap.adjoint_inner_left, hsa, inner_self_eq_norm_sq_to_K]
    norm_cast
  unfold posTrace
  simp_rw [hs]
  rw [hilbertSchmidt_swap b (stdBasis H), hsa]

/-- A density operator: bounded, positive, trace one. -/
structure DensityOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The underlying operator. -/
  op : H →L[ℂ] H
  nonneg : 0 ≤ op
  trace_one : posTrace op = 1

/-- Von Neumann entropy in bits, `Tr f(A) / ln 2` with `f(x) = -x ln x`, in `[0, ∞]`. -/
def entropyE (A : H →L[ℂ] H) : ℝ≥0∞ :=
  posTrace (cfc Real.negMulLog A) / ENNReal.ofReal (Real.log 2)

/-- `Tr(ρˢ σ¹⁻ˢ)`, written as the trace of the positive operator `ρ^{s/2} σ^{1-s} ρ^{s/2}`. -/
def powerOverlap (s : ℝ) (ρ σ : DensityOp H) : ℝ≥0∞ :=
  posTrace (ρ.op ^ (s / 2) * σ.op ^ (1 - s) * ρ.op ^ (s / 2))

/-- Expectation `Tr(ρ X)` of a bounded operator. -/
def expect (ρ : DensityOp H) (X : H →L[ℂ] H) : ℂ := opTrace (ρ.op * X)

/-- The orthogonal projection onto a unit vector is a projection. -/
theorem rankOne_isStarProjection {ψ : H} (hψ : ‖ψ‖ = 1) :
    IsStarProjection (InnerProductSpace.rankOne ℂ ψ ψ) :=
  InnerProductSpace.isStarProjection_rankOne_self hψ

theorem posTrace_rankOne {ψ : H} (hψ : ‖ψ‖ = 1) :
    posTrace (InnerProductSpace.rankOne ℂ ψ ψ) = 1 := by
  have h := parseval_ennreal (stdBasis H) ψ
  rw [hψ, one_pow, ENNReal.ofReal_one] at h
  rw [← h]
  refine tsum_congr fun i => ?_
  congr 1
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm ψ,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The pure state `|ψ⟩⟨ψ|` of a unit vector. -/
def pureState (ψ : H) (hψ : ‖ψ‖ = 1) : DensityOp H where
  op := InnerProductSpace.rankOne ℂ ψ ψ
  nonneg := (rankOne_isStarProjection hψ).nonneg
  trace_one := posTrace_rankOne hψ

/-- Pure states have entropy zero, so the entropy functional is the usual one there. -/
theorem entropyE_pureState (ψ : H) (hψ : ‖ψ‖ = 1) : entropyE (pureState ψ hψ).op = 0 := by
  have hp := rankOne_isStarProjection hψ
  have hspec := (isIdempotentElem_iff_spectrum_subset ℝ _ hp.isSelfAdjoint).mp hp.isIdempotentElem
  have h0 : cfc Real.negMulLog (pureState ψ hψ).op = 0 := by
    rw [cfc_congr (g := fun _ => (0 : ℝ)) (fun x hx => ?_)]
    · simp
    · rcases hspec hx with h | h
      · simp [h]
      · rw [Set.mem_singleton_iff] at h; simp [h]
  unfold entropyE
  rw [h0]
  simp [posTrace]

/-- A finite measurement (POVM) with outcomes `Fin r`. -/
structure Povm (r : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The effects. -/
  effect : Fin r → H →L[ℂ] H
  nonneg : ∀ i, 0 ≤ effect i
  sum_one : ∑ i, effect i = 1

/-- Strictly positive prior probabilities on `Fin r`. -/
structure Prior (r : ℕ) where
  /-- The weights. -/
  w : Fin r → ℝ
  pos : ∀ i, 0 < w i
  sum_one : ∑ i, w i = 1

/-- The average operator `∑ᵢ pᵢ ρᵢ`. -/
def avgOp {r : ℕ} (p : Prior r) (ρ : Fin r → H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ i, (p.w i : ℂ) • ρ i

/-- Optimal guessing probability of the label from the system. -/
def guessProb {r : ℕ} (p : Prior r) (ρ : Fin r → DensityOp H) : ℝ :=
  ⨆ M : Povm r H, ∑ i, p.w i * (expect (ρ i) (M.effect i)).re

/-- `H(X|Y) = H(X) + ∑ᵢ pᵢ S(ρᵢ) - S(∑ᵢ pᵢ ρᵢ)` in bits. Meaningful when all the entropies are
finite; every statement below carries or proves that finiteness. -/
def condEntropy {r : ℕ} (p : Prior r) (ρ : Fin r → H →L[ℂ] H) : ℝ :=
  -(∑ i, p.w i * Real.logb 2 (p.w i)) + ∑ i, p.w i * (entropyE (ρ i)).toReal
    - (entropyE (avgOp p ρ)).toReal

end Hilbert

/-! ### 2. L² spaces, product vectors and slices -/

section LTwo

variable {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
  [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]

theorem memLp_prod {f : X → ℂ} {g : Y → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    MemLp (fun z : X × Y => f z.1 * g z.2) 2 (volume : Measure (X × Y)) := by
  have hm : AEStronglyMeasurable (fun z : X × Y => f z.1 * g z.2)
      ((volume : Measure X).prod (volume : Measure Y)) := hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have h := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).mul_prod
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  simpa [mul_pow] using h

/-- The product vector `f ⊗ g`, i.e. `(x, y) ↦ f x * g y`. -/
def tensorVec (f : Lp ℂ 2 (volume : Measure X)) (g : Lp ℂ 2 (volume : Measure Y)) :
    Lp ℂ 2 (volume : Measure (X × Y)) :=
  (memLp_prod (Lp.memLp f) (Lp.memLp g)).toLp _

theorem norm_sq_eq_integral_norm (f : Lp ℂ 2 (volume : Measure X)) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h : (⟪f, f⟫_ℂ) = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [inner_self_eq_norm_sq_to_K]
    norm_cast
  apply Complex.ofReal_injective
  rw [← h, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem norm_tensorVec (f : Lp ℂ 2 (volume : Measure X)) (g : Lp ℂ 2 (volume : Measure Y)) :
    ‖tensorVec f g‖ = ‖f‖ * ‖g‖ := by
  have h : ‖tensorVec f g‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
    rw [norm_sq_eq_integral_norm, mul_pow, norm_sq_eq_integral_norm f, norm_sq_eq_integral_norm g,
      ← integral_prod_mul]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_prod (Lp.memLp f) (Lp.memLp g)).coeFn_toLp] with z hz
    rw [tensorVec, hz, norm_mul, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h

/-- `f ↦ f ⊗ g` as a bounded operator. -/
def tensorRight (g : Lp ℂ 2 (volume : Measure Y)) :
    Lp ℂ 2 (volume : Measure X) →L[ℂ] Lp ℂ 2 (volume : Measure (X × Y)) :=
  LinearMap.mkContinuous
    { toFun := fun f => tensorVec f g
      map_add' := fun f₁ f₂ => by
        refine Lp.ext ?_
        filter_upwards [(memLp_prod (Lp.memLp (f₁ + f₂)) (Lp.memLp g)).coeFn_toLp,
          (memLp_prod (Lp.memLp f₁) (Lp.memLp g)).coeFn_toLp,
          (memLp_prod (Lp.memLp f₂) (Lp.memLp g)).coeFn_toLp,
          Lp.coeFn_add (tensorVec f₁ g) (tensorVec f₂ g),
          Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f₁ f₂)] with z h h1 h2 h3 h4
        rw [h3, Pi.add_apply]
        simp only [tensorVec] at h h1 h2 ⊢
        rw [h, h1, h2, h4, Pi.add_apply, add_mul]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(memLp_prod (Lp.memLp (c • f)) (Lp.memLp g)).coeFn_toLp,
          (memLp_prod (Lp.memLp f) (Lp.memLp g)).coeFn_toLp,
          Lp.coeFn_smul c (tensorVec f g),
          Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c f)] with z h h1 h3 h4
        rw [RingHom.id_apply, h3, Pi.smul_apply]
        simp only [tensorVec] at h h1 ⊢
        rw [h, h1, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc] }
    ‖g‖ (fun f => by simp [norm_tensorVec, mul_comm])

/-- `g ↦ f ⊗ g` as a bounded operator. -/
def tensorLeft (f : Lp ℂ 2 (volume : Measure X)) :
    Lp ℂ 2 (volume : Measure Y) →L[ℂ] Lp ℂ 2 (volume : Measure (X × Y)) :=
  LinearMap.mkContinuous
    { toFun := fun g => tensorVec f g
      map_add' := fun g₁ g₂ => by
        refine Lp.ext ?_
        filter_upwards [(memLp_prod (Lp.memLp f) (Lp.memLp (g₁ + g₂))).coeFn_toLp,
          (memLp_prod (Lp.memLp f) (Lp.memLp g₁)).coeFn_toLp,
          (memLp_prod (Lp.memLp f) (Lp.memLp g₂)).coeFn_toLp,
          Lp.coeFn_add (tensorVec f g₁) (tensorVec f g₂),
          Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add g₁ g₂)] with z h h1 h2 h3 h4
        rw [h3, Pi.add_apply]
        simp only [tensorVec] at h h1 h2 ⊢
        rw [h, h1, h2, h4, Pi.add_apply, mul_add]
      map_smul' := fun c g => by
        refine Lp.ext ?_
        filter_upwards [(memLp_prod (Lp.memLp f) (Lp.memLp (c • g))).coeFn_toLp,
          (memLp_prod (Lp.memLp f) (Lp.memLp g)).coeFn_toLp,
          Lp.coeFn_smul c (tensorVec f g),
          Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c g)] with z h h1 h3 h4
        rw [RingHom.id_apply, h3, Pi.smul_apply]
        simp only [tensorVec] at h h1 ⊢
        rw [h, h1, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    ‖f‖ (fun g => by simp [norm_tensorVec])

/-- Partial trace over the second factor: `∑ⱼ (1 ⊗ ⟨eⱼ|) R (1 ⊗ |eⱼ⟩)`. -/
def traceOutRight (R : Lp ℂ 2 (volume : Measure (X × Y)) →L[ℂ] Lp ℂ 2 (volume : Measure (X × Y))) :
    Lp ℂ 2 (volume : Measure X) →L[ℂ] Lp ℂ 2 (volume : Measure X) :=
  ∑' j, (ContinuousLinearMap.adjoint (tensorRight (stdBasis (Lp ℂ 2 (volume : Measure Y)) j))) ∘L R ∘L
    (tensorRight (stdBasis (Lp ℂ 2 (volume : Measure Y)) j))

/-- Partial trace over the first factor. -/
def traceOutLeft (R : Lp ℂ 2 (volume : Measure (X × Y)) →L[ℂ] Lp ℂ 2 (volume : Measure (X × Y))) :
    Lp ℂ 2 (volume : Measure Y) →L[ℂ] Lp ℂ 2 (volume : Measure Y) :=
  ∑' j, (ContinuousLinearMap.adjoint (tensorLeft (stdBasis (Lp ℂ 2 (volume : Measure X)) j))) ∘L R ∘L
    (tensorLeft (stdBasis (Lp ℂ 2 (volume : Measure X)) j))

/-- Multiplication by a measurable function of modulus one. -/
def phaseMul (φ : X → ℂ) (hφ : Measurable φ) (h1 : ∀ x, ‖φ x‖ = 1) :
    Lp ℂ 2 (volume : Measure X) →L[ℂ] Lp ℂ 2 (volume : Measure X) :=
  have hmem : ∀ f : Lp ℂ 2 (volume : Measure X), MemLp (fun x => φ x * f x) 2 volume := fun f =>
    (Lp.memLp f).congr_norm (hφ.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by simp [h1])
  LinearMap.mkContinuous
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        change φ x * (f + g : Lp ℂ 2 (volume : Measure X)) x = φ x * f x + φ x * g x
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        change φ x * (c • f : Lp ℂ 2 (volume : Measure X)) x = c • (φ x * f x)
        rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    1 (fun f => by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(hmem f).coeFn_toLp] with x hx
      change ‖((hmem f).toLp _) x‖ ≤ _
      rw [hx, norm_mul, h1, one_mul])

end LTwo

/-! ### 3. Bosonic modes: Weyl operators and Gaussian states

Units: vacuum variance one, so `[q, p] = 2i`, `q` is multiplication by `x` and `p = -2i d/dx`. -/

section Modes

variable (n : Type*) [Fintype n]

/-- The Hilbert space `L²(ℝⁿ)` of the modes labelled by `n`. -/
abbrev ModeSpace : Type _ := Lp ℂ 2 (volume : Measure (n → ℝ))

variable {n}

/-- The Weyl operator `exp(i(u·q + v·p))` for `ξ = (u, v)`:
`(W f)(x) = exp(i(u·v + u·x)) f(x + 2v)`. -/
def weyl (ξ : n ⊕ n → ℝ) : ModeSpace n →L[ℂ] ModeSpace n :=
  let u : n → ℝ := fun i => ξ (Sum.inl i)
  let v : n → ℝ := fun i => ξ (Sum.inr i)
  (phaseMul (fun x : n → ℝ => Complex.exp (((u ⬝ᵥ v + u ⬝ᵥ x : ℝ) : ℂ) * Complex.I))
      (by unfold dotProduct; fun_prop) (fun x => Complex.norm_exp_ofReal_mul_I _)) ∘L
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x : n → ℝ => x + (2 : ℝ) • v)
      (measurePreserving_add_right volume _)).toContinuousLinearMap

/-- `ρ` is the Gaussian state with mean `μ` and covariance `V`: its characteristic function is
`Tr[ρ exp(i ξ·r)] = exp(i ξ·μ - ξᵀVξ/2)`. Coordinates are ordered `(q, p)`. -/
def IsGaussian (ρ : DensityOp (ModeSpace n)) (μ : n ⊕ n → ℝ) (V : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    Prop :=
  ∀ ξ : n ⊕ n → ℝ, expect ρ (weyl ξ) =
    Complex.exp (((ξ ⬝ᵥ μ : ℝ) : ℂ) * Complex.I - (((ξ ⬝ᵥ (V *ᵥ ξ)) / 2 : ℝ) : ℂ))

/-- Symplectic matrices, `S Ω Sᵀ = Ω`. -/
def IsSymplectic [DecidableEq n] (S : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Prop :=
  S * sympForm n * Sᵀ = sympForm n

end Modes

/-! ### 4. The three channels, by their Stinespring dilations -/

/-- The three phase-insensitive channel families of the paper with their parameters. -/
inductive Channel where
  /-- Thermal attenuator, transmissivity `η`, bath variance `ν = 2N_B + 1`. -/
  | attenuator (η ν : ℝ)
  /-- Thermal amplifier, gain `G`, bath variance `ν = 2N_B + 1`. -/
  | amplifier (G ν : ℝ)
  /-- Additive Gaussian noise, standard deviation `σ`. -/
  | additive (σ : ℝ)

namespace Channel

/-- Strictly noisy parameter ranges. -/
def Valid : Channel → Prop
  | attenuator η ν => 0 < η ∧ η < 1 ∧ 1 < ν
  | amplifier G ν => 1 < G ∧ 1 < ν
  | additive σ => 0 < σ

/-- Position block of the dilation on the modes (input, first bath, second bath). -/
def dilQ : Channel → Matrix (Fin 3) (Fin 3) ℝ
  | attenuator η _ => !![√η, √(1 - η), 0; -√(1 - η), √η, 0; 0, 0, 1]
  | amplifier G _ => !![√G, √(G - 1), 0; √(G - 1), √G, 0; 0, 0, 1]
  | additive σ => addNoiseMq σ

/-- Local variance of the two-mode squeezed vacuum bath (`1` is the vacuum). -/
def bathVar : Channel → ℝ
  | attenuator _ ν => ν
  | amplifier _ ν => ν
  | additive _ => 1

/-- Gain `α` of the covariance action `V ↦ αV + β`. -/
def gain : Channel → ℝ
  | attenuator η _ => η
  | amplifier G _ => G
  | additive _ => 1

/-- Noise `β` of the covariance action `V ↦ αV + β`. -/
def noise : Channel → ℝ
  | attenuator η ν => (1 - η) * ν
  | amplifier G ν => (G - 1) * ν
  | additive σ => 2 * σ ^ 2

/-- The threshold regime (i)-(iii) of the converse. -/
def AboveThreshold : Channel → Prop
  | attenuator η ν => η ≤ attenuatorThreshold ν
  | amplifier G ν => amplifierThreshold (G - 1) ≤ (G - 1) * (ν - 1) / 2
  | additive σ => 3 / 8 ≤ σ ^ 2

/-- The strict threshold regime. -/
def StrictlyAboveThreshold : Channel → Prop
  | attenuator η ν => η < attenuatorThreshold ν
  | amplifier G ν => amplifierThreshold (G - 1) < (G - 1) * (ν - 1) / 2
  | additive σ => 3 / 8 < σ ^ 2

/-- The dilation matrix has determinant one in every case. -/
theorem dilQ_det (T : Channel) (hT : T.Valid) : T.dilQ.det = 1 := by
  cases T with
  | attenuator η ν =>
    obtain ⟨h0, h1, -⟩ := hT
    simp only [dilQ, det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
    nlinarith [Real.mul_self_sqrt h0.le, Real.mul_self_sqrt (sub_nonneg.mpr h1.le)]
  | amplifier G ν =>
    obtain ⟨h1, -⟩ := hT
    simp only [dilQ, det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
    nlinarith [Real.mul_self_sqrt (show 0 ≤ G by linarith), Real.mul_self_sqrt (sub_nonneg.mpr h1.le)]
  | additive σ => exact addNoise_Mq_det σ

end Channel

section Dilation

variable (m : Type*) [Fintype m]

/-- Position coordinates of the input modes together with the two bath modes per input mode. -/
abbrev JointConf : Type _ := (m → ℝ) × (m ⊕ m → ℝ)

/-- A 3 by 3 matrix acting on (input, bath 1, bath 2), identically on each of the `m` modes. -/
def threeModeMap (N : Matrix (Fin 3) (Fin 3) ℝ) : JointConf m →ₗ[ℝ] JointConf m where
  toFun z := (fun i => N 0 0 * z.1 i + N 0 1 * z.2 (.inl i) + N 0 2 * z.2 (.inr i),
    Sum.elim (fun i => N 1 0 * z.1 i + N 1 1 * z.2 (.inl i) + N 1 2 * z.2 (.inr i))
      (fun i => N 2 0 * z.1 i + N 2 1 * z.2 (.inl i) + N 2 2 * z.2 (.inr i)))
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp; ring
    · rcases i with i | i <;> simp <;> ring
  map_smul' c x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp; ring
    · rcases i with i | i <;> simp <;> ring

/-- The bath wavefunction: a product over `i` of two-mode squeezed vacua of local variance `ν`,
`(2π)^{-1/2} exp(-(νx² - 2√(ν²-1) x y + νy²)/4)`. -/
def bathWave (ν : ℝ) (e : m ⊕ m → ℝ) : ℂ :=
  ∏ i, ((√(2 * Real.pi))⁻¹ * Real.exp (-(ν * e (.inl i) ^ 2
    - 2 * √(ν ^ 2 - 1) * e (.inl i) * e (.inr i) + ν * e (.inr i) ^ 2) / 4) : ℝ)

/-- `threeModeMap` in coordinates `Fin 3 × m`. -/
def jointEquiv : JointConf m ≃ₗ[ℝ] (Fin 3 × m → ℝ) where
  toFun z p := ![z.1 p.2, z.2 (.inl p.2), z.2 (.inr p.2)] p.1
  invFun f := (fun i => f (0, i), Sum.elim (fun i => f (1, i)) (fun i => f (2, i)))
  map_add' x y := by ext ⟨k, i⟩; fin_cases k <;> rfl
  map_smul' c x := by ext ⟨k, i⟩; fin_cases k <;> rfl
  left_inv z := Prod.ext rfl (funext fun i => by rcases i with i | i <;> rfl)
  right_inv f := by ext ⟨k, i⟩; fin_cases k <;> rfl

theorem threeModeMap_det [DecidableEq m] (N : Matrix (Fin 3) (Fin 3) ℝ) :
    LinearMap.det (threeModeMap m N) = N.det ^ Fintype.card m := by
  have h : threeModeMap m N = (jointEquiv m).symm.toLinearMap ∘ₗ
      (Matrix.toLin' (Matrix.kronecker N (1 : Matrix m m ℝ))) ∘ₗ
        (jointEquiv m).symm.symm.toLinearMap := by
    refine LinearMap.ext fun z => (jointEquiv m).injective ?_
    ext ⟨k, i⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_symm, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Fin.sum_univ_three]
    fin_cases k <;> simp [jointEquiv, threeModeMap]
  rw [h, LinearMap.det_conj, LinearMap.det_toLin']
  change (Matrix.kroneckerMap (· * ·) N (1 : Matrix m m ℝ)).det = _
  rw [Matrix.det_kronecker]
  simp

theorem threeModeMap_measurePreserving (N : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.det = 1) :
    MeasurePreserving (threeModeMap m N) volume volume := by
  classical
  haveI : (volume : Measure (JointConf m)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hd : LinearMap.det (threeModeMap m N) = 1 := by rw [threeModeMap_det, hN, one_pow]
  refine ⟨(threeModeMap m N).toContinuousLinearMap.continuous.measurable, ?_⟩
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (JointConf m))
    (f := threeModeMap m N) (by rw [hd]; exact one_ne_zero)
  rw [hd] at h
  simpa using h

/-- The two-mode density `(2π)⁻¹ exp(-(νx² - 2√(ν²-1) x y + νy²)/2)`. -/
def pairDensity (ν : ℝ) (z : ℝ × ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-(ν * z.1 ^ 2 - 2 * √(ν ^ 2 - 1) * z.1 * z.2 + ν * z.2 ^ 2) / 2)

theorem pairDensity_integral {ν : ℝ} (hν : 1 ≤ ν) :
    Integrable (pairDensity ν) ∧ ∫ z, pairDensity ν z = 1 := by
  have hν0 : 0 < ν := by linarith
  set c := √(ν ^ 2 - 1) / ν with hc
  have hsq : √(ν ^ 2 - 1) ^ 2 = ν ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hshear : MeasurePreserving (fun z : ℝ × ℝ => (z.1, z.2 - c * z.1))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun x y => y - c * x) (by fun_prop)
      (Filter.Eventually.of_forall fun x => (measurePreserving_sub_right volume (c * x)).map_eq)
  let F : ℝ × ℝ → ℝ := fun z =>
    ((2 * Real.pi)⁻¹ * Real.exp (-(1 / (2 * ν)) * z.1 ^ 2)) * Real.exp (-(ν / 2) * z.2 ^ 2)
  have hF : pairDensity ν = F ∘ fun z : ℝ × ℝ => (z.1, z.2 - c * z.1) := by
    funext z
    simp only [pairDensity, F, Function.comp_apply]
    rw [mul_assoc (2 * Real.pi)⁻¹ (Real.exp _) (Real.exp _), ← Real.exp_add]
    congr 2
    rw [hc]
    field_simp
    linear_combination (z.1 ^ 2) * hsq
  have hFi : Integrable F ((volume : Measure ℝ).prod volume) :=
    ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).mul_prod
      (integrable_exp_neg_mul_sq (by positivity))
  refine ⟨?_, ?_⟩
  · rw [hF, Measure.volume_eq_prod]
    exact hshear.integrable_comp_of_integrable hFi
  · rw [hF, Measure.volume_eq_prod]
    have h1 : ∫ z, (F ∘ fun z : ℝ × ℝ => (z.1, z.2 - c * z.1)) z
        ∂((volume : Measure ℝ).prod volume) = ∫ z, F z ∂((volume : Measure ℝ).prod volume) := by
      have := integral_map (μ := (volume : Measure ℝ).prod volume) hshear.measurable.aemeasurable
        (f := F) (by rw [hshear.map_eq]; exact hFi.aestronglyMeasurable)
      rw [hshear.map_eq] at this
      exact this.symm
    rw [h1, integral_prod_mul (f := fun x : ℝ => (2 * Real.pi)⁻¹ * Real.exp (-(1 / (2 * ν)) * x ^ 2))
      (g := fun y : ℝ => Real.exp (-(ν / 2) * y ^ 2)), integral_const_mul, integral_gaussian, integral_gaussian,
      mul_assoc, ← Real.sqrt_mul (by positivity)]
    have : Real.pi / (1 / (2 * ν)) * (Real.pi / (ν / 2)) = (2 * Real.pi) ^ 2 := by
      field_simp
    rw [this, Real.sqrt_sq (by positivity), inv_mul_cancel₀ (by positivity)]

theorem bathWave_measurable (ν : ℝ) : Measurable (bathWave m ν) := by
  unfold bathWave; fun_prop

theorem bathWave_norm_sq (ν : ℝ) (e : m ⊕ m → ℝ) :
    ‖bathWave m ν e‖ ^ 2 = ∏ i, pairDensity ν (e (.inl i), e (.inr i)) := by
  unfold bathWave
  rw [norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    ← Real.exp_nat_mul]
  unfold pairDensity
  congr 2
  push_cast
  ring

/-- Splitting `(m ⊕ m → ℝ)` into `m` pairs preserves Lebesgue measure. -/
theorem pairSplit_measurePreserving :
    MeasurePreserving (fun (e : m ⊕ m → ℝ) (i : m) => (e (.inl i), e (.inr i))) volume volume := by
  have h1 := volume_measurePreserving_sumPiEquivProdPi (fun _ : m ⊕ m => ℝ)
  have h2 := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ m).symm
  exact h2.comp h1

theorem bathWave_normalized {ν : ℝ} (hν : 1 ≤ ν) :
    Integrable (fun e => ‖bathWave m ν e‖ ^ 2) ∧ ∫ e, ‖bathWave m ν e‖ ^ 2 = 1 := by
  have hI := (pairDensity_integral hν).1
  have hP : Integrable (fun y : m → ℝ × ℝ => ∏ i, pairDensity ν (y i)) :=
    Integrable.fintype_prod (f := fun _ : m => pairDensity ν) (fun _ => hI)
  have hc : (fun e => ‖bathWave m ν e‖ ^ 2) = (fun y : m → ℝ × ℝ => ∏ i, pairDensity ν (y i)) ∘
      (fun (e : m ⊕ m → ℝ) (i : m) => (e (.inl i), e (.inr i))) :=
    funext fun e => bathWave_norm_sq m ν e
  have hs := pairSplit_measurePreserving m
  refine ⟨by rw [hc]; exact hs.integrable_comp_of_integrable hP, ?_⟩
  have h := integral_map (μ := (volume : Measure (m ⊕ m → ℝ))) hs.measurable.aemeasurable
    (f := fun y : m → ℝ × ℝ => ∏ i, pairDensity ν (y i))
    (by rw [hs.map_eq]; exact hP.aestronglyMeasurable)
  rw [hs.map_eq] at h
  rw [hc]
  refine h.symm.trans ?_
  rw [integral_fintype_prod_volume_eq_prod (fun _ : m => pairDensity ν)]
  simp [(pairDensity_integral hν).2]

/-- The bath state vector: a unit vector of `L²`. -/
def bathVec (ν : ℝ) (hν : 1 ≤ ν) : Lp ℂ 2 (volume : Measure (m ⊕ m → ℝ)) :=
  ((memLp_two_iff_integrable_sq_norm (bathWave_measurable m ν).aestronglyMeasurable).mpr
    (bathWave_normalized m hν).1).toLp _

theorem norm_bathVec {ν : ℝ} (hν : 1 ≤ ν) : ‖bathVec m ν hν‖ = 1 := by
  have h : ‖bathVec m ν hν‖ ^ 2 = 1 := by
    rw [norm_sq_eq_integral_norm, ← (bathWave_normalized m hν).2]
    refine integral_congr_ae ?_
    filter_upwards [((memLp_two_iff_integrable_sq_norm
      (bathWave_measurable m ν).aestronglyMeasurable).mpr (bathWave_normalized m hν).1).coeFn_toLp]
      with e he
    rw [bathVec, he]
  nlinarith [norm_nonneg (bathVec m ν hν)]

/-- The Gaussian unitary of the dilation: `(U Ψ)(x) = Ψ(M⁻¹ x)` on every mode. -/
def dilationUnitary (T : Channel) (hT : T.Valid) :
    Lp ℂ 2 (volume : Measure (JointConf m)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (JointConf m)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (threeModeMap m T.dilQ⁻¹)
    (threeModeMap_measurePreserving m _ (by rw [Matrix.det_nonsing_inv, T.dilQ_det hT]; simp))

theorem Channel.one_le_bathVar (T : Channel) (hT : T.Valid) : 1 ≤ T.bathVar := by
  cases T with
  | attenuator η ν => exact hT.2.2.le
  | amplifier G ν => exact hT.2.le
  | additive σ => exact le_rfl

/-- The Stinespring isometry `ψ ↦ U (ψ ⊗ bath)` of `m` uses of the channel. -/
def stinespring (T : Channel) (hT : T.Valid) :
    ModeSpace m →L[ℂ] Lp ℂ 2 (volume : Measure (JointConf m)) :=
  (dilationUnitary m T hT).toContinuousLinearMap ∘L
    tensorRight (bathVec m T.bathVar (T.one_le_bathVar hT))

/-- The dilation is an isometry, so it defines a genuine channel and complement. -/
theorem norm_stinespring (T : Channel) (hT : T.Valid) (ψ : ModeSpace m) :
    ‖stinespring m T hT ψ‖ = ‖ψ‖ := by
  change ‖dilationUnitary m T hT (tensorVec ψ _)‖ = _
  rw [LinearIsometry.norm_map, norm_tensorVec, norm_bathVec, mul_one]

/-- Joint output `W ρ W†` on (receiver, environment). -/
def jointOut (T : Channel) (hT : T.Valid) (ρ : ModeSpace m →L[ℂ] ModeSpace m) :
    Lp ℂ 2 (volume : Measure (JointConf m)) →L[ℂ] Lp ℂ 2 (volume : Measure (JointConf m)) :=
  stinespring m T hT ∘L ρ ∘L ContinuousLinearMap.adjoint (stinespring m T hT)

/-- Receiver output of `m` channel uses. -/
def bobOut (T : Channel) (hT : T.Valid) (ρ : ModeSpace m →L[ℂ] ModeSpace m) :
    ModeSpace m →L[ℂ] ModeSpace m := traceOutRight (jointOut m T hT ρ)

/-- Output of the complementary channel. -/
def eveOut (T : Channel) (hT : T.Valid) (ρ : ModeSpace m →L[ℂ] ModeSpace m) :
    ModeSpace (m ⊕ m) →L[ℂ] ModeSpace (m ⊕ m) := traceOutLeft (jointOut m T hT ρ)

/-- Coherent information `S(B) - S(E)` in bits. Statements about it must also give that both
entropies are finite. -/
def coherentInfo (T : Channel) (hT : T.Valid) (ρ : ModeSpace m →L[ℂ] ModeSpace m) : ℝ :=
  (entropyE (bobOut m T hT ρ)).toReal - (entropyE (eveOut m T hT ρ)).toReal

end Dilation

end
end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
