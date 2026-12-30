import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.TruncatedRotation
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.MovingSpan

/-! # Lemma 4: Truncated Gaussian Rotation Identity and Circular Variation Bound (Appendix C)

Combines `TruncatedRotation.lean` (exact `c ∈ [0.198748, 0.198749]`, directional truncated
Gaussian identity, trig-polynomial zero counting, monotone arc IBP) with `MovingSpan.lean`
(Lemma 3 uniform path control on `G`) to prove:
1. `lemma4_trunc_rot_identity` (Eq. (17)):
   `c * E_Z[1_{G(Z)} ∂_t h_t(Z)] = E_{Z, Y}[(∇_z h_t(Z) · Y) 1_{G(Z)} (Y · u(Z)) 1_{|Y·u(Z)| ≤ ‖u(Z)‖}]`.
2. `lemma4_circular_variation_bound` (Eq. (18)):
   `|E_Z[1_{G(Z)} ∂_t h_t(Z)]| ≤ (156 / (π c)) D M < 250 D M`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology Matrix
open scoped ENNReal BigOperators Classical

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

private theorem continuous_sum_cv {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-! ### Part 1: Closure properties of `IsTrigPolyDeg` -/

theorem isTrigPolyDeg_const (c : ℝ) : IsTrigPolyDeg 0 (fun _ => c) := by
  refine ⟨Polynomial.C (c : ℂ), by simp, fun θ => by simp⟩

theorem isTrigPolyDeg_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) {A : ℝ → ℝ} (hA : IsTrigPolyDeg L₁ A) :
    IsTrigPolyDeg L₂ A := by
  rcases hA with ⟨P, hdeg, hP⟩
  refine ⟨Polynomial.X ^ (L₂ - L₁) * P, ?_, fun θ => ?_⟩
  · refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X_pow]; omega
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hP θ, ← Complex.exp_nat_mul,
      ← mul_assoc, ← Complex.exp_add]
    congr 2
    have hsub : ((L₂ - L₁ : ℕ) : ℂ) + (L₁ : ℂ) = (L₂ : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel h
    linear_combination hsub * (θ * Complex.I)

theorem isTrigPolyDeg_cos : IsTrigPolyDeg 1 Real.cos := by
  refine ⟨Polynomial.C (1 / 2 : ℂ) + Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2, ?_, fun θ => ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Nat.cast_one, one_mul]
    rw [Complex.ofReal_cos, Complex.cos, mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 2 * ((θ : ℂ) * Complex.I) := by ring
    have h2 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [h1, h2, Complex.exp_zero, ← Complex.exp_nat_mul]
    push_cast; ring

theorem isTrigPolyDeg_sin : IsTrigPolyDeg 1 Real.sin := by
  refine ⟨Polynomial.C (Complex.I / 2) - Polynomial.C (Complex.I / 2) * Polynomial.X ^ 2, ?_, fun θ => ?_⟩
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp
  · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Nat.cast_one, one_mul]
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    have h2 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp ((2 : ℕ) * ((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : Complex.exp ((θ : ℂ) * Complex.I) ^ 2 = Complex.exp ((2 : ℕ) * ((θ : ℂ) * Complex.I)) := by
      rw [sq, h2]
    rw [h3]
    have h4 : Complex.exp ((θ : ℂ) * Complex.I) * ((Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I / 2) =
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) -
          Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I / 2 := by ring
    rw [h4, h1, h2]; ring

theorem isTrigPolyDeg_add {L : ℕ} {A B : ℝ → ℝ} (hA : IsTrigPolyDeg L A) (hB : IsTrigPolyDeg L B) :
    IsTrigPolyDeg L (fun θ => A θ + B θ) := by
  rcases hA with ⟨PA, hdA, hPA⟩
  rcases hB with ⟨PB, hdB, hPB⟩
  refine ⟨PA + PB, (Polynomial.natDegree_add_le _ _).trans (max_le hdA hdB), fun θ => ?_⟩
  simp only [Polynomial.eval_add, hPA θ, hPB θ, Complex.ofReal_add, mul_add]

theorem isTrigPolyDeg_sub {L : ℕ} {A B : ℝ → ℝ} (hA : IsTrigPolyDeg L A) (hB : IsTrigPolyDeg L B) :
    IsTrigPolyDeg L (fun θ => A θ - B θ) := by
  rcases hA with ⟨PA, hdA, hPA⟩
  rcases hB with ⟨PB, hdB, hPB⟩
  refine ⟨PA - PB, (Polynomial.natDegree_sub_le _ _).trans (max_le hdA hdB), fun θ => ?_⟩
  simp only [Polynomial.eval_sub, hPA θ, hPB θ, Complex.ofReal_sub, mul_sub]

theorem isTrigPolyDeg_smul {L : ℕ} (c : ℝ) {A : ℝ → ℝ} (hA : IsTrigPolyDeg L A) :
    IsTrigPolyDeg L (fun θ => c * A θ) := by
  rcases hA with ⟨PA, hdA, hPA⟩
  refine ⟨Polynomial.C (c : ℂ) * PA, (Polynomial.natDegree_mul_le).trans (by simp [hdA]), fun θ => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hPA θ, Complex.ofReal_mul]
  ring

theorem isTrigPolyDeg_mul {L₁ L₂ : ℕ} {A B : ℝ → ℝ}
    (hA : IsTrigPolyDeg L₁ A) (hB : IsTrigPolyDeg L₂ B) :
    IsTrigPolyDeg (L₁ + L₂) (fun θ => A θ * B θ) := by
  rcases hA with ⟨PA, hdA, hPA⟩
  rcases hB with ⟨PB, hdB, hPB⟩
  refine ⟨PA * PB, (Polynomial.natDegree_mul_le).trans (by omega), fun θ => ?_⟩
  simp only [Polynomial.eval_mul, hPA θ, hPB θ, Complex.ofReal_mul, Nat.cast_add]
  rw [add_mul, Complex.exp_add]; ring

theorem isTrigPolyDeg_sum {ι : Type*} {L : ℕ} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsTrigPolyDeg L (f i)) :
    IsTrigPolyDeg L (fun θ => ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isTrigPolyDeg_mono (Nat.zero_le L) (isTrigPolyDeg_const 0)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact isTrigPolyDeg_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem isTrigPolyDeg_pow {L : ℕ} {A : ℝ → ℝ} (hA : IsTrigPolyDeg L A) :
    ∀ k : ℕ, IsTrigPolyDeg (k * L) (fun θ => (A θ) ^ k)
  | 0 => by simpa using isTrigPolyDeg_const 1
  | k + 1 => by
    have h := isTrigPolyDeg_mul (isTrigPolyDeg_pow hA k) hA
    simpa [Nat.succ_mul, pow_succ] using h

theorem isTrigPolyDeg_hasDerivAt {L : ℕ} {A : ℝ → ℝ} (hA : IsTrigPolyDeg L A) :
    Differentiable ℝ A ∧ IsTrigPolyDeg L (deriv A) := by
  rcases hA with ⟨P, hdeg, hP⟩
  -- `A θ = Complex.re (exp (-L θ I) * P.eval (exp (θ I)))`
  let fC : ℝ → ℂ := fun θ => Complex.exp (-(L : ℂ) * (θ * Complex.I)) * P.eval (Complex.exp (θ * Complex.I))
  have hfC_eq : ∀ θ : ℝ, fC θ = (A θ : ℂ) := fun θ => by
    simp only [fC, hP θ]
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : -(L : ℂ) * ((θ : ℂ) * Complex.I) + (L : ℂ) * ((θ : ℂ) * Complex.I) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  let Q : Polynomial ℂ := Polynomial.C Complex.I * Polynomial.X * Polynomial.derivative P -
    Polynomial.C ((L : ℂ) * Complex.I) * P
  have hQ_deg : Q.natDegree ≤ 2 * L := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · by_cases hP0 : P.natDegree = 0
      · have hd0 : Polynomial.derivative P = 0 := Polynomial.derivative_of_natDegree_zero hP0
        rw [hd0, mul_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 : (Polynomial.C Complex.I * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_mul_le).trans (by simp)
        have h2 : (Polynomial.derivative P).natDegree ≤ P.natDegree - 1 :=
          Polynomial.natDegree_derivative_le P
        omega
    · exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C, zero_add]; exact hdeg)
  have hfC_deriv : ∀ θ : ℝ, HasDerivAt fC
      (Complex.exp (-(L : ℂ) * (θ * Complex.I)) * Q.eval (Complex.exp (θ * Complex.I))) θ := by
    intro θ
    have he1 : HasDerivAt (fun t : ℝ => Complex.exp (-(L : ℂ) * ((t : ℂ) * Complex.I)))
        (Complex.exp (-(L : ℂ) * ((θ : ℂ) * Complex.I)) * (-(L : ℂ) * Complex.I)) θ := by
      have hlin : HasDerivAt (fun t : ℝ => -(L : ℂ) * ((t : ℂ) * Complex.I))
          (-(L : ℂ) * Complex.I) θ := by
        have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        simpa using (ht.mul_const Complex.I).const_mul (-(L : ℂ))
      exact hlin.cexp
    have he2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      simpa using (ht.mul_const Complex.I).cexp
    have hPe2 : HasDerivAt (fun t : ℝ => P.eval (Complex.exp ((t : ℂ) * Complex.I)))
        ((Polynomial.derivative P).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ :=
      (P.hasDerivAt _).comp θ he2
    have hmul := he1.mul hPe2
    convert hmul using 1
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hA_deriv : ∀ θ : ℝ, HasDerivAt A
      (Complex.re (Complex.exp (-(L : ℂ) * (θ * Complex.I)) * Q.eval (Complex.exp (θ * Complex.I)))) θ := by
    intro θ
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hfC_deriv θ)
    have hfun : (⇑Complex.reCLM ∘ fC) = A := by
      ext t; simp only [Function.comp_apply, Complex.reCLM_apply, hfC_eq t, Complex.ofReal_re]
    rw [hfun] at h1
    exact h1
  refine ⟨fun θ => (hA_deriv θ).differentiableAt, Q, hQ_deg, fun θ => ?_⟩
  have hd_eq : ((deriv A θ : ℝ) : ℂ) =
      Complex.exp (-(L : ℂ) * (θ * Complex.I)) * Q.eval (Complex.exp (θ * Complex.I)) := by
    have h1 : HasDerivAt (fun t : ℝ => (A t : ℂ)) ((deriv A θ : ℝ) : ℂ) θ :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hA_deriv θ).differentiableAt.hasDerivAt
    have h2 : (fun t : ℝ => (A t : ℂ)) = fC := by ext t; exact (hfC_eq t).symm
    rw [h2] at h1
    exact h1.unique (hfC_deriv θ)
  rw [hd_eq, ← mul_assoc, ← Complex.exp_add]
  have : (L : ℂ) * (θ * Complex.I) + -(L : ℂ) * (θ * Complex.I) = 0 := by ring
  rw [this, Complex.exp_zero, one_mul]

/-- Any multivariate polynomial of total degree `≤ L` evaluated along a circular orbit
`θ ↦ z cos θ + y sin θ + c` is a trigonometric polynomial of degree `≤ L`. -/
theorem isTrigPolyDeg_mvPoly_orbit {N : ℕ} (z y c : Fin N → ℝ) (p : MvPolynomial (Fin N) ℝ)
    {L : ℕ} (hdeg : p.totalDegree ≤ L) :
    IsTrigPolyDeg L (fun θ => MvPolynomial.eval (fun a => z a * Real.cos θ + y a * Real.sin θ + c a) p) := by
  have hcoord : ∀ a : Fin N,
      IsTrigPolyDeg 1 (fun θ => z a * Real.cos θ + y a * Real.sin θ + c a) := fun a =>
    isTrigPolyDeg_add
      (isTrigPolyDeg_add (isTrigPolyDeg_smul (z a) isTrigPolyDeg_cos)
        (isTrigPolyDeg_smul (y a) isTrigPolyDeg_sin))
      (isTrigPolyDeg_mono (by norm_num) (isTrigPolyDeg_const (c a)))
  rw [p.as_sum]
  simp_rw [map_sum]
  refine isTrigPolyDeg_sum _ _ fun s hs => ?_
  have hs_le : (s.sum fun _ e => e) ≤ L := (MvPolynomial.le_totalDegree hs).trans hdeg
  have hmon : (fun θ => MvPolynomial.eval (fun a => z a * Real.cos θ + y a * Real.sin θ + c a)
      (MvPolynomial.monomial s (p.coeff s))) =
      fun θ => p.coeff s *
        ∏ a ∈ s.support, (z a * Real.cos θ + y a * Real.sin θ + c a) ^ (s a) := by
    ext θ; simp [MvPolynomial.eval_monomial, Finsupp.prod]
  rw [hmon]
  refine isTrigPolyDeg_smul _ ?_
  refine isTrigPolyDeg_mono hs_le ?_
  -- Product over `a ∈ s.support` of `IsTrigPolyDeg (s a)` has degree `≤ ∑ a ∈ s.support, s a`
  have hprod : ∀ t : Finset (Fin N),
      IsTrigPolyDeg (∑ a ∈ t, s a)
        (fun θ => ∏ a ∈ t, (z a * Real.cos θ + y a * Real.sin θ + c a) ^ (s a)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using isTrigPolyDeg_const 1
    | @insert a t ha iht =>
      simp_rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have h1 : IsTrigPolyDeg (s a) (fun θ => (z a * Real.cos θ + y a * Real.sin θ + c a) ^ (s a)) := by
        simpa [mul_one] using isTrigPolyDeg_pow (hcoord a) (s a)
      exact isTrigPolyDeg_mul h1 iht
  simpa [Finsupp.sum] using hprod s.support

/-! ### Part 2: Lemma 4(1) — Truncated Gaussian Rotation Identity -/

/-- The perturbed map `F_ε : ℝ^{d+r} → ℝ^r` evaluated at `x`. -/
def fepsMap {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (x : Fin (d + (r' + 1)) → ℝ) : Fin (r' + 1) → ℝ :=
  fun i => MvPolynomial.eval x (feps ε f i)

/-- Gradient `∇_z h_t(z)` of `h_t(z) = φ(F_ε(z + t s))`. -/
def gradHt {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (φ : (Fin (r' + 1) → ℝ) → ℝ) (s : Fin (d + (r' + 1)) → ℝ) (t : ℝ)
    (z : Fin (d + (r' + 1)) → ℝ) : Fin (d + (r' + 1)) → ℝ :=
  fun a => ∑ i : Fin (r' + 1),
    fderiv ℝ φ (fepsMap ε f (z + t • s)) (Pi.single i 1) * gradFepsEval ε f (z + t • s) i a

theorem hasDerivAt_mvPoly_line {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (z s : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => MvPolynomial.eval (z + τ • s) p)
      (∑ a : Fin N, MvPolynomial.eval (z + t • s) (MvPolynomial.pderiv a p) * s a) t := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [hasDerivAt_const]
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact ih₁.add ih₂
  | mul_X p₁ b ih =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx : HasDerivAt (fun τ : ℝ => z b + τ * s b) (s b) t := by
      simpa using (hasDerivAt_id t |>.mul_const (s b)).const_add (z b)
    have hmul := ih.mul hx
    convert hmul using 1
    have hterm : ∀ a : Fin N,
        MvPolynomial.eval (z + t • s) (MvPolynomial.pderiv a (p₁ * MvPolynomial.X b)) * s a =
        (MvPolynomial.eval (z + t • s) (MvPolynomial.pderiv a p₁) * s a) * (z b + t * s b) +
        if b = a then MvPolynomial.eval (z + t • s) p₁ * s b else 0 := by
      intro a
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      by_cases hba : b = a
      · subst hba; simp [Pi.add_apply, Pi.smul_apply]; ring
      · simp [hba, Pi.add_apply, Pi.smul_apply]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [Ne.symm hab]
    · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Directional derivative along `t`: `∂_t (φ(F_ε(z + t s))) = ∇_z h_t(z) · s`. -/
theorem hasDerivAt_ht {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    {φ : (Fin (r' + 1) → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    (s : Fin (d + (r' + 1)) → ℝ) (z : Fin (d + (r' + 1)) → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => φ (fepsMap ε f (z + τ • s)))
      (∑ a : Fin (d + (r' + 1)), gradHt ε f φ s t z a * s a) t := by
  have hF : HasDerivAt (fun τ : ℝ => fepsMap ε f (z + τ • s))
      (fun i => ∑ a : Fin (d + (r' + 1)), gradFepsEval ε f (z + t • s) i a * s a) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_mvPoly_line (feps ε f i) z s t
  have hcomp := (hφ (fepsMap ε f (z + t • s))).hasFDerivAt.comp_hasDerivAt t hF
  refine hcomp.congr_deriv ?_
  -- Expand `fderiv ℝ φ y v = ∑ i, v i * fderiv ℝ φ y (Pi.single i 1)`
  set L := fderiv ℝ φ (fepsMap ε f (z + t • s))
  set v : Fin (r' + 1) → ℝ := fun i => ∑ a, gradFepsEval ε f (z + t • s) i a * s a
  have hv : v = ∑ i : Fin (r' + 1), v i • Pi.single i (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  change L v = _
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, v, Finset.sum_mul, gradHt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Because `∇_z h_t(z)` lies in `V_{z + t s} = range (P_{z + t s})`,
`∇_z h_t(z) · s = ∇_z h_t(z) · (P_{z + t s} s)`. -/
theorem gradHt_dot_eq_dot_projV {d r' : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (φ : (Fin (r' + 1) → ℝ) → ℝ) (s z : Fin (d + (r' + 1)) → ℝ) (t : ℝ) :
    ∑ a : Fin (d + (r' + 1)), gradHt ε f φ s t z a * s a =
      ∑ a : Fin (d + (r' + 1)), gradHt ε f φ s t z a * projV ε f (z + t • s) s a := by
  let N := d + (r' + 1)
  have hle : r' + 1 ≤ N := Nat.le_add_left (r' + 1) d
  obtain ⟨O, C, hO, hrep, _⟩ := exists_adapted_onb_gradFeps hε f (z + t • s)
  unfold gradHt
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ u : Fin N → ℝ,
      ∑ a : Fin N, fderiv ℝ φ (fepsMap ε f (z + t • s)) (Pi.single i 1) *
        gradFepsEval ε f (z + t • s) i a * u a =
      fderiv ℝ φ (fepsMap ε f (z + t • s)) (Pi.single i 1) *
        ∑ a : Fin N, gradFepsEval ε f (z + t • s) i a * u a := by
    intro u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [h1 s, h1 (projV ε f (z + t • s) s)]
  congr 1
  simp_rw [hrep i, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : ∀ u : Fin N → ℝ,
      ∑ a : Fin N, C i k * O a (Fin.castLE hle k) * u a =
        C i k * ∑ a : Fin N, O a (Fin.castLE hle k) * u a := by
    intro u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [h2 s, h2 (projV ε f (z + t • s) s)]
  congr 1
  simp_rw [projV_eq_adapted_proj hε f (z + t • s) hO hrep s, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k' : Fin (r' + 1),
      ∑ a : Fin N, O a (Fin.castLE hle k) *
        ((∑ b, O b (Fin.castLE hle k') * s b) * O a (Fin.castLE hle k')) =
      if k = k' then ∑ b, O b (Fin.castLE hle k) * s b else 0 := by
    intro k'
    have : ∀ a, O a (Fin.castLE hle k) *
        ((∑ b, O b (Fin.castLE hle k') * s b) * O a (Fin.castLE hle k')) =
        (∑ b, O b (Fin.castLE hle k') * s b) * (O a (Fin.castLE hle k) * O a (Fin.castLE hle k')) := by
      intro a; ring
    simp_rw [this, ← Finset.mul_sum]
    have ho := congr_fun (congr_fun hO (Fin.castLE hle k)) (Fin.castLE hle k')
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at ho
    rw [ho]
    by_cases hk : k = k'
    · subst hk; simp
    · have hne : Fin.castLE hle k ≠ Fin.castLE hle k' :=
        fun h => hk (Fin.ext (congr_arg (fun t : Fin N => t.val) h))
      simp [hk, hne]
  simp_rw [hinner]; simp; rfl

/-- **Lemma 4(1) (Truncated Gaussian rotation identity, Eq. (17)):**
For any fixed deterministic `s`, `t ∈ [0, 1]`, and `C^1` function `φ` with bounded gradient,
`c * E_Z[1_{G(Z)} ∂_t h_t(Z)] = E_{Z, Y}[(∇_z h_t(Z) · Y) 1_{G(Z)} (Y · u(Z)) 1_{|Y·u(Z)| ≤ ‖u(Z)‖}]`. -/
theorem lemma4_trunc_rot_identity {d r' D_U : ℕ} {ε M : ℝ} (hε : 0 < ε)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    {φ : (Fin (r' + 1) → ℝ) → ℝ} (hφ_diff : ContDiff ℝ 1 φ)
    {Bφ : ℝ} (hφ_grad : ∀ y i, |fderiv ℝ φ y (Pi.single i 1)| ≤ Bφ)
    (s : Fin (d + (r' + 1)) → ℝ) (t : ℝ)
    (hInt_joint : Integrable (fun p : (Fin (d + (r' + 1)) → ℝ) × (Fin (d + (r' + 1)) → ℝ) =>
      (∑ a, gradHt ε f φ s t p.1 a * p.2 a) *
      (if eventG ε f D_U M p.1 s then 1 else 0) *
      (∑ a, p.2 a * projV ε f (p.1 + t • s) s a) *
      (if |∑ a, p.2 a * projV ε f (p.1 + t • s) s a| ≤
          Real.sqrt (∑ a, (projV ε f (p.1 + t • s) s a) ^ 2) then 1 else 0))
      ((gaussVec (d + (r' + 1))).prod (gaussVec (d + (r' + 1))))) :
    truncConst * ∫ z : Fin (d + (r' + 1)) → ℝ,
        (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
          (∑ a, gradHt ε f φ s t z a * s a) ∂(gaussVec (d + (r' + 1))) =
      ∫ p : (Fin (d + (r' + 1)) → ℝ) × (Fin (d + (r' + 1)) → ℝ),
        (∑ a, gradHt ε f φ s t p.1 a * p.2 a) *
        (if eventG ε f D_U M p.1 s then 1 else 0) *
        (∑ a, p.2 a * projV ε f (p.1 + t • s) s a) *
        (if |∑ a, p.2 a * projV ε f (p.1 + t • s) s a| ≤
            Real.sqrt (∑ a, (projV ε f (p.1 + t • s) s a) ^ 2) then 1 else 0)
        ∂((gaussVec (d + (r' + 1))).prod (gaussVec (d + (r' + 1)))) := by
  rw [integral_prod _ hInt_joint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [gradHt_dot_eq_dot_projV hε f φ s z t]
  have hid := truncated_gaussian_dir_identity (gradHt ε f φ s t z) (projV ε f (z + t • s) s)
  have hcomm : ∀ y : Fin (d + (r' + 1)) → ℝ,
      ∑ a, y a * projV ε f (z + t • s) s a = ∑ a, projV ε f (z + t • s) s a * y a := by
    intro y; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  simp_rw [hcomm]
  by_cases hG : eventG ε f D_U M z s
  · simp only [hG, ↓reduceIte, one_mul, mul_one]
    have hcomm_lhs : ∑ a, projV ε f (z + t • s) s a * gradHt ε f φ s t z a =
        ∑ a, gradHt ε f φ s t z a * projV ε f (z + t • s) s a :=
      Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hcomm_lhs, ← hid]
  · simp [hG]

/-! ### Part 3: Pointwise circular integration-by-parts bound on `[0, 2π]` -/

/-- Helper: partition `[a, b]` by a finite set of breakpoints `Z` with at most `n` points in `(a, b)`,
giving `|∫_a^b g| ≤ (n + 1) * B` when every `Z`-free subarc `(u, v) ⊆ (a, b)` satisfies `|∫_u^v g| ≤ B`. -/
private theorem integral_ab_le_of_arc_bound {B : ℝ} (hB : 0 ≤ B) (Z : Finset ℝ)
    {g : ℝ → ℝ} :
    ∀ (n : ℕ) (a b : ℝ), a ≤ b →
      (Z.filter (fun x => a < x ∧ x < b)).card ≤ n →
      IntervalIntegrable g volume a b →
      (∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
        (∀ θ ∈ Set.Ioo u v, θ ∉ Z) → |∫ θ in u..v, g θ| ≤ B) →
      |∫ θ in a..b, g θ| ≤ ((n + 1 : ℕ) : ℝ) * B := by
  intro n
  induction n with
  | zero =>
    intro a b hab hcard _ harc
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp; exact hB
    · have hempty : ∀ θ ∈ Set.Ioo a b, θ ∉ Z := by
        intro θ hθ hmem
        have hpos : 0 < (Z.filter (fun x => a < x ∧ x < b)).card :=
          Finset.card_pos.mpr ⟨θ, Finset.mem_filter.mpr ⟨hmem, hθ.1, hθ.2⟩⟩
        omega
      simpa using harc a b le_rfl hlt le_rfl hempty
  | succ n ih =>
    intro a b hab hcard hg_int harc
    let S := Z.filter (fun x => a < x ∧ x < b)
    by_cases hS : S.Nonempty
    · let c := S.min' hS
      have hc_mem : c ∈ S := Finset.min'_mem S hS
      have hcZ : c ∈ Z := (Finset.mem_filter.mp hc_mem).1
      have hac : a < c := (Finset.mem_filter.mp hc_mem).2.1
      have hcb : c < b := (Finset.mem_filter.mp hc_mem).2.2
      have hleft_free : ∀ θ ∈ Set.Ioo a c, θ ∉ Z := by
        intro θ hθ hθZ
        have hθS : θ ∈ S := Finset.mem_filter.mpr ⟨hθZ, hθ.1, lt_trans hθ.2 hcb⟩
        exact not_le.mpr hθ.2 (Finset.min'_le S θ hθS)
      have hright_card : (Z.filter (fun x => c < x ∧ x < b)).card ≤ n := by
        have hsub : Z.filter (fun x => c < x ∧ x < b) ⊆ S.erase c := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxZ, hxc, hxb⟩
          exact Finset.mem_erase.mpr ⟨hxc.ne', Finset.mem_filter.mpr ⟨hxZ, lt_trans hac hxc, hxb⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hc_mem] at hle
        have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr hS
        have hScard : S.card ≤ n + 1 := hcard
        omega
      have hg_ac : IntervalIntegrable g volume a c :=
        hg_int.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hab]; exact ⟨hac.le, hcb.le⟩))
      have hg_cb : IntervalIntegrable g volume c b :=
        hg_int.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hab]; exact ⟨hac.le, hcb.le⟩))
      rw [← intervalIntegral.integral_add_adjacent_intervals hg_ac hg_cb]
      have h1 : |∫ θ in a..c, g θ| ≤ B := harc a c le_rfl hac hcb.le hleft_free
      have h2 : |∫ θ in c..b, g θ| ≤ ((n + 1 : ℕ) : ℝ) * B :=
        ih c b hcb.le hright_card hg_cb fun u v hcu huv hvb hfree =>
          harc u v (le_trans hac.le hcu) huv hvb hfree
      calc |(∫ θ in a..c, g θ) + (∫ θ in c..b, g θ)|
          ≤ |∫ θ in a..c, g θ| + |∫ θ in c..b, g θ| := abs_add_le _ _
        _ ≤ B + ((n + 1 : ℕ) : ℝ) * B := add_le_add h1 h2
        _ = ((n + 1 + 1 : ℕ) : ℝ) * B := by push_cast; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h0 : (Z.filter (fun x => a < x ∧ x < b)).card ≤ n := by simp [S, hS]
      have hle := ih a b hab h0 hg_int harc
      refine hle.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hB
      exact_mod_cast Nat.le_succ (n + 1)

/-- Sign-constancy on an open interval `(a, b)` for a continuous function with no zeros in `(a, b)`. -/
private theorem continuous_sign_const_on_Ioo {A : ℝ → ℝ} (hA : Continuous A) {a b : ℝ}
    (hno0 : ∀ θ ∈ Set.Ioo a b, A θ ≠ 0) :
    (∀ θ ∈ Set.Ioo a b, 0 < A θ) ∨ (∀ θ ∈ Set.Ioo a b, A θ < 0) := by
  by_cases hpos : ∃ θ₀ ∈ Set.Ioo a b, 0 < A θ₀
  · left
    rcases hpos with ⟨θ₀, hθ₀, hA0⟩
    intro θ hθ
    by_contra hle; push Not at hle
    have hlt : A θ < 0 := lt_of_le_of_ne hle (hno0 θ hθ)
    rcases le_total θ θ₀ with h1 | h1
    · have h0mem : (0 : ℝ) ∈ Set.Icc (A θ) (A θ₀) := ⟨hlt.le, hA0.le⟩
      have himg := intermediate_value_Icc h1 hA.continuousOn h0mem
      rcases himg with ⟨c, ⟨hc1, hc2⟩, hAc⟩
      exact hno0 c ⟨lt_of_lt_of_le hθ.1 hc1, lt_of_le_of_lt hc2 hθ₀.2⟩ hAc
    · have h0mem : (0 : ℝ) ∈ Set.Icc (A θ) (A θ₀) := ⟨hlt.le, hA0.le⟩
      have himg := intermediate_value_Icc' h1 hA.continuousOn h0mem
      rcases himg with ⟨c, ⟨hc1, hc2⟩, hAc⟩
      exact hno0 c ⟨lt_of_lt_of_le hθ₀.1 hc1, lt_of_le_of_lt hc2 hθ.2⟩ hAc
  · right
    push Not at hpos
    intro θ hθ
    exact lt_of_le_of_ne (hpos θ hθ) (hno0 θ hθ)

/-- Helper: `z_θ = cos θ • z + sin θ • y` has derivative `y_θ = -sin θ • z + cos θ • y`. -/
private theorem hasDerivAt_rotatePair_fst {N : ℕ} (z y : Fin N → ℝ) (θ : ℝ) :
    HasDerivAt (fun τ : ℝ => (rotatePair N τ (z, y)).1) (rotatePair N θ (z, y)).2 θ := by
  refine hasDerivAt_pi.mpr fun a => ?_
  have h1 : (fun τ : ℝ => (rotatePair N τ (z, y)).1 a) =
      fun τ => z a * Real.cos τ + y a * Real.sin τ := by
    ext τ; rw [rotatePair_apply]
  rw [h1, rotatePair_apply]
  have hd1 := (Real.hasDerivAt_cos θ).const_mul (z a)
  have hd2 := (Real.hasDerivAt_sin θ).const_mul (y a)
  convert hd1.add hd2 using 1; ring

/-- Chain rule along the circular orbit: `d/dθ (h_t(z_θ)) = ∇_z h_t(z_θ) · y_θ`. -/
private theorem hasDerivAt_ht_orbit {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    {φ : (Fin (r' + 1) → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    (s z y : Fin (d + (r' + 1)) → ℝ) (t θ : ℝ) :
    HasDerivAt (fun τ : ℝ => φ (fepsMap ε f ((rotatePair (d + (r' + 1)) τ (z, y)).1 + t • s)))
      (∑ a : Fin (d + (r' + 1)),
        gradHt ε f φ s t (rotatePair (d + (r' + 1)) θ (z, y)).1 a *
          (rotatePair (d + (r' + 1)) θ (z, y)).2 a) θ := by
  let N := d + (r' + 1)
  have hpath : HasDerivAt (fun τ : ℝ => (rotatePair N τ (z, y)).1 + t • s)
      (rotatePair N θ (z, y)).2 θ :=
    (hasDerivAt_rotatePair_fst z y θ).add_const (t • s)
  -- For any `p : MvPolynomial (Fin N) ℝ` and differentiable `γ : ℝ → (Fin N → ℝ)`,
  -- `d/dθ (eval (γ θ) p) = ∑ a, eval (γ θ) (pderiv a p) * γ' θ a`.
  have hpoly : ∀ (p : MvPolynomial (Fin N) ℝ),
      HasDerivAt (fun τ : ℝ => MvPolynomial.eval ((rotatePair N τ (z, y)).1 + t • s) p)
        (∑ a : Fin N, MvPolynomial.eval ((rotatePair N θ (z, y)).1 + t • s) (MvPolynomial.pderiv a p) *
          (rotatePair N θ (z, y)).2 a) θ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [hasDerivAt_const]
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      exact ih₁.add ih₂
    | mul_X p₁ b ih =>
      simp only [map_mul, MvPolynomial.eval_X]
      have hxb : HasDerivAt (fun τ : ℝ => ((rotatePair N τ (z, y)).1 + t • s) b)
          ((rotatePair N θ (z, y)).2 b) θ := (hasDerivAt_pi.mp hpath) b
      have hmul := ih.mul hxb
      convert hmul using 1
      have hterm : ∀ a : Fin N,
          MvPolynomial.eval ((rotatePair N θ (z, y)).1 + t • s)
              (MvPolynomial.pderiv a (p₁ * MvPolynomial.X b)) * (rotatePair N θ (z, y)).2 a =
          (MvPolynomial.eval ((rotatePair N θ (z, y)).1 + t • s) (MvPolynomial.pderiv a p₁) *
            (rotatePair N θ (z, y)).2 a) * ((rotatePair N θ (z, y)).1 + t • s) b +
          if b = a then MvPolynomial.eval ((rotatePair N θ (z, y)).1 + t • s) p₁ *
            (rotatePair N θ (z, y)).2 b else 0 := by
        intro a
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
        by_cases hba : b = a
        · subst hba; simp; ring
        · simp [hba]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab; simp [Ne.symm hab]
      · intro hb; exact absurd (Finset.mem_univ b) hb
  have hF : HasDerivAt (fun τ : ℝ => fepsMap ε f ((rotatePair N τ (z, y)).1 + t • s))
      (fun i => ∑ a : Fin N, gradFepsEval ε f ((rotatePair N θ (z, y)).1 + t • s) i a *
        (rotatePair N θ (z, y)).2 a) θ :=
    hasDerivAt_pi.mpr fun i => hpoly (feps ε f i)
  have hcomp := (hφ (fepsMap ε f ((rotatePair N θ (z, y)).1 + t • s))).hasFDerivAt.comp_hasDerivAt θ hF
  refine hcomp.congr_deriv ?_
  set v : Fin (r' + 1) → ℝ := fun i =>
    ∑ a : Fin N, gradFepsEval ε f ((rotatePair N θ (z, y)).1 + t • s) i a *
      (rotatePair N θ (z, y)).2 a
  have hv : v = ∑ i : Fin (r' + 1), v i • Pi.single i (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  change (fderiv ℝ φ (fepsMap ε f ((rotatePair N θ (z, y)).1 + t • s))) v = _
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, v, Finset.sum_mul, gradHt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun i _ => by ring

set_option maxHeartbeats 600000 in
/-- Pointwise circular integration-by-parts bound (Appendix C):
For every fixed `(z, y)` and `t ∈ [0, 1]`,
`|(1/(2π)) ∫_0^{2π} (d/dθ h_t(z_θ)) w(θ) dθ| ≤ (156 / π) D M`. -/
theorem pointwise_circle_ibp_bound {d r' D : ℕ} {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 < M) (hD : 1 ≤ D) (hrD : r' + 1 ≤ D)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (hf1 : ∀ i, 1 ≤ (f i).totalDegree) (hsum : ∑ i, (f i).totalDegree ≤ D)
    {φ : (Fin (r' + 1) → ℝ) → ℝ} (hφ_diff : ContDiff ℝ 1 φ) (hφ_bdd : ∀ v, |φ v| ≤ 1)
    (s z y : Fin (d + (r' + 1)) → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let N := d + (r' + 1)
    let D_U := D - (r' + 1)
    let hθ : ℝ → ℝ := fun θ => φ (fepsMap ε f ((rotatePair N θ (z, y)).1 + t • s))
    let wθ : ℝ → ℝ := fun θ =>
      (if eventG ε f D_U M (rotatePair N θ (z, y)).1 s then (1 : ℝ) else 0) *
      (∑ a, (rotatePair N θ (z, y)).2 a * projV ε f ((rotatePair N θ (z, y)).1 + t • s) s a) *
      (if |∑ a, (rotatePair N θ (z, y)).2 a * projV ε f ((rotatePair N θ (z, y)).1 + t • s) s a| ≤
          Real.sqrt (∑ a, (projV ε f ((rotatePair N θ (z, y)).1 + t • s) s a) ^ 2) then 1 else 0)
    |∫ θ in (0 : ℝ)..(2 * Real.pi), deriv hθ θ * wθ θ| ≤ (39 * (D : ℝ)) * (8 * M) := by
  intro N D_U hθ wθ
  have hdegU : ∀ I, (Uwedge ε f I).totalDegree ≤ D_U := fun I =>
    totalDegree_Uwedge_le ε f hf1 hsum I
  have hDU_le : D_U ≤ D := Nat.sub_le D (r' + 1)
  -- Helper orbits
  let zθ : ℝ → Fin N → ℝ := fun θ => (rotatePair N θ (z, y)).1
  let yθ : ℝ → Fin N → ℝ := fun θ => (rotatePair N θ (z, y)).2
  have hzθ_eq : ∀ θ a, zθ θ a = z a * Real.cos θ + y a * Real.sin θ + 0 := fun θ a => by
    simp [zθ, rotatePair_apply]
  have hyθ_eq : ∀ θ a, yθ θ a = (-z a) * Real.sin θ + y a * Real.cos θ := fun θ a => by
    simp [yθ, rotatePair_apply]
  have hzθt_eq : ∀ θ a, (zθ θ + t • s) a = z a * Real.cos θ + y a * Real.sin θ + t * s a := fun θ a => by
    simp [zθ, rotatePair_apply]
  -- Trig polynomial degrees of `U(z_θ)`, `U(z_θ + t s)`, `U_j(z_θ, s)`, `y_θ`
  have hUz_trig : ∀ I, IsTrigPolyDeg D_U (fun θ => UwedgeEval ε f (zθ θ) I) := fun I => by
    have h := isTrigPolyDeg_mvPoly_orbit z y 0 (Uwedge ε f I) (hdegU I)
    have heq : (fun θ => UwedgeEval ε f (zθ θ) I) =
        (fun θ => MvPolynomial.eval (fun a => z a * Real.cos θ + y a * Real.sin θ + (0 : Fin N → ℝ) a) (Uwedge ε f I)) := by
      ext θ; unfold UwedgeEval; exact congr_arg (fun v => MvPolynomial.eval v _) (funext fun a => hzθ_eq θ a)
    rw [heq]; exact h
  have hUzt_trig : ∀ I, IsTrigPolyDeg D_U (fun θ => UwedgeEval ε f (zθ θ + t • s) I) := fun I => by
    have h := isTrigPolyDeg_mvPoly_orbit z y (t • s) (Uwedge ε f I) (hdegU I)
    have heq : (fun θ => UwedgeEval ε f (zθ θ + t • s) I) =
        (fun θ => MvPolynomial.eval (fun a => z a * Real.cos θ + y a * Real.sin θ + (t • s) a) (Uwedge ε f I)) := by
      ext θ; unfold UwedgeEval; exact congr_arg (fun v => MvPolynomial.eval v _) (funext fun a => hzθt_eq θ a)
    rw [heq]; exact h
  have hy_trig : ∀ a, IsTrigPolyDeg 1 (fun θ => yθ θ a) := fun a => by
    have h := isTrigPolyDeg_add (isTrigPolyDeg_smul (-z a) isTrigPolyDeg_sin)
      (isTrigPolyDeg_smul (y a) isTrigPolyDeg_cos)
    have heq : (fun θ => yθ θ a) = (fun θ => (-z a) * Real.sin θ + y a * Real.cos θ) := by
      ext θ; exact hyθ_eq θ a
    rw [heq]; exact h
  have hUj_trig : ∀ j I, IsTrigPolyDeg D_U (fun θ => Uterm ε f j (zθ θ) s I) := fun j I => by
    unfold Uterm
    refine isTrigPolyDeg_smul _ (isTrigPolyDeg_sum _ _ fun a _ => ?_)
    refine isTrigPolyDeg_smul _ ?_
    have hdeg_a : (iterPd j a (Uwedge ε f I)).totalDegree ≤ D_U :=
      (totalDegree_iterPd_le _ _ _).trans (Nat.sub_le _ _ |>.trans (hdegU I))
    have h := isTrigPolyDeg_mvPoly_orbit z y 0 (iterPd j a (Uwedge ε f I)) hdeg_a
    have heq : (fun θ => MvPolynomial.eval (zθ θ) (iterPd j a (Uwedge ε f I))) =
        (fun θ => MvPolynomial.eval (fun c => z c * Real.cos θ + y c * Real.sin θ + (0 : Fin N → ℝ) c)
          (iterPd j a (Uwedge ε f I))) := by
      ext θ; exact congr_arg (fun v => MvPolynomial.eval v _) (funext fun c => hzθ_eq θ c)
    rw [heq]; exact h
  have hint_const_trig : ∀ (v : Fin N → ℝ) (Ufn : ℝ → BladeIdx N (r' + 1) → ℝ),
      (∀ I, IsTrigPolyDeg D_U (fun θ => Ufn θ I)) →
      ∀ J, IsTrigPolyDeg D_U (fun θ => interiorMult v (Ufn θ) J) := fun v Ufn hU J => by
    unfold interiorMult
    refine isTrigPolyDeg_sum _ _ fun I _ => ?_
    have heq : (fun θ => Ufn θ I * ∑ k : Fin (r' + 1),
        if (fun i : Fin r' => I.val (k.succAbove i)) = J.val then (-1 : ℝ) ^ (k : ℕ) * v (I.val k) else 0) =
        fun θ => (∑ k : Fin (r' + 1),
          if (fun i : Fin r' => I.val (k.succAbove i)) = J.val then (-1 : ℝ) ^ (k : ℕ) * v (I.val k) else 0) *
          Ufn θ I := by ext θ; ring
    rw [heq]
    exact isTrigPolyDeg_smul _ (hU I)
  -- Define the four cleared-denominator trigonometric polynomials `A₁, A₂, A₃, A₄`
  -- `D₀ θ := bladeNormSq (U(z_θ))`, `D_R θ := bladeNormSq (U(z_θ + t s))`
  let D₀ : ℝ → ℝ := fun θ => bladeNormSq (UwedgeEval ε f (zθ θ))
  let D_R : ℝ → ℝ := fun θ => bladeNormSq (UwedgeEval ε f (zθ θ + t • s))
  let N_R : ℝ → ℝ := fun θ =>
    bladeInner (interiorMult (yθ θ) (UwedgeEval ε f (zθ θ + t • s)))
      (interiorMult s (UwedgeEval ε f (zθ θ + t • s)))
  let R : ℝ → ℝ := fun θ => N_R θ / D_R θ
  -- `A₁ θ := ‖ι_s U(z_θ)‖² - M² ‖U(z_θ)‖²` (degree ≤ 2 D_U ≤ 2 D)
  let A₁ : ℝ → ℝ := fun θ =>
    bladeNormSq (interiorMult s (UwedgeEval ε f (zθ θ))) - M ^ 2 * D₀ θ
  -- `Qnum θ a := D₀ θ * s a - ⟨ι_{e_a} U(z_θ), ι_s U(z_θ)⟩ = D₀ θ * Qproj ε f (z_θ) s a`
  let Qnum : ℝ → Fin N → ℝ := fun θ a =>
    D₀ θ * s a - bladeInner (interiorMult (Pi.single a 1) (UwedgeEval ε f (zθ θ)))
      (interiorMult s (UwedgeEval ε f (zθ θ)))
  -- `A₂ θ := ∑_{j=1}^{D_U} 2^j (D₀² ‖U_j‖² + M⁻² ‖ι_{Qnum} U_j‖²) - (1/4) D₀³` (degree ≤ 6 D_U ≤ 6 D)
  let A₂ : ℝ → ℝ := fun θ =>
    (∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j *
      ((D₀ θ) ^ 2 * bladeNormSq (Uterm ε f j (zθ θ) s) +
        M⁻¹ ^ 2 * bladeNormSq (interiorMult (Qnum θ) (Uterm ε f j (zθ θ) s)))) -
    (1 / 4 : ℝ) * (D₀ θ) ^ 3
  -- `A₃ θ := N_R² - D_R * ‖ι_s U(z_θ + t s)‖²` (degree ≤ 4 D_U + 2 ≤ 4 D + 2)
  let A₃ : ℝ → ℝ := fun θ =>
    (N_R θ) ^ 2 - D_R θ * bladeNormSq (interiorMult s (UwedgeEval ε f (zθ θ + t • s)))
  -- `A₄ θ := N_R' * D_R - N_R * D_R'` (degree ≤ 4 D_U + 1 ≤ 4 D + 1)
  let A₄ : ℝ → ℝ := fun θ => deriv N_R θ * D_R θ - N_R θ * deriv D_R θ
  -- Prove trig-poly degrees of `D₀, D_R, N_R, A₁, A₂, A₃, A₄`
  have hD₀_trig : IsTrigPolyDeg (2 * D_U) D₀ := by
    unfold D₀ bladeNormSq
    exact isTrigPolyDeg_sum _ _ fun I _ => isTrigPolyDeg_pow (hUz_trig I) 2
  have hDR_trig : IsTrigPolyDeg (2 * D_U) D_R := by
    unfold D_R bladeNormSq
    exact isTrigPolyDeg_sum _ _ fun I _ => isTrigPolyDeg_pow (hUzt_trig I) 2
  have hNR_trig : IsTrigPolyDeg (2 * D_U + 1) N_R := by
    unfold N_R bladeInner
    refine isTrigPolyDeg_sum _ _ fun J _ => ?_
    have h1 : IsTrigPolyDeg (D_U + 1) (fun θ => interiorMult (yθ θ) (UwedgeEval ε f (zθ θ + t • s)) J) := by
      unfold interiorMult
      refine isTrigPolyDeg_sum _ _ fun I _ => ?_
      refine isTrigPolyDeg_mul (hUzt_trig I) (isTrigPolyDeg_sum _ _ fun k _ => ?_)
      split_ifs
      · simpa [mul_comm] using isTrigPolyDeg_smul _ (hy_trig (I.val k))
      · exact isTrigPolyDeg_mono (by norm_num) (isTrigPolyDeg_const 0)
    have h2 : IsTrigPolyDeg D_U (fun θ => interiorMult s (UwedgeEval ε f (zθ θ + t • s)) J) :=
      hint_const_trig s _ hUzt_trig J
    have hm := isTrigPolyDeg_mul h1 h2
    exact isTrigPolyDeg_mono (by omega) hm
  have hA₁_trig : IsTrigPolyDeg (2 * D) A₁ := by
    refine isTrigPolyDeg_mono (by omega : 2 * D_U ≤ 2 * D) ?_
    refine isTrigPolyDeg_sub ?_ (isTrigPolyDeg_smul _ hD₀_trig)
    unfold bladeNormSq
    exact isTrigPolyDeg_sum _ _ fun J _ => isTrigPolyDeg_pow (hint_const_trig s _ hUz_trig J) 2
  have hA₂_trig : IsTrigPolyDeg (6 * D) A₂ := by
    refine isTrigPolyDeg_mono (by omega : 6 * D_U ≤ 6 * D) ?_
    have hQnum_trig : ∀ a, IsTrigPolyDeg (2 * D_U) (fun θ => Qnum θ a) := fun a => by
      refine isTrigPolyDeg_sub (by simpa [mul_comm] using isTrigPolyDeg_smul (s a) hD₀_trig) ?_
      unfold bladeInner
      refine isTrigPolyDeg_sum _ _ fun J _ => ?_
      have hm := isTrigPolyDeg_mul (hint_const_trig (Pi.single a 1) _ hUz_trig J)
        (hint_const_trig s _ hUz_trig J)
      exact isTrigPolyDeg_mono (by omega) hm
    refine isTrigPolyDeg_sub (isTrigPolyDeg_sum _ _ fun j _ => isTrigPolyDeg_smul _ ?_) ?_
    · refine isTrigPolyDeg_add ?_ (isTrigPolyDeg_smul _ ?_)
      · have h1 := isTrigPolyDeg_pow hD₀_trig 2
        have h2 : IsTrigPolyDeg (2 * D_U) (fun θ => bladeNormSq (Uterm ε f j (zθ θ) s)) := by
          unfold bladeNormSq; exact isTrigPolyDeg_sum _ _ fun I _ => isTrigPolyDeg_pow (hUj_trig j I) 2
        exact isTrigPolyDeg_mono (by omega) (isTrigPolyDeg_mul h1 h2)
      · unfold bladeNormSq
        refine isTrigPolyDeg_sum _ _ fun J _ => ?_
        have h3 : IsTrigPolyDeg (3 * D_U) (fun θ => interiorMult (Qnum θ) (Uterm ε f j (zθ θ) s) J) := by
          unfold interiorMult
          refine isTrigPolyDeg_sum _ _ fun I _ => ?_
          have hm := isTrigPolyDeg_mul (hUj_trig j I)
            (isTrigPolyDeg_sum (Finset.univ : Finset (Fin (r' + 1)))
              (fun k θ => if (fun i : Fin r' => I.val (k.succAbove i)) = J.val then
                (-1 : ℝ) ^ (k : ℕ) * Qnum θ (I.val k) else 0) fun k _ => by
              by_cases hc : (fun i : Fin r' => I.val (k.succAbove i)) = J.val
              · simp only [hc, ↓reduceIte]
                exact isTrigPolyDeg_smul ((-1 : ℝ) ^ (k : ℕ)) (hQnum_trig (I.val k))
              · simp only [hc, ↓reduceIte]
                exact isTrigPolyDeg_mono (by omega) (isTrigPolyDeg_const 0))
          exact isTrigPolyDeg_mono (by omega) hm
        exact isTrigPolyDeg_mono (by omega) (isTrigPolyDeg_pow h3 2)
    · exact isTrigPolyDeg_smul _ (isTrigPolyDeg_mono (by omega) (isTrigPolyDeg_pow hD₀_trig 3))
  have hA₃_trig : IsTrigPolyDeg (4 * D + 2) A₃ := by
    refine isTrigPolyDeg_mono (by omega : 4 * D_U + 2 ≤ 4 * D + 2) ?_
    refine isTrigPolyDeg_sub (isTrigPolyDeg_mono (by omega) (isTrigPolyDeg_pow hNR_trig 2)) ?_
    have hnorm : IsTrigPolyDeg (2 * D_U) (fun θ => bladeNormSq (interiorMult s (UwedgeEval ε f (zθ θ + t • s)))) := by
      unfold bladeNormSq; exact isTrigPolyDeg_sum _ _ fun J _ => isTrigPolyDeg_pow (hint_const_trig s _ hUzt_trig J) 2
    exact isTrigPolyDeg_mono (by omega) (isTrigPolyDeg_mul hDR_trig hnorm)
  have hNR_diff := (isTrigPolyDeg_hasDerivAt hNR_trig).1
  have hNR_dtrig := (isTrigPolyDeg_hasDerivAt hNR_trig).2
  have hDR_diff := (isTrigPolyDeg_hasDerivAt hDR_trig).1
  have hDR_dtrig := (isTrigPolyDeg_hasDerivAt hDR_trig).2
  have hA₄_trig : IsTrigPolyDeg (4 * D + 1) A₄ := by
    refine isTrigPolyDeg_mono (by omega : 4 * D_U + 1 ≤ 4 * D + 1) ?_
    exact isTrigPolyDeg_sub
      (isTrigPolyDeg_mono (by omega) (isTrigPolyDeg_mul hNR_dtrig hDR_trig))
      (isTrigPolyDeg_mono (by omega) (isTrigPolyDeg_mul hNR_trig hDR_dtrig))
  -- Exact equivalence of `R θ`, `eventG1`, `eventG2`, truncation cutoff, and `deriv R θ` with `A₁..A₄`
  have hD₀_pos : ∀ θ, 0 < D₀ θ := fun θ => bladeNormSq_UwedgeEval_pos hε f (zθ θ)
  have hDR_pos : ∀ θ, 0 < D_R θ := fun θ => bladeNormSq_UwedgeEval_pos hε f (zθ θ + t • s)
  have hR_eq : ∀ θ, ∑ a : Fin N, yθ θ a * projV ε f (zθ θ + t • s) s a = R θ := by
    intro θ
    unfold projV R N_R D_R bladeInner
    simp_rw [mul_div_assoc', ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    -- `∑ a, yθ θ a * (interiorMult (Pi.single a 1) U J * interiorMult s U J) = interiorMult (yθ θ) U J * interiorMult s U J`
    have hy_exp : yθ θ = ∑ a : Fin N, yθ θ a • Pi.single a (1 : ℝ) := by
      ext c; simp [Finset.sum_apply, Pi.single_apply]
    have hint_y : interiorMult (yθ θ) (UwedgeEval ε f (zθ θ + t • s)) J =
        ∑ a : Fin N, yθ θ a * interiorMult (Pi.single a 1) (UwedgeEval ε f (zθ θ + t • s)) J := by
      have hlin : ∀ (tset : Finset (Fin N)) (c : Fin N → ℝ),
          interiorMult (∑ a ∈ tset, c a • Pi.single a (1 : ℝ)) (UwedgeEval ε f (zθ θ + t • s)) =
            ∑ a ∈ tset, c a • interiorMult (Pi.single a 1) (UwedgeEval ε f (zθ θ + t • s)) := by
        intro tset c
        induction tset using Finset.induction_on with
        | empty => ext K; simp [interiorMult]
        | @insert a tset ha iht =>
          rw [Finset.sum_insert ha, interiorMult_add_left, interiorMult_smul_left, iht, Finset.sum_insert ha]
      conv_lhs => rw [hy_exp, hlin]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => by simp
    rw [hint_y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hA₁_iff : ∀ θ, eventG1 ε f M (zθ θ) s ↔ A₁ θ ≤ 0 := by
    intro θ; unfold eventG1 A₁ D₀
    rw [projV_normSq_eq_interiorMult hε f (zθ θ) s, div_le_iff₀ (hD₀_pos θ), sub_nonpos]
  have hA₂_iff : ∀ θ, eventG2 ε f D_U M (zθ θ) s ↔ A₂ θ ≤ 0 := by
    intro θ; unfold eventG2 A₂
    have hQnum_eq : Qnum θ = D₀ θ • Qproj ε f (zθ θ) s := by
      ext a; simp only [Qnum, Pi.smul_apply, smul_eq_mul, Qproj, projV, D₀]
      rw [mul_sub, mul_div_cancel₀ _ (hD₀_pos θ).ne']
    have hscale : ∀ j, bladeNormSq (interiorMult (Qnum θ) (Uterm ε f j (zθ θ) s)) =
        (D₀ θ) ^ 2 * bladeNormSq (interiorMult (Qproj ε f (zθ θ) s) (Uterm ε f j (zθ θ) s)) := by
      intro j
      rw [hQnum_eq, interiorMult_smul_left]
      unfold bladeNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => by simp [mul_pow]
    simp_rw [hscale]
    have hlhs : ∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j *
          ((D₀ θ) ^ 2 * bladeNormSq (Uterm ε f j (zθ θ) s) +
            M⁻¹ ^ 2 * ((D₀ θ) ^ 2 * bladeNormSq (interiorMult (Qproj ε f (zθ θ) s) (Uterm ε f j (zθ θ) s)))) =
        (D₀ θ) ^ 2 * ∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j *
          (bladeNormSq (Uterm ε f j (zθ θ) s) +
            M⁻¹ ^ 2 * bladeNormSq (interiorMult (Qproj ε f (zθ θ) s) (Uterm ε f j (zθ θ) s))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlhs, sub_nonpos]
    have hD2_pos : 0 < (D₀ θ) ^ 2 := sq_pos_of_pos (hD₀_pos θ)
    have hrhs : (1 / 4 : ℝ) * (D₀ θ) ^ 3 = (D₀ θ) ^ 2 * (D₀ θ / 4) := by ring
    rw [hrhs, mul_le_mul_iff_right₀ hD2_pos]
  have hA₃_iff : ∀ θ,
      (|∑ a, yθ θ a * projV ε f (zθ θ + t • s) s a| ≤
        Real.sqrt (∑ a, (projV ε f (zθ θ + t • s) s a) ^ 2)) ↔ A₃ θ ≤ 0 := by
    intro θ
    rw [hR_eq θ, projV_normSq_eq_interiorMult hε f (zθ θ + t • s) s]
    have hnn : 0 ≤ bladeNormSq (interiorMult s (UwedgeEval ε f (zθ θ + t • s))) / D_R θ :=
      div_nonneg (bladeNormSq_nonneg _) (hDR_pos θ).le
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff hnn]
    unfold R A₃
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos (hDR_pos θ)) (hDR_pos θ), sub_nonpos]
    have hpos := hDR_pos θ
    constructor <;> intro h <;> nlinarith
  have hR_deriv : ∀ θ, HasDerivAt R (A₄ θ / (D_R θ) ^ 2) θ := by
    intro θ
    exact (hNR_diff θ).hasDerivAt.div (hDR_diff θ).hasDerivAt (hDR_pos θ).ne'
  -- Collect zeros in `[0, 2π)` of the non-identically-zero polynomials among `A₁, A₂, A₃, A₄`
  let getZeros : ∀ (L : ℕ) (A : ℝ → ℝ), IsTrigPolyDeg L A →
      { Z : Finset ℝ // Z.card ≤ 2 * L ∧ ((∀ θ, A θ = 0) ∨ ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), A θ = 0 → θ ∈ Z) } :=
    fun L A hA =>
      if hne : ∃ θ₀, A θ₀ ≠ 0 then
        let h := trigPoly_zeros_card_le hA hne
        ⟨Classical.choose h, (Classical.choose_spec h).1, Or.inr (Classical.choose_spec h).2⟩
      else
        ⟨∅, Nat.zero_le _, Or.inl fun θ => not_ne_iff.mp fun h => hne ⟨θ, h⟩⟩
  let Z₁ := getZeros (2 * D) A₁ hA₁_trig
  let Z₂ := getZeros (6 * D) A₂ hA₂_trig
  let Z₃ := getZeros (4 * D + 2) A₃ hA₃_trig
  let Z₄ := getZeros (4 * D + 1) A₄ hA₄_trig
  let Z : Finset ℝ := Z₁.1 ∪ (Z₂.1 ∪ (Z₃.1 ∪ Z₄.1))
  have hZ_card : Z.card ≤ 38 * D := by
    have hZ_eq : Z = Z₁.1 ∪ (Z₂.1 ∪ (Z₃.1 ∪ Z₄.1)) := rfl
    rw [hZ_eq]
    have h1 := Finset.card_union_le Z₁.1 (Z₂.1 ∪ (Z₃.1 ∪ Z₄.1))
    have h2 := Finset.card_union_le Z₂.1 (Z₃.1 ∪ Z₄.1)
    have h3 := Finset.card_union_le Z₃.1 Z₄.1
    have hc1 : Z₁.1.card ≤ 4 * D := by have := Z₁.2.1; omega
    have hc2 : Z₂.1.card ≤ 12 * D := by have := Z₂.2.1; omega
    have hc3 : Z₃.1.card ≤ 8 * D + 4 := by have := Z₃.2.1; omega
    have hc4 : Z₄.1.card ≤ 8 * D + 2 := by have := Z₄.2.1; omega
    omega
  -- Continuity of `A₁, A₂, A₃, A₄`, `deriv hθ`, `R`, and integrability of `deriv hθ * wθ`
  have hA₁_cont : Continuous A₁ := (isTrigPolyDeg_hasDerivAt hA₁_trig).1.continuous
  have hA₂_cont : Continuous A₂ := (isTrigPolyDeg_hasDerivAt hA₂_trig).1.continuous
  have hA₃_cont : Continuous A₃ := (isTrigPolyDeg_hasDerivAt hA₃_trig).1.continuous
  have hA₄_cont : Continuous A₄ := (isTrigPolyDeg_hasDerivAt hA₄_trig).1.continuous
  have hhθ_deriv : ∀ θ, HasDerivAt hθ
      (∑ a : Fin N, gradHt ε f φ s t (zθ θ) a * yθ θ a) θ := fun θ =>
    hasDerivAt_ht_orbit ε f (hφ_diff.differentiable one_ne_zero) s z y t θ
  have hdh_cont : Continuous (deriv hθ) := by
    have heq : deriv hθ = fun θ => ∑ a : Fin N, gradHt ε f φ s t (zθ θ) a * yθ θ a := by
      ext θ; exact (hhθ_deriv θ).deriv
    rw [heq]
    refine continuous_sum_cv (Finset.univ : Finset (Fin N)) _ fun a _ => Continuous.mul ?_ ?_
    · refine continuous_sum_cv (Finset.univ : Finset (Fin (r' + 1))) _ fun i _ => Continuous.mul ?_ ?_
      · have hfderiv_cont : Continuous (fun v : Fin (r' + 1) → ℝ => fderiv ℝ φ v (Pi.single i 1)) :=
          (hφ_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
        have hzθ_cont : Continuous (fun θ : ℝ => zθ θ + t • s) := by
          refine continuous_pi fun c => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzθ_eq, add_zero]
          exact ((continuous_const.mul Real.continuous_cos).add
            (continuous_const.mul Real.continuous_sin)).add continuous_const
        exact hfderiv_cont.comp (continuous_pi fun j => (MvPolynomial.continuous_eval (feps ε f j)).comp hzθ_cont)
      · have hzθ_cont : Continuous (fun θ : ℝ => zθ θ + t • s) := by
          refine continuous_pi fun c => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzθ_eq, add_zero]
          exact ((continuous_const.mul Real.continuous_cos).add
            (continuous_const.mul Real.continuous_sin)).add continuous_const
        exact (MvPolynomial.continuous_eval (gradFeps ε f i a)).comp hzθ_cont
    · have hy_fn : (fun θ => yθ θ a) = fun θ => (-z a) * Real.sin θ + y a * Real.cos θ := by
        ext θ; exact hyθ_eq θ a
      rw [hy_fn]
      exact (continuous_const.mul Real.continuous_sin).add (continuous_const.mul Real.continuous_cos)
  -- Show `deriv hθ * wθ` is interval integrable on `[0, 2π]` (bounded measurable on compact interval!)
  have hdhw_int : IntervalIntegrable (fun θ => deriv hθ θ * wθ θ) volume 0 (2 * Real.pi) := by
    have hmeas : Measurable (fun θ => deriv hθ θ * wθ θ) := by
      refine hdh_cont.measurable.mul ?_
      have hw_eq : wθ = fun θ =>
          (if A₁ θ ≤ 0 ∧ A₂ θ ≤ 0 then (1 : ℝ) else 0) * R θ * (if A₃ θ ≤ 0 then 1 else 0) := by
        ext θ
        change (if eventG ε f D_U M (zθ θ) s then (1 : ℝ) else 0) *
            (∑ a, yθ θ a * projV ε f (zθ θ + t • s) s a) *
            (if |∑ a, yθ θ a * projV ε f (zθ θ + t • s) s a| ≤
              Real.sqrt (∑ a, (projV ε f (zθ θ + t • s) s a) ^ 2) then 1 else 0) = _
        have hGiff : eventG ε f D_U M (zθ θ) s ↔ A₁ θ ≤ 0 ∧ A₂ θ ≤ 0 := by
          unfold eventG; rw [hA₁_iff θ, hA₂_iff θ]
        rw [if_congr hGiff rfl rfl, if_congr (hA₃_iff θ) rfl rfl, hR_eq θ]
      rw [hw_eq]
      have hm1 : Measurable (fun θ => if A₁ θ ≤ 0 ∧ A₂ θ ≤ 0 then (1 : ℝ) else 0) :=
        Measurable.ite ((isClosed_le hA₁_cont continuous_const).measurableSet.inter
          (isClosed_le hA₂_cont continuous_const).measurableSet) measurable_const measurable_const
      have hm2 : Measurable R := (hNR_diff.continuous.div hDR_diff.continuous (fun θ => (hDR_pos θ).ne')).measurable
      have hm3 : Measurable (fun θ => if A₃ θ ≤ 0 then (1 : ℝ) else 0) :=
        Measurable.ite (isClosed_le hA₃_cont continuous_const).measurableSet measurable_const measurable_const
      exact (hm1.mul hm2).mul hm3
    -- Bounded on `[0, 2π]` since `deriv hθ` and `R` are continuous on compact `[0, 2π]`
    have hR_cont : Continuous R := hNR_diff.continuous.div hDR_diff.continuous (fun θ => (hDR_pos θ).ne')
    have hdom_cont : Continuous (fun θ => |deriv hθ θ| * |R θ|) := hdh_cont.abs.mul hR_cont.abs
    refine (hdom_cont.intervalIntegrable 0 (2 * Real.pi)).mono_fun' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hw_le : |wθ θ| ≤ |R θ| := by
      change |(if eventG ε f D_U M (zθ θ) s then (1 : ℝ) else 0) *
          (∑ a, yθ θ a * projV ε f (zθ θ + t • s) s a) *
          (if |∑ a, yθ θ a * projV ε f (zθ θ + t • s) s a| ≤
            Real.sqrt (∑ a, (projV ε f (zθ θ + t • s) s a) ^ 2) then 1 else 0)| ≤ |R θ|
      rw [hR_eq θ]
      split_ifs <;> simp [abs_nonneg]
    exact hw_le
  -- Apply `integral_ab_le_of_arc_bound` with `n = 38 * D`, `B = 8 * M`
  have hmain := integral_ab_le_of_arc_bound (B := 8 * M) (by positivity) Z (38 * D)
    0 (2 * Real.pi) (by positivity)
    ((Finset.card_le_card (Finset.filter_subset _ Z)).trans hZ_card) hdhw_int
    (fun a b ha0 hab hb2pi hfree => by
      -- On `(a, b)`, each of `A₁, A₂, A₃, A₄` is either identically 0 or has no zeros in `(a, b)`
      have hsign : ∀ (A : ℝ → ℝ) (hAc : Continuous A)
          (hZ_A : (∀ θ, A θ = 0) ∨ ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), A θ = 0 → θ ∈ Z),
          (∀ θ ∈ Set.Ioo a b, A θ ≤ 0) ∨ (∀ θ ∈ Set.Ioo a b, 0 < A θ) := by
        intro A hAc hZ_A
        rcases hZ_A with hall0 | hsubZ
        · exact Or.inl fun θ _ => (hall0 θ).le
        · have hno0 : ∀ θ ∈ Set.Ioo a b, A θ ≠ 0 := fun θ hθ hA0 =>
            hfree θ hθ (hsubZ θ ⟨le_trans ha0 hθ.1.le, lt_of_lt_of_le hθ.2 hb2pi⟩ hA0)
          rcases continuous_sign_const_on_Ioo hAc hno0 with hpos | hneg
          · exact Or.inr hpos
          · exact Or.inl fun θ hθ => (hneg θ hθ).le
      have hZ₁ : (∀ θ, A₁ θ = 0) ∨ ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), A₁ θ = 0 → θ ∈ Z :=
        Z₁.2.2.imp_right fun h θ hθ h0 => Finset.mem_union_left _ (h θ hθ h0)
      have hZ₂ : (∀ θ, A₂ θ = 0) ∨ ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), A₂ θ = 0 → θ ∈ Z :=
        Z₂.2.2.imp_right fun h θ hθ h0 => Finset.mem_union_right _ (Finset.mem_union_left _ (h θ hθ h0))
      have hZ₃ : (∀ θ, A₃ θ = 0) ∨ ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), A₃ θ = 0 → θ ∈ Z :=
        Z₃.2.2.imp_right fun h θ hθ h0 => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (h θ hθ h0)))
      have hZ₄ : (∀ θ, A₄ θ = 0) ∨ ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), A₄ θ = 0 → θ ∈ Z :=
        Z₄.2.2.imp_right fun h θ hθ h0 => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (h θ hθ h0)))
      -- Check if active (`A₁ ≤ 0 ∧ A₂ ≤ 0 ∧ A₃ ≤ 0` on `(a, b)`) or inactive (`wθ = 0` on `(a, b)`)
      rcases hsign A₁ hA₁_cont hZ₁ with h1le | h1gt
      · rcases hsign A₂ hA₂_cont hZ₂ with h2le | h2gt
        · rcases hsign A₃ hA₃_cont hZ₃ with h3le | h3gt
          · -- Active arc! On `(a, b)`, `wθ = R`, and by continuity `A₁, A₂, A₃ ≤ 0` on `[a, b]`
            have hIcc_le : ∀ {A : ℝ → ℝ}, Continuous A → (∀ θ ∈ Set.Ioo a b, A θ ≤ 0) →
                ∀ θ ∈ Set.Icc a b, A θ ≤ 0 := by
              intro A hAc hA θ hθ
              have hsub : Set.Icc a b ⊆ {x | A x ≤ 0} := by
                rw [← closure_Ioo hab.ne]
                exact (isClosed_le hAc continuous_const).closure_subset_iff.mpr hA
              exact hsub hθ
            have h1_Icc : ∀ θ ∈ Set.Icc a b, A₁ θ ≤ 0 := hIcc_le hA₁_cont h1le
            have h2_Icc : ∀ θ ∈ Set.Icc a b, A₂ θ ≤ 0 := hIcc_le hA₂_cont h2le
            have h3_Icc : ∀ θ ∈ Set.Icc a b, A₃ θ ≤ 0 := hIcc_le hA₃_cont h3le
            have hw_eq_R : Set.EqOn (fun θ => deriv hθ θ * wθ θ) (fun θ => deriv hθ θ * R θ) (Set.Ioo a b) := by
              intro θ hθmem
              have hG : eventG ε f D_U M (zθ θ) s := ⟨(hA₁_iff θ).mpr (h1le θ hθmem), (hA₂_iff θ).mpr (h2le θ hθmem)⟩
              have hcut := (hA₃_iff θ).mpr (h3le θ hθmem)
              change deriv hθ θ * ((if eventG ε f D_U M (zθ θ) s then (1 : ℝ) else 0) *
                (∑ c, yθ θ c * projV ε f (zθ θ + t • s) s c) *
                (if |∑ c, yθ θ c * projV ε f (zθ θ + t • s) s c| ≤
                  Real.sqrt (∑ c, (projV ε f (zθ θ + t • s) s c) ^ 2) then 1 else 0)) = _
              rw [if_pos hG, one_mul, if_pos hcut, mul_one, hR_eq θ]
            have hint_eq : ∫ θ in a..b, deriv hθ θ * wθ θ = ∫ θ in a..b, deriv hθ θ * R θ :=
              intervalIntegral.integral_congr_ae (by
                rw [ae_iff]
                have hsub : {θ | ¬ (θ ∈ Set.uIoc a b → deriv hθ θ * wθ θ = deriv hθ θ * R θ)} ⊆ {b} := by
                  intro θ hθ
                  simp only [Set.mem_setOf_eq, not_imp, Set.uIoc_of_le hab.le] at hθ
                  by_contra hne
                  exact hθ.2 (hw_eq_R ⟨hθ.1.1, lt_of_le_of_ne hθ.1.2 hne⟩)
                exact measure_mono_null hsub (measure_singleton b))
            rw [hint_eq]
            -- Bound `|R θ| ≤ 2 M` on `[a, b]` via Lemma 3(2)
            have hR_bdd : ∀ θ ∈ Set.Icc a b, |R θ| ≤ 2 * M := by
              intro θ hθ
              have hG : eventG ε f D_U M (zθ θ) s := ⟨(hA₁_iff θ).mpr (h1_Icc θ hθ), (hA₂_iff θ).mpr (h2_Icc θ hθ)⟩
              have hcut := (hA₃_iff θ).mpr (h3_Icc θ hθ)
              have hPt := (lemma3_part2_path_control hε hM f hdegU hG ht0 ht1).2
              rw [hR_eq θ] at hcut
              calc |R θ| ≤ Real.sqrt (∑ c, (projV ε f (zθ θ + t • s) s c) ^ 2) := hcut
                _ ≤ Real.sqrt ((2 * M) ^ 2) := Real.sqrt_le_sqrt hPt
                _ = 2 * M := Real.sqrt_sq (by positivity)
            -- Monotonicity of `R` on `[a, b]` from sign-constancy of `A₄` on `(a, b)`
            have hR_mono : (∀ θ ∈ Set.Icc a b, 0 ≤ deriv R θ) ∨ (∀ θ ∈ Set.Icc a b, deriv R θ ≤ 0) := by
              have hdR_eq : ∀ θ, deriv R θ = A₄ θ / (D_R θ) ^ 2 := fun θ => (hR_deriv θ).deriv
              rcases hsign A₄ hA₄_cont hZ₄ with h4le | h4gt
              · right; intro θ hθ
                rw [hdR_eq θ]
                exact div_nonpos_of_nonpos_of_nonneg (hIcc_le hA₄_cont h4le θ hθ) (sq_nonneg _)
              · left; intro θ hθ
                rw [hdR_eq θ]
                have h4_Icc : 0 ≤ A₄ θ := by
                  have hsub : Set.Icc a b ⊆ {x | 0 ≤ A₄ x} := by
                    rw [← closure_Ioo hab.ne]
                    exact (isClosed_le continuous_const hA₄_cont).closure_subset_iff.mpr
                      (fun x hx => (h4gt x hx).le)
                  exact hsub hθ
                exact div_nonneg h4_Icc (sq_nonneg _)
            have hdR_cont : Continuous (deriv R) := by
              have : deriv R = fun θ => A₄ θ / (D_R θ) ^ 2 := by ext θ; exact (hR_deriv θ).deriv
              rw [this]
              exact hA₄_cont.div (hDR_diff.continuous.pow 2) (fun θ => pow_ne_zero 2 (hDR_pos θ).ne')
            have harc_bd := arc_ibp_bound hab.le (by positivity : 0 ≤ 2 * M)
              (fun θ _ => (hhθ_deriv θ).differentiableAt.hasDerivAt)
              (fun θ _ => (hR_deriv θ).differentiableAt.hasDerivAt)
              (hdh_cont.intervalIntegrable a b)
              (hdR_cont.intervalIntegrable a b)
              (fun θ _ => hφ_bdd _) hR_bdd hR_mono
            linarith
          · -- Inactive arc (`A₃ > 0` on `(a, b)`)
            have hzero : ∫ θ in a..b, deriv hθ θ * wθ θ = 0 := by
              rw [← intervalIntegral.integral_zero (a := a) (b := b)]
              refine intervalIntegral.integral_congr_ae ?_
              rw [ae_iff]
              have hsub : {θ | ¬ (θ ∈ Set.uIoc a b → deriv hθ θ * wθ θ = 0)} ⊆ {b} := by
                intro θ hθ
                simp only [Set.mem_setOf_eq, not_imp, Set.uIoc_of_le hab.le] at hθ
                by_contra hne
                have hlt : θ ∈ Set.Ioo a b := ⟨hθ.1.1, lt_of_le_of_ne hθ.1.2 hne⟩
                have hnot : ¬ (|∑ c, yθ θ c * projV ε f (zθ θ + t • s) s c| ≤
                    Real.sqrt (∑ c, (projV ε f (zθ θ + t • s) s c) ^ 2)) := by
                  rw [hA₃_iff θ]; exact not_le.mpr (h3gt θ hlt)
                dsimp only [zθ, yθ] at hnot
                exact hθ.2 (by simp [wθ, hnot])
              exact measure_mono_null hsub (measure_singleton b)
            rw [hzero, abs_zero]; positivity
        · -- Inactive arc (`A₂ > 0` on `(a, b)`)
          have hzero : ∫ θ in a..b, deriv hθ θ * wθ θ = 0 := by
            rw [← intervalIntegral.integral_zero (a := a) (b := b)]
            refine intervalIntegral.integral_congr_ae ?_
            rw [ae_iff]
            have hsub : {θ | ¬ (θ ∈ Set.uIoc a b → deriv hθ θ * wθ θ = 0)} ⊆ {b} := by
              intro θ hθ
              simp only [Set.mem_setOf_eq, not_imp, Set.uIoc_of_le hab.le] at hθ
              by_contra hne
              have hlt : θ ∈ Set.Ioo a b := ⟨hθ.1.1, lt_of_le_of_ne hθ.1.2 hne⟩
              have hnot : ¬ eventG ε f D_U M (zθ θ) s := fun hG =>
                not_le.mpr (h2gt θ hlt) ((hA₂_iff θ).mp hG.2)
              dsimp only [zθ] at hnot
              exact hθ.2 (by simp [wθ, hnot])
            exact measure_mono_null hsub (measure_singleton b)
          rw [hzero, abs_zero]; positivity
      · -- Inactive arc (`A₁ > 0` on `(a, b)`)
        have hzero : ∫ θ in a..b, deriv hθ θ * wθ θ = 0 := by
          rw [← intervalIntegral.integral_zero (a := a) (b := b)]
          refine intervalIntegral.integral_congr_ae ?_
          rw [ae_iff]
          have hsub : {θ | ¬ (θ ∈ Set.uIoc a b → deriv hθ θ * wθ θ = 0)} ⊆ {b} := by
            intro θ hθ
            simp only [Set.mem_setOf_eq, not_imp, Set.uIoc_of_le hab.le] at hθ
            by_contra hne
            have hlt : θ ∈ Set.Ioo a b := ⟨hθ.1.1, lt_of_le_of_ne hθ.1.2 hne⟩
            have hnot : ¬ eventG ε f D_U M (zθ θ) s := fun hG =>
              not_le.mpr (h1gt θ hlt) ((hA₁_iff θ).mp hG.1)
            dsimp only [zθ] at hnot
            exact hθ.2 (by simp [wθ, hnot])
          exact measure_mono_null hsub (measure_singleton b)
        rw [hzero, abs_zero]; positivity)
  refine hmain.trans ?_
  have h39 : ((38 * D + 1 : ℕ) : ℝ) ≤ 39 * (D : ℝ) := by
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    push_cast; linarith
  exact mul_le_mul_of_nonneg_right h39 (by positivity)

/-! ### Part 4: Lemma 4(2) — Uniform Circular Variation Bound -/

/-- **Lemma 4(2) (Uniform circular variation bound, Eq. (18)):**
Under the hypotheses of Lemma 4,
`|E_Z[1_{G(Z)} ∂_t h_t(Z)]| ≤ (156 / (π c)) D M < 250 D M`. -/
theorem lemma4_circular_variation_bound {d r' D : ℕ} {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 < M) (hD : 1 ≤ D) (hrD : r' + 1 ≤ D)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (hf1 : ∀ i, 1 ≤ (f i).totalDegree) (hsum : ∑ i, (f i).totalDegree ≤ D)
    {φ : (Fin (r' + 1) → ℝ) → ℝ} (hφ_diff : ContDiff ℝ 1 φ)
    (hφ_bdd : ∀ v, |φ v| ≤ 1)
    {Bφ : ℝ} (hφ_grad : ∀ v i, |fderiv ℝ φ v (Pi.single i 1)| ≤ Bφ)
    (s : Fin (d + (r' + 1)) → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hInt_joint : Integrable (fun p : (Fin (d + (r' + 1)) → ℝ) × (Fin (d + (r' + 1)) → ℝ) =>
      (∑ a, gradHt ε f φ s t p.1 a * p.2 a) *
      (if eventG ε f (D - (r' + 1)) M p.1 s then 1 else 0) *
      (∑ a, p.2 a * projV ε f (p.1 + t • s) s a) *
      (if |∑ a, p.2 a * projV ε f (p.1 + t • s) s a| ≤
          Real.sqrt (∑ a, (projV ε f (p.1 + t • s) s a) ^ 2) then 1 else 0))
      ((gaussVec (d + (r' + 1))).prod (gaussVec (d + (r' + 1))))) :
    let N := d + (r' + 1)
    let D_U := D - (r' + 1)
    |∫ z : Fin N → ℝ,
        (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
          (∑ a, gradHt ε f φ s t z a * s a) ∂(gaussVec N)| ≤
      (156 / (Real.pi * truncConst)) * (D : ℝ) * M ∧
    (156 / (Real.pi * truncConst)) * (D : ℝ) * M < 250 * (D : ℝ) * M := by
  intro N D_U
  have hc_pos : 0 < truncConst := truncConst_pos
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans_le hD)
  refine ⟨?_, ?_⟩
  · -- Prove `c * |E_Z[1_{G(Z)} ∂_t h_t(Z)]| ≤ (156 / π) D M`
    rw [← mul_le_mul_iff_right₀ hc_pos]
    have hlhs : truncConst * |∫ z : Fin N → ℝ, (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
        (∑ a, gradHt ε f φ s t z a * s a) ∂(gaussVec N)| =
        |truncConst * ∫ z : Fin N → ℝ, (if eventG ε f D_U M z s then (1 : ℝ) else 0) *
          (∑ a, gradHt ε f φ s t z a * s a) ∂(gaussVec N)| := by
      rw [abs_mul, abs_of_pos hc_pos]
    rw [hlhs, lemma4_trunc_rot_identity hε f hφ_diff hφ_grad s t hInt_joint]
    -- Let `F(p)` be the joint integrand on `(z, y)`
    let F : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun p =>
      (∑ a, gradHt ε f φ s t p.1 a * p.2 a) *
      (if eventG ε f D_U M p.1 s then 1 else 0) *
      (∑ a, p.2 a * projV ε f (p.1 + t • s) s a) *
      (if |∑ a, p.2 a * projV ε f (p.1 + t • s) s a| ≤
          Real.sqrt (∑ a, (projV ε f (p.1 + t • s) s a) ^ 2) then 1 else 0)
    let μP := (gaussVec N).prod (gaussVec N)
    -- By rotation invariance, `∫ F (rotatePair N θ p) ∂μP = ∫ F p ∂μP`
    have hrot_eq : ∀ θ : ℝ, ∫ p, F (rotatePair N θ p) ∂μP = ∫ p, F p ∂μP := fun θ => by
      have hmap : μP.map (rotatePair N θ) = μP := gaussPair_map_rotatePair N θ
      have h1 := integral_map (μ := μP) (φ := rotatePair N θ) (f := F)
        (rotatePair N θ).continuous.measurable.aemeasurable
        (by rw [hmap]; exact hInt_joint.aestronglyMeasurable)
      rw [hmap] at h1
      exact h1.symm
    -- Average over `θ ∈ (0, 2π]` with Fubini (`integral_prod_symm`)
    let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hF_prod_int : Integrable (fun q : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) =>
        F (rotatePair N q.1 q.2)) (ν.prod μP) := by
      have hrot_cont : Continuous (fun q : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) => rotatePair N q.1 q.2) := by
        have hrot_eq_fn : (fun q : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) => rotatePair N q.1 q.2) =
            fun q => (fun a => q.2.1 a * Real.cos q.1 + q.2.2 a * Real.sin q.1,
              fun a => -(q.2.1 a * Real.sin q.1) + q.2.2 a * Real.cos q.1) := by
          ext ⟨θ, z', y'⟩ a <;> simp [rotatePair_apply]
        rw [hrot_eq_fn]
        refine Continuous.prodMk (continuous_pi fun a => ?_) (continuous_pi fun a => ?_)
        · exact (((continuous_apply a).comp (continuous_fst.comp continuous_snd)).mul
            (Real.continuous_cos.comp continuous_fst)).add
            (((continuous_apply a).comp (continuous_snd.comp continuous_snd)).mul
              (Real.continuous_sin.comp continuous_fst))
        · exact ((((continuous_apply a).comp (continuous_fst.comp continuous_snd)).mul
            (Real.continuous_sin.comp continuous_fst)).neg).add
            (((continuous_apply a).comp (continuous_snd.comp continuous_snd)).mul
              (Real.continuous_cos.comp continuous_fst))
      have hmp_prod : MeasurePreserving (fun q : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) =>
          (q.1, rotatePair N q.1 q.2)) (ν.prod μP) (ν.prod μP) := by
        have hmeas_rot : Measurable (fun q : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) =>
            (q.1, rotatePair N q.1 q.2)) := measurable_fst.prodMk hrot_cont.measurable
        refine ⟨hmeas_rot, ?_⟩
        refine (Measure.prod_eq fun s t hs ht => ?_).symm
        rw [Measure.map_apply hmeas_rot (hs.prod ht), Measure.prod_apply (hmeas_rot (hs.prod ht))]
        have hsec : ∀ θ : ℝ, μP (Prod.mk θ ⁻¹' ((fun q : ℝ × _ => (q.1, rotatePair N q.1 q.2)) ⁻¹' (s ×ˢ t))) =
            s.indicator (fun _ => μP t) θ := by
          intro θ
          by_cases hθ : θ ∈ s
          · have heq : Prod.mk θ ⁻¹' ((fun q : ℝ × _ => (q.1, rotatePair N q.1 q.2)) ⁻¹' (s ×ˢ t)) =
                rotatePair N θ ⁻¹' t := by ext p; simp [hθ]
            rw [heq, Set.indicator_of_mem hθ, ← Measure.map_apply (rotatePair N θ).continuous.measurable ht,
              gaussPair_map_rotatePair N θ]
          · have heq : Prod.mk θ ⁻¹' ((fun q : ℝ × _ => (q.1, rotatePair N q.1 q.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
              ext p; simp [hθ]
            rw [heq, Set.indicator_of_notMem hθ, measure_empty]
        simp_rw [hsec]
        rw [lintegral_indicator_const hs, mul_comm]
      have hν_fin : IsFiniteMeasure ν :=
        ⟨by simp [ν, Real.volume_Ioc]; exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top⟩
      have hbase : Integrable (fun q : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) => F q.2) (ν.prod μP) := by
        simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := ν)).mul_prod hInt_joint
      exact hmp_prod.integrable_comp_of_integrable hbase
    have havg : (2 * Real.pi) * ∫ p, F p ∂μP =
        ∫ p, (∫ θ in (0 : ℝ)..(2 * Real.pi), F (rotatePair N θ p)) ∂μP := by
      have h1 : (2 * Real.pi) * ∫ p, F p ∂μP = ∫ θ in (0 : ℝ)..(2 * Real.pi), (∫ p, F (rotatePair N θ p) ∂μP) := by
        simp_rw [hrot_eq]
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [h1, intervalIntegral.integral_of_le h2pi_pos.le]
      rw [← integral_prod _ hF_prod_int, integral_prod_symm _ hF_prod_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [ν]
      rw [← intervalIntegral.integral_of_le h2pi_pos.le]
    have hpt_bd : ∀ p : (Fin N → ℝ) × (Fin N → ℝ),
        |∫ θ in (0 : ℝ)..(2 * Real.pi), F (rotatePair N θ p)| ≤ (39 * (D : ℝ)) * (8 * M) := by
      intro p
      have hbd := pointwise_circle_ibp_bound hε hM hD hrD f hf1 hsum hφ_diff hφ_bdd s p.1 p.2 ht0 ht1
      have heq_fn : ∀ θ : ℝ,
          deriv (fun τ => φ (fepsMap ε f ((rotatePair N τ (p.1, p.2)).1 + t • s))) θ *
          ((if eventG ε f D_U M (rotatePair N θ (p.1, p.2)).1 s then (1 : ℝ) else 0) *
            (∑ a, (rotatePair N θ (p.1, p.2)).2 a * projV ε f ((rotatePair N θ (p.1, p.2)).1 + t • s) s a) *
            (if |∑ a, (rotatePair N θ (p.1, p.2)).2 a * projV ε f ((rotatePair N θ (p.1, p.2)).1 + t • s) s a| ≤
                Real.sqrt (∑ a, (projV ε f ((rotatePair N θ (p.1, p.2)).1 + t • s) s a) ^ 2) then 1 else 0)) =
          F (rotatePair N θ p) := by
        intro θ
        rw [(hasDerivAt_ht_orbit ε f (hφ_diff.differentiable one_ne_zero) s p.1 p.2 t θ).deriv]
        simp only [F]; ring
      have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), F (rotatePair N θ p) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (fun τ => φ (fepsMap ε f ((rotatePair N τ (p.1, p.2)).1 + t • s))) θ *
            ((if eventG ε f D_U M (rotatePair N θ (p.1, p.2)).1 s then (1 : ℝ) else 0) *
              (∑ a, (rotatePair N θ (p.1, p.2)).2 a * projV ε f ((rotatePair N θ (p.1, p.2)).1 + t • s) s a) *
              (if |∑ a, (rotatePair N θ (p.1, p.2)).2 a * projV ε f ((rotatePair N θ (p.1, p.2)).1 + t • s) s a| ≤
                  Real.sqrt (∑ a, (projV ε f ((rotatePair N θ (p.1, p.2)).1 + t • s) s a) ^ 2) then 1 else 0)) :=
        intervalIntegral.integral_congr fun θ _ => (heq_fn θ).symm
      rw [hint_eq]
      exact hbd
    have habs_le : (2 * Real.pi) * |∫ p, F p ∂μP| ≤ (39 * (D : ℝ)) * (8 * M) := by
      rw [← abs_of_pos h2pi_pos, ← abs_mul, havg]
      calc |∫ p, (∫ θ in (0 : ℝ)..(2 * Real.pi), F (rotatePair N θ p)) ∂μP|
          ≤ ∫ p, |∫ θ in (0 : ℝ)..(2 * Real.pi), F (rotatePair N θ p)| ∂μP :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _p, ((39 * (D : ℝ)) * (8 * M)) ∂μP := by
            refine integral_mono ?_ (integrable_const _) hpt_bd
            exact (hF_prod_int.integral_prod_right).norm.congr (Filter.Eventually.of_forall fun p => by
              dsimp only [ν]; simp only [Real.norm_eq_abs, intervalIntegral.integral_of_le h2pi_pos.le])
        _ = (39 * (D : ℝ)) * (8 * M) := by simp
    have hdiv : |∫ p, F p ∂μP| ≤ (156 / Real.pi) * (D : ℝ) * M := by
      have h1 := (le_div_iff₀' h2pi_pos).mpr habs_le
      refine h1.trans_eq ?_
      field_simp [Real.pi_pos.ne']; ring
    calc |∫ p, F p ∂μP| ≤ (156 / Real.pi) * (D : ℝ) * M := hdiv
      _ = truncConst * ((156 / (Real.pi * truncConst)) * (D : ℝ) * M) := by
          field_simp [Real.pi_pos.ne', hc_pos.ne']
  · have hlt := circular_ibp_const_lt
    have hDM : 0 < (D : ℝ) * M := mul_pos hD_pos hM
    calc (156 / (Real.pi * truncConst)) * (D : ℝ) * M
        = (156 / (Real.pi * truncConst)) * ((D : ℝ) * M) := by ring
      _ < 250 * ((D : ℝ) * M) := mul_lt_mul_of_pos_right hlt hDM
      _ = 250 * (D : ℝ) * M := by ring

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
