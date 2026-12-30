import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.CompactContact
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.JacobianCrossing
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.SharpHighSNRCapacity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Lemma 2 (Smooth Contact Branch) and Theorem 2 (Crossing-Direction Inequality Without Extra Hypothesis)

Closes Handover Item 3:
- Proves `HasStrictFDerivAt` for the parametric Laplace functionals `L` and `L'` with respect
  to `(a, r, λ, z)` via `hasFDerivAt_integral_of_dominated_of_fderiv_le` and dominated
  convergence for continuity of the Fréchet derivative.
- **Lemma 2 (`contact_smooth_continuation`):** Applies the Inverse Function Theorem
  (`HasStrictFDerivAt.toOpenPartialHomeomorph`) to the augmented map
  `Ψ(a, r_tail, λ) = (Φ(a, r_tail, λ), λ)`, whose Jacobian is injective by
  `contact_jacobian_injective` and hence a `ContinuousLinearEquiv`, yielding:
  1. a locally unique smooth branch `λ ↦ (a_cont(λ), r_cont(λ))` solving
     the `2m - 1` contact equalities near `λ₀`;
  2. local Lipschitz stability `‖(a, r_tail) - branch(λ)‖ ≤ C * ‖Φ(a, r_tail, λ)‖` (used in
     Lemma 5).
- **Theorem 2 (`crossing_direction_lt_one_actual`):** Differentiates the dilated contact
  equalities along the smooth branch `branch` from Lemma 2 and invokes
  `crossing_direction_lt_one` to conclude `dr_m^{cont}/dλ < 1` at every boundary point
  `r_m = λ` without assuming the differentiated contact equations as a hypothesis.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators ContDiff

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Parameter Spaces and Parametric Contact Functionals -/

/-- Full parameter tuple `(a, r, λ, z)` for `paramLaplace`. -/
abbrev FullContactParam (m : ℕ) := ContactLaplaceParams m

/-- Reduced contact parameters `(a₁, ..., a_m, r₂, ..., r_m)` with `r₁ = 1` fixed. -/
abbrev ContactParams (m : ℕ) := (Fin m → ℝ) × (Fin (m - 1) → ℝ)

/-- Extract the coefficient vector `a : Fin m → ℝ` from `ContactParams m`. -/
def aOf {m : ℕ} (x : ContactParams m) : Fin m → ℝ := x.1

/-- Reconstruct the full rate vector `r : Fin m → ℝ` with `r 0 = 1` from `ContactParams m`. -/
def rOf {m : ℕ} (hm : 2 ≤ m) (x : ContactParams m) : Fin m → ℝ :=
  fun i => if h : i.1 = 0 then 1 else x.2 ⟨i.1 - 1, by omega⟩

/-- Pack `(a, r)` with `r 0 = 1` into `ContactParams m`. -/
def packContactParams {m : ℕ} (hm : 2 ≤ m) (a r : Fin m → ℝ) : ContactParams m :=
  (a, fun j => r ⟨j.1 + 1, by omega⟩)

lemma rOf_packContactParams {m : ℕ} (hm : 2 ≤ m) {a r : Fin m → ℝ}
    (hr0 : r ⟨0, by omega⟩ = 1) :
    rOf hm (packContactParams hm a r) = r := by
  ext i
  unfold rOf packContactParams
  split_ifs with h
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h
    rw [hi0, hr0]
  · dsimp; congr 1; exact Fin.ext (by dsimp; omega)

lemma rOf_zero {m : ℕ} (hm : 2 ≤ m) (x : ContactParams m) :
    rOf hm x ⟨0, by omega⟩ = 1 := by
  simp [rOf]

lemma rOf_succ {m : ℕ} (hm : 2 ≤ m) (x : ContactParams m) (j : Fin (m - 1)) :
    rOf hm x ⟨j.1 + 1, by omega⟩ = x.2 j := by
  simp [rOf]

/-- Parametric `k`-th `z`-derivative of `L`:
`paramLaplace k (a, r, λ, z) = ∫₀^∞ (-t)^k e^{-z t} U(a, r, λ, t) dt`. -/
noncomputable def paramLaplace (k : ℕ) {m : ℕ} (p : FullContactParam m) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (-t) ^ k * Real.exp (-p.2.2.2 * t) *
    contactIntegrand p.1 p.2.1 p.2.2.1 t

lemma paramLaplace_zero {m : ℕ} (a r : Fin m → ℝ) (lam z : ℝ) :
    paramLaplace 0 (a, r, lam, z) = contactLaplace a r lam z := by
  simp [paramLaplace, contactLaplace]

lemma paramLaplace_eq_iteratedDeriv (k : ℕ) {m : ℕ} [NeZero m] {a r : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (lam : ℝ) {z : ℝ} (hz : 0 < z) :
    paramLaplace k (a, r, lam, z) = iteratedDeriv k (contactLaplace a r lam) z := by
  have h := iteratedDeriv_laplace (V := contactIntegrand a r lam)
    (fun w hw => integrable_exp_contactIntegrand ha lam hw) k hz
  unfold contactLaplace paramLaplace
  rw [h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [show (-t) ^ k = (-1 : ℝ) ^ k * t ^ k by rw [← mul_pow]; ring_nf]; ring

lemma paramLaplace_one {m : ℕ} [NeZero m] {a r : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (lam : ℝ) {z : ℝ} (hz : 0 < z) :
    paramLaplace 1 (a, r, lam, z) = deriv (contactLaplace a r lam) z := by
  rw [paramLaplace_eq_iteratedDeriv 1 ha lam hz, iteratedDeriv_one]

/-- The `(2m - 1)`-dimensional contact map
`Φ(a, r_tail, λ) = (L(r₀), ..., L(r_{m-1}), L'(r₁), ..., L'(r_{m-1}))`. -/
noncomputable def contactMap {m : ℕ} (hm : 2 ≤ m) (p : ContactParams m × ℝ) : ContactParams m :=
  (fun i => contactLaplace (aOf p.1) (rOf hm p.1) p.2 (rOf hm p.1 i),
   fun j => deriv (contactLaplace (aOf p.1) (rOf hm p.1) p.2) (p.1.2 j))

/-- The augmented map `Ψ(x, λ) = (Φ(x, λ), λ)` used for the Inverse Function Theorem. -/
noncomputable def augmentedContactMap {m : ℕ} (hm : 2 ≤ m) (p : ContactParams m × ℝ) :
    ContactParams m × ℝ :=
  (contactMap hm p, p.2)

/-! ### Pointwise Derivative and Dominated Integrability for `paramLaplace` -/

/-- Pointwise Fréchet derivative of `p ↦ (-t)^k e^{-z t} U(a, r, λ, t)` at `p` for fixed `t > 0`. -/
noncomputable def paramIntegrandFDeriv (k : ℕ) {m : ℕ} (p : FullContactParam m) (t : ℝ) :
    FullContactParam m →L[ℝ] ℝ :=
  let a := p.1
  let r := p.2.1
  let lam := p.2.2.1
  let z := p.2.2.2
  let w := (-t) ^ k * Real.exp (-z * t)
  let F := exponentialMixture a r t
  let U := contactIntegrand a r lam t
  LinearMap.toContinuousLinearMap
    { toFun := fun dp =>
        w * ((∑ i, (dp.1 i - a i * dp.2.1 i * t) * Real.exp (-r i * t)) / F +
          dp.2.2.1 * t - dp.2.2.2 * t * U)
      map_add' := fun d₁ d₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        have hsum : ∑ i, ((d₁.1 i + d₂.1 i) - a i * (d₁.2.1 i + d₂.2.1 i) * t) * Real.exp (-r i * t) =
            (∑ i, (d₁.1 i - a i * d₁.2.1 i * t) * Real.exp (-r i * t)) +
            (∑ i, (d₂.1 i - a i * d₂.2.1 i * t) * Real.exp (-r i * t)) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum]; ring
      map_smul' := fun c d => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : ∑ i, (c * d.1 i - a i * (c * d.2.1 i) * t) * Real.exp (-r i * t) =
            c * ∑ i, (d.1 i - a i * d.2.1 i * t) * Real.exp (-r i * t) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum]; ring }

lemma hasFDerivAt_paramIntegrand (k : ℕ) {m : ℕ} [NeZero m] {p : FullContactParam m}
    (ha : ∀ i, 0 < p.1 i) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt
      (fun q : FullContactParam m =>
        (-t) ^ k * Real.exp (-q.2.2.2 * t) * contactIntegrand q.1 q.2.1 q.2.2.1 t)
      (paramIntegrandFDeriv k p t) p := by
  let a := p.1; let r := p.2.1; let lam := p.2.2.1; let z := p.2.2.2
  have hF_pos : 0 < exponentialMixture a r t := exponentialMixture_pos ha t
  -- Derivative of q ↦ exponentialMixture q.1 q.2.1 t
  have hF_fd : HasFDerivAt (fun q : FullContactParam m => exponentialMixture q.1 q.2.1 t)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun dp => ∑ i, (dp.1 i - a i * dp.2.1 i * t) * Real.exp (-r i * t)
           map_add' := fun d₁ d₂ => by
             simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
             rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
           map_smul' := fun c d => by
             simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
             rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring } :
          FullContactParam m →ₗ[ℝ] ℝ)) p := by
    have hterm : ∀ i : Fin m, HasFDerivAt
        (fun q : FullContactParam m => q.1 i * Real.exp (-q.2.1 i * t))
        ((Real.exp (-r i * t)) • ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))) +
         (a i * (Real.exp (-r i * t) * (-t))) •
           ((ContinuousLinearMap.proj (R := ℝ) i).comp ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))))) p := by
      intro i
      have h1 : HasFDerivAt (fun q : FullContactParam m => q.1 i)
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))) p :=
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))).hasFDerivAt
      have h2 : HasFDerivAt (fun q : FullContactParam m => q.2.1 i)
          ((ContinuousLinearMap.proj (R := ℝ) i).comp ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))) p :=
        ((ContinuousLinearMap.proj (R := ℝ) i).comp ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))).hasFDerivAt
      have h3 : HasFDerivAt (fun q : FullContactParam m => -q.2.1 i * t)
          ((-t) • ((ContinuousLinearMap.proj (R := ℝ) i).comp ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))))) p := by
        convert (h2.neg.mul_const t) using 1
        apply ContinuousLinearMap.ext; intro dp; simp
      have h4 : HasFDerivAt (fun q : FullContactParam m => Real.exp (-q.2.1 i * t))
          ((Real.exp (-r i * t) * (-t)) •
            ((ContinuousLinearMap.proj (R := ℝ) i).comp ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))))) p := by
        convert h3.exp using 1
        apply ContinuousLinearMap.ext; intro dp; simp [r]; ring
      convert h1.mul h4 using 1
      apply ContinuousLinearMap.ext; intro dp; simp [a, r]; ring
    convert HasFDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => hterm i) using 1
    · ext q; rfl
    · apply ContinuousLinearMap.ext; intro dp
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => by ring
  -- Derivative of q ↦ contactIntegrand q.1 q.2.1 q.2.2.1 t = log(t * F) + lam * t
  have hU_fd : HasFDerivAt (fun q : FullContactParam m => contactIntegrand q.1 q.2.1 q.2.2.1 t)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun dp =>
             (∑ i, (dp.1 i - a i * dp.2.1 i * t) * Real.exp (-r i * t)) / exponentialMixture a r t +
               dp.2.2.1 * t
           map_add' := fun d₁ d₂ => by
             simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
             have hsum : ∑ i, ((d₁.1 i + d₂.1 i) - a i * (d₁.2.1 i + d₂.2.1 i) * t) * Real.exp (-r i * t) =
                 (∑ i, (d₁.1 i - a i * d₁.2.1 i * t) * Real.exp (-r i * t)) +
                 (∑ i, (d₂.1 i - a i * d₂.2.1 i * t) * Real.exp (-r i * t)) := by
               rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
             rw [hsum]; ring
           map_smul' := fun c d => by
             simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
             have hsum : ∑ i, (c * d.1 i - a i * (c * d.2.1 i) * t) * Real.exp (-r i * t) =
                 c * ∑ i, (d.1 i - a i * d.2.1 i * t) * Real.exp (-r i * t) := by
               rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
             rw [hsum]; ring } : FullContactParam m →ₗ[ℝ] ℝ)) p := by
    have hlog : HasFDerivAt (fun q : FullContactParam m => Real.log (t * exponentialMixture q.1 q.2.1 t))
        ((t * exponentialMixture a r t)⁻¹ • (t • _)) p :=
      (hF_fd.const_mul t).log (mul_pos ht hF_pos).ne'
    have hlam : HasFDerivAt (fun q : FullContactParam m => q.2.2.1 * t)
        (t • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))))) p := by
      have hproj : HasFDerivAt (fun q : FullContactParam m => q.2.2.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))).hasFDerivAt
      convert hproj.mul_const t using 1
    convert hlog.add hlam using 1
    · ext q; rfl
    · apply ContinuousLinearMap.ext; intro dp
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      dsimp [a, r]
      rw [mul_inv, show t⁻¹ * (exponentialMixture p.1 p.2.1 t)⁻¹ *
          (t * ∑ i, (dp.1 i - p.1 i * dp.2.1 i * t) * Real.exp (-p.2.1 i * t)) =
          (t⁻¹ * t) * ((∑ i, (dp.1 i - p.1 i * dp.2.1 i * t) * Real.exp (-p.2.1 i * t)) /
            exponentialMixture p.1 p.2.1 t) by rw [div_eq_inv_mul]; ring,
        inv_mul_cancel₀ ht.ne', one_mul]
      ring
  -- Derivative of q ↦ (-t)^k * exp(-q.2.2.2 * t)
  have hw_fd : HasFDerivAt (fun q : FullContactParam m => (-t) ^ k * Real.exp (-q.2.2.2 * t))
      (((-t) ^ k * Real.exp (-z * t) * (-t)) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))))) p := by
    have hz : HasFDerivAt (fun q : FullContactParam m => q.2.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))) p :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))).hasFDerivAt
    have h1 : HasFDerivAt (fun q : FullContactParam m => -q.2.2.2 * t)
        ((-t) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))))) p := by
      convert (hz.neg.mul_const t) using 1
      apply ContinuousLinearMap.ext; intro dp; simp
    convert (h1.exp.const_mul ((-t) ^ k)) using 1
    apply ContinuousLinearMap.ext; intro dp; simp [z]; ring
  convert hw_fd.mul hU_fd using 1
  apply ContinuousLinearMap.ext; intro dp
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
    paramIntegrandFDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- Uniform dominating bound for `‖paramIntegrandFDeriv k q t‖` on a small ball around `p₀`. -/
lemma paramIntegrandFDeriv_bound (k : ℕ) {m : ℕ} [NeZero m] {p₀ : FullContactParam m}
    (ha₀ : ∀ i, 0 < p₀.1 i) (hz₀ : 0 < p₀.2.2.2) :
    ∃ δ > 0, ∃ bound : ℝ → ℝ,
      IntegrableOn bound (Ioi (0 : ℝ)) ∧
      (∀ q ∈ Metric.ball p₀ δ, (∀ i, 0 < q.1 i) ∧ 0 < q.2.2.2) ∧
      (∀ q ∈ Metric.ball p₀ δ, ∀ t > 0, ‖paramIntegrandFDeriv k q t‖ ≤ bound t) := by
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ p₀.1 Finset.univ_nonempty
  let a_min := p₀.1 i_min / 2
  have ha_min : 0 < a_min := half_pos (ha₀ i_min)
  let δ := min a_min (p₀.2.2.2 / 2)
  have hδ : 0 < δ := lt_min ha_min (half_pos hz₀)
  let a_max := (∑ i, p₀.1 i) + (m : ℝ) * δ + 1
  have ha_max : 0 < a_max := by
    have : 0 ≤ ∑ i, p₀.1 i := Finset.sum_nonneg fun i _ => (ha₀ i).le
    positivity
  let r_max := (∑ i, |p₀.2.1 i|) + (m : ℝ) * δ + 1
  let lam_max := |p₀.2.2.1| + δ + 1
  let z_min := p₀.2.2.2 / 2
  have hz_min : 0 < z_min := half_pos hz₀
  let C_U := |Real.log a_min| + |Real.log a_max| + r_max + lam_max + 1
  let C_op := (m : ℝ) / a_min + (m : ℝ) + 1 + C_U
  let bound : ℝ → ℝ := fun t => C_op * (t ^ k * (1 + t + t * |Real.log t| + t ^ 2) * Real.exp (-z_min * t))
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-z_min * t)) (Ioi (0 : ℝ)) :=
      integrable_pow_mul_exp_rate k hz_min
    have h2 : IntegrableOn (fun t : ℝ => t ^ (k + 1) * Real.exp (-z_min * t)) (Ioi (0 : ℝ)) :=
      integrable_pow_mul_exp_rate (k + 1) hz_min
    have h3 : IntegrableOn (fun t : ℝ => t ^ (k + 2) * Real.exp (-z_min * t)) (Ioi (0 : ℝ)) :=
      integrable_pow_mul_exp_rate (k + 2) hz_min
    have h4 : IntegrableOn (fun t : ℝ => t ^ (k + 1) * Real.exp (-z_min * t) * |Real.log t|) (Ioi (0 : ℝ)) := by
      -- Bound t^{k+1} e^{-(z_min/2) t} ≤ C_k, and e^{-(z_min/2) t} |log t| is integrable!
      have hhalf := integrable_abs_log_exp_rate (half_pos hz_min)
      have hmeas : Measurable (fun t : ℝ => t ^ (k + 1) * Real.exp (-z_min * t) * |Real.log t|) := by fun_prop
      have htend : Tendsto (fun t : ℝ => t ^ (k + 1) * Real.exp (-(z_min / 2) * t)) atTop (𝓝 0) := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
          (tendsto_id.const_mul_atTop (half_pos hz_min))
        have hs := h.const_mul ((z_min / 2) ^ (k + 1))⁻¹
        rw [mul_zero] at hs
        refine hs.congr fun t => ?_
        dsimp; rw [mul_pow, ← mul_assoc, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero (k + 1) (half_pos hz_min).ne'), one_mul, neg_mul]
      obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
      obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (show ContinuousOn (fun t : ℝ => t ^ (k + 1) * Real.exp (-(z_min / 2) * t)) (Icc 0 (max M 1)) by fun_prop)
      refine (hhalf.const_mul (max (max C₀ 1) 1)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hsplit : t ^ (k + 1) * Real.exp (-z_min * t) * |Real.log t| =
          (t ^ (k + 1) * Real.exp (-(z_min / 2) * t)) * (Real.exp (-(z_min / 2) * t) * |Real.log t|) := by
        rw [show -z_min * t = -(z_min / 2) * t + -(z_min / 2) * t by ring, Real.exp_add]; ring
      rw [hsplit, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht'.le _) (Real.exp_nonneg _))
        (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)))]
      have hle : t ^ (k + 1) * Real.exp (-(z_min / 2) * t) ≤ max (max C₀ 1) 1 := by
        by_cases htM : t ≤ max M 1
        · have h' := hC₀ t ⟨ht'.le, htM⟩
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht'.le _) (Real.exp_nonneg _))] at h'
          exact h'.trans (le_trans (le_max_left _ _) (le_max_left _ _))
        · push Not at htM
          exact (hM t (le_trans (le_max_left M 1) htM.le)).le.trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
    have heq : bound = fun t => C_op * ((t ^ k * Real.exp (-z_min * t) + t ^ (k + 1) * Real.exp (-z_min * t)) +
        (t ^ (k + 1) * Real.exp (-z_min * t) * |Real.log t| + t ^ (k + 2) * Real.exp (-z_min * t))) := by
      ext t; dsimp [bound]; ring
    rw [heq]; exact ((h1.add h2).add (h4.add h3)).const_mul C_op
  have hball_pos : ∀ q ∈ Metric.ball p₀ δ, (∀ i, a_min ≤ q.1 i) ∧ z_min ≤ q.2.2.2 ∧
      (∀ i, |q.2.1 i| ≤ r_max) ∧ |q.2.2.1| ≤ lam_max ∧ (∑ i, q.1 i) ≤ a_max := by
    intro q hq
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
    obtain ⟨hq1, hq2⟩ := hq
    rw [Prod.dist_eq, max_lt_iff] at hq2
    obtain ⟨hq21, hq22⟩ := hq2
    rw [Prod.dist_eq, max_lt_iff] at hq22
    obtain ⟨hqlam, hqz⟩ := hq22
    have ha_ge : ∀ i, a_min ≤ q.1 i := fun i => by
      have h1 : dist (q.1 i) (p₀.1 i) < δ := lt_of_le_of_lt (dist_le_pi_dist q.1 p₀.1 i) hq1
      rw [Real.dist_eq, abs_lt] at h1
      have h2 : p₀.1 i_min ≤ p₀.1 i := hi_min i (Finset.mem_univ i)
      have h3 : δ ≤ a_min := min_le_left _ _
      dsimp [a_min] at *; linarith
    have hz_ge : z_min ≤ q.2.2.2 := by
      rw [Real.dist_eq, abs_lt] at hqz
      have h3 : δ ≤ p₀.2.2.2 / 2 := min_le_right _ _
      dsimp [z_min]; linarith
    have hr_le : ∀ i, |q.2.1 i| ≤ r_max := fun i => by
      have h1 : dist (q.2.1 i) (p₀.2.1 i) < δ := lt_of_le_of_lt (dist_le_pi_dist q.2.1 p₀.2.1 i) hq21
      rw [Real.dist_eq, abs_lt] at h1
      have h2 : |p₀.2.1 i| ≤ ∑ j, |p₀.2.1 j| :=
        Finset.single_le_sum (f := fun j => |p₀.2.1 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have h3 : |q.2.1 i| ≤ |p₀.2.1 i| + δ := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le (p₀.2.1 i), le_abs_self (p₀.2.1 i)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
      dsimp [r_max]; nlinarith
    have hlam_le : |q.2.2.1| ≤ lam_max := by
      rw [Real.dist_eq, abs_lt] at hqlam
      have : |q.2.2.1| ≤ |p₀.2.2.1| + δ := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le p₀.2.2.1, le_abs_self p₀.2.2.1]
      dsimp [lam_max]; linarith
    have ha_sum : ∑ i, q.1 i ≤ a_max := by
      have hle : ∀ i, q.1 i ≤ p₀.1 i + δ := fun i => by
        have h1 : dist (q.1 i) (p₀.1 i) < δ := lt_of_le_of_lt (dist_le_pi_dist q.1 p₀.1 i) hq1
        rw [Real.dist_eq, abs_lt] at h1; linarith
      calc ∑ i, q.1 i ≤ ∑ i, (p₀.1 i + δ) := Finset.sum_le_sum fun i _ => hle i
        _ = (∑ i, p₀.1 i) + (m : ℝ) * δ := by simp [Finset.sum_add_distrib]
        _ ≤ a_max := by dsimp [a_max]; linarith
    exact ⟨ha_ge, hz_ge, hr_le, hlam_le, ha_sum⟩
  refine ⟨δ, hδ, bound, hbound_int, fun q hq => ⟨fun i => lt_of_lt_of_le ha_min ((hball_pos q hq).1 i),
      lt_of_lt_of_le hz_min (hball_pos q hq).2.1⟩, fun q hq t ht => ?_⟩
  obtain ⟨ha_ge, hz_ge, hr_le, hlam_le, ha_sum⟩ := hball_pos q hq
  have hqa_pos : ∀ i, 0 < q.1 i := fun i => lt_of_lt_of_le ha_min (ha_ge i)
  have hF_pos : 0 < exponentialMixture q.1 q.2.1 t := exponentialMixture_pos hqa_pos t
  -- Bound |U(q, t)| ≤ |log t| + C_U * (1 + t)
  have hU_abs : |contactIntegrand q.1 q.2.1 q.2.2.1 t| ≤ |Real.log t| + C_U * (1 + t) := by
    unfold contactIntegrand
    rw [Real.log_mul ht.ne' hF_pos.ne']
    have hF_lo : a_min * Real.exp (-r_max * t) ≤ exponentialMixture q.1 q.2.1 t := by
      let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
      calc a_min * Real.exp (-r_max * t)
          ≤ q.1 i0 * Real.exp (-q.2.1 i0 * t) :=
            mul_le_mul (ha_ge i0) (Real.exp_le_exp.mpr (by nlinarith [le_abs_self (q.2.1 i0), hr_le i0]))
              (Real.exp_nonneg _) (hqa_pos i0).le
        _ ≤ exponentialMixture q.1 q.2.1 t :=
            Finset.single_le_sum (f := fun i => q.1 i * Real.exp (-q.2.1 i * t))
              (fun i _ => mul_nonneg (hqa_pos i).le (Real.exp_nonneg _)) (Finset.mem_univ i0)
    have hF_hi : exponentialMixture q.1 q.2.1 t ≤ a_max * Real.exp (r_max * t) := by
      unfold exponentialMixture
      calc ∑ i, q.1 i * Real.exp (-q.2.1 i * t)
          ≤ ∑ i, q.1 i * Real.exp (r_max * t) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [neg_abs_le (q.2.1 i), hr_le i]))
              (hqa_pos i).le
        _ = (∑ i, q.1 i) * Real.exp (r_max * t) := (Finset.sum_mul _ _ _).symm
        _ ≤ a_max * Real.exp (r_max * t) := mul_le_mul_of_nonneg_right ha_sum (Real.exp_nonneg _)
    have hlogF_lo : Real.log a_min - r_max * t ≤ Real.log (exponentialMixture q.1 q.2.1 t) := by
      have h1 := Real.log_le_log (mul_pos ha_min (Real.exp_pos _)) hF_lo
      rw [Real.log_mul ha_min.ne' (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
    have hlogF_hi : Real.log (exponentialMixture q.1 q.2.1 t) ≤ Real.log a_max + r_max * t := by
      have h1 := Real.log_le_log hF_pos hF_hi
      rw [Real.log_mul ha_max.ne' (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
    have hlogF_abs : |Real.log (exponentialMixture q.1 q.2.1 t)| ≤
        |Real.log a_min| + |Real.log a_max| + r_max * t := by
      rw [abs_le]; constructor
      · linarith [neg_abs_le (Real.log a_min), abs_nonneg (Real.log a_max)]
      · linarith [le_abs_self (Real.log a_max), abs_nonneg (Real.log a_min)]
    have htri : |Real.log t + Real.log (exponentialMixture q.1 q.2.1 t) + q.2.2.1 * t| ≤
        |Real.log t| + |Real.log (exponentialMixture q.1 q.2.1 t)| + |q.2.2.1| * t := by
      have h1 := abs_add_le (Real.log t + Real.log (exponentialMixture q.1 q.2.1 t)) (q.2.2.1 * t)
      have h2 := abs_add_le (Real.log t) (Real.log (exponentialMixture q.1 q.2.1 t))
      rw [abs_mul, abs_of_pos ht] at h1; linarith
    have hr_nn : 0 ≤ r_max := by
      have : 0 ≤ ∑ i, |p₀.2.1 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      positivity
    have hlam_nn : 0 ≤ lam_max := by positivity
    dsimp [C_U]
    nlinarith [abs_nonneg (Real.log a_min), abs_nonneg (Real.log a_max)]
  -- Operator norm bound via opNorm_le_bound
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    dsimp [bound]
    have hCop : 0 ≤ C_op := by
      have hCU : 0 ≤ C_U := by
        have : 0 ≤ ∑ i, |p₀.2.1 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
        positivity
      positivity
    positivity) fun dp => ?_
  have hda : ∀ i, |dp.1 i| ≤ ‖dp‖ := fun i =>
    (norm_le_pi_norm dp.1 i).trans (le_max_left _ _)
  have hdr : ∀ i, |dp.2.1 i| ≤ ‖dp‖ := fun i =>
    (norm_le_pi_norm dp.2.1 i).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hdlam : |dp.2.2.1| ≤ ‖dp‖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hdz : |dp.2.2.2| ≤ ‖dp‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Bound the bracketed sum inside paramIntegrandFDeriv
  have hsum_le : |(∑ i, (dp.1 i - q.1 i * dp.2.1 i * t) * Real.exp (-q.2.1 i * t)) /
      exponentialMixture q.1 q.2.1 t| ≤ ((m : ℝ) / a_min + (m : ℝ) * t) * ‖dp‖ := by
    rw [abs_div, abs_of_pos hF_pos, div_le_iff₀ hF_pos]
    calc |∑ i, (dp.1 i - q.1 i * dp.2.1 i * t) * Real.exp (-q.2.1 i * t)|
        ≤ ∑ i, |(dp.1 i - q.1 i * dp.2.1 i * t) * Real.exp (-q.2.1 i * t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (‖dp‖ / a_min + ‖dp‖ * t) * (q.1 i * Real.exp (-q.2.1 i * t)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 : |dp.1 i - q.1 i * dp.2.1 i * t| ≤ |dp.1 i| + q.1 i * |dp.2.1 i| * t := by
            have := abs_sub (dp.1 i) (q.1 i * dp.2.1 i * t)
            rw [abs_mul, abs_mul, abs_of_pos (hqa_pos i), abs_of_pos ht] at this; exact this
          have h2 : |dp.1 i| ≤ (‖dp‖ / a_min) * q.1 i := by
            rw [div_mul_eq_mul_div, le_div_iff₀ ha_min]
            calc |dp.1 i| * a_min ≤ ‖dp‖ * a_min := mul_le_mul_of_nonneg_right (hda i) ha_min.le
              _ ≤ ‖dp‖ * q.1 i := mul_le_mul_of_nonneg_left (ha_ge i) (norm_nonneg _)
          have h3 : q.1 i * |dp.2.1 i| * t ≤ (‖dp‖ * t) * q.1 i := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdr i) (hqa_pos i).le) ht.le
            linarith
          have h4 : |dp.1 i - q.1 i * dp.2.1 i * t| ≤ (‖dp‖ / a_min + ‖dp‖ * t) * q.1 i := by linarith
          have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg (-q.2.1 i * t))
          linarith
      _ = (‖dp‖ / a_min + ‖dp‖ * t) * exponentialMixture q.1 q.2.1 t := by
          unfold exponentialMixture; rw [Finset.mul_sum]
      _ ≤ ((m : ℝ) / a_min + (m : ℝ) * t) * ‖dp‖ * exponentialMixture q.1 q.2.1 t := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
          have h1 : ‖dp‖ / a_min ≤ (m : ℝ) / a_min * ‖dp‖ := by
            rw [div_mul_eq_mul_div, mul_comm (m : ℝ)]
            exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) hm1) ha_min.le
          have h2 : ‖dp‖ * t ≤ (m : ℝ) * t * ‖dp‖ := by
            have := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (norm_nonneg dp) ht.le)
            linarith
          exact mul_le_mul_of_nonneg_right (by linarith) hF_pos.le
  -- Combine all terms of paramIntegrandFDeriv k q t dp
  simp only [paramIntegrandFDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos ht,
    abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-q.2.2.2 * t) ≤ Real.exp (-z_min * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hinner : |(∑ i, (dp.1 i - q.1 i * dp.2.1 i * t) * Real.exp (-q.2.1 i * t)) /
      exponentialMixture q.1 q.2.1 t + dp.2.2.1 * t - dp.2.2.2 * t * contactIntegrand q.1 q.2.1 q.2.2.1 t| ≤
      C_op * (1 + t + t * |Real.log t| + t ^ 2) * ‖dp‖ := by
    have htri : |(∑ i, (dp.1 i - q.1 i * dp.2.1 i * t) * Real.exp (-q.2.1 i * t)) /
        exponentialMixture q.1 q.2.1 t + dp.2.2.1 * t - dp.2.2.2 * t * contactIntegrand q.1 q.2.1 q.2.2.1 t| ≤
        |(∑ i, (dp.1 i - q.1 i * dp.2.1 i * t) * Real.exp (-q.2.1 i * t)) /
          exponentialMixture q.1 q.2.1 t| + |dp.2.2.1| * t +
          |dp.2.2.2| * t * |contactIntegrand q.1 q.2.1 q.2.2.1 t| := by
      have h1 := abs_sub ((∑ i, (dp.1 i - q.1 i * dp.2.1 i * t) * Real.exp (-q.2.1 i * t)) /
        exponentialMixture q.1 q.2.1 t + dp.2.2.1 * t) (dp.2.2.2 * t * contactIntegrand q.1 q.2.1 q.2.2.1 t)
      have h2 := abs_add_le ((∑ i, (dp.1 i - q.1 i * dp.2.1 i * t) * Real.exp (-q.2.1 i * t)) /
        exponentialMixture q.1 q.2.1 t) (dp.2.2.1 * t)
      rw [abs_mul, abs_mul, abs_of_pos ht] at h1
      rw [abs_mul, abs_of_pos ht] at h2
      linarith
    have hterm2 : |dp.2.2.1| * t ≤ ‖dp‖ * t := mul_le_mul_of_nonneg_right hdlam ht.le
    have hterm3 : |dp.2.2.2| * t * |contactIntegrand q.1 q.2.1 q.2.2.1 t| ≤
        ‖dp‖ * t * (|Real.log t| + C_U * (1 + t)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdz ht.le) hU_abs (abs_nonneg _) (mul_nonneg (norm_nonneg _) ht.le)
    have hCU_nn : 0 ≤ C_U := by
      have : 0 ≤ ∑ i, |p₀.2.1 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      positivity
    have h1 : ((m : ℝ) / a_min + (m : ℝ) * t) + t + t * (|Real.log t| + C_U * (1 + t)) ≤
        C_op * (1 + t + t * |Real.log t| + t ^ 2) := by
      have hma_nn : 0 ≤ (m : ℝ) / a_min := div_nonneg (Nat.cast_nonneg m) ha_min.le
      have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have hCop_ge1 : 1 ≤ C_op := by dsimp [C_op]; linarith
      have hCop_ge_ma : (m : ℝ) / a_min ≤ C_op := by dsimp [C_op]; linarith
      have hCop_ge_m1CU : (m : ℝ) + 1 + C_U ≤ C_op := by dsimp [C_op]; linarith
      have hCop_ge_CU : C_U ≤ C_op := by dsimp [C_op]; linarith
      have ht1 : ((m : ℝ) + 1 + C_U) * t ≤ C_op * t := mul_le_mul_of_nonneg_right hCop_ge_m1CU ht.le
      have ht2 : t * |Real.log t| ≤ C_op * (t * |Real.log t|) :=
        le_mul_of_one_le_left (mul_nonneg ht.le (abs_nonneg _)) hCop_ge1
      have ht3 : C_U * t ^ 2 ≤ C_op * t ^ 2 := mul_le_mul_of_nonneg_right hCop_ge_CU (sq_nonneg t)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg dp)
    linarith
  calc t ^ k * Real.exp (-q.2.2.2 * t) *
        |(∑ i, (dp.1 i - q.1 i * dp.2.1 i * t) * Real.exp (-q.2.1 i * t)) /
          exponentialMixture q.1 q.2.1 t + dp.2.2.1 * t -
          dp.2.2.2 * t * contactIntegrand q.1 q.2.1 q.2.2.1 t|
      ≤ t ^ k * Real.exp (-z_min * t) * (C_op * (1 + t + t * |Real.log t| + t ^ 2) * ‖dp‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg ht.le k)) hinner
          (abs_nonneg _) (mul_nonneg (pow_nonneg ht.le k) (Real.exp_nonneg _))
    _ = bound t * ‖dp‖ := by dsimp [bound]; ring

/-- Integral Fréchet derivative `D (paramLaplace k) p`. -/
noncomputable def paramLaplaceFDeriv (k : ℕ) {m : ℕ} (p : FullContactParam m) :
    FullContactParam m →L[ℝ] ℝ :=
  ∫ t in Ioi (0 : ℝ), paramIntegrandFDeriv k p t

private lemma continuousAt_finset_sum' {α E ι : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {s : Finset ι} {f : ι → α → E} {x : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∑ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have h1 : ContinuousAt (f a) x := hf a (Finset.mem_insert_self a s)
    have h2 : ContinuousAt (fun b => ∑ i ∈ s, f i b) x :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun b => ∑ i ∈ insert a s, f i b) = fun b => f a b + ∑ i ∈ s, f i b := by
      funext b; exact Finset.sum_insert ha
    rw [hsum]; exact h1.add h2

private lemma paramIntegrandFDeriv_eq_sum (k : ℕ) {m : ℕ} (q : FullContactParam m) (s : ℝ) :
    paramIntegrandFDeriv k q s =
      (∑ i : Fin m,
        ((-s) ^ k * Real.exp (-q.2.2.2 * s) * Real.exp (-q.2.1 i * s) / exponentialMixture q.1 q.2.1 s) •
          ((ContinuousLinearMap.proj (R := ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))) +
      (∑ i : Fin m,
        ((-s) ^ k * Real.exp (-q.2.2.2 * s) * (-q.1 i * s * Real.exp (-q.2.1 i * s)) / exponentialMixture q.1 q.2.1 s) •
          ((ContinuousLinearMap.proj (R := ℝ) i).comp
            ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (ℝ × ℝ)).comp
              (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))))) +
      ((-s) ^ k * Real.exp (-q.2.2.2 * s) * s) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))) +
      ((-s) ^ k * Real.exp (-q.2.2.2 * s) * (-s * contactIntegrand q.1 q.2.1 q.2.2.1 s)) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))) := by
  apply ContinuousLinearMap.ext; intro dp
  simp only [paramIntegrandFDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [mul_sub, mul_add, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum : ∑ i, (-s) ^ k * Real.exp (-q.2.2.2 * s) *
      ((dp.1 i - q.1 i * dp.2.1 i * s) * Real.exp (-q.2.1 i * s) / exponentialMixture q.1 q.2.1 s) =
      ∑ i, ((-s) ^ k * Real.exp (-q.2.2.2 * s) * Real.exp (-q.2.1 i * s) / exponentialMixture q.1 q.2.1 s * dp.1 i +
        (-s) ^ k * Real.exp (-q.2.2.2 * s) * (-q.1 i * s * Real.exp (-q.2.1 i * s)) / exponentialMixture q.1 q.2.1 s * dp.2.1 i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]; ring

/-- Helper: `t ↦ paramIntegrandFDeriv k q t` is continuous on `(0, ∞)` whenever `q.1 > 0`. -/
private lemma continuousOn_paramIntegrandFDeriv (k : ℕ) {m : ℕ} [NeZero m]
    {q : FullContactParam m} (hq : ∀ i, 0 < q.1 i) :
    ContinuousOn (fun t => paramIntegrandFDeriv k q t) (Ioi (0 : ℝ)) := by
  intro t ht
  rw [continuousWithinAt_iff_continuousAt (isOpen_Ioi.mem_nhds ht)]
  have hfun : (fun s => paramIntegrandFDeriv k q s) = fun s =>
      (∑ i : Fin m,
        ((-s) ^ k * Real.exp (-q.2.2.2 * s) * Real.exp (-q.2.1 i * s) / exponentialMixture q.1 q.2.1 s) •
          ((ContinuousLinearMap.proj (R := ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))) +
      (∑ i : Fin m,
        ((-s) ^ k * Real.exp (-q.2.2.2 * s) * (-q.1 i * s * Real.exp (-q.2.1 i * s)) / exponentialMixture q.1 q.2.1 s) •
          ((ContinuousLinearMap.proj (R := ℝ) i).comp
            ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (ℝ × ℝ)).comp
              (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))))) +
      ((-s) ^ k * Real.exp (-q.2.2.2 * s) * s) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))) +
      ((-s) ^ k * Real.exp (-q.2.2.2 * s) * (-s * contactIntegrand q.1 q.2.1 q.2.2.1 s)) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))) :=
    funext (paramIntegrandFDeriv_eq_sum k q)
  rw [hfun]
  have hF_cont : ContinuousAt (exponentialMixture q.1 q.2.1) t :=
    (by unfold exponentialMixture; fun_prop : Continuous (exponentialMixture q.1 q.2.1)).continuousAt
  have hF_ne : exponentialMixture q.1 q.2.1 t ≠ 0 := (exponentialMixture_pos hq t).ne'
  have hU_cont : ContinuousAt (contactIntegrand q.1 q.2.1 q.2.2.1) t := by
    unfold contactIntegrand
    exact ((continuousAt_id.mul hF_cont).log (mul_pos ht (exponentialMixture_pos hq t)).ne').add
      (continuousAt_const.mul continuousAt_id)
  have hbase : ContinuousAt (fun s : ℝ => (-s) ^ k * Real.exp (-q.2.2.2 * s)) t :=
    (by fun_prop : Continuous (fun s : ℝ => (-s) ^ k * Real.exp (-q.2.2.2 * s))).continuousAt
  have h1 : ContinuousAt (fun s => ∑ i : Fin m,
      ((-s) ^ k * Real.exp (-q.2.2.2 * s) * Real.exp (-q.2.1 i * s) / exponentialMixture q.1 q.2.1 s) •
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ)))) t :=
    continuousAt_finset_sum' fun i _ =>
      ((hbase.mul (by fun_prop : Continuous (fun s : ℝ => Real.exp (-q.2.1 i * s))).continuousAt).div
        hF_cont hF_ne).smul continuousAt_const
  have h2 : ContinuousAt (fun s => ∑ i : Fin m,
      ((-s) ^ k * Real.exp (-q.2.2.2 * s) * (-q.1 i * s * Real.exp (-q.2.1 i * s)) / exponentialMixture q.1 q.2.1 s) •
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))))) t :=
    continuousAt_finset_sum' fun i _ =>
      ((hbase.mul (by fun_prop : Continuous (fun s : ℝ => -q.1 i * s * Real.exp (-q.2.1 i * s))).continuousAt).div
        hF_cont hF_ne).smul continuousAt_const
  have h3 : ContinuousAt (fun s => ((-s) ^ k * Real.exp (-q.2.2.2 * s) * s) •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))))) t :=
    (hbase.mul continuousAt_id).smul continuousAt_const
  have h4 : ContinuousAt (fun s => ((-s) ^ k * Real.exp (-q.2.2.2 * s) * (-s * contactIntegrand q.1 q.2.1 q.2.2.1 s)) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ × ℝ))))) t :=
    (hbase.mul (continuousAt_id.neg.mul hU_cont)).smul continuousAt_const
  exact ((h1.add h2).add h3).add h4

/-- `paramLaplace k` has strict Fréchet derivative `paramLaplaceFDeriv k p₀` at every `p₀`
with `a₀ > 0` and `z₀ > 0`. -/
theorem hasStrictFDerivAt_paramLaplace (k : ℕ) {m : ℕ} [NeZero m] {p₀ : FullContactParam m}
    (ha₀ : ∀ i, 0 < p₀.1 i) (hz₀ : 0 < p₀.2.2.2) :
    HasStrictFDerivAt (paramLaplace k) (paramLaplaceFDeriv k p₀) p₀ := by
  obtain ⟨δ, hδ, bound, hbound_int, hball_pos, hbound⟩ := paramIntegrandFDeriv_bound k ha₀ hz₀
  -- Step 1: HasFDerivAt at every q ∈ ball p₀ (δ / 2)
  have hFDeriv : ∀ q ∈ Metric.ball p₀ (δ / 2),
      HasFDerivAt (paramLaplace k) (paramLaplaceFDeriv k q) q := by
    intro q hq
    have hsub : Metric.ball q (δ / 2) ⊆ Metric.ball p₀ δ := fun x hx => by
      rw [Metric.mem_ball] at hq hx ⊢; linarith [dist_triangle x q p₀]
    have hq_pos := hball_pos q (hsub (Metric.mem_ball_self (half_pos hδ)))
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds q (half_pos hδ)) ?_ ?_ ?_ ?_ hbound_int ?_
    · filter_upwards [Metric.ball_mem_nhds q (half_pos hδ)] with x _
      have hm : Measurable (fun t => (-t) ^ k * Real.exp (-x.2.2.2 * t) *
          contactIntegrand x.1 x.2.1 x.2.2.1 t) := by
        unfold contactIntegrand exponentialMixture; fun_prop
      exact hm.aestronglyMeasurable
    · have hhalf := integrable_exp_contactIntegrand (r := q.2.1) hq_pos.1 q.2.2.1 (half_pos hq_pos.2)
      have hmeas : Measurable (fun t => (-t) ^ k * Real.exp (-q.2.2.2 * t) *
          contactIntegrand q.1 q.2.1 q.2.2.1 t) := by
        unfold contactIntegrand exponentialMixture; fun_prop
      have htend : Tendsto (fun t : ℝ => t ^ k * Real.exp (-(q.2.2.2 / 2) * t)) atTop (𝓝 0) := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
          (tendsto_id.const_mul_atTop (half_pos hq_pos.2))
        have hs := h.const_mul ((q.2.2.2 / 2) ^ k)⁻¹
        rw [mul_zero] at hs
        refine hs.congr fun t => ?_
        dsimp; rw [mul_pow, ← mul_assoc, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero k (half_pos hq_pos.2).ne'), one_mul, neg_mul]
      obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
      obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (show ContinuousOn (fun t : ℝ => t ^ k * Real.exp (-(q.2.2.2 / 2) * t)) (Icc 0 (max M 1)) by fun_prop)
      refine (hhalf.norm.const_mul (max (max C₀ 1) 1)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hsplit : (-t) ^ k * Real.exp (-q.2.2.2 * t) * contactIntegrand q.1 q.2.1 q.2.2.1 t =
          ((-t) ^ k * Real.exp (-(q.2.2.2 / 2) * t)) *
            (Real.exp (-(q.2.2.2 / 2) * t) * contactIntegrand q.1 q.2.1 q.2.2.1 t) := by
        rw [show -q.2.2.2 * t = -(q.2.2.2 / 2) * t + -(q.2.2.2 / 2) * t by ring, Real.exp_add]; ring
      rw [hsplit, norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht'.le,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hle : t ^ k * Real.exp (-(q.2.2.2 / 2) * t) ≤ max (max C₀ 1) 1 := by
        by_cases htM : t ≤ max M 1
        · have h' := hC₀ t ⟨ht'.le, htM⟩
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht'.le _) (Real.exp_nonneg _))] at h'
          exact h'.trans (le_trans (le_max_left _ _) (le_max_left _ _))
        · push Not at htM
          exact (hM t (le_trans (le_max_left M 1) htM.le)).le.trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    · exact (continuousOn_paramIntegrandFDeriv k hq_pos.1).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
      exact hbound x (hsub hx) t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
      exact hasFDerivAt_paramIntegrand k (hball_pos x (hsub hx)).1 ht
  -- Step 2: Continuity of q ↦ paramLaplaceFDeriv k q at p₀ by DCT!
  have hcont_fd : ContinuousAt (paramLaplaceFDeriv k) p₀ := by
    refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · filter_upwards [Metric.ball_mem_nhds p₀ (half_pos hδ)] with q hq
      have hq_pos := hball_pos q (Metric.ball_subset_ball (by linarith) hq)
      exact (continuousOn_paramIntegrandFDeriv k hq_pos.1).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Metric.ball_mem_nhds p₀ (half_pos hδ)] with q hq
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hbound q (Metric.ball_subset_ball (by linarith) hq) t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      -- ContinuousAt (fun q => paramIntegrandFDeriv k q t) p₀
      let L_a : Fin m → (FullContactParam m →L[ℝ] ℝ) := fun i =>
        (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
      let L_r : Fin m → (FullContactParam m →L[ℝ] ℝ) := fun i =>
        (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      let L_lam : FullContactParam m →L[ℝ] ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      let L_z : FullContactParam m →L[ℝ] ℝ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      have heq : (fun q => paramIntegrandFDeriv k q t) = fun q =>
          (∑ i, ((-t) ^ k * Real.exp (-q.2.2.2 * t) * Real.exp (-q.2.1 i * t) / exponentialMixture q.1 q.2.1 t) • L_a i) +
          (∑ i, ((-t) ^ k * Real.exp (-q.2.2.2 * t) * (-q.1 i * t * Real.exp (-q.2.1 i * t)) / exponentialMixture q.1 q.2.1 t) • L_r i) +
          ((-t) ^ k * Real.exp (-q.2.2.2 * t) * t) • L_lam +
          ((-t) ^ k * Real.exp (-q.2.2.2 * t) * (-t * contactIntegrand q.1 q.2.1 q.2.2.1 t)) • L_z := by
        funext q; apply ContinuousLinearMap.ext; intro dp
        simp only [paramIntegrandFDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, L_a, L_r, L_lam, L_z]
        rw [mul_sub, mul_add, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hsum : ∑ i, (-t) ^ k * Real.exp (-q.2.2.2 * t) *
            ((dp.1 i - q.1 i * dp.2.1 i * t) * Real.exp (-q.2.1 i * t) / exponentialMixture q.1 q.2.1 t) =
            ∑ i, ((-t) ^ k * Real.exp (-q.2.2.2 * t) * Real.exp (-q.2.1 i * t) / exponentialMixture q.1 q.2.1 t * dp.1 i +
              (-t) ^ k * Real.exp (-q.2.2.2 * t) * (-q.1 i * t * Real.exp (-q.2.1 i * t)) / exponentialMixture q.1 q.2.1 t * dp.2.1 i) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hsum]; ring
      rw [heq]
      have hF_cont : ContinuousAt (fun q : FullContactParam m => exponentialMixture q.1 q.2.1 t) p₀ := by
        unfold exponentialMixture
        exact continuousAt_finset_sum' fun i _ =>
          ((continuous_apply i).comp continuous_fst).continuousAt.mul
            (Real.continuous_exp.comp (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).neg.mul continuous_const)).continuousAt
      have hF_ne : exponentialMixture p₀.1 p₀.2.1 t ≠ 0 := (exponentialMixture_pos ha₀ t).ne'
      have hU_cont : ContinuousAt (fun q : FullContactParam m => contactIntegrand q.1 q.2.1 q.2.2.1 t) p₀ := by
        unfold contactIntegrand
        exact ((continuousAt_const.mul hF_cont).log (mul_pos ht (exponentialMixture_pos ha₀ t)).ne').add
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.mul continuousAt_const)
      have hz_exp : ContinuousAt (fun q : FullContactParam m => (-t) ^ k * Real.exp (-q.2.2.2 * t)) p₀ :=
        continuousAt_const.mul
          (Real.continuous_exp.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).neg.mul continuous_const)).continuousAt
      refine (((continuousAt_finset_sum' fun i _ => ?_).add
        (continuousAt_finset_sum' fun i _ => ?_)).add ?_).add ?_
      · exact ((hz_exp.mul (Real.continuous_exp.comp (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).neg.mul
            continuous_const)).continuousAt).div hF_cont hF_ne).smul continuousAt_const
      · exact ((hz_exp.mul (((((continuous_apply i).comp continuous_fst).neg.mul continuous_const).mul
            (Real.continuous_exp.comp (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).neg.mul continuous_const))).continuousAt)).div
            hF_cont hF_ne).smul continuousAt_const
      · exact (hz_exp.mul continuousAt_const).smul continuousAt_const
      · exact (hz_exp.mul (continuousAt_const.mul hU_cont)).smul continuousAt_const
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ (half_pos hδ)) hFDeriv) hcont_fd

/-- Evaluation of `paramLaplaceFDeriv k p₀` on any tangent vector `(da, dr, dlam, dz)`. -/
lemma paramLaplaceFDeriv_apply (k : ℕ) {m : ℕ} [NeZero m] {a₀ r₀ : Fin m → ℝ}
    {lam₀ z₀ : ℝ} (ha₀ : ∀ i, 0 < a₀ i) (hz₀ : 0 < z₀)
    (da dr : Fin m → ℝ) (dlam dz : ℝ) :
    paramLaplaceFDeriv k (a₀, r₀, lam₀, z₀) (da, dr, dlam, dz) =
      (∫ t in Ioi (0 : ℝ), (-t) ^ k * Real.exp (-z₀ * t) *
        (contactTangentExpPoly a₀ r₀ da dr t / exponentialMixture a₀ r₀ t)) +
      dlam * (∫ t in Ioi (0 : ℝ), (-t) ^ k * t * Real.exp (-z₀ * t)) +
      dz * paramLaplace (k + 1) (a₀, r₀, lam₀, z₀) := by
  unfold paramLaplaceFDeriv
  obtain ⟨δ, hδ, bound, hbound_int, _, hbound⟩ :=
    paramIntegrandFDeriv_bound k (p₀ := (a₀, r₀, lam₀, z₀)) ha₀ hz₀
  have hclm_int : IntegrableOn (fun t => paramIntegrandFDeriv k (a₀, r₀, lam₀, z₀) t) (Ioi (0 : ℝ)) :=
    hbound_int.mono' ((continuousOn_paramIntegrandFDeriv k ha₀).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hbound _ (Metric.mem_ball_self hδ) t ht)
  rw [ContinuousLinearMap.integral_apply hclm_int]
  have h1_int : IntegrableOn (fun t => (-t) ^ k * Real.exp (-z₀ * t) *
      (contactTangentExpPoly a₀ r₀ da dr t / exponentialMixture a₀ r₀ t)) (Ioi (0 : ℝ)) := by
    obtain ⟨C, _, hC⟩ := contactTangent_ratio_bound (r := r₀) ha₀ da dr
    have hmeas : Measurable (fun t => (-t) ^ k * Real.exp (-z₀ * t) *
        (contactTangentExpPoly a₀ r₀ da dr t / exponentialMixture a₀ r₀ t)) := by
      have h1 : Continuous (contactTangentExpPoly a₀ r₀ da dr) := (contDiff_expPoly _ _).continuous
      have h2 : Continuous (exponentialMixture a₀ r₀) := by unfold exponentialMixture; fun_prop
      fun_prop
    refine (((integrable_pow_mul_exp_rate k hz₀).add (integrable_pow_mul_exp_rate (k + 1) hz₀)).const_mul C).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos ht', abs_of_pos (Real.exp_pos _)]
    calc t ^ k * Real.exp (-z₀ * t) * |contactTangentExpPoly a₀ r₀ da dr t / exponentialMixture a₀ r₀ t|
        ≤ t ^ k * Real.exp (-z₀ * t) * (C * (1 + t)) :=
          mul_le_mul_of_nonneg_left (hC t ht'.le) (mul_nonneg (pow_nonneg ht'.le k) (Real.exp_nonneg _))
      _ = C * (t ^ k * Real.exp (-z₀ * t) + t ^ (k + 1) * Real.exp (-z₀ * t)) := by ring
  have h2_int : IntegrableOn (fun t => dlam * ((-t) ^ k * t * Real.exp (-z₀ * t))) (Ioi (0 : ℝ)) := by
    have heq : (fun t : ℝ => dlam * ((-t) ^ k * t * Real.exp (-z₀ * t))) =
        fun t => (dlam * (-1 : ℝ) ^ k) * (t ^ (k + 1) * Real.exp (-z₀ * t)) := by
      ext t; rw [show (-t) ^ k = (-1 : ℝ) ^ k * t ^ k by rw [← mul_pow]; ring_nf]; ring
    rw [heq]; exact (integrable_pow_mul_exp_rate (k + 1) hz₀).const_mul _
  have h3_int : IntegrableOn (fun t => dz * ((-t) ^ (k + 1) * Real.exp (-z₀ * t) *
      contactIntegrand a₀ r₀ lam₀ t)) (Ioi (0 : ℝ)) := by
    have hhalf := integrable_exp_contactIntegrand (r := r₀) ha₀ lam₀ (half_pos hz₀)
    have hmeas : Measurable (fun t => (-t) ^ (k + 1) * Real.exp (-z₀ * t) *
        contactIntegrand a₀ r₀ lam₀ t) := by
      unfold contactIntegrand exponentialMixture; fun_prop
    have htend : Tendsto (fun t : ℝ => t ^ (k + 1) * Real.exp (-(z₀ / 2) * t)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
        (tendsto_id.const_mul_atTop (half_pos hz₀))
      have hs := h.const_mul ((z₀ / 2) ^ (k + 1))⁻¹
      rw [mul_zero] at hs
      refine hs.congr fun t => ?_
      dsimp; rw [mul_pow, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero (k + 1) (half_pos hz₀).ne'), one_mul, neg_mul]
    obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (show ContinuousOn (fun t : ℝ => t ^ (k + 1) * Real.exp (-(z₀ / 2) * t)) (Icc 0 (max M 1)) by fun_prop)
    refine ((hhalf.norm.const_mul (max (max C₀ 1) 1)).mono' hmeas.aestronglyMeasurable ?_).const_mul dz
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hsplit : (-t) ^ (k + 1) * Real.exp (-z₀ * t) * contactIntegrand a₀ r₀ lam₀ t =
        ((-t) ^ (k + 1) * Real.exp (-(z₀ / 2) * t)) *
          (Real.exp (-(z₀ / 2) * t) * contactIntegrand a₀ r₀ lam₀ t) := by
      rw [show -z₀ * t = -(z₀ / 2) * t + -(z₀ / 2) * t by ring, Real.exp_add]; ring
    rw [hsplit, norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht'.le,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hle : t ^ (k + 1) * Real.exp (-(z₀ / 2) * t) ≤ max (max C₀ 1) 1 := by
      by_cases htM : t ≤ max M 1
      · have h' := hC₀ t ⟨ht'.le, htM⟩
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht'.le _) (Real.exp_nonneg _))] at h'
        exact h'.trans (le_trans (le_max_left _ _) (le_max_left _ _))
      · push Not at htM
        exact (hM t (le_trans (le_max_left M 1) htM.le)).le.trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hcongr : (fun t => paramIntegrandFDeriv k (a₀, r₀, lam₀, z₀) t (da, dr, dlam, dz)) =
      fun t => ((-t) ^ k * Real.exp (-z₀ * t) *
        (contactTangentExpPoly a₀ r₀ da dr t / exponentialMixture a₀ r₀ t) +
        dlam * ((-t) ^ k * t * Real.exp (-z₀ * t))) +
        dz * ((-t) ^ (k + 1) * Real.exp (-z₀ * t) * contactIntegrand a₀ r₀ lam₀ t) := by
    ext t
    simp only [paramIntegrandFDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, contactTangentExpPoly, expPoly, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, pow_succ]
    ring
  have h12_int : IntegrableOn (fun t => (-t) ^ k * Real.exp (-z₀ * t) *
      (contactTangentExpPoly a₀ r₀ da dr t / exponentialMixture a₀ r₀ t) +
      dlam * ((-t) ^ k * t * Real.exp (-z₀ * t))) (Ioi (0 : ℝ)) := h1_int.add h2_int
  rw [hcongr, integral_add h12_int h3_int, integral_add h1_int h2_int,
    integral_const_mul, integral_const_mul]
  rfl

/-! ### Lemma 2: Strict Differentiability, Invertibility of Augmented Contact Map, and Smooth C¹ Branch -/

/-- Linear embedding of `(ContactParams m × ℝ)` into `FullContactParam m` for evaluating at `r_i`. -/
noncomputable def evalParamMap {m : ℕ} (hm : 2 ≤ m) (i : Fin m) (p : ContactParams m × ℝ) :
    FullContactParam m :=
  (aOf p.1, rOf hm p.1, p.2, rOf hm p.1 i)

/-- Continuous linear map `drOf hm : ContactParams m →L[ℝ] (Fin m → ℝ)` mapping `r_tail` to
`rdot` with `rdot 0 = 0` and `rdot (j + 1) = r_tail j`. -/
noncomputable def drOfCLM {m : ℕ} (hm : 2 ≤ m) : ContactParams m →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => if h : i.1 = 0 then 0 else x.2 ⟨i.1 - 1, by omega⟩
      map_add' := fun x y => by ext i; simp only [Pi.add_apply, Prod.snd_add]; split_ifs <;> simp
      map_smul' := fun c x => by ext i; simp only [Pi.smul_apply, Prod.smul_snd, RingHom.id_apply]; split_ifs <;> simp }

/-- Continuous linear part of `evalParamMap hm i`. -/
noncomputable def evalParamCLM {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (ContactParams m × ℝ) →L[ℝ] FullContactParam m :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun dp => (dp.1.1, drOfCLM hm dp.1, dp.2, drOfCLM hm dp.1 i)
       map_add' := fun d₁ d₂ => by
         apply Prod.ext
         · rfl
         · apply Prod.ext
           · ext j; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
           · apply Prod.ext
             · rfl
             · simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
       map_smul' := fun c d => by
         apply Prod.ext
         · rfl
         · apply Prod.ext
           · ext j; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply]
           · apply Prod.ext
             · rfl
             · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, RingHom.id_apply] } :
      (ContactParams m × ℝ) →ₗ[ℝ] FullContactParam m)

private lemma evalParamMap_eq_affine {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    evalParamMap hm i = fun p => evalParamCLM hm i p + evalParamMap hm i 0 := by
  ext p
  · simp [evalParamMap, aOf, evalParamCLM]
  · simp only [evalParamMap, rOf, evalParamCLM, drOfCLM, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp
  · simp [evalParamMap, evalParamCLM]
  · simp only [evalParamMap, rOf, evalParamCLM, drOfCLM, Prod.snd_add,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp

lemma hasStrictFDerivAt_evalParamMap {m : ℕ} (hm : 2 ≤ m) (i : Fin m) (p₀ : ContactParams m × ℝ) :
    HasStrictFDerivAt (evalParamMap hm i) (evalParamCLM hm i) p₀ := by
  rw [evalParamMap_eq_affine]
  exact (evalParamCLM hm i).hasStrictFDerivAt.add_const (evalParamMap hm i 0)

private lemma contDiff_evalParamMap {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    ContDiff ℝ ∞ (evalParamMap hm i) := by
  rw [evalParamMap_eq_affine]
  exact (evalParamCLM hm i).contDiff.add contDiff_const

private lemma contDiffOn_contactLaplace_deriv {m : ℕ} [NeZero m] (j : Fin m) :
    ContDiffOn ℝ ∞
      (fun p : FullContactParam m => deriv (contactLaplace p.1 p.2.1 p.2.2.1) p.2.2.2)
      (contactChart j) := by
  let F := fun p : FullContactParam m => contactLaplace p.1 p.2.1 p.2.2.1 p.2.2.2
  let direction : FullContactParam m := (0, 0, 0, 1)
  have hF : ContDiffOn ℝ ∞ F (contactChart j) := contDiffOn_contactLaplace j
  have hderiv := ((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_contactChart j)).mp hF).2
  refine (hderiv.clm_apply (contDiffOn_const (c := direction))).congr ?_
  intro p hp
  have hLaplace : F = paramLaplace 0 := by
    ext q
    exact (paramLaplace_zero q.1 q.2.1 q.2.2.1 q.2.2.2).symm
  rw [hLaplace]
  have hF' := (hasStrictFDerivAt_paramLaplace 0 hp.1 hp.2.1).hasFDerivAt
  rw [hF'.fderiv]
  have hline : HasDerivAt (fun z : ℝ => (p.1, p.2.1, p.2.2.1, z)) direction p.2.2.2 :=
    (hasDerivAt_const _ p.1).prodMk <| (hasDerivAt_const _ p.2.1).prodMk <|
      (hasDerivAt_const _ p.2.2.1).prodMk (hasDerivAt_id _)
  have hd := hF'.comp_hasDerivAt p.2.2.2 hline
  have heq : (paramLaplace 0 ∘ fun z : ℝ => (p.1, p.2.1, p.2.2.1, z)) =
      contactLaplace p.1 p.2.1 p.2.2.1 := funext fun z => paramLaplace_zero _ _ _ z
  rw [← heq]
  exact hd.deriv

private noncomputable def reducedContactChart {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    Set (ContactParams m × ℝ) := ⋂ i : Fin m, (evalParamMap hm i) ⁻¹' contactChart j

private lemma isOpen_reducedContactChart {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    IsOpen (reducedContactChart hm j) :=
  isOpen_iInter_of_finite fun i =>
    (isOpen_contactChart j).preimage (contDiff_evalParamMap hm i).continuous

set_option maxHeartbeats 800000 in
private lemma contDiffOn_contactMap {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    ContDiffOn ℝ ∞ (contactMap hm) (reducedContactChart hm j) := by
  have : NeZero m := ⟨by omega⟩
  have hmaps (i : Fin m) : MapsTo (evalParamMap hm i) (reducedContactChart hm j) (contactChart j) :=
    fun p hp => mem_iInter.mp hp i
  have hvalues : ContDiffOn ℝ ∞ (fun p => (contactMap hm p).1) (reducedContactChart hm j) := by
    apply contDiffOn_pi.mpr
    intro i
    change ContDiffOn ℝ ∞
      ((fun p : FullContactParam m => contactLaplace p.1 p.2.1 p.2.2.1 p.2.2.2) ∘
        evalParamMap hm i) (reducedContactChart hm j)
    exact (contDiffOn_contactLaplace j).comp (contDiff_evalParamMap hm i).contDiffOn (hmaps i)
  have hslopes : ContDiffOn ℝ ∞ (fun p => (contactMap hm p).2) (reducedContactChart hm j) := by
    apply contDiffOn_pi.mpr
    intro i
    let idx : Fin m := ⟨i.1 + 1, by omega⟩
    apply ((contDiffOn_contactLaplace_deriv j).comp
      (contDiff_evalParamMap hm idx).contDiffOn (hmaps idx)).congr
    intro p _
    change deriv (contactLaplace (aOf p.1) (rOf hm p.1) p.2) (p.1.2 i) =
      deriv (contactLaplace (aOf p.1) (rOf hm p.1) p.2) (rOf hm p.1 idx)
    rw [show idx = ⟨i.1 + 1, by omega⟩ from rfl, rOf_succ]
  exact hvalues.prodMk hslopes

set_option maxHeartbeats 1200000 in
/-- **Lemma 2.** The contact map is smooth on an open chart, its fixed-multiplier Jacobian
is invertible, and the local solution branch is smooth on one open neighborhood of the multiplier.
The strict derivative and residual estimate are used in the crossing and incoming-atom arguments. -/
theorem contact_smooth_continuation {m : ℕ} (hm : 2 ≤ m) {a₀ r₀ : Fin m → ℝ} {lam₀ : ℝ}
    (ha₀ : ∀ i, 0 < a₀ i) (hr_anti : StrictAnti r₀) (hr0 : r₀ ⟨0, by omega⟩ = 1)
    (hr_pos : ∀ i, 0 < r₀ i) (hct : ContactTest hm a₀ r₀ lam₀) :
    let x₀ := packContactParams hm a₀ r₀
    ∃ (V : Set (ContactParams m × ℝ)) (J : ContactParams m ≃L[ℝ] ContactParams m)
      (branch : ℝ → ContactParams m) (v₀ : ContactParams m) (U : Set ℝ),
      IsOpen V ∧ (x₀, lam₀) ∈ V ∧ ContDiffOn ℝ ∞ (contactMap hm) V ∧
      HasFDerivAt (fun x => contactMap hm (x, lam₀)) (J : ContactParams m →L[ℝ] ContactParams m) x₀ ∧
      IsOpen U ∧ lam₀ ∈ U ∧ ContDiffOn ℝ ∞ branch U ∧ branch lam₀ = x₀ ∧
      HasStrictDerivAt branch v₀ lam₀ ∧ (∀ lam ∈ U, contactMap hm (branch lam, lam) = 0) ∧
      (∀ᶠ p in 𝓝 (x₀, lam₀), contactMap hm p = 0 → p.1 = branch p.2) ∧
      (∃ C > 0, ∀ᶠ p in 𝓝 (x₀, lam₀), ‖p.1 - branch p.2‖ ≤ C * ‖contactMap hm p‖) := by
  have : NeZero m := ⟨by omega⟩
  intro x₀
  have hrOf_x0 : rOf hm x₀ = r₀ := rOf_packContactParams hm hr0
  have haOf_x0 : aOf x₀ = a₀ := rfl
  -- Step 1: Build HasStrictFDerivAt for augmentedContactMap hm at (x₀, lam₀)
  have hcomp1 : ∀ i : Fin m,
      HasStrictFDerivAt (fun p : ContactParams m × ℝ => (contactMap hm p).1 i)
        ((paramLaplaceFDeriv 0 (evalParamMap hm i (x₀, lam₀))).comp (evalParamCLM hm i)) (x₀, lam₀) := by
    intro i
    have hL : HasStrictFDerivAt (paramLaplace 0) (paramLaplaceFDeriv 0 (evalParamMap hm i (x₀, lam₀)))
        (evalParamMap hm i (x₀, lam₀)) :=
      hasStrictFDerivAt_paramLaplace 0 (by simpa [evalParamMap, haOf_x0] using ha₀)
        (by simpa [evalParamMap, hrOf_x0] using hr_pos i)
    have hcomp := hL.comp (x₀, lam₀) (hasStrictFDerivAt_evalParamMap hm i (x₀, lam₀))
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    dsimp [contactMap, evalParamMap]
    exact paramLaplace_zero _ _ _ _
  have hcomp2 : ∀ j : Fin (m - 1),
      HasStrictFDerivAt (fun p : ContactParams m × ℝ => (contactMap hm p).2 j)
        ((paramLaplaceFDeriv 1 (evalParamMap hm ⟨j.1 + 1, by omega⟩ (x₀, lam₀))).comp
          (evalParamCLM hm ⟨j.1 + 1, by omega⟩)) (x₀, lam₀) := by
    intro j
    let idx : Fin m := ⟨j.1 + 1, by omega⟩
    have hL : HasStrictFDerivAt (paramLaplace 1) (paramLaplaceFDeriv 1 (evalParamMap hm idx (x₀, lam₀)))
        (evalParamMap hm idx (x₀, lam₀)) :=
      hasStrictFDerivAt_paramLaplace 1 (by simpa [evalParamMap, haOf_x0] using ha₀)
        (by simpa [evalParamMap, hrOf_x0] using hr_pos idx)
    have hcomp := hL.comp (x₀, lam₀) (hasStrictFDerivAt_evalParamMap hm idx (x₀, lam₀))
    -- Near (x₀, lam₀), aOf p.1 > 0 and p.1.2 j > 0 so paramLaplace 1 = deriv contactLaplace!
    have hev : ∀ᶠ p in 𝓝 (x₀, lam₀),
        (contactMap hm p).2 j = paramLaplace 1 (evalParamMap hm idx p) := by
      have ha_ev : ∀ᶠ p : ContactParams m × ℝ in 𝓝 (x₀, lam₀), ∀ i : Fin m, 0 < p.1.1 i := by
        rw [eventually_all]
        intro i
        have hcont : Continuous (fun p : ContactParams m × ℝ => p.1.1 i) :=
          (continuous_apply i).comp (continuous_fst.comp continuous_fst)
        exact hcont.continuousAt.eventually (lt_mem_nhds (ha₀ i))
      have hz_ev : ∀ᶠ p : ContactParams m × ℝ in 𝓝 (x₀, lam₀), 0 < p.1.2 j := by
        have hcont : Continuous (fun p : ContactParams m × ℝ => p.1.2 j) :=
          (continuous_apply j).comp (continuous_snd.comp continuous_fst)
        exact hcont.continuousAt.eventually (lt_mem_nhds (by simpa [x₀, packContactParams] using hr_pos idx))
      filter_upwards [ha_ev, hz_ev] with p hpa hpz
      dsimp [contactMap, evalParamMap, aOf]
      rw [rOf_succ hm p.1 j]
      exact (paramLaplace_one hpa p.2 hpz).symm
    exact hcomp.congr_of_eventuallyEq (hev.mono fun _ h => h.symm)
  let DContact : (ContactParams m × ℝ) →L[ℝ] ContactParams m :=
    (ContinuousLinearMap.pi fun i => (paramLaplaceFDeriv 0 (evalParamMap hm i (x₀, lam₀))).comp
      (evalParamCLM hm i)).prod
    (ContinuousLinearMap.pi fun j => (paramLaplaceFDeriv 1 (evalParamMap hm ⟨j.1 + 1, by omega⟩ (x₀, lam₀))).comp
      (evalParamCLM hm ⟨j.1 + 1, by omega⟩))
  have hPhi : HasStrictFDerivAt (contactMap hm) DContact (x₀, lam₀) :=
    (hasStrictFDerivAt_pi.mpr hcomp1).prodMk (hasStrictFDerivAt_pi.mpr hcomp2)
  let DPsi : (ContactParams m × ℝ) →L[ℝ] (ContactParams m × ℝ) :=
    DContact.prod (ContinuousLinearMap.snd ℝ (ContactParams m) ℝ)
  have hPsi : HasStrictFDerivAt (augmentedContactMap hm) DPsi (x₀, lam₀) :=
    hPhi.prodMk (ContinuousLinearMap.snd ℝ (ContactParams m) ℝ).hasStrictFDerivAt
  -- Step 2: DPsi is injective via contact_jacobian_injective, hence a ContinuousLinearEquiv!
  have hDPsi_inj : Function.Injective DPsi := by
    rw [injective_iff_map_eq_zero]
    intro dp hdp
    have hlam0 : dp.2 = 0 := congrArg Prod.snd hdp
    let adot : Fin m → ℝ := dp.1.1
    let rdot : Fin m → ℝ := drOfCLM hm dp.1
    have hrdot0 : rdot ⟨0, by omega⟩ = 0 := by simp [rdot, drOfCLM]
    have hker_val : ∀ i : Fin m, contactTangentLaplace a₀ r₀ adot rdot (r₀ i) = 0 := by
      intro i
      have hi := congrFun (congrArg (fun q => q.1.1) hdp) i
      simp only [DPsi, DContact, evalParamCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, evalParamMap, haOf_x0, hrOf_x0, hlam0, Prod.fst_zero, Pi.zero_apply] at hi
      rw [paramLaplaceFDeriv_apply 0 ha₀ (hr_pos i) adot rdot 0 (rdot i)] at hi
      simp only [pow_zero, one_mul, zero_mul, add_zero, zero_add] at hi
      rw [paramLaplace_one ha₀ lam₀ (hr_pos i)] at hi
      have hterm0 : rdot i * deriv (contactLaplace a₀ r₀ lam₀) (r₀ i) = 0 := by
        by_cases h0 : i.1 = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi0, hrdot0, zero_mul]
        · rw [hct.2.1 i (Nat.pos_of_ne_zero h0), mul_zero]
      change contactTangentLaplace a₀ r₀ adot rdot (r₀ i) + rdot i * deriv (contactLaplace a₀ r₀ lam₀) (r₀ i) = 0 at hi
      linarith
    have hker_der : ∀ i : Fin m, 0 < i.1 →
        deriv (contactTangentLaplace a₀ r₀ adot rdot) (r₀ i) +
          iteratedDeriv 2 (contactLaplace a₀ r₀ lam₀) (r₀ i) * rdot i = 0 := by
      intro i hi_pos
      let j : Fin (m - 1) := ⟨i.1 - 1, by omega⟩
      have hj_eq : (⟨j.1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [j]; omega)
      have hj := congrFun (congrArg (fun q => q.1.2) hdp) j
      simp only [DPsi, DContact, evalParamCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, evalParamMap, haOf_x0, hrOf_x0, hlam0, hj_eq, Prod.fst_zero, Prod.snd_zero,
        Pi.zero_apply] at hj
      rw [paramLaplaceFDeriv_apply 1 ha₀ (hr_pos i) adot rdot 0 (rdot i)] at hj
      simp only [pow_one, zero_mul, add_zero] at hj
      rw [paramLaplace_eq_iteratedDeriv 2 ha₀ lam₀ (hr_pos i)] at hj
      -- Identify ∫ (-t) e^{-r_i t} (N₀/F) = deriv (contactTangentLaplace a₀ r₀ adot rdot) (r_i)
      have hder_Z : deriv (contactTangentLaplace a₀ r₀ adot rdot) (r₀ i) =
          ∫ t in Ioi (0 : ℝ), (-t) * Real.exp (-r₀ i * t) *
            (contactTangentExpPoly a₀ r₀ adot rdot t / exponentialMixture a₀ r₀ t) := by
        have h := iteratedDeriv_laplace (V := fun t => contactTangentExpPoly a₀ r₀ adot rdot t / exponentialMixture a₀ r₀ t)
          (fun w hw => integrable_contactTangent ha₀ adot rdot hw) 1 (hr_pos i)
        rw [iteratedDeriv_one] at h
        unfold contactTangentLaplace
        rw [h, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
      rw [← hder_Z] at hj
      linarith
    obtain ⟨ha0, hr0'⟩ := contact_jacobian_injective hm ha₀ hr_anti hr0 hr_pos hct adot rdot hrdot0 hker_val hker_der
    apply Prod.ext
    · apply Prod.ext
      · ext i; exact ha0 i
      · ext j
        have h := hr0' ⟨j.1 + 1, by omega⟩
        simpa [rdot, drOfCLM] using h
    · exact hlam0
  have hDPsi_bij : Function.Bijective DPsi.toLinearMap :=
    ⟨hDPsi_inj, LinearMap.injective_iff_surjective.mp hDPsi_inj⟩
  let ePsi : (ContactParams m × ℝ) ≃L[ℝ] (ContactParams m × ℝ) :=
    (LinearEquiv.ofBijective DPsi.toLinearMap hDPsi_bij).toContinuousLinearEquiv
  have hPsi_equiv : HasStrictFDerivAt (augmentedContactMap hm) (ePsi : (ContactParams m × ℝ) →L[ℝ] _) (x₀, lam₀) :=
    hPsi
  let DFixed := DContact.comp (ContinuousLinearMap.inl ℝ (ContactParams m) ℝ)
  have hDFixed_inj : Function.Injective DFixed := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hzero' : DPsi (v, 0) = 0 := Prod.ext hv rfl
    have hzero : DPsi (v, 0) = DPsi 0 := by simpa using hzero'
    exact congrArg Prod.fst (hDPsi_inj hzero)
  let J : ContactParams m ≃L[ℝ] ContactParams m :=
    (LinearEquiv.ofBijective DFixed.toLinearMap
      ⟨hDFixed_inj, LinearMap.injective_iff_surjective.mp hDFixed_inj⟩).toContinuousLinearEquiv
  have hJ : HasFDerivAt (fun x => contactMap hm (x, lam₀))
      (J : ContactParams m →L[ℝ] ContactParams m) x₀ := by
    have hline : HasFDerivAt (fun x : ContactParams m => (x, lam₀))
        (ContinuousLinearMap.inl ℝ (ContactParams m) ℝ) x₀ := by
      simpa using (ContinuousLinearMap.inl ℝ (ContactParams m) ℝ).hasFDerivAt.add_const
        ((0 : ContactParams m), lam₀)
    exact hPhi.hasFDerivAt.comp x₀ hline
  let j : Fin m := ⟨m - 1, by omega⟩
  have hbase_chart : (x₀, lam₀) ∈ reducedContactChart hm j := by
    apply mem_iInter.mpr
    intro i
    change (∀ k, 0 < aOf x₀ k) ∧ 0 < rOf hm x₀ i ∧
      ∀ k, k ≠ j → rOf hm x₀ j < rOf hm x₀ k
    rw [haOf_x0, hrOf_x0]
    refine ⟨ha₀, hr_pos i, fun k hk => hr_anti ?_⟩
    have hne : k.val ≠ j.val := fun he => hk (Fin.ext he)
    change k.val < j.val
    dsimp [j] at hne ⊢
    omega
  have hchart_open := isOpen_reducedContactChart hm j
  have hcontact_smooth := contDiffOn_contactMap hm j
  have haug_smooth : ContDiffOn ℝ ∞ (augmentedContactMap hm) (reducedContactChart hm j) :=
    hcontact_smooth.prodMk contDiffOn_snd
  have haug_at := (haug_smooth (x₀, lam₀) hbase_chart).contDiffAt
    (hchart_open.mem_nhds hbase_chart)
  -- Step 3: Apply the Inverse Function Theorem!
  let hHomeo := hPsi_equiv.toOpenPartialHomeomorph (augmentedContactMap hm)
  have hPhi_zero : contactMap hm (x₀, lam₀) = 0 := by
    apply Prod.ext
    · ext i; dsimp [contactMap]; rw [haOf_x0, hrOf_x0]; exact hct.1 i
    · ext j
      have h1 : x₀.2 j = r₀ ⟨j.1 + 1, by omega⟩ := rfl
      dsimp [contactMap]; rw [haOf_x0, hrOf_x0, h1]
      exact hct.2.1 ⟨j.1 + 1, by omega⟩ (Nat.succ_pos j.1)
  have hPsi_pt : augmentedContactMap hm (x₀, lam₀) = (0, lam₀) := by
    simp [augmentedContactMap, hPhi_zero]
  let branch : ℝ → ContactParams m := fun lam => (hHomeo.symm (0, lam)).1
  have hsymm_fd : HasStrictFDerivAt hHomeo.symm (ePsi.symm : (ContactParams m × ℝ) →L[ℝ] _) (0, lam₀) := by
    have h := hPsi_equiv.to_localInverse
    rw [hPsi_pt] at h
    exact h
  have hbranch_at : branch lam₀ = x₀ := by
    dsimp [branch]
    have h := hHomeo.left_inv (hPsi_equiv.mem_toOpenPartialHomeomorph_source)
    rw [hPsi_equiv.toOpenPartialHomeomorph_coe, hPsi_pt] at h
    exact congrArg Prod.fst h
  -- Strict derivative of branch at lam₀
  let emb : ℝ →L[ℝ] (ContactParams m × ℝ) := ContinuousLinearMap.inr ℝ (ContactParams m) ℝ
  have hbranch_fd : HasStrictFDerivAt branch
      ((ContinuousLinearMap.fst ℝ (ContactParams m) ℝ).comp ((ePsi.symm : _ →L[ℝ] _).comp emb)) lam₀ := by
    have h1 : HasStrictFDerivAt (fun lam : ℝ => ((0 : ContactParams m), lam)) emb lam₀ := emb.hasStrictFDerivAt
    have h2 := hsymm_fd.comp lam₀ h1
    exact (ContinuousLinearMap.fst ℝ (ContactParams m) ℝ).hasStrictFDerivAt.comp lam₀ h2
  let v₀ : ContactParams m :=
    ((ContinuousLinearMap.fst ℝ (ContactParams m) ℝ).comp ((ePsi.symm : _ →L[ℝ] _).comp emb)) 1
  have hbranch_deriv : HasStrictDerivAt branch v₀ lam₀ := hbranch_fd.hasStrictDerivAt
  -- Restrict the inverse to the image of a common open smooth chart where the
  -- augmented derivative remains invertible.
  have htarget_base : (0, lam₀) ∈ hHomeo.target := by
    rw [← hPsi_pt]
    exact hPsi_equiv.image_mem_toOpenPartialHomeomorph_target
  have hinv_near : {p | ∃ e : (ContactParams m × ℝ) ≃L[ℝ] (ContactParams m × ℝ),
      (e : (ContactParams m × ℝ) →L[ℝ] (ContactParams m × ℝ)) =
        fderiv ℝ (augmentedContactMap hm) p} ∈ 𝓝 (x₀, lam₀) := by
    have he := ePsi.nhds
    rw [← hPsi_equiv.hasFDerivAt.fderiv] at he
    exact (haug_at.continuousAt_fderiv (by simp)).preimage_mem_nhds he
  obtain ⟨V, hVsub, hVopen, hVbase⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hchart_open.mem_nhds hbase_chart) hinv_near)
  let embLine := fun lam : ℝ => ((0 : ContactParams m), lam)
  let target := hHomeo.target ∩ hHomeo.symm ⁻¹' V
  let U := embLine ⁻¹' target
  have hUopen : IsOpen U := (hHomeo.isOpen_inter_preimage_symm hVopen).preimage (by fun_prop)
  have hUbase : lam₀ ∈ U := by
    change (0, lam₀) ∈ hHomeo.target ∧ hHomeo.symm (0, lam₀) ∈ V
    refine ⟨htarget_base, ?_⟩
    have he := hHomeo.left_inv hPsi_equiv.mem_toOpenPartialHomeomorph_source
    rw [hPsi_equiv.toOpenPartialHomeomorph_coe, hPsi_pt] at he
    simpa only [he] using hVbase
  have hInverse_smooth : ContDiffOn ℝ ∞ hHomeo.symm target := by
    intro y hy
    have hyV := hVsub hy.2
    obtain ⟨e, he⟩ := hyV.2
    have hAt := (haug_smooth _ hyV.1).contDiffAt (hchart_open.mem_nhds hyV.1)
    have hF : HasFDerivAt (augmentedContactMap hm)
        (e : (ContactParams m × ℝ) →L[ℝ] (ContactParams m × ℝ)) (hHomeo.symm y) := by
      rw [he]
      exact (hAt.differentiableAt (by simp)).hasFDerivAt
    exact (hHomeo.contDiffAt_symm hy.1 hF hAt).contDiffWithinAt
  have hbranch_smooth : ContDiffOn ℝ ∞ branch U :=
    (hInverse_smooth.comp (by fun_prop : ContDiff ℝ ∞ embLine).contDiffOn
      (fun _ hx => hx)).fst
  have hbranch_sol : ∀ lam ∈ U, contactMap hm (branch lam, lam) = 0 := by
    intro lam hlam
    have hmem : (0, lam) ∈ hHomeo.target := hlam.1
    have hinv := hHomeo.right_inv hmem
    rw [hPsi_equiv.toOpenPartialHomeomorph_coe] at hinv
    have h2 : (hHomeo.symm (0, lam)).2 = lam := congrArg Prod.snd hinv
    have h1 : contactMap hm (hHomeo.symm (0, lam)) = 0 := congrArg Prod.fst hinv
    have hp : (branch lam, lam) = hHomeo.symm (0, lam) := Prod.ext rfl h2.symm
    rw [hp]
    exact h1
  -- Local uniqueness
  have huniq : ∀ᶠ p in 𝓝 (x₀, lam₀), contactMap hm p = 0 → p.1 = branch p.2 := by
    have hev := hHomeo.open_source.mem_nhds hPsi_equiv.mem_toOpenPartialHomeomorph_source
    filter_upwards [hev] with p hp hzero
    have hinv := hHomeo.left_inv hp
    rw [hPsi_equiv.toOpenPartialHomeomorph_coe] at hinv
    have hPsi_p : augmentedContactMap hm p = (0, p.2) := Prod.ext hzero rfl
    rw [hPsi_p] at hinv
    exact (congrArg Prod.fst hinv).symm
  -- Local Lipschitz stability via HasStrictFDerivAt of hHomeo.symm at (0, lam₀)
  have hlip : ∃ C > 0, ∀ᶠ p in 𝓝 (x₀, lam₀), ‖p.1 - branch p.2‖ ≤ C * ‖contactMap hm p‖ := by
    obtain ⟨s, hs_nhds, hs_lip⟩ := hsymm_fd.exists_lipschitzOnWith_of_nnNorm_lt
      (K := ‖(ePsi.symm : (ContactParams m × ℝ) →L[ℝ] (ContactParams m × ℝ))‖₊ + 1) (lt_add_one _)
    -- For p near (x₀, lam₀): p ∈ hHomeo.source, Ψ(p) ∈ s, (0, p.2) ∈ s
    have hPsi_cont : ContinuousAt (augmentedContactMap hm) (x₀, lam₀) := hPsi_equiv.continuousAt
    have hev1 : ∀ᶠ p in 𝓝 (x₀, lam₀), p ∈ hHomeo.source :=
      hHomeo.open_source.mem_nhds hPsi_equiv.mem_toOpenPartialHomeomorph_source
    have hev2 : ∀ᶠ p in 𝓝 (x₀, lam₀), augmentedContactMap hm p ∈ s := by
      refine hPsi_cont.eventually ?_; rw [hPsi_pt]; exact hs_nhds
    have hev3 : ∀ᶠ p in 𝓝 (x₀, lam₀), ((0 : ContactParams m), p.2) ∈ s := by
      have hc : ContinuousAt (fun p : ContactParams m × ℝ => ((0 : ContactParams m), p.2)) (x₀, lam₀) :=
        continuousAt_const.prodMk continuousAt_snd
      exact hc.eventually hs_nhds
    refine ⟨(‖ePsi.symm.toContinuousLinearMap‖₊ + 1 : ℝ), by positivity, ?_⟩
    filter_upwards [hev1, hev2, hev3] with p hp1 hp2 hp3
    have hinv := hHomeo.left_inv hp1
    rw [hPsi_equiv.toOpenPartialHomeomorph_coe] at hinv
    have hdist := hs_lip.dist_le_mul (augmentedContactMap hm p) hp2 (0, p.2) hp3
    rw [hinv, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
    have hdist_rhs : dist (augmentedContactMap hm p) ((0 : ContactParams m), p.2) = ‖contactMap hm p‖ := by
      dsimp [augmentedContactMap]
      rw [Prod.dist_eq, dist_zero_right, dist_self, max_eq_left (norm_nonneg _)]
    rw [hdist_rhs] at hdist
    calc ‖p.1 - branch p.2‖ = ‖p.1 - (hHomeo.symm (0, p.2)).1‖ := rfl
      _ ≤ max ‖p.1 - (hHomeo.symm (0, p.2)).1‖ ‖p.2 - (hHomeo.symm (0, p.2)).2‖ := le_max_left _ _
      _ ≤ (‖ePsi.symm.toContinuousLinearMap‖₊ + 1 : ℝ) * ‖contactMap hm p‖ := by exact_mod_cast hdist
  exact ⟨reducedContactChart hm j, J, branch, v₀, U, hchart_open, hbase_chart, hcontact_smooth,
    hJ, hUopen, hUbase, hbranch_smooth, hbranch_at, hbranch_deriv, hbranch_sol, huniq, hlip⟩

/-- The pointwise strict derivative and local estimates used in the crossing proof. -/
theorem contact_smooth_branch {m : ℕ} (hm : 2 ≤ m) {a₀ r₀ : Fin m → ℝ} {lam₀ : ℝ}
    (ha₀ : ∀ i, 0 < a₀ i) (hr_anti : StrictAnti r₀) (hr0 : r₀ ⟨0, by omega⟩ = 1)
    (hr_pos : ∀ i, 0 < r₀ i) (hct : ContactTest hm a₀ r₀ lam₀) :
    let x₀ := packContactParams hm a₀ r₀
    ∃ (branch : ℝ → ContactParams m) (v₀ : ContactParams m),
      branch lam₀ = x₀ ∧
      HasStrictDerivAt branch v₀ lam₀ ∧
      (∀ᶠ lam in 𝓝 lam₀, contactMap hm (branch lam, lam) = 0) ∧
      (∀ᶠ p in 𝓝 (x₀, lam₀), contactMap hm p = 0 → p.1 = branch p.2) ∧
      (∃ C > 0, ∀ᶠ p in 𝓝 (x₀, lam₀), ‖p.1 - branch p.2‖ ≤ C * ‖contactMap hm p‖) := by
  obtain ⟨_, _, branch, v₀, U, _, _, _, _, hUopen, hUbase, _, hbranch, hderiv, hsol, huniq, hlip⟩ :=
    contact_smooth_continuation hm ha₀ hr_anti hr0 hr_pos hct
  exact ⟨branch, v₀, hbranch, hderiv, mem_of_superset (hUopen.mem_nhds hUbase) hsol, huniq, hlip⟩

/-! ### Theorem 2: Crossing-Direction Inequality Without Extra Hypothesis -/

private lemma paramLaplaceFDeriv_dilated_eq (k : ℕ) {m : ℕ} [NeZero m] {a₀ r₀ b A B : Fin m → ℝ}
    {lam₀ dlam z₀ : ℝ} (ha₀ : ∀ i, 0 < a₀ i) (hz₀ : 0 < z₀)
    (hrel : ∀ j : Fin m, B j = A j - dlam) (dz : ℝ) :
    paramLaplaceFDeriv k (a₀, r₀, lam₀, z₀) (b, A, dlam, dz) =
      (∫ t in Ioi (0 : ℝ), (-t) ^ k * Real.exp (-z₀ * t) *
        (contactTangentExpPoly a₀ r₀ b B t / exponentialMixture a₀ r₀ t)) +
      dz * paramLaplace (k + 1) (a₀, r₀, lam₀, z₀) := by
  have hN_eq : ∀ t : ℝ, contactTangentExpPoly a₀ r₀ b B t =
      contactTangentExpPoly a₀ r₀ b A t + dlam * t * exponentialMixture a₀ r₀ t := fun t => by
    unfold contactTangentExpPoly expPoly exponentialMixture
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [hrel j]; ring
  rw [paramLaplaceFDeriv_apply k ha₀ hz₀ b A dlam dz]
  have h1_int : IntegrableOn (fun t => (-t) ^ k * Real.exp (-z₀ * t) *
      (contactTangentExpPoly a₀ r₀ b A t / exponentialMixture a₀ r₀ t)) (Ioi (0 : ℝ)) := by
    obtain ⟨C, _, hC⟩ := contactTangent_ratio_bound (r := r₀) ha₀ b A
    have hmeas : Measurable (fun t => (-t) ^ k * Real.exp (-z₀ * t) *
        (contactTangentExpPoly a₀ r₀ b A t / exponentialMixture a₀ r₀ t)) := by
      have h1 : Continuous (contactTangentExpPoly a₀ r₀ b A) := (contDiff_expPoly _ _).continuous
      have h2 : Continuous (exponentialMixture a₀ r₀) := by unfold exponentialMixture; fun_prop
      fun_prop
    refine (((integrable_pow_mul_exp_rate k hz₀).add
      (integrable_pow_mul_exp_rate (k + 1) hz₀)).const_mul C).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos ht', abs_of_pos (Real.exp_pos _)]
    calc t ^ k * Real.exp (-z₀ * t) * |contactTangentExpPoly a₀ r₀ b A t / exponentialMixture a₀ r₀ t|
        ≤ t ^ k * Real.exp (-z₀ * t) * (C * (1 + t)) :=
          mul_le_mul_of_nonneg_left (hC t ht'.le) (mul_nonneg (pow_nonneg ht'.le k) (Real.exp_nonneg _))
      _ = C * (t ^ k * Real.exp (-z₀ * t) + t ^ (k + 1) * Real.exp (-z₀ * t)) := by ring
  have h2_int : IntegrableOn (fun t => dlam * ((-t) ^ k * t * Real.exp (-z₀ * t))) (Ioi (0 : ℝ)) := by
    have heq : (fun t : ℝ => dlam * ((-t) ^ k * t * Real.exp (-z₀ * t))) =
        fun t => (dlam * (-1 : ℝ) ^ k) * (t ^ (k + 1) * Real.exp (-z₀ * t)) := by
      ext t; rw [show (-t) ^ k = (-1 : ℝ) ^ k * t ^ k by rw [← mul_pow]; ring_nf]; ring
    rw [heq]; exact (integrable_pow_mul_exp_rate (k + 1) hz₀).const_mul _
  have hsum_int :
      (∫ t in Ioi (0 : ℝ), (-t) ^ k * Real.exp (-z₀ * t) *
        (contactTangentExpPoly a₀ r₀ b A t / exponentialMixture a₀ r₀ t)) +
      dlam * (∫ t in Ioi (0 : ℝ), (-t) ^ k * t * Real.exp (-z₀ * t)) =
      ∫ t in Ioi (0 : ℝ), (-t) ^ k * Real.exp (-z₀ * t) *
        (contactTangentExpPoly a₀ r₀ b B t / exponentialMixture a₀ r₀ t) := by
    rw [← integral_const_mul, ← integral_add h1_int h2_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hF_ne : exponentialMixture a₀ r₀ t ≠ 0 := (exponentialMixture_pos ha₀ t).ne'
    rw [hN_eq t]; field_simp [hF_ne]
  rw [hsum_int]

/-- **Theorem 2 (Crossing-Direction Inequality, Full Version):**
At any boundary point `r₀ ⟨m - 1, _⟩ = lam₀ > 0` satisfying `ContactTest hm a₀ r₀ lam₀`,
along the smooth local continuation `branch` from Lemma 2, the slowest rate velocity satisfies
`v_m = d(r_m^{cont})/dλ |_{λ₀} < 1`. -/
theorem crossing_direction_lt_one_actual {m : ℕ} (hm : 2 ≤ m) {a₀ r₀ : Fin m → ℝ} {lam₀ : ℝ}
    (ha₀ : ∀ i, 0 < a₀ i) (hr_anti : StrictAnti r₀) (hr0 : r₀ ⟨0, by omega⟩ = 1)
    (hr_pos : ∀ i, 0 < r₀ i) (hlam₀ : 0 < lam₀)
    (hrm_eq : r₀ ⟨m - 1, by omega⟩ = lam₀)
    (hct : ContactTest hm a₀ r₀ lam₀)
    {branch : ℝ → ContactParams m} {v₀ : ContactParams m}
    (hbr_at : branch lam₀ = packContactParams hm a₀ r₀)
    (hbr_deriv : HasStrictDerivAt branch v₀ lam₀)
    (hbr_sol : ∀ᶠ lam in 𝓝 lam₀, contactMap hm (branch lam, lam) = 0) :
    drOfCLM hm v₀ ⟨m - 1, by omega⟩ < 1 := by
  have : NeZero m := ⟨by omega⟩
  let u : Fin m → ℝ := v₀.1
  let v : Fin m → ℝ := drOfCLM hm v₀
  have hv0 : v ⟨0, by omega⟩ = 0 := by simp [v, drOfCLM]
  refine crossing_direction_lt_one hm ha₀ hr_anti hr0 hr_pos hlam₀ hrm_eq hct u v hv0 ?_
  intro c
  let A : Fin m → ℝ := fun i => -v i - c * r₀ i
  let B : Fin m → ℝ := fun i => 1 - v i - c * (r₀ i - lam₀)
  let b : Fin m → ℝ := fun i => -u i - c * a₀ i
  let lam_dil : ℝ → ℝ := fun ε => Real.exp (-c * ε) * (lam₀ - ε)
  let a_dil : ℝ → Fin m → ℝ := fun ε i => Real.exp (-c * ε) * aOf (branch (lam₀ - ε)) i
  let r_dil : ℝ → Fin m → ℝ := fun ε i => Real.exp (-c * ε) * rOf hm (branch (lam₀ - ε)) i
  have hexp_d : HasDerivAt (fun ε : ℝ => Real.exp (-c * ε)) (-c) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => -c * ε) (-c) 0 := by simpa using (hasDerivAt_id 0).const_mul (-c)
    simpa using h1.exp
  have hsub_d : HasDerivAt (fun ε : ℝ => lam₀ - ε) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub lam₀
  have hbr_comp : HasDerivAt (fun ε : ℝ => branch (lam₀ - ε)) (-v₀) 0 := by
    have h1 : HasDerivAt branch v₀ (lam₀ - 0) := by simpa using hbr_deriv.hasDerivAt
    simpa [Function.comp_def] using h1.scomp (0 : ℝ) hsub_d
  have ha_d : HasDerivAt a_dil b 0 := by
    rw [hasDerivAt_pi]
    intro i
    have h1 : HasDerivAt (fun ε : ℝ => aOf (branch (lam₀ - ε)) i) (-u i) 0 := by
      have hproj : HasDerivAt (fun ε => (branch (lam₀ - ε)).1) (-v₀.1) 0 :=
        (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin (m - 1) → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hbr_comp
      simpa [aOf, u] using (hasDerivAt_pi.mp hproj i)
    have hmul := hexp_d.mul h1
    convert hmul using 1
    simp [b, aOf, hbr_at, packContactParams]; ring
  have hr_d : HasDerivAt r_dil A 0 := by
    rw [hasDerivAt_pi]
    intro i
    have h1 : HasDerivAt (fun ε : ℝ => rOf hm (branch (lam₀ - ε)) i) (-v i) 0 := by
      have haff : rOf hm = fun x => drOfCLM hm x + (fun j : Fin m => if j.1 = 0 then 1 else 0) := by
        ext x j; simp only [rOf, drOfCLM, Pi.add_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> ring
      have h2 : HasDerivAt (fun ε => rOf hm (branch (lam₀ - ε))) (-v) 0 := by
        rw [haff]
        have h3 := (drOfCLM hm).hasFDerivAt.comp_hasDerivAt 0 hbr_comp
        simpa [v] using h3.add_const (fun j : Fin m => if j.1 = 0 then 1 else 0)
      exact hasDerivAt_pi.mp h2 i
    have hmul := hexp_d.mul h1
    convert hmul using 1
    simp [A, hbr_at, rOf_packContactParams hm hr0]; ring
  have hlam_d : HasDerivAt lam_dil (-1 - c * lam₀) 0 := by
    convert hexp_d.mul hsub_d using 1; simp; ring
  have hgamma0 : ∀ i : Fin m, (a_dil 0, r_dil 0, lam_dil 0, r_dil 0 i) = (a₀, r₀, lam₀, r₀ i) := fun i => by
    dsimp [a_dil, r_dil, lam_dil]
    simp only [mul_zero, Real.exp_zero, one_mul, sub_zero, hbr_at, rOf_packContactParams hm hr0]
    rfl
  have hrel : ∀ j : Fin m, B j = A j - (-1 - c * lam₀) := fun j => by dsimp [A, B]; ring
  have hzero_val : ∀ i : Fin m,
      paramLaplaceFDeriv 0 (a₀, r₀, lam₀, r₀ i) (b, A, -1 - c * lam₀, A i) = 0 := by
    intro i
    have hgamma_d : HasDerivAt (fun ε => (a_dil ε, r_dil ε, lam_dil ε, r_dil ε i))
        (b, A, -1 - c * lam₀, A i) 0 :=
      ha_d.prodMk (hr_d.prodMk (hlam_d.prodMk (hasDerivAt_pi.mp hr_d i)))
    have hL_d : HasDerivAt (fun ε => paramLaplace 0 (a_dil ε, r_dil ε, lam_dil ε, r_dil ε i))
        (paramLaplaceFDeriv 0 (a₀, r₀, lam₀, r₀ i) (b, A, -1 - c * lam₀, A i)) 0 := by
      have h1 : HasFDerivAt (paramLaplace 0) (paramLaplaceFDeriv 0 (a₀, r₀, lam₀, r₀ i))
          (a_dil 0, r_dil 0, lam_dil 0, r_dil 0 i) := by
        rw [hgamma0 i]
        exact (hasStrictFDerivAt_paramLaplace 0 (p₀ := (a₀, r₀, lam₀, r₀ i)) ha₀ (hr_pos i)).hasFDerivAt
      exact h1.comp_hasDerivAt 0 hgamma_d
    have hev_zero : ∀ᶠ ε in 𝓝 (0 : ℝ),
        paramLaplace 0 (a_dil ε, r_dil ε, lam_dil ε, r_dil ε i) = 0 := by
      have hsub_cont : ContinuousAt (fun ε : ℝ => lam₀ - ε) 0 := by fun_prop
      have hev_sol : ∀ᶠ ε in 𝓝 (0 : ℝ), contactMap hm (branch (lam₀ - ε), lam₀ - ε) = 0 :=
        hsub_cont.eventually (by simpa using hbr_sol)
      filter_upwards [hev_sol] with ε hε
      rw [paramLaplace_zero]
      dsimp [a_dil, r_dil, lam_dil]
      rw [contact_laplace_dilation _ _ _ (Real.exp_pos (-c * ε)),
        mul_div_cancel_left₀ _ (Real.exp_pos (-c * ε)).ne']
      have hi0 := congrFun (congrArg Prod.fst hε) i
      dsimp [contactMap] at hi0
      rw [hi0, mul_zero]
    exact hL_d.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_zero)
  have hzero_der : ∀ i : Fin m, 0 < i.1 →
      paramLaplaceFDeriv 1 (a₀, r₀, lam₀, r₀ i) (b, A, -1 - c * lam₀, A i) = 0 := by
    intro i hi_pos
    let j : Fin (m - 1) := ⟨i.1 - 1, by omega⟩
    have hj_eq : (⟨j.1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [j]; omega)
    have hgamma_d : HasDerivAt (fun ε => (a_dil ε, r_dil ε, lam_dil ε, r_dil ε i))
        (b, A, -1 - c * lam₀, A i) 0 :=
      ha_d.prodMk (hr_d.prodMk (hlam_d.prodMk (hasDerivAt_pi.mp hr_d i)))
    have hL_d : HasDerivAt (fun ε => paramLaplace 1 (a_dil ε, r_dil ε, lam_dil ε, r_dil ε i))
        (paramLaplaceFDeriv 1 (a₀, r₀, lam₀, r₀ i) (b, A, -1 - c * lam₀, A i)) 0 := by
      have h1 : HasFDerivAt (paramLaplace 1) (paramLaplaceFDeriv 1 (a₀, r₀, lam₀, r₀ i))
          (a_dil 0, r_dil 0, lam_dil 0, r_dil 0 i) := by
        rw [hgamma0 i]
        exact (hasStrictFDerivAt_paramLaplace 1 (p₀ := (a₀, r₀, lam₀, r₀ i)) ha₀ (hr_pos i)).hasFDerivAt
      exact h1.comp_hasDerivAt 0 hgamma_d
    have hev_zero : ∀ᶠ ε in 𝓝 (0 : ℝ),
        paramLaplace 1 (a_dil ε, r_dil ε, lam_dil ε, r_dil ε i) = 0 := by
      have hsub_cont : ContinuousAt (fun ε : ℝ => lam₀ - ε) 0 := by fun_prop
      have hev_sol : ∀ᶠ ε in 𝓝 (0 : ℝ), contactMap hm (branch (lam₀ - ε), lam₀ - ε) = 0 :=
        hsub_cont.eventually (by simpa using hbr_sol)
      have hev_a : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ l : Fin m, 0 < a_dil ε l := by
        rw [eventually_all]; intro l
        have hc : ContinuousAt (fun ε => a_dil ε l) 0 := (hasDerivAt_pi.mp ha_d l).continuousAt
        exact hc.eventually (lt_mem_nhds (by simpa [a_dil, aOf, hbr_at, packContactParams] using ha₀ l))
      have hev_r : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < r_dil ε i := by
        have hc : ContinuousAt (fun ε => r_dil ε i) 0 := (hasDerivAt_pi.mp hr_d i).continuousAt
        exact hc.eventually (lt_mem_nhds (by simpa [r_dil, hbr_at, rOf_packContactParams hm hr0] using hr_pos i))
      filter_upwards [hev_sol, hev_a, hev_r] with ε hε hεa hεr
      rw [paramLaplace_one hεa (lam_dil ε) hεr]
      dsimp [a_dil, r_dil, lam_dil]
      rw [contact_laplace_deriv_dilation _ _ _ (Real.exp_pos (-c * ε)),
        mul_div_cancel_left₀ _ (Real.exp_pos (-c * ε)).ne']
      have hj0 := congrFun (congrArg Prod.snd hε) j
      dsimp [contactMap] at hj0
      rw [← hj_eq, rOf_succ hm (branch (lam₀ - ε)) j, hj0, mul_zero]
    exact hL_d.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_zero)
  refine ⟨?_, fun i hi_pos => ⟨?_, ?_⟩⟩
  · have h := hzero_val ⟨0, by omega⟩
    rw [paramLaplaceFDeriv_dilated_eq 0 ha₀ (hr_pos ⟨0, by omega⟩) hrel (A ⟨0, by omega⟩),
      paramLaplace_one ha₀ lam₀ (hr_pos ⟨0, by omega⟩), hr0] at h
    simp only [pow_zero, one_mul] at h
    change contactTangentLaplace a₀ r₀ b B 1 + A ⟨0, by omega⟩ * deriv (contactLaplace a₀ r₀ lam₀) 1 = 0 at h
    linarith
  · have h := hzero_val i
    rw [paramLaplaceFDeriv_dilated_eq 0 ha₀ (hr_pos i) hrel (A i),
      paramLaplace_one ha₀ lam₀ (hr_pos i), hct.2.1 i hi_pos, mul_zero, add_zero] at h
    simp only [pow_zero, one_mul] at h
    exact h
  · have h := hzero_der i hi_pos
    rw [paramLaplaceFDeriv_dilated_eq 1 ha₀ (hr_pos i) hrel (A i),
      paramLaplace_eq_iteratedDeriv 2 ha₀ lam₀ (hr_pos i)] at h
    have hder_Z : deriv (contactTangentLaplace a₀ r₀ b B) (r₀ i) =
        ∫ t in Ioi (0 : ℝ), (-t) ^ 1 * Real.exp (-r₀ i * t) *
          (contactTangentExpPoly a₀ r₀ b B t / exponentialMixture a₀ r₀ t) := by
      have hd := iteratedDeriv_laplace
        (V := fun t => contactTangentExpPoly a₀ r₀ b B t / exponentialMixture a₀ r₀ t)
        (fun w hw => integrable_contactTangent ha₀ b B hw) 1 (hr_pos i)
      rw [iteratedDeriv_one] at hd
      unfold contactTangentLaplace
      rw [hd, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    rw [← hder_Z] at h
    linarith

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

