import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.CountableMixture
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Independence.Basic

/-!
# Cited Literature Inputs for Spherical-Code Entropy Barriers

Published external theorems cited in `main.tex` are encoded here as explicit hypothesis
structures (never as Lean `axiom`s), each accompanied by a non-vacuity proof:

1. `CsiszarIProjectionInput`: Csiszár's (1975) $I$-projection exponential-family characterization
   for finite-support centered laws on $\mathbb{R}^d$.
2. `WeakLimitCouplingInput`: Prokhorov tightness + weak lower semicontinuity of relative entropy
   (Billingsley / Posner 1975) for passing from quantized lifted couplings to general $L^2$ laws.
3. `SatisfiesT2` and `GaussianRadialInput`: Talagrand's (1996) Gaussian $T_2(1/n)$ transportation
   cost inequality and the polar decomposition $\gamma_n = \mathrm{Law}(R U)$ with
   $R \sim \chi_n/\sqrt{n}$, $U \sim \sigma_{n-1}$.
4. `BerbeeCouplingInput`: Berbee's (1979, Sec. 4.2) coupling lemma for $\beta$-mixing blocks.
5. `SphericalCapAsymptoticsInput`: Chabauty (1953) / Shannon (1959) / Wyner (1965) cap-volume
   covering and packing rate bounds for $M(n, \theta)$.
-/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory MeasureTheory.Measure InformationTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology BigOperators

/-- Convenient abbreviation for $n$-dimensional Euclidean space. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A coupling of two probability measures `P` and `Q` on `E` is a probability measure `γ` on
`E × E` with marginals `P` and `Q`. -/
def IsCoupling {E : Type*} [MeasurableSpace E] (P Q : Measure E) (γ : Measure (E × E)) : Prop :=
  IsProbabilityMeasure γ ∧ γ.map Prod.fst = P ∧ γ.map Prod.snd = Q

/-- Squared quadratic Wasserstein distance bounded by `ε` via an explicit coupling. -/
def HasW2SqLe {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P Q : Measure E) (ε : ℝ) : Prop :=
  ∃ γ : Measure (E × E), IsCoupling P Q γ ∧
    Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ 2) γ ∧
    (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ) ≤ ε

/-- A probability measure `P₀` on `E` satisfies Talagrand's quadratic transportation inequality
`T₂(c)` if every `Q` with finite `klDiv Q P₀` admits a coupling with squared $L^2$ cost at most
`2 * c * (klDiv Q P₀).toReal`. -/
def SatisfiesT2 {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P₀ : Measure E) (c : ℝ) : Prop :=
  ∀ Q : Measure E, IsProbabilityMeasure Q → klDiv Q P₀ ≠ ⊤ →
    HasW2SqLe Q P₀ (2 * c * (klDiv Q P₀).toReal)

/-- Csiszár (1975) finite-support $I$-projection characterization for a centered finite-support
law `μ` on `Euc d` with positive second moment `d * v` and target correlation `r ∈ (0, 1)`. -/
def CsiszarIProjectionProp (d : ℕ) (ι : Type*) [Fintype ι]
    (pts : ι → Euc d) (w : ι → ℝ) (v r : ℝ) : Prop :=
  ∃ (Q : ι → ι → ℝ) (a : ι → ℝ) (lam : ℝ),
    (∀ i j, 0 < Q i j) ∧
    (∀ i j, Q i j = Q j i) ∧
    (∀ i, ∑ j, Q i j = w i) ∧
    (∀ i, 0 < a i) ∧
    (∀ i j, Q i j = a i * a j * Real.exp (lam * ⟪pts i, pts j⟫_ℝ) * (w i * w j)) ∧
    (∑ i, ∑ j, Q i j * ⟪pts i, pts j⟫_ℝ = r * (d : ℝ) * v)

/-- Prokhorov tightness + weak lower semicontinuity of `klDiv` for a sequence of symmetric
self-couplings `Q_m ∈ Π(μ, μ)` whose inner-product expectations converge to `target` (under
uniform integrability of `⟪x, y⟫_ℝ`) and whose KL divergences are bounded by `B`. -/
def WeakLimitCouplingProp {d : ℕ} (μ : Measure (Euc d)) (target B : ℝ) : Prop :=
  (∀ m : ℕ, ∃ Qm : Measure (Euc d × Euc d),
    IsCoupling μ μ Qm ∧ Qm.map Prod.swap = Qm ∧
    klDiv Qm (μ.prod μ) ≤ ENNReal.ofReal B ∧
    |((∫ z : Euc d × Euc d, ⟪z.1, z.2⟫_ℝ ∂Qm) - target)| ≤ 1 / ((m : ℝ) + 1)) →
  ∃ Q : Measure (Euc d × Euc d),
    IsCoupling μ μ Q ∧ Q.map Prod.swap = Q ∧
    (∫ z : Euc d × Euc d, ⟪z.1, z.2⟫_ℝ ∂Q) = target ∧
    klDiv Q (μ.prod μ) ≤ ENNReal.ofReal B

/-- Talagrand (1996) Gaussian $T_2(1/n)$ and polar decomposition $\gamma_n = \mathrm{Law}(R U)$
for uniform surface measure $\sigma_{n-1}$ and $R \sim \chi_n/\sqrt{n}$. -/
structure GaussianRadialModel (n : ℕ) where
  sigma : Measure (Euc n)
  gamma : Measure (Euc n)
  chiRadius : Measure ℝ
  hSigmaProb : IsProbabilityMeasure sigma
  hGammaProb : IsProbabilityMeasure gamma
  hChiProb : IsProbabilityMeasure chiRadius
  hSigmaUnit : ∀ᵐ x ∂sigma, ‖x‖ = 1
  hChiPos : ∀ᵐ r ∂chiRadius, 0 < r
  hPolar : radialLaw sigma chiRadius = gamma
  hChiVar : Integrable (fun r : ℝ => (r ^ 2 - 1) ^ 2) chiRadius ∧
    (∫ r : ℝ, (r ^ 2 - 1) ^ 2 ∂chiRadius) = 2 / (n : ℝ)
  hT2 : SatisfiesT2 gamma (1 / (n : ℝ))

/-- Berbee's (1979, Sec. 4.2) coupling lemma packaged for `K` blocks in `Euc n` with
block-to-past $\beta$-mixing bound `β`. -/
structure BerbeeBlockCoupling {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n K : ℕ)
    (U : Fin K → Ω → Euc n) (β : ℝ) where
  Ω' : Type*
  mΩ' : MeasurableSpace Ω'
  μ' : Measure Ω'
  hProb' : IsProbabilityMeasure μ'
  U' : Fin K → Ω' → Euc n
  Ut : Fin K → Ω' → Euc n
  hU'_meas : ∀ j, Measurable (U' j)
  hUt_meas : ∀ j, Measurable (Ut j)
  hLawU : μ'.map (fun ω => ∑ j : Fin K, U' j ω) = μ.map (fun ω => ∑ j : Fin K, U j ω)
  hMarg : ∀ j, μ'.map (Ut j) = μ.map (U j)
  hIndep : ProbabilityTheory.iIndepFun Ut μ'
  hDiffProb : μ'.real {ω | ∃ j : Fin K, U' j ω ≠ Ut j ω} ≤ ((K - 1 : ℕ) : ℝ) * β

/-- Identity coupling, including zero or one block and any independent pair.
The auxiliary space has the same universe as the original space. -/
theorem berbee_identity_witness.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n K : ℕ)
    (U : Fin K → Ω → Euc n) (β : ℝ) (hβ : 0 ≤ β)
    (hm : ∀ j, Measurable (U j)) (hi : ProbabilityTheory.iIndepFun U μ) :
    Nonempty (BerbeeBlockCoupling.{u, u} μ n K U β) := by
  refine ⟨⟨Ω, mΩ, μ, inferInstance, U, U, hm, hm, rfl, fun _ => rfl, hi, ?_⟩⟩
  have hzero : {ω | ∃ j : Fin K, U j ω ≠ U j ω} = (∅ : Set Ω) := by ext; simp
  rw [hzero, measureReal_empty]
  positivity

/-- For zero or one block the identity construction needs no independence input. -/
theorem berbee_small_witness.{u} {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n K : ℕ) [Subsingleton (Fin K)]
    (U : Fin K → Ω → Euc n) (β : ℝ) (hβ : 0 ≤ β)
    (hm : ∀ j, Measurable (U j)) :
    Nonempty (BerbeeBlockCoupling.{u, u} μ n K U β) :=
  berbee_identity_witness μ n K U β hβ hm ProbabilityTheory.iIndepFun.of_subsingleton

/-! ### Non-vacuity proofs for all cited input structures -/

/-- Non-vacuity of `CsiszarIProjectionProp`: verified explicitly on the Rademacher law
on `Euc 1` at `r = 1/2`. -/
theorem csiszarIProjectionProp_nonvacuous :
    let pts : Bool → Euc 1 := fun b =>
      EuclideanSpace.single 0 (if b then (1 : ℝ) else -1)
    let w : Bool → ℝ := fun _ => 1 / 2
    CsiszarIProjectionProp 1 Bool pts w 1 (1 / 2) := by
  intro pts w
  let r : ℝ := 1 / 2
  let Q : Bool → Bool → ℝ := fun i j => if i = j then (1 + r) / 4 else (1 - r) / 4
  let a : Bool → ℝ := fun _ => ((1 - r ^ 2) : ℝ) ^ ((1 : ℝ) / 4)
  let lam : ℝ := (1 / 2) * Real.log ((1 + r) / (1 - r))
  refine ⟨Q, a, lam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp [Q, r]; split_ifs <;> norm_num
  · intro i j; dsimp [Q]; by_cases h : i = j <;> simp [h, eq_comm]
  · intro i; cases i <;> simp [Q, w, r] <;> norm_num
  · intro _; dsimp [a, r]; positivity
  · intro i j
    have h1 : 0 < (1 - r ^ 2 : ℝ) := by dsimp [r]; norm_num
    have ha2 : a i * a j = Real.sqrt (1 - r ^ 2) := by
      dsimp [a]
      rw [← Real.rpow_add h1, Real.sqrt_eq_rpow]
      norm_num
    have hinner : ⟪pts i, pts j⟫_ℝ = if i = j then 1 else -1 := by
      cases i <;> cases j <;> simp [pts, EuclideanSpace.inner_single_left, PiLp.single_apply]
    rw [ha2, hinner]
    have hpos : (0 : ℝ) < (1 + 1 / 2) / (1 - 1 / 2) := by norm_num
    have hpos_val : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) *
        Real.exp ((1 / 2 : ℝ) * Real.log ((1 + 1 / 2) / (1 - 1 / 2))) = 3 / 2 := by
      rw [show (1 / 2 : ℝ) * Real.log ((1 + 1 / 2) / (1 - 1 / 2)) =
          Real.log (((1 + 1 / 2) / (1 - 1 / 2)) ^ ((1 : ℝ) / 2)) by rw [Real.log_rpow hpos],
        Real.exp_log (Real.rpow_pos_of_pos hpos _), ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul (by norm_num)]
      have h9 : (1 - (1 / 2 : ℝ) ^ 2) * ((1 + 1 / 2) / (1 - 1 / 2)) = (3 / 2 : ℝ) ^ 2 := by
        norm_num
      rw [h9, Real.sqrt_sq (by norm_num)]
    have hneg_val : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) *
        Real.exp (-((1 / 2 : ℝ) * Real.log ((1 + 1 / 2) / (1 - 1 / 2)))) = 1 / 2 := by
      rw [Real.exp_neg,
        show (1 / 2 : ℝ) * Real.log ((1 + 1 / 2) / (1 - 1 / 2)) =
          Real.log (((1 + 1 / 2) / (1 - 1 / 2)) ^ ((1 : ℝ) / 2)) by rw [Real.log_rpow hpos],
        Real.exp_log (Real.rpow_pos_of_pos hpos _), ← Real.sqrt_eq_rpow,
        ← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num)]
      have h14 : (1 - (1 / 2 : ℝ) ^ 2) * ((1 + 1 / 2) / (1 - 1 / 2))⁻¹ = (1 / 2 : ℝ) ^ 2 := by
        norm_num
      rw [h14, Real.sqrt_sq (by norm_num)]
    cases i <;> cases j <;> dsimp [Q, w, lam, r]
    · simp only [mul_one]; linarith [hpos_val]
    · simp only [mul_neg, mul_one]; linarith [hneg_val]
    · simp only [mul_neg, mul_one]; linarith [hneg_val]
    · simp only [mul_one]; linarith [hpos_val]
  · simp [Q, pts, r, EuclideanSpace.inner_single_left, PiLp.single_apply]
    norm_num

/-- Non-vacuity of `WeakLimitCouplingProp`: satisfied trivially by the Dirac measure at `0`. -/
theorem weakLimitCouplingProp_nonvacuous :
    WeakLimitCouplingProp (d := 1) (Measure.dirac (0 : Euc 1)) 0 0 := by
  intro _
  refine ⟨(Measure.dirac (0 : Euc 1)).prod (Measure.dirac 0), ?_, ?_, ?_, ?_⟩
  · refine ⟨inferInstance, ?_, ?_⟩ <;> simp [Measure.map_fst_prod, Measure.map_snd_prod]
  · simp [Measure.prod_swap]
  · rw [Measure.dirac_prod_dirac, integral_dirac]; simp
  · simp [klDiv_self]

private theorem satisfiesT2_dirac_at {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (a : E) (c : ℝ) : SatisfiesT2 (Measure.dirac a) c := by
  intro Q hQ hfin
  have hac : Q ≪ Measure.dirac a := by
    by_contra hnot
    exact hfin (klDiv_of_not_ac hnot)
  have hQeq : Q = Measure.dirac a := by
    have hcompl : Q ({a}ᶜ) = 0 := hac (by simp)
    ext s hs
    by_cases h0 : a ∈ s
    · have h1 : Q s + Q sᶜ = 1 := by
        rw [← measure_union disjoint_compl_right hs.compl, Set.union_compl_self, measure_univ]
      have hsc : Q sᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr h0)) hcompl
      rw [hsc, add_zero] at h1
      simp [h1, h0]
    · have hs0 : Q s = 0 := measure_mono_null (Set.subset_compl_singleton_iff.mpr h0) hcompl
      simp [hs0, h0]
  subst hQeq
  refine ⟨(Measure.dirac a).prod (Measure.dirac a), ?_, ?_, ?_⟩
  · refine ⟨inferInstance, ?_, ?_⟩ <;> simp [Measure.map_fst_prod, Measure.map_snd_prod]
  · rw [Measure.dirac_prod_dirac]; exact integrable_dirac (by simp)
  · rw [Measure.dirac_prod_dirac, integral_dirac]
    simp [klDiv_self]

theorem satisfiesT2_dirac {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (c : ℝ) : SatisfiesT2 (Measure.dirac (0 : E)) c :=
  satisfiesT2_dirac_at 0 c

/-- Consistency of the abstract radial fields only. This point mass does not satisfy
the additional standard-Gaussian premise of the concrete Theorem 4(a). -/
theorem radial_fields_nonempty {n : ℕ} (hn : 2 ≤ n) : Nonempty (GaussianRadialModel n) := by
  let v : Euc n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  let r : ℝ := Real.sqrt (1 + Real.sqrt (2 / (n : ℝ)))
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single, PiLp.norm_single]
  have hr : 0 < r := by dsimp [r]; positivity
  have he : (r ^ 2 - 1) ^ 2 = 2 / (n : ℝ) := by
    dsimp [r]
    rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sq_sqrt (by positivity)]
  refine ⟨⟨Measure.dirac v, Measure.dirac (r • v), Measure.dirac r,
    inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_, satisfiesT2_dirac_at _ _⟩⟩
  · simp [hv]
  · simp [hr]
  · rw [radialLaw, Measure.dirac_prod_dirac, Measure.map_dirac]
  · exact ⟨integrable_dirac (by simp), by rw [integral_dirac]; exact he⟩

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
