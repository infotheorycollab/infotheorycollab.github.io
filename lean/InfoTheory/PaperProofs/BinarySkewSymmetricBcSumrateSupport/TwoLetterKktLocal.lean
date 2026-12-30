import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.TwoLetterKkt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Local two-letter KKT bounds on the BSSC

These analytic steps connect the likelihood-coordinate derivatives and the local
minorants to the converse values for arbitrary auxiliary alphabets.
-/

open scoped BigOperators Topology
open MeasureTheory Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Known.Operational

/-- A segment-wide curvature bound above `μ` gives the tangent quadratic lower bound. -/
theorem kkt_tangent_quadratic_lower_bound
    (g d D : ℝ → ℝ) (μ : ℝ)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (d t) t)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt d (D t) t)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, μ ≤ D t) : g 0 + d 0 + μ / 2 ≤ g 1 := by
  let f (t : ℝ) := g t - g 0 - d 0 * t
  let f' (t : ℝ) := d t - d 0
  have hf (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f (f' t) t := by
    have hlin : HasDerivAt (fun z : ℝ => d 0 * z) (d 0) t := by
      simpa only [id, mul_one] using (hasDerivAt_id t).const_mul (d 0)
    exact ((hg t ht).sub_const (g 0)).sub hlin
  have hf' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f' (D t) t := (hd t ht).sub_const (d 0)
  have h := kkt_gap_of_second_derivative f f' D μ (by simp [f]) (by simp [f']) hf hf' hD
  dsimp [f] at h
  linarith
private lemma phi_k_differentiableAt_positive {k : ℕ} (p : ProbDist (BoolVec k))
    (θ : BoolVec k → ℝ) (hθ : ∀ x, 0 < θ x) : DifferentiableAt ℝ (fun y => phi_k k y p) θ := by
  let q (y : BoolVec k → ℝ) := ∑ x, p.pmf x * y x
  have hq : 0 < q θ := by
    obtain ⟨x, hx⟩ : ∃ x, 0 < p.pmf x := by
      by_contra! h
      have hz : ∑ x, p.pmf x = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (h x) (p.nonneg x)
      linarith [p.sum_one]
    exact (mul_pos hx (hθ x)).trans_le
      (Finset.single_le_sum (fun y _ => mul_nonneg (p.nonneg y) (hθ y).le) (Finset.mem_univ x))
  have hCoord (x : BoolVec k) : DifferentiableAt ℝ (fun y : BoolVec k → ℝ => y x) θ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BoolVec k => ℝ) x).differentiableAt
  have hqDiff : DifferentiableAt ℝ q θ :=
    DifferentiableAt.fun_sum fun x _ => (hCoord x).const_mul (p.pmf x)
  have hA : DifferentiableAt ℝ (fun y : BoolVec k → ℝ => ∑ x, p.pmf x * (y x * log2 (y x))) θ := by
    refine DifferentiableAt.fun_sum fun x _ => ?_
    have hLog : DifferentiableAt ℝ (fun y : BoolVec k → ℝ => log2 (y x)) θ := by
      simpa only [log2, div_eq_mul_inv] using ((hCoord x).log (hθ x).ne').mul_const ((Real.log 2)⁻¹)
    exact ((hCoord x).mul hLog).const_mul (p.pmf x)
  have hB : DifferentiableAt ℝ (fun y => q y * log2 (q y)) θ := by
    have hLog : DifferentiableAt ℝ (fun y => log2 (q y)) θ := by
      simpa only [log2, div_eq_mul_inv] using (hqDiff.log hq.ne').mul_const ((Real.log 2)⁻¹)
    exact hqDiff.mul hLog
  have hPos : ∀ᶠ y : BoolVec k → ℝ in 𝓝 θ, ∀ i, 0 < y i := by
    rw [Filter.eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually_const_lt (hθ i)
  refine (hA.sub hB).congr_of_eventuallyEq ?_
  filter_upwards [hPos] with y hy
  exact phi_k_pos_eq hy p

private lemma kkt_mirror_differentiableAt {k : ℕ} (cw : ChordWitness) (θ : BoolVec k → ℝ)
    (hθ : ∀ x, 0 < θ x) : DifferentiableAt ℝ (cw.ell_k k) θ := by
  have h (p : ProbDist (BoolVec k)) := phi_k_differentiableAt_positive p θ hθ
  have hA := (DifferentiableAt.fun_sum (u := Finset.univ) fun s _ =>
    (h (cw.pOuter s)).const_mul (cw.wOuter s)).const_mul (-(1 - cw.lam))
  have hB := (DifferentiableAt.fun_sum (u := Finset.univ) fun s _ =>
    (DifferentiableAt.fun_sum (u := Finset.univ) fun a _ =>
      (h (cw.pInner s a)).const_mul (cw.wInner s a)).const_mul (cw.wOuter s)).const_mul (2 : ℝ)
  have hC := (DifferentiableAt.fun_sum (u := Finset.univ) fun b _ =>
    (h ((cw.pB b).map (tauBoolVecEquiv k).symm)).const_mul (cw.wB b)).const_mul (1 - cw.lam)
  have hD := (DifferentiableAt.fun_sum (u := Finset.univ) fun b _ =>
    (h (cw.pB b)).const_mul (cw.wB b)).const_mul (1 + cw.lam)
  exact ((hA.add hB).add hC).sub hD

private lemma kkt_single_differentiableAt {k : ℕ} (cw : ChordWitness) (θ : BoolVec k → ℝ)
    (hθ : ∀ x, 0 < θ x) : DifferentiableAt ℝ (cw.ell_kJ k) θ := by
  let τ := tauBoolVecEquiv k
  let flip (y : BoolVec k → ℝ) := y ∘ τ.symm
  have hFlip : DifferentiableAt ℝ flip θ := by
    apply differentiableAt_pi.mpr
    intro x
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BoolVec k => ℝ) (τ.symm x)).differentiableAt
  have hA := kkt_mirror_differentiableAt cw θ hθ
  have hB := (kkt_mirror_differentiableAt cw (flip θ) (fun x => hθ (τ.symm x))).comp θ hFlip
  change DifferentiableAt ℝ (fun y => (cw.ell_k k y + cw.ell_k k (flip y)) / 2) θ
  simpa only [div_eq_mul_inv, Pi.add_apply, Function.comp_apply] using (hA.add hB).mul_const ((2 : ℝ)⁻¹)

private lemma hasDerivAt_affine_vector {ι : Type*} [Fintype ι] (θ v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => fun x => θ x + t * v x) v 0 := by
  refine hasDerivAt_pi.mpr fun x => ?_
  simpa only [id, one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const (v x)).const_add (θ x))

/-- For a differentiable finite-coordinate kernel, the line derivative is the direction paired with the gradient. -/
theorem hasDerivAt_line_of_coordinate_derivatives {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (θ v gradient : ι → ℝ) (hf : DifferentiableAt ℝ f θ)
    (hcoord : ∀ i, HasDerivAt
      (fun t : ℝ => f (fun j => θ j + t * (if j = i then 1 else 0))) (gradient i) 0) :
    HasDerivAt (fun t : ℝ => f (fun i => θ i + t * v i)) (∑ i, gradient i * v i) 0 := by
  let e (i j : ι) : ℝ := if j = i then 1 else 0
  have hCore (v' : ι → ℝ) : HasDerivAt (fun t : ℝ => f (fun i => θ i + t * v' i))
      (fderiv ℝ f θ v') 0 := by
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_affine_vector θ v') (by ext i; simp)
  have he (i : ι) : fderiv ℝ f θ (e i) = gradient i := (hCore (e i)).unique (hcoord i)
  have hsum : (∑ i : ι, v i • e i) = v := by
    ext x
    simp [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  have h := hCore v
  have hV : fderiv ℝ f θ v = ∑ i, gradient i * v i := by
    calc fderiv ℝ f θ v = fderiv ℝ f θ (∑ i : ι, v i • e i) := congrArg _ hsum.symm
      _ = ∑ i, gradient i * v i := by
        simp only [map_sum, map_smul, he, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simpa only [hV] using h
/-- A Blackwell measure only needs the affine minorant on the subset carrying its mass. -/
theorem kLetter_kkt_ae_lower_bound {k : ℕ} (hk : 1 ≤ k) (lam0 lam1 : ℝ)
    (ell : (BoolVec k → ℝ) → ℝ) (ν : BlackwellMeasure k)
    (hInt : Integrable ell ν.measure)
    (hDom : ∀ᵐ θ ∂ν.measure, (∑ x, kLetterMultiplier k lam0 lam1 x * θ x) ≤ ell θ) :
    lam0 + lam1 ≤ (k : ℝ)⁻¹ * ∫ θ, ell θ ∂ν.measure := by
  let affine (θ : BoolVec k → ℝ) := ∑ x, kLetterMultiplier k lam0 lam1 x * θ x
  have hCoord (x : BoolVec k) : Integrable (fun θ : BoolVec k → ℝ => θ x) ν.measure := by
    refine Integrable.of_bound (continuous_apply x).aestronglyMeasurable 1 ?_
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (hθ.1 x)]
    exact (Finset.single_le_sum (fun y _ => hθ.1 y) (Finset.mem_univ x)).trans_eq hθ.2
  have hAffInt : Integrable affine ν.measure :=
    integrable_finset_sum' _ fun x _ => (hCoord x).const_mul _
  let majorant (θ : BoolVec k → ℝ) := max (affine θ) (ell θ)
  have hMajorantInt : Integrable majorant ν.measure := hAffInt.sup hInt
  have hEq : majorant =ᵐ[ν.measure] ell := hDom.mono fun _ h => max_eq_right h
  have h := kLetter_kkt_delta_lower_bound hk lam0 lam1 0 majorant ν hMajorantInt
    (fun θ _ => by simpa only [sub_zero] using le_max_left (affine θ) (ell θ))
  rw [integral_congr_ae hEq] at h
  simpa only [mul_zero, sub_zero] using h

private lemma kkt_mirror_kernel_integrable {k : ℕ} (cw : ChordWitness) (ν : BlackwellMeasure k) :
    Integrable (cw.ell_k k) ν.measure := by
  have hA := (integrable_finset_sum' Finset.univ fun s _ =>
    (phi_k_integrable ν (cw.pOuter s)).const_mul (cw.wOuter s)).const_mul (-(1 - cw.lam))
  have hB := (integrable_finset_sum' Finset.univ fun s _ =>
    (integrable_finset_sum' Finset.univ fun a _ =>
      (phi_k_integrable ν (cw.pInner s a)).const_mul (cw.wInner s a)).const_mul (cw.wOuter s)).const_mul (2 : ℝ)
  have hC := (integrable_finset_sum' Finset.univ fun b _ =>
    (phi_k_integrable ν ((cw.pB b).map (tauBoolVecEquiv k).symm)).const_mul (cw.wB b)).const_mul (1 - cw.lam)
  have hD := (integrable_finset_sum' Finset.univ fun b _ =>
    (phi_k_integrable ν (cw.pB b)).const_mul (cw.wB b)).const_mul (1 + cw.lam)
  exact ((hA.add hB).add hC).sub hD

private lemma kkt_single_kernel_integrable {k : ℕ} (cw : ChordWitness) (ν : BlackwellMeasure k) :
    Integrable (cw.ell_kJ k) ν.measure := by
  have hFlip := (kkt_mirror_kernel_integrable cw (ν.reindex (tauBoolVecEquiv k))).comp_measurable
    (Measurable.of_eval fun x => measurable_pi_apply ((tauBoolVecEquiv k).symm x))
  exact ((kkt_mirror_kernel_integrable cw ν).add hFlip).div_const 2

/-- Local KKT minorants imply the per-letter converse values for auxiliary laws carried by the certified region. -/
theorem bssc_kLetter_chord_minorants_ae {k : ℕ} (hk : 1 ≤ k) (cw : ChordWitness)
    (lam0 lam1 : ℝ) (ν : BlackwellMeasure k) :
    let IY := (marginalFst (bcPower binarySkewSymmetricBC k)).mutualInfo
    let IZ := (marginalSnd (bcPower binarySkewSymmetricBC k)).mutualInfo
    let lower := cw.C0 (f_a (1 / 2)) + lam0 + lam1
    let affine (θ : BoolVec k → ℝ) := ∑ x, kLetterMultiplier k lam0 lam1 x * θ x
    ((∀ᵐ θ ∂ν.measure, affine θ ≤ cw.ell_k k θ) →
      lower ≤ (k : ℝ)⁻¹ * funcFGKlam IY IZ cw.lam ν (ν.reindex (tauBoolVecEquiv k)) ProbDist.uniform) ∧
    (cw.lam = 0 → (∀ᵐ θ ∂ν.measure, affine θ ≤ cw.ell_kJ k θ) →
      lower ≤ (k : ℝ)⁻¹ * funcFJ IY IZ ν ProbDist.uniform) := by
  dsimp only
  have h := bssc_kLetter_chord_minorants hk cw ν
  dsimp only at h
  constructor
  · intro hDom
    have hLower := kLetter_kkt_ae_lower_bound hk lam0 lam1 _ ν (kkt_mirror_kernel_integrable cw ν) hDom
    linarith only [h.1, hLower]
  · intro hlam hDom
    have hLower := kLetter_kkt_ae_lower_bound hk lam0 lam1 _ ν (kkt_single_kernel_integrable cw ν) hDom
    linarith only [h.2 hlam, hLower]

/-- A lower curvature certificate on a segment gives the tangent quadratic lower bound. -/
theorem kkt_segment_quadratic {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) (θ₀ θ multiplier : ι → ℝ) (μ : ℝ)
    (hStationary : HasDerivAt (fun t : ℝ => f (fun i => θ₀ i + t * (θ i - θ₀ i)))
      (∑ i, multiplier i * (θ i - θ₀ i)) 0)
    (hFirst : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (fun t : ℝ => f (fun i => θ₀ i + t * (θ i - θ₀ i))) t)
    (hSecond : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d₂, HasDerivAt
      (deriv (fun t : ℝ => f (fun i => θ₀ i + t * (θ i - θ₀ i)))) d₂ t ∧
      μ * (∑ i, (θ i - θ₀ i) ^ 2) ≤ d₂) :
    f θ₀ + (∑ i, multiplier i * (θ i - θ₀ i)) + μ / 2 * (∑ i, (θ i - θ₀ i) ^ 2) ≤ f θ := by
  let g (t : ℝ) := f (fun i => θ₀ i + t * (θ i - θ₀ i))
  let d₂ (t : ℝ) := deriv (deriv g) t
  have hSecond' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (deriv g) (d₂ t) t := by
    obtain ⟨d, hd, _⟩ := hSecond t ht
    have heq : d₂ t = d := hd.deriv
    rwa [heq]
  have hBounds (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : μ * (∑ i, (θ i - θ₀ i) ^ 2) ≤ d₂ t := by
    obtain ⟨d, hd, hle⟩ := hSecond t ht
    have heq : d₂ t = d := hd.deriv
    rwa [heq]
  have h := kkt_tangent_quadratic_lower_bound g (deriv g) d₂ (μ * ∑ i, (θ i - θ₀ i) ^ 2)
    (fun t ht => (hFirst t ht).hasDerivAt) hSecond' hBounds
  have h0 : g 0 = f θ₀ := by simp [g]
  have h1 : g 1 = f θ := by simp [g]
  have hD0 : deriv g 0 = ∑ i, multiplier i * (θ i - θ₀ i) := hStationary.deriv
  rw [h0, h1, hD0] at h
  linarith only [h]

/-- Every noncentral point has a positive KKT gap when the contact has strictly positive curvature. -/
theorem kkt_strict_gap_of_curvature {ι : Type*} [Fintype ι] {θ₀ θ : ι → ℝ} {g μ : ℝ}
    (hμ : 0 < μ) (h : μ / 2 * (∑ i, (θ i - θ₀ i) ^ 2) ≤ g) :
    0 ≤ g ∧ (θ ≠ θ₀ → 0 < g) := by
  refine ⟨(by positivity : 0 ≤ μ / 2 * (∑ i, (θ i - θ₀ i) ^ 2)).trans h, ?_⟩
  intro hne
  obtain ⟨i, hi⟩ : ∃ i, θ i ≠ θ₀ i := by
    by_contra! hn
    exact hne (funext hn)
  have hS : 0 < ∑ i, (θ i - θ₀ i) ^ 2 :=
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)).trans_le
      (Finset.single_le_sum (fun x _ => sq_nonneg (θ x - θ₀ x)) (Finset.mem_univ i))
  exact (by positivity : 0 < μ / 2 * (∑ i, (θ i - θ₀ i) ^ 2)).trans_le h

private noncomputable def dcLogSumFirst {n K M : ℕ}
    (α : Fin n → ℝ) (c : Fin K → ℝ) (d : Fin M → ℝ)
    (p : Fin K → Fin n → ℝ) (q : Fin M → Fin n → ℝ) (θ v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, α i * (v i * log2 (θ i) + v i / Real.log 2)) +
  (∑ k : Fin K, c k * ((∑ i, p k i * v i) * log2 (∑ i, p k i * θ i) + (∑ i, p k i * v i) / Real.log 2)) -
  (∑ m : Fin M, d m * ((∑ i, q m i * v i) * log2 (∑ i, q m i * θ i) + (∑ i, q m i * v i) / Real.log 2))

private lemma weighted_line_log_hasDerivAt {n : ℕ} (p θ v : Fin n → ℝ)
    (hPos : 0 < ∑ i, p i * θ i) :
    HasDerivAt (fun t : ℝ => (∑ i, p i * (θ i + t * v i)) * log2 (∑ i, p i * (θ i + t * v i)))
      ((∑ i, p i * v i) * log2 (∑ i, p i * θ i) + (∑ i, p i * v i) / Real.log 2) 0 := by
  have h := (linear_mul_log2_hasSecondDerivAt (b := ∑ i, p i * v i) hPos).1
  convert h using 1
  funext t
  have hLin : ∑ i, p i * (θ i + t * v i) = (∑ i, p i * θ i) + (∑ i, p i * v i) * t := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hLin]

private lemma dcLogSumFirst_hasDerivAt {n K M : ℕ} (α : Fin n → ℝ) (c : Fin K → ℝ) (d : Fin M → ℝ)
    (p : Fin K → Fin n → ℝ) (q : Fin M → Fin n → ℝ) (θ v : Fin n → ℝ)
    (hθ : ∀ i, 0 < θ i) (hp : ∀ k, 0 < ∑ i, p k i * θ i) (hq : ∀ m, 0 < ∑ i, q m i * θ i) :
    HasDerivAt (fun t : ℝ => dcLogSum α c d p q (fun i => θ i + t * v i))
      (dcLogSumFirst α c d p q θ v) 0 := by
  have hA := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun i _ =>
    ((linear_mul_log2_hasSecondDerivAt (b := v i) (hθ i)).1).const_mul (α i)
  have hB := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin K))) fun k _ =>
    (weighted_line_log_hasDerivAt (p k) θ v (hp k)).const_mul (c k)
  have hC := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin M))) fun m _ =>
    (weighted_line_log_hasDerivAt (q m) θ v (hq m)).const_mul (d m)
  convert (hA.add hB).sub hC using 1
  · funext t
    simp only [dcLogSum, Pi.add_apply, Pi.sub_apply, mul_comm t (v _)]
  · rfl

private lemma hasDerivAt_recenter {a : ℝ} {f : ℝ → ℝ} {g : ℝ → ℝ} {d : ℝ}
    (h : HasDerivAt g d 0) (hShift : ∀ t, f t = g (t - a)) : HasDerivAt f d a := by
  have hs : HasDerivAt (fun t : ℝ => t - a) 1 a := (hasDerivAt_id a).sub_const a
  have hc := h.comp_of_eq a hs (sub_self a).symm
  have hFun : f = fun t => g (t - a) := funext hShift
  rw [hFun]
  change HasDerivAt (g ∘ fun t => t - a) d a
  simpa only [mul_one] using hc

/-- The actual second derivative along a line dominates the Loewner quadratic form on a positive box. -/
theorem dcLogSum_deriv_deriv_ge_loewner {n K M : ℕ}
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i)
    (c : Fin K → ℝ) (hc : ∀ k, 0 ≤ c k)
    (d : Fin M → ℝ) (hd : ∀ m, 0 ≤ d m)
    (p : Fin K → Fin n → ℝ) (hp : ∀ k i, 0 ≤ p k i)
    (q : Fin M → Fin n → ℝ) (hq : ∀ m i, 0 ≤ q m i)
    (lo hi θ v : Fin n → ℝ) (a : ℝ)
    (hlo : ∀ i, 0 < lo i)
    (hθ : ∀ i, lo i ≤ θ i + a * v i ∧ θ i + a * v i ≤ hi i)
    (hpl : ∀ k, 0 < ∑ i, p k i * lo i) (hql : ∀ m, 0 < ∑ i, q m i * lo i) :
    ∃ g₂,
      HasDerivAt (deriv (fun t : ℝ => dcLogSum α c d p q (fun i => θ i + t * v i))) g₂ a ∧
      (Real.log 2)⁻¹ * ((∑ i : Fin n, α i * (v i) ^ 2 / hi i) +
        (∑ k : Fin K, c k * (∑ i, p k i * v i) ^ 2 / (∑ i, p k i * hi i)) -
        (∑ m : Fin M, d m * (∑ i, q m i * v i) ^ 2 / (∑ i, q m i * lo i))) ≤ g₂ := by
  let path (t : ℝ) (i : Fin n) := θ i + t * v i
  let f := fun t => dcLogSum α c d p q (path t)
  let f₁ := fun t => dcLogSumFirst α c d p q (path t) v
  have hPθ : ∀ i, 0 < path a i := fun i => (hlo i).trans_le (hθ i).1
  have hPp : ∀ k, 0 < ∑ i, p k i * path a i := fun k =>
    (hpl k).trans_le (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hθ i).1 (hp k i))
  have hPq : ∀ m, 0 < ∑ i, q m i * path a i := fun m =>
    (hql m).trans_le (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hθ i).1 (hq m i))
  obtain ⟨_, g₂, _, hRec, hBound⟩ :=
    dcLogSum_second_deriv_ge_loewner α hα c hc d hd p hp q hq lo hi (path a) hlo hθ hpl hql v
  have hPath (t u : ℝ) : (fun i => path u i + (t - u) * v i) = path t := by
    funext i
    dsimp [path]
    ring
  have hF₁ : HasDerivAt f₁ g₂ a := by
    refine hasDerivAt_recenter (show HasDerivAt
      (fun t => dcLogSumFirst α c d p q (fun i => path a i + t * v i) v) g₂ 0 from hRec) (fun t => ?_)
    dsimp only [f₁]
    rw [hPath t a]
  have hPos : ∀ᶠ t : ℝ in 𝓝 a, (∀ i, 0 < path t i) ∧
      (∀ k, 0 < ∑ i, p k i * path t i) ∧ (∀ m, 0 < ∑ i, q m i * path t i) := by
    refine (Filter.eventually_all.mpr fun i => ?_).and
      ((Filter.eventually_all.mpr fun k => ?_).and (Filter.eventually_all.mpr fun m => ?_))
    · exact (show Continuous (fun t : ℝ => path t i) by unfold path; fun_prop).continuousAt.eventually_const_lt (hPθ i)
    · exact (show Continuous (fun t : ℝ => ∑ i, p k i * path t i) by unfold path; fun_prop).continuousAt.eventually_const_lt (hPp k)
    · exact (show Continuous (fun t : ℝ => ∑ i, q m i * path t i) by unfold path; fun_prop).continuousAt.eventually_const_lt (hPq m)
  have hEq : deriv f =ᶠ[𝓝 a] f₁ := by
    filter_upwards [hPos] with t ht
    have h := dcLogSumFirst_hasDerivAt α c d p q (path t) v ht.1 ht.2.1 ht.2.2
    have hh : HasDerivAt f (f₁ t) t := by
      refine hasDerivAt_recenter h fun u => ?_
      dsimp only [f]
      rw [hPath u t]
    exact hh.deriv
  exact ⟨g₂, hF₁.congr_of_eventuallyEq hEq, hBound⟩

/-- The projected Hessian certificate on the simplex, expressed as directional curvature. -/
def kktTangentHessianBound {k : ℕ} (f : (BoolVec k → ℝ) → ℝ)
    (center : BoolVec k → ℝ) (r μ : ℝ) : Prop :=
  ∀ θ ∈ simplexSet k, (∀ i, |θ i - center i| ≤ r) → ∀ v : BoolVec k → ℝ, (∑ i, v i) = 0 →
    ∃ d₂, HasDerivAt (deriv (fun t : ℝ => f (fun i => θ i + t * v i))) d₂ 0 ∧
      μ * (∑ i, (v i) ^ 2) ≤ d₂

/-- The Hessian certificate on a whole box controls each segment from the center. -/
theorem kkt_local_quadratic {k : ℕ} (f : (BoolVec k → ℝ) → ℝ)
    (center θ multiplier : BoolVec k → ℝ) (r μ : ℝ)
    (hCenter : center ∈ simplexSet k) (hθ : θ ∈ simplexSet k)
    (hRadius : ∀ i, r < center i) (hNear : ∀ i, |θ i - center i| ≤ r)
    (hDiff : ∀ u : BoolVec k → ℝ, (∀ i, 0 < u i) → DifferentiableAt ℝ f u)
    (hCoord : ∀ i, HasDerivAt
      (fun t : ℝ => f (fun j => center j + t * (if j = i then 1 else 0))) (multiplier i) 0)
    (hHess : kktTangentHessianBound f center r μ) :
    f center + (∑ i, multiplier i * (θ i - center i)) +
      μ / 2 * (∑ i, (θ i - center i) ^ 2) ≤ f θ := by
  classical
  let v (i : BoolVec k) := θ i - center i
  let path (t : ℝ) (i : BoolVec k) := center i + t * v i
  let F (t : ℝ) := f (path t)
  have hSum : ∑ i, v i = 0 := by
    simp only [v, Finset.sum_sub_distrib, hθ.2, hCenter.2, sub_self]
  have hMem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : path t ∈ simplexSet k := by
    refine ⟨fun i => ?_, ?_⟩
    · have hEq : path t i = (1 - t) * center i + t * θ i := by dsimp [path, v]; ring
      rw [hEq]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hCenter.1 i)) (mul_nonneg ht.1 (hθ.1 i))
    · show ∑ i, (center i + t * v i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSum, mul_zero, add_zero, hCenter.2]
  have hLocal (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : BoolVec k) : |path t i - center i| ≤ r := by
    rw [show path t i - center i = t * v i by dsimp [path]; ring, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hNear i)
  have hPos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : BoolVec k) : 0 < path t i := by
    have hLower := (abs_le.mp (hLocal t ht i)).1
    linarith only [hLower, hRadius i]
  have hFirst (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : DifferentiableAt ℝ F t := by
    have hLine : DifferentiableAt ℝ path t := by
      apply differentiableAt_pi.mpr
      intro i
      unfold path
      fun_prop
    exact (hDiff (path t) (hPos t ht)).comp t hLine
  have hSecond (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ d₂,
      HasDerivAt (deriv F) d₂ t ∧ μ * (∑ i, (v i) ^ 2) ≤ d₂ := by
    let g (s : ℝ) := f (fun i => path t i + s * v i)
    obtain ⟨d₂, hd, hge⟩ := hHess (path t) (hMem t ht) (hLocal t ht) v hSum
    have hF : F = fun s => g (s - t) := by
      funext s
      change f (path s) = f (fun i => path t i + (s - t) * v i)
      congr 1
      funext i
      dsimp [path]
      ring
    refine ⟨d₂, hasDerivAt_recenter (g := deriv g) hd (fun s => ?_), hge⟩
    rw [hF]
    exact deriv_comp_sub_const g t s
  have hAtCenter (i : BoolVec k) : 0 < center i := by
    simpa only [path, zero_mul, add_zero] using hPos 0 ⟨le_rfl, zero_le_one⟩ i
  have hStationary := hasDerivAt_line_of_coordinate_derivatives f center v multiplier (hDiff center hAtCenter) hCoord
  exact kkt_segment_quadratic f center θ multiplier μ hStationary hFirst hSecond

/-- A finite family of checked Loewner boxes transfers its bounds to the likelihood kernel. -/
theorem kktTangentHessianBound_of_dc_certificates {k n K M : ℕ}
    (f : (BoolVec k → ℝ) → ℝ) (center : BoolVec k → ℝ) (r μ : ℝ) (e : Fin n ≃ BoolVec k)
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i)
    (c : Fin K → ℝ) (hc : ∀ a, 0 ≤ c a)
    (d : Fin M → ℝ) (hd : ∀ b, 0 ≤ d b)
    (p : Fin K → Fin n → ℝ) (hp : ∀ a i, 0 ≤ p a i)
    (q : Fin M → Fin n → ℝ) (hq : ∀ b i, 0 ≤ q b i)
    (hIdent : ∀ θ : BoolVec k → ℝ, (∀ i, 0 < θ i) →
      f θ = dcLogSum α c d p q (fun i => θ (e i)))
    (hBox : ∀ θ ∈ simplexSet k, (∀ i, |θ i - center i| ≤ r) →
      ∃ lo hi : Fin n → ℝ, (∀ i, 0 < lo i) ∧ (∀ i, lo i ≤ θ (e i) ∧ θ (e i) ≤ hi i) ∧
        (∀ a, 0 < ∑ i, p a i * lo i) ∧ (∀ b, 0 < ∑ i, q b i * lo i) ∧
        ∀ v : Fin n → ℝ, (∑ i, v i) = 0 →
          μ * (∑ i, (v i) ^ 2) ≤ (Real.log 2)⁻¹ * ((∑ i, α i * (v i) ^ 2 / hi i) +
            (∑ a, c a * (∑ i, p a i * v i) ^ 2 / (∑ i, p a i * hi i)) -
            (∑ b, d b * (∑ i, q b i * v i) ^ 2 / (∑ i, q b i * lo i)))) :
    kktTangentHessianBound f center r μ := by
  intro θ hθ hNear v hv
  obtain ⟨lo, hi, hlo, hmem, hpl, hql, hLoewner⟩ := hBox θ hθ hNear
  let θf (i : Fin n) := θ (e i)
  let vf (i : Fin n) := v (e i)
  have hθPos (i : BoolVec k) : 0 < θ i := by
    have h := (hlo (e.symm i)).trans_le (hmem (e.symm i)).1
    simpa only [e.apply_symm_apply] using h
  have hVsum : ∑ i, vf i = 0 := (Fintype.sum_equiv e vf v (fun _ => rfl)).trans hv
  have hNorm : ∑ i, (vf i) ^ 2 = ∑ i, (v i) ^ 2 := by
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  obtain ⟨d₂, hD, hBound⟩ := dcLogSum_deriv_deriv_ge_loewner α hα c hc d hd p hp q hq
    lo hi θf vf 0 hlo (by simpa only [θf, zero_mul, add_zero]) hpl hql
  have hNearPos : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < θ i + t * v i := by
    rw [Filter.eventually_all]
    intro i
    exact (show Continuous (fun t : ℝ => θ i + t * v i) by fun_prop).continuousAt.eventually_const_lt
      (by simpa only [zero_mul, add_zero] using hθPos i)
  have hEq : (fun t : ℝ => f (fun i => θ i + t * v i)) =ᶠ[𝓝 0]
      (fun t : ℝ => dcLogSum α c d p q (fun i => θf i + t * vf i)) := by
    filter_upwards [hNearPos] with t ht
    exact hIdent _ ht
  have hLower := (hLoewner vf hVsum).trans hBound
  rw [hNorm] at hLower
  exact ⟨d₂, hD.congr_of_eventuallyEq hEq.deriv, hLower⟩

/-- The centered tangent gradient used in the rounded two-letter certificate. -/
noncomputable def kktProjectedGradient {k : ℕ}
    (gradient multiplier : BoolVec k → ℝ) (i : BoolVec k) : ℝ :=
  gradient i - multiplier i - (∑ j, (gradient j - multiplier j)) / (2 : ℝ)^k

/-- The certified residual compensates for nonzero tangent gradients of rounded chords. -/
theorem kkt_rounded_local_minorant {k : ℕ} (f : (BoolVec k → ℝ) → ℝ)
    (center θ gradient multiplier : BoolVec k → ℝ) (r μ : ℝ) (hμ : 0 < μ)
    (hCenter : center ∈ simplexSet k) (hθ : θ ∈ simplexSet k)
    (hRadius : ∀ i, r < center i) (hNear : ∀ i, |θ i - center i| ≤ r)
    (hDiff : ∀ u : BoolVec k → ℝ, (∀ i, 0 < u i) → DifferentiableAt ℝ f u)
    (hCoord : ∀ i, HasDerivAt
      (fun t : ℝ => f (fun j => center j + t * (if j = i then 1 else 0))) (gradient i) 0)
    (hHess : kktTangentHessianBound f center r μ)
    (hResidual : (∑ i, (kktProjectedGradient gradient multiplier i) ^ 2) / (2 * μ) ≤
      f center - ∑ i, multiplier i * center i) :
    (∑ i, multiplier i * θ i) ≤ f θ := by
  let v (i : BoolVec k) := θ i - center i
  let g := kktProjectedGradient gradient multiplier
  let val := f center - ∑ i, multiplier i * center i
  let e := (Fintype.equivFin (BoolVec k)).symm
  have hGradSum : (∑ i, (g i) ^ 2) = ∑ j, (g (e j)) ^ 2 :=
    Fintype.sum_equiv e.symm _ _ (fun i => by simp)
  have hDot : (∑ i, g i * v i) = ∑ j, g (e j) * v (e j) :=
    Fintype.sum_equiv e.symm _ _ (fun i => by simp)
  have hDistSum : (∑ i, (v i) ^ 2) = ∑ j, (v (e j)) ^ 2 :=
    Fintype.sum_equiv e.symm _ _ (fun i => by simp)
  have hResidual' : (∑ j, (g (e j)) ^ 2) / (2 * μ) ≤ val := by
    rwa [← hGradSum]
  have hNonneg := strong_convexity_cert_nonneg hμ (g ∘ e) (v ∘ e) hResidual'
  change 0 ≤ val + (∑ j, g (e j) * v (e j)) + μ / 2 * (∑ j, (v (e j)) ^ 2) at hNonneg
  rw [← hDot, ← hDistSum] at hNonneg
  have hSum : ∑ i, v i = 0 := by
    simp only [v, Finset.sum_sub_distrib, hθ.2, hCenter.2, sub_self]
  have hProd : ∑ i, g i * v i = (∑ i, gradient i * v i) - ∑ i, multiplier i * v i := by
    simp only [g, kktProjectedGradient, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hSum, mul_zero, sub_zero]
  have hDual : (∑ i, multiplier i * v i) = (∑ i, multiplier i * θ i) - ∑ i, multiplier i * center i := by
    simp only [v, mul_sub, Finset.sum_sub_distrib]
  have hLower := kkt_local_quadratic f center θ gradient r μ hCenter hθ hRadius hNear hDiff hCoord hHess
  dsimp only [val] at hNonneg
  rw [hProd, hDual] at hNonneg
  linarith only [hNonneg, hLower]

/-- At an exact contact, the tangent Hessian certificate gives a strict gap away from the center. -/
theorem kkt_exact_local_minorant {k : ℕ} (f : (BoolVec k → ℝ) → ℝ)
    (center θ multiplier : BoolVec k → ℝ) (r μ : ℝ) (hμ : 0 < μ)
    (hCenter : center ∈ simplexSet k) (hθ : θ ∈ simplexSet k)
    (hRadius : ∀ i, r < center i) (hNear : ∀ i, |θ i - center i| ≤ r)
    (hDiff : ∀ u : BoolVec k → ℝ, (∀ i, 0 < u i) → DifferentiableAt ℝ f u)
    (hContact : f center = ∑ i, multiplier i * center i)
    (hCoord : ∀ i, HasDerivAt
      (fun t : ℝ => f (fun j => center j + t * (if j = i then 1 else 0))) (multiplier i) 0)
    (hHess : kktTangentHessianBound f center r μ) :
    (∑ i, multiplier i * θ i) ≤ f θ ∧ (θ ≠ center → (∑ i, multiplier i * θ i) < f θ) := by
  have h := kkt_local_quadratic f center θ multiplier r μ hCenter hθ hRadius hNear hDiff hCoord hHess
  rw [hContact] at h
  have hEq : (∑ i, multiplier i * center i) + (∑ i, multiplier i * (θ i - center i)) =
      ∑ i, multiplier i * θ i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hEq] at h
  have hg : μ / 2 * (∑ i, (θ i - center i) ^ 2) ≤ f θ - ∑ i, multiplier i * θ i := by
    linarith only [h]
  have ⟨hLe, hLt⟩ := kkt_strict_gap_of_curvature hμ hg
  exact ⟨sub_nonneg.mp hLe, fun hne => sub_pos.mp (hLt hne)⟩

private lemma kkt_prodAtom_mem_simplex {k : ℕ} (θ : Fin k → Bool → ℝ)
    (hPos : ∀ i b, 0 < θ i b) (hNorm : ∀ i, θ i false + θ i true = 1) : prodAtom θ ∈ simplexSet k := by
  refine ⟨fun x => Finset.prod_nonneg fun i _ => (hPos i (x i)).le, ?_⟩
  unfold prodAtom BoolVec
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => by simpa [Fintype.sum_bool, add_comm] using hNorm i

/-- Exact contact on the printed BSSC mirror kernel, for all multiplicative product atoms. -/
theorem ChordWitness.ell_k_exact_local_minorant {k : ℕ} (hk : 1 ≤ k) (cw : ChordWitness)
    (φ : Fin k → Bool → ℝ) (hφ : ∀ i b, 0 < φ i b) (hSum : ∀ i, φ i false + φ i true = 1)
    (lam0 lam1 r μ : ℝ) (hμ : 0 < μ) (hRadius : ∀ i, r < prodAtom φ i)
    (hValue : ∀ i, cw.ell1 (φ i false) (φ i true) = lam0 * φ i false + lam1 * φ i true)
    (hTang : ∀ i, HasDerivAt (fun t : ℝ => cw.ell1 (φ i false + t) (φ i true - t)) (lam0 - lam1) 0)
    (hHess : kktTangentHessianBound (cw.ell_k k) (prodAtom φ) r μ)
    (θ : BoolVec k → ℝ) (hθ : θ ∈ simplexSet k) (hNear : ∀ i, |θ i - prodAtom φ i| ≤ r) :
    let linear := ∑ i, kLetterMultiplier k lam0 lam1 i * θ i
    linear ≤ cw.ell_k k θ ∧ (θ ≠ prodAtom φ → linear < cw.ell_k k θ) := by
  exact kkt_exact_local_minorant _ _ θ _ r μ hμ (kkt_prodAtom_mem_simplex φ hφ hSum) hθ hRadius hNear
    (kkt_mirror_differentiableAt cw)
    ((bssc_kLetter_multiplier_law hk cw lam0 lam1 φ (fun i b => (hφ i b).le) hSum).1 hValue)
    (cw.ell_k_gradient_matches_multiplier φ hφ hSum lam0 lam1 hValue hTang) hHess

/-- Exact contact for the complement-averaged single-auxiliary kernel. -/
theorem ChordWitness.ell_kJ_exact_local_minorant {k : ℕ} (hk : 1 ≤ k) (cw : ChordWitness)
    (φ : Fin k → Bool → ℝ) (hφ : ∀ i b, 0 < φ i b) (hSum : ∀ i, φ i false + φ i true = 1)
    (lam0 lam1 r μ : ℝ) (hμ : 0 < μ) (hRadius : ∀ i, r < prodAtom φ i)
    (hValue : ∀ i, cw.ell1J (φ i false) (φ i true) = lam0 * φ i false + lam1 * φ i true)
    (hTang : ∀ i, HasDerivAt (fun t : ℝ => cw.ell1J (φ i false + t) (φ i true - t)) (lam0 - lam1) 0)
    (hHess : kktTangentHessianBound (cw.ell_kJ k) (prodAtom φ) r μ)
    (θ : BoolVec k → ℝ) (hθ : θ ∈ simplexSet k) (hNear : ∀ i, |θ i - prodAtom φ i| ≤ r) :
    let linear := ∑ i, kLetterMultiplier k lam0 lam1 i * θ i
    linear ≤ cw.ell_kJ k θ ∧ (θ ≠ prodAtom φ → linear < cw.ell_kJ k θ) := by
  exact kkt_exact_local_minorant _ _ θ _ r μ hμ (kkt_prodAtom_mem_simplex φ hφ hSum) hθ hRadius hNear
    (kkt_single_differentiableAt cw)
    ((bssc_kLetter_multiplier_law hk cw lam0 lam1 φ (fun i b => (hφ i b).le) hSum).2.1 hValue)
    (cw.ell_kJ_gradient_matches_multiplier φ hφ hSum lam0 lam1 hValue hTang) hHess

/-- The likelihood vectors in one of the boxes around the product atoms of a binary law. -/
def kktNearProductAtoms {k : ℕ} (φ : Bool → Bool → ℝ) (r : ℝ) (θ : BoolVec k → ℝ) : Prop :=
  ∃ a : BoolVec k, ∀ i, |θ i - prodAtom (fun j => φ (a j)) i| ≤ r

private lemma kktBlackwell_mix_ae {k : ℕ} (ν₁ ν₂ : BlackwellMeasure k)
    {P : (BoolVec k → ℝ) → Prop} (h₁ : ∀ᵐ θ ∂ν₁.measure, P θ) (h₂ : ∀ᵐ θ ∂ν₂.measure, P θ) :
    ∀ᵐ θ ∂(BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num) ν₁ ν₂).measure, P θ := by
  change ∀ᵐ θ ∂(ENNReal.ofReal (1 / 2) • ν₁.measure + ENNReal.ofReal (1 - 1 / 2) • ν₂.measure), P θ
  exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure h₁ _, Measure.ae_smul_measure h₂ _⟩

/-- With the certified two-letter radius, no supported auxiliary pair can beat the exact one-letter KKT value. -/
theorem bssc_twoLetter_mirror_exact_local_converse (cw : ChordWitness)
    (φ : Bool → Bool → ℝ) (hφ : ∀ b i, 0 < φ b i) (hSum : ∀ b, φ b false + φ b true = 1)
    (lam0 lam1 : ℝ)
    (hValue : ∀ b, cw.ell1 (φ b false) (φ b true) = lam0 * φ b false + lam1 * φ b true)
    (hTang : ∀ b, HasDerivAt (fun t : ℝ => cw.ell1 (φ b false + t) (φ b true - t)) (lam0 - lam1) 0)
    (hRadius : ∀ a i : BoolVec 2, (1 / 400 : ℝ) < prodAtom (fun j => φ (a j)) i)
    (hHess : ∀ a : BoolVec 2, kktTangentHessianBound (cw.ell_k 2) (prodAtom (fun j => φ (a j))) (1 / 400) (1 / 100))
    (νG νK : BlackwellMeasure 2)
    (hG : ∀ᵐ θ ∂νG.measure, kktNearProductAtoms φ (1 / 400) θ)
    (hK : ∀ᵐ θ ∂(νK.reindex (tauBoolVecEquiv 2)).measure, kktNearProductAtoms φ (1 / 400) θ) :
    let IY := (marginalFst (bcPower binarySkewSymmetricBC 2)).mutualInfo
    let IZ := (marginalSnd (bcPower binarySkewSymmetricBC 2)).mutualInfo
    cw.C0 (f_a (1 / 2)) + lam0 + lam1 ≤ (2 : ℝ)⁻¹ * funcFGKlam IY IZ cw.lam νG νK ProbDist.uniform := by
  let ν := BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num) νG (νK.reindex (tauBoolVecEquiv 2))
  have hSupport : ∀ᵐ θ ∂ν.measure, kktNearProductAtoms φ (1 / 400) θ := kktBlackwell_mix_ae _ _ hG hK
  have hDom : ∀ᵐ θ ∂ν.measure, (∑ i, kLetterMultiplier 2 lam0 lam1 i * θ i) ≤ cw.ell_k 2 θ := by
    filter_upwards [ν.ae_mem_simplex, hSupport] with θ hθ hNear
    obtain ⟨a, ha⟩ := hNear
    exact (cw.ell_k_exact_local_minorant (by decide) (fun j => φ (a j)) (fun j i => hφ (a j) i)
      (fun j => hSum (a j)) lam0 lam1 _ _ (by norm_num) (hRadius a) (fun j => hValue (a j))
      (fun j => hTang (a j)) (hHess a) θ hθ ha).1
  have hLocal := (bssc_kLetter_chord_minorants_ae (k := 2) (by decide) cw lam0 lam1 ν).1 hDom
  have hMirror := bssc_kLetter_mirror_le cw.hlam0 cw.hlam1 νG νK
  exact hLocal.trans (mul_le_mul_of_nonneg_left hMirror (by positivity : 0 ≤ (2 : ℝ)⁻¹))

/-- The corresponding exact two-letter conclusion for the single-auxiliary bound. -/
theorem bssc_twoLetter_single_exact_local_converse (cw : ChordWitness) (hlam : cw.lam = 0)
    (φ : Bool → Bool → ℝ) (hφ : ∀ b i, 0 < φ b i) (hSum : ∀ b, φ b false + φ b true = 1)
    (lam0 lam1 : ℝ)
    (hValue : ∀ b, cw.ell1J (φ b false) (φ b true) = lam0 * φ b false + lam1 * φ b true)
    (hTang : ∀ b, HasDerivAt (fun t : ℝ => cw.ell1J (φ b false + t) (φ b true - t)) (lam0 - lam1) 0)
    (hRadius : ∀ a i : BoolVec 2, (1 / 200 : ℝ) < prodAtom (fun j => φ (a j)) i)
    (hHess : ∀ a : BoolVec 2, kktTangentHessianBound (cw.ell_kJ 2) (prodAtom (fun j => φ (a j))) (1 / 200) (1 / 100))
    (ν : BlackwellMeasure 2) (hν : ∀ᵐ θ ∂ν.measure, kktNearProductAtoms φ (1 / 200) θ) :
    let IY := (marginalFst (bcPower binarySkewSymmetricBC 2)).mutualInfo
    let IZ := (marginalSnd (bcPower binarySkewSymmetricBC 2)).mutualInfo
    cw.C0 (f_a (1 / 2)) + lam0 + lam1 ≤ (2 : ℝ)⁻¹ * funcFJ IY IZ ν ProbDist.uniform := by
  have hDom : ∀ᵐ θ ∂ν.measure, (∑ i, kLetterMultiplier 2 lam0 lam1 i * θ i) ≤ cw.ell_kJ 2 θ := by
    filter_upwards [ν.ae_mem_simplex, hν] with θ hθ hNear
    obtain ⟨a, ha⟩ := hNear
    exact (cw.ell_kJ_exact_local_minorant (by decide) (fun j => φ (a j)) (fun j i => hφ (a j) i)
      (fun j => hSum (a j)) lam0 lam1 _ _ (by norm_num) (hRadius a) (fun j => hValue (a j))
      (fun j => hTang (a j)) (hHess a) θ hθ ha).1
  exact (bssc_kLetter_chord_minorants_ae (k := 2) (by decide) cw lam0 lam1 ν).2 hlam hDom

/-- Coordinate order of the two-letter interval certificate: `00`, `01`, `10`, `11`. -/
def twoLetterIndex : BoolVec 2 ≃ Fin 4 where
  toFun x := ⟨2 * (x 0).toNat + (x 1).toNat, by
    cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp [h₀, h₁]⟩
  invFun j i := if i = 0 then decide (2 ≤ j.val) else decide (j.val % 2 = 1)
  left_inv x := by
    funext i
    fin_cases i <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp [h₀, h₁]
  right_inv j := by
    fin_cases j <;> decide

/-- The three integer tangent vectors used for the projected Hessian. -/
def twoLetterTangentBasis : Fin 3 → Fin 4 → ℝ :=
  ![![1, -1, 0, 0], ![1, 1, -2, 0], ![1, 1, 1, -3]]

/-- The certificate uses a basis orthogonal for the actual Euclidean norm of likelihood directions. -/
theorem twoLetterTangentBasis_coordinates (v : Fin 4 → ℝ) (hV : (∑ i, v i) = 0) :
    ∃ u : Fin 3 → ℝ, (∀ i, v i = ∑ j, u j * twoLetterTangentBasis j i) ∧
      ∑ i, (v i)^2 = 2 * (u 0)^2 + 6 * (u 1)^2 + 12 * (u 2)^2 := by
  let u : Fin 3 → ℝ := ![(v 0 - v 1) / 2, (v 0 + v 1 - 2 * v 2) / 6, (-v 3) / 3]
  have hSum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_succ, add_assoc] using hV
  refine ⟨u, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [u, twoLetterTangentBasis, Fin.sum_univ_succ] <;> linarith only [hSum]
  · have h3 : v 3 = -(v 0 + v 1 + v 2) := by linarith only [hSum]
    simp [u, Fin.sum_univ_succ]
    rw [h3]
    ring

private noncomputable def priorLogSum {k : ℕ} (p : ProbDist (BoolVec k))
    (θ : BoolVec k → ℝ) : ℝ :=
  (∑ i, p.pmf i * θ i) * log2 (∑ i, p.pmf i * θ i)

private theorem priorLogSum_reindex {k n : ℕ} (e : Fin n ≃ BoolVec k)
    (p : ProbDist (BoolVec k)) (θ : BoolVec k → ℝ) :
    priorLogSum p θ = (∑ i, p.pmf (e i) * θ (e i)) * log2 (∑ i, p.pmf (e i) * θ (e i)) := by
  unfold priorLogSum
  rw [Fintype.sum_equiv e.symm _ (fun i => p.pmf (e i) * θ (e i)) (fun i => by simp)]

private theorem dcLogSum_reindex {k n K M : ℕ} {P N : Type*} [Fintype P] [Fintype N]
    (e : Fin n ≃ BoolVec k) (eP : Fin K ≃ P) (eN : Fin M ≃ N)
    (α : BoolVec k → ℝ) (c : P → ℝ) (d : N → ℝ)
    (p : P → ProbDist (BoolVec k)) (q : N → ProbDist (BoolVec k)) (θ : BoolVec k → ℝ) :
    dcLogSum (α ∘ e) (c ∘ eP) (d ∘ eN)
      (fun a i => (p (eP a)).pmf (e i)) (fun b i => (q (eN b)).pmf (e i)) (θ ∘ e) =
      (∑ i, α i * (θ i * log2 (θ i))) + (∑ a, c a * priorLogSum (p a) θ) - (∑ b, d b * priorLogSum (q b) θ) := by
  unfold dcLogSum
  congr 1
  · congr 1
    · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    · exact Fintype.sum_equiv eP _ _ (fun a => by rw [priorLogSum_reindex e] <;> rfl)
  · exact Fintype.sum_equiv eN _ _ (fun b => by rw [priorLogSum_reindex e] <;> rfl)

/-- The two positive families in the expanded mirror-chord log-sum. -/
private noncomputable def mirrorPositiveWeight {k : ℕ} (cw : ChordWitness) : BoolVec k ⊕ BoolVec k → ℝ
  | .inl a => (1 - cw.lam) * cw.wOuter a
  | .inr b => (1 + cw.lam) * cw.wB b

private noncomputable def mirrorPositivePrior {k : ℕ} (cw : ChordWitness) : BoolVec k ⊕ BoolVec k → ProbDist (BoolVec k)
  | .inl a => cw.pOuter a
  | .inr b => cw.pB b

/-- The two negative families in the expanded mirror-chord log-sum. -/
private noncomputable def mirrorNegativeWeight {k : ℕ} (cw : ChordWitness) : (BoolVec k × BoolVec k) ⊕ BoolVec k → ℝ
  | .inl (s, a) => 2 * cw.wOuter s * cw.wInner s a
  | .inr b => (1 - cw.lam) * cw.wB b

private noncomputable def mirrorNegativePrior {k : ℕ} (cw : ChordWitness) : (BoolVec k × BoolVec k) ⊕ BoolVec k → ProbDist (BoolVec k)
  | .inl (s, a) => cw.pInner s a
  | .inr b => (cw.pB b).map (tauBoolVecEquiv k).symm

private noncomputable def mirrorDiagWeight {k : ℕ} (cw : ChordWitness) (i : BoolVec k) : ℝ :=
  (1 - cw.lam) * (ProbDist.uniform : ProbDist (BoolVec k)).pmf i

/-- The concrete mirror kernel agrees with a `dcLogSum` on positive likelihood vectors. -/
theorem ChordWitness.ell_k_dcLogSum {k n K M : ℕ} (cw : ChordWitness)
    (e : Fin n ≃ BoolVec k) (eP : Fin K ≃ BoolVec k ⊕ BoolVec k)
    (eN : Fin M ≃ (BoolVec k × BoolVec k) ⊕ BoolVec k)
    (θ : BoolVec k → ℝ) (hθ : ∀ i, 0 < θ i) :
    cw.ell_k k θ = dcLogSum (mirrorDiagWeight cw ∘ e)
      (mirrorPositiveWeight cw ∘ eP) (mirrorNegativeWeight cw ∘ eN)
      (fun a i => (mirrorPositivePrior cw (eP a)).pmf (e i))
      (fun b i => (mirrorNegativePrior cw (eN b)).pmf (e i)) (θ ∘ e) := by
  rw [dcLogSum_reindex e eP eN]
  have h : cw.ell_k k θ =
      (1 - cw.lam) * (∑ i, (ProbDist.uniform : ProbDist (BoolVec k)).pmf i * (θ i * log2 (θ i))) +
      (1 - cw.lam) * (∑ s : BoolVec k, cw.wOuter s * priorLogSum (cw.pOuter s) θ) +
      (1 + cw.lam) * (∑ b : BoolVec k, cw.wB b * priorLogSum (cw.pB b) θ) -
      2 * (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a * priorLogSum (cw.pInner s a) θ) -
      (1 - cw.lam) * (∑ b : BoolVec k, cw.wB b * priorLogSum ((cw.pB b).map (tauBoolVecEquiv k).symm) θ) :=
    cw.ell_k_log_decomposition θ hθ
  rw [h]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, mirrorDiagWeight, mirrorPositiveWeight,
    mirrorNegativeWeight, mirrorPositivePrior, mirrorNegativePrior]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

private noncomputable def singlePositiveWeight {k : ℕ} (cw : ChordWitness) : BoolVec k ⊕ BoolVec k → ℝ
  | .inl a => cw.wOuter a / 2
  | .inr a => cw.wOuter a / 2

private noncomputable def singlePositivePrior {k : ℕ} (cw : ChordWitness) : BoolVec k ⊕ BoolVec k → ProbDist (BoolVec k)
  | .inl a => cw.pOuter a
  | .inr a => (cw.pOuter a).map (tauBoolVecEquiv k).symm

private noncomputable def singleNegativeWeight {k : ℕ} (cw : ChordWitness) :
    (BoolVec k × BoolVec k) ⊕ (BoolVec k × BoolVec k) → ℝ
  | .inl (s, a) => cw.wOuter s * cw.wInner s a
  | .inr (s, a) => cw.wOuter s * cw.wInner s a

private noncomputable def singleNegativePrior {k : ℕ} (cw : ChordWitness) :
    (BoolVec k × BoolVec k) ⊕ (BoolVec k × BoolVec k) → ProbDist (BoolVec k)
  | .inl (s, a) => cw.pInner s a
  | .inr (s, a) => (cw.pInner s a).map (tauBoolVecEquiv k).symm

/-- The concrete single-auxiliary kernel agrees with the complement-averaged log-sum. -/
theorem ChordWitness.ell_kJ_dcLogSum {k n K M : ℕ} (cw : ChordWitness) (hlam : cw.lam = 0)
    (e : Fin n ≃ BoolVec k) (eP : Fin K ≃ BoolVec k ⊕ BoolVec k)
    (eN : Fin M ≃ (BoolVec k × BoolVec k) ⊕ (BoolVec k × BoolVec k))
    (θ : BoolVec k → ℝ) (hθ : ∀ i, 0 < θ i) :
    cw.ell_kJ k θ = dcLogSum ((ProbDist.uniform : ProbDist (BoolVec k)).pmf ∘ e)
      (singlePositiveWeight cw ∘ eP) (singleNegativeWeight cw ∘ eN)
      (fun a i => (singlePositivePrior cw (eP a)).pmf (e i))
      (fun b i => (singleNegativePrior cw (eN b)).pmf (e i)) (θ ∘ e) := by
  have h : cw.ell_kJ k θ =
      (∑ i, (ProbDist.uniform : ProbDist (BoolVec k)).pmf i * (θ i * log2 (θ i))) +
      ((∑ s : BoolVec k, cw.wOuter s * priorLogSum (cw.pOuter s) θ) +
        (∑ s : BoolVec k, cw.wOuter s * priorLogSum ((cw.pOuter s).map (tauBoolVecEquiv k).symm) θ)) / 2 -
      (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a * priorLogSum (cw.pInner s a) θ) -
      (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k,
        cw.wInner s a * priorLogSum ((cw.pInner s a).map (tauBoolVecEquiv k).symm) θ) :=
    cw.ell_kJ_log_decomposition hlam θ hθ
  rw [dcLogSum_reindex e eP eN, h]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, singlePositiveWeight, singlePositivePrior,
    singleNegativeWeight, singleNegativePrior]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hL (s : BoolVec k) : cw.wOuter s / 2 * priorLogSum (cw.pOuter s) θ =
      (cw.wOuter s * priorLogSum (cw.pOuter s) θ) / 2 := by ring
  have hR (s : BoolVec k) : cw.wOuter s / 2 * priorLogSum ((cw.pOuter s).map (tauBoolVecEquiv k).symm) θ =
      (cw.wOuter s * priorLogSum ((cw.pOuter s).map (tauBoolVecEquiv k).symm) θ) / 2 := by ring
  simp_rw [hL, hR, ← Finset.sum_div]
  ring

/-- A stationary interior GK root and the certified boxes give the supported-channel bound. -/
theorem bssc_twoLetter_mirror_local_converse_of_root (cw : ChordWitness) {g0 g1 : ℝ}
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hg0' : g0 < 1) (hg1' : g1 < 1)
    (hRoot : ∀ x, cw.kktMirrorRootResidual g0 g1 x = 0)
    (hRadius : ∀ a i : BoolVec 2, (1 / 400 : ℝ) < prodAtom (fun j => kktBinaryAtom g0 g1 (a j)) i)
    (hHess : ∀ a : BoolVec 2,
      kktTangentHessianBound (cw.ell_k 2) (prodAtom (fun j => kktBinaryAtom g0 g1 (a j))) (1 / 400) (1 / 100)) :
    let φ := kktBinaryAtom g0 g1
    let IY := (marginalFst (bcPower binarySkewSymmetricBC 2)).mutualInfo
    let IZ := (marginalSnd (bcPower binarySkewSymmetricBC 2)).mutualInfo
    ∃ lam0 lam1, (∀ b, cw.ell1 (φ b false) (φ b true) = lam0 * φ b false + lam1 * φ b true) ∧
      ∀ νG νK : BlackwellMeasure 2,
        (∀ᵐ θ ∂νG.measure, kktNearProductAtoms φ (1 / 400) θ) →
        (∀ᵐ θ ∂(νK.reindex (tauBoolVecEquiv 2)).measure, kktNearProductAtoms φ (1 / 400) θ) →
        cw.C0 (f_a (1 / 2)) + lam0 + lam1 ≤ (2 : ℝ)⁻¹ * funcFGKlam IY IZ cw.lam νG νK ProbDist.uniform := by
  obtain ⟨lam0, lam1, hPos, hSum, hVal, hTang⟩ := cw.kktMirror_contact_of_root hg0 hg1 hg0' hg1' hRoot
  exact ⟨lam0, lam1, hVal,
    bssc_twoLetter_mirror_exact_local_converse cw _ hPos hSum lam0 lam1 hVal hTang hRadius hHess⟩

/-- The certified single-auxiliary boxes give the supported-channel bound at a symmetric stationary root. -/
theorem bssc_twoLetter_single_local_converse_of_root (cw : ChordWitness) (hlam : cw.lam = 0) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hRoot : cw.kktSingleRootResidual a = 0)
    (hRadius : ∀ b i : BoolVec 2, (1 / 200 : ℝ) < prodAtom (fun j => kktBinaryAtom a (1 - a) (b j)) i)
    (hHess : ∀ b : BoolVec 2,
      kktTangentHessianBound (cw.ell_kJ 2) (prodAtom (fun j => kktBinaryAtom a (1 - a) (b j))) (1 / 200) (1 / 100)) :
    let φ := kktBinaryAtom a (1 - a)
    let IY := (marginalFst (bcPower binarySkewSymmetricBC 2)).mutualInfo
    let IZ := (marginalSnd (bcPower binarySkewSymmetricBC 2)).mutualInfo
    ∃ lam, (∀ b, cw.ell1J (φ b false) (φ b true) = lam * φ b false + lam * φ b true) ∧
      ∀ ν : BlackwellMeasure 2, (∀ᵐ θ ∂ν.measure, kktNearProductAtoms φ (1 / 200) θ) →
        cw.C0 (f_a (1 / 2)) + lam + lam ≤ (2 : ℝ)⁻¹ * funcFJ IY IZ ν ProbDist.uniform := by
  obtain ⟨lam, hPos, hSum, hVal, hTang⟩ := cw.kktSingle_contact_of_root hlam ha ha' hRoot
  exact ⟨lam, hVal,
    bssc_twoLetter_single_exact_local_converse cw hlam _ hPos hSum lam lam hVal
      (fun b => by simpa only [sub_self] using hTang b) hRadius hHess⟩

/-- The likelihood-coordinate gradient at a rounded product atom. -/
noncomputable def kktCoordinateGradient {k : ℕ} (f : (BoolVec k → ℝ) → ℝ)
    (θ : BoolVec k → ℝ) (i : BoolVec k) : ℝ :=
  deriv (fun t : ℝ => f (fun j => θ j + t * (if j = i then 1 else 0))) 0

private theorem kktCoordinateGradient_hasDerivAt {k : ℕ} (f : (BoolVec k → ℝ) → ℝ)
    (θ : BoolVec k → ℝ) (hf : DifferentiableAt ℝ f θ) (i : BoolVec k) :
    HasDerivAt (fun t : ℝ => f (fun j => θ j + t * (if j = i then 1 else 0)))
      (kktCoordinateGradient f θ i) 0 := by
  let v (j : BoolVec k) : ℝ := if j = i then 1 else 0
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_affine_vector θ v) (by ext j; simp)
  exact h.differentiableAt.hasDerivAt

/-- The rounded-gradient evaluation in the interval verifier uses the derivative of the same log-sum. -/
theorem kktCoordinateGradient_eq_dcLogSumFirst {k n K M : ℕ}
    (f : (BoolVec k → ℝ) → ℝ) (θ : BoolVec k → ℝ) (i : BoolVec k) (e : Fin n ≃ BoolVec k)
    (α : Fin n → ℝ) (c : Fin K → ℝ) (d : Fin M → ℝ)
    (p : Fin K → Fin n → ℝ) (q : Fin M → Fin n → ℝ)
    (hθ : ∀ j, 0 < θ j) (hp : ∀ a, 0 < ∑ j, p a j * θ (e j)) (hq : ∀ b, 0 < ∑ j, q b j * θ (e j))
    (hIdent : ∀ u : BoolVec k → ℝ, (∀ j, 0 < u j) → f u = dcLogSum α c d p q (u ∘ e)) :
    kktCoordinateGradient f θ i =
      dcLogSumFirst α c d p q (θ ∘ e) (fun j => if e j = i then 1 else 0) := by
  let path (t : ℝ) (j : BoolVec k) := θ j + t * (if j = i then 1 else 0)
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < path t j := by
    rw [Filter.eventually_all]
    intro j
    exact (show Continuous (fun t => path t j) by unfold path; fun_prop).continuousAt.eventually_const_lt
      (by simpa only [path, zero_mul, add_zero] using hθ j)
  have hEq : (fun t => f (path t)) =ᶠ[𝓝 (0 : ℝ)] (fun t => dcLogSum α c d p q (path t ∘ e)) := by
    filter_upwards [hNear] with t ht
    exact hIdent (path t) ht
  exact hEq.deriv_eq.trans (dcLogSumFirst_hasDerivAt α c d p q (θ ∘ e)
    (fun j => if e j = i then 1 else 0) (fun j => hθ (e j)) hp hq).deriv

/-- Rounded mirror chords satisfy the local inequality at the radii and curvature margin of the verifier. -/
theorem ChordWitness.kktMirror_rounded_local_minorant (cw : ChordWitness) (φ : Fin 2 → Bool → ℝ)
    (hφ : ∀ i b, 0 < φ i b) (hSum : ∀ i, φ i false + φ i true = 1) (lam0 lam1 : ℝ)
    (hRadius : ∀ i, (1 / 400 : ℝ) < prodAtom φ i)
    (hHess : kktTangentHessianBound (cw.ell_k 2) (prodAtom φ) (1 / 400) (1 / 10^5))
    (hResidual :
      (∑ i, (kktProjectedGradient (kktCoordinateGradient (cw.ell_k 2) (prodAtom φ))
        (kLetterMultiplier 2 lam0 lam1) i)^2) / (2 * (1 / 10^5)) ≤
      cw.ell_k 2 (prodAtom φ) - ∑ i, kLetterMultiplier 2 lam0 lam1 i * prodAtom φ i)
    (θ : BoolVec 2 → ℝ) (hθ : θ ∈ simplexSet 2) (hNear : ∀ i, |θ i - prodAtom φ i| ≤ (1 / 400 : ℝ)) :
    (∑ i, kLetterMultiplier 2 lam0 lam1 i * θ i) ≤ cw.ell_k 2 θ := by
  have hDiff := kkt_mirror_differentiableAt cw (prodAtom φ) fun i => Finset.prod_pos fun j _ => hφ j (i j)
  exact kkt_rounded_local_minorant _ _ θ _ _ _ _ (by norm_num) (kkt_prodAtom_mem_simplex φ hφ hSum) hθ
    hRadius hNear (kkt_mirror_differentiableAt cw) (kktCoordinateGradient_hasDerivAt _ _ hDiff) hHess hResidual

/-- Rounded single-auxiliary chords satisfy the local inequality at the single-auxiliary radius. -/
theorem ChordWitness.kktSingle_rounded_local_minorant (cw : ChordWitness) (φ : Fin 2 → Bool → ℝ)
    (hφ : ∀ i b, 0 < φ i b) (hSum : ∀ i, φ i false + φ i true = 1) (lam0 lam1 : ℝ)
    (hRadius : ∀ i, (1 / 200 : ℝ) < prodAtom φ i)
    (hHess : kktTangentHessianBound (cw.ell_kJ 2) (prodAtom φ) (1 / 200) (1 / 10^5))
    (hResidual :
      (∑ i, (kktProjectedGradient (kktCoordinateGradient (cw.ell_kJ 2) (prodAtom φ))
        (kLetterMultiplier 2 lam0 lam1) i)^2) / (2 * (1 / 10^5)) ≤
      cw.ell_kJ 2 (prodAtom φ) - ∑ i, kLetterMultiplier 2 lam0 lam1 i * prodAtom φ i)
    (θ : BoolVec 2 → ℝ) (hθ : θ ∈ simplexSet 2) (hNear : ∀ i, |θ i - prodAtom φ i| ≤ (1 / 200 : ℝ)) :
    (∑ i, kLetterMultiplier 2 lam0 lam1 i * θ i) ≤ cw.ell_kJ 2 θ := by
  have hDiff := kkt_single_differentiableAt cw (prodAtom φ) fun i => Finset.prod_pos fun j _ => hφ j (i j)
  exact kkt_rounded_local_minorant _ _ θ _ _ _ _ (by norm_num) (kkt_prodAtom_mem_simplex φ hφ hSum) hθ
    hRadius hNear (kkt_single_differentiableAt cw) (kktCoordinateGradient_hasDerivAt _ _ hDiff) hHess hResidual

/-- The three strict leading-minor checks used by Task 4 imply its quadratic form bound. -/
theorem sylvester_three_nonneg (a b c d e f : ℝ)
    (ha : 0 < a) (hD : 0 < a * d - b^2)
    (hDet : 0 < a * (d * f - e^2) - b * (b * f - c * e) + c * (b * e - c * d))
    (x y z : ℝ) : 0 ≤ a * x^2 + 2*b*x*y + 2*c*x*z + d*y^2 + 2*e*y*z + f*z^2 := by
  let D := a * d - b^2
  let det := a * (d * f - e^2) - b * (b * f - c * e) + c * (b * e - c * d)
  have hEq : a * x^2 + 2*b*x*y + 2*c*x*z + d*y^2 + 2*e*y*z + f*z^2 =
      (a*x + b*y + c*z)^2 / a + (D*y + (a*e - b*c)*z)^2 / (a*D) + det / D * z^2 := by
    field_simp [ha.ne', show D ≠ 0 from hD.ne']
    dsimp [D, det]
    ring
  rw [hEq]
  have hdet : 0 < det := hDet
  have hD' : 0 < D := hD
  positivity

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.twoLetterTangentBasis_coordinates,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_k_dcLogSum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_kJ_dcLogSum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dcLogSum_deriv_deriv_ge_loewner,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kktTangentHessianBound_of_dc_certificates,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kkt_rounded_local_minorant,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_k_exact_local_minorant,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_kJ_exact_local_minorant,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_twoLetter_mirror_exact_local_converse,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_twoLetter_single_exact_local_converse,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_twoLetter_mirror_local_converse_of_root,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_twoLetter_single_local_converse_of_root,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kktCoordinateGradient_eq_dcLogSumFirst,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.kktMirror_rounded_local_minorant,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.kktSingle_rounded_local_minorant,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.sylvester_three_nonneg] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
