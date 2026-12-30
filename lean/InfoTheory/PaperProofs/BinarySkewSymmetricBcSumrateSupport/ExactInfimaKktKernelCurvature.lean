import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktTwoContacts

/-! # The analytic curvature of real-parameter KKT kernels -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open scoped BigOperators

noncomputable def scalarLikelihood (p t : ℝ) : ℝ := (1 - p) * t + p * (1 - t)

theorem scalarLikelihood_pos {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < scalarLikelihood p t := by
  have hC : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  exact (convex_Ioo 0 1 ht hC (sub_nonneg.mpr hp.2) hp.1 (by ring)).1

noncomputable def scalarKktKernel {n : ℕ} (p w : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * phi_1 t (1 - t) (p i)

noncomputable def scalarKktCurvatureSum {n : ℕ} (p w : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * (p i * (1 - p i)) / scalarLikelihood (p i) t

private theorem negPLogP_continuous : Continuous negPLogP := by
  have hEq : negPLogP = fun x => Real.negMulLog (max x 0) / Real.log 2 := by
    funext x
    by_cases hx : x ≤ 0
    · simp [negPLogP, hx, max_eq_right hx, Real.negMulLog]
    · rw [max_eq_left (le_of_not_ge hx)]
      simp only [negPLogP, ite_eq_right hx, log2, Real.negMulLog]
      ring
  rw [hEq]
  exact (Real.continuous_negMulLog.comp (continuous_id.max continuous_const)).div_const _

theorem scalarKktKernel_continuous {n : ℕ} (p w : Fin n → ℝ) : Continuous (scalarKktKernel p w) := by
  have hFlip : Continuous fun t : ℝ => 1 - t := continuous_const.sub continuous_id
  have hMass (i : Fin n) : Continuous (scalarLikelihood (p i)) :=
    (continuous_const.mul continuous_id).add (continuous_const.mul hFlip)
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul
    ((negPLogP_continuous.comp (hMass i)).sub ((continuous_const.mul negPLogP_continuous).add
      (continuous_const.mul (negPLogP_continuous.comp hFlip)))))

theorem scalarKktKernel_hasDerivAt {n : ℕ} (p w : Fin n → ℝ) {t : ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (scalarKktKernel p w) (∑ i, w i * deriv (fun s => phi_1 s (1 - s) (p i)) t) t :=
  HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((phi_one_hasDerivAt_likelihood (p i) t (hp i) ht).differentiableAt.hasDerivAt).const_mul (w i))

/-- A common positive factor separates the sign of the second derivative
from the singularities at the endpoints of the likelihood simplex. -/
theorem scalarKktKernel_deriv_hasDerivAt {n : ℕ} (p w : Fin n → ℝ) {t : ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (scalarKktKernel p w))
      (scalarKktCurvatureSum p w t / (Real.log 2 * t * (1 - t))) t := by
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((phi_one_deriv_hasDerivAt_likelihood (p i) t (hp i) ht).const_mul (w i)))
  refine (hSum.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [scalarKktCurvatureSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hPos := scalarLikelihood_pos (hp i) ht
    change w i * (p i * (1 - p i) / (Real.log 2 * t * (1 - t) * scalarLikelihood (p i) t)) = _
    field_simp [hPos.ne', ht.1.ne', (sub_pos.mpr ht.2).ne', (Real.log_pos one_lt_two).ne'] <;> ring
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (scalarKktKernel_hasDerivAt p w hp hs).deriv

/-- A signed curvature profile converts the exact two contact equations into
the strict global scalar KKT certificate. -/
theorem scalarKktKernel_strict_minorant_of_two_switches {n : ℕ} (p w : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {a b k₀ k₁ m c : ℝ} (hOrder : k₀ ≤ k₁) (ha : a ∈ Set.Ioo (0 : ℝ) k₀) (hb : b ∈ Set.Ioo k₁ 1)
    (he₀ : scalarKktKernel p w a = c + m * a) (he₁ : scalarKktKernel p w b = c + m * b)
    (hD₀ : HasDerivAt (scalarKktKernel p w) m a) (hD₁ : HasDerivAt (scalarKktKernel p w) m b)
    (hFirst : ∀ t ∈ Set.Ioo (0 : ℝ) k₀, 0 < scalarKktCurvatureSum p w t)
    (hMiddle : ∀ t ∈ Set.Ioo k₀ k₁, scalarKktCurvatureSum p w t ≤ 0)
    (hLast : ∀ t ∈ Set.Ioo k₁ 1, 0 < scalarKktCurvatureSum p w t) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (m + c) * t + c * (1 - t) ≤ scalarKktKernel p w t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ a → t ≠ b → (m + c) * t + c * (1 - t) < scalarKktKernel p w t := by
  have hk₀ : 0 ≤ k₀ := (ha.1.trans ha.2).le
  have hk₁ : k₁ ≤ 1 := (hb.1.trans hb.2).le
  have hDen {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < Real.log 2 * t * (1 - t) :=
    mul_pos (mul_pos (Real.log_pos one_lt_two) ht.1) (sub_pos.mpr ht.2)
  refine strict_affine_minorant_of_two_curvature_switches (scalarKktKernel p w) hOrder ha hb he₀ he₁ hD₀ hD₁
    (scalarKktKernel_continuous p w).continuousOn (fun _ ht => (scalarKktKernel_hasDerivAt p w hp ht).differentiableAt)
    (fun _ ht => scalarKktKernel_deriv_hasDerivAt p w hp ht) ?_ ?_ ?_
  · intro t ht
    exact div_pos (hFirst t ht) (hDen ⟨ht.1, ht.2.trans_le (hOrder.trans hk₁)⟩)
  · intro t ht
    exact div_nonpos_of_nonpos_of_nonneg (hMiddle t ht) (hDen ⟨hk₀.trans_lt ht.1, ht.2.trans_le hk₁⟩).le
  · intro t ht
    exact div_pos (hLast t ht) (hDen ⟨(hk₀.trans hOrder).trans_lt ht.1, ht.2⟩)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.scalarLikelihood_pos,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.scalarKktKernel_continuous,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.scalarKktKernel_hasDerivAt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.scalarKktKernel_deriv_hasDerivAt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.scalarKktKernel_strict_minorant_of_two_switches] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
