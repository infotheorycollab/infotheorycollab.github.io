import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ParserAndProfile
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Taylor coefficients from the Poisson digital-search-tree equation

The depth and each scalar mark coordinate obey the same functional
differential equation with different affine inhomogeneous terms. The
alternating derivatives of order at least two have a common recurrence.
-/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem iteratedDeriv_dstAffine {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i))
    (hrec : ∀ i z, deriv (F i) z + F i z =
      a i + b i * z + ∑ j, F j (M.P i j * z))
    (n : ℕ) (i : Fin s) (x : ℝ) :
    iteratedDeriv (n + 1) (F i) x + iteratedDeriv n (F i) x =
      iteratedDeriv n (fun z => a i + b i * z) x +
        ∑ j, M.P i j ^ n * iteratedDeriv n (F j) (M.P i j * x) := by
  have hder : ContDiff ℝ n (deriv (F i)) :=
    ((hF i).of_le le_top).deriv'
  have hFn (j : Fin s) : ContDiff ℝ n (F j) := (hF j).of_le le_top
  have hcomp (j : Fin s) : ContDiff ℝ n (fun z => F j (M.P i j * z)) :=
    (hFn j).comp (contDiff_const.mul contDiff_id)
  have hs : ContDiff ℝ n (fun z => ∑ j, F j (M.P i j * z)) :=
    ContDiff.sum (s := Finset.univ) (fun j _ => hcomp j)
  have ha : ContDiff ℝ n (fun z : ℝ => a i + b i * z) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have h := congrArg (fun G : ℝ → ℝ => iteratedDeriv n G x) (funext (hrec i))
  change iteratedDeriv n (fun z => deriv (F i) z + F i z) x =
    iteratedDeriv n (fun z => a i + b i * z + ∑ j, F j (M.P i j * z)) x at h
  rw [iteratedDeriv_fun_add hder.contDiffAt (hFn i).contDiffAt,
    iteratedDeriv_fun_add ha.contDiffAt hs.contDiffAt,
    ← iteratedDeriv_succ', iteratedDeriv_fun_sum (fun j _ => (hcomp j).contDiffAt)] at h
  have hcompDeriv (j : Fin s) :
      iteratedDeriv n (fun z => F j (M.P i j * z)) x =
        M.P i j ^ n * iteratedDeriv n (F j) (M.P i j * x) := by
    rw [iteratedDeriv_comp_const_mul (hFn j)]
  simpa only [hcompDeriv] using h

/-- Differentiate the affine Poisson equation once. -/
theorem dstAffine_derivative_ode {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i))
    (hrec : ∀ i z, deriv (F i) z + F i z =
      a i + b i * z + ∑ j, F j (M.P i j * z))
    (i : Fin s) (x : ℝ) :
    iteratedDeriv 2 (F i) x + deriv (F i) x =
      b i + ∑ j, M.P i j * deriv (F j) (M.P i j * x) := by
  have h := iteratedDeriv_dstAffine M F a b hF hrec 1 i x
  have hc : HasDerivAt (fun z : ℝ => a i + b i * z) (0 + b i) x :=
    (hasDerivAt_const x (a i)).add (hasDerivAt_const_mul (b i))
  have hlinear : deriv (fun z : ℝ => a i + b i * z) x = b i := by
    simpa only [zero_add] using hc.deriv
  simpa only [iteratedDeriv_one, hlinear, pow_one] using h

/-- The second derivative has the homogeneous tilted Poisson equation. -/
theorem dstAffine_second_derivative_ode {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i))
    (hrec : ∀ i z, deriv (F i) z + F i z =
      a i + b i * z + ∑ j, F j (M.P i j * z))
    (i : Fin s) (x : ℝ) :
    deriv (iteratedDeriv 2 (F i)) x + iteratedDeriv 2 (F i) x =
      ∑ j, M.P i j ^ 2 * iteratedDeriv 2 (F j) (M.P i j * x) := by
  have hLinear : iteratedDeriv 2 (fun z : ℝ => a i + b i * z) x = 0 := by
    rw [iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field, iteratedDeriv_fun_id]
    simp
  have h := iteratedDeriv_dstAffine M F a b hF hrec 2 i x
  simpa only [iteratedDeriv_succ, hLinear, zero_add] using h

/-- Starting derivative and initial second derivative for a Poissonized
depth or mark with empty-tree value zero. -/
theorem dstAffine_initial_derivatives {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (hzero : ∀ i, F i 0 = 0)
    (hrec : ∀ i z, deriv (F i) z + F i z =
      a i + b i * z + ∑ j, F j (M.P i j * z))
    (i : Fin s) :
    deriv (F i) 0 = a i ∧ iteratedDeriv 2 (F i) 0 =
      b i + ∑ j, M.P i j * a j - a i := by
  have hfirst (j : Fin s) : deriv (F j) 0 = a j := by
    simpa only [hzero, add_zero, mul_zero, Finset.sum_const_zero] using hrec j 0
  refine ⟨hfirst i, ?_⟩
  have h := iteratedDeriv_dstAffine M F a b hF hrec 1 i 0
  have ha : deriv (fun z : ℝ => a i + b i * z) 0 = b i := by
    have hd := (hasDerivAt_const (0 : ℝ) (a i)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (b i))
    simp at hd
    exact hd.deriv
  simpa only [iteratedDeriv_one, ha, hfirst, pow_one, mul_zero, eq_sub_iff_add_eq] using h

/-- The depth equation starts at second derivative one in every state. -/
theorem dstDepth_second_deriv_zero {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (hzero : ∀ i, F i 0 = 0)
    (hrec : ∀ i z, deriv (F i) z + F i z =
      1 + z + ∑ j, F j (M.P i j * z))
    (i : Fin s) :
    iteratedDeriv 2 (F i) 0 = 1 := by
  have hc := (dstAffine_initial_derivatives M F (fun _ => 1) (fun _ => 1)
    hF hzero (fun i z => by simpa only [one_mul] using hrec i z) i).2
  simpa only [mul_one, M.row_sum, add_sub_cancel_right] using hc

/-- The initial second derivatives of the scalar mark equations make the
columns of the matrix \((P-I)P\) in Appendix B. -/
theorem dstMark_second_deriv_zero {s : ℕ} (M : PosMarkov s)
    (G : Fin s → ℝ → ℝ) (j : Fin s)
    (hG : ∀ i, ContDiff ℝ ⊤ (G i)) (hzero : ∀ i, G i 0 = 0)
    (hrec : ∀ i z, deriv (G i) z + G i z =
      M.P i j + ∑ k, G k (M.P i k * z))
    (i : Fin s) :
    iteratedDeriv 2 (G i) 0 = ((M.matP - 1) * M.matP) i j := by
  have hc := (dstAffine_initial_derivatives M G (fun k => M.P k j) (fun _ => 0)
    hG hzero (fun i z => by simpa only [zero_mul, add_zero] using hrec i z) i).2
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
  simpa only [zero_add, PosMarkov.matP, Matrix.of_apply] using hc

/-- The signed Taylor derivatives of the second derivative satisfy exactly
the recurrence used in the inverse-product representation of Appendix B. -/
theorem dstAffine_signedTaylor_recurrence {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i))
    (hrec : ∀ i z, deriv (F i) z + F i z =
      a i + b i * z + ∑ j, F j (M.P i j * z)) :
    let v : ℕ → Fin s → ℝ := fun n i => (-1 : ℝ) ^ n * iteratedDeriv (n + 2) (F i) 0
    ∀ n i, v (n + 1) i = v n i - ∑ j, M.P i j ^ (n + 2) * v n j := by
  intro v n i
  have hb : iteratedDeriv (n + 2) (fun z : ℝ => a i + b i * z) 0 = 0 := by
    rw [iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field, iteratedDeriv_fun_id]
    simp [show n + 2 ≠ 1 by omega]
  have h := iteratedDeriv_dstAffine M F a b hF hrec (n + 2) i 0
  simp only [hb, zero_add, mul_zero] at h
  change (-1 : ℝ) ^ (n + 1) * iteratedDeriv ((n + 2) + 1) (F i) 0 =
    (-1 : ℝ) ^ n * iteratedDeriv (n + 2) (F i) 0 -
      ∑ j, M.P i j ^ (n + 2) * ((-1 : ℝ) ^ n * iteratedDeriv (n + 2) (F j) 0)
  rw [show iteratedDeriv (n + 2 + 1) (F i) 0 =
    (∑ j, M.P i j ^ (n + 2) * iteratedDeriv (n + 2) (F j) 0) -
      iteratedDeriv (n + 2) (F i) 0 from eq_sub_iff_add_eq.mpr h, pow_succ]
  have hs : (∑ j, M.P i j ^ (n + 2) *
      ((-1 : ℝ) ^ n * iteratedDeriv (n + 2) (F j) 0)) =
      (-1 : ℝ) ^ n * ∑ j, M.P i j ^ (n + 2) * iteratedDeriv (n + 2) (F j) 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  ring


/-- Signed Taylor derivatives of the depth and mark equations are the
reverse ordered product applied to the second derivatives at the origin. -/
theorem dstAffine_signedTaylor_product {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, ContDiff ℝ ⊤ (F i))
    (hrec : ∀ i z, deriv (F i) z + F i z =
      a i + b i * z + ∑ j, F j (M.P i j * z))
    (n : ℕ) (i : Fin s) :
    (-1 : ℝ) ^ n * iteratedDeriv (n + 2) (F i) 0 =
      ∑ j, M.prodUInvPartial n i j * iteratedDeriv 2 (F j) 0 := by
  let v : ℕ → Fin s → ℝ := fun n j => (-1 : ℝ) ^ n * iteratedDeriv (n + 2) (F j) 0
  have h := taylorRecurrence_eq_prodUInvPartial M v
    (dstAffine_signedTaylor_recurrence M F a b hF hrec) n i
  simpa only [v, Matrix.mulVec, dotProduct, pow_zero, zero_add, one_mul] using h

/-- A differential supersolution for the rescaled stochastic equation
preserves a common lower bound on the initial values. -/
theorem stochastic_rescaling_preserves_lower_bound_of_le {s : ℕ}
    (M : PosMarkov s) (g g' : Fin s → ℝ → ℝ) (m : ℝ)
    (hinit : ∀ i, m ≤ g i 0)
    (hder : ∀ i x, 0 ≤ x → HasDerivAt (g i) (g' i x) x)
    (hrec : ∀ i x, 0 ≤ x → (∑ j, M.P i j * g j (M.P i j * x)) ≤ g' i x + g i x)
    (i : Fin s) {z : ℝ} (hz : 0 ≤ z) :
    m ≤ g i z := by
  let vals := ⋃ j : Fin s, g j '' Set.Icc 0 z
  have hcont (j : Fin s) : ContinuousOn (g j) (Set.Icc 0 z) :=
    fun x hx => (hder j x hx.1).continuousAt.continuousWithinAt
  have hcompact : IsCompact vals :=
    isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (hcont j)
  have hval (j : Fin s) {x : ℝ} (hx : x ∈ Set.Icc 0 z) : g j x ∈ vals :=
    Set.mem_iUnion.mpr ⟨j, x, hx, rfl⟩
  obtain ⟨b, hb, hmin⟩ := hcompact.exists_isMinOn
    ⟨g i 0, hval i ⟨le_rfl, hz⟩⟩ continuous_id.continuousOn
  have hmin' : ∀ j x, x ∈ Set.Icc 0 z → b ≤ g j x :=
    fun j x hx => hmin (hval j hx)
  obtain ⟨j, y, hy, hyval⟩ := Set.mem_iUnion.mp hb
  have hderiv_nonneg (x : ℝ) (hx : x ∈ Set.Icc 0 z) :
      0 ≤ g' j x + g j x - b := by
    apply sub_nonneg.mpr
    calc
      b = ∑ k, M.P j k * b := by rw [← Finset.sum_mul, M.row_sum, one_mul]
      _ ≤ ∑ k, M.P j k * g k (M.P j k * x) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hx' : M.P j k * x ∈ Set.Icc 0 z :=
          ⟨mul_nonneg (M.pos j k).le hx.1,
            (mul_le_of_le_one_left hx.1 (M.P_lt_one j k).le).trans hx.2⟩
        exact mul_le_mul_of_nonneg_left (hmin' k _ hx') (M.pos j k).le
      _ ≤ _ := hrec j x hx.1
  let H := fun x => Real.exp x * (g j x - b)
  have hH (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt H (Real.exp x * (g' j x + g j x - b)) x := by
    convert (Real.hasDerivAt_exp x).mul ((hder j x hx).sub_const b) using 1; ring
  have hmon : MonotoneOn H (Set.Icc 0 z) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
      (fun x hx => (hH x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hH x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hH x (interior_subset hx).1).deriv]
        exact mul_nonneg (Real.exp_pos x).le
          (hderiv_nonneg x (interior_subset hx)))
  have hbinit := hmon ⟨le_rfl, hz⟩ hy hy.1
  simp only [H, Real.exp_zero, one_mul, hyval, sub_self, mul_zero] at hbinit
  exact (hinit j).trans ((sub_nonpos.mp hbinit).trans (hmin' i z ⟨hz, le_rfl⟩))

/-- The rescaled stochastic differential equation preserves a common lower
bound on its initial values. For the differentiated mark equation, take
that lower bound to be the minimum entry of the chosen transition column. -/
theorem stochastic_rescaling_preserves_lower_bound {s : ℕ}
    (M : PosMarkov s) (g g' : Fin s → ℝ → ℝ) (m : ℝ)
    (hinit : ∀ i, m ≤ g i 0)
    (hder : ∀ i x, HasDerivAt (g i) (g' i x) x)
    (hrec : ∀ i x, 0 ≤ x → g' i x + g i x =
      ∑ j, M.P i j * g j (M.P i j * x))
    (i : Fin s) {z : ℝ} (hz : 0 ≤ z) :
    m ≤ g i z :=
  stochastic_rescaling_preserves_lower_bound_of_le M g g' m hinit
    (fun i x _ => hder i x) (fun i x hx => (hrec i x hx).ge) i hz

/-- The scalar mark equation yields the transition-column lower bound on
the derivative of the Poissonized mark total. -/
theorem dstMark_deriv_ge_column_lower_bound {s : ℕ} (M : PosMarkov s)
    (G : Fin s → ℝ → ℝ) (j : Fin s) (m : ℝ)
    (hG : ∀ i, ContDiff ℝ ⊤ (G i)) (hzero : ∀ i, G i 0 = 0)
    (hrec : ∀ i z, deriv (G i) z + G i z =
      M.P i j + ∑ k, G k (M.P i k * z))
    (hm : ∀ i, m ≤ M.P i j) (i : Fin s) {z : ℝ} (hz : 0 ≤ z) :
    m ≤ deriv (G i) z := by
  have hrec' (i : Fin s) (z : ℝ) :
      deriv (G i) z + G i z = M.P i j + (0 : ℝ) * z + ∑ k, G k (M.P i k * z) := by
    simpa only [zero_mul, add_zero] using hrec i z
  have hinit (i : Fin s) : m ≤ deriv (G i) 0 := by
    rw [(dstAffine_initial_derivatives M G (fun k => M.P k j) (fun _ => 0)
      hG hzero hrec' i).1]
    exact hm i
  have hder (i : Fin s) (x : ℝ) :
      HasDerivAt (deriv (G i)) (iteratedDeriv 2 (G i) x) x := by
    have h2 : ContDiff ℝ (1 + 1) (G i) := (hG i).of_le le_top
    have hd := (h2.differentiable_iteratedDeriv' 1 x).hasDerivAt
    simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using hd
  have heq (i : Fin s) (x : ℝ) : iteratedDeriv 2 (G i) x + deriv (G i) x =
      ∑ k, M.P i k * deriv (G k) (M.P i k * x) := by
    have he := iteratedDeriv_dstAffine M G (fun k => M.P k j) (fun _ => 0) hG hrec' 1 i x
    simpa only [iteratedDeriv_one, zero_mul, add_zero, deriv_const, zero_add, pow_one] using he
  exact stochastic_rescaling_preserves_lower_bound M
    (fun k => deriv (G k)) (fun k => iteratedDeriv 2 (G k)) m hinit hder
    (fun k x _ => heq k x) i hz


/-- The Poissonized normalized mark has the increment floor required by
the renewal-profile contraction. The bound applies column by column. -/
theorem dstMark_log_scaled_increment_ge {s : ℕ} (M : PosMarkov s)
    (G : Fin s → ℝ → ℝ) (j : Fin s) (m : ℝ)
    (hG : ∀ i, ContDiff ℝ ⊤ (G i)) (hzero : ∀ i, G i 0 = 0)
    (hrec : ∀ i z, deriv (G i) z + G i z =
      M.P i j + ∑ k, G k (M.P i k * z))
    (hm : ∀ i, m ≤ M.P i j) (i : Fin s) (x : ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) :
    let U := fun w : ℝ => G i (Real.exp w) / Real.exp w
    m * (v - u) ≤
      (if v = 0 then 0 else v * U (x + Real.log v)) -
        (if u = 0 then 0 else u * U (x + Real.log u)) := by
  intro U
  have hv : 0 < v := hu.trans_lt huv
  let E := Real.exp x
  have hE : 0 < E := Real.exp_pos x
  have hU (t : ℝ) (ht : 0 ≤ t) :
      (if t = 0 then 0 else t * U (x + Real.log t)) = G i (t * E) / E := by
    rcases ht.eq_or_lt with he | hpos
    · subst t; simp [hzero i]
    · have hlog : Real.exp (x + Real.log t) = t * E := by
        rw [Real.exp_add, Real.exp_log hpos, mul_comm]
      simp only [ite_eq_right hpos.ne', U, hlog]
      field_simp [hpos.ne', hE.ne']
  rw [hU v hv.le, hU u hu, ← sub_div]
  apply (le_div_iff₀ hE).mpr
  let f := fun z => G i z - m * z
  have hdiff : Differentiable ℝ (G i) := (hG i).differentiable (by simp)
  have hder (z : ℝ) : HasDerivAt f (deriv (G i) z - m) z := by
    have hmz : HasDerivAt (fun y : ℝ => m * y) m z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul m
    exact (hdiff z).hasDerivAt.sub hmz
  have hmon : MonotoneOn f (Set.Icc 0 (v * E)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (v * E))
      ((hdiff.continuous.sub (continuous_const.mul continuous_id)).continuousOn)
      (fun z _ => (hder z).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [(hder z).deriv]
        exact sub_nonneg.mpr (dstMark_deriv_ge_column_lower_bound M G j m hG hzero
          hrec hm i (interior_subset hz).1))
  have hle := mul_le_mul_of_nonneg_right huv.le hE.le
  have hmono := hmon ⟨mul_nonneg hu hE.le, hle⟩ ⟨mul_nonneg hv.le hE.le, le_rfl⟩ hle
  dsimp only [f] at hmono
  linarith only [hmono]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
