import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.ConePairEnergy

/-! Scalar bounds in the cone-shell probability and shortening argument. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- At most one competitor can lie in the small cap about the antipode of
the transmitted direction. The squared chord version avoids angular coordinates. -/
theorem gaussian_antipodal_chord_cap {n : ℕ} {v x y : Fin n → ℝ}
    (hv : OnUnitSphere v) (hx : OnUnitSphere x) (hy : OnUnitSphere y)
    {d : ℝ} (hxNear : innerProd v x < -1 + d / 4)
    (hyNear : innerProd v y < -1 + d / 4) :
    1 - d < innerProd x y := by
  have hTerm (i : Fin n) : (x i - y i) ^ 2 ≤ 2 * (x i + v i) ^ 2 + 2 * (y i + v i) ^ 2 := by
    nlinarith only [sq_nonneg (x i + y i + 2 * v i)]
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hTerm i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
  have hNorm (z : Fin n → ℝ) (hz : OnUnitSphere z) :
      ∑ i, (z i + v i) ^ 2 = 2 + 2 * innerProd v z := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    change sqNorm z + 2 * innerProd z v + sqNorm v = _
    rw [innerProd_comm z v, show sqNorm z = 1 from hz, show sqNorm v = 1 from hv]
    ring
  rw [hNorm x hx, hNorm y hy] at hSum
  change sqDist x y ≤ _ at hSum
  rw [sqDist_eq_expand, show sqNorm x = 1 from hx, show sqNorm y = 1 from hy] at hSum
  linarith only [hSum, hxNear, hyNear]

/-- The axial and radial density costs, followed by the cap power,
recover the pair-energy exponential at the saddle. -/
theorem gaussian_shell_saddle_product_le {n P x : ℝ} (hP : 0 < P)
    (hx : 0 ≤ x) (hx₂ : x ≤ 2) :
    let y := Real.sqrt P * (1 - x / 2)
    let r₂ := 1 + P / 4 * (x * (2 - x))
    Real.exp (-n * P * x / 4) ≤
      Real.exp (-n * (Real.sqrt P - y) ^ 2 / 2) *
        Real.exp (-n * (r₂ - 1 - Real.log r₂) / 2) *
          (1 / r₂) ^ ((n - 1) / 2) := by
  intro y r₂
  have hSphere : 0 ≤ x * (2 - x) := mul_nonneg hx (sub_nonneg.mpr hx₂)
  have hr₂ : 1 ≤ r₂ := le_add_of_nonneg_right (mul_nonneg (by positivity) hSphere)
  have hr₂' : 0 < r₂ := zero_lt_one.trans_le hr₂
  have hY : Real.sqrt P - y = Real.sqrt P * (x / 2) := by dsimp [y]; ring
  have hId : (Real.sqrt P - y) ^ 2 / 2 + (r₂ - 1 - Real.log r₂) / 2 =
      P * x / 4 - Real.log r₂ / 2 := by
    rw [hY, mul_pow, Real.sq_sqrt hP.le]
    dsimp [r₂]
    ring
  rw [Real.rpow_def_of_pos (one_div_pos.mpr hr₂'), Real.log_div one_ne_zero hr₂'.ne',
    Real.log_one, zero_sub, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hId' := congrArg (fun t : ℝ => -n * t) hId
  nlinarith only [hId', Real.log_nonneg hr₂]

/-- The saddle cap base is the inverse radial-saddle parameter. -/
theorem gaussian_shell_saddle_cap_base {P x : ℝ} (hP : 0 < P) (hx : 0 < x) (hx₂ : x < 2) :
    let y := Real.sqrt P * (1 - x / 2)
    let r₂ := 1 + P / 4 * (x * (2 - x))
    let t := x * y / (Real.sqrt r₂ * Real.sqrt (x * (2 - x)))
    0 < t ∧ t < 1 ∧ 1 - t ^ 2 = 1 / r₂ := by
  intro y r₂ t
  have hs : 0 < x * (2 - x) := mul_pos hx (sub_pos.mpr hx₂)
  have hr₂ : 1 ≤ r₂ := le_add_of_nonneg_right (mul_nonneg (by positivity) hs.le)
  have hr₂' : 0 < r₂ := zero_lt_one.trans_le hr₂
  have hy : 0 < y := mul_pos (Real.sqrt_pos.mpr hP) (by linarith)
  have ht : 0 < t := div_pos (mul_pos hx hy)
    (mul_pos (Real.sqrt_pos.mpr hr₂') (Real.sqrt_pos.mpr hs))
  have htSq : t ^ 2 = P / 4 * (x * (2 - x)) / r₂ := by
    dsimp [t, y]
    simp only [div_pow, mul_pow, Real.sq_sqrt hr₂'.le, Real.sq_sqrt hs.le, Real.sq_sqrt hP.le]
    field_simp [hr₂'.ne', hs.ne', hx.ne', (sub_pos.mpr hx₂).ne'] <;> ring
  have hBase : 1 - t ^ 2 = 1 / r₂ := by
    rw [htSq]
    calc
      _ = (r₂ - P / 4 * (x * (2 - x))) / r₂ := by
        field_simp [hr₂'.ne'] <;> ring
      _ = _ := by congr 1; dsimp [r₂]; ring
  have ht₂ : t ^ 2 < 1 := by linarith only [hBase, one_div_pos.mpr hr₂']
  have ht₁ : t < 1 := by
    by_contra! h
    nlinarith only [ht₂, mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ t + 1)]
  exact ⟨ht, ht₁, hBase⟩

/-- In a shell away from the axial poles, the unperturbed cap threshold
is bounded away from zero and one. -/
theorem gaussian_shell_saddle_squared_bounds {P x δ : ℝ} (hP : 0 < P)
    (hδ : 0 < δ) (hx₁ : δ ≤ x) (hx₂ : x ≤ 2 - δ) :
    let s := x * (2 - x)
    let H := 1 + P / 4 * s
    let q := (P / 4 * s) / H
    1 ≤ H ∧ H ≤ 1 + P / 4 ∧ P / 4 * δ ^ 2 / (1 + P / 4) ≤ q ∧
      q ≤ 1 - 1 / (1 + P / 4) := by
  intro s H q
  have hs₀ : δ ^ 2 ≤ s := by
    unfold s
    nlinarith only [mul_le_mul hx₁ (show δ ≤ 2 - x by linarith) hδ.le
      (show 0 ≤ x by linarith)]
  have hs₁ : s ≤ 1 := by unfold s; nlinarith only [sq_nonneg (x - 1)]
  have hs : 0 ≤ s := (sq_nonneg δ).trans hs₀
  have hH₀ : 1 ≤ H := le_add_of_nonneg_right (mul_nonneg (by positivity) hs)
  have hH₁ : H ≤ 1 + P / 4 := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ P / 4 by positivity)]
  have hH : 0 < H := zero_lt_one.trans_le hH₀
  have hHmax : 0 < 1 + P / 4 := by positivity
  refine ⟨hH₀, hH₁, ?_, ?_⟩
  · change P / 4 * δ ^ 2 / (1 + P / 4) ≤ (P / 4 * s) / H
    exact (div_le_div_of_nonneg_left (by positivity) hH hH₁).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs₀ (by positivity)) hH.le)
  · have hEq : q = 1 - 1 / H := by
      dsimp [q]
      have h0 : H - 1 = P / 4 * s := by unfold H; ring
      rw [← h0, sub_div, div_self hH.ne']
    rw [hEq]
    exact sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one hH hH₁) 1

/-- The cap base cancels from the ratio of the pairwise lens bound to
the one-cap lower bound. -/
theorem gaussian_shell_cap_ratio_le {n q₁ q₂ c₁ c₂ s overlap t : ℝ}
    (hn : 0 < n) (hc₁ : 0 < c₁) (hs : 0 < s)
    (hOverlap : 0 < overlap) (hq₂ : 0 ≤ q₂)
    (hCap : c₁ / n * s ^ t ≤ q₁)
    (hLens : q₂ ≤ c₂ * (overlap * s) ^ t) :
    q₂ / q₁ ≤ c₂ / c₁ * n * overlap ^ t := by
  have hLow : 0 < c₁ / n * s ^ t := mul_pos (div_pos hc₁ hn) (Real.rpow_pos_of_pos hs _)
  have hq₁ : 0 < q₁ := hLow.trans_le hCap
  calc
    _ ≤ q₂ / (c₁ / n * s ^ t) := div_le_div_of_nonneg_left hq₂ hLow hCap
    _ ≤ (c₂ * (overlap * s) ^ t) / (c₁ / n * s ^ t) := div_le_div_of_nonneg_right hLens hLow.le
    _ = _ := by
      rw [Real.mul_rpow hOverlap.le hs.le]
      field_simp [hc₁.ne', hn.ne', (Real.rpow_pos_of_pos hs t).ne'] <;> ring

/-- A uniform square-root comparison on arguments bounded away from zero. -/
theorem shell_sqrt_sub_le {u v δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) (hv : δ ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ |u - v| / (2 * Real.sqrt δ) := by
  have hδ' := Real.sqrt_pos.mpr hδ
  have hRoots : 2 * Real.sqrt δ ≤ Real.sqrt u + Real.sqrt v :=
    (by rw [two_mul]; exact add_le_add (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv))
  have hRootPos : 0 < Real.sqrt u + Real.sqrt v := (by positivity : 0 < 2 * Real.sqrt δ).trans_le hRoots
  have hEq : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v := by
    calc
      _ = Real.sqrt u ^ 2 - Real.sqrt v ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hδ.le.trans hu), Real.sq_sqrt (hδ.le.trans hv)]
  have hAbs := congrArg abs hEq
  rw [abs_mul, abs_of_pos hRootPos] at hAbs
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt δ)).mpr
  exact (mul_le_mul_of_nonneg_left hRoots (abs_nonneg _)).trans_eq hAbs

/-- The effect of perturbing both terms of a quotient with positive
denominators. -/
theorem shell_abs_div_sub_div_le {a a₀ b b₀ : ℝ} (hb : 0 < b) (hb₀ : 0 < b₀) :
    |a / b - a₀ / b₀| ≤ |a - a₀| / b + |a₀| * |b - b₀| / (b * b₀) := by
  have hEq : a / b - a₀ / b₀ = (a - a₀) / b + a₀ * (b₀ - b) / (b * b₀) := by
    field_simp [hb.ne', hb₀.ne'] <;> ring
  rw [hEq]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_div, abs_div, abs_mul a₀, abs_sub_comm b₀ b,
    abs_of_pos hb, abs_of_pos (mul_pos hb hb₀)]

/-- Competitors above the energy cutoff have a total contribution at most
the target exponential, using the exact ceiling message count. -/
theorem gaussian_distant_shell_sum_le {ι : Type*} {n : ℕ} {R F : ℝ}
    (S : Finset ι) (hCard : S.card ≤ Mn n R - 1)
    (E : ι → ℝ) (hCut : ∀ j ∈ S, F + R ≤ E j) :
    (∑ j ∈ S, Real.exp (-(n : ℝ) * E j)) ≤ Real.exp (-(n : ℝ) * F) := by
  have hM : 1 ≤ Mn n R := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hSize : (S.card : ℝ) ≤ Real.exp ((n : ℝ) * R) := by
    have hCard' : (S.card : ℝ) ≤ ((Mn n R - 1 : ℕ) : ℝ) := by exact_mod_cast hCard
    rw [Nat.cast_sub hM, Nat.cast_one] at hCard'
    have hCeil := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le
    unfold Mn at hCard'
    linarith only [hCard', hCeil]
  have hTerm (j : ι) (hj : j ∈ S) :
      Real.exp (-(n : ℝ) * E j) ≤ Real.exp (-(n : ℝ) * (F + R)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hCut j hj)
      (neg_nonpos.mpr (Nat.cast_nonneg n)))
  calc
    _ ≤ (S.card : ℝ) * Real.exp (-(n : ℝ) * (F + R)) := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S
        (fun j => Real.exp (-(n : ℝ) * E j)) _ hTerm
    _ ≤ Real.exp ((n : ℝ) * R) * Real.exp (-(n : ℝ) * (F + R)) :=
      mul_le_mul_of_nonneg_right hSize (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Converting a polynomially weighted shell-energy bound to the
finite-block logarithmic estimate after coordinate shortening. -/
theorem cone_finite_log_of_energy_upper {n k d : ℕ} {R P C gap : ℝ}
    (hm : 1 ≤ n - k) (hR : 0 < R) (hP : 0 < P) (hC : 1 ≤ C)
    (hPos : 0 < Smin (n - k) (Mn (n - k) R) P)
    (hEnergy : Smin (n - k) (Mn (n - k) R) P ≤
      C * ((n : ℝ) + 1) ^ d * Real.exp (-(n : ℝ) * (Fn n R P - gap))) :
    Fn n R P - gap ≤ Gn (n - k) R P +
      ((Real.log C + (k : ℝ) * R) / Real.log 2 + d) * Real.log ((n : ℝ) + 1) / (n : ℝ) := by
  have hn : 1 ≤ n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : 0 < ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k by omega)
  have hkn : k ≤ n := by omega
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₂ : 0 < (n : ℝ) + 1 := by positivity
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hlog := Real.log_le_log hPos hEnergy
  rw [Real.log_mul (mul_pos hC' (pow_pos hn₂ _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hC'.ne' (pow_pos hn₂ _).ne', Real.log_pow, Real.log_exp] at hlog
  have hGn : -Real.log (Smin (n - k) (Mn (n - k) R) P) =
      ((n - k : ℕ) : ℝ) * Gn (n - k) R P := by
    unfold Gn
    field_simp [hm'.ne'] <;> ring
  have hMain : (n : ℝ) * (Fn n R P - gap) ≤
      Real.log C + (d : ℝ) * Real.log ((n : ℝ) + 1) + ((n - k : ℕ) : ℝ) * Gn (n - k) R P := by
    linarith only [hlog, hGn]
  have hShift : ((n - k : ℕ) : ℝ) * Gn (n - k) R P ≤
      (n : ℝ) * Gn (n - k) R P + (k : ℝ) * R := by
    rw [Nat.cast_sub hkn]
    have h := mul_le_mul_of_nonneg_left (Gn_ge_neg_R hm hR hP) (Nat.cast_nonneg k)
    linarith only [h]
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogn₂ : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hConstant : Real.log C + (k : ℝ) * R ≤
      ((Real.log C + (k : ℝ) * R) / Real.log 2) * Real.log ((n : ℝ) + 1) := by
    have h₀ := add_nonneg (Real.log_nonneg hC) (mul_nonneg (Nat.cast_nonneg k) hR.le)
    have h := mul_le_mul_of_nonneg_left hLogn₂ (div_nonneg h₀ hLog₂.le)
    rw [div_mul_cancel₀ _ hLog₂.ne'] at h
    exact h
  have hScaled : (Fn n R P - gap - Gn (n - k) R P) * (n : ℝ) ≤
      ((Real.log C + (k : ℝ) * R) / Real.log 2 + d) * Real.log ((n : ℝ) + 1) := by
    linarith only [hMain, hShift, hConstant]
  have hDivide := (le_div_iff₀ hn').mpr hScaled
  linarith only [hDivide]

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
