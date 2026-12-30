import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.WeakMain

/-!
# High-privacy scores and local likelihood expansions (Theorem 6)
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology MeasureTheory Complex WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

section Dep
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Gaussian limit for triangular arrays with uniformly small increments and varying alphabets.** -/
theorem tendsto_pushM_dep {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {α : ℕ → Type*} [∀ j, Fintype (α j)] {q : ∀ j, α j → ℝ}
    (h0 : ∀ j a, 0 ≤ q j a) (h1 : ∀ j, ∑ a, q j a = 1) {c : ∀ j, α j → EuclideanSpace ℝ κ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hcδ : ∀ j a i, |(c j a).ofLp i| ≤ δ j) {m : κ → ℝ}
    (hm : ∀ i, Tendsto (fun j => (N j : ℝ) * ∑ a, q j a * (c j a).ofLp i) atTop (𝓝 (m i)))
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (hc2 : ∀ i i', Tendsto (fun j => (N j : ℝ) * ∑ a, q j a * ((c j a).ofLp i * (c j a).ofLp i')) atTop (𝓝 (S i i'))) :
    Tendsto (fun j => pushP (h0 j) (h1 j) (N j) fun y => ∑ r, c j (y r)) atTop (𝓝 (gNP m S)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  simp only [coe_pushP, coe_gNP]
  rw [charFun_gN hS]
  let u : ∀ j, α j → ℝ := fun j a => ∑ i, (c j a).ofLp i * t.ofLp i
  have hin : ∀ j a, inner ℝ (c j a) t = u j a := fun j a => by
    rw [inner_eq_dot]; simp [u, dotProduct]
  let τ : ℝ := ∑ i, |t.ofLp i|
  have hub : ∀ j a, |u j a| ≤ δ j * τ := by
    intro j a
    simp only [u, τ, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hcδ j a i) (abs_nonneg _)
  have hδτ : Tendsto (fun j => δ j * τ) atTop (𝓝 0) := by simpa using hδ.mul_const τ
  have hmu : Tendsto (fun j => (N j : ℝ) * ∑ a, q j a * u j a) atTop (𝓝 (∑ i, m i * t.ofLp i)) := by
    have := tendsto_finsetSum Finset.univ fun i _ => (hm i).mul_const (t.ofLp i)
    refine this.congr fun j => ?_
    simp only [u, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  have hvar : Tendsto (fun j => (N j : ℝ) * ∑ a, q j a * u j a ^ 2) atTop (𝓝 (t.ofLp ⬝ᵥ S *ᵥ t.ofLp)) := by
    have : Tendsto (fun j => ∑ i, ∑ i', (N j : ℝ) * (∑ a, q j a * ((c j a).ofLp i * (c j a).ofLp i')) *
        (t.ofLp i * t.ofLp i')) atTop (𝓝 (∑ i, ∑ i', S i i' * (t.ofLp i * t.ofLp i'))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ => (hc2 i i').mul_const (t.ofLp i * t.ofLp i')
    have e : ∑ i, ∑ i', S i i' * (t.ofLp i * t.ofLp i') = t.ofLp ⬝ᵥ S *ᵥ t.ofLp := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
    rw [e] at this
    refine this.congr fun j => ?_
    have h2 : ∀ a, q j a * u j a ^ 2 = ∑ i, ∑ i', q j a * ((c j a).ofLp i * (c j a).ofLp i') * (t.ofLp i * t.ofLp i') := by
      intro a
      simp only [u]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => by ring
    simp only [h2]
    have h3 : ∑ a, ∑ i, ∑ i', q j a * ((c j a).ofLp i * (c j a).ofLp i') * (t.ofLp i * t.ofLp i') =
        ∑ i, ∑ i', ∑ a, q j a * ((c j a).ofLp i * (c j a).ofLp i') * (t.ofLp i * t.ofLp i') := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← Finset.sum_mul]; ring
  -- third-order remainder
  have hrem : Tendsto (fun j => (N j : ℂ) * ∑ a, (q j a : ℂ) * (cexp (u j a * I) - 1 - u j a * I + (u j a ^ 2 / 2 : ℝ)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb := hvar.mul hδτ
    rw [mul_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hb
    filter_upwards [hδτ.eventually_le_const one_pos] with j hj
    rw [norm_mul, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 j a), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((exp_rem_bound ((hub j a).trans hj)).trans ?_) (h0 j a)
    calc |u j a| ^ 3 = u j a ^ 2 * |u j a| := by rw [← sq_abs (u j a)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hub j a) (sq_nonneg _)
  have hmC : Tendsto (fun j => (((N j : ℝ) * ∑ a, q j a * u j a : ℝ) : ℂ) * I) atTop
      (𝓝 ((∑ i, m i * t.ofLp i : ℝ) * I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hmu).mul_const I
  have hvC : Tendsto (fun j => (((N j : ℝ) * ∑ a, q j a * u j a ^ 2 : ℝ) : ℂ) / 2) atTop
      (𝓝 (((t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) : ℂ) / 2)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hvar).div_const 2
  have hsum := (hmC.sub hvC).add hrem
  have hexp := tendsto_one_add_pow_exp' hN
    (g := fun j => ∑ a, (q j a : ℂ) * cexp (u j a * I) - 1) (hsum.congr fun j => by
      have h1C : ∑ a, (q j a : ℂ) = 1 := by exact_mod_cast h1 j
      have : ∑ a, (q j a : ℂ) * cexp (u j a * I) - 1 =
          ∑ a, (q j a : ℂ) * (cexp (u j a * I) - 1) := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_one, h1C]
      rw [this]
      push_cast
      have e1 : ∑ a, (q j a : ℂ) * (cexp (u j a * I) - 1 - u j a * I + (u j a : ℂ) ^ 2 / 2) =
          ∑ a, (q j a : ℂ) * (cexp (u j a * I) - 1) - (∑ a, (q j a : ℂ) * u j a) * I +
            (∑ a, (q j a : ℂ) * (u j a : ℂ) ^ 2) / 2 := by
        rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e1]; ring)
  convert hexp using 1
  · funext j
    rw [charFun_pushM (h0 j)]
    simp only [hin]
    congr 1; ring
  · congr 2
    rw [dotProduct_comm]; simp [dotProduct]

end Dep

/-! ### Scores -/

section Score
variable {k : ℕ} {α : Type*} [Fintype α]

/-- Output law under the uniform input. -/
noncomputable def qu (Q : DMC (Fin k) α) (y : α) : ℝ := (∑ i, Q.trans i y) / k

/-- Normalized score `v_{y,i} = (Q(y|i)/q_u(y) - 1)/δ`; unused outputs are assigned score zero. -/
noncomputable def vS (Q : DMC (Fin k) α) (δ : ℝ) (y : α) (i : Fin k) : ℝ :=
  if qu Q y = 0 then 0 else (Q.trans i y / qu Q y - 1) / δ

/-- `G = E_{Y ~ q_u}[v_Y v_Yᵀ]`. -/
noncomputable def GM (Q : DMC (Fin k) α) (δ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ∑ y, qu Q y * (vS Q δ y i * vS Q δ y j)

lemma qu_nonneg (Q : DMC (Fin k) α) (y : α) : 0 ≤ qu Q y :=
  div_nonneg (Finset.sum_nonneg fun i _ => Q.nonneg i y) (Nat.cast_nonneg _)

lemma qu_sum (hk : 1 ≤ k) (Q : DMC (Fin k) α) : ∑ y, qu Q y = 1 := by
  have : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold qu
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [Q.sum_one, this]

lemma qu_zero (hk : 1 ≤ k) {Q : DMC (Fin k) α} {y : α} (h : qu Q y = 0) (i : Fin k) : Q.trans i y = 0 := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h1 : ∑ i, Q.trans i y = 0 := by
    unfold qu at h; rcases div_eq_zero_iff.mp h with h | h
    · exact h
    · exact absurd h hk0
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Q.nonneg i y).mp h1 i (Finset.mem_univ i)

lemma trans_eq (hk : 1 ≤ k) (Q : DMC (Fin k) α) {δ : ℝ} (hδ : 0 < δ) (y : α) (i : Fin k) :
    Q.trans i y = qu Q y * (1 + δ * vS Q δ y i) := by
  unfold vS
  split_ifs with h
  · rw [qu_zero hk h i, h]; ring
  · field_simp; ring

lemma vS_sum (hk : 1 ≤ k) (Q : DMC (Fin k) α) (δ : ℝ) (y : α) : ∑ i, vS Q δ y i = 0 := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold vS
  split_ifs with h
  · simp
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div]
    have : (∑ i, Q.trans i y) = k * qu Q y := by unfold qu; field_simp
    rw [this, mul_div_cancel_right₀ _ h]; simp

lemma qu_vS_sum (hk : 1 ≤ k) (Q : DMC (Fin k) α) {δ : ℝ} (hδ : 0 < δ) (i : Fin k) : ∑ y, qu Q y * vS Q δ y i = 0 := by
  have h1 := Q.sum_one i
  simp only [trans_eq hk Q hδ _ i, mul_add, mul_one, Finset.sum_add_distrib, qu_sum hk Q] at h1
  have h2 : ∑ y, qu Q y * (δ * vS Q δ y i) = δ * ∑ y, qu Q y * vS Q δ y i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  rw [h2] at h1
  have h3 : δ * ∑ y, qu Q y * vS Q δ y i = 0 := by linarith
  exact (mul_eq_zero.mp h3).resolve_left hδ.ne'

/-- Rescaled likelihoods lie in `[0,1]`. -/
lemma vS_repr (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) {Q : DMC (Fin k) α} (hQ : IsEpsLDP ε Q) (y : α) :
    ∃ (r : Fin k → ℝ) (c : ℝ), (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧ 0 ≤ c ∧ c ≤ 1 ∧
      ∀ i, vS Q (Real.exp ε - 1) y i = c * (r i - (∑ j, r j) / k) := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  by_cases h : qu Q y = 0
  · exact ⟨fun _ => 0, 0, fun _ => by norm_num, le_rfl, zero_le_one, fun i => by unfold vS; rw [if_pos h]; simp⟩
  have hq : 0 < qu Q y := (qu_nonneg Q y).lt_of_ne (Ne.symm h)
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨l, hl⟩ := Finite.exists_min fun i => Q.trans i y
  have hlq : Q.trans l y ≤ qu Q y := by
    unfold qu; rw [le_div_iff₀ hkr]
    calc _ = ∑ _i : Fin k, Q.trans l y := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hl i
  have hl0 : 0 < Q.trans l y := by
    refine (Q.nonneg l y).lt_of_ne fun h0 => h ?_
    unfold qu
    rw [Finset.sum_eq_zero fun i _ => ?_, zero_div]
    exact le_antisymm (by have := hQ i l y; rwa [← h0, mul_zero] at this) (Q.nonneg i y)
  refine ⟨fun i => (Q.trans i y / Q.trans l y - 1) / (Real.exp ε - 1), Q.trans l y / qu Q y, fun i => ⟨?_, ?_⟩,
    by positivity, (div_le_one hq).mpr hlq, fun i => ?_⟩
  · refine div_nonneg ?_ hδ.le
    rw [sub_nonneg, le_div_iff₀ hl0, one_mul]; exact hl i
  · rw [div_le_one hδ, sub_le_sub_iff_right, div_le_iff₀ hl0]; exact hQ i l y
  · unfold vS; rw [if_neg h]
    have hs : ∑ j, (Q.trans j y / Q.trans l y - 1) / (Real.exp ε - 1) =
        (k * qu Q y / Q.trans l y - k) / (Real.exp ε - 1) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div]
      have : (∑ i, Q.trans i y) = k * qu Q y := by unfold qu; field_simp
      rw [this]; simp
    rw [hs]; field_simp; ring

section Bounds
variable {ε : ℝ} {Q : DMC (Fin k) α}

lemma vS_diff_le (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (y : α) (i j : Fin k) :
    |vS Q (Real.exp ε - 1) y i - vS Q (Real.exp ε - 1) y j| ≤ 1 := by
  obtain ⟨r, c, hr, hc0, hc1, h⟩ := vS_repr hk hε hQ y
  rw [h, h, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hc0]
  have : |r i - r j| ≤ 1 := abs_le.mpr ⟨by linarith [(hr i).1, (hr j).2], by linarith [(hr i).2, (hr j).1]⟩
  exact mul_le_one₀ hc1 (abs_nonneg _) this

lemma vS_abs_le (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (y : α) (i : Fin k) :
    |vS Q (Real.exp ε - 1) y i| ≤ 1 := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : ∑ j, (vS Q (Real.exp ε - 1) y i - vS Q (Real.exp ε - 1) y j) = k * vS Q (Real.exp ε - 1) y i := by
    rw [Finset.sum_sub_distrib, vS_sum hk]; simp
  have h2 : |(k:ℝ) * vS Q (Real.exp ε - 1) y i| ≤ k := by
    rw [← h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j : Fin k, (1:ℝ) := Finset.sum_le_sum fun j _ => vS_diff_le hk hε hQ y i j
      _ = k := by simp
  rw [abs_mul, abs_of_pos hkr] at h2
  exact le_of_mul_le_mul_left (by linarith) hkr

lemma vS_sq_le (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (y : α) :
    ∑ i, vS Q (Real.exp ε - 1) y i ^ 2 ≤ criticalMk k := by
  obtain ⟨r, c, hr, hc0, hc1, h⟩ := vS_repr hk hε hQ y
  have h1 := critical_proj_norm_sq_le_Mk hk r (fun i => (hr i).1) fun i => (hr i).2
  simp only [h, mul_pow]
  rw [← Finset.mul_sum]
  exact (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => sq_nonneg _) (pow_le_one₀ hc0 hc1)).trans h1

/-- **Score bound** `tr G ≤ M_k`. -/
theorem trace_GM_le (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) : (GM Q (Real.exp ε - 1)).trace ≤ criticalMk k := by
  have e : (GM Q (Real.exp ε - 1)).trace = ∑ y, qu Q y * ∑ i, vS Q (Real.exp ε - 1) y i ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, GM, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  calc _ ≤ ∑ y, qu Q y * criticalMk k := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (vS_sq_le hk hε hQ y) (qu_nonneg Q y)
    _ = _ := by rw [← Finset.sum_mul, qu_sum hk, one_mul]

lemma GM_abs_le (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (i j : Fin k) : |GM Q (Real.exp ε - 1) i j| ≤ 1 := by
  simp only [GM, Matrix.of_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ y, qu Q y := Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (qu_nonneg Q y), abs_mul]
        exact mul_le_of_le_one_right (qu_nonneg Q y)
          (mul_le_one₀ (vS_abs_le hk hε hQ y i) (abs_nonneg _) (vS_abs_le hk hε hQ y j))
    _ = 1 := qu_sum hk Q

end Bounds

lemma GM_posSemidef (Q : DMC (Fin k) α) (δ : ℝ) : (GM Q δ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; simp only [GM, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact Finset.sum_congr rfl fun y _ => by ring
  · have e : star x ⬝ᵥ GM Q δ *ᵥ x = ∑ y, qu Q y * (∑ i, x i * vS Q δ y i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, GM, Matrix.of_apply, star_trivial, Pi.star_apply]
      simp only [Finset.sum_mul, Finset.mul_sum, sq]
      calc _ = ∑ i, ∑ y, ∑ j, x i * (qu Q y * (vS Q δ y i * vS Q δ y j) * x j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ y, ∑ i, ∑ j, x i * (qu Q y * (vS Q δ y i * vS Q δ y j) * x j) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]; exact Finset.sum_nonneg fun y _ => mul_nonneg (qu_nonneg Q y) (sq_nonneg _)

lemma GM_row (hk : 1 ≤ k) (Q : DMC (Fin k) α) (δ : ℝ) (i : Fin k) : ∑ j, GM Q δ i j = 0 := by
  simp only [GM, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  have : ∑ j, qu Q y * (vS Q δ y i * vS Q δ y j) = qu Q y * vS Q δ y i * ∑ j, vS Q δ y j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, vS_sum hk, mul_zero]

/-! ### Log-likelihood expansions -/

/-- Log-likelihood increment of input `i` against the uniform mixture. -/
noncomputable def cS (Q : DMC (Fin k) α) (δ : ℝ) (y : α) : EuclideanSpace ℝ (Fin k) :=
  toLp 2 fun i => Real.log (1 + δ * vS Q δ y i)

lemma marg_eq (hk : 1 ≤ k) (Q : DMC (Fin k) α) {δ : ℝ} (hδ : 0 < δ) (p : ProbDist (Fin k)) (y : α) :
    outputMarginal Q p.pmf y = qu Q y * (1 + δ * ∑ i, p.pmf i * vS Q δ y i) := by
  unfold outputMarginal
  simp only [trans_eq hk Q hδ y]
  have : ∀ i, p.pmf i * (qu Q y * (1 + δ * vS Q δ y i)) = qu Q y * p.pmf i + qu Q y * δ * (p.pmf i * vS Q δ y i) :=
    fun i => by ring
  simp only [this]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.sum_one]; ring

section Exp
variable {ε : ℝ} {Q : DMC (Fin k) α}

lemma pv_abs (hk : 1 ≤ k) (hε : 0 < ε) (hQ : IsEpsLDP ε Q) (p : ProbDist (Fin k)) (y : α) :
    |∑ i, p.pmf i * vS Q (Real.exp ε - 1) y i| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ i, p.pmf i := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (p.nonneg i)]
        exact mul_le_of_le_one_right (p.nonneg i) (vS_abs_le hk hε hQ y i)
    _ = 1 := p.sum_one

/-- Weighted error estimate used for all moment expansions. -/
lemma marg_err (hk : 1 ≤ k) (hε : 0 < ε) (hδ : Real.exp ε - 1 ≤ 1 / 2) (hQ : IsEpsLDP ε Q) (p : ProbDist (Fin k))
    {f g : α → ℝ} {C : ℝ} (h : ∀ y, |(1 + (Real.exp ε - 1) * ∑ i, p.pmf i * vS Q (Real.exp ε - 1) y i) * f y - g y| ≤ C) :
    |∑ y, outputMarginal Q p.pmf y * f y - ∑ y, qu Q y * g y| ≤ C := by
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ y, qu Q y * C := Finset.sum_le_sum fun y _ => by
        rw [marg_eq hk Q hδ0, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (qu_nonneg Q y)]
        exact mul_le_mul_of_nonneg_left (h y) (qu_nonneg Q y)
    _ = C := by rw [← Finset.sum_mul, qu_sum hk, one_mul]

lemma abs_x_le {δ s : ℝ} (hδ : 0 < δ) (hs : |s| ≤ 1) : |δ * s| ≤ δ := by
  rw [abs_mul, abs_of_pos hδ]; exact mul_le_of_le_one_right hδ.le hs

/-- First moment of the log-likelihood increments. -/
theorem cS_mean (hk : 1 ≤ k) (hε : 0 < ε) (hδ : Real.exp ε - 1 ≤ 1 / 2) (hQ : IsEpsLDP ε Q) (p : ProbDist (Fin k)) (l : Fin k) :
    |∑ y, outputMarginal Q p.pmf y * (cS Q (Real.exp ε - 1) y).ofLp l -
      (Real.exp ε - 1) ^ 2 * ((∑ i, GM Q (Real.exp ε - 1) l i * p.pmf i) - GM Q (Real.exp ε - 1) l l / 2)| ≤
      4 * (Real.exp ε - 1) ^ 3 := by
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  have hv := fun y i => vS_abs_le hk hε hQ y i
  have hs := fun y => pv_abs hk hε hQ p y
  have hz := qu_vS_sum hk Q hδ0 l
  have key := marg_err (f := fun y => (cS Q (Real.exp ε - 1) y).ofLp l) hk hε hδ hQ p (g := fun y => (Real.exp ε - 1) * vS Q (Real.exp ε - 1) y l +
    (Real.exp ε - 1) ^ 2 * ((∑ i, p.pmf i * vS Q (Real.exp ε - 1) y i) * vS Q (Real.exp ε - 1) y l - vS Q (Real.exp ε - 1) y l ^ 2 / 2))
    (C := 4 * (Real.exp ε - 1) ^ 3) fun y => ?_
  · refine le_trans (le_of_eq ?_) key
    congr 2
    simp only [mul_add, Finset.sum_add_distrib]
    have e1 : ∑ y, qu Q y * ((Real.exp ε - 1) * vS Q (Real.exp ε - 1) y l) = 0 := by
      rw [← mul_zero (Real.exp ε - 1), ← hz, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [e1, zero_add]
    have e2 : ∑ i, GM Q (Real.exp ε - 1) l i * p.pmf i =
        ∑ y, qu Q y * ((∑ i, p.pmf i * vS Q (Real.exp ε - 1) y i) * vS Q (Real.exp ε - 1) y l) := by
      simp only [GM, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
    have e3 : GM Q (Real.exp ε - 1) l l / 2 = ∑ y, qu Q y * (vS Q (Real.exp ε - 1) y l ^ 2 / 2) := by
      simp only [GM, Matrix.of_apply, Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [e2, e3, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  · simp only [cS]
    set δ := Real.exp ε - 1
    set v := vS Q δ y l
    set s := ∑ i, p.pmf i * vS Q δ y i
    have hx := abs_x_le hδ0 (hv y l)
    have h1 := log_quad (hx.trans hδ)
    have h2 := abs_x_le hδ0 (hs y)
    have h3 : |δ * v| ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
    set ρ := Real.log (1 + δ * v) - δ * v + (δ * v) ^ 2 / 2 with hρ
    have e : (1 + δ * s) * Real.log (1 + δ * v) - (δ * v + δ ^ 2 * (s * v - v ^ 2 / 2)) = (1 + δ * s) * ρ - δ ^ 3 * (s * v ^ 2) / 2 := by
      rw [hρ]; ring
    rw [e]
    have h4 : |1 + δ * s| ≤ 3 / 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have h5 : |s * v ^ 2| ≤ 1 := by
      rw [abs_mul, abs_pow]; exact mul_le_one₀ (hs y) (by positivity) (pow_le_one₀ (abs_nonneg _) (hv y l))
    have h6 : |δ ^ 3 * (s * v ^ 2) / 2| ≤ δ ^ 3 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (pow_pos hδ0 3), abs_two]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) h5) (by norm_num)
    have h7 : |(1 + δ * s) * ρ| ≤ 3 / 2 * (2 * δ ^ 3) := by
      rw [abs_mul]; exact mul_le_mul h4 (h1.trans (by linarith)) (abs_nonneg _) (by norm_num)
    have hd3 : 0 < δ ^ 3 := pow_pos hδ0 3
    refine (abs_sub _ _).trans ?_
    linarith

/-- Second moments of the log-likelihood increments. -/
theorem cS_second (hk : 1 ≤ k) (hε : 0 < ε) (hδ : Real.exp ε - 1 ≤ 1 / 2) (hQ : IsEpsLDP ε Q) (p : ProbDist (Fin k)) (l m : Fin k) :
    |∑ y, outputMarginal Q p.pmf y * ((cS Q (Real.exp ε - 1) y).ofLp l * (cS Q (Real.exp ε - 1) y).ofLp m) -
      (Real.exp ε - 1) ^ 2 * GM Q (Real.exp ε - 1) l m| ≤ 10 * (Real.exp ε - 1) ^ 3 := by
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  have hv := fun y i => vS_abs_le hk hε hQ y i
  have hs := fun y => pv_abs hk hε hQ p y
  have key := marg_err (f := fun y => (cS Q (Real.exp ε - 1) y).ofLp l * (cS Q (Real.exp ε - 1) y).ofLp m) hk hε hδ hQ p
    (g := fun y => (Real.exp ε - 1) ^ 2 * (vS Q (Real.exp ε - 1) y l * vS Q (Real.exp ε - 1) y m))
    (C := 10 * (Real.exp ε - 1) ^ 3) fun y => ?_
  · refine le_trans (le_of_eq ?_) key
    congr 2
    simp only [GM, Matrix.of_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  · simp only [cS]
    set δ := Real.exp ε - 1
    set v := vS Q δ y l
    set w := vS Q δ y m
    set s := ∑ i, p.pmf i * vS Q δ y i
    have hx := abs_x_le hδ0 (hv y l)
    have hw := abs_x_le hδ0 (hv y m)
    have h1 := log_lin (hx.trans hδ)
    have h1' := log_lin (hw.trans hδ)
    have h2 := abs_x_le hδ0 (hs y)
    set σ := Real.log (1 + δ * v) - δ * v with hσ
    set σ' := Real.log (1 + δ * w) - δ * w with hσ'
    have b1 : |σ| ≤ 2 * δ ^ 2 := h1.trans (by
      rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) hx 2; linarith)
    have b2 : |σ'| ≤ 2 * δ ^ 2 := h1'.trans (by
      rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) hw 2; linarith)
    have e : (1 + δ * s) * (Real.log (1 + δ * v) * Real.log (1 + δ * w)) - δ ^ 2 * (v * w) =
        (1 + δ * s) * ((δ * v) * σ' + σ * (δ * w) + σ * σ') + δ * s * ((δ * v) * (δ * w)) := by
      rw [hσ, hσ']; ring
    rw [e]
    have h4 : |1 + δ * s| ≤ 3 / 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have t1 : |(δ * v) * σ'| ≤ δ * (2 * δ ^ 2) := by rw [abs_mul]; exact mul_le_mul hx b2 (abs_nonneg _) hδ0.le
    have t2 : |σ * (δ * w)| ≤ (2 * δ ^ 2) * δ := by rw [abs_mul]; exact mul_le_mul b1 hw (abs_nonneg _) (by positivity)
    have t3 : |σ * σ'| ≤ (2 * δ ^ 2) * (2 * δ ^ 2) := by rw [abs_mul]; exact mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
    have t4 : |δ * s * ((δ * v) * (δ * w))| ≤ δ * (δ * δ) := by
      rw [abs_mul, abs_mul (δ * v)]
      exact mul_le_mul h2 (mul_le_mul hx hw (abs_nonneg _) hδ0.le) (by positivity) hδ0.le
    have hd4 : (2 * δ ^ 2) * (2 * δ ^ 2) ≤ 2 * δ ^ 3 := by nlinarith [pow_pos hδ0 3]
    have t5 : |(δ * v) * σ' + σ * (δ * w) + σ * σ'| ≤ 6 * δ ^ 3 := by
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_); nlinarith
    have t6 : |(1 + δ * s) * ((δ * v) * σ' + σ * (δ * w) + σ * σ')| ≤ 3 / 2 * (6 * δ ^ 3) := by
      rw [abs_mul]; exact mul_le_mul h4 t5 (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ?_
    have : 0 < δ ^ 3 := pow_pos hδ0 3
    nlinarith

lemma cS_abs (hk : 1 ≤ k) (hε : 0 < ε) (hδ : Real.exp ε - 1 ≤ 1 / 2) (hQ : IsEpsLDP ε Q) (y : α) (l : Fin k) :
    |(cS Q (Real.exp ε - 1) y).ofLp l| ≤ 2 * (Real.exp ε - 1) := by
  have hδ0 : 0 < Real.exp ε - 1 := by linarith [Real.one_lt_exp_iff.mpr hε]
  have hx := abs_x_le hδ0 (vS_abs_le hk hε hQ y l)
  have h1 := log_lin (hx.trans hδ)
  simp only [cS]
  set z := (Real.exp ε - 1) * vS Q (Real.exp ε - 1) y l
  have h2 := abs_sub_abs_le_abs_sub (Real.log (1 + z)) z
  have h3 : 2 * z ^ 2 ≤ |z| := by rw [← sq_abs]; nlinarith [abs_nonneg z]
  have h4 := abs_nonneg z
  nlinarith [sq_abs z]

end Exp

end Score

/-! ### Joint weak limit of the log-likelihood vector -/

theorem loglik_crit {k : ℕ} (hk : 1 ≤ k) {β : ℕ → Type} [∀ j, Fintype (β j)] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) {τ : ℝ} (hτ : Tendsto (fun j => Real.sqrt (N j) * (Real.exp (ε j) - 1)) atTop (𝓝 τ))
    {Q : ∀ j, DMC (Fin k) (β j)} (hQ : ∀ j, IsEpsLDP (ε j) (Q j)) {p : ℕ → ProbDist (Fin k)} {p₀ : ProbDist (Fin k)}
    (hp : Tendsto (fun j => (p j).pmf) atTop (𝓝 p₀.pmf)) {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef)
    (hG : Tendsto (fun j => ((N j : ℝ) * (Real.exp (ε j) - 1) ^ 2) • GM (Q j) (Real.exp (ε j) - 1)) atTop (𝓝 A)) :
    Tendsto (fun j => pushP (marg_nonneg' (Q j) (p j)) (marg_sum' (Q j) (p j)) (N j)
      fun y => ∑ r, cS (Q j) (Real.exp (ε j) - 1) (y r)) atTop
      (𝓝 (gNP (fun l => (∑ i, A l i * p₀.pmf i) - A l l / 2) A)) := by
  have hs := tendsto_sqrt_natCast hN
  have hδ0 : ∀ j, 0 < Real.exp (ε j) - 1 := fun j => by linarith [Real.one_lt_exp_iff.mpr (hε j)]
  have hδ : Tendsto (fun j => Real.exp (ε j) - 1) atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp hs).mul hτ
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with j hj
    simp only [Function.comp]; rw [← mul_assoc, inv_mul_cancel₀ hj.ne', one_mul]
  have hb : Tendsto (fun j => (N j : ℝ) * (Real.exp (ε j) - 1) ^ 2) atTop (𝓝 (τ ^ 2)) := by
    refine (hτ.pow 2).congr fun j => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h3 : ∀ C : ℝ, Tendsto (fun j => (N j : ℝ) * (C * (Real.exp (ε j) - 1) ^ 3)) atTop (𝓝 0) := by
    intro C
    have := (hb.mul hδ).const_mul C
    rw [mul_zero, mul_zero] at this
    exact this.congr fun j => by ring
  have hsm : ∀ᶠ j in atTop, Real.exp (ε j) - 1 ≤ 1 / 2 := hδ.eventually_le_const (by norm_num)
  have hGe : ∀ l m, Tendsto (fun j => (N j : ℝ) * (Real.exp (ε j) - 1) ^ 2 * GM (Q j) (Real.exp (ε j) - 1) l m) atTop (𝓝 (A l m)) := by
    intro l m
    exact ((continuous_apply_apply l m).tendsto A).comp hG
  have hpi : ∀ i, Tendsto (fun j => (p j).pmf i) atTop (𝓝 (p₀.pmf i)) := fun i => (tendsto_pi_nhds.mp hp) i
  -- the finitely many initial indices are handled by an index shift
  obtain ⟨j₀, hj₀⟩ := hsm.exists_forall_of_atTop
  rw [← tendsto_add_atTop_iff_nat j₀]
  have hsh := tendsto_add_atTop_nat j₀
  refine tendsto_pushM_dep (hN.comp hsh) (fun j a => marg_nonneg' (Q (j + j₀)) (p (j + j₀)) a)
    (fun j => marg_sum' (Q (j + j₀)) (p (j + j₀))) (δ := fun j => 2 * (Real.exp (ε (j + j₀)) - 1)) ?_ ?_ ?_ hA ?_
  · have := (hδ.const_mul 2).comp hsh; rwa [mul_zero] at this
  · exact fun j a i => cS_abs hk (hε _) (hj₀ _ (Nat.le_add_left _ _)) (hQ _) a i
  · intro l
    have hmain : Tendsto (fun j => (N j : ℝ) * (Real.exp (ε j) - 1) ^ 2 *
        ((∑ i, GM (Q j) (Real.exp (ε j) - 1) l i * (p j).pmf i) - GM (Q j) (Real.exp (ε j) - 1) l l / 2)) atTop
        (𝓝 ((∑ i, A l i * p₀.pmf i) - A l l / 2)) := by
      have h4 := (tendsto_finsetSum Finset.univ fun i _ => (hGe l i).mul (hpi i)).sub ((hGe l l).div_const 2)
      refine h4.congr fun j => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring
    have h5 : Tendsto (fun j => (N (j + j₀) : ℝ) * ∑ a, outputMarginal (Q (j + j₀)) (p (j + j₀)).pmf a *
        (cS (Q (j + j₀)) (Real.exp (ε (j + j₀)) - 1) a).ofLp l - (N (j + j₀) : ℝ) * (Real.exp (ε (j + j₀)) - 1) ^ 2 *
        ((∑ i, GM (Q (j + j₀)) (Real.exp (ε (j + j₀)) - 1) l i * (p (j + j₀)).pmf i) - GM (Q (j + j₀)) (Real.exp (ε (j + j₀)) - 1) l l / 2))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => ?_) ((h3 4).comp hsh)
      have := cS_mean hk (hε (j + j₀)) (hj₀ _ (Nat.le_add_left _ _)) (hQ (j + j₀)) (p (j + j₀)) l
      rw [Real.norm_eq_abs, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    have h6 := h5.add (hmain.comp hsh)
    rw [zero_add] at h6
    refine h6.congr fun j => ?_
    simp only [Function.comp]; ring
  · intro l m
    have h5 : Tendsto (fun j => (N (j + j₀) : ℝ) * ∑ a, outputMarginal (Q (j + j₀)) (p (j + j₀)).pmf a *
        ((cS (Q (j + j₀)) (Real.exp (ε (j + j₀)) - 1) a).ofLp l * (cS (Q (j + j₀)) (Real.exp (ε (j + j₀)) - 1) a).ofLp m) -
        (N (j + j₀) : ℝ) * (Real.exp (ε (j + j₀)) - 1) ^ 2 * GM (Q (j + j₀)) (Real.exp (ε (j + j₀)) - 1) l m) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => ?_) ((h3 10).comp hsh)
      have := cS_second hk (hε (j + j₀)) (hj₀ _ (Nat.le_add_left _ _)) (hQ (j + j₀)) (p (j + j₀)) l m
      rw [Real.norm_eq_abs, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    have h6 := h5.add ((hGe l m).comp hsh)
    rw [zero_add] at h6
    refine h6.congr fun j => ?_
    simp only [Function.comp]; ring

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
