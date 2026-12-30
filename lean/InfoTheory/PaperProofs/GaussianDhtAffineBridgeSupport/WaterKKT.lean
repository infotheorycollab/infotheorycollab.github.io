import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.RelayAlgebra
import Mathlib.Topology.Order.Compact

/-! # The information allocation over parallel components and its optimality conditions -/

open Real Set Finset

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

variable {d : ℕ}

/-- Feasible information allocations. -/
def allocations (d : ℕ) (r : ℝ) : Set (Fin d → ℝ) := {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k ≤ r}

/-- The sum of the scalar Gaussian functionals at a given allocation. -/
def allocValue (a b : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ k, gaussianHanValue (a k) (b k) (exp (-2 * x k))

/-- The parallel Gaussian exponent: the best allocation of `r` nats over the components. -/
def parallelExponent (a b : Fin d → ℝ) (r : ℝ) : ℝ := sSup (allocValue a b '' allocations d r)

theorem isCompact_allocations (r : ℝ) : IsCompact (allocations d r) := by
  have hcl : IsClosed (allocations d r) := by
    have h1 : IsClosed {x : Fin d → ℝ | ∀ k, 0 ≤ x k} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
    exact h1.inter (isClosed_le (continuous_finsetSum _ fun k _ => continuous_apply k)
      continuous_const)
  refine (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := (0 : ℝ)) (b := r)).of_isClosed_subset
    hcl fun x hx k _ => ⟨hx.1 k, ?_⟩
  exact (single_le_sum (fun j _ => hx.1 j) (mem_univ k)).trans hx.2

theorem allocations_nonempty {r : ℝ} (hr : 0 ≤ r) : (allocations d r).Nonempty :=
  ⟨0, fun _ => le_rfl, by simpa using hr⟩

variable {a b : Fin d → ℝ} (ha : ∀ k, a k ^ 2 < 1) (hb : ∀ k, b k ^ 2 < 1)
include ha hb

theorem continuous_allocValue : Continuous (allocValue a b) := by
  refine continuous_finsetSum _ fun k _ => ?_
  have h : Continuous fun r => gaussianHanValue (a k) (b k) (exp (-2 * r)) :=
    continuous_iff_continuousAt.mpr fun r =>
      (hasDerivAt_gaussianHanValue_exp (ha k) (hb k) r).continuousAt
  exact h.comp (continuous_apply k)

theorem exists_optimal_allocation {r : ℝ} (hr : 0 ≤ r) :
    ∃ x ∈ allocations d r, allocValue a b x = parallelExponent a b r ∧
      ∀ y ∈ allocations d r, allocValue a b y ≤ allocValue a b x := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_allocations (d := d) r).exists_isMaxOn
    (allocations_nonempty hr) (continuous_allocValue ha hb).continuousOn
  refine ⟨x, hx, ?_, fun y hy => hmax hy⟩
  refine le_antisymm (le_csSup ?_ (mem_image_of_mem _ hx)) (csSup_le ⟨_, mem_image_of_mem _ hx⟩ ?_)
  · exact ⟨_, forall_mem_image.mpr fun y hy => hmax hy⟩
  · exact forall_mem_image.mpr fun y hy => hmax hy

theorem allocValue_le_parallelExponent {r : ℝ} (hr : 0 ≤ r) {y : Fin d → ℝ}
    (hy : y ∈ allocations d r) : allocValue a b y ≤ parallelExponent a b r := by
  obtain ⟨x, -, hx, hmax⟩ := exists_optimal_allocation ha hb hr
  exact hx ▸ hmax y hy

private theorem hasDerivAt_line (x v : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => allocValue a b (x + s • v))
      (∑ k, hanSlope (a k) (b k) (exp (-2 * x k)) * v k) 0 := by
  unfold allocValue
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 : HasDerivAt (fun s : ℝ => (x + s • v) k) (v k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (x k)
  have h2 := hasDerivAt_gaussianHanValue_exp (ha k) (hb k) ((x + (0 : ℝ) • v) k)
  have h3 := h2.comp (0 : ℝ) h1
  have e : (x + (0 : ℝ) • v) k = x k := by simp
  rw [e] at h3
  exact h3

/-- Feasible directions cannot improve an optimal allocation. -/
private theorem slope_direction_le {r : ℝ} {x : Fin d → ℝ}
    (hmax : ∀ y ∈ allocations d r, allocValue a b y ≤ allocValue a b x) (v : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hfeas : ∀ s, 0 ≤ s → s ≤ δ → x + s • v ∈ allocations d r) :
    ∑ k, hanSlope (a k) (b k) (exp (-2 * x k)) * v k ≤ 0 := by
  have hd := (hasDerivAt_line ha hb x v).hasDerivWithinAt (s := Ioi 0)
  have ht := hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.mpr le_rfl) |>.mp hd
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  rw [slope_def_field]
  have h1 := hmax _ (hfeas s hs.1.le hs.2.le)
  have h2 : x + (0 : ℝ) • v = x := by simp
  rw [h2, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.1.le

/-- **Optimality conditions.** A common multiplier dominates all marginal gains, with equality on
the active components, and it vanishes unless the budget is exhausted. -/
theorem exists_multiplier {r : ℝ} {x : Fin d → ℝ} (hx : x ∈ allocations d r)
    (hmax : ∀ y ∈ allocations d r, allocValue a b y ≤ allocValue a b x) :
    ∃ μ : ℝ, 0 ≤ μ ∧ (∀ k, hanSlope (a k) (b k) (exp (-2 * x k)) ≤ μ) ∧
      ∑ k, hanSlope (a k) (b k) (exp (-2 * x k)) * x k = μ * ∑ k, x k ∧
      μ * (r - ∑ k, x k) = 0 := by
  let g (k : Fin d) := hanSlope (a k) (b k) (exp (-2 * x k))
  have hg (k : Fin d) : 0 ≤ g k := hanSlope_nonneg (ha k) (exp_pos _)
  rcases isEmpty_or_nonempty (Fin d) with he | he
  · exact ⟨0, le_rfl, fun k => (he.false k).elim, by simp, by simp⟩
  obtain ⟨m, -, hm⟩ := exists_max_image (Finset.univ : Finset (Fin d)) g univ_nonempty
  let e (k j : Fin d) : ℝ := if j = k then 1 else 0
  have he0 (k j : Fin d) : 0 ≤ e k j := by simp only [e]; split_ifs <;> norm_num
  have hes (k : Fin d) : ∑ j, e k j = 1 := by simp [e]
  have heg (k : Fin d) : ∑ j, g j * e k j = g k := by simp [e]
  -- moving information from an active component to the best one
  have hmove (k : Fin d) (h0 : 0 < x k) : g m ≤ g k := by
    have hfeas (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ x k) :
        x + s • (fun j => e m j - e k j) ∈ allocations d r := by
      refine ⟨fun j => ?_, ?_⟩
      · have h1 := mul_nonneg hs (he0 m j)
        have h2 : s * e k j ≤ x j := by
          simp only [e]
          split_ifs with hj
          · rw [hj]; linarith
          · simpa using hx.1 j
        change 0 ≤ x j + s * (e m j - e k j)
        linarith
      · have h1 : ∑ j, (x + s • (fun j => e m j - e k j)) j =
            ∑ j, x j + s * (∑ j, e m j - ∑ j, e k j) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]; rfl
        rw [h1, hes, hes, sub_self, mul_zero, add_zero]; exact hx.2
    have h := slope_direction_le ha hb hmax (fun j => e m j - e k j) h0 hfeas
    have h1 : ∑ j, g j * (e m j - e k j) = g m - g k := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, heg, heg]
    have h2 : ∑ j, g j * (e m j - e k j) ≤ 0 := h
    linarith
  -- spending unused budget
  have hadd (h0 : ∑ j, x j < r) : g m ≤ 0 := by
    have hfeas (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ r - ∑ j, x j) :
        x + s • e m ∈ allocations d r := by
      refine ⟨fun j => ?_, ?_⟩
      · have h1 := mul_nonneg hs (he0 m j)
        have h2 := hx.1 j
        change 0 ≤ x j + s * e m j
        linarith
      · have h1 : ∑ j, (x + s • e m) j = ∑ j, x j + s * ∑ j, e m j := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]; rfl
        rw [h1, hes]; linarith
    have h := slope_direction_le ha hb hmax (e m) (sub_pos.mpr h0) hfeas
    have h2 : ∑ j, g j * e m j ≤ 0 := h
    rwa [heg] at h2
  refine ⟨g m, hg m, fun k => hm k (mem_univ k), ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_lt_of_le (hx.1 k) with h0 | h0
    · rw [← h0, mul_zero, mul_zero]
    · rw [show g m = hanSlope (a k) (b k) (exp (-2 * x k)) from
        le_antisymm (hmove k h0) (hm k (mem_univ k))]
  · rcases eq_or_lt_of_le hx.2 with h0 | h0
    · rw [h0, sub_self, mul_zero]
    · rw [le_antisymm (hadd h0) (hg m), zero_mul]

/-- The tangents at the optimal allocation, summed over a block of letter informations with total
at most `n r`, are at most `n` times the parallel exponent. -/
theorem sum_tangent_le {r : ℝ} (hr : 0 ≤ r) : ∃ x : Fin d → ℝ, (∀ k, 0 ≤ x k) ∧
    ∀ (n : ℕ) (I : Fin n → Fin d → ℝ), (∀ i k, 0 ≤ I i k) → ∑ i, ∑ k, I i k ≤ n * r →
      ∑ i, ∑ k, (gaussianHanValue (a k) (b k) (exp (-2 * x k)) +
        hanSlope (a k) (b k) (exp (-2 * x k)) * (I i k - x k)) ≤ n * parallelExponent a b r := by
  obtain ⟨x, hx, hval, hmax⟩ := exists_optimal_allocation ha hb hr
  obtain ⟨μ, hμ, hle, heq, hslack⟩ := exists_multiplier ha hb hx hmax
  refine ⟨x, hx.1, fun n I hI hsum => ?_⟩
  let g (k : Fin d) := hanSlope (a k) (b k) (exp (-2 * x k))
  have h1 (i : Fin n) : ∑ k, (gaussianHanValue (a k) (b k) (exp (-2 * x k)) +
      g k * (I i k - x k)) ≤ parallelExponent a b r + μ * ∑ k, I i k - μ * r := by
    have e : ∑ k, (gaussianHanValue (a k) (b k) (exp (-2 * x k)) + g k * (I i k - x k)) =
        allocValue a b x + ∑ k, g k * I i k - ∑ k, g k * x k := by
      simp only [allocValue, mul_sub, sum_add_distrib, sum_sub_distrib]; ring
    have h2 : ∑ k, g k * I i k ≤ μ * ∑ k, I i k := by
      rw [mul_sum]
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hle k) (hI i k)
    have h3 : ∑ k, g k * x k = μ * ∑ k, x k := heq
    rw [e, hval, h3]
    linarith
  calc _ ≤ ∑ i : Fin n, (parallelExponent a b r + μ * ∑ k, I i k - μ * r) :=
        sum_le_sum fun i _ => h1 i
    _ = n * parallelExponent a b r + μ * (∑ i, ∑ k, I i k - n * r) := by
        simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_sum]
        ring
    _ ≤ _ := by
        have := mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hsum)
        linarith

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
