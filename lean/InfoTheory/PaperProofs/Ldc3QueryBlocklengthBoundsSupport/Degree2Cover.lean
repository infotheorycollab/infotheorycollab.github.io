import Mathlib
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Core
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Prior

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

/-! ### Section 2.2: Classical Degree-2 Matching Overwrite Bound (Lemma 3)

    We give a completely self-contained, elementary proof of Lemma 3 (`lem_t2_cover`)
    without Matrix Lieb concavity: the Rademacher spectral norm bound
    `E_unif[V(b)] ≤ n √(2 K ln(4n))` is proved directly via the `2p`-th moment method
    on products of signed matching matrices, `Stirling.stirlingSeq_antitone`, and
    `e^x ≤ √2 (1 + x)` on `[0, 1]`. -/

/-! #### Part 1: KL superadditivity on product uniform measure and `ln 2 - h_e((1+μ)/2) ≥ μ^2 / 2` -/

/-- Elementary Pinsker bound for binary entropy: for `μ ∈ [-1, 1]`,
    `μ^2 / 2 ≤ ln 2 - h_e((1 + μ) / 2)`. -/
lemma kl_binary_ge_half_sq {μ : ℝ} (hμ : |μ| ≤ 1) :
    μ ^ 2 / 2 ≤ Real.log 2 - binEntNat ((1 + μ) / 2) := by
  have hm1 : -1 ≤ μ := (abs_le.mp hμ).1
  have hp1 : μ ≤ 1 := (abs_le.mp hμ).2
  by_cases h1 : μ = 1
  · subst h1; unfold binEntNat; simp
    have hln2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith
  · by_cases hm1' : μ = -1
    · subst hm1'; unfold binEntNat; simp
      have hln2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      linarith
    · -- On (-1, 1), define f(t) = (1+t)/2 ln(1+t) + (1-t)/2 ln(1-t) - t^2 / 2
      -- f(0) = 0, f'(t) = (1/2) ln((1+t)/(1-t)) - t, f''(t) = 1/(1-t^2) - 1 = t^2/(1-t^2) ≥ 0!
      have hpos_p : 0 < 1 + μ := by linarith [lt_of_le_of_ne hm1 (Ne.symm hm1')]
      have hpos_m : 0 < 1 - μ := by linarith [lt_of_le_of_ne hp1 h1]
      -- Simplify RHS = (1+μ)/2 * ln(1+μ) + (1-μ)/2 * ln(1-μ)
      have hrhs : Real.log 2 - binEntNat ((1 + μ) / 2) =
          ((1 + μ) / 2) * Real.log (1 + μ) + ((1 - μ) / 2) * Real.log (1 - μ) := by
        unfold binEntNat
        have hsub : 1 - (1 + μ) / 2 = (1 - μ) / 2 := by ring
        rw [hsub, Real.log_div hpos_p.ne' (by norm_num), Real.log_div hpos_m.ne' (by norm_num)]
        ring
      rw [hrhs]
      -- Show f(t) = ((1+t)/2) ln(1+t) + ((1-t)/2) ln(1-t) - t^2/2 ≥ 0 on (-1, 1)
      let f : ℝ → ℝ := fun t => ((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t) - t ^ 2 / 2
      let df : ℝ → ℝ := fun t => (1 / 2) * Real.log ((1 + t) / (1 - t)) - t
      have hdf : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (df t) t := by
        intro t ht
        have htp : 0 < 1 + t := by linarith [ht.1]
        have htm : 0 < 1 - t := by linarith [ht.2]
        have h1 : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) t := by
          simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).div_const 2
        have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹) t := by
          have := ((hasDerivAt_id' t).const_add (1 : ℝ)).log htp.ne'
          simpa using this
        have h3 : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-(1 / 2)) t := by
          have := ((hasDerivAt_id' t).const_sub (1 : ℝ)).div_const 2
          convert this using 1; ring
        have h4 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
          have := ((hasDerivAt_id' t).const_sub (1 : ℝ)).log htm.ne'
          simpa [neg_div, div_eq_mul_inv] using this
        have h5 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          have := ((hasDerivAt_id' t).pow 2).div_const 2
          convert this using 1; ring
        have hcomb := ((h1.mul h2).add (h3.mul h4)).sub h5
        convert hcomb using 1
        simp only [df, Real.log_div htp.ne' htm.ne']
        field_simp [htp.ne', htm.ne']
        ring
      have hddf : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ deriv df t := by
        intro t ht
        have htp : 0 < 1 + t := by linarith [ht.1]
        have htm : 0 < 1 - t := by linarith [ht.2]
        have hd : HasDerivAt df (t ^ 2 / (1 - t ^ 2)) t := by
          have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹) t := by
            simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log htp.ne'
          have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
            have := ((hasDerivAt_id' t).const_sub (1 : ℝ)).log htm.ne'
            simpa [neg_div, div_eq_mul_inv] using this
          have h3 : HasDerivAt (fun x : ℝ => (1 / 2) * (Real.log (1 + x) - Real.log (1 - x)) - x)
              ((1 / 2) * ((1 + t)⁻¹ - -(1 - t)⁻¹) - 1) t :=
            ((h1.sub h2).const_mul (1 / 2)).sub (hasDerivAt_id' t)
          have heq : df =ᶠ[nhds t] (fun x : ℝ => (1 / 2) * (Real.log (1 + x) - Real.log (1 - x)) - x) := by
            filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht] with x hx
            simp only [df, Real.log_div (by linarith [hx.1] : (1 + x) ≠ 0) (by linarith [hx.2] : (1 - x) ≠ 0)]
          have h4 := h3.congr_of_eventuallyEq heq
          convert h4 using 1
          have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
          field_simp [htp.ne', htm.ne', h1mt2]
          ring
        rw [hd.deriv]
        exact div_nonneg (sq_nonneg t) (by nlinarith)
      have hdf_mono : MonotoneOn df (Set.Ioo (-1 : ℝ) 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 1)
        · intro t ht
          have htp : 0 < 1 + t := by linarith [ht.1]
          have htm : 0 < 1 - t := by linarith [ht.2]
          have hd : HasDerivAt df (t ^ 2 / (1 - t ^ 2)) t := by
            have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹) t := by
              simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log htp.ne'
            have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
              have := ((hasDerivAt_id' t).const_sub (1 : ℝ)).log htm.ne'
              simpa [neg_div, div_eq_mul_inv] using this
            have h3 := ((h1.sub h2).const_mul (1 / 2)).sub (hasDerivAt_id' t)
            have heq : df =ᶠ[nhds t] (fun x : ℝ => (1 / 2) * (Real.log (1 + x) - Real.log (1 - x)) - x) := by
              filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht] with x hx
              simp only [df, Real.log_div (by linarith [hx.1] : (1 + x) ≠ 0) (by linarith [hx.2] : (1 - x) ≠ 0)]
            convert h3.congr_of_eventuallyEq heq using 1
            have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
            field_simp [htp.ne', htm.ne', h1mt2]; ring
          exact hd.continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ioo] at ht
          have htp : 0 < 1 + t := by linarith [ht.1]
          have htm : 0 < 1 - t := by linarith [ht.2]
          have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹) t := by
            simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log htp.ne'
          have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
            have := ((hasDerivAt_id' t).const_sub (1 : ℝ)).log htm.ne'
            simpa [neg_div, div_eq_mul_inv] using this
          have h3 := ((h1.sub h2).const_mul (1 / 2)).sub (hasDerivAt_id' t)
          have heq : df =ᶠ[nhds t] (fun x : ℝ => (1 / 2) * (Real.log (1 + x) - Real.log (1 - x)) - x) := by
            filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht] with x hx
            simp only [df, Real.log_div (by linarith [hx.1] : (1 + x) ≠ 0) (by linarith [hx.2] : (1 - x) ≠ 0)]
          exact (h3.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Ioo] at ht; exact hddf t ht
      have hdf0 : df 0 = 0 := by simp [df]
      have hf0 : f 0 = 0 := by simp [f]
      suffices hf_nn : 0 ≤ f μ by simp only [f] at hf_nn; linarith
      rcases le_or_gt 0 μ with hμ0 | hμ0
      · -- f is monotone on [0, μ] ⊆ (-1, 1)
        have hmono : MonotoneOn f (Set.Icc 0 μ) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 μ)
          · intro t ht; exact (hdf t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
          · intro t ht; rw [interior_Icc] at ht
            exact (hdf t ⟨by linarith [ht.1], by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
          · intro t ht; rw [interior_Icc] at ht
            rw [(hdf t ⟨by linarith [ht.1], by linarith [ht.2]⟩).deriv, ← hdf0]
            exact hdf_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1.le
        rw [← hf0]
        exact hmono ⟨le_refl 0, hμ0⟩ ⟨hμ0, le_refl μ⟩ hμ0
      · -- f is antitone on [μ, 0] ⊆ (-1, 1)
        have hanti : AntitoneOn f (Set.Icc μ 0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc μ 0)
          · intro t ht; exact (hdf t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
          · intro t ht; rw [interior_Icc] at ht
            exact (hdf t ⟨by linarith [ht.1], by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
          · intro t ht; rw [interior_Icc] at ht
            rw [(hdf t ⟨by linarith [ht.1], by linarith [ht.2]⟩).deriv, ← hdf0]
            exact hdf_mono ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩ ht.2.le
        rw [← hf0]
        exact hanti ⟨le_refl μ, hμ0.le⟩ ⟨hμ0.le, le_refl 0⟩ hμ0.le

/-- KL superadditivity against the uniform product measure on `{±1}^k`:
    `(1/2) ∑_{i=1}^k (E_A[X_i])^2 ≤ divKL A`. -/
lemma sum_sq_mean_le_two_divKL {k : ℕ} (A : Finset (Fin k → Bool)) (hA : A.Nonempty) :
    (1 / 2 : ℝ) * ∑ i : Fin k, ((∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)) ^ 2 ≤ divKL A := by
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  -- Let p_i(b) = #{x ∈ A | x i = b} / |A|, and q(x) = ∏_i p_i(x i)
  let p (i : Fin k) (b : Bool) : ℝ :=
    ((A.filter fun x => x i = b).card : ℝ) / (A.card : ℝ)
  have hp_sum : ∀ i : Fin k, p i false + p i true = 1 := by
    intro i
    simp only [p, ← add_div, ← Nat.cast_add]
    have hpart : (A.filter fun x => x i = false).card + (A.filter fun x => x i = true).card = A.card := by
      have hdisj : Disjoint (A.filter fun x => x i = false) (A.filter fun x => x i = true) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases x i <;> simp
    rw [hpart, div_self hcard.ne']
  have hp_nn : ∀ i b, 0 ≤ p i b := fun _ _ => by positivity
  have hp_pos_of_mem : ∀ x ∈ A, ∀ i : Fin k, 0 < p i (x i) := by
    intro x hx i
    apply div_pos _ hcard
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  -- Product measure q(x) = ∏_i p_i(x i) sums to 1 over all x : Fin k → Bool
  have hq_sum : ∑ x : Fin k → Bool, ∏ i : Fin k, p i (x i) = 1 := by
    rw [← Fintype.prod_sum]
    apply Finset.prod_eq_one; intro i _
    rw [Fintype.sum_bool, add_comm]; exact hp_sum i
  -- D_KL(P || q) ≥ 0 via ln(q(x) * |A|) ≤ q(x) * |A| - 1 summed over x ∈ A!
  have hkl_prod : (∑ x ∈ A, ∑ i : Fin k, Real.log (p i (x i))) / (A.card : ℝ) ≤ -Real.log (A.card : ℝ) := by
    have hlog_le : ∀ x ∈ A,
        Real.log ((A.card : ℝ) * ∏ i : Fin k, p i (x i)) ≤ (A.card : ℝ) * (∏ i : Fin k, p i (x i)) - 1 := by
      intro x hx
      apply Real.log_le_sub_one_of_pos
      exact mul_pos hcard (Finset.prod_pos fun i _ => hp_pos_of_mem x hx i)
    have hsum_le : ∑ x ∈ A, Real.log ((A.card : ℝ) * ∏ i : Fin k, p i (x i)) ≤
        (A.card : ℝ) * (∑ x ∈ A, ∏ i : Fin k, p i (x i)) - (A.card : ℝ) := by
      calc ∑ x ∈ A, Real.log ((A.card : ℝ) * ∏ i : Fin k, p i (x i))
          ≤ ∑ x ∈ A, ((A.card : ℝ) * (∏ i : Fin k, p i (x i)) - 1) := Finset.sum_le_sum hlog_le
        _ = (A.card : ℝ) * (∑ x ∈ A, ∏ i : Fin k, p i (x i)) - (A.card : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub_le : ∑ x ∈ A, ∏ i : Fin k, p i (x i) ≤ 1 := by
      rw [← hq_sum]
      exact Finset.sum_le_univ_sum_of_nonneg fun x => Finset.prod_nonneg fun i _ => hp_nn i (x i)
    have hsum_nonpos : ∑ x ∈ A, Real.log ((A.card : ℝ) * ∏ i : Fin k, p i (x i)) ≤ 0 := by nlinarith
    have hexpand : ∑ x ∈ A, Real.log ((A.card : ℝ) * ∏ i : Fin k, p i (x i)) =
        (A.card : ℝ) * Real.log (A.card : ℝ) + ∑ x ∈ A, ∑ i : Fin k, Real.log (p i (x i)) := by
      have hterm : ∀ x ∈ A, Real.log ((A.card : ℝ) * ∏ i : Fin k, p i (x i)) =
          Real.log (A.card : ℝ) + ∑ i : Fin k, Real.log (p i (x i)) := by
        intro x hx
        rw [Real.log_mul hcard.ne' (Finset.prod_pos fun i _ => hp_pos_of_mem x hx i).ne',
            Real.log_prod fun i _ => (hp_pos_of_mem x hx i).ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hexpand] at hsum_nonpos
    rw [div_le_iff₀ hcard]
    linarith
  -- Express (1/|A|) ∑_{x ∈ A} ∑_i log(p i (x i)) = -∑_i binEntNat (p i false)
  have hent_eq : (∑ x ∈ A, ∑ i : Fin k, Real.log (p i (x i))) / (A.card : ℝ) =
      -∑ i : Fin k, binEntNat (p i false) := by
    rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hsplit : ∑ x ∈ A, Real.log (p i (x i)) =
        ((A.filter fun x => x i = false).card : ℝ) * Real.log (p i false) +
        ((A.filter fun x => x i = true).card : ℝ) * Real.log (p i true) := by
      have hpart : A = (A.filter fun x => x i = false) ∪ (A.filter fun x => x i = true) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases x i <;> simp
      have hdisj : Disjoint (A.filter fun x => x i = false) (A.filter fun x => x i = true) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj]
      congr 1
      · have hc : ∀ x ∈ A.filter (fun x => x i = false), Real.log (p i (x i)) = Real.log (p i false) :=
          fun x hx => by rw [(Finset.mem_filter.mp hx).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      · have hc : ∀ x ∈ A.filter (fun x => x i = true), Real.log (p i (x i)) = Real.log (p i true) :=
          fun x hx => by rw [(Finset.mem_filter.mp hx).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, add_div, mul_div_right_comm, mul_div_right_comm]
    have h1sub : 1 - p i false = p i true := by linarith [hp_sum i]
    unfold binEntNat; rw [h1sub]; simp only [p]; ring
  -- Now divKL A = k ln 2 - ln |A| ≥ ∑_i (ln 2 - binEntNat (p i false)) ≥ (1/2) ∑_i μ_i^2
  have hdiv_ge : ∑ i : Fin k, (Real.log 2 - binEntNat (p i false)) ≤ divKL A := by
    unfold divKL
    rw [Real.log_div (by positivity) hcard.ne', Real.log_pow, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [hent_eq ▸ hkl_prod]
  refine le_trans ?_ hdiv_ge
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  set μ : ℝ := (∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)
  have hμ_le : |μ| ≤ 1 := by
    rw [abs_div, abs_of_pos hcard, div_le_one hcard]
    calc |∑ x ∈ A, bitSign (x i)| ≤ ∑ x ∈ A, |bitSign (x i)| := Finset.abs_sum_le_sum_abs _ _
      _ = (A.card : ℝ) := by
        have h1 : ∀ x ∈ A, |bitSign (x i)| = 1 := fun x _ => by cases x i <;> simp [bitSign]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hp_eq : p i false = (1 + μ) / 2 := by
    have hsum_sign : ∑ x ∈ A, bitSign (x i) =
        ((A.filter fun x => x i = false).card : ℝ) - ((A.filter fun x => x i = true).card : ℝ) := by
      have hpart : A = (A.filter fun x => x i = false) ∪ (A.filter fun x => x i = true) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases x i <;> simp
      have hdisj : Disjoint (A.filter fun x => x i = false) (A.filter fun x => x i = true) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj]
      have h1 : ∑ x ∈ A.filter (fun x => x i = false), bitSign (x i) =
          ((A.filter fun x => x i = false).card : ℝ) := by
        have hc : ∀ x ∈ A.filter (fun x => x i = false), bitSign (x i) = 1 :=
          fun x hx => by rw [(Finset.mem_filter.mp hx).2, bitSign_false]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ x ∈ A.filter (fun x => x i = true), bitSign (x i) =
          -((A.filter fun x => x i = true).card : ℝ) := by
        have hc : ∀ x ∈ A.filter (fun x => x i = true), bitSign (x i) = -1 :=
          fun x hx => by rw [(Finset.mem_filter.mp hx).2, bitSign_true]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; ring
      rw [h1, h2]; ring
    have hμ_eq : μ = p i false - p i true := by
      simp only [μ, p, hsum_sign, sub_div]
    linarith [hp_sum i]
  rw [hp_eq]
  have := kl_binary_ge_half_sq hμ_le
  linarith

/-! #### Part 2: Elementary 2p-th moment bound for Rademacher sums of signed matchings -/

/-- Double factorial `(2p - 1)!!` defined recursively (`0 ↦ 1`, `p + 1 ↦ (2p + 1) * (2p - 1)!!`). -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | p + 1 => (2 * p + 1) * oddDoubleFact p

lemma oddDoubleFact_mul_two_pow_mul_fact (p : ℕ) :
    oddDoubleFact p * 2 ^ p * p.factorial = (2 * p).factorial := by
  induction p with
  | zero => simp [oddDoubleFact]
  | succ p ih =>
    simp only [oddDoubleFact, Nat.factorial_succ, pow_succ]
    have h2 : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
    rw [h2, Nat.factorial_succ, Nat.factorial_succ]
    calc (2 * p + 1) * oddDoubleFact p * (2 ^ p * 2) * ((p + 1) * p.factorial)
        = (2 * p + 1 + 1) * ((2 * p + 1) * (oddDoubleFact p * 2 ^ p * p.factorial)) := by ring
      _ = (2 * p + 1 + 1) * ((2 * p + 1) * (2 * p).factorial) := by rw [ih]

/-- Stirling upper bound on `(2p - 1)!!` via `Stirling.log_stirlingSeq'_antitone`:
    for all `p ≥ 1`, `((2p - 1)!! : ℝ) ≤ √2 * (2p / e)^p`. -/
lemma oddDoubleFact_le_stirling {p : ℕ} (hp : 1 ≤ p) :
    (oddDoubleFact p : ℝ) ≤ Real.sqrt 2 * (2 * (p : ℝ) / Real.exp 1) ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hseq_p_pos : 0 < Stirling.stirlingSeq p := by
    unfold Stirling.stirlingSeq; positivity
  have hseq_2p_pos : 0 < Stirling.stirlingSeq (2 * p) := by
    unfold Stirling.stirlingSeq; positivity
  have hanti : Stirling.stirlingSeq (2 * p) ≤ Stirling.stirlingSeq p := by
    have hlog := Stirling.log_stirlingSeq'_antitone (a := p - 1) (b := 2 * p - 1) (by omega)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp,
      Nat.sub_add_cancel (show 1 ≤ 2 * p by omega)] at hlog
    exact (Real.log_le_log_iff hseq_2p_pos hseq_p_pos).mp hlog
  have hratio : Stirling.stirlingSeq (2 * p) / Stirling.stirlingSeq p ≤ 1 :=
    (div_le_one hseq_p_pos).mpr hanti
  have hfact_eq : ((2 * p).factorial : ℝ) = (oddDoubleFact p : ℝ) * (2 : ℝ) ^ p * (p.factorial : ℝ) := by
    exact_mod_cast (oddDoubleFact_mul_two_pow_mul_fact p).symm
  have heq : (oddDoubleFact p : ℝ) =
      (Stirling.stirlingSeq (2 * p) / Stirling.stirlingSeq p) * Real.sqrt 2 *
      (2 * (p : ℝ) / Real.exp 1) ^ p := by
    unfold Stirling.stirlingSeq
    rw [hfact_eq]
    have h2p_cast : ((2 * p : ℕ) : ℝ) = 2 * (p : ℝ) := by push_cast; ring
    rw [h2p_cast]
    have hsqrt_2p : Real.sqrt (2 * (2 * (p : ℝ))) = Real.sqrt 2 * Real.sqrt (2 * (p : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hpow_2p : (2 * (p : ℝ) / Real.exp 1) ^ (2 * p) =
        (2 * (p : ℝ) / Real.exp 1) ^ p * (2 * (p : ℝ) / Real.exp 1) ^ p := by
      rw [mul_comm 2 p, pow_mul, sq]
    have hpow_p : (2 * (p : ℝ) / Real.exp 1) ^ p = (2 : ℝ) ^ p * ((p : ℝ) / Real.exp 1) ^ p := by
      rw [mul_div_assoc, mul_pow]
    rw [hsqrt_2p, hpow_2p, hpow_p]
    have hfp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hsq2p : Real.sqrt (2 * (p : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpe : ((p : ℝ) / Real.exp 1) ^ p ≠ 0 := by positivity
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := by positivity
    field_simp [hfp, hsq2p, hsq2, hpe, h2p_ne]
  rw [heq]
  have hnn : 0 ≤ Real.sqrt 2 * (2 * (p : ℝ) / Real.exp 1) ^ p := by positivity
  nlinarith

/-- Convexity bound `e^x ≤ √2 * (1 + x)` for all `x ∈ [0, 1]`. -/
lemma exp_le_sqrt_two_mul_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ Real.sqrt 2 * (1 + x) := by
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Real.exp :=
    convexOn_exp.subset (Set.subset_univ _) (convex_Icc 0 1)
  have hsec := hconv.2 (⟨le_refl 0, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨by norm_num, le_refl 1⟩ : (1 : ℝ) ∈ Set.Icc 0 1) (by linarith : 0 ≤ 1 - x) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hsec
  -- Need 1 - x + x * e ≤ √2 * (1 + x), which is convex combination of 1 ≤ √2 and e ≤ 2√2
  have he_le : Real.exp 1 ≤ 2 * Real.sqrt 2 := by
    have he := Real.exp_one_lt_d9
    have hsq2 : (1.414 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h1_le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  nlinarith

/-- Number of `2p`-tuples in `Fin K` where every element appears an even number of times
    is at most `(2p - 1)!! * K^p`. -/
lemma card_even_mult_tuples_le (K : ℕ) (p : ℕ) :
    (Finset.univ.filter fun f : Fin (2 * p) → Fin K =>
      ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card % 2 = 0).card ≤
    oddDoubleFact p * K ^ p := by
  induction p with
  | zero =>
    simp [oddDoubleFact]
  | succ p ih =>
    -- Every even-multiplicity tuple f : Fin (2p + 2) → Fin K has some r ∈ {1, ..., 2p+1} with f r = f 0!
    let Good := Finset.univ.filter fun f : Fin (2 * (p + 1)) → Fin K =>
      ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * (p + 1)) => f j = a).card % 2 = 0
    -- Union over (a : Fin K) and (r : Fin (2p + 1)) of {f ∈ Good | f 0 = a ∧ f r.succ = a}
    have hcover : Good ⊆ (Finset.univ : Finset (Fin K × Fin (2 * p + 1))).biUnion fun ar =>
        Good.filter fun f => f 0 = ar.1 ∧ f ar.2.succ = ar.1 := by
      intro f hf
      have hf_ev : ∀ a : Fin K, (Finset.univ.filter fun j => f j = a).card % 2 = 0 :=
        (Finset.mem_filter.mp hf).2
      have hcard_ge2 : 2 ≤ (Finset.univ.filter fun j => f j = f 0).card := by
        have hpos : 0 < (Finset.univ.filter fun j => f j = f 0).card :=
          Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hev := hf_ev (f 0)
        omega
      have hne_other : ((Finset.univ.filter fun j => f j = f 0).erase 0).Nonempty := by
        rw [← Finset.card_pos]
        have h0mem : (0 : Fin (2 * (p + 1))) ∈ Finset.univ.filter (fun j => f j = f 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [Finset.card_erase_of_mem h0mem]
        omega
      rcases hne_other with ⟨j, hj⟩
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hfj : f j = f 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
      let r : Fin (2 * p + 1) := ⟨j.val - 1, by omega⟩
      have hr_succ : r.succ = j := by ext; simp [r]; omega
      exact Finset.mem_biUnion.mpr ⟨(f 0, r), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hf, rfl, hr_succ ▸ hfj⟩⟩
    have hslice : ∀ ar : Fin K × Fin (2 * p + 1),
        (Good.filter fun f => f 0 = ar.1 ∧ f ar.2.succ = ar.1).card ≤
        (Finset.univ.filter fun g : Fin (2 * p) → Fin K =>
          ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => g j = a).card % 2 = 0).card := by
      rintro ⟨a0, r⟩
      -- Map f to g : Fin (2p) → Fin K by deleting positions 0 and r.succ
      let skip (j : Fin (2 * p)) : Fin (2 * (p + 1)) := (r.succAbove j).succ
      have hskip_inj : Function.Injective skip := fun j1 j2 h => r.succAbove_right_injective (Fin.succ_injective _ h)
      have hskip_ne0 : ∀ j, skip j ≠ 0 := fun j => Fin.succ_ne_zero _
      have hskip_ner : ∀ j, skip j ≠ r.succ := fun j h => r.succAbove_ne j (Fin.succ_injective _ h)
      apply Finset.card_le_card_of_injOn (fun f j => f (skip j))
      · intro f hf
        have hfG := (Finset.mem_filter.mp hf).1
        have hf0 := (Finset.mem_filter.mp hf).2.1
        have hfr := (Finset.mem_filter.mp hf).2.2
        have hf_ev := (Finset.mem_filter.mp hfG).2
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a
        -- Count of {j : Fin (2p) | f (skip j) = a} = count in Fin (2p+2) minus (2 if a = a0 else 0)
        have himg : (Finset.univ.filter fun j : Fin (2 * p) => f (skip j) = a).card =
            ((Finset.univ.filter fun j : Fin (2 * (p + 1)) => f j = a) \ ({0, r.succ} : Finset _)).card := by
          rw [← Finset.card_image_of_injective _ hskip_inj]
          congr 1; ext idx
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨j, hfj, rfl⟩; exact ⟨hfj, hskip_ne0 j, hskip_ner j⟩
          · rintro ⟨hfidx, hne0, hner⟩
            obtain ⟨idx', rfl⟩ := Fin.exists_succ_eq.mpr hne0
            have hne_r : idx' ≠ r := fun h => hner (congrArg Fin.succ h)
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne_r
            exact ⟨j, hfidx, rfl⟩
        rw [himg]
        by_cases ha : a = a0
        · subst ha
          have hsub : ({0, r.succ} : Finset _) ⊆ Finset.univ.filter (fun j : Fin (2 * (p + 1)) => f j = a) := by
            intro idx hidx; simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
            rcases hidx with rfl | rfl <;> simp [hf0, hfr]
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair (Fin.succ_ne_zero r).symm]
          have := hf_ev a; omega
        · have hdisj : Disjoint (Finset.univ.filter fun j : Fin (2 * (p + 1)) => f j = a) ({0, r.succ} : Finset _) := by
            rw [Finset.disjoint_right]; intro idx hidx hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            rcases hidx with rfl | rfl <;> exact ha (hmem.symm.trans (by first | exact hf0 | exact hfr))
          rw [Finset.sdiff_eq_self_of_disjoint hdisj]; exact hf_ev a
      · intro f1 hf1 f2 hf2 hfg
        have hf1' := (Finset.mem_filter.mp hf1).2
        have hf2' := (Finset.mem_filter.mp hf2).2
        funext idx
        by_cases h0 : idx = 0
        · rw [h0, hf1'.1, hf2'.1]
        · obtain ⟨idx', rfl⟩ := Fin.exists_succ_eq.mpr h0
          by_cases hr : idx' = r
          · rw [hr, hf1'.2, hf2'.2]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
            exact congrFun hfg j
    calc Good.card
        ≤ ((Finset.univ : Finset (Fin K × Fin (2 * p + 1))).biUnion fun ar =>
            Good.filter fun f => f 0 = ar.1 ∧ f ar.2.succ = ar.1).card := Finset.card_le_card hcover
      _ ≤ ∑ ar : Fin K × Fin (2 * p + 1), (Good.filter fun f => f 0 = ar.1 ∧ f ar.2.succ = ar.1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ar : Fin K × Fin (2 * p + 1), (oddDoubleFact p * K ^ p) :=
          Finset.sum_le_sum fun ar _ => (hslice ar).trans ih
      _ = oddDoubleFact (p + 1) * K ^ (p + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
              smul_eq_mul, oddDoubleFact, pow_succ]
          ring

/-- A matrix `M : Matrix (Fin N) (Fin N) ℝ` is a signed partial permutation matrix if every
    row has at most one nonzero entry, and every entry lies in `{-1, 0, 1}`. -/
def IsSignedPartialPerm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ u : Fin N, (∀ v : Fin N, M u v = 0) ∨
    ∃ v0 : Fin N, (M u v0 = 1 ∨ M u v0 = -1) ∧ ∀ v : Fin N, v ≠ v0 → M u v = 0

lemma isSignedPartialPerm_one {N : ℕ} : IsSignedPartialPerm (1 : Matrix (Fin N) (Fin N) ℝ) := by
  intro u; right; refine ⟨u, Or.inl (by simp), fun v hv => by simp [Matrix.one_apply_ne hv.symm]⟩

lemma isSignedPartialPerm_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsSignedPartialPerm A) (hB : IsSignedPartialPerm B) :
    IsSignedPartialPerm (A * B) := by
  intro u
  rcases hA u with hAz | ⟨v0, hv0s, hv0z⟩
  · left; intro w; simp only [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro v _; simp [hAz v]
  · rcases hB v0 with hBz | ⟨w0, hw0s, hw0z⟩
    · left; intro w; simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single v0]
      · simp [hBz w]
      · intro v _ hne; simp [hv0z v hne]
      · intro h; exact absurd (Finset.mem_univ v0) h
    · right; refine ⟨w0, ?_, ?_⟩
      · simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single v0]
        · rcases hv0s with h1 | h1 <;> rcases hw0s with h2 | h2 <;> simp [h1, h2]
        · intro v _ hne; simp [hv0z v hne]
        · intro h; exact absurd (Finset.mem_univ v0) h
      · intro w hne
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single v0]
        · simp [hw0z w hne]
        · intro v _ hne'; simp [hv0z v hne']
        · intro h; exact absurd (Finset.mem_univ v0) h

lemma trace_le_of_isSignedPartialPerm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsSignedPartialPerm M) : Matrix.trace M ≤ (N : ℝ) := by
  unfold Matrix.trace Matrix.diag
  calc ∑ u : Fin N, M u u
      ≤ ∑ _u : Fin N, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro u _
        rcases hM u with hz | ⟨v0, hv0s, hv0z⟩
        · rw [hz u]; norm_num
        · by_cases huv : u = v0
          · subst huv; rcases hv0s with h | h <;> linarith
          · rw [hv0z u huv]; norm_num
    _ = (N : ℝ) := by simp

def matProd {N K : ℕ} (M : Fin K → Matrix (Fin N) (Fin N) ℝ) :
    ∀ {m : ℕ}, (Fin m → Fin K) → Matrix (Fin N) (Fin N) ℝ
  | 0, _ => 1
  | _ + 1, f => matProd M (fun j => f j.castSucc) * M (f (Fin.last _))

/-- Rademacher spectral expectation bound for signed matching matrices (without Lieb concavity):
    if `M_1, ..., M_K` are real symmetric signed partial permutation matrices of size `N ≥ 2`
    (`K ≥ 1`), then `E_{b ∈ {±1}^K}[max_{x ∈ {±1}^N} (1/2) x^T (∑ b_i M_i) x] ≤ (N/2) √(2 K ln(2N))`. -/
theorem rademacher_matching_max_le {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (M : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (hsym : ∀ i : Fin K, (M i).IsHermitian)
    (hperm : ∀ i : Fin K, IsSignedPartialPerm (M i))
    (hdiag0 : ∀ i : Fin K, ∀ u : Fin N, M i u u = 0) :
    let V : (Fin K → Bool) → ℝ := fun b =>
      Finset.univ.sup' Finset.univ_nonempty fun x : Fin N → Bool =>
        (1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
          bitSign (x u) * M i u v * bitSign (x v)
    (∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K ≤ ((N : ℝ) / 2) * Real.sqrt (2 * (K : ℝ) * Real.log (2 * N)) := by
  intro V
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  -- Step 1: V b ≥ 0 for every b (since averaging x^T W(b) x over x ∈ {±1}^N gives tr(W(b)) = 0)
  have hV_nn : ∀ b : Fin K → Bool, 0 ≤ V b := by
    intro b
    have hsum0 : ∑ x : Fin N → Bool,
        ((1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
          bitSign (x u) * M i u v * bitSign (x v)) = 0 := by
      rw [← Finset.mul_sum]; apply mul_eq_zero_of_right
      rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro i _
      rw [← Finset.mul_sum]; apply mul_eq_zero_of_right
      rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro u _
      rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro v _
      by_cases huv : u = v
      · subst huv; simp [hdiag0 i u]
      · -- Flipping coordinate u negates bitSign (x u) * bitSign (x v)
        let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
          { toFun := fun x => Function.update x u (!x u)
            invFun := fun x => Function.update x u (!x u)
            left_inv := fun x => by
              ext w
              by_cases hw : w = u
              · subst hw; simp
              · simp [hw]
            right_inv := fun x => by
              ext w
              by_cases hw : w = u
              · subst hw; simp
              · simp [hw] }
        have hneg : ∑ x : Fin N → Bool, bitSign (x u) * M i u v * bitSign (x v) =
            -(∑ x : Fin N → Bool, bitSign (x u) * M i u v * bitSign (x v)) := by
          conv_lhs => rw [← Equiv.sum_comp e]
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro x _
          have hne : v ≠ u := Ne.symm huv
          simp only [e, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hne]
          cases x u <;> cases x v <;> simp [bitSign]
        linarith
    have hle : ∑ x : Fin N → Bool,
        ((1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
          bitSign (x u) * M i u v * bitSign (x v)) ≤ ∑ _x : Fin N → Bool, V b :=
      Finset.sum_le_sum fun x _ => Finset.le_sup' (f := fun x : Fin N → Bool =>
        (1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
          bitSign (x u) * M i u v * bitSign (x v)) (Finset.mem_univ x)
    rw [hsum0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  -- Step 2: Choose p = ⌊ln(2N)⌋ ≥ 1
  set L : ℝ := Real.log (2 * (N : ℝ))
  have hL_ge : 1 < L := by
    have h4 : (4 : ℝ) ≤ 2 * (N : ℝ) := by
      have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9]
    exact lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) h4)
  set p : ℕ := Nat.floor L
  have hp_ge1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have hlt : L < (p : ℝ) + 1 := Nat.lt_floor_add_one L; rw [h0] at hlt; simp at hlt; linarith)
  have hp_le : (p : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hL_lt : L < (p : ℝ) + 1 := Nat.lt_floor_add_one L
  -- Step 3: For every b, V(b)^(2p) ≤ (N/2)^(2p) * tr(W(b)^(2p))
  let W (b : Fin K → Bool) : Matrix (Fin N) (Fin N) ℝ := ∑ i : Fin K, bitSign (b i) • M i
  have hW_herm : ∀ b : Fin K → Bool, (W b).IsHermitian := by
    intro b; unfold W
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro i _
    have h1 := hsym i
    rw [Matrix.conjTranspose_smul, star_trivial, h1.eq]
  have hV_pow_le_trace : ∀ b : Fin K → Bool,
      (V b) ^ (2 * p) ≤ ((N : ℝ) / 2) ^ (2 * p) * Matrix.trace ((W b) ^ (2 * p)) := by
    intro b
    have hH := hW_herm b
    -- Use spectral theorem: W b = U * diagonal (eigenvalues) * U^*
    -- So x^T W(b) x = ∑ j, λ_j * (U^T x)_j^2, and tr(W(b)^(2p)) = ∑ j, λ_j^(2p)!
    let ev := hH.eigenvalues
    let U : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    have hspec : W b = U * Matrix.diagonal ev * Uᵀ := by
      have h := hH.spectral_theorem
      simpa [U, ev, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Unitary.conjStarAlgAut_apply] using h
    have hUU : Uᵀ * U = 1 := by
      have h : star U * U = 1 := hH.eigenvectorUnitary.2.1
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hUUt : U * Uᵀ = 1 := by
      have h : U * star U = 1 := hH.eigenvectorUnitary.2.2
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hW_pow : ∀ m : ℕ, (W b) ^ m = U * Matrix.diagonal (fun j => (ev j) ^ m) * Uᵀ := by
      intro m
      induction m with
      | zero => simp [hUUt]
      | succ m ih =>
        rw [pow_succ, ih, hspec]
        calc U * Matrix.diagonal (fun j => ev j ^ m) * Uᵀ * (U * Matrix.diagonal ev * Uᵀ)
            = U * Matrix.diagonal (fun j => ev j ^ m) * (Uᵀ * U) * Matrix.diagonal ev * Uᵀ := by
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun j => ev j ^ m) * Matrix.diagonal ev) * Uᵀ := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun j => ev j ^ (m + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hfun : (fun i => ev i ^ m * ev i) = (fun j => ev j ^ (m + 1)) := by
                ext j; rw [pow_succ]
              rw [hfun]
    have htr_eq : Matrix.trace ((W b) ^ (2 * p)) = ∑ j : Fin N, (ev j) ^ (2 * p) := by
      rw [hW_pow (2 * p), Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    -- Bound each x ∈ {±1}^N: |x^T W(b) x| ≤ N * (∑ j, ev j ^ (2p))^(1/(2p))
    -- Equivalently, (V b)^(2p) ≤ (N/2)^(2p) * ∑ j, ev j ^ (2p)
    have hquad_le : ∀ x : Fin N → Bool,
        ((1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
          bitSign (x u) * M i u v * bitSign (x v)) ^ (2 * p) ≤
        ((N : ℝ) / 2) ^ (2 * p) * ∑ j : Fin N, (ev j) ^ (2 * p) := by
      intro x
      let xv : Fin N → ℝ := fun u => bitSign (x u)
      let yv : Fin N → ℝ := Uᵀ.mulVec xv
      have hy_norm : ∑ j : Fin N, (yv j) ^ 2 = (N : ℝ) := by
        have hdot : dotProduct yv yv = dotProduct xv xv := by
          simp only [yv, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
            hUUt, Matrix.one_mulVec]
        simp only [dotProduct] at hdot
        have hsq : ∑ j : Fin N, (yv j) ^ 2 = ∑ j : Fin N, yv j * yv j := by simp [sq]
        rw [hsq, hdot]
        have h1 : ∀ u : Fin N, xv u * xv u = 1 := fun u => by
          simp only [xv]; cases x u <;> simp [bitSign]
        simp [h1]
      have hq_eq : (∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
            bitSign (x u) * M i u v * bitSign (x v)) =
          ∑ j : Fin N, ev j * (yv j) ^ 2 := by
        have h1 : (∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
              bitSign (x u) * M i u v * bitSign (x v)) =
            dotProduct xv ((W b).mulVec xv) := by
          have hrhs : dotProduct xv ((W b).mulVec xv) =
              ∑ u : Fin N, ∑ v : Fin N, ∑ i : Fin K, bitSign (x u) * (bitSign (b i) * M i u v) * bitSign (x v) := by
            simp only [dotProduct, Matrix.mulVec, W, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, xv]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
          rw [hrhs]
          have hlhs : (∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N, bitSign (x u) * M i u v * bitSign (x v)) =
              ∑ i : Fin K, ∑ u : Fin N, ∑ v : Fin N, bitSign (x u) * (bitSign (b i) * M i u v) * bitSign (x v) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
          rw [hlhs, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_comm]
        rw [h1, hspec]
        have hstep : dotProduct xv ((U * Matrix.diagonal ev * Uᵀ).mulVec xv) =
            dotProduct yv ((Matrix.diagonal ev).mulVec yv) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
        rw [hstep]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hq_eq]
      -- Now ((1/2) ∑ j, ev j * yv j ^ 2)^(2p) ≤ (N/2)^(2p) * ∑ j, ev j ^ (2p)
      -- By |ev j| ≤ M_ev := (∑ j, ev j^(2p))^(1/(2p)) or directly:
      -- |∑ j, ev j * yv j ^ 2| ≤ (∑ j, yv j ^ 2) * max_j |ev j| = N * max_j |ev j|!
      have hmax_ex : ∃ j0 : Fin N, ∀ j : Fin N, |ev j| ≤ |ev j0| := by
        have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
        obtain ⟨j0, _, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => |ev j|) hne
        exact ⟨j0, fun j => hj0 j (Finset.mem_univ j)⟩
      rcases hmax_ex with ⟨j0, hj0⟩
      have habs : |(1 / 2 : ℝ) * ∑ j : Fin N, ev j * (yv j) ^ 2| ≤ ((N : ℝ) / 2) * |ev j0| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        calc (1 / 2 : ℝ) * |∑ j : Fin N, ev j * (yv j) ^ 2|
            ≤ (1 / 2 : ℝ) * ∑ j : Fin N, |ev j * (yv j) ^ 2| := by
              gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (1 / 2 : ℝ) * ∑ j : Fin N, |ev j0| * (yv j) ^ 2 := by
              gcongr with j _
              rw [abs_mul, abs_of_nonneg (sq_nonneg (yv j))]
              exact mul_le_mul_of_nonneg_right (hj0 j) (sq_nonneg (yv j))
          _ = ((N : ℝ) / 2) * |ev j0| := by rw [← Finset.mul_sum, hy_norm]; ring
      have heven : ∀ r : ℝ, r ^ (2 * p) = |r| ^ (2 * p) := fun r => by
        rw [pow_mul, pow_mul, sq_abs]
      calc ((1 / 2 : ℝ) * ∑ j : Fin N, ev j * (yv j) ^ 2) ^ (2 * p)
          = |(1 / 2 : ℝ) * ∑ j : Fin N, ev j * (yv j) ^ 2| ^ (2 * p) := heven _
        _ ≤ (((N : ℝ) / 2) * |ev j0|) ^ (2 * p) :=
            pow_le_pow_left₀ (abs_nonneg _) habs (2 * p)
        _ = ((N : ℝ) / 2) ^ (2 * p) * (ev j0) ^ (2 * p) := by rw [mul_pow, ← heven]
        _ ≤ ((N : ℝ) / 2) ^ (2 * p) * ∑ j : Fin N, (ev j) ^ (2 * p) := by
            gcongr
            exact Finset.single_le_sum (f := fun j => (ev j) ^ (2 * p))
              (fun j _ => by rw [pow_mul]; positivity) (Finset.mem_univ j0)
    -- V b is the sup over Fin N → Bool, so V b = val(x0) for some x0
    obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun x : Fin N → Bool =>
        (1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
          bitSign (x u) * M i u v * bitSign (x v))
    rw [htr_eq]
    have hVeq : V b = (1 / 2 : ℝ) * ∑ i : Fin K, bitSign (b i) * ∑ u : Fin N, ∑ v : Fin N,
        bitSign (x0 u) * M i u v * bitSign (x0 v) := hx0
    rw [hVeq]
    exact hquad_le x0
  -- Step 4: E_unif[tr(W(b)^(2p))] ≤ N * (2p - 1)!! * K^p
  have hE_trace : (∑ b : Fin K → Bool, Matrix.trace ((W b) ^ (2 * p))) / (2 : ℝ) ^ K ≤
      (N : ℝ) * (oddDoubleFact p : ℝ) * (K : ℝ) ^ p := by
    have hprod_perm : ∀ (m : ℕ) (f : Fin m → Fin K), IsSignedPartialPerm (matProd M f) := by
      intro m
      induction m with
      | zero => intro _; exact isSignedPartialPerm_one
      | succ m ih => intro f; exact isSignedPartialPerm_mul (ih _) (hperm _)
    have hW_expand : ∀ (m : ℕ) (b : Fin K → Bool),
        (W b) ^ m = ∑ f : Fin m → Fin K, (∏ j : Fin m, bitSign (b (f j))) • matProd M f := by
      intro m b
      induction m with
      | zero => simp [matProd]
      | succ m ih =>
        rw [pow_succ, ih]
        simp only [W, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        let e : ((Fin m → Fin K) × Fin K) ≃ (Fin (m + 1) → Fin K) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun f => (fun j => f j.castSucc, f (Fin.last m))
            left_inv := fun ⟨g, a⟩ => by ext j <;> simp [Fin.snoc]
            right_inv := fun f => by ext j; refine Fin.lastCases ?_ ?_ j <;> simp [Fin.snoc] }
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun p : (Fin m → Fin K) × Fin K =>
          (bitSign (b p.2) * ∏ j : Fin m, bitSign (b (p.1 j))) • (matProd M p.1 * M p.2)),
          Fintype.sum_equiv e]
        rintro ⟨g, a⟩
        simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          matProd, mul_comm]
    have htr_expand : ∀ b : Fin K → Bool,
        Matrix.trace ((W b) ^ (2 * p)) =
        ∑ f : Fin (2 * p) → Fin K, (∏ j : Fin (2 * p), bitSign (b (f j))) * Matrix.trace (matProd M f) := by
      intro b
      rw [hW_expand (2 * p) b, Matrix.trace_sum]
      apply Finset.sum_congr rfl; intro f _; simp [Matrix.trace_smul, smul_eq_mul]
    simp_rw [htr_expand]
    rw [Finset.sum_comm, Finset.sum_div]
    -- For each f : Fin (2p) → Fin K, average of ∏ j, bitSign (b (f j)) is 1 if all mults even, else 0!
    have hrad : ∀ f : Fin (2 * p) → Fin K,
        (∑ b : Fin K → Bool, ∏ j : Fin (2 * p), bitSign (b (f j))) / (2 : ℝ) ^ K =
        if ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card % 2 = 0 then 1 else 0 := by
      intro f
      have hgroup : ∀ b : Fin K → Bool,
          ∏ j : Fin (2 * p), bitSign (b (f j)) =
          ∏ a : Fin K, (bitSign (b a)) ^ (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card := by
        intro b
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.prod_congr rfl; intro a _
        have hc : ∀ j ∈ Finset.univ.filter (fun j => f j = a), bitSign (b (f j)) = bitSign (b a) :=
          fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        rw [Finset.prod_congr rfl hc, Finset.prod_const]
      simp_rw [hgroup]
      rw [← Fintype.prod_sum (fun a x => (bitSign x) ^ (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card)]
      split_ifs with hev
      · have hprod2 : ∏ a : Fin K, ∑ x : Bool, (bitSign x) ^ (Finset.univ.filter fun j => f j = a).card =
            (2 : ℝ) ^ K := by
          have h1 : ∀ a : Fin K,
              ∑ x : Bool, (bitSign x) ^ (Finset.univ.filter fun j => f j = a).card = 2 := by
            intro a; rw [Fintype.sum_bool, bitSign_true, bitSign_false, one_pow]
            have he := hev a
            obtain ⟨q, hq⟩ : ∃ q, (Finset.univ.filter fun j => f j = a).card = 2 * q :=
              ⟨(Finset.univ.filter fun j => f j = a).card / 2, by omega⟩
            rw [hq, pow_mul]; norm_num
          rw [Finset.prod_congr rfl (fun a _ => h1 a), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod2, div_self (by positivity)]
      · push Not at hev
        rcases hev with ⟨a, hodd⟩
        have hzero : ∑ x : Bool, (bitSign x) ^ (Finset.univ.filter fun j => f j = a).card = 0 := by
          rw [Fintype.sum_bool, bitSign_true, bitSign_false, one_pow]
          obtain ⟨q, hq⟩ : ∃ q, (Finset.univ.filter fun j => f j = a).card = 2 * q + 1 :=
            ⟨(Finset.univ.filter fun j => f j = a).card / 2, by omega⟩
          rw [hq, pow_succ, pow_mul]; norm_num
        rw [Finset.prod_eq_zero (Finset.mem_univ a) hzero, zero_div]
    have hsum_f : ∑ f : Fin (2 * p) → Fin K,
        (∑ b : Fin K → Bool, (∏ j : Fin (2 * p), bitSign (b (f j))) * Matrix.trace (matProd M f)) / (2 : ℝ) ^ K =
        ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → Fin K =>
          ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card % 2 = 0),
          Matrix.trace (matProd M f) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro f _
      rw [← Finset.sum_mul, mul_div_right_comm, hrad f]
      split_ifs <;> simp
    rw [hsum_f]
    calc ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → Fin K =>
            ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card % 2 = 0),
            Matrix.trace (matProd M f)
        ≤ ∑ _f ∈ Finset.univ.filter (fun f : Fin (2 * p) → Fin K =>
            ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card % 2 = 0), (N : ℝ) :=
          Finset.sum_le_sum fun f _ => trace_le_of_isSignedPartialPerm (hprod_perm (2 * p) f)
      _ = ((Finset.univ.filter fun f : Fin (2 * p) → Fin K =>
            ∀ a : Fin K, (Finset.univ.filter fun j : Fin (2 * p) => f j = a).card % 2 = 0).card : ℝ) * (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((oddDoubleFact p * K ^ p : ℕ) : ℝ) * (N : ℝ) := by
          gcongr; exact_mod_cast card_even_mult_tuples_le K p
      _ = (N : ℝ) * (oddDoubleFact p : ℝ) * (K : ℝ) ^ p := by push_cast; ring
  -- Step 5: Jensen (E[V])^(2p) ≤ E[V^(2p)] ≤ (N/2)^(2p) * N * (2p-1)!! * K^p ≤ ((N/2) √(2 K L))^(2p)
  have hjensen : ((∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K) ^ (2 * p) ≤
      (∑ b : Fin K → Bool, (V b) ^ (2 * p)) / (2 : ℝ) ^ K := by
    have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => t ^ (2 * p)) := convexOn_pow (2 * p)
    have h := hconv.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin K → Bool => (1 : ℝ) / (2 : ℝ) ^ K) (p := V)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                div_self (by positivity : (2 : ℝ) ^ K ≠ 0)])
      (fun b _ => hV_nn b)
    simp only [smul_eq_mul, one_div] at h
    have h1 : ∑ b : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ * V b = (∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
    have h2 : ∑ b : Fin K → Bool, ((2 : ℝ) ^ K)⁻¹ * (V b) ^ (2 * p) =
        (∑ b : Fin K → Bool, (V b) ^ (2 * p)) / (2 : ℝ) ^ K := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
    rwa [h1, h2] at h
  have hEV_pow : (∑ b : Fin K → Bool, (V b) ^ (2 * p)) / (2 : ℝ) ^ K ≤
      ((N : ℝ) / 2) ^ (2 * p) * ((N : ℝ) * (oddDoubleFact p : ℝ) * (K : ℝ) ^ p) := by
    calc (∑ b : Fin K → Bool, (V b) ^ (2 * p)) / (2 : ℝ) ^ K
        ≤ (∑ b : Fin K → Bool, ((N : ℝ) / 2) ^ (2 * p) * Matrix.trace ((W b) ^ (2 * p))) / (2 : ℝ) ^ K := by
          gcongr with b _; exact hV_pow_le_trace b
      _ = ((N : ℝ) / 2) ^ (2 * p) * ((∑ b : Fin K → Bool, Matrix.trace ((W b) ^ (2 * p))) / (2 : ℝ) ^ K) := by
          rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ ((N : ℝ) / 2) ^ (2 * p) * ((N : ℝ) * (oddDoubleFact p : ℝ) * (K : ℝ) ^ p) := by
          gcongr
  -- Key numerical inequality: N * (2p - 1)!! ≤ (2 L)^p
  have hnum : (N : ℝ) * (oddDoubleFact p : ℝ) ≤ (2 * L) ^ p := by
    set x : ℝ := L - (p : ℝ)
    have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ 1 := by linarith
    have h2N : (2 : ℝ) * (N : ℝ) = Real.exp L := (Real.exp_log (by positivity)).symm
    have hN_eq : (N : ℝ) = Real.exp L / 2 := by linarith
    have hstirl := oddDoubleFact_le_stirling hp_ge1
    have hexp_split : Real.exp L = Real.exp p * Real.exp x := by
      have : L = (p : ℝ) + x := by simp [x]
      rw [this, Real.exp_add]
    have hexp_p : Real.exp p = (Real.exp 1) ^ p := by rw [← Real.exp_nat_mul, mul_one]
    have hbern : 1 + x ≤ (1 + x / (p : ℝ)) ^ p := by
      have h1 := one_add_mul_le_pow (a := x / (p : ℝ)) (by linarith [div_nonneg hx0 (Nat.cast_nonneg p)]) p
      have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm : (p : ℝ) * (x / (p : ℝ)) = x := mul_div_cancel₀ x hpne
      linarith
    have hkey : Real.exp x / Real.sqrt 2 ≤ (1 + x / (p : ℝ)) ^ p := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      calc Real.exp x ≤ Real.sqrt 2 * (1 + x) := exp_le_sqrt_two_mul_one_add hx0 hx1
        _ ≤ Real.sqrt 2 * (1 + x / (p : ℝ)) ^ p := by gcongr
        _ = (1 + x / (p : ℝ)) ^ p * Real.sqrt 2 := mul_comm _ _
    have h2L : (2 * L) ^ p = (2 * (p : ℝ)) ^ p * (1 + x / (p : ℝ)) ^ p := by
      rw [← mul_pow]
      congr 1
      have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [x]; field_simp [hpne]; ring
    calc (N : ℝ) * (oddDoubleFact p : ℝ)
        ≤ (Real.exp L / 2) * (Real.sqrt 2 * (2 * (p : ℝ) / Real.exp 1) ^ p) := by
          rw [hN_eq]; gcongr
      _ = (Real.exp x / Real.sqrt 2) * (2 * (p : ℝ)) ^ p := by
          rw [hexp_split, hexp_p, div_pow]
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hep_ne : (Real.exp 1) ^ p ≠ 0 := by positivity
          have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hep_ne, hsq2_ne]
          nlinarith
      _ ≤ (1 + x / (p : ℝ)) ^ p * (2 * (p : ℝ)) ^ p := by gcongr
      _ = (2 * L) ^ p := by rw [h2L, mul_comm]
  have hrhs_pow : (((N : ℝ) / 2) * Real.sqrt (2 * (K : ℝ) * L)) ^ (2 * p) =
      ((N : ℝ) / 2) ^ (2 * p) * ((2 * L) ^ p * (K : ℝ) ^ p) := by
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]
    congr 1; rw [← mul_pow]; congr 1; ring
  have hpow_le : ((∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K) ^ (2 * p) ≤
      (((N : ℝ) / 2) * Real.sqrt (2 * (K : ℝ) * L)) ^ (2 * p) := by
    calc ((∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K) ^ (2 * p)
        ≤ (∑ b : Fin K → Bool, (V b) ^ (2 * p)) / (2 : ℝ) ^ K := hjensen
      _ ≤ ((N : ℝ) / 2) ^ (2 * p) * ((N : ℝ) * (oddDoubleFact p : ℝ) * (K : ℝ) ^ p) := hEV_pow
      _ ≤ ((N : ℝ) / 2) ^ (2 * p) * ((2 * L) ^ p * (K : ℝ) ^ p) := by gcongr
      _ = (((N : ℝ) / 2) * Real.sqrt (2 * (K : ℝ) * L)) ^ (2 * p) := hrhs_pow.symm
  have hlhs_nn : 0 ≤ (∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K :=
    div_nonneg (Finset.sum_nonneg fun b _ => hV_nn b) (by positivity)
  have hrhs_nn : 0 ≤ ((N : ℝ) / 2) * Real.sqrt (2 * (K : ℝ) * L) := by positivity
  by_contra hgt
  push Not at hgt
  have hlt_pow : (((N : ℝ) / 2) * Real.sqrt (2 * (K : ℝ) * L)) ^ (2 * p) <
      ((∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K) ^ (2 * p) :=
    pow_lt_pow_left₀ hgt hrhs_nn (by omega)
  linarith

/-! #### Part 3: Finite-Sum Doob Martingale / McDiarmid Tail and Change-of-Measure Integral -/

/-- Elementary symmetric Hoeffding inequality: `(e^x + e^(-x)) / 2 ≤ e^(x^2 / 2)` for all `x ∈ ℝ`. -/
lemma cosh_le_exp_half_sq (x : ℝ) : (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  -- Use `Real.cosh_le_exp_half_sq` or prove directly via derivative on [0, ∞)!
  -- f(t) = e^(t^2/2) - (e^t + e^(-t))/2 has f(0) = 0, f'(t) = t e^(t^2/2) - sinh t
  -- Even simpler: prove g(t) = e^(-t^2/2) * cosh t ≤ 1!
  -- g(0) = 1, g'(t) = e^(-t^2/2) * (sinh t - t cosh t) ≤ 0 for t ≥ 0 (since tanh t ≤ t, i.e., sinh t ≤ t cosh t)!
  suffices hpos : ∀ t : ℝ, 0 ≤ t → (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) by
    rcases le_or_gt 0 x with hx | hx
    · exact hpos x hx
    · have h := hpos (-x) (by linarith)
      rw [neg_neg, neg_sq, add_comm] at h; exact h
  intro t ht
  -- First show sinh u ≤ u cosh u for u ≥ 0: h(u) = u cosh u - sinh u has h(0) = 0, h'(u) = u sinh u ≥ 0!
  have hsinh_le : ∀ u : ℝ, 0 ≤ u → Real.sinh u ≤ u * Real.cosh u := by
    intro u hu
    let h : ℝ → ℝ := fun r => r * Real.cosh r - Real.sinh r
    have hdh : ∀ r : ℝ, HasDerivAt h (r * Real.sinh r) r := by
      intro r
      have h1 := (hasDerivAt_id' r).mul (Real.hasDerivAt_cosh r)
      have h2 := h1.sub (Real.hasDerivAt_sinh r)
      convert h2 using 1; ring
    have hmono : MonotoneOn h (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro r _; exact (hdh r).continuousAt.continuousWithinAt
      · intro r _; exact (hdh r).differentiableAt.differentiableWithinAt
      · intro r hr; rw [interior_Ici] at hr; rw [(hdh r).deriv]
        exact mul_nonneg hr.le (Real.sinh_nonneg_iff.mpr hr.le)
    have h0 : h 0 = 0 := by simp [h]
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
    simp only [h, h0] at this; linarith
  -- Now g(r) = exp(-r^2/2) * cosh r is antitone on [0, ∞) with g(0) = 1
  let g : ℝ → ℝ := fun r => Real.exp (-(r ^ 2 / 2)) * Real.cosh r
  have hdg : ∀ r : ℝ, HasDerivAt g (Real.exp (-(r ^ 2 / 2)) * (Real.sinh r - r * Real.cosh r)) r := by
    intro r
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-r) r := by
      have := (((hasDerivAt_id' r).pow 2).div_const 2).neg
      convert this using 1; ring
    have h2 := (h1.exp).mul (Real.hasDerivAt_cosh r)
    convert h2 using 1; ring
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro r _; exact (hdg r).continuousAt.continuousWithinAt
    · intro r _; exact (hdg r).differentiableAt.differentiableWithinAt
    · intro r hr; rw [interior_Ici] at hr; rw [(hdg r).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hsinh_le r hr.le])
  have hg0 : g 0 = 1 := by simp [g]
  have hle1 : g t ≤ 1 := hg0 ▸ hanti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  have heq : (Real.exp t + Real.exp (-t)) / 2 = Real.cosh t := (Real.cosh_eq t).symm
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (t ^ 2 / 2)).le
  simp only [g] at hmul
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- Finite-sum McDiarmid MGF bound: if `V : (Fin K → Bool) → ℝ` has bounded differences
    `|V(b) - V(b')| ≤ 2 m` whenever `b, b'` differ in one coordinate (`m ≥ 0`), then for all `s ≥ 0`:
    `E_unif[exp(s (V(b) - μ_V))] ≤ exp(s^2 m^2 K / 2)`. -/
lemma mcdiarmid_mgf_le {K : ℕ} (V : (Fin K → Bool) → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hdiff : ∀ (b : Fin K → Bool) (i : Fin K), |V b - V (Function.update b i (!b i))| ≤ 2 * m)
    {s : ℝ} (hs : 0 ≤ s) :
    let μ := (∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K
    (∑ b : Fin K → Bool, Real.exp (s * (V b - μ))) / (2 : ℝ) ^ K ≤
      Real.exp (s ^ 2 * m ^ 2 * (K : ℝ) / 2) := by
  induction K with
  | zero =>
    intro μ
    have hμ : μ = V (fun i => i.elim0) := by
      simp only [μ, pow_zero, div_one]
      rw [Finset.sum_eq_single (fun i => i.elim0)]
      · intro b _ hne; exfalso; exact hne (by ext i; exact i.elim0)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, pow_zero, div_one]
    rw [Finset.sum_eq_single (fun i => i.elim0)]
    · rw [hμ, sub_self, mul_zero, Real.exp_zero]
    · intro b _ hne; exfalso; exact hne (by ext i; exact i.elim0)
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ K ih =>
    intro μ
    -- Split off coordinate 0: V0(b') = V(Fin.cons false b'), V1(b') = V(Fin.cons true b')
    let V0 : (Fin K → Bool) → ℝ := fun b' => V (Fin.cons false b')
    let V1 : (Fin K → Bool) → ℝ := fun b' => V (Fin.cons true b')
    let μ0 : ℝ := (∑ b' : Fin K → Bool, V0 b') / (2 : ℝ) ^ K
    let μ1 : ℝ := (∑ b' : Fin K → Bool, V1 b') / (2 : ℝ) ^ K
    -- Bijection Bool × (Fin K → Bool) ≃ (Fin (K + 1) → Bool)
    let e : (Bool × (Fin K → Bool)) ≃ (Fin (K + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun b => (b 0, fun i => b i.succ)
        left_inv := fun ⟨c, b'⟩ => by ext <;> simp
        right_inv := fun b => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hμ_eq : μ = (μ0 + μ1) / 2 := by
      simp only [μ, μ0, μ1]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
      simp only [e, Equiv.coe_fn_mk, V0, V1]; ring
    have hdiff0 : ∀ (b' : Fin K → Bool) (i : Fin K),
        |V0 b' - V0 (Function.update b' i (!b' i))| ≤ 2 * m := by
      intro b' i
      have h := hdiff (Fin.cons (α := fun _ => Bool) false b') i.succ
      have hupd : Function.update (Fin.cons (α := fun _ => Bool) false b') i.succ
            (!(Fin.cons (α := fun _ => Bool) false b' i.succ)) =
          Fin.cons (α := fun _ => Bool) false (Function.update b' i (!b' i)) := by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        · intro k; by_cases hk : k = i <;> simp [hk, Fin.succ_inj]
      simpa [V0, hupd] using h
    have hdiff1 : ∀ (b' : Fin K → Bool) (i : Fin K),
        |V1 b' - V1 (Function.update b' i (!b' i))| ≤ 2 * m := by
      intro b' i
      have h := hdiff (Fin.cons (α := fun _ => Bool) true b') i.succ
      have hupd : Function.update (Fin.cons (α := fun _ => Bool) true b') i.succ
            (!(Fin.cons (α := fun _ => Bool) true b' i.succ)) =
          Fin.cons (α := fun _ => Bool) true (Function.update b' i (!b' i)) := by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
        · intro k; by_cases hk : k = i <;> simp [hk, Fin.succ_inj]
      simpa [V1, hupd] using h
    have hΔ_le : |(μ0 - μ1) / 2| ≤ m := by
      have hsum_diff : |μ0 - μ1| ≤ 2 * m := by
        simp only [μ0, μ1, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
        calc |∑ b' : Fin K → Bool, (V0 b' - V1 b')|
            ≤ ∑ b' : Fin K → Bool, |V0 b' - V1 b'| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _b' : Fin K → Bool, (2 * m) := by
              apply Finset.sum_le_sum; intro b' _
              have h := hdiff (Fin.cons (α := fun _ => Bool) false b') 0
              have hupd : Function.update (Fin.cons (α := fun _ => Bool) false b') 0
                    (!(Fin.cons (α := fun _ => Bool) false b' 0)) =
                  Fin.cons (α := fun _ => Bool) true b' := by
                ext j; refine Fin.cases ?_ ?_ j <;> simp
              simpa [V0, V1, hupd] using h
          _ = 2 * m * (2 : ℝ) ^ K := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hih0 := ih V0 hdiff0
    have hih1 := ih V1 hdiff1
    set Δ := (μ0 - μ1) / 2
    have hsplit : (∑ b : Fin (K + 1) → Bool, Real.exp (s * (V b - μ))) / (2 : ℝ) ^ (K + 1) =
        (Real.exp (s * Δ) * ((∑ b' : Fin K → Bool, Real.exp (s * (V0 b' - μ0))) / (2 : ℝ) ^ K) +
         Real.exp (-(s * Δ)) * ((∑ b' : Fin K → Bool, Real.exp (s * (V1 b' - μ1))) / (2 : ℝ) ^ K)) / 2 := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
      simp only [e, Equiv.coe_fn_mk]
      have h0 : ∀ b' : Fin K → Bool, Real.exp (s * (V0 b' - μ)) = Real.exp (s * Δ) * Real.exp (s * (V0 b' - μ0)) := by
        intro b'; rw [← Real.exp_add]; congr 1; simp only [Δ, hμ_eq]; ring
      have h1 : ∀ b' : Fin K → Bool, Real.exp (s * (V1 b' - μ)) = Real.exp (-(s * Δ)) * Real.exp (s * (V1 b' - μ1)) := by
        intro b'; rw [← Real.exp_add]; congr 1; simp only [Δ, hμ_eq]; ring
      change (∑ b' : Fin K → Bool, Real.exp (s * (V1 b' - μ)) +
              ∑ b' : Fin K → Bool, Real.exp (s * (V0 b' - μ))) / ((2 : ℝ) ^ K * 2) = _
      simp_rw [h0, h1, ← Finset.mul_sum]; ring
    rw [hsplit]
    calc (Real.exp (s * Δ) * ((∑ b' : Fin K → Bool, Real.exp (s * (V0 b' - μ0))) / (2 : ℝ) ^ K) +
          Real.exp (-(s * Δ)) * ((∑ b' : Fin K → Bool, Real.exp (s * (V1 b' - μ1))) / (2 : ℝ) ^ K)) / 2
        ≤ (Real.exp (s * Δ) * Real.exp (s ^ 2 * m ^ 2 * (K : ℝ) / 2) +
           Real.exp (-(s * Δ)) * Real.exp (s ^ 2 * m ^ 2 * (K : ℝ) / 2)) / 2 := by gcongr
      _ = ((Real.exp (s * Δ) + Real.exp (-(s * Δ))) / 2) * Real.exp (s ^ 2 * m ^ 2 * (K : ℝ) / 2) := by ring
      _ ≤ Real.exp ((s * Δ) ^ 2 / 2) * Real.exp (s ^ 2 * m ^ 2 * (K : ℝ) / 2) := by
          gcongr; exact cosh_le_exp_half_sq (s * Δ)
      _ ≤ Real.exp ((s * m) ^ 2 / 2) * Real.exp (s ^ 2 * m ^ 2 * (K : ℝ) / 2) := by
          have hsq : Δ ^ 2 ≤ m ^ 2 := by nlinarith [sq_abs Δ, abs_nonneg Δ, hΔ_le, hm]
          have h1 : (s * Δ) ^ 2 ≤ (s * m) ^ 2 := by rw [mul_pow, mul_pow]; nlinarith [sq_nonneg s]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h1 (by norm_num))) (Real.exp_pos _).le
      _ = Real.exp (s ^ 2 * m ^ 2 * ((K + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Change-of-measure expectation shift from a sub-Gaussian tail:
    if `P_unif(V - μ_V > t) ≤ exp(-t^2 / (2 σ^2))` for all `t > 0` (`σ > 0`),
    and `A ⊆ Fin k → Bool` has `D = divKL A`, then
    `E_A[V] - μ_V ≤ σ * (√(2 D) + √(π / 2))`. -/
lemma expectation_shift_of_subgaussian {k : ℕ} (A : Finset (Fin k → Bool)) (hA : A.Nonempty)
    (W : (Fin k → Bool) → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (htail : ∀ t : ℝ, 0 < t →
      ((Finset.univ.filter fun x : Fin k → Bool => t < W x).card : ℝ) / (2 : ℝ) ^ k ≤
      Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) :
    (∑ x ∈ A, W x) / (A.card : ℝ) ≤ σ * (Real.sqrt (2 * divKL A) + Real.sqrt (Real.pi / 2)) := by
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  set D := divKL A
  have hD_nn : 0 ≤ D := by
    unfold D divKL
    apply Real.log_nonneg
    rw [one_le_div hcard]
    have hle : A.card ≤ 2 ^ k := by
      calc A.card ≤ Fintype.card (Fin k → Bool) := Finset.card_le_univ A
        _ = 2 ^ k := by simp
    exact_mod_cast hle
  have hexpD : Real.exp D = (2 : ℝ) ^ k / (A.card : ℝ) := by
    unfold D divKL; exact Real.exp_log (by positivity)
  -- For any t > 0, P_A(W x > t) ≤ min(1, e^D * exp(-t^2 / (2 σ^2)))
  have hPA_tail : ∀ t : ℝ, 0 < t →
      ((A.filter fun x => t < W x).card : ℝ) / (A.card : ℝ) ≤
      min 1 (Real.exp D * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) := by
    intro t ht
    refine le_min ?_ ?_
    · rw [div_le_one hcard]; exact_mod_cast Finset.card_filter_le A _
    · calc ((A.filter fun x => t < W x).card : ℝ) / (A.card : ℝ)
          ≤ ((Finset.univ.filter fun x => t < W x).card : ℝ) / (A.card : ℝ) := by
            apply div_le_div_of_nonneg_right _ hcard.le
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))
        _ = Real.exp D * (((Finset.univ.filter fun x => t < W x).card : ℝ) / (2 : ℝ) ^ k) := by
            rw [hexpD]; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0), hcard.ne']
        _ ≤ Real.exp D * Real.exp (-(t ^ 2 / (2 * σ ^ 2))) := by
            gcongr; exact htail t ht
  -- Layer-cake: W x ≤ max (W x) 0 = ∫_0^M 1_{t < W x} dt for M = max(1, sup_A W + 1)
  set M : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty (fun x : Fin k → Bool => max (W x) 0) + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hW_le_M : ∀ x : Fin k → Bool, max (W x) 0 ≤ M := fun x => by
    have h1 := Finset.le_sup' (f := fun x : Fin k → Bool => max (W x) 0) (Finset.mem_univ x)
    exact le_trans (by linarith) (le_max_right 1 _)
  have hint_ind : ∀ x : Fin k → Bool,
      IntervalIntegrable (fun t : ℝ => if t < W x then (1 : ℝ) else 0) MeasureTheory.volume 0 M := by
    intro x
    set c := max (W x) 0
    have hc0 : 0 ≤ c := le_max_right _ _
    have hcM : c ≤ M := hW_le_M x
    refine IntervalIntegrable.trans (b := c) ?_ ?_
    · refine IntervalIntegrable.congr_ae (f := fun _ => (1 : ℝ)) intervalIntegrable_const ?_
      have hae : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ c := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [MeasureTheory.ae_restrict_of_ae hae, MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t htc ht
      rw [Set.uIoc_of_le hc0] at ht
      have hltc : t < c := lt_of_le_of_ne ht.2 htc
      have hlt : t < W x := by
        by_cases hW : 0 < W x
        · simp only [c, max_eq_left hW.le] at hltc; exact hltc
        · push Not at hW; simp only [c, max_eq_right hW] at hltc; linarith [ht.1]
      simp [hlt]
    · refine IntervalIntegrable.congr_ae (f := fun _ => (0 : ℝ)) intervalIntegrable_const ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hcM] at ht
      have : W x ≤ c := le_max_left _ _
      simp [not_lt.mpr (le_trans this ht.1.le)]
  have hlayer : ∀ x : Fin k → Bool,
      max (W x) 0 = ∫ t in (0 : ℝ)..M, if t < W x then (1 : ℝ) else 0 := by
    intro x
    set c := max (W x) 0
    have hc0 : 0 ≤ c := le_max_right _ _
    have hcM : c ≤ M := hW_le_M x
    have hi1 : IntervalIntegrable (fun t : ℝ => if t < W x then (1 : ℝ) else 0) MeasureTheory.volume 0 c := by
      refine IntervalIntegrable.congr_ae (f := fun _ => (1 : ℝ)) intervalIntegrable_const ?_
      have hae : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ c := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [MeasureTheory.ae_restrict_of_ae hae, MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t htc ht
      rw [Set.uIoc_of_le hc0] at ht
      have hltc : t < c := lt_of_le_of_ne ht.2 htc
      have hlt : t < W x := by
        by_cases hW : 0 < W x
        · simp only [c, max_eq_left hW.le] at hltc; exact hltc
        · push Not at hW; simp only [c, max_eq_right hW] at hltc; linarith [ht.1]
      simp [hlt]
    have hi2 : IntervalIntegrable (fun t : ℝ => if t < W x then (1 : ℝ) else 0) MeasureTheory.volume c M := by
      refine IntervalIntegrable.congr_ae (f := fun _ => (0 : ℝ)) intervalIntegrable_const ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hcM] at ht
      have : W x ≤ c := le_max_left _ _
      simp [not_lt.mpr (le_trans this ht.1.le)]
    rw [(intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm]
    have h1 : ∫ t in (0 : ℝ)..c, (if t < W x then (1 : ℝ) else 0) = c := by
      have hcon : ∫ t in (0 : ℝ)..c, (if t < W x then (1 : ℝ) else 0) = ∫ _t in (0 : ℝ)..c, (1 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        have hae : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ c := by
          rw [MeasureTheory.ae_iff]; simp
        filter_upwards [hae] with t htc ht
        rw [Set.uIoc_of_le hc0] at ht
        have hltc : t < c := lt_of_le_of_ne ht.2 htc
        have hlt : t < W x := by
          by_cases hW : 0 < W x
          · simp only [c, max_eq_left hW.le] at hltc; exact hltc
          · push Not at hW; simp only [c, max_eq_right hW] at hltc; linarith [ht.1]
        simp [hlt]
      rw [hcon]; simp
    have h2 : ∫ t in c..M, (if t < W x then (1 : ℝ) else 0) = 0 := by
      have hcon : ∀ t ∈ Set.uIoc c M, (if t < W x then (1 : ℝ) else 0) = 0 := by
        intro t ht; rw [Set.uIoc_of_le hcM] at ht
        have : W x ≤ c := le_max_left _ _
        simp [not_lt.mpr (le_trans this ht.1.le)]
      rw [intervalIntegral.integral_congr_ae (by
        filter_upwards with t ht; exact hcon t ht)]
      simp
    rw [h1, h2, add_zero]
  set t0 : ℝ := σ * Real.sqrt (2 * D)
  have ht0_nn : 0 ≤ t0 := by positivity
  have hint_sum : ∀ S : Finset (Fin k → Bool),
      IntervalIntegrable (fun t : ℝ => ∑ x ∈ S, if t < W x then (1 : ℝ) else 0) MeasureTheory.volume 0 M := by
    intro S; induction S using Finset.induction_on with
    | empty => simp [intervalIntegrable_const]
    | @insert a s ha ih =>
      have heq : (fun t : ℝ => ∑ x ∈ insert a s, if t < W x then (1 : ℝ) else 0) =
          (fun t : ℝ => (if t < W a then (1 : ℝ) else 0) + ∑ x ∈ s, if t < W x then (1 : ℝ) else 0) := by
        ext t; exact Finset.sum_insert ha
      rw [heq]; exact (hint_ind a).add ih
  have hbound_int : (∑ x ∈ A, W x) / (A.card : ℝ) ≤
      ∫ t in (0 : ℝ)..M, min 1 (Real.exp D * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) := by
    -- Sum layer-cake over x ∈ A
    have hsum_int : ∀ (S : Finset (Fin k → Bool)),
        ∑ x ∈ S, ∫ t in (0 : ℝ)..M, (if t < W x then (1 : ℝ) else 0) =
        ∫ t in (0 : ℝ)..M, ∑ x ∈ S, (if t < W x then (1 : ℝ) else 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, ← intervalIntegral.integral_add (hint_ind a) (hint_sum s)]
        apply intervalIntegral.integral_congr; intro t _; dsimp only; rw [Finset.sum_insert ha]
    have hlhs_le : (∑ x ∈ A, W x) / (A.card : ℝ) ≤
        ∫ t in (0 : ℝ)..M, ((A.filter fun x => t < W x).card : ℝ) / (A.card : ℝ) := by
      have h1 : (∑ x ∈ A, W x) / (A.card : ℝ) ≤ (∑ x ∈ A, max (W x) 0) / (A.card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => le_max_left _ _) hcard.le
      have h2 : (∑ x ∈ A, max (W x) 0) / (A.card : ℝ) =
          ∫ t in (0 : ℝ)..M, ((A.filter fun x => t < W x).card : ℝ) / (A.card : ℝ) := by
        simp_rw [hlayer, hsum_int, ← intervalIntegral.integral_div]
        apply intervalIntegral.integral_congr; intro t _
        dsimp only; rw [Finset.sum_boole]
      linarith
    refine le_trans hlhs_le ?_
    apply intervalIntegral.integral_mono_on hM_pos.le
    · -- integrability of LHS
      have h1 : (fun t : ℝ => ((A.filter fun x => t < W x).card : ℝ) / (A.card : ℝ)) =
          (fun t : ℝ => (∑ x ∈ A, if t < W x then (1 : ℝ) else 0) / (A.card : ℝ)) := by
        ext t; rw [Finset.sum_boole]
      rw [h1]
      exact (hint_sum A).div_const _
    · -- integrability of RHS (continuous!)
      exact (continuous_const.min (continuous_const.mul
        (Real.continuous_exp.comp (((continuous_id.pow 2).div_const _).neg)))).intervalIntegrable 0 M
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have h1 : ((A.filter fun x => (0 : ℝ) < W x).card : ℝ) / (A.card : ℝ) ≤ 1 := by
          rw [div_le_one hcard]; exact_mod_cast Finset.card_filter_le A _
        have h2 : (1 : ℝ) ≤ Real.exp D * Real.exp (-(0 ^ 2 / (2 * σ ^ 2))) := by
          simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one]
          exact Real.one_le_exp hD_nn
        exact le_min h1 (h1.trans h2)
      · exact hPA_tail t (lt_of_le_of_ne ht.1 (Ne.symm ht0))
  -- Now bound ∫_0^M min(1, e^D exp(-t^2/(2σ^2))) dt ≤ t0 + σ √(π/2)
  refine le_trans hbound_int ?_
  have hcont_rhs : Continuous (fun t : ℝ => min 1 (Real.exp D * Real.exp (-(t ^ 2 / (2 * σ ^ 2))))) :=
    continuous_const.min (continuous_const.mul
      (Real.continuous_exp.comp (((continuous_id.pow 2).div_const _).neg)))
  by_cases hMt0 : M ≤ t0
  · calc ∫ t in (0 : ℝ)..M, min 1 (Real.exp D * Real.exp (-(t ^ 2 / (2 * σ ^ 2))))
        ≤ ∫ _t in (0 : ℝ)..M, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on hM_pos.le (hcont_rhs.intervalIntegrable 0 M)
            intervalIntegrable_const (fun t _ => min_le_left _ _)
      _ = M := by simp
      _ ≤ t0 + σ * Real.sqrt (Real.pi / 2) := by
          have : 0 ≤ σ * Real.sqrt (Real.pi / 2) := by positivity
          linarith
      _ = σ * (Real.sqrt (2 * D) + Real.sqrt (Real.pi / 2)) := by simp [t0]; ring
  · push Not at hMt0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_rhs.intervalIntegrable 0 t0) (hcont_rhs.intervalIntegrable t0 M)]
    have hpart1 : ∫ t in (0 : ℝ)..t0, min 1 (Real.exp D * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) ≤ t0 := by
      calc ∫ t in (0 : ℝ)..t0, min 1 (Real.exp D * Real.exp (-(t ^ 2 / (2 * σ ^ 2))))
          ≤ ∫ _t in (0 : ℝ)..t0, (1 : ℝ) := by
            apply intervalIntegral.integral_mono_on ht0_nn (hcont_rhs.intervalIntegrable 0 t0)
              intervalIntegrable_const (fun t _ => min_le_left _ _)
        _ = t0 := by simp
    -- On [t0, M], e^D exp(-t^2/(2σ^2)) = exp(-(t - t0)^2 / (2σ^2) - t0(t - t0)/σ^2) ≤ exp(-(t - t0)^2 / (2σ^2))
    have hpart2 : ∫ t in t0..M, min 1 (Real.exp D * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) ≤
        σ * Real.sqrt (Real.pi / 2) := by
      have hcont_g : Continuous (fun t : ℝ => Real.exp (-((t - t0) ^ 2 / (2 * σ ^ 2)))) :=
        Real.continuous_exp.comp ((((continuous_id.sub continuous_const).pow 2).div_const _).neg)
      calc ∫ t in t0..M, min 1 (Real.exp D * Real.exp (-(t ^ 2 / (2 * σ ^ 2))))
          ≤ ∫ t in t0..M, Real.exp (-((t - t0) ^ 2 / (2 * σ ^ 2))) := by
            apply intervalIntegral.integral_mono_on hMt0.le (hcont_rhs.intervalIntegrable t0 M)
              (hcont_g.intervalIntegrable t0 M)
            intro t ht
            refine (min_le_right _ _).trans ?_
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have ht0_sq : t0 ^ 2 = 2 * σ ^ 2 * D := by
              simp only [t0, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * D)]; ring
            have hdiff_nn : 0 ≤ t - t0 := by linarith [ht.1]
            have hkey : D - t ^ 2 / (2 * σ ^ 2) + (t - t0) ^ 2 / (2 * σ ^ 2) =
                -(t0 * (t - t0) / σ ^ 2) := by
              have h2σ : 2 * σ ^ 2 ≠ 0 := by positivity
              field_simp [h2σ, hσ.ne']
              nlinarith [ht0_sq]
            have hle0 : -(t0 * (t - t0) / σ ^ 2) ≤ 0 := by
              have : 0 ≤ t0 * (t - t0) / σ ^ 2 := by positivity
              linarith
            linarith
        _ = ∫ u in (0 : ℝ)..(M - t0), Real.exp (-(u ^ 2 / (2 * σ ^ 2))) := by
            simpa [sub_self] using intervalIntegral.integral_comp_sub_right
              (fun u : ℝ => Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) t0 (a := t0) (b := M)
        _ ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2 / (2 * σ ^ 2))) := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            apply MeasureTheory.setIntegral_mono_set
            · -- Integrable on Ioi 0
              have hg := integrable_exp_neg_mul_sq (b := 1 / (2 * σ ^ 2)) (by positivity)
              have hfun : (fun u : ℝ => Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
                  (fun u : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * u ^ 2)) := by
                ext u; congr 1; ring
              rw [hfun]; exact hg.integrableOn
            · exact Filter.Eventually.of_forall fun u => (Real.exp_pos _).le
            · exact Filter.Eventually.of_forall fun u hu => hu.1
        _ = σ * Real.sqrt (Real.pi / 2) := by
            have hfun : (fun u : ℝ => Real.exp (-(u ^ 2 / (2 * σ ^ 2)))) =
                (fun u : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * u ^ 2)) := by
              ext u; congr 1; ring
            rw [hfun, integral_gaussian_Ioi]
            have h1 : Real.pi / (1 / (2 * σ ^ 2)) = 2 * σ ^ 2 * Real.pi := by
              field_simp [hσ.ne']
            rw [h1, show 2 * σ ^ 2 * Real.pi = (2 * σ) ^ 2 * (Real.pi / 2) by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
            ring
    have htot : t0 + σ * Real.sqrt (Real.pi / 2) = σ * (Real.sqrt (2 * D) + Real.sqrt (Real.pi / 2)) := by
      simp [t0]; ring
    linarith

/-! #### Part 4: Main Lemma 3 (`lem_t2_cover`) -/

/-- **Lemma 3 (Classical Degree-2 Matching Overwrite Bound)**:
    Let `F : (Fin k → Bool) → (Fin n → Bool)` (`k, n ≥ 1`), let `A ⊆ Fin k → Bool` be nonempty
    with `D = divKL A`, and let `g, h0 ∈ (0, 1)`. Suppose that for every target `i : Fin k`
    with `|E_A[X_i]| ≤ h0`, there is no subset `S ⊆ Fin n` of size `|S| ≤ g n` such that
    `|E_A[X_i F_U]| ≤ h0` for all nonempty `U ⊆ S^c` with `|U| ≤ 2`. Then
    `k < 16 ln(4n) / (g^2 h0^2) + (10 D + 2 π) / h0^2`. -/
theorem lem_t2_cover {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (F : (Fin k → Bool) → (Fin n → Bool))
    (A : Finset (Fin k → Bool)) (hA : A.Nonempty)
    {g h0 : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hh0 : 0 < h0) (hh1 : h0 < 1)
    (hno_cover : ∀ i : Fin k,
      |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0 →
      ∀ S : Finset (Fin n), (S.card : ℝ) ≤ g * (n : ℝ) →
        ∃ U : Finset (Fin n), 1 ≤ U.card ∧ U.card ≤ 2 ∧ Disjoint U S ∧
          h0 < |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (F x j)) / (A.card : ℝ)|) :
    (k : ℝ) < 16 * Real.log (4 * (n : ℝ)) / (g ^ 2 * h0 ^ 2) +
              (10 * divKL A + 2 * Real.pi) / h0 ^ 2 := by
  classical
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog4n_pos : 0 < Real.log (4 * (n : ℝ)) := by
    apply Real.log_pos; have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  -- Step 1: Unbiased coordinates I = {i | |E_A[X_i]| ≤ h0}, K = |I|, k - K ≤ 2 D / h0^2
  let I : Finset (Fin k) := Finset.univ.filter fun i : Fin k =>
    |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0
  set K := I.card
  have hk_sub_K : ((k - K : ℕ) : ℝ) ≤ 2 * divKL A / h0 ^ 2 := by
    have hcomp : (Finset.univ \ I).card = k - K := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    have hkl := sum_sq_mean_le_two_divKL A hA
    have hsum_ge : ((Finset.univ \ I).card : ℝ) * h0 ^ 2 ≤
        ∑ i : Fin k, ((∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)) ^ 2 := by
      calc ((Finset.univ \ I).card : ℝ) * h0 ^ 2
          = ∑ _i ∈ Finset.univ \ I, h0 ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.univ \ I, ((∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum; intro i hi
            have hnot : i ∉ I := (Finset.mem_sdiff.mp hi).2
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            nlinarith [sq_abs ((∑ x ∈ A, bitSign (x i)) / (A.card : ℝ))]
        _ ≤ ∑ i : Fin k, ((∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    rw [hcomp] at hsum_ge
    rw [le_div_iff₀ (sq_pos_of_pos hh0)]
    linarith
  have hK_le_k : K ≤ k := (Finset.card_le_univ I).trans (by simp)
  by_cases hK0 : K = 0
  · -- If K = 0, then k - 0 ≤ 2 D / h0^2, and 16 ln(4n)/(g^2 h0^2) + (8 D + 2 π)/h0^2 > 0!
    rw [hK0, Nat.sub_zero] at hk_sub_K
    have hD_nn : 0 ≤ divKL A := by
      unfold divKL; apply Real.log_nonneg; rw [one_le_div hcard]
      have : A.card ≤ 2 ^ k := (Finset.card_le_univ A).trans (by simp)
      exact_mod_cast this
    have hpos1 : 0 < 16 * Real.log (4 * (n : ℝ)) / (g ^ 2 * h0 ^ 2) := by positivity
    have hpos2 : 0 < (8 * divKL A + 2 * Real.pi) / h0 ^ 2 := by
      apply div_pos _ (sq_pos_of_pos hh0); linarith [Real.pi_pos]
    have hsplit : (10 * divKL A + 2 * Real.pi) / h0 ^ 2 =
        2 * divKL A / h0 ^ 2 + (8 * divKL A + 2 * Real.pi) / h0 ^ 2 := by ring
    linarith
  · have hK_pos : 1 ≤ K := Nat.pos_of_ne_zero hK0
    -- Step 2: Maximal pairwise-disjoint collection of violating sets for each i ∈ I
    set m : ℕ := Nat.ceil (g * (n : ℝ) / 2)
    have hm_ge1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have hle : g * (n : ℝ) / 2 ≤ (m : ℝ) := Nat.le_ceil _
      have hpos : 0 < g * (n : ℝ) / 2 := by positivity
      rw [h0] at hle; simp at hle; linarith)
    have hm_le_n : m ≤ n := by
      apply Nat.ceil_le.mpr
      have : g * (n : ℝ) < (n : ℝ) := by nlinarith
      linarith
    have hm_ge_gn2 : g * (n : ℝ) / 2 ≤ (m : ℝ) := Nat.le_ceil _
    -- For each i ∈ I, construct a matching of m disjoint edges on Fin (2 * n)
    -- with signed correlation > h0!
    let extF (x : Fin k → Bool) (u : Fin (2 * n)) : Bool :=
      if hu : u.val < n then F x ⟨u.val, hu⟩ else false
    have hex_matching : ∀ i ∈ I, ∃ (edges : Fin m → Fin (2 * n) × Fin (2 * n)) (sgn : Fin m → Bool),
        (∀ e : Fin m, (edges e).1 ≠ (edges e).2) ∧
        (∀ e1 e2 : Fin m, e1 ≠ e2 →
          (edges e1).1 ≠ (edges e2).1 ∧ (edges e1).1 ≠ (edges e2).2 ∧
          (edges e1).2 ≠ (edges e2).1 ∧ (edges e1).2 ≠ (edges e2).2) ∧
        (∀ e : Fin m, h0 < bitSign (sgn e) *
          ((∑ x ∈ A, bitSign (x i) * bitSign (extF x (edges e).1) * bitSign (extF x (edges e).2)) /
            (A.card : ℝ))) := by
      intro i hi
      have hi_unb : |(∑ x ∈ A, bitSign (x i)) / (A.card : ℝ)| ≤ h0 := (Finset.mem_filter.mp hi).2
      -- Pick a maximal pairwise-disjoint family F_i of violating sets U ⊆ Fin n (1 ≤ |U| ≤ 2)
      let Viol : Finset (Finset (Fin n)) := Finset.univ.filter fun U : Finset (Fin n) =>
        1 ≤ U.card ∧ U.card ≤ 2 ∧
        h0 < |(∑ x ∈ A, bitSign (x i) * ∏ j ∈ U, bitSign (F x j)) / (A.card : ℝ)|
      let GoodFam : Finset (Finset (Finset (Fin n))) := Viol.powerset.filter fun ℱ =>
        (ℱ : Set (Finset (Fin n))).PairwiseDisjoint id
      have hGF_ne : GoodFam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
      obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ := Finset.exists_max_image GoodFam Finset.card hGF_ne
      have hℱ_sub : ℱ ⊆ Viol := Finset.mem_powerset.mp (Finset.mem_filter.mp hℱ_mem).1
      have hℱ_disj : (ℱ : Set (Finset (Fin n))).PairwiseDisjoint id := (Finset.mem_filter.mp hℱ_mem).2
      -- S = ⋃_{U ∈ ℱ} U hits every violating set, so |S| > g n, hence |ℱ| ≥ m!
      let S : Finset (Fin n) := ℱ.biUnion id
      have hS_gt : g * (n : ℝ) < (S.card : ℝ) := by
        by_contra hle; push Not at hle
        obtain ⟨U, hU1, hU2, hUdisj, hUviol⟩ := hno_cover i hi_unb S hle
        have hU_mem : U ∈ Viol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU1, hU2, hUviol⟩
        have hU_not : U ∉ ℱ := by
          intro hmem
          have hsub : U ⊆ S := Finset.subset_biUnion_of_mem id hmem
          have hne : U.Nonempty := Finset.card_pos.mp (by omega)
          rcases hne with ⟨j, hj⟩
          exact Finset.disjoint_left.mp hUdisj hj (hsub hj)
        have hℱ'_mem : insert U ℱ ∈ GoodFam := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset hU_mem hℱ_sub, ?_⟩
          intro A1 hA1 A2 hA2 hne
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hA1 hA2
          rcases hA1 with rfl | hA1 <;> rcases hA2 with rfl | hA2
          · exact absurd rfl hne
          · exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hA2) hUdisj
          · exact (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hA1) hUdisj).symm
          · exact hℱ_disj hA1 hA2 hne
        have hle_max := hℱ_max (insert U ℱ) hℱ'_mem
        rw [Finset.card_insert_of_notMem hU_not] at hle_max
        omega
      have hS_le : S.card ≤ 2 * ℱ.card := by
        calc S.card ≤ ∑ U ∈ ℱ, U.card := Finset.card_biUnion_le
          _ ≤ ∑ _U ∈ ℱ, 2 := Finset.sum_le_sum fun U hU => (Finset.mem_filter.mp (hℱ_sub hU)).2.2.1
          _ = 2 * ℱ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hℱ_ge_m : m ≤ ℱ.card := by
        apply Nat.ceil_le.mpr
        have : (S.card : ℝ) ≤ 2 * (ℱ.card : ℝ) := by exact_mod_cast hS_le
        linarith
      -- Pick m distinct sets from ℱ as an injection U_of : Fin m → Finset (Fin n)
      obtain ⟨ℱ', hℱ'_sub, hℱ'_card⟩ := Finset.exists_subset_card_eq hℱ_ge_m
      let eℱ : Fin m ≃ ℱ' := (Fintype.equivFinOfCardEq (by simpa using hℱ'_card)).symm
      -- Pad each U = (eℱ r).1 into a pair in Fin (2 * n) using dummy n + r.val if |U| = 1
      let pairOf (r : Fin m) : Fin (2 * n) × Fin (2 * n) :=
        let U := (eℱ r).1
        if h1 : U.card = 1 then
          let j := (Finset.card_eq_one.mp h1).choose
          (⟨j.val, by omega⟩, ⟨n + r.val, by omega⟩)
        else
          let h2 : U.card = 2 := by
            have hmem := hℱ_sub (hℱ'_sub (eℱ r).2)
            have h12 := (Finset.mem_filter.mp hmem).2
            have hlo := h12.1; have hhi := h12.2.1; dsimp only [U] at h1 ⊢; omega
          let j1 := (Finset.card_eq_two.mp h2).choose
          let j2 := (Finset.card_eq_two.mp h2).choose_spec.choose
          (⟨j1.val, by omega⟩, ⟨j2.val, by omega⟩)
      -- Verify pairOf gives m disjoint edges with correlation > h0
      let corrOf (r : Fin m) : ℝ :=
        (∑ x ∈ A, bitSign (x i) * bitSign (extF x (pairOf r).1) * bitSign (extF x (pairOf r).2)) / (A.card : ℝ)
      let sgnOf (r : Fin m) : Bool := decide (corrOf r < 0)
      -- Key facts about pairOf r
      have hpair_props : ∀ r : Fin m,
          (pairOf r).1 ≠ (pairOf r).2 ∧
          (∃ h1 : (pairOf r).1.val < n, (⟨(pairOf r).1.val, h1⟩ : Fin n) ∈ (eℱ r).1) ∧
          ((∃ h2 : (pairOf r).2.val < n, (⟨(pairOf r).2.val, h2⟩ : Fin n) ∈ (eℱ r).1) ∨
            (pairOf r).2.val = n + r.val) ∧
          h0 < |corrOf r| := by
        intro r
        have hmem := hℱ_sub (hℱ'_sub (eℱ r).2)
        have hV := (Finset.mem_filter.mp hmem).2
        by_cases h1 : (eℱ r).1.card = 1
        · set j := (Finset.card_eq_one.mp h1).choose
          have hj_eq : (eℱ r).1 = {j} := (Finset.card_eq_one.mp h1).choose_spec
          have hpeq : pairOf r = (⟨j.val, by omega⟩, ⟨n + r.val, by omega⟩) := by
            simp only [pairOf, dif_pos h1]; rfl
          rw [hpeq]
          refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            ⟨j.isLt, by change j ∈ (eℱ r).1; rw [hj_eq]; simp⟩, Or.inr rfl, ?_⟩
          have hceq : corrOf r = (∑ x ∈ A, bitSign (x i) * ∏ t ∈ (eℱ r).1, bitSign (F x t)) / (A.card : ℝ) := by
            simp only [corrOf, hpeq, hj_eq, Finset.prod_singleton]
            congr 1; apply Finset.sum_congr rfl; intro x _
            simp only [extF, j.isLt, ↓reduceDIte, show ¬ (n + r.val < n) by omega, bitSign_false, mul_one, Fin.eta]
          rw [hceq]; exact hV.2.2
        · have h2 : (eℱ r).1.card = 2 := by have := hV.1; have := hV.2.1; omega
          set j1 := (Finset.card_eq_two.mp h2).choose
          set j2 := (Finset.card_eq_two.mp h2).choose_spec.choose
          have hj_ne : j1 ≠ j2 := (Finset.card_eq_two.mp h2).choose_spec.choose_spec.1
          have hj_eq : (eℱ r).1 = {j1, j2} := (Finset.card_eq_two.mp h2).choose_spec.choose_spec.2
          have hpeq : pairOf r = (⟨j1.val, by omega⟩, ⟨j2.val, by omega⟩) := by
            simp only [pairOf, dif_neg h1]; rfl
          rw [hpeq]
          refine ⟨by intro h; apply hj_ne; exact Fin.ext (by simpa using congrArg Fin.val h),
            ⟨j1.isLt, by change j1 ∈ (eℱ r).1; rw [hj_eq]; simp⟩,
            Or.inl ⟨j2.isLt, by change j2 ∈ (eℱ r).1; rw [hj_eq]; simp⟩, ?_⟩
          have hceq : corrOf r = (∑ x ∈ A, bitSign (x i) * ∏ t ∈ (eℱ r).1, bitSign (F x t)) / (A.card : ℝ) := by
            simp only [corrOf, hpeq, hj_eq, Finset.prod_pair hj_ne]
            congr 1; apply Finset.sum_congr rfl; intro x _
            simp only [extF, j1.isLt, j2.isLt, ↓reduceDIte, Fin.eta]; ring
          rw [hceq]; exact hV.2.2
      refine ⟨pairOf, sgnOf, fun r => (hpair_props r).1, ?_, ?_⟩
      · intro r1 r2 hne
        have hp1 := hpair_props r1
        have hp2 := hpair_props r2
        rcases hp1.2.1 with ⟨h11lt, h11mem⟩
        rcases hp2.2.1 with ⟨h21lt, h21mem⟩
        have hdisj : Disjoint (eℱ r1).1 (eℱ r2).1 :=
          hℱ_disj (hℱ'_sub (eℱ r1).2) (hℱ'_sub (eℱ r2).2) (fun h => hne (eℱ.injective (Subtype.ext h)))
        have hne_of_mem : ∀ (a b : Fin (2 * n)) (ha : a.val < n) (hb : b.val < n),
            (⟨a.val, ha⟩ : Fin n) ∈ (eℱ r1).1 → (⟨b.val, hb⟩ : Fin n) ∈ (eℱ r2).1 → a ≠ b := by
          intro a b ha hb hma hmb heq
          have hfeq : (⟨a.val, ha⟩ : Fin n) = ⟨b.val, hb⟩ := Fin.ext (by simpa using congrArg Fin.val heq)
          exact Finset.disjoint_left.mp hdisj hma (hfeq ▸ hmb)
        refine ⟨hne_of_mem _ _ h11lt h21lt h11mem h21mem, ?_, ?_, ?_⟩
        · rcases hp2.2.2.1 with ⟨h2lt, h2mem⟩ | h2dum
          · exact hne_of_mem _ _ h11lt h2lt h11mem h2mem
          · intro h; have := congrArg Fin.val h; omega
        · rcases hp1.2.2.1 with ⟨h1lt, h1mem⟩ | h1dum
          · exact hne_of_mem _ _ h1lt h21lt h1mem h21mem
          · intro h; have := congrArg Fin.val h; omega
        · rcases hp1.2.2.1 with ⟨h1lt, h1mem⟩ | h1dum <;> rcases hp2.2.2.1 with ⟨h2lt, h2mem⟩ | h2dum
          · exact hne_of_mem _ _ h1lt h2lt h1mem h2mem
          · intro h; have := congrArg Fin.val h; omega
          · intro h; have := congrArg Fin.val h; omega
          · intro h; apply hne; ext; have := congrArg Fin.val h; omega
      · intro r
        have hlt := (hpair_props r).2.2.2
        simp only [sgnOf]
        by_cases hneg : corrOf r < 0
        · simp only [decide_eq_true_eq.mpr hneg, bitSign_true]
          rw [abs_of_neg hneg] at hlt; linarith
        · simp only [decide_eq_false hneg, bitSign_false]
          rw [abs_of_nonneg (not_lt.mp hneg)] at hlt; linarith
    -- Reindex I by Fin K
    let eI : Fin K ≃ I := (Fintype.equivFinOfCardEq (by simp [K])).symm
    choose edges sgn hedges_ne hedges_disj hedges_corr using fun r : Fin K => hex_matching (eI r).1 (eI r).2
    -- Build signed adjacency matrices M_r on Fin (2 * n)
    let M (r : Fin K) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun u v =>
      ∑ e : Fin m, if (edges r e).1 = u ∧ (edges r e).2 = v ∨ (edges r e).1 = v ∧ (edges r e).2 = u
        then bitSign (sgn r e) else 0
    have hM_sym : ∀ r : Fin K, (M r).IsHermitian := by
      intro r; rw [Matrix.IsHermitian]; ext u v
      change (M r)ᴴ u v = M r u v
      simp only [Matrix.conjTranspose_apply, star_trivial]
      dsimp only [M]
      apply Finset.sum_congr rfl; intro e _
      by_cases h1 : (edges r e).1 = v ∧ (edges r e).2 = u <;>
        by_cases h2 : (edges r e).1 = u ∧ (edges r e).2 = v <;> simp [h1, h2]
    have hM_diag0 : ∀ r : Fin K, ∀ u : Fin (2 * n), M r u u = 0 := by
      intro r u; simp only [M]
      apply Finset.sum_eq_zero; intro e _
      have hne := hedges_ne r e
      rw [if_neg (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hne (h1.trans h2.symm))]
    have hM_perm : ∀ r : Fin K, IsSignedPartialPerm (M r) := by
      intro r u
      by_cases hex : ∃ e : Fin m, (edges r e).1 = u ∨ (edges r e).2 = u
      · rcases hex with ⟨e0, he0⟩
        -- Uniqueness of e0 by hedges_disj
        have huniq : ∀ e : Fin m, e ≠ e0 → (edges r e).1 ≠ u ∧ (edges r e).2 ≠ u := by
          intro e hne
          have hd := hedges_disj r e e0 hne
          rcases he0 with rfl | rfl
          · exact ⟨hd.1, hd.2.2.1⟩
          · exact ⟨hd.2.1, hd.2.2.2⟩
        let v0 : Fin (2 * n) := if (edges r e0).1 = u then (edges r e0).2 else (edges r e0).1
        right; refine ⟨v0, ?_, ?_⟩
        · simp only [M]
          rw [Finset.sum_eq_single e0]
          · have hcond : (edges r e0).1 = u ∧ (edges r e0).2 = v0 ∨ (edges r e0).1 = v0 ∧ (edges r e0).2 = u := by
              rcases he0 with h1 | h2
              · left; exact ⟨h1, by simp [v0, h1]⟩
              · right; have hne : (edges r e0).1 ≠ u := fun h => hedges_ne r e0 (h.trans h2.symm)
                exact ⟨by simp [v0, hne], h2⟩
            rw [if_pos hcond]; cases sgn r e0 <;> simp [bitSign]
          · intro e _ hne
            have hu := huniq e hne
            rw [if_neg]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hu.1 h1; exact hu.2 h2]
          · intro h; exact absurd (Finset.mem_univ e0) h
        · intro v hne_v
          simp only [M]
          apply Finset.sum_eq_zero; intro e _
          by_cases he : e = e0
          · subst he
            rw [if_neg]
            rcases he0 with h1 | h2
            · rintro (⟨_, hv⟩ | ⟨hv, h2'⟩)
              · exact hne_v (hv.symm.trans (by simp [v0, h1]))
              · exact hedges_ne r e (h1.trans h2'.symm)
            · have hne1 : (edges r e).1 ≠ u := fun h => hedges_ne r e (h.trans h2.symm)
              rintro (⟨h1', _⟩ | ⟨hv, _⟩)
              · exact hne1 h1'
              · exact hne_v (hv.symm.trans (by simp [v0, hne1]))
          · have hu := huniq e he
            rw [if_neg]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact hu.1 h1; exact hu.2 h2]
      · left; intro v; simp only [M]
        apply Finset.sum_eq_zero; intro e _
        push Not at hex
        rw [if_neg]; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact (hex e).1 h1; exact (hex e).2 h2]
    -- Quadratic form of M r equals 2 * ∑ e, sgn(r,e) x_{u_e} x_{v_e}
    have hM_quad : ∀ (r : Fin K) (x : Fin (2 * n) → Bool),
        ∑ u : Fin (2 * n), ∑ v : Fin (2 * n), bitSign (x u) * M r u v * bitSign (x v) =
        2 * ∑ e : Fin m, bitSign (sgn r e) * bitSign (x (edges r e).1) * bitSign (x (edges r e).2) := by
      intro r x
      simp only [M, Finset.mul_sum, Finset.sum_mul]
      have hcomm : ∑ e : Fin m, ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
          bitSign (x u) * (if (edges r e).1 = u ∧ (edges r e).2 = v ∨ (edges r e).1 = v ∧ (edges r e).2 = u
            then bitSign (sgn r e) else 0) * bitSign (x v) =
          ∑ e : Fin m, 2 * (bitSign (sgn r e) * bitSign (x (edges r e).1) * bitSign (x (edges r e).2)) := by
        apply Finset.sum_congr rfl; intro e _
        set u1 := (edges r e).1
        set u2 := (edges r e).2
        have hne : u1 ≠ u2 := hedges_ne r e
        rw [← Fintype.sum_prod_type']
        rw [← Finset.sum_subset (Finset.subset_univ ({(u1, u2), (u2, u1)} : Finset _))]
        · rw [Finset.sum_pair (by intro h; exact hne (Prod.mk.inj h).1)]
          simp only [true_and, true_or, or_true, ↓reduceIte]; ring
        · intro ⟨u, v⟩ _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
          rw [if_neg]; · ring
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hnot.1 ⟨h1.symm, h2.symm⟩
            · exact hnot.2 ⟨h2.symm, h1.symm⟩
      -- Match the order of sums
      symm
      rw [← hcomm, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_comm]
    -- Define V(b) for b : Fin K → Bool
    let V : (Fin K → Bool) → ℝ := fun b =>
      Finset.univ.sup' Finset.univ_nonempty fun x : Fin (2 * n) → Bool =>
        (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (b r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
          bitSign (x u) * M r u v * bitSign (x v)
    set μV : ℝ := (∑ b : Fin K → Bool, V b) / (2 : ℝ) ^ K
    -- Lower bound: E_A[V(X_I)] > h0 * m * K
    let projI (x : Fin k → Bool) : Fin K → Bool := fun r => x (eI r).1
    have hV_lo : h0 * (m : ℝ) * (K : ℝ) < (∑ x ∈ A, V (projI x)) / (A.card : ℝ) := by
      have hpt : ∀ x ∈ A,
          ∑ r : Fin K, ∑ e : Fin m,
            bitSign (sgn r e) * bitSign (x (eI r).1) * bitSign (extF x (edges r e).1) * bitSign (extF x (edges r e).2) ≤
          V (projI x) := by
        intro x _
        have hsup := Finset.le_sup' (f := fun y : Fin (2 * n) → Bool =>
          (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (projI x r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
            bitSign (y u) * M r u v * bitSign (y v)) (Finset.mem_univ (extF x))
        refine le_trans ?_ hsup
        simp_rw [hM_quad, projI]
        have hrew : (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (x (eI r).1) *
            (2 * ∑ e : Fin m, bitSign (sgn r e) * bitSign (extF x (edges r e).1) * bitSign (extF x (edges r e).2)) =
            ∑ r : Fin K, ∑ e : Fin m,
              bitSign (sgn r e) * bitSign (x (eI r).1) * bitSign (extF x (edges r e).1) * bitSign (extF x (edges r e).2) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e _; ring
        rw [hrew]
      calc h0 * (m : ℝ) * (K : ℝ)
          = ∑ _r : Fin K, ∑ _e : Fin m, h0 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ < ∑ r : Fin K, ∑ e : Fin m, bitSign (sgn r e) *
            ((∑ x ∈ A, bitSign (x (eI r).1) * bitSign (extF x (edges r e).1) * bitSign (extF x (edges r e).2)) /
              (A.card : ℝ)) := by
            have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨⟨0, hK_pos⟩⟩
            have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_ge1⟩⟩
            apply Finset.sum_lt_sum_of_nonempty hK_ne; intro r _
            apply Finset.sum_lt_sum_of_nonempty hm_ne; intro e _
            exact hedges_corr r e
        _ = (∑ x ∈ A, ∑ r : Fin K, ∑ e : Fin m,
              bitSign (sgn r e) * bitSign (x (eI r).1) * bitSign (extF x (edges r e).1) * bitSign (extF x (edges r e).2)) /
            (A.card : ℝ) := by
            symm
            simp_rw [Finset.sum_div]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro e _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _; ring
        _ ≤ (∑ x ∈ A, V (projI x)) / (A.card : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) hcard.le
    -- Upper bound 1: μV ≤ n √(2 K ln(4n))
    have hμV_le : μV ≤ (n : ℝ) * Real.sqrt (2 * (K : ℝ) * Real.log (4 * (n : ℝ))) := by
      have h := rademacher_matching_max_le (N := 2 * n) (K := K) (by omega) hK_pos M hM_sym hM_perm hM_diag0
      have h2n : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
      have h4n : 2 * ((2 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
      rw [h2n, h4n] at h
      exact h
    -- Upper bound 2: E_A[V(X_I)] - μV ≤ m √K (√(2 D) + √(π/2))
    have hV_diff : ∀ (b : Fin K → Bool) (r0 : Fin K),
        |V b - V (Function.update b r0 (!b r0))| ≤ 2 * (m : ℝ) := by
      intro b r0
      have h1 : ∀ (b1 b2 : Fin K → Bool), (∀ r ≠ r0, b1 r = b2 r) → V b1 - V b2 ≤ 2 * (m : ℝ) := by
        intro b1 b2 hagree
        obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun x : Fin (2 * n) → Bool =>
            (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (b1 r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
              bitSign (x u) * M r u v * bitSign (x v))
        have hle2 := Finset.le_sup' (f := fun x : Fin (2 * n) → Bool =>
          (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (b2 r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
            bitSign (x u) * M r u v * bitSign (x v)) (Finset.mem_univ x0)
        have hdiff_x : (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (b1 r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
              bitSign (x0 u) * M r u v * bitSign (x0 v) -
            (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (b2 r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
              bitSign (x0 u) * M r u v * bitSign (x0 v) =
            (bitSign (b1 r0) - bitSign (b2 r0)) *
            ∑ e : Fin m, bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single r0]
          · rw [hM_quad r0 x0]; ring
          · intro r _ hne; rw [hagree r hne, sub_self]
          · intro h; exact absurd (Finset.mem_univ r0) h
        have habs_s : |bitSign (b1 r0) - bitSign (b2 r0)| ≤ 2 := by
          cases b1 r0 <;> cases b2 r0 <;> simp [bitSign] <;> norm_num
        have habs_e : |∑ e : Fin m, bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2)| ≤
            (m : ℝ) := by
          calc |∑ e : Fin m, bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2)|
              ≤ ∑ e : Fin m, |bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = (m : ℝ) := by
              have h1 : ∀ e : Fin m,
                  |bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2)| = 1 :=
                fun e => by cases sgn r0 e <;> cases x0 (edges r0 e).1 <;> cases x0 (edges r0 e).2 <;>
                  simp [bitSign]
              rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hle_prod : (bitSign (b1 r0) - bitSign (b2 r0)) *
            ∑ e : Fin m, bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2) ≤
            2 * (m : ℝ) := by
          calc _ ≤ |(bitSign (b1 r0) - bitSign (b2 r0)) *
                ∑ e : Fin m, bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2)| :=
                le_abs_self _
            _ = |bitSign (b1 r0) - bitSign (b2 r0)| *
                |∑ e : Fin m, bitSign (sgn r0 e) * bitSign (x0 (edges r0 e).1) * bitSign (x0 (edges r0 e).2)| :=
                abs_mul _ _
            _ ≤ 2 * (m : ℝ) := mul_le_mul habs_s habs_e (abs_nonneg _) (by norm_num)
        have hV1 : V b1 = (1 / 2 : ℝ) * ∑ r : Fin K, bitSign (b1 r) * ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
            bitSign (x0 u) * M r u v * bitSign (x0 v) := hx0
        linarith
      rw [abs_le]
      constructor
      · have := h1 (Function.update b r0 (!b r0)) b (fun r hne => Function.update_of_ne hne _ _)
        linarith
      · exact h1 b (Function.update b r0 (!b r0)) (fun r hne => (Function.update_of_ne hne _ _).symm)
    -- Apply expectation_shift_of_subgaussian to W(x) = V(projI x) - μV with σ = m √K
    set σ : ℝ := (m : ℝ) * Real.sqrt (K : ℝ)
    have hσ_pos : 0 < σ := mul_pos (Nat.cast_pos.mpr hm_ge1) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos))
    have htail_W : ∀ t : ℝ, 0 < t →
        ((Finset.univ.filter fun x : Fin k → Bool => t < V (projI x) - μV).card : ℝ) / (2 : ℝ) ^ k ≤
        Real.exp (-(t ^ 2 / (2 * σ ^ 2))) := by
      intro t ht
      -- projI : (Fin k → Bool) → (Fin K → Bool) is uniform (each fiber has size 2^(k - K))
      have hproj_unif : ((Finset.univ.filter fun x : Fin k → Bool => t < V (projI x) - μV).card : ℝ) / (2 : ℝ) ^ k =
          ((Finset.univ.filter fun b : Fin K → Bool => t < V b - μV).card : ℝ) / (2 : ℝ) ^ K := by
        -- Bijection (Fin k → Bool) ≃ (Fin K → Bool) × ({i : Fin k // i ∉ I} → Bool)
        let eSplit : (Fin k → Bool) ≃ ((Fin K → Bool) × ({i : Fin k // i ∉ I} → Bool)) :=
          { toFun := fun x => (projI x, fun j => x j.1)
            invFun := fun p i => if hi : i ∈ I then p.1 (eI.symm ⟨i, hi⟩) else p.2 ⟨i, hi⟩
            left_inv := fun x => by
              ext i; by_cases hi : i ∈ I <;> simp [hi, projI]
            right_inv := fun ⟨b, c⟩ => by
              ext r
              · simp [projI, (eI r).2]
              · simp [r.2] }
        have hcard_c : Fintype.card ({i : Fin k // i ∉ I} → Bool) = 2 ^ (k - K) := by
          rw [Fintype.card_fun, Fintype.card_bool]
          congr 1
          have h1 : Fintype.card {i : Fin k // i ∉ I} = (Finset.univ.filter fun i : Fin k => i ∉ I).card :=
            Fintype.card_subtype _
          have h2 : (Finset.univ.filter fun i : Fin k => i ∉ I) = Finset.univ \ I := by
            ext i; simp
          rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
        have hcard_eq : (Finset.univ.filter fun x : Fin k → Bool => t < V (projI x) - μV).card =
            (Finset.univ.filter fun b : Fin K → Bool => t < V b - μV).card * 2 ^ (k - K) := by
          rw [← hcard_c, ← Finset.card_univ (α := {i : Fin k // i ∉ I} → Bool), ← Finset.card_product]
          apply Finset.card_bij (fun x _ => eSplit x)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Finset.mem_univ _⟩
          · intro x1 _ x2 _ h; exact eSplit.injective h
          · rintro ⟨b, c⟩ hbc
            have hb := (Finset.mem_filter.mp (Finset.mem_product.mp hbc).1).2
            refine ⟨eSplit.symm (b, c), ?_, eSplit.apply_symm_apply _⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have : projI (eSplit.symm (b, c)) = b := congrArg Prod.fst (eSplit.apply_symm_apply (b, c))
            rwa [this]
        rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ K * (2 : ℝ) ^ (k - K) := by
          rw [← pow_add, Nat.add_sub_of_le hK_le_k]
        rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ K ≠ 0), (by positivity : (2 : ℝ) ^ (k - K) ≠ 0)]
      rw [hproj_unif]
      -- Markov on exp(s (V b - μV)) with s = t / σ^2 > 0
      set s := t / σ ^ 2
      have hs : 0 ≤ s := by positivity
      have hmgf := mcdiarmid_mgf_le V (Nat.cast_nonneg m) hV_diff hs
      have hmarkov : Real.exp (s * t) *
          (((Finset.univ.filter fun b : Fin K → Bool => t < V b - μV).card : ℝ) / (2 : ℝ) ^ K) ≤
          (∑ b : Fin K → Bool, Real.exp (s * (V b - μV))) / (2 : ℝ) ^ K := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc Real.exp (s * t) * ((Finset.univ.filter fun b : Fin K → Bool => t < V b - μV).card : ℝ)
            = ∑ _b ∈ Finset.univ.filter (fun b : Fin K → Bool => t < V b - μV), Real.exp (s * t) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin K → Bool => t < V b - μV), Real.exp (s * (V b - μV)) := by
              apply Finset.sum_le_sum; intro b hb
              have hlt := (Finset.mem_filter.mp hb).2
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hs)
          _ ≤ ∑ b : Fin K → Bool, Real.exp (s * (V b - μV)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
      have hcomb := le_trans hmarkov hmgf
      have hσ2 : σ ^ 2 = (m : ℝ) ^ 2 * (K : ℝ) := by
        simp only [σ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
      have hexp_eq : Real.exp (s ^ 2 * (m : ℝ) ^ 2 * (K : ℝ) / 2) / Real.exp (s * t) =
          Real.exp (-(t ^ 2 / (2 * σ ^ 2))) := by
        rw [← Real.exp_sub]; congr 1
        have hσ2_ne : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ_pos).ne'
        have hs_eq : s = t / σ ^ 2 := rfl
        rw [hs_eq, mul_assoc _ ((m : ℝ) ^ 2) (K : ℝ), ← hσ2]
        field_simp [hσ2_ne]; ring
      rw [← hexp_eq, le_div_iff₀' (Real.exp_pos _)]
      exact hcomb
    have hshift := expectation_shift_of_subgaussian A hA (fun x => V (projI x) - μV) hσ_pos htail_W
    have hshift_eq : (∑ x ∈ A, (V (projI x) - μV)) / (A.card : ℝ) =
        (∑ x ∈ A, V (projI x)) / (A.card : ℝ) - μV := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hcard.ne']
    rw [hshift_eq] at hshift
    -- Combine: h0 * m * K < E_A[V] ≤ n √(2 K ln(4n)) + m √K (√(2D) + √(π/2))
    have hK_sqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
    have hdiv_step : h0 * Real.sqrt (K : ℝ) <
        (2 / g) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) +
        Real.sqrt (2 * divKL A) + Real.sqrt (Real.pi / 2) := by
      have h1 : h0 * (m : ℝ) * (K : ℝ) <
          (n : ℝ) * Real.sqrt (2 * (K : ℝ) * Real.log (4 * (n : ℝ))) +
          (m : ℝ) * Real.sqrt (K : ℝ) * (Real.sqrt (2 * divKL A) + Real.sqrt (Real.pi / 2)) := by
        linarith
      have h2 : (n : ℝ) / (m : ℝ) ≤ 2 / g := by
        rw [div_le_div_iff₀ hm_pos hg0]; linarith
      have hsq_K : Real.sqrt (2 * (K : ℝ) * Real.log (4 * (n : ℝ))) =
          Real.sqrt (K : ℝ) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg K)]; congr 1; ring
      rw [hsq_K] at h1
      have h3 : h0 * Real.sqrt (K : ℝ) <
          ((n : ℝ) / (m : ℝ)) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) +
          Real.sqrt (2 * divKL A) + Real.sqrt (Real.pi / 2) := by
        have hmK_pos : 0 < (m : ℝ) * Real.sqrt (K : ℝ) := mul_pos hm_pos hK_sqrt_pos
        have hlt := (div_lt_div_iff_of_pos_right hmK_pos).mpr h1
        have hl : h0 * (m : ℝ) * (K : ℝ) / ((m : ℝ) * Real.sqrt (K : ℝ)) = h0 * Real.sqrt (K : ℝ) := by
          rw [div_eq_iff hmK_pos.ne']
          have hKeq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg K)
          linear_combination -h0 * (m : ℝ) * hKeq
        have hr : ((n : ℝ) * (Real.sqrt (K : ℝ) * Real.sqrt (2 * Real.log (4 * (n : ℝ)))) +
            (m : ℝ) * Real.sqrt (K : ℝ) * (Real.sqrt (2 * divKL A) + Real.sqrt (Real.pi / 2))) /
            ((m : ℝ) * Real.sqrt (K : ℝ)) =
            ((n : ℝ) / (m : ℝ)) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) +
            Real.sqrt (2 * divKL A) + Real.sqrt (Real.pi / 2) := by
          rw [add_div, mul_div_cancel_left₀ _ hmK_pos.ne']
          have h1 : (n : ℝ) * (Real.sqrt (K : ℝ) * Real.sqrt (2 * Real.log (4 * (n : ℝ)))) /
              ((m : ℝ) * Real.sqrt (K : ℝ)) =
              ((n : ℝ) / (m : ℝ)) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) := by
            rw [← mul_assoc, mul_comm (n : ℝ) (Real.sqrt (K : ℝ)), mul_assoc,
                mul_comm (m : ℝ) (Real.sqrt (K : ℝ)), mul_div_mul_left _ _ hK_sqrt_pos.ne',
                mul_div_right_comm]
          rw [h1]; ring
        linarith
      have h4 : ((n : ℝ) / (m : ℝ)) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) ≤
          (2 / g) * Real.sqrt (2 * Real.log (4 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      linarith
    -- Square both sides: h0^2 * K < 16 ln(4n) / g^2 + 8 D + 2 π
    have hK_lt : (K : ℝ) < 16 * Real.log (4 * (n : ℝ)) / (g ^ 2 * h0 ^ 2) +
        (8 * divKL A + 2 * Real.pi) / h0 ^ 2 := by
      have hD_nn : 0 ≤ divKL A := by
        unfold divKL; apply Real.log_nonneg; rw [one_le_div hcard]
        have : A.card ≤ 2 ^ k := (Finset.card_le_univ A).trans (by simp)
        exact_mod_cast this
      set u := (2 / g) * Real.sqrt (2 * Real.log (4 * (n : ℝ)))
      set v := Real.sqrt (2 * divKL A) + Real.sqrt (Real.pi / 2)
      have hsq_lt : (h0 * Real.sqrt (K : ℝ)) ^ 2 < (u + v) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
      have huv : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
      have hu2 : 2 * u ^ 2 = 16 * Real.log (4 * (n : ℝ)) / g ^ 2 := by
        simp only [u, mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (4 * (n : ℝ)))]
        ring
      have hv2 : 2 * v ^ 2 ≤ 8 * divKL A + 2 * Real.pi := by
        have h1 : v ^ 2 ≤ 2 * (Real.sqrt (2 * divKL A)) ^ 2 + 2 * (Real.sqrt (Real.pi / 2)) ^ 2 := by
          have hdiff : 2 * (Real.sqrt (2 * divKL A)) ^ 2 + 2 * (Real.sqrt (Real.pi / 2)) ^ 2 - v ^ 2 =
              (Real.sqrt (2 * divKL A) - Real.sqrt (Real.pi / 2)) ^ 2 := by simp only [v]; ring
          linarith only [hdiff, sq_nonneg (Real.sqrt (2 * divKL A) - Real.sqrt (Real.pi / 2))]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
        linarith only [h1]
      have hlhs : (h0 * Real.sqrt (K : ℝ)) ^ 2 = h0 ^ 2 * (K : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
      have hlt : h0 ^ 2 * (K : ℝ) < 16 * Real.log (4 * (n : ℝ)) / g ^ 2 + (8 * divKL A + 2 * Real.pi) := by
        linarith
      have hdiv := (lt_div_iff₀' (sq_pos_of_pos hh0)).mpr hlt
      have hrhs_eq : (16 * Real.log (4 * (n : ℝ)) / g ^ 2 + (8 * divKL A + 2 * Real.pi)) / h0 ^ 2 =
          16 * Real.log (4 * (n : ℝ)) / (g ^ 2 * h0 ^ 2) + (8 * divKL A + 2 * Real.pi) / h0 ^ 2 := by
        field_simp [hg0.ne', hh0.ne']
      linarith
    -- Add k - K ≤ 2 D / h0^2
    have hk_eq : (k : ℝ) = (K : ℝ) + ((k - K : ℕ) : ℝ) := by
      have : k = K + (k - K) := (Nat.add_sub_of_le hK_le_k).symm
      exact_mod_cast this
    have hsum_eq : (8 * divKL A + 2 * Real.pi) / h0 ^ 2 + 2 * divKL A / h0 ^ 2 =
        (10 * divKL A + 2 * Real.pi) / h0 ^ 2 := by ring
    linarith

end InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds
