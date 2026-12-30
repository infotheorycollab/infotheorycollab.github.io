/-
  CovertBroadcastSquareRootRegionSupport/CodingEngine.lean
  --------------------------------------------------------
  Finite-blocklength random-coding engine supporting Theorem 2 and Theorem 3:
    - Self-contained finite-space Bernstein / Bennett inequalities (`bernstein_iid_upper`, `bernstein_iid_lower`).
    - Finite-space Jensen inequality for `log` (`sum_mul_log_le_log_sum`) and simultaneous Markov selection (`simultaneous_markov`).
    - Information-density means, likelihood-ratio false-alarm bounds, and two-layer / single-layer
      Jensen resolvability bounds (eq. (20)).
    - `exists_det_superposition_code`: finite-`n` deterministic superposition codebook existence.
    - `exists_det_single_layer_code`: finite-`n` deterministic single-user (`M_2 = 1`) codebook existence.
    - `exists_stoch_prefix_code`: finite-`n` stochastic channel-prefixing (`M_1 = 1`) codebook existence.
-/
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.HybridConverse

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

/-! ## Elementary Exponential, Bernstein, Jensen & Simultaneous Markov Inequalities -/

section Concentration

/-- Elementary quadratic upper bound: for all `|x| ≤ 1`, `exp x ≤ 1 + x + x^2`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hlo : -1 ≤ x := (abs_le.mp hx).1
  have hhi : x ≤ 1 := (abs_le.mp hx).2
  let h : ℝ → ℝ := fun t => 1 + t + t ^ 2 - Real.exp t
  let h' : ℝ → ℝ := fun t => 1 + 2 * t - Real.exp t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h3 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    exact (h1.add h2).sub h3
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (2 - Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s => 1 + 2 * s) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
    exact h1.sub (Real.hasDerivAt_exp t)
  by_cases hx0 : x ≤ 0
  · have hmono' : MonotoneOn h' (Set.Icc (-1 : ℝ) 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (-1) 0)
      · exact fun t _ => (hh'_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hh'_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hh'_deriv t).deriv]
        have ht0 : t ≤ 0 := (interior_subset ht).2
        have hexp : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0
        linarith
    have hanti : AntitoneOn h (Set.Icc (-1 : ℝ) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
      · exact fun t _ => (hh_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hh_deriv t).deriv]
        have htm : t ∈ Set.Icc (-1 : ℝ) 0 := interior_subset ht
        have hle := hmono' htm ⟨by norm_num, le_rfl⟩ htm.2
        simp only [h', mul_zero, add_zero, Real.exp_zero, sub_self] at hle
        exact hle
    have hge := hanti ⟨hlo, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
    simp only [h, add_zero, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero, sub_self] at hge
    linarith
  · push Not at hx0
    have hexp_gt2 : (2 : ℝ) < Real.exp 1 := by
      have h1 : (1 + (1 / 2 : ℝ)) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      have h2 : ((3 / 2 : ℝ) ^ 2) ≤ (Real.exp (1 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2; linarith
    have hexp_lt3 : Real.exp 1 < 3 := by
      have h1 : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
      have h2 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
        have hpos : 0 < Real.exp (1 / 10 : ℝ) := Real.exp_pos _
        have hprod : Real.exp (-1 / 10 : ℝ) * Real.exp (1 / 10 : ℝ) = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      have h3 : (Real.exp (1 / 10 : ℝ)) ^ 10 ≤ (10 / 9 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h2 10
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact hexp_gt2
    have hh'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h' t := by
      intro t ht
      by_cases htl : t ≤ Real.log 2
      · have hmono1 : MonotoneOn h' (Set.Icc 0 (Real.log 2)) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.log 2))
          · exact fun s _ => (hh'_deriv s).continuousAt.continuousWithinAt
          · exact fun s _ => (hh'_deriv s).differentiableAt.differentiableWithinAt
          · intro s hs
            rw [(hh'_deriv s).deriv]
            have hsle : s ≤ Real.log 2 := (interior_subset hs).2
            have : Real.exp s ≤ 2 := by
              calc Real.exp s ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hsle
                _ = 2 := Real.exp_log (by norm_num)
            linarith
        have hge := hmono1 ⟨le_rfl, hlog2_pos.le⟩ ⟨ht.1, htl⟩ ht.1
        simp only [h', mul_zero, add_zero, Real.exp_zero, sub_self] at hge
        exact hge
      · push Not at htl
        have hanti2 : AntitoneOn h' (Set.Icc (Real.log 2) 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc (Real.log 2) 1)
          · exact fun s _ => (hh'_deriv s).continuousAt.continuousWithinAt
          · exact fun s _ => (hh'_deriv s).differentiableAt.differentiableWithinAt
          · intro s hs
            rw [(hh'_deriv s).deriv]
            have hsge : Real.log 2 ≤ s := (interior_subset hs).1
            have : 2 ≤ Real.exp s := by
              calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
                _ ≤ Real.exp s := Real.exp_le_exp.mpr hsge
            linarith
        have hge := hanti2 ⟨htl.le, ht.2⟩ ⟨hlog2_lt1.le, le_rfl⟩ ht.2
        have h1 : 0 ≤ h' 1 := by
          dsimp only [h']; linarith [hexp_lt3]
        linarith
    have hmono : MonotoneOn h (Set.Icc (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact fun t _ => (hh_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hh_deriv t).deriv]
        exact hh'_nn t (interior_subset ht)
    have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0.le, hhi⟩ hx0.le
    simp only [h, add_zero, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero, sub_self] at hge
    linarith

/-- Self-contained finite-space Bernstein upper-tail inequality for i.i.d. bounded
    random variables. -/
theorem bernstein_iid_upper {α : Type*} [Fintype α] (P : ProbDist α) (f : α → ℝ)
    {M v : ℝ} (hM : 0 < M) (hv : 0 ≤ v)
    (hbound : ∀ a : α, 0 < P.pmf a → |f a| ≤ M)
    (hvar : (∑ a : α, P.pmf a * (f a - ∑ b : α, P.pmf b * f b) ^ 2) ≤ v)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    let μ := ∑ a : α, P.pmf a * f a
    (∑ x : Fin n → α, if t ≤ ∑ i : Fin n, (f (x i) - μ) then (Bridge.iidDist P n).pmf x else 0) ≤
      Real.exp (- min (t / (4 * M)) (t ^ 2 / (4 * ((n : ℝ) * v + 1)))) := by
  intro μ
  have hμ_abs : |μ| ≤ M := by
    calc |∑ a : α, P.pmf a * f a|
        ≤ ∑ a : α, |P.pmf a * f a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : α, P.pmf a * M := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : 0 < P.pmf a
          · rw [abs_mul, abs_of_pos ha]
            exact mul_le_mul_of_nonneg_left (hbound a ha) ha.le
          · have h0 : P.pmf a = 0 := le_antisymm (not_lt.mp ha) (P.nonneg a)
            simp [h0]
      _ = M := by rw [← Finset.sum_mul, P.sum_one, one_mul]
  let lam : ℝ := min (1 / (2 * M)) (t / (2 * ((n : ℝ) * v + 1)))
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam_M : lam ≤ 1 / (2 * M) := min_le_left _ _
  have hlam_v : lam ≤ t / (2 * ((n : ℝ) * v + 1)) := min_le_right _ _
  have hmgf1 : (∑ a : α, P.pmf a * Real.exp (lam * (f a - μ))) ≤ Real.exp (lam ^ 2 * v) := by
    have hpt : ∀ a : α, 0 < P.pmf a →
        Real.exp (lam * (f a - μ)) ≤ 1 + lam * (f a - μ) + (lam * (f a - μ)) ^ 2 := by
      intro a ha
      apply exp_le_one_add_add_sq
      rw [abs_mul, abs_of_pos hlam_pos]
      have hdiff : |f a - μ| ≤ 2 * M := by
        calc |f a - μ| ≤ |f a| + |μ| := abs_sub _ _
          _ ≤ M + M := add_le_add (hbound a ha) hμ_abs
          _ = 2 * M := by ring
      calc lam * |f a - μ| ≤ (1 / (2 * M)) * (2 * M) :=
            mul_le_mul hlam_M hdiff (abs_nonneg _) (by positivity)
        _ = 1 := by field_simp [hM.ne']
    have hsum_le : (∑ a : α, P.pmf a * Real.exp (lam * (f a - μ))) ≤
        ∑ a : α, P.pmf a * (1 + lam * (f a - μ) + (lam * (f a - μ)) ^ 2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : 0 < P.pmf a
      · exact mul_le_mul_of_nonneg_left (hpt a ha) ha.le
      · have h0 : P.pmf a = 0 := le_antisymm (not_lt.mp ha) (P.nonneg a)
        simp [h0]
    have hsum_eq : (∑ a : α, P.pmf a * (1 + lam * (f a - μ) + (lam * (f a - μ)) ^ 2)) =
        1 + lam ^ 2 * ∑ a : α, P.pmf a * (f a - μ) ^ 2 := by
      have hmean0 : (∑ a : α, P.pmf a * (f a - μ)) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
        dsimp only [μ]; ring
      calc (∑ a : α, P.pmf a * (1 + lam * (f a - μ) + (lam * (f a - μ)) ^ 2))
          = (∑ a : α, P.pmf a) + lam * (∑ a : α, P.pmf a * (f a - μ)) +
              lam ^ 2 * (∑ a : α, P.pmf a * (f a - μ) ^ 2) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = 1 + lam ^ 2 * ∑ a : α, P.pmf a * (f a - μ) ^ 2 := by
            rw [P.sum_one, hmean0]; ring
    have h1 : 1 + lam ^ 2 * ∑ a : α, P.pmf a * (f a - μ) ^ 2 ≤ 1 + lam ^ 2 * v := by
      nlinarith [sq_nonneg lam, hvar]
    exact hsum_le.trans (hsum_eq.le.trans (h1.trans (by linarith [Real.add_one_le_exp (lam ^ 2 * v)])))
  have hchernoff : (∑ x : Fin n → α, if t ≤ ∑ i : Fin n, (f (x i) - μ) then (Bridge.iidDist P n).pmf x else 0) ≤
      Real.exp (- lam * t) * (∑ x : Fin n → α, (Bridge.iidDist P n).pmf x *
        Real.exp (lam * ∑ i : Fin n, (f (x i) - μ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · have hexp_ge : 1 ≤ Real.exp (- lam * t) * Real.exp (lam * ∑ i : Fin n, (f (x i) - μ)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have hnn := (Bridge.iidDist P n).nonneg x
      nlinarith
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg ((Bridge.iidDist P n).nonneg x) (Real.exp_pos _).le)
  have hprod_mgf : (∑ x : Fin n → α, (Bridge.iidDist P n).pmf x *
        Real.exp (lam * ∑ i : Fin n, (f (x i) - μ))) =
      (∑ a : α, P.pmf a * Real.exp (lam * (f a - μ))) ^ n := by
    have h1 : ∀ x : Fin n → α, (Bridge.iidDist P n).pmf x * Real.exp (lam * ∑ i : Fin n, (f (x i) - μ)) =
        ∏ i : Fin n, (P.pmf (x i) * Real.exp (lam * (f (x i) - μ))) := by
      intro x
      simp only [Bridge.iidDist, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => P.pmf a * Real.exp (lam * (f a - μ)))]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmgf_nn : 0 ≤ ∑ a : α, P.pmf a * Real.exp (lam * (f a - μ)) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (Real.exp_pos _).le
  have hpow_le : (∑ a : α, P.pmf a * Real.exp (lam * (f a - μ))) ^ n ≤ Real.exp ((n : ℝ) * (lam ^ 2 * v)) := by
    calc (∑ a : α, P.pmf a * Real.exp (lam * (f a - μ))) ^ n
        ≤ (Real.exp (lam ^ 2 * v)) ^ n := pow_le_pow_left₀ hmgf_nn hmgf1 n
      _ = Real.exp ((n : ℝ) * (lam ^ 2 * v)) := by rw [← Real.exp_nat_mul]
  have hexp_bound : Real.exp (- lam * t) * Real.exp ((n : ℝ) * (lam ^ 2 * v)) ≤
      Real.exp (- min (t / (4 * M)) (t ^ 2 / (4 * ((n : ℝ) * v + 1)))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hnv_le : (n : ℝ) * (lam ^ 2 * v) ≤ lam * t / 2 := by
      have h1 : lam * ((n : ℝ) * v + 1) ≤ t / 2 := by
        have := (le_div_iff₀ (show (0 : ℝ) < 2 * ((n : ℝ) * v + 1) by positivity)).mp hlam_v
        linarith
      nlinarith [hlam_pos, hv]
    have hlam_t : min (t / (4 * M)) (t ^ 2 / (4 * ((n : ℝ) * v + 1))) ≤ lam * t / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      dsimp only [lam]
      rw [min_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), min_mul_of_nonneg _ _ ht.le]
      refine le_min ?_ ?_
      · exact (min_le_left _ _).trans_eq (by field_simp [hM.ne']; ring)
      · exact (min_le_right _ _).trans_eq (by
          have hpos : (0 : ℝ) < (n : ℝ) * v + 1 := by positivity
          field_simp [hpos.ne']; ring)
    linarith
  calc (∑ x : Fin n → α, if t ≤ ∑ i : Fin n, (f (x i) - μ) then (Bridge.iidDist P n).pmf x else 0)
      ≤ Real.exp (- lam * t) * (∑ a : α, P.pmf a * Real.exp (lam * (f a - μ))) ^ n := by
        rwa [← hprod_mgf]
    _ ≤ Real.exp (- lam * t) * Real.exp ((n : ℝ) * (lam ^ 2 * v)) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ ≤ Real.exp (- min (t / (4 * M)) (t ^ 2 / (4 * ((n : ℝ) * v + 1)))) := hexp_bound

/-- Lower-tail Bernstein inequality obtained by applying `bernstein_iid_upper` to `-f`. -/
theorem bernstein_iid_lower {α : Type*} [Fintype α] (P : ProbDist α) (f : α → ℝ)
    {M v : ℝ} (hM : 0 < M) (hv : 0 ≤ v)
    (hbound : ∀ a : α, 0 < P.pmf a → |f a| ≤ M)
    (hvar : (∑ a : α, P.pmf a * (f a - ∑ b : α, P.pmf b * f b) ^ 2) ≤ v)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    let μ := ∑ a : α, P.pmf a * f a
    (∑ x : Fin n → α, if ∑ i : Fin n, (f (x i) - μ) ≤ -t then (Bridge.iidDist P n).pmf x else 0) ≤
      Real.exp (- min (t / (4 * M)) (t ^ 2 / (4 * ((n : ℝ) * v + 1)))) := by
  intro μ
  have hμ_neg : (∑ b : α, P.pmf b * -f b) = -μ := by
    dsimp only [μ]; simp_rw [mul_neg, Finset.sum_neg_distrib]
  have h := bernstein_iid_upper P (fun a => -f a) hM hv
    (fun a ha => by simpa using hbound a ha)
    (by
      rw [hμ_neg]
      have hsq : ∀ a : α, P.pmf a * (-f a - -μ) ^ 2 = P.pmf a * (f a - μ) ^ 2 := fun a => by ring
      simp_rw [hsq]; exact hvar)
    n ht
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
  have hsum_neg : (∑ i : Fin n, (-f (x i) - ∑ b : α, P.pmf b * -f b)) = -(∑ i : Fin n, (f (x i) - μ)) := by
    rw [hμ_neg]
    symm
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_neg]
  by_cases h1 : ∑ i : Fin n, (f (x i) - μ) ≤ -t
  · have h2 : t ≤ -(∑ i : Fin n, (f (x i) - μ)) := by linarith
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬ t ≤ -(∑ i : Fin n, (f (x i) - μ)) := by linarith
    simp only [h1, h2, ↓reduceIte]

/-- Finite-space Jensen inequality for `Real.log`. -/
lemma sum_mul_log_le_log_sum {α : Type*} [Fintype α] (P : ProbDist α) (g : α → ℝ)
    (hg : ∀ a : α, 0 < g a) :
    (∑ a : α, P.pmf a * Real.log (g a)) ≤ Real.log (∑ a : α, P.pmf a * g a) := by
  have hS_pos : 0 < ∑ a : α, P.pmf a * g a := by
    obtain ⟨a0, _, ha0⟩ : ∃ a0 ∈ Finset.univ, 0 < P.pmf a0 := by
      by_contra h
      push Not at h
      have h0 : (∑ a : α, P.pmf a) = 0 :=
        Finset.sum_eq_zero fun a ha => le_antisymm (h a ha) (P.nonneg a)
      linarith [P.sum_one]
    calc (0 : ℝ) < P.pmf a0 * g a0 := mul_pos ha0 (hg a0)
      _ ≤ ∑ a : α, P.pmf a * g a :=
          Finset.single_le_sum (fun a _ => mul_nonneg (P.nonneg a) (hg a).le) (Finset.mem_univ a0)
  set S := ∑ a : α, P.pmf a * g a
  have h1 : (∑ a : α, P.pmf a * (Real.log (g a) - Real.log S)) ≤ 0 := by
    calc (∑ a : α, P.pmf a * (Real.log (g a) - Real.log S))
        = ∑ a : α, P.pmf a * Real.log (g a / S) := by
          refine Finset.sum_congr rfl fun a _ => by rw [Real.log_div (hg a).ne' hS_pos.ne']
      _ ≤ ∑ a : α, P.pmf a * (g a / S - 1) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos (hg a) hS_pos)) (P.nonneg a)
      _ = (∑ a : α, P.pmf a * g a) / S - ∑ a : α, P.pmf a := by
          simp_rw [mul_sub, mul_div_assoc', Finset.sum_sub_distrib, ← Finset.sum_div, mul_one]
      _ = 0 := by rw [div_self hS_pos.ne', P.sum_one, sub_self]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul] at h1
  linarith

/-- Finite-space simultaneous Markov selection. -/
lemma simultaneous_markov {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) (A B : Ω → ℝ)
    {δ γ η : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hA_nn : ∀ ω, 0 ≤ A ω) (hB_nn : ∀ ω, 0 ≤ B ω)
    (hEA : (∑ ω : Ω, P.pmf ω * A ω) ≤ (1 - γ / 2) * δ)
    (hEB : (∑ ω : Ω, P.pmf ω * B ω) ≤ η) :
    ∃ ω : Ω, A ω ≤ δ ∧ B ω ≤ (4 / γ) * η := by
  by_contra h
  push Not at h
  by_cases hη0 : η = 0
  · subst hη0
    have hB0 : ∀ ω, 0 < P.pmf ω → B ω = 0 := by
      intro ω hω
      have hsum0 : (∑ ω' : Ω, P.pmf ω' * B ω') = 0 :=
        le_antisymm hEB (Finset.sum_nonneg fun ω' _ => mul_nonneg (P.nonneg ω') (hB_nn ω'))
      have := (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ => mul_nonneg (P.nonneg ω') (hB_nn ω')).mp
        hsum0 ω (Finset.mem_univ ω)
      exact (mul_eq_zero.mp this).resolve_left hω.ne'
    have hA_gt : ∀ ω, 0 < P.pmf ω → δ < A ω := by
      intro ω hω
      by_contra hle
      push Not at hle
      have hgt := h ω hle
      rw [hB0 ω hω, mul_zero] at hgt
      exact lt_irrefl 0 hgt
    have hge : δ ≤ ∑ ω : Ω, P.pmf ω * A ω := by
      calc δ = ∑ ω : Ω, P.pmf ω * δ := by rw [← Finset.sum_mul, P.sum_one, one_mul]
        _ ≤ ∑ ω : Ω, P.pmf ω * A ω := by
            refine Finset.sum_le_sum fun ω _ => ?_
            by_cases hω : 0 < P.pmf ω
            · exact mul_le_mul_of_nonneg_left (hA_gt ω hω).le hω.le
            · have h0 : P.pmf ω = 0 := le_antisymm (not_lt.mp hω) (P.nonneg ω)
              simp [h0]
    nlinarith
  · have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    have hpt : ∀ ω : Ω, 1 ≤ A ω / δ + B ω / ((4 / γ) * η) := by
      intro ω
      by_cases hA : A ω ≤ δ
      · have hB := h ω hA
        have h1 : 1 ≤ B ω / ((4 / γ) * η) := (one_le_div (by positivity)).mpr hB.le
        have h2 : 0 ≤ A ω / δ := div_nonneg (hA_nn ω) hδ.le
        linarith
      · push Not at hA
        have h1 : 1 ≤ A ω / δ := (one_le_div hδ).mpr hA.le
        have h2 : 0 ≤ B ω / ((4 / γ) * η) := div_nonneg (hB_nn ω) (by positivity)
        linarith
    have hsum : (1 : ℝ) ≤ (∑ ω : Ω, P.pmf ω * A ω) / δ + (∑ ω : Ω, P.pmf ω * B ω) / ((4 / γ) * η) := by
      calc (1 : ℝ) = ∑ ω : Ω, P.pmf ω * 1 := by simp [P.sum_one]
        _ ≤ ∑ ω : Ω, P.pmf ω * (A ω / δ + B ω / ((4 / γ) * η)) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (P.nonneg ω)
        _ = (∑ ω : Ω, P.pmf ω * A ω) / δ + (∑ ω : Ω, P.pmf ω * B ω) / ((4 / γ) * η) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
    have h1 : (∑ ω : Ω, P.pmf ω * A ω) / δ ≤ 1 - γ / 2 := (div_le_iff₀ hδ).mpr hEA
    have h2 : (∑ ω : Ω, P.pmf ω * B ω) / ((4 / γ) * η) ≤ γ / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : γ / 4 * (4 / γ * η) = η := by field_simp [hγ.ne']
      linarith
    linarith

end Concentration

/-! ## Information Densities & Likelihood-Ratio False-Alarm Bounds -/

section InfoDensity

/-- Single-letter information density `ι_W(u; y) = log(W(y|u) / P_Y(y))` (0 off support). -/
noncomputable def infoDens {U Y : Type*} [Fintype U] [Fintype Y]
    (PU : ProbDist U) (W : DMC U Y) (u : U) (y : Y) : ℝ :=
  if W.trans u y ≤ 0 ∨ (outDist W PU).pmf y ≤ 0 then 0
  else Real.log (W.trans u y / (outDist W PU).pmf y)

/-- `n`-letter additive information density `ι_W(u^n; y^n) = ∑_i ι_W(u_i; y_i)`. -/
noncomputable def infoDensN {U Y : Type*} [Fintype U] [Fintype Y]
    (PU : ProbDist U) (W : DMC U Y) {n : ℕ} (u : Fin n → U) (y : Fin n → Y) : ℝ :=
  ∑ i : Fin n, infoDens PU W (u i) (y i)

/-- Conditional single-letter information density `ι(x; y | u) = log(W(y|x) / (K W)(y|u))`. -/
noncomputable def condInfoDens {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (K : DMC U X) (W : DMC X Y) (u : U) (x : X) (y : Y) : ℝ :=
  if W.trans x y ≤ 0 ∨ (dmcComp K W).trans u y ≤ 0 then 0
  else Real.log (W.trans x y / (dmcComp K W).trans u y)

/-- `n`-letter conditional additive information density `ι(x^n; y^n | u^n)`. -/
noncomputable def condInfoDensN {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (K : DMC U X) (W : DMC X Y) {n : ℕ} (u : Fin n → U) (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∑ i : Fin n, condInfoDens K W (u i) (x i) (y i)

/-- Mean of `infoDens PU W` under `W.joint PU` equals `miNats (W.joint PU)`. -/
lemma mean_infoDens_eq_miNats {U Y : Type*} [Fintype U] [Fintype Y]
    (PU : ProbDist U) (W : DMC U Y) :
    (∑ uy : U × Y, (W.joint PU).pmf uy * infoDens PU W uy.1 uy.2) = miNats (W.joint PU) := by
  have hfst : (W.joint PU).fst = PU := by
    apply probDist_ext; intro u
    simp only [ProbDist.fst, DMC.joint, ← Finset.mul_sum, W.sum_one, mul_one]
  have hsnd : (W.joint PU).snd = outDist W PU := rfl
  have hkl : miNats (W.joint PU) = klNats (W.joint PU) (PU.prod (outDist W PU)) := by
    have h1 : miNats (W.joint PU) =
        entNats PU + entNats (outDist W PU) - entNats (W.joint PU) := by
      unfold miNats entNats mutualInfo
      rw [hfst, hsnd]; ring
    rw [h1, klNats_eq_sum]
    have hU_sum : (∑ u : U, if PU.pmf u ≤ 0 then 0 else -(PU.pmf u * Real.log (PU.pmf u))) =
        ∑ uy : U × Y, if (W.joint PU).pmf uy ≤ 0 then 0 else -((W.joint PU).pmf uy * Real.log (PU.pmf uy.1)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hpu : PU.pmf u ≤ 0
      · have h0 : PU.pmf u = 0 := le_antisymm hpu (PU.nonneg u)
        simp [h0, DMC.joint]
      · push Not at hpu
        rw [if_neg (not_le.mpr hpu)]
        have hsum : (∑ y : Y, if (W.joint PU).pmf (u, y) ≤ 0 then 0
            else -((W.joint PU).pmf (u, y) * Real.log (PU.pmf u))) =
            -(∑ y : Y, (W.joint PU).pmf (u, y) * Real.log (PU.pmf u)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h : (W.joint PU).pmf (u, y) ≤ 0
          · have h0 : (W.joint PU).pmf (u, y) = 0 := le_antisymm h ((W.joint PU).nonneg _)
            simp [h0]
          · simp [h]
        rw [hsum, ← Finset.sum_mul]
        have hmarg : (∑ y : Y, (W.joint PU).pmf (u, y)) = PU.pmf u := by
          simp only [DMC.joint, ← Finset.mul_sum, W.sum_one, mul_one]
        rw [hmarg]
    have hY_sum : (∑ y : Y, if (outDist W PU).pmf y ≤ 0 then 0 else -((outDist W PU).pmf y * Real.log ((outDist W PU).pmf y))) =
        ∑ uy : U × Y, if (W.joint PU).pmf uy ≤ 0 then 0 else -((W.joint PU).pmf uy * Real.log ((outDist W PU).pmf uy.2)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hpy : (outDist W PU).pmf y ≤ 0
      · have h0 : (outDist W PU).pmf y = 0 := le_antisymm hpy ((outDist W PU).nonneg y)
        rw [if_pos hpy]
        symm; apply Finset.sum_eq_zero; intro u _
        have hle : (W.joint PU).pmf (u, y) ≤ (outDist W PU).pmf y :=
          Finset.single_le_sum (fun u' _ => (W.joint PU).nonneg (u', y)) (Finset.mem_univ u)
        simp [show (W.joint PU).pmf (u, y) ≤ 0 by linarith]
      · push Not at hpy
        rw [if_neg (not_le.mpr hpy)]
        have hsum : (∑ u : U, if (W.joint PU).pmf (u, y) ≤ 0 then 0
            else -((W.joint PU).pmf (u, y) * Real.log ((outDist W PU).pmf y))) =
            -(∑ u : U, (W.joint PU).pmf (u, y) * Real.log ((outDist W PU).pmf y)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases h : (W.joint PU).pmf (u, y) ≤ 0
          · have h0 : (W.joint PU).pmf (u, y) = 0 := le_antisymm h ((W.joint PU).nonneg _)
            simp [h0]
          · simp [h]
        rw [hsum, ← Finset.sum_mul]
        rfl
    simp_rw [← neg_mul] at hU_sum hY_sum
    rw [entNats_eq_sum PU, entNats_eq_sum (outDist W PU), entNats_eq_sum (W.joint PU),
      hU_sum, hY_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ⟨u, y⟩ _ => ?_
    by_cases h : (W.joint PU).pmf (u, y) ≤ 0
    · simp [h]
    · push Not at h
      have hpu : 0 < PU.pmf u := by
        by_contra hc; push Not at hc
        have h0 : PU.pmf u = 0 := le_antisymm hc (PU.nonneg u)
        simp [DMC.joint, h0] at h
      have hwy : 0 < W.trans u y := by
        by_contra hc; push Not at hc
        have h0 : W.trans u y = 0 := le_antisymm hc (W.nonneg u y)
        simp [DMC.joint, h0] at h
      have hpy : 0 < (outDist W PU).pmf y :=
        lt_of_lt_of_le h (Finset.single_le_sum (fun u' _ => (W.joint PU).nonneg (u', y)) (Finset.mem_univ u))
      simp only [not_le.mpr h, ↓reduceIte, ProbDist.prod]
      rw [Real.log_div h.ne' (mul_pos hpu hpy).ne', Real.log_mul hpu.ne' hpy.ne']
      ring
  rw [hkl, klNats_eq_sum]
  refine Finset.sum_congr rfl fun ⟨u, y⟩ _ => ?_
  simp only [DMC.joint, infoDens, ProbDist.prod]
  by_cases hpu : PU.pmf u ≤ 0
  · have h0 : PU.pmf u = 0 := le_antisymm hpu (PU.nonneg u)
    simp [h0]
  · push Not at hpu
    by_cases hwy : W.trans u y ≤ 0
    · have h0 : W.trans u y = 0 := le_antisymm hwy (W.nonneg u y)
      simp [h0]
    · push Not at hwy
      have hpy : 0 < (outDist W PU).pmf y := by
        calc (0 : ℝ) < PU.pmf u * W.trans u y := mul_pos hpu hwy
          _ ≤ ∑ u' : U, PU.pmf u' * W.trans u' y :=
              Finset.single_le_sum (fun u' _ => mul_nonneg (PU.nonneg u') (W.nonneg u' y)) (Finset.mem_univ u)
      have hprod : 0 < PU.pmf u * W.trans u y := mul_pos hpu hwy
      simp only [not_le.mpr hwy, not_le.mpr hpy, not_le.mpr hprod, or_self, ↓reduceIte]
      congr 2
      have : PU.pmf u * W.trans u y / (PU.pmf u * (outDist W PU).pmf y) =
          W.trans u y / (outDist W PU).pmf y := by field_simp [hpu.ne', hpy.ne']
      exact this.symm

/-- Joint distribution of `(U, X, Y)` under `P_U × K × W`. -/
noncomputable def tripleJoint {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (PU : ProbDist U) (K : DMC U X) (W : DMC X Y) : ProbDist (U × X × Y) where
  pmf p := PU.pmf p.1 * K.trans p.1 p.2.1 * W.trans p.2.1 p.2.2
  nonneg p := mul_nonneg (mul_nonneg (PU.nonneg p.1) (K.nonneg p.1 p.2.1)) (W.nonneg p.2.1 p.2.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, W.sum_one, mul_one, ← Finset.mul_sum,
      K.sum_one, mul_one, PU.sum_one]

/-- Mean of `condInfoDens K W` under `tripleJoint PU K W` equals `I(X; Y | U) = I(X; Y) - I(U; Y)`. -/
lemma mean_condInfoDens_eq {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (PU : ProbDist U) (K : DMC U X) (W : DMC X Y) :
    (∑ p : U × X × Y, (tripleJoint PU K W).pmf p * condInfoDens K W p.1 p.2.1 p.2.2) =
      ∑ u : U, PU.pmf u * miNats (W.joint (dmcRow K u)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mean_infoDens_eq_miNats (dmcRow K u) W, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
  simp only [tripleJoint, DMC.joint, condInfoDens, infoDens, dmcRow, outDist_pmf, dmcComp_trans]
  by_cases h : W.trans x y ≤ 0 ∨ ∑ a : X, K.trans u a * W.trans a y ≤ 0 <;> simp [h, mul_assoc]

/-- Likelihood-ratio false-alarm bound for threshold decoding with support check:
    for independent `(U^n, Y^n) ~ P_U^{⊗ n} × P_Y^{⊗ n}`,
    `Pr[ (∀ i, 0 < W(Y_i | U_i)) ∧ τ < ι(U^n; Y^n) ] ≤ exp(-τ)`. -/
lemma false_alarm_infoDensN {U Y : Type*} [Fintype U] [Fintype Y]
    (PU : ProbDist U) (W : DMC U Y) (n : ℕ) (τ : ℝ) :
    (∑ u : Fin n → U, ∑ y : Fin n → Y,
      if (∀ i : Fin n, 0 < W.trans (u i) (y i)) ∧ τ < infoDensN PU W u y then
        (Bridge.iidDist PU n).pmf u * (Bridge.iidDist (outDist W PU) n).pmf y
      else 0) ≤ Real.exp (-τ) := by
  have h1 : (∑ u : Fin n → U, ∑ y : Fin n → Y,
      if (∀ i : Fin n, 0 < W.trans (u i) (y i)) ∧ τ < infoDensN PU W u y then
        (Bridge.iidDist PU n).pmf u * (Bridge.iidDist (outDist W PU) n).pmf y
      else 0) ≤
      Real.exp (-τ) * ∑ u : Fin n → U, ∑ y : Fin n → Y,
        (Bridge.iidDist PU n).pmf u * (W.power n).trans u y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hcond : (∀ i : Fin n, 0 < W.trans (u i) (y i)) ∧ τ < infoDensN PU W u y
    · rw [if_pos hcond]
      by_cases hpy : ∀ i : Fin n, 0 < (outDist W PU).pmf (y i)
      · have hexp : Real.exp (infoDensN PU W u y) =
            (W.power n).trans u y / (Bridge.iidDist (outDist W PU) n).pmf y := by
          unfold infoDensN DMC.power Bridge.iidDist
          rw [Real.exp_sum, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          unfold infoDens
          rw [if_neg (not_or.mpr ⟨not_le.mpr (hcond.1 i), not_le.mpr (hpy i)⟩),
            Real.exp_log (div_pos (hcond.1 i) (hpy i))]
        have hpy_pos : 0 < (Bridge.iidDist (outDist W PU) n).pmf y :=
          Finset.prod_pos (s := Finset.univ) fun i _ => hpy i
        have hle : Real.exp τ ≤ Real.exp (infoDensN PU W u y) := Real.exp_le_exp.mpr hcond.2.le
        rw [hexp, le_div_iff₀ hpy_pos] at hle
        have hmul : (Bridge.iidDist (outDist W PU) n).pmf y ≤ Real.exp (-τ) * (W.power n).trans u y := by
          have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-τ)).le
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
          exact this
        have hpu_nn := (Bridge.iidDist PU n).nonneg u
        nlinarith [mul_le_mul_of_nonneg_left hmul hpu_nn]
      · push Not at hpy
        obtain ⟨i0, hi0⟩ := hpy
        have hpy0 : (outDist W PU).pmf (y i0) = 0 := le_antisymm hi0 ((outDist W PU).nonneg _)
        have hprod0 : (Bridge.iidDist (outDist W PU) n).pmf y = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) hpy0
        rw [hprod0, mul_zero]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg ((Bridge.iidDist PU n).nonneg u) ((W.power n).nonneg u y))
    · rw [if_neg hcond]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg ((Bridge.iidDist PU n).nonneg u) ((W.power n).nonneg u y))
  have hsum1 : (∑ u : Fin n → U, ∑ y : Fin n → Y, (Bridge.iidDist PU n).pmf u * (W.power n).trans u y) = 1 := by
    simp_rw [← Finset.mul_sum, (W.power n).sum_one, mul_one, ProbDist.sum_one]
  rwa [hsum1, mul_one] at h1

/-- Conditional likelihood-ratio false-alarm bound: for fixed `u : Fin n → U`,
    `∑_{x, y} K^n(x|u) (KW)^n(y|u) 1{(∀ i, 0 < W(y_i|x_i)) ∧ τ < ι(x^n; y^n | u^n)} ≤ exp(-τ)`. -/
lemma false_alarm_condInfoDensN {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (K : DMC U X) (W : DMC X Y) {n : ℕ} (u : Fin n → U) (τ : ℝ) :
    (∑ x : Fin n → X, ∑ y : Fin n → Y,
      if (∀ i : Fin n, 0 < W.trans (x i) (y i)) ∧ τ < condInfoDensN K W u x y then
        (K.power n).trans u x * ((dmcComp K W).power n).trans u y
      else 0) ≤ Real.exp (-τ) := by
  have h1 : (∑ x : Fin n → X, ∑ y : Fin n → Y,
      if (∀ i : Fin n, 0 < W.trans (x i) (y i)) ∧ τ < condInfoDensN K W u x y then
        (K.power n).trans u x * ((dmcComp K W).power n).trans u y
      else 0) ≤
      Real.exp (-τ) * ∑ x : Fin n → X, ∑ y : Fin n → Y,
        (K.power n).trans u x * (W.power n).trans x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hcond : (∀ i : Fin n, 0 < W.trans (x i) (y i)) ∧ τ < condInfoDensN K W u x y
    · rw [if_pos hcond]
      by_cases hpy : ∀ i : Fin n, 0 < (dmcComp K W).trans (u i) (y i)
      · have hexp : Real.exp (condInfoDensN K W u x y) =
            (W.power n).trans x y / ((dmcComp K W).power n).trans u y := by
          unfold condInfoDensN DMC.power
          rw [Real.exp_sum, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          unfold condInfoDens
          rw [if_neg (not_or.mpr ⟨not_le.mpr (hcond.1 i), not_le.mpr (hpy i)⟩),
            Real.exp_log (div_pos (hcond.1 i) (hpy i))]
        have hpy_pos : 0 < ((dmcComp K W).power n).trans u y :=
          Finset.prod_pos (s := Finset.univ) fun i _ => hpy i
        have hle : Real.exp τ ≤ Real.exp (condInfoDensN K W u x y) := Real.exp_le_exp.mpr hcond.2.le
        rw [hexp, le_div_iff₀ hpy_pos] at hle
        have hmul : ((dmcComp K W).power n).trans u y ≤ Real.exp (-τ) * (W.power n).trans x y := by
          have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-τ)).le
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
          exact this
        have hkx_nn := (K.power n).nonneg u x
        nlinarith [mul_le_mul_of_nonneg_left hmul hkx_nn]
      · push Not at hpy
        obtain ⟨i0, hi0⟩ := hpy
        have hpy0 : (dmcComp K W).trans (u i0) (y i0) = 0 :=
          le_antisymm hi0 ((dmcComp K W).nonneg _ _)
        have hprod0 : ((dmcComp K W).power n).trans u y = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) hpy0
        rw [hprod0, mul_zero]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg ((K.power n).nonneg u x) ((W.power n).nonneg x y))
    · rw [if_neg hcond]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg ((K.power n).nonneg u x) ((W.power n).nonneg x y))
  have hsum1 : (∑ x : Fin n → X, ∑ y : Fin n → Y, (K.power n).trans u x * (W.power n).trans x y) = 1 := by
    simp_rw [← Finset.mul_sum, (W.power n).sum_one, mul_one, (K.power n).sum_one]
  rwa [hsum1, mul_one] at h1

end InfoDensity

/-! ## Two-Layer Deterministic Superposition Random-Coding Existence -/

section SuperpositionEngine

variable {U X Y1 Y2 Z : Type*} [Fintype U] [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Space of deterministic superposition codebooks: cloud centers `U^n(m2, κ)` and
    satellites `X^n(m1, m2, κ)`. -/
abbrev SuperCB (U X : Type*) (n M1 M2 KS : ℕ) :=
  ((Fin M2 × Fin KS) → (Fin n → U)) × ((Fin M1 × Fin M2 × Fin KS) → (Fin n → X))

/-- Random-codebook probability distribution: clouds i.i.d. `P_U^{⊗ n}`, satellites
    conditionally independent `K^{⊗ n}(· | U^n(m2, κ))`. -/
noncomputable def superCBDist (PU : ProbDist U) (K : DMC U X) (n M1 M2 KS : ℕ) :
    ProbDist (SuperCB U X n M1 M2 KS) where
  pmf cb :=
    (∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (cb.1 t)) *
    (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (cb.1 (a.2.1, a.2.2)) (cb.2 a))
  nonneg cb := mul_nonneg
    (Finset.prod_nonneg fun t _ => (Bridge.iidDist PU n).nonneg _)
    (Finset.prod_nonneg fun a _ => (K.power n).nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hsat : ∀ uc : (Fin M2 × Fin KS) → (Fin n → U),
        (∑ xc : (Fin M1 × Fin M2 × Fin KS) → (Fin n → X),
          ∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a)) = 1 := by
      intro uc
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun a _ => (K.power n).sum_one _
    simp_rw [hsat, mul_one, ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun t _ => (Bridge.iidDist PU n).sum_one

/-- Threshold decoder for cloud index `m2 : Fin M2` given `(y, s)` and cloud codebook `uc`. -/
noncomputable def cloudDecoder {Y : Type*} [Fintype Y]
    (PU : ProbDist U) (W : DMC U Y) {n M2 KS : ℕ} (hM2 : 0 < M2) (τ2 : ℝ)
    (uc : (Fin M2 × Fin KS) → (Fin n → U)) (ys : (Fin n → Y) × Fin KS) : Fin M2 :=
  let cands := Finset.univ.filter fun m2 : Fin M2 =>
    (∀ i : Fin n, 0 < W.trans (uc (m2, ys.2) i) (ys.1 i)) ∧ τ2 < infoDensN PU W (uc (m2, ys.2)) ys.1
  if h : cands.Nonempty then
    Finset.min' cands h
  else ⟨0, hM2⟩

/-- Two-stage threshold decoder for Receiver 1: first decodes `m2`, then decodes `m1`
    using conditional information density `ι(X^n; Y_1^n | U^n)`. -/
noncomputable def satDecoder
    (PU : ProbDist U) (K : DMC U X) (W1 : DMC X Y1) {n M1 M2 KS : ℕ}
    (hM1 : 0 < M1) (hM2 : 0 < M2) (τ1 τ2 : ℝ)
    (cb : SuperCB U X n M1 M2 KS) (ys : (Fin n → Y1) × Fin KS) : Fin M1 :=
  let m2hat := cloudDecoder PU (dmcComp K W1) hM2 τ2 cb.1 ys
  let cands := Finset.univ.filter fun m1 : Fin M1 =>
    (∀ i : Fin n, 0 < W1.trans (cb.2 (m1, m2hat, ys.2) i) (ys.1 i)) ∧
      τ1 < condInfoDensN K W1 (cb.1 (m2hat, ys.2)) (cb.2 (m1, m2hat, ys.2)) ys.1
  if h : cands.Nonempty then
    Finset.min' cands h
  else ⟨0, hM1⟩

/-- Deterministic broadcast code induced by a codebook `cb : SuperCB U X n M1 M2 KS`
    with uniform shared key of size `KS`. -/
noncomputable def superCBToDetCode
    (PU : ProbDist U) (K : DMC U X) (W1 : DMC X Y1) (W2 : DMC X Y2)
    {n M1 M2 KS : ℕ} (hM1 : 0 < M1) (hM2 : 0 < M2) (hKS : 0 < KS) (τ1 τ2 : ℝ)
    (cb : SuperCB U X n M1 M2 KS) : DetBCCode X Y1 Y2 n where
  M1 := M1
  M2 := M2
  KS := KS
  hM1 := hM1
  hM2 := hM2
  hKS := hKS
  keyDist := @ProbDist.uniform (Fin KS) _ ⟨⟨0, hKS⟩⟩
  encFun := cb.2
  dec1 := satDecoder PU K W1 hM1 hM2 τ1 τ2 cb
  dec2 := cloudDecoder PU (dmcComp K W2) hM2 τ2 cb.1

/-- Marginal of `superCBDist` on a single cloud-satellite pair `(uc (m2, s), xc (m1, m2, s))`. -/
lemma superCBDist_single_marginal (PU : ProbDist U) (K : DMC U X) {n M1 M2 KS : ℕ}
    (m1 : Fin M1) (m2 : Fin M2) (s : Fin KS) (f : (Fin n → U) → (Fin n → X) → ℝ) :
    (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb * f (cb.1 (m2, s)) (cb.2 (m1, m2, s))) =
      ∑ u : Fin n → U, ∑ x : Fin n → X, (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * f u x := by
  simp only [superCBDist]
  rw [Fintype.sum_prod_type]
  -- Integrate out all satellites except `(m1, m2, s)` first, then all clouds except `(m2, s)`
  have hsat : ∀ uc : (Fin M2 × Fin KS) → (Fin n → U),
      (∑ xc : (Fin M1 × Fin M2 × Fin KS) → (Fin n → X),
        (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a)) *
          f (uc (m2, s)) (xc (m1, m2, s))) =
      ∑ x : Fin n → X, (K.power n).trans (uc (m2, s)) x * f (uc (m2, s)) x := by
    intro uc
    let a0 : Fin M1 × Fin M2 × Fin KS := (m1, m2, s)
    have hprod : ∀ xc : (Fin M1 × Fin M2 × Fin KS) → (Fin n → X),
        (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a)) *
          f (uc (m2, s)) (xc a0) =
        ∏ a : Fin M1 × Fin M2 × Fin KS,
          if a = a0 then (K.power n).trans (uc (m2, s)) (xc a) * f (uc (m2, s)) (xc a)
          else (K.power n).trans (uc (a.2.1, a.2.2)) (xc a) := by
      intro xc
      have h1 := (Finset.mul_prod_erase Finset.univ
        (fun a : Fin M1 × Fin M2 × Fin KS => (K.power n).trans (uc (a.2.1, a.2.2)) (xc a))
        (Finset.mem_univ a0)).symm
      have h2 := (Finset.mul_prod_erase Finset.univ
        (fun a : Fin M1 × Fin M2 × Fin KS =>
          if a = a0 then (K.power n).trans (uc (m2, s)) (xc a) * f (uc (m2, s)) (xc a)
          else (K.power n).trans (uc (a.2.1, a.2.2)) (xc a))
        (Finset.mem_univ a0)).symm
      have hrest : (∏ a ∈ Finset.univ.erase a0,
          if a = a0 then (K.power n).trans (uc (m2, s)) (xc a) * f (uc (m2, s)) (xc a)
          else (K.power n).trans (uc (a.2.1, a.2.2)) (xc a)) =
          ∏ a ∈ Finset.univ.erase a0, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a) :=
        Finset.prod_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]
      rw [h1, h2, hrest]; simp only [↓reduceIte, a0]; ring
    rw [Finset.sum_congr rfl fun xc _ => hprod xc]
    rw [← Fintype.prod_sum (fun (a : Fin M1 × Fin M2 × Fin KS) (x : Fin n → X) =>
      if a = a0 then (K.power n).trans (uc (m2, s)) x * f (uc (m2, s)) x
      else (K.power n).trans (uc (a.2.1, a.2.2)) x)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
    have hrest1 : (∏ a ∈ Finset.univ.erase a0, ∑ x : Fin n → X,
        if a = a0 then (K.power n).trans (uc (m2, s)) x * f (uc (m2, s)) x
        else (K.power n).trans (uc (a.2.1, a.2.2)) x) = 1 :=
      Finset.prod_eq_one fun a ha => by simp [Finset.ne_of_mem_erase ha, (K.power n).sum_one]
    rw [hrest1, mul_one]; simp
  have h1 : ∀ uc : (Fin M2 × Fin KS) → (Fin n → U),
      (∑ xc : (Fin M1 × Fin M2 × Fin KS) → (Fin n → X),
        ((∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (uc t)) *
         (∏ a : Fin M1 × Fin M2 × Fin KS, (K.power n).trans (uc (a.2.1, a.2.2)) (xc a))) *
          f (uc (m2, s)) (xc (m1, m2, s))) =
      (∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (uc t)) *
        ∑ x : Fin n → X, (K.power n).trans (uc (m2, s)) x * f (uc (m2, s)) x := by
    intro uc
    simp_rw [mul_assoc, ← Finset.mul_sum, hsat uc]
  simp_rw [h1]
  -- Now integrate out all clouds except `t0 = (m2, s)`
  let t0 : Fin M2 × Fin KS := (m2, s)
  have hprod_u : ∀ uc : (Fin M2 × Fin KS) → (Fin n → U),
      (∏ t : Fin M2 × Fin KS, (Bridge.iidDist PU n).pmf (uc t)) *
        (∑ x : Fin n → X, (K.power n).trans (uc t0) x * f (uc t0) x) =
      ∏ t : Fin M2 × Fin KS,
        if t = t0 then (Bridge.iidDist PU n).pmf (uc t) *
          (∑ x : Fin n → X, (K.power n).trans (uc t) x * f (uc t) x)
        else (Bridge.iidDist PU n).pmf (uc t) := by
    intro uc
    have h1' := (Finset.mul_prod_erase Finset.univ
      (fun t : Fin M2 × Fin KS => (Bridge.iidDist PU n).pmf (uc t)) (Finset.mem_univ t0)).symm
    have h2' := (Finset.mul_prod_erase Finset.univ
      (fun t : Fin M2 × Fin KS =>
        if t = t0 then (Bridge.iidDist PU n).pmf (uc t) *
          (∑ x : Fin n → X, (K.power n).trans (uc t) x * f (uc t) x)
        else (Bridge.iidDist PU n).pmf (uc t))
      (Finset.mem_univ t0)).symm
    have hrest : (∏ t ∈ Finset.univ.erase t0,
        if t = t0 then (Bridge.iidDist PU n).pmf (uc t) *
          (∑ x : Fin n → X, (K.power n).trans (uc t) x * f (uc t) x)
        else (Bridge.iidDist PU n).pmf (uc t)) =
        ∏ t ∈ Finset.univ.erase t0, (Bridge.iidDist PU n).pmf (uc t) :=
      Finset.prod_congr rfl fun t ht => by simp [Finset.ne_of_mem_erase ht]
    rw [h1', h2', hrest]; simp only [↓reduceIte]; ring
  rw [Finset.sum_congr rfl fun uc _ => hprod_u uc]
  rw [← Fintype.prod_sum (fun (t : Fin M2 × Fin KS) (u : Fin n → U) =>
    if t = t0 then (Bridge.iidDist PU n).pmf u *
      (∑ x : Fin n → X, (K.power n).trans u x * f u x)
    else (Bridge.iidDist PU n).pmf u)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t0)]
  have hrest1 : (∏ t ∈ Finset.univ.erase t0, ∑ u : Fin n → U,
      if t = t0 then (Bridge.iidDist PU n).pmf u *
        (∑ x : Fin n → X, (K.power n).trans u x * f u x)
      else (Bridge.iidDist PU n).pmf u) = 1 :=
    Finset.prod_eq_one fun t ht => by simp [Finset.ne_of_mem_erase ht, (Bridge.iidDist PU n).sum_one]
  rw [hrest1, mul_one]
  simp only [↓reduceIte]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Average induced warden distribution over `superCBDist` equals `P_Z^{⊗ n}` identically. -/
lemma superCBDist_avg_output (PU : ProbDist U) (K : DMC U X) (W1 : DMC X Y1) (W2 : DMC X Y2)
    (WZ : DMC X Z) {n M1 M2 KS : ℕ} (hM1 : 0 < M1) (hM2 : 0 < M2) (hKS : 0 < KS)
    (τ1 τ2 : ℝ) (z : Fin n → Z) :
    (∑ cb : SuperCB U X n M1 M2 KS,
      (superCBDist PU K n M1 M2 KS).pmf cb *
        ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z) =
      (Bridge.iidDist (outDist WZ (outDist K PU)) n).pmf z := by
  have hM1p : (0 : ℝ) < (M1 : ℝ) := Nat.cast_pos.mpr hM1
  have hM2p : (0 : ℝ) < (M2 : ℝ) := Nat.cast_pos.mpr hM2
  have hKSp : (0 : ℝ) < (KS : ℝ) := Nat.cast_pos.mpr hKS
  -- Expand `(outputDist WZ).pmf z` as the uniform average of `(WZ.power n).trans (cb.2 a) z`
  have hout : ∀ cb : SuperCB U X n M1 M2 KS,
      ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z =
        (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) *
          ∑ a : Fin M1 × Fin M2 × Fin KS, (WZ.power n).trans (cb.2 a) z := by
    intro cb
    have hcard : ∀ (k : ℕ), (Fintype.card (Fin k) : ℝ) = (k : ℝ) := fun k => by simp
    change (∑ w : Fin n → X,
        (∑ a : Fin M1 × Fin M2 × Fin KS,
          (1 / (Fintype.card (Fin M1) : ℝ) * (1 / (Fintype.card (Fin M2) : ℝ) * (1 / (Fintype.card (Fin KS) : ℝ)))) *
            (if w = cb.2 a then (1 : ℝ) else 0)) * (WZ.power n).trans w z) = _
    simp only [hcard]
    have hcollapse : ∀ w : Fin n → X,
        (∑ a : Fin M1 × Fin M2 × Fin KS,
          (1 / (M1 : ℝ) * (1 / (M2 : ℝ) * (1 / (KS : ℝ)))) * (if w = cb.2 a then 1 else 0)) *
          (WZ.power n).trans w z =
        ∑ a : Fin M1 × Fin M2 × Fin KS,
          if w = cb.2 a then (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))) * (WZ.power n).trans w z else 0 := by
      intro w
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    simp_rw [hcollapse]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (cb.2 a)]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hout, mul_left_comm _ (1 / ((M1 : ℝ) * (M2 : ℝ) * (KS : ℝ))), ← Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have heach : ∀ a : Fin M1 × Fin M2 × Fin KS,
      (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb * (WZ.power n).trans (cb.2 a) z) =
        (Bridge.iidDist (outDist WZ (outDist K PU)) n).pmf z := by
    rintro ⟨m1, m2, s⟩
    rw [superCBDist_single_marginal PU K m1 m2 s (fun _ x => (WZ.power n).trans x z)]
    have h1 : ∀ u : Fin n → U, ∀ x : Fin n → X,
        (Bridge.iidDist PU n).pmf u * (K.power n).trans u x * (WZ.power n).trans x z =
          ∏ i : Fin n, (PU.pmf (u i) * K.trans (u i) (x i) * WZ.trans (x i) (z i)) := by
      intro u x
      simp only [Bridge.iidDist, DMC.power, Finset.prod_mul_distrib]
    simp_rw [h1]
    have hinner : ∀ u : Fin n → U,
        (∑ x : Fin n → X, ∏ i : Fin n, PU.pmf (u i) * K.trans (u i) (x i) * WZ.trans (x i) (z i)) =
          ∏ i : Fin n, ∑ x : X, PU.pmf (u i) * K.trans (u i) x * WZ.trans x (z i) := fun u =>
      (Fintype.prod_sum (fun (i : Fin n) (x : X) => PU.pmf (u i) * K.trans (u i) x * WZ.trans x (z i))).symm
    simp_rw [hinner]
    rw [← Fintype.prod_sum (fun (i : Fin n) (u : U) => ∑ x : X, PU.pmf u * K.trans u x * WZ.trans x (z i))]
    simp only [Bridge.iidDist]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [outDist_pmf, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hsum_eq : (∑ a : Fin M1 × Fin M2 × Fin KS,
      ∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb * (WZ.power n).trans (cb.2 a) z) =
      ∑ _a : Fin M1 × Fin M2 × Fin KS, (Bridge.iidDist (outDist WZ (outDist K PU)) n).pmf z :=
    Finset.sum_congr rfl fun a _ => heach a
  simp_rw [← Finset.mul_sum]
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hM1p.ne', hM2p.ne', hKSp.ne']

/-- Exact KL identity: `E_{cb}[D(R_{cb} ‖ Q_0^{⊗ n})] = E_{cb}[D(R_{cb} ‖ P_Z^{⊗ n})] + n D(P_Z ‖ Q_0)`. -/
lemma superCBDist_kl_decomp (PU : ProbDist U) (K : DMC U X) (W1 : DMC X Y1) (W2 : DMC X Y2)
    (WZ : DMC X Z) (x0 : X) (hac : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0))
    {n M1 M2 KS : ℕ} (hM1 : 0 < M1) (hM2 : 0 < M2) (hKS : 0 < KS) (τ1 τ2 : ℝ) :
    let PZ := outDist WZ (outDist K PU)
    (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
      klNats ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ)
        (Bridge.iidDist (dmcRow WZ x0) n)) =
    (∑ cb : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb *
      klNats ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ)
        (Bridge.iidDist PZ n)) +
      (n : ℝ) * klNats PZ (dmcRow WZ x0) := by
  intro PZ
  -- First, `klNats (iidDist PZ n) (iidDist Q0 n) = n * klNats PZ Q0`.
  have hiid_kl : klNats (Bridge.iidDist PZ n) (Bridge.iidDist (dmcRow WZ x0) n) =
      (n : ℝ) * klNats PZ (dmcRow WZ x0) := by
    have hac_PZ : AbsCont PZ (dmcRow WZ x0) := fun z hz => by
      simp only [PZ, outDist_pmf]
      exact Finset.sum_eq_zero fun x _ => by rw [show WZ.trans x z = 0 from hac x z hz, mul_zero]
    rw [klNats_eq_sum, klNats_eq_sum]
    have hlog_split : ∀ z : Fin n → Z,
        (if (Bridge.iidDist PZ n).pmf z ≤ 0 then 0
         else (Bridge.iidDist PZ n).pmf z * Real.log ((Bridge.iidDist PZ n).pmf z / (Bridge.iidDist (dmcRow WZ x0) n).pmf z)) =
        ∑ i : Fin n, (Bridge.iidDist PZ n).pmf z *
          (if PZ.pmf (z i) ≤ 0 then 0 else Real.log (PZ.pmf (z i) / WZ.trans x0 (z i))) := by
      intro z
      by_cases hz : (Bridge.iidDist PZ n).pmf z ≤ 0
      · have hz0 : (Bridge.iidDist PZ n).pmf z = 0 := le_antisymm hz ((Bridge.iidDist PZ n).nonneg z)
        simp [hz, hz0]
      · push Not at hz
        rw [if_neg (not_le.mpr hz)]
        have hpos : ∀ i : Fin n, 0 < PZ.pmf (z i) := fun i => by
          by_contra h; push Not at h
          have h0 : PZ.pmf (z i) = 0 := le_antisymm h (PZ.nonneg _)
          have hp0 : (Bridge.iidDist PZ n).pmf z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
          linarith
        have hqpos : ∀ i : Fin n, 0 < WZ.trans x0 (z i) := fun i => by
          by_contra h; push Not at h
          have h0 : WZ.trans x0 (z i) = 0 := le_antisymm h (WZ.nonneg _ _)
          linarith [hpos i, hac_PZ (z i) h0]
        rw [← Finset.mul_sum]
        congr 1
        have hdiv : (Bridge.iidDist PZ n).pmf z / (Bridge.iidDist (dmcRow WZ x0) n).pmf z =
            ∏ i : Fin n, (PZ.pmf (z i) / WZ.trans x0 (z i)) := by
          simp only [Bridge.iidDist, dmcRow, Finset.prod_div_distrib]
        rw [hdiv, Real.log_prod fun i _ => (div_pos (hpos i) (hqpos i)).ne']
        refine Finset.sum_congr rfl fun i _ => by rw [if_neg (not_le.mpr (hpos i))]
    simp_rw [hlog_split]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin n,
        (∑ z : Fin n → Z, (Bridge.iidDist PZ n).pmf z *
          if PZ.pmf (z i) ≤ 0 then 0 else Real.log (PZ.pmf (z i) / WZ.trans x0 (z i))) =
        ∑ a : Z, if PZ.pmf a ≤ 0 then 0 else PZ.pmf a * Real.log (PZ.pmf a / (dmcRow WZ x0).pmf a) := by
      intro i
      have h1 : (∑ z : Fin n → Z, (Bridge.iidDist PZ n).pmf z *
          if PZ.pmf (z i) ≤ 0 then 0 else Real.log (PZ.pmf (z i) / WZ.trans x0 (z i))) =
          ∑ z : Fin n → Z, ∏ j : Fin n,
            if j = i then (if PZ.pmf (z j) ≤ 0 then 0 else PZ.pmf (z j) * Real.log (PZ.pmf (z j) / WZ.trans x0 (z j)))
            else PZ.pmf (z j) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have h2 := (Finset.mul_prod_erase Finset.univ (fun j => PZ.pmf (z j)) (Finset.mem_univ i)).symm
        have h3 := (Finset.mul_prod_erase Finset.univ
          (fun j => if j = i then (if PZ.pmf (z j) ≤ 0 then 0 else PZ.pmf (z j) * Real.log (PZ.pmf (z j) / WZ.trans x0 (z j)))
                    else PZ.pmf (z j)) (Finset.mem_univ i)).symm
        have hrest : (∏ j ∈ Finset.univ.erase i,
            if j = i then (if PZ.pmf (z j) ≤ 0 then 0 else PZ.pmf (z j) * Real.log (PZ.pmf (z j) / WZ.trans x0 (z j)))
            else PZ.pmf (z j)) = ∏ j ∈ Finset.univ.erase i, PZ.pmf (z j) :=
          Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        change (∏ j : Fin n, PZ.pmf (z j)) * _ = _
        rw [h2, h3, hrest]; simp only [↓reduceIte]
        split_ifs <;> ring
      rw [h1, ← Fintype.prod_sum (fun (j : Fin n) (a : Z) =>
        if j = i then (if PZ.pmf a ≤ 0 then 0 else PZ.pmf a * Real.log (PZ.pmf a / WZ.trans x0 a))
        else PZ.pmf a)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest1 : (∏ j ∈ Finset.univ.erase i, ∑ a : Z,
          if j = i then (if PZ.pmf a ≤ 0 then 0 else PZ.pmf a * Real.log (PZ.pmf a / WZ.trans x0 a))
          else PZ.pmf a) = 1 :=
        Finset.prod_eq_one fun j hj => by simp [Finset.ne_of_mem_erase hj, PZ.sum_one]
      rw [hrest1, mul_one]; simp [dmcRow]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hiid_kl]
  -- Now prove `E[klNats R_cb Q0^n] - E[klNats R_cb PZ^n] = klNats PZ^n Q0^n` using `E[R_cb] = PZ^n`.
  have havg := superCBDist_avg_output (n := n) PU K W1 W2 WZ hM1 hM2 hKS τ1 τ2
  have hdiff : ∀ cb : SuperCB U X n M1 M2 KS,
      (superCBDist PU K n M1 M2 KS).pmf cb *
        klNats ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ)
          (Bridge.iidDist (dmcRow WZ x0) n) =
      (superCBDist PU K n M1 M2 KS).pmf cb *
        klNats ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ)
          (Bridge.iidDist PZ n) +
      ∑ z : Fin n → Z,
        (superCBDist PU K n M1 M2 KS).pmf cb *
          ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z *
          (if (Bridge.iidDist PZ n).pmf z ≤ 0 then 0
           else Real.log ((Bridge.iidDist PZ n).pmf z / (Bridge.iidDist (dmcRow WZ x0) n).pmf z)) := by
    intro cb
    by_cases hcb : (superCBDist PU K n M1 M2 KS).pmf cb ≤ 0
    · have h0 : (superCBDist PU K n M1 M2 KS).pmf cb = 0 :=
        le_antisymm hcb ((superCBDist PU K n M1 M2 KS).nonneg cb)
      simp [h0]
    · push Not at hcb
      rw [klNats_eq_sum, klNats_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      set r := ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ).pmf z
      by_cases hr : r ≤ 0
      · have hr0 : r = 0 := le_antisymm hr ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb).toStoch.outputDist WZ |>.nonneg z)
        simp [hr, hr0]
      · push Not at hr
        have hpz_pos : 0 < (Bridge.iidDist PZ n).pmf z := by
          rw [← havg z]
          calc (0 : ℝ) < (superCBDist PU K n M1 M2 KS).pmf cb * r := mul_pos hcb hr
            _ ≤ ∑ cb' : SuperCB U X n M1 M2 KS, (superCBDist PU K n M1 M2 KS).pmf cb' *
                  ((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb').toStoch.outputDist WZ).pmf z :=
                Finset.single_le_sum (fun cb' _ => mul_nonneg ((superCBDist PU K n M1 M2 KS).nonneg cb')
                  (((superCBToDetCode PU K W1 W2 hM1 hM2 hKS τ1 τ2 cb').toStoch.outputDist WZ).nonneg z))
                  (Finset.mem_univ cb)
        have hq0_pos : 0 < (Bridge.iidDist (dmcRow WZ x0) n).pmf z := by
          by_contra h; push Not at h
          have h0 : (Bridge.iidDist (dmcRow WZ x0) n).pmf z = 0 :=
            le_antisymm h ((Bridge.iidDist (dmcRow WZ x0) n).nonneg z)
          change (∏ i : Fin n, WZ.trans x0 (z i)) = 0 at h0
          obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp h0
          have hpz0 : PZ.pmf (z i0) = 0 := by
            simp only [PZ, outDist_pmf]
            exact Finset.sum_eq_zero fun x _ => by rw [show WZ.trans x (z i0) = 0 from hac x (z i0) hi0, mul_zero]
          have : (Bridge.iidDist PZ n).pmf z = 0 := Finset.prod_eq_zero (Finset.mem_univ i0) hpz0
          linarith
        simp only [not_le.mpr hr, not_le.mpr hpz_pos, ↓reduceIte]
        have hlog : Real.log (r / (Bridge.iidDist (dmcRow WZ x0) n).pmf z) =
            Real.log (r / (Bridge.iidDist PZ n).pmf z) +
            Real.log ((Bridge.iidDist PZ n).pmf z / (Bridge.iidDist (dmcRow WZ x0) n).pmf z) := by
          rw [← Real.log_mul (div_pos hr hpz_pos).ne' (div_pos hpz_pos hq0_pos).ne']
          congr 1; field_simp [hpz_pos.ne', hq0_pos.ne']
        rw [hlog]; ring
  simp_rw [hdiff]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm, klNats_eq_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul, havg z]
  split_ifs <;> ring

end SuperpositionEngine

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
