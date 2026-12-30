import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Extinction probability and total progeny of the branching process in which every
vertex has a Poisson number of hyperedges, each with `k` new vertices. -/

open Filter Topology Set

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

/-- Roots in `[0, 1]` of the extinction equation `x = exp (-s (1 - x^k))`. -/
def extinctionRoots (k : ℕ) (s : ℝ) : Set ℝ :=
  {x | x ∈ Icc (0 : ℝ) 1 ∧ x = Real.exp (-(s * (1 - x ^ k)))}

/-- The smallest root of the extinction equation. -/
noncomputable def extinctionProb (k : ℕ) (s : ℝ) : ℝ := sInf (extinctionRoots k s)

theorem extinctionProb_isLeast (k : ℕ) (s : ℝ) :
    IsLeast (extinctionRoots k s) (extinctionProb k s) := by
  have hc : IsCompact (extinctionRoots k s) := by
    refine isCompact_Icc.inter_right (t := {x : ℝ | x = Real.exp (-(s * (1 - x ^ k)))})
      (isClosed_eq continuous_id (by fun_prop))
  have hne : (extinctionRoots k s).Nonempty := ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩
  exact ⟨hc.sInf_mem hne, fun x hx => csInf_le hc.bddBelow hx⟩

theorem extinctionProb_mem (k : ℕ) (s : ℝ) :
    0 < extinctionProb k s ∧ extinctionProb k s ≤ 1 := by
  have h := (extinctionProb_isLeast k s).1
  refine ⟨?_, h.1.2⟩
  rw [h.2]; exact Real.exp_pos _

theorem extinctionProb_eq (k : ℕ) (s : ℝ) :
    extinctionProb k s = Real.exp (-(s * (1 - extinctionProb k s ^ k))) :=
  (extinctionProb_isLeast k s).1.2

/-- No root below one when the branching process is subcritical or critical. -/
theorem lt_exp_of_subcritical {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : (k : ℝ) * s ≤ 1) {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) : x < Real.exp (-(s * (1 - x ^ k))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hy : 0 < x ^ k := pow_pos hx k
  have hy1 : x ^ k < 1 := pow_lt_one₀ hx.le hx1 (by omega)
  have h := Real.log_lt_sub_one_of_pos hy hy1.ne
  rw [Real.log_pow] at h
  have h2 : (k : ℝ) * s * (1 - x ^ k) ≤ 1 * (1 - x ^ k) :=
    mul_le_mul_of_nonneg_right hs (by linarith)
  have h3 : (k : ℝ) * Real.log x < k * (-(s * (1 - x ^ k))) := by linarith
  have h4 := lt_of_mul_lt_mul_left h3 hk'.le
  calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ < _ := Real.exp_lt_exp.mpr h4

theorem extinctionProb_subcritical {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : (k : ℝ) * s ≤ 1) :
    extinctionProb k s = 1 := by
  obtain ⟨h0, h1⟩ := extinctionProb_mem k s
  by_contra h
  have h2 := lt_exp_of_subcritical hk hs h0 (lt_of_le_of_ne h1 h)
  exact h2.ne (extinctionProb_eq k s)

/-- The component-entropy factor `κ(s, d) = u - (k / d) s u^d` with `k = d - 1`. -/
noncomputable def componentFactor (d : ℕ) (s : ℝ) : ℝ :=
  extinctionProb (d - 1) s -
    ((d - 1 : ℕ) : ℝ) / d * s * extinctionProb (d - 1) s ^ d

/-- `t` is the law of the total progeny (restricted to finite values) of the branching process
started from one vertex in which each vertex independently has `Pois s` hyperedges and each
hyperedge has `k` further vertices. Conditioning on the hyperedges at the root gives the
functional equation of the generating function, which determines `t`. -/
structure IsTotalProgeny (k : ℕ) (s : ℝ) (t : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ t j
  summable : Summable t
  gen : ∀ z ∈ Icc (0 : ℝ) 1, ∑' j, t j * z ^ j = z * Real.exp (s * ((∑' j, t j * z ^ j) ^ k - 1))

namespace IsTotalProgeny

variable {k : ℕ} {s : ℝ} {t : ℕ → ℝ}

/-- Generating function. -/
noncomputable def F (t : ℕ → ℝ) (z : ℝ) : ℝ := ∑' j, t j * z ^ j

theorem norm_le (h : IsTotalProgeny k s t) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    ‖t j * z ^ j‖ ≤ t j := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nonneg j) (pow_nonneg hz.1 j))]
  exact mul_le_of_le_one_right (h.nonneg j) (pow_le_one₀ hz.1 hz.2)

theorem continuousOn_F (h : IsTotalProgeny k s t) : ContinuousOn (F t) (Icc 0 1) :=
  continuousOn_tsum (fun _ => by fun_prop) h.summable fun j _ hz => h.norm_le hz j

theorem F_zero (h : IsTotalProgeny k s t) : F t 0 = 0 := by
  have := h.gen 0 (by simp)
  rw [zero_mul] at this
  exact this

theorem t_zero (h : IsTotalProgeny k s t) : t 0 = 0 := by
  have h1 := h.F_zero
  unfold F at h1
  rw [tsum_eq_single 0 (fun j hj => by simp [hj])] at h1
  simpa using h1

theorem F_nonneg (h : IsTotalProgeny k s t) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ F t z :=
  tsum_nonneg fun j => mul_nonneg (h.nonneg j) (pow_nonneg hz j)

theorem F_mono (h : IsTotalProgeny k s t) {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) (hw : w ≤ 1) :
    F t z ≤ F t w := by
  have hs (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : Summable fun j => t j * y ^ j :=
    Summable.of_norm_bounded h.summable fun j => h.norm_le hy j
  exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hz hzw j) (h.nonneg j)) (hs z ⟨hz, hzw.trans hw⟩) (hs w ⟨hz.trans hzw, hw⟩)

/-- The total mass is the extinction probability. -/
theorem tsum_eq (hs0 : 0 ≤ s) (h : IsTotalProgeny k s t) : ∑' j, t j = extinctionProb k s := by
  have h1 : F t 1 = ∑' j, t j := by simp [F]
  rw [← h1]
  obtain ⟨hu0, hu1⟩ := extinctionProb_mem k s
  set u := extinctionProb k s
  have hF1 : F t 1 = Real.exp (s * (F t 1 ^ k - 1)) := by
    have := h.gen 1 (by simp)
    rwa [one_mul] at this
  have hle : F t 1 ≤ u := by
    by_contra hlt
    push Not at hlt
    obtain ⟨z, hz, hzu⟩ := intermediate_value_Icc (zero_le_one' ℝ) h.continuousOn_F
      ⟨by rw [h.F_zero]; exact hu0.le, hlt.le⟩
    have h2 := h.gen z hz
    change F t z = z * Real.exp (s * (F t z ^ k - 1)) at h2
    have h3 : Real.exp (s * (u ^ k - 1)) = u := by
      refine Eq.trans ?_ (extinctionProb_eq k s).symm
      congr 1; ring
    rw [hzu, h3] at h2
    have hz1 : z = 1 := by
      have : (z - 1) * u = 0 := by linarith
      rcases mul_eq_zero.mp this with h4 | h4
      · linarith
      · exact absurd h4 hu0.ne'
    rw [hz1] at hzu
    exact hlt.ne' hzu
  have hF0 : 0 < F t 1 := by rw [hF1]; exact Real.exp_pos _
  refine le_antisymm hle ((extinctionProb_isLeast k s).2 ⟨⟨hF0.le, hle.trans hu1⟩, ?_⟩)
  conv_lhs => rw [hF1]
  congr 1; ring

theorem hasDerivAt_F (h : IsTotalProgeny k s t) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (F t) (∑' j, t j * (j * z ^ (j - 1))) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz.2
  have hr0 : 0 < r := hz.1.trans hzr
  have hsum : Summable fun j : ℕ => t j * ((j : ℝ) * r ^ (j - 1)) := by
    have hB : ∀ j, t j ≤ ∑' i, t i := fun j => h.summable.le_tsum j fun i _ => h.nonneg i
    have h1 : Summable fun j : ℕ => (∑' i, t i) * ((j : ℝ) * r ^ j / r) := by
      refine Summable.mul_left _ (Summable.div_const ?_ _)
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
        (by rwa [Real.norm_eq_abs, abs_of_pos hr0])
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (h.nonneg j) (by positivity)) (fun j => ?_) h1
    refine mul_le_mul (hB j) (le_of_eq ?_) (by positivity) (tsum_nonneg h.nonneg)
    rcases j with _ | j
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; field_simp
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo 0 r) (y₀ := z) hsum isOpen_Ioo
    isPreconnected_Ioo (g := fun j y => t j * y ^ j)
    (g' := fun j y => t j * ((j : ℝ) * y ^ (j - 1))) (fun j y _ => (hasDerivAt_pow j y).const_mul _)
    (fun j y hy => ?_) ⟨hz.1, hzr⟩ ?_ ⟨hz.1, hzr⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nonneg j)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy.1.le _)))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy.1.le hy.2.le _) (Nat.cast_nonneg _)) (h.nonneg j)
  · exact Summable.of_norm_bounded h.summable fun j => h.norm_le ⟨hz.1.le, hz.2.le⟩ j

/-- Integrated generating function. -/
noncomputable def Phi (t : ℕ → ℝ) (z : ℝ) : ℝ := ∑' j : ℕ, t j / j * z ^ j

theorem Phi_term_norm (h : IsTotalProgeny k s t) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    ‖t j / j * z ^ j‖ ≤ t j := by
  have h1 : 0 ≤ t j / j := div_nonneg (h.nonneg j) (Nat.cast_nonneg _)
  have h2 : t j / j ≤ t j := by
    rcases j with _ | j
    · simpa using h.nonneg 0
    · refine div_le_self (h.nonneg _) ?_
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (pow_nonneg hz.1 j))]
  exact (mul_le_of_le_one_right h1 (pow_le_one₀ hz.1 hz.2)).trans h2

theorem hasDerivAt_Phi (h : IsTotalProgeny k s t) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (Phi t) (F t z / z) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz.2
  have hr0 : 0 < r := hz.1.trans hzr
  have hval : F t z / z = ∑' j, t j * z ^ (j - 1) := by
    unfold F
    rw [← tsum_div_const]
    refine tsum_congr fun j => ?_
    rcases j with _ | j
    · simp [h.t_zero]
    · rw [Nat.add_sub_cancel, pow_succ]; field_simp [hz.1.ne']
  rw [hval]
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo 0 1) (y₀ := z) h.summable isOpen_Ioo
    isPreconnected_Ioo (g := fun j y => t j / j * y ^ j)
    (g' := fun j y => t j * y ^ (j - 1)) (fun j y _ => ?_) (fun j y hy => ?_) hz ?_ hz
  · rcases j with _ | j
    · simpa [h.t_zero] using hasDerivAt_const y (0 : ℝ)
    · have h1 := (hasDerivAt_pow (j + 1) y).const_mul (t (j + 1) / ((j + 1 : ℕ) : ℝ))
      convert h1 using 1
      have : (((j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.nonneg j) (pow_nonneg hy.1.le _))]
    exact mul_le_of_le_one_right (h.nonneg j) (pow_le_one₀ hy.1.le hy.2.le)
  · exact Summable.of_norm_bounded h.summable fun j => h.Phi_term_norm ⟨hz.1.le, hz.2.le⟩ j

/-- **Progeny integral.** `∑ P(T = j) / j = u - (k / (k + 1)) s u^(k+1)`. -/
theorem tsum_div (hs0 : 0 ≤ s) (h : IsTotalProgeny k s t) :
    ∑' j : ℕ, t j / j = extinctionProb k s -
      (k : ℝ) / ((k + 1 : ℕ) : ℝ) * s * extinctionProb k s ^ (k + 1) := by
  let f (z : ℝ) : ℝ := Phi t z - (F t z - (k : ℝ) / ((k + 1 : ℕ) : ℝ) * s * F t z ^ (k + 1))
  have hcont : ContinuousOn f (Icc 0 1) := by
    have h1 : ContinuousOn (Phi t) (Icc 0 1) :=
      continuousOn_tsum (fun _ => by fun_prop) h.summable fun j _ hz => h.Phi_term_norm hz j
    exact h1.sub (h.continuousOn_F.sub (ContinuousOn.mul (f := fun _ => (k : ℝ) / ((k + 1 : ℕ) : ℝ) * s)
      (g := fun z => F t z ^ (k + 1)) continuousOn_const (h.continuousOn_F.pow (k + 1))))
  have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 z := by
    intro z hz
    set F' := ∑' j, t j * (j * z ^ (j - 1))
    have hF := h.hasDerivAt_F hz
    have hF2 : HasDerivAt (fun y => y * Real.exp (s * (F t y ^ k - 1)))
        (1 * Real.exp (s * (F t z ^ k - 1)) + z * (Real.exp (s * (F t z ^ k - 1)) *
          (s * (k * F t z ^ (k - 1) * F')))) z :=
      (hasDerivAt_id z).mul (((hF.pow k).sub_const 1).const_mul s).exp
    have hev : F t =ᶠ[𝓝 z] fun y => y * Real.exp (s * (F t y ^ k - 1)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
      exact h.gen y ⟨hy.1.le, hy.2.le⟩
    have huniq := hF.unique (hF2.congr_of_eventuallyEq hev)
    have hz0 := hz.1.ne'
    have hgen : F t z = z * Real.exp (s * (F t z ^ k - 1)) := h.gen z ⟨hz.1.le, hz.2.le⟩
    set E := Real.exp (s * (F t z ^ k - 1))
    have hkey : F t z / z = F' * (1 - k * s * F t z ^ k) := by
      have hE : E = F t z / z := by rw [eq_div_iff hz0, mul_comm]; exact hgen.symm
      have hpow : (k : ℝ) * F t z ^ (k - 1) * F t z = k * F t z ^ k := by
        rcases k with _ | k
        · simp
        · rw [Nat.add_sub_cancel, pow_succ]; ring
      have : F' = E + (k : ℝ) * F t z ^ (k - 1) * (z * E) * s * F' := by linear_combination huniq
      rw [← hgen, hpow, hE] at this
      linarith
    have hd := (h.hasDerivAt_Phi hz).sub (hF.sub ((hF.pow (k + 1)).const_mul
      ((k : ℝ) / ((k + 1 : ℕ) : ℝ) * s)))
    refine hd.congr_deriv ?_
    change F t z / z - (F' - (k : ℝ) / ((k + 1 : ℕ) : ℝ) * s *
      (((k + 1 : ℕ) : ℝ) * F t z ^ (k + 1 - 1) * F')) = 0
    rw [hkey, Nat.add_sub_cancel]
    have : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    generalize (((k + 1 : ℕ) : ℝ)) = K at this ⊢
    field_simp
    ring
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one hcont hderiv
  have h01 : f 1 = f 0 := by linarith
  have hf0 : f 0 = 0 := by
    have hP : Phi t 0 = 0 := by
      unfold Phi
      rw [tsum_eq_single 0 (fun j hj => by simp [hj])]; simp
    simp [f, hP, h.F_zero]
  have hP1 : Phi t 1 = ∑' j : ℕ, t j / j := by simp [Phi]
  have hF1 : F t 1 = extinctionProb k s := by rw [← h.tsum_eq hs0]; simp [F]
  rw [hf0] at h01
  simp only [f, hP1, hF1] at h01
  linarith

theorem tsum_div_eq_componentFactor {d : ℕ} (hd : 1 ≤ d) (hs0 : 0 ≤ s)
    (h : IsTotalProgeny (d - 1) s t) : ∑' j : ℕ, t j / j = componentFactor d s := by
  rw [h.tsum_div hs0, componentFactor, Nat.sub_add_cancel hd]

theorem summable_div (h : IsTotalProgeny k s t) : Summable fun j : ℕ => t j / j :=
  Summable.of_norm_bounded h.summable fun j => by
    simpa using h.Phi_term_norm (z := 1) (by simp) j

end IsTotalProgeny

/-- The deterministic progeny `T = 1` when there are no hyperedges. -/
theorem isTotalProgeny_zero {k : ℕ} : IsTotalProgeny k 0 (fun j => if j = 1 then 1 else 0) where
  nonneg j := by split_ifs <;> norm_num
  summable := summable_of_ne_finset_zero (s := {1}) fun j hj => by
    simp only [Finset.mem_singleton] at hj; simp [hj]
  gen z _ := by
    rw [tsum_eq_single 1 (fun j hj => by simp [hj])]; simp

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
