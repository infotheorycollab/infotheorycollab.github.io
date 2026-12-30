import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapeSlope
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapeEquality
/-! The single-edge expansion uses a supporting line and exponential
envelope, so no uniform Taylor expansion at the boundary is required. -/
open Real Set Filter Topology Asymptotics
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section
set_option linter.deprecated false

variable {q : ℕ} {x t : ℝ} (hq : 3 ≤ q)
include hq

theorem R_exp_lower (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    1 - ell q x * t ≤ R q 0 (exp (-t)) x := by
  have low := mul_pos (exp_pos (-t)) hx.1
  have high : exp (-t)*x < x := mul_lt_of_lt_one_left hx.1 (exp_lt_one_iff.mpr (by linarith))
  have sub : Icc (exp (-t)*x) x ⊆ Ico (0:ℝ) 1 :=
    fun _ hz => ⟨low.le.trans hz.1,hz.2.trans_lt hx.2⟩
  have mono : StrictMonoOn (deriv (F q)) (Icc (exp (-t)*x) x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun y hy => (F_second hq (sub hy)).continuousAt.continuousWithinAt)
    intro y hy
    have u := sub (interior_subset hy)
    rw [(F_second hq u).deriv]
    have a := sub_pos.mpr (q_gt (show 2 ≤ q by omega))
    have := u.1
    exact div_pos a (mul_pos (by positivity) (sub_pos.mpr u.2))
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope (F q) high (F_continuous q).continuousOn
    (fun z hz => (F_slope hq (sub (Ioo_subset_Icc_self hz))).differentiableAt.differentiableWithinAt)
  have h := mono (Ioo_subset_Icc_self hy) (right_mem_Icc.mpr high.le) hy.2
  rw [he,div_lt_iff₀ (sub_pos.mpr high)] at h
  have pos := F_pos_unit hq ⟨hx.1,hx.2.le⟩
  have dx := (lt_div_iff₀ pos).mp (ell_gt_one hq hx)
  have bd := mul_le_mul_of_nonneg_right (add_one_le_exp (-t))
    (by linarith : 0 ≤ x * deriv (F q) x)
  rw [R_original hx.1.ne',ell]
  simp only [zero_mul,zero_div,add_zero]
  field_simp
  linarith only [h,bd,congrArg (F q) (mul_comm x (exp (-t)))]

omit hq in
theorem pathR_no_continuation (q : ℕ) (c t x : ℝ) : pathR q c 0 t x = R q c t x := by
  rw [pathR,tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

theorem single_edge_sandwich (ht : 0 < t) :
    1 - gamma q*t ≤ maxR q 0 0 (exp (-t)) ∧
      maxR q 0 0 (exp (-t)) ≤ exp (-gamma q*t) := by
  have d := unit_domain hq (show exp (-t) ∈ Icc (0:ℝ) 1 from
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩)
  constructor
  · obtain ⟨x,hx,eq⟩ := gamma_attained hq
    have h := pathR_le_maxR hq le_rfl le_rfl zero_lt_one d (Ioo_subset_Icc_self hx)
    rw [pathR_no_continuation] at h
    rw [← eq]
    exact (R_exp_lower hq ht hx).trans h
  · obtain ⟨x,hx,eq⟩ := maxR_attained hq le_rfl le_rfl zero_lt_one d
    rw [← eq,pathR_no_continuation]
    exact R_exp_le hq ht.le hx

theorem single_edge_error (ht : 0 < t) (ht' : t < 1/4) :
    0 ≤ 1/maxR q 0 0 (exp (-t)) - (1 + gamma q*t) ∧
    1/maxR q 0 0 (exp (-t)) - (1 + gamma q*t) ≤ 2*(gamma q)^2*t^2 := by
  obtain ⟨l,u⟩ := single_edge_sandwich hq ht
  have b := (gamma_bounds hq).2
  have small : gamma q*t < 1/2 := by nlinarith
  have pos : 0 < 1-gamma q*t := by linarith
  constructor
  · rw [sub_nonneg]
    calc
      _ ≤ exp (gamma q*t) := by rw [add_comm]; exact add_one_le_exp _
      _ = 1 / exp (-gamma q*t) := by rw [neg_mul,exp_neg,one_div,inv_inv]
      _ ≤ _ := one_div_le_one_div_of_le (pos.trans_le l) u
  · apply sub_le_iff_le_add.mpr
    apply le_trans (one_div_le_one_div_of_le pos l)
    rw [div_le_iff₀ pos]
    nlinarith [mul_nonneg (sq_nonneg (gamma q*t)) (show 0 ≤ 1-2*(gamma q*t) by linarith)]

theorem single_edge_expansion :
    (fun t => 1/maxR q 0 0 (exp (-t)) - (1 + gamma q*t)) =O[𝓝[>] 0]
      (fun t : ℝ => t^2) := by
  apply IsBigO.of_bound (2*(gamma q)^2)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)] with t ht
  obtain ⟨l,u⟩ := single_edge_error hq ht.1 ht.2
  rwa [Real.norm_of_nonneg l, Real.norm_of_nonneg (sq_nonneg _)]

/-- The KL contraction coefficient with a uniform reference measure. -/
def singleKL (q : ℕ) (t : ℝ) :=
  sSup ((fun P => hybrid 0 (potts t P) / hybrid 0 P) ''
    {P ∈ stdSimplex ℝ (Fin q) | P ≠ fun _ => 1 / (q:ℝ)})

theorem singleKL_eq (ht : t ∈ Ico (-1 / (q-1:ℝ)) 1) (hne : t ≠ 0) :
    singleKL q t = maxR q 0 0 t := by
  have pos : 0 ≤ cSym q := by
    have qa := sub_pos.mpr (q_gt (show 2 ≤ q by omega))
    have hb : 0 ≤ (q:ℝ)*log q - q + 1 := by
      linarith [Real.self_sub_one_le_mul_log (Nat.cast_nonneg (α := ℝ) q)]
    unfold cSym alphaKL
    positivity
  have e (P : Fin q → ℝ) : pathD 0 0 t P = hybrid 0 (potts t P) := by
    rw [pathD,tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  have h := (oneHeavy hq le_rfl pos le_rfl zero_lt_one ht hne).1
  unfold ratios at h
  simp_rw [e] at h
  exact h

theorem singleKL_expansion :
    (fun t => 1/singleKL q (exp (-t)) - (1 + gamma q*t)) =O[𝓝[>] 0]
      (fun t : ℝ => t^2) := by
  apply IsBigO.of_bound (2*(gamma q)^2)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)] with t ht
  have u := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1)
  have d := unit_domain hq ⟨(exp_pos _).le,u.le⟩
  rw [singleKL_eq hq ⟨d.1,u⟩ (exp_pos _).ne']
  obtain ⟨l,v⟩ := single_edge_error hq ht.1 ht.2
  rwa [Real.norm_of_nonneg l, Real.norm_of_nonneg (sq_nonneg _)]

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

open Lean InfoTheory.PaperProofs.SbmAssortativeSubksCrossing in
run_cmd do
  for n in #[``single_edge_expansion,``singleKL_expansion] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
