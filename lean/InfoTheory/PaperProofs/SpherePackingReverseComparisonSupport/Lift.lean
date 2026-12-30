import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Density

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Metric MeasureTheory

variable {n : ℕ} {r s : ℝ}

def lift (x : E n) : H n := WithLp.toLp 2 (√(1-‖x‖^2),x)

theorem lift_unit {x : E n} (hx : ‖x‖ ≤ 1) : lift x ∈ sphere (0:H n) 1 := by
  rw [mem_sphere, dist_zero_right, ← sq_eq_sq₀ (by positivity) zero_le_one,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖√(1-‖x‖^2)‖^2 + ‖x‖^2 = 1^2
  rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by nlinarith [norm_nonneg x])]
  ring

theorem lift_expands (x y : E n) : dist x y ≤ dist (lift x) (lift y) := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem lift_count (hr : 0 < r) (hs : 0 < s)
    (S : Finset (E n)) (hS : Sep r (S : Set (E n))) (x : E n) :
    countAt S (ball 0 (r/s)) x ≤ M n s := by
  classical
  let T := hits S (ball 0 (r/s)) x
  let f := fun y => lift ((s/r) • (y-x))
  have hsep (y : E n) (hy : y ∈ T) (z : E n) (hz : z ∈ T) (hne : y ≠ z) :
      2*s ≤ dist (f y) (f z) := by
    apply le_trans _ (lift_expands _ _)
    have he := hS (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1 hne
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hs hr), ← dist_eq_norm]
    exact (show 2*s = s/r*(2*r) by field_simp).trans_le
      (mul_le_mul_of_nonneg_left he (by positivity))
  have hi : Set.InjOn f T := by
    intro y hy z hz he
    by_contra hn
    have hh := hsep _ hy _ hz hn
    rw [he, dist_self] at hh
    linarith
  have hu : (↑(T.image f) : Set (H n)) ⊆ sphere 0 1 := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    have hh := (Finset.mem_filter.mp hz).2
    rw [mem_ball, dist_zero_right] at hh
    apply lift_unit
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs hr)]
    exact (mul_le_mul_of_nonneg_left hh.le (by positivity : 0 ≤ s/r)).trans_eq (by field_simp)
  have ht : Sep s (T.image f : Set (H n)) := by
    intro y hy z hz hn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact hsep _ hu _ hw (fun h => hn (congrArg f h))
  have hh := count_le (isCompact_sphere _ _) hs hu ht
  rw [Finset.card_image_of_injOn hi] at hh
  change (T.card : ℝ) ≤ (maxCount (sphere (0:H n) 1) s : ℝ)
  exact_mod_cast hh

theorem forward_delta [NeZero n] (hs : 0 < s) :
    Delta n ≤ s^n * (M n s : ℝ) := by
  apply csSup_le
  · exact ⟨_,∅,1,one_pos,by simp [Sep], trivial,rfl⟩
  rintro _ ⟨C,r,hr,hsep,_,rfl⟩
  have h := div_pos hr hs
  have hv := v_pos n
  have he := volume_ball n (0:E n) h.le
  have hu : 0 < volume.real (ball (0:E n) (r/s)) := by rw [he]; positivity
  apply (density_upper hr hsep measurableSet_ball measure_ball_lt_top.ne hu h
    (fun z hz => by rw [mem_ball, dist_zero_right] at hz; exact hz.le)
    (lift_count hr hs)).trans
  rw [he, div_pow]
  apply le_of_eq
  field_simp

theorem Delta_nonneg [NeZero n] : 0 ≤ Delta n :=
  (density_interval (∅:Set (E n)) 1).1.trans
    (le_csSup (densities_bdd _) ⟨∅,1,one_pos,by simp [Sep],trivial,rfl⟩)

theorem forward [NeZero n] (hs : 0 < s) : D n ≤ B n s := by
  have hu := Real.rpow_le_rpow Delta_nonneg (forward_delta (n:=n) hs)
    (by positivity : 0 ≤ (n⁻¹:ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast hs.le
    (NeZero.ne n)] at hu
  exact hu

open Lean in
run_cmd do
  for result in [``lift_unit, ``lift_expands, ``lift_count, ``forward_delta, ``Delta_nonneg, ``forward] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
