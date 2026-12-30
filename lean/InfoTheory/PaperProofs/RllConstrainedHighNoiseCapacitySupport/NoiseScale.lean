import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BecWeights

/-! An explicit high-noise window. Set r=t^(1/6) and round both the
optimal real cell length and r^(-5) upwards. The larger cell only
reduces the bias term and adds at most Jr² to the scaled pair cost. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

def biasOpt (J : ℝ) := (J/2)^(1/3:ℝ)

lemma biasOpt_bounds (J : ℝ) (hl : 27/256 ≤ J) (hu : J ≤ 1/4) :
    3/8 ≤ biasOpt J ∧ biasOpt J ≤ 1/2 ∧ (biasOpt J)^3 = J/2 ∧
      profileC J = 3/2*(biasOpt J)^2 := by
  have hj : 0 ≤ J/2 := by linarith
  have h0 : 0 ≤ biasOpt J := Real.rpow_nonneg hj _
  have he : (biasOpt J)^3 = J/2 := by
    unfold biasOpt
    rw [← Real.rpow_mul_natCast hj]
    norm_num
  refine ⟨?_,?_,he,?_⟩
  · apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 3/8) h0 (by decide : 3 ≠ 0)).mp
    linarith
  · apply (pow_le_pow_iff_left₀ h0 (by norm_num : (0:ℝ) ≤ 1/2) (by decide : 3 ≠ 0)).mp
    linarith
  unfold profileC biasOpt
  rw [← Real.rpow_mul_natCast hj]
  norm_num

/-- Decimal prefixes of the two exact constants in Theorem 1. -/
lemma profileC_decimals :
    0.315740 < profileC (Real.log 2-1/2) ∧ profileC (Real.log 2-1/2) < 0.315741 ∧
    0.286178 < profileC (1/6) ∧ profileC (1/6) < 0.286179 := by
  have aux (J l u : ℝ) (hl : 27/256 ≤ J) (hu : J ≤ 1/4)
      (ha : l^3 < 27/32*J^2) (hb : 27/32*J^2 < u^3) :
      l < profileC J ∧ profileC J < u := by
    obtain ⟨_,_,h,e⟩ := biasOpt_bounds J hl hu
    have he : (profileC J)^3 = 27/32*J^2 := by
      rw [e]
      calc
        _ = 27/8*((biasOpt J)^3)^2 := by ring
        _ = _ := by rw [h]; ring
    rw [← he] at ha hb
    exact ⟨(Odd.strictMono_pow (show Odd 3 from ⟨1,rfl⟩)).lt_iff_lt.mp ha,
      (Odd.strictMono_pow (show Odd 3 from ⟨1,rfl⟩)).lt_iff_lt.mp hb⟩
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  obtain ⟨h1,h2⟩ := aux (Real.log 2-1/2) 0.315740 0.315741 profile_bec.lower
    profile_bec.upper
    (by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.6931471803-1/2)
                        (sub_le_sub hlo.le (le_refl (1/2))) 2])
    (by linarith only [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ Real.log 2-1/2)
                        (sub_le_sub hhi.le (le_refl (1/2))) 2])
  exact ⟨h1,h2,aux (1/6) _ _ profile_bsc.lower profile_bsc.upper (by norm_num) (by norm_num)⟩

def cellWidth (n : ℕ) (r : ℝ) := ((n:ℝ)+1)*r^2

def blockWidth (T : ℕ) (r : ℝ) := (T:ℝ)*r^5

structure NoiseWindow (J r : ℝ) (n T : ℕ) : Prop where
  positive : 0 < r
  small : r ≤ 1/6
  size : 0 < n
  time : 0 < T
  left : 1 ≤ cellWidth n r
  right : cellWidth n r ≤ 2
  lower : 1 ≤ blockWidth T r
  upper : blockWidth T r ≤ 2
  leading : (cellWidth n r)⁻¹^2/8 + cellWidth n r*J ≤ profileC J + r

lemma noise_window {J r : ℝ} (hl : 27/256 ≤ J) (hu : J ≤ 1/4)
    (hr : 0 < r) (hs : r ≤ 1/6) :
    ∃ n T, NoiseWindow J r n T := by
  obtain ⟨ha,hb,hc,hd⟩ := biasOpt_bounds J hl hu
  let a := biasOpt J
  have hp : 0 < a := by unfold a; linarith
  let L := ⌈1/(2*a*r^2)⌉₊
  let T := ⌈1/r^5⌉₊
  have h1 : 1 ≤ 2*a*((L:ℝ)*r^2) := by
    have h := (div_le_iff₀ (by positivity : 0 < 2*a*r^2)).mp
      (show 1/(2*a*r^2) ≤ (L:ℝ) from Nat.le_ceil _)
    linarith only [h]
  have h2 : (L:ℝ)*r^2 ≤ 1/(2*a) + r^2 := by
    have h : (L:ℝ) ≤ 1/(2*a*r^2)+1 := (Nat.ceil_lt_add_one (by positivity)).le
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg r)).trans_eq ?_
    field_simp
  have h3 : 1 ≤ (L:ℝ)*r^2 := by
    refine h1.trans ?_
    exact mul_le_of_le_one_left (by positivity) (by unfold a; linarith)
  have hr2 : r^2 ≤ r := by nlinarith
  have h4 : (L:ℝ)*r^2 ≤ 2 := by
    have h : 1/(2*a) ≤ 4/3 := by
      rw [div_le_iff₀ (by positivity)]
      unfold a
      linarith
    linarith
  have hL : 1 < L := by
    by_contra! he
    have h : (L:ℝ) ≤ 1 := by exact_mod_cast he
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg r)]
  have h5 : 1 ≤ (T:ℝ)*r^5 :=
    (div_le_iff₀ (by positivity : 0 < r^5)).mp (Nat.le_ceil _)
  have h6 : (T:ℝ)*r^5 ≤ 2 := by
    have h : (T:ℝ) ≤ 1/r^5+1 := (Nat.ceil_lt_add_one (by positivity)).le
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r^5)).trans ?_
    rw [add_mul,div_mul_cancel₀ _ (by positivity : r^5 ≠ 0),one_mul]
    linarith [pow_le_one₀ hr.le (by linarith : r ≤ 1) (n := 5)]
  have hw : cellWidth (L-1) r = (L:ℝ)*r^2 := by
    unfold cellWidth
    rw [Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one,sub_add_cancel]
  refine ⟨L-1,T,hr,hs,by omega,?_,by rw [hw]; exact h3,by rw [hw]; exact h4,h5,h6,?_⟩
  · exact Nat.ceil_pos.mpr (by positivity)
  rw [hw,hd]
  have hi : ((L:ℝ)*r^2)⁻¹ ≤ 2*a := by
    rw [← one_div,div_le_iff₀ (by linarith : 0 < (L:ℝ)*r^2)]
    exact h1
  have hj : 0 ≤ J := by linarith
  have he : 1/(2*a)*J = a^2 := by
    rw [show J = 2*a^3 by unfold a; linarith only [hc]]
    field_simp
  have h7 := pow_le_pow_left₀ (by positivity) hi 2
  change _ ≤ 3/2*a^2+r
  linarith only [h7,he,mul_le_mul_of_nonneg_right h2 hj,
    mul_le_of_le_one_right (sq_nonneg r) (show J ≤ 1 by linarith),hr2]

lemma NoiseWindow.scale {J r : ℝ} {n T : ℕ} (w : NoiseWindow J r n T) :
    3*(T:ℝ)*r^6 ≤ 1 ∧ r^6 ≤ (T:ℝ)*r^11 := by
  have hr := w.positive
  have h1 := mul_le_mul_of_nonneg_right w.upper hr.le
  have h2 := mul_le_mul_of_nonneg_right w.lower (by positivity : 0 ≤ r^6)
  unfold blockWidth at h1 h2
  constructor
  · linarith only [h1,w.small]
  · linarith only [h2]

end
run_cmd do
  for result in #[``biasOpt_bounds, ``profileC_decimals, ``noise_window, ``NoiseWindow.scale] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
