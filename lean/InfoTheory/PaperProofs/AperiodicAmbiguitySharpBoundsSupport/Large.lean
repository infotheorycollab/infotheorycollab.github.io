module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Cosine

/-! Explicit O(K^(-3/2)) and O(K^(-1)) remainders. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Set MeasureTheory Filter
variable {α x c : ℝ}

theorem cosine_admissible (hx : 0 < x) :
    (∀ t ∈ Icc 0 (width0 x), 0 ≤ mirror (width0 x) (cosine0 x) t) ∧
    0 < ∫ t, mirror (width0 x) (cosine0 x) t ∂cm (width0 x) := by
  have hp := width0_pos hx
  constructor
  · intro t ht
    apply cos_nonneg_of_mem_Icc
    refine ⟨by apply le_trans (show -(π/2) ≤ 0 by linarith [pi_pos]); positivity,?_⟩
    exact (mul_le_mul_of_nonneg_left (show |t-width0 x/2| ≤ width0 x/2 from
      abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (by positivity : 0 ≤ 2/x)).trans_eq (half_phase hx)
  rw [mirror_mass hp (by unfold cosine0;fun_prop),cosine0_eq,
    show 2/x = 2*(π/2)/width0 x by unfold width0;field_simp,
    wave_mass hp (by positivity)]
  simp only [sin_pi_div_two,one_mul,zero_mul,zero_div,add_zero]
  positivity

theorem large_test (ha : α ≤ 1) (hx : 0 < x) (hx' : x ≤ 1)
    (hw : width0 x ≤ α) (hc : 0 < c) (he : c⁻¹ = x^2) :
    2-π/2*x+(3*π^2/16-2)*x^2-x^3 ≤ variational 2 c α := by
  let f := mirror (width0 x) (cosine0 x)
  have hf : Continuous f := by unfold f mirror cosine0;fun_prop
  obtain ⟨hp,hm⟩ := cosine_admissible hx
  let w := window hw hf hp hm
  have hq : c⁻¹ * norm2 α w.w ≤ form α (fullK (shift0 x)) w.w w.w := by
    change c⁻¹ * norm2 α ((Icc 0 (width0 x)).indicator f) ≤
      form α _ ((Icc 0 (width0 x)).indicator f) ((Icc 0 (width0 x)).indicator f)
    have ht := mirrored_form (width0_pos hx) (show Continuous (cosine0 x) by unfold cosine0;fun_prop)
      (shift0 x)
    unfold f
    rw [window_square hw,window_form hw,he,ht.1,ht.2]
    linarith [cos_lower hx hx']
  rw [full_eq ha,norm2_weight,shift0] at hq
  apply le_trans _ (le_ciSup (functional_bdd ha (by decide : 1 ≤ 2) hc) w)
  rw [functional,le_div_iff₀ (J_pos w 1 ha)]
  norm_num [Nat.factorial]
  linarith

def lowerRoot (x : ℝ) := √2 - π/(4*√2)*x - 2*x^2

theorem root_comparison (hx : 0 < x) (hx' : x ≤ 1/8) :
    lowerRoot x ^ 2 ≤ 2-π/2*x+(3*π^2/16-2)*x^2-x^3 := by
  let q := π/(4*√2)
  have hq : 0 < q := by unfold q;positivity
  have hr : 1 < √2 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg 2]
  have hq' : q < 1 := by unfold q;rw [div_lt_iff₀ (by positivity)];linarith [pi_lt_four]
  have he : √2*q = π/4 := by unfold q;field_simp
  have hh : 0 ≤ (3*π^2/16-2) - (q^2-4*√2) - (4*q+1)*x - 4*x^2 := by
    nlinarith [pi_gt_three,sq_nonneg q,mul_le_mul_of_nonneg_right hq'.le hx.le,
      pow_le_pow_left₀ hx.le hx' 2]
  change (√2-q*x-2*x^2)^2 ≤ _
  linarith [mul_nonneg hh (sq_nonneg x),sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    congrArg (fun y => y*x) he]

theorem large_K (ha : 0 < α) (ha' : α ≤ 1) (K : ℕ) [NeZero K]
    (hs : 1/√(K:ℝ) ≤ 1/8) (hw : width0 (1/√(K:ℝ)) ≤ α) :
    let x := 1/√(K:ℝ)
    2-π/2*x+(3*π^2/16-2)*x^2-x^3 ≤ variational 2 K α ∧
    liminfGe (fun n => discrete K n ⌊α*n⌋₊ / √(n:ℝ)) (lowerRoot x) := by
  intro x
  have hK : 0 < (K:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hx : 0 < x := by unfold x;positivity
  have he : (K:ℝ)⁻¹ = x^2 := by unfold x;rw [div_pow,sq_sqrt hK.le];simp
  have hh := large_test ha' hx (hs.trans (by norm_num)) hw hK he
  refine ⟨hh,?_⟩
  intro t ht
  by_cases ht' : t < 0
  · filter_upwards [eventually_gt_atTop 0] with n hn
    let _ : NeZero n := ⟨hn.ne'⟩
    exact ht'.trans_le (div_nonneg (discrete_nonneg _) (sqrt_nonneg _))
  have h₁ : t^2 < variational 2 K α :=
    (pow_lt_pow_left₀ ht (le_of_not_gt ht') (by decide : 2 ≠ 0)).trans_le
      ((root_comparison hx hs).trans hh)
  filter_upwards [fixed_K (K := K) ha ha' _ h₁,eventually_gt_atTop 0] with n hn hn'
  let _ : NeZero n := ⟨hn'.ne'⟩
  apply lt_of_pow_lt_pow_left₀ 2 (div_nonneg (discrete_nonneg _) (sqrt_nonneg _))
  rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]
  exact hn

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
