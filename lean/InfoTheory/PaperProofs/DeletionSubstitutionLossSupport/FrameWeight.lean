import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Framing
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Conflict
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory InfoTheory.Bridge Real Filter Topology
variable {α β : Type} [Fintype α] [Fintype β]
variable {n m h : ℕ} {ρ q : ℝ}
noncomputable section

def taper (μ : ℝ) (c j : ℕ) := exp (-|(j:ℝ)-c|/μ)

theorem taper_step {μ : ℝ} (hμ : 0 < μ) :
    (1+μ)*exp (-1/μ) ≤ μ := by
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (1/μ)) hμ.le
  rw [mul_add,mul_one,mul_one_div_cancel hμ.ne'] at ht
  linarith

theorem taper_sum {μ : ℝ} (hμ : 0 < μ) (N c : ℕ) :
    ∑ j ∈ Finset.range N, taper μ c j ≤ 2*(1+μ) - (1+μ)*taper μ c 0 := by
  have ht := taper_step hμ
  induction N generalizing c with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    have hc : taper μ c 0 ≤ 1 := exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hμ.le)
    nlinarith
  | succ N ih =>
    rw [Finset.sum_range_succ']
    cases c with
    | zero =>
      have he (j : ℕ) : taper μ 0 (j+1) = exp (-1/μ) * taper μ 0 j := by
        simp only [taper,Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero,
          abs_of_nonneg (show 0 ≤ (j:ℝ)+1 by positivity),abs_of_nonneg (show 0 ≤ (j:ℝ) by positivity),← exp_add]
        congr 1
        ring
      have hz : taper μ 0 0 = 1 := by simp [taper]
      simp_rw [he,← Finset.mul_sum,hz]
      have hu := ih 0
      rw [hz] at hu
      linarith [mul_le_mul_of_nonneg_left hu (exp_pos (-1/μ)).le]
    | succ c =>
      have he (j : ℕ) : taper μ (c+1) (j+1) = taper μ c j := by
        simp [taper]
      have hs : taper μ (c+1) 0 = exp (-1/μ) * taper μ c 0 := by
        simp only [taper,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (show 0 ≤ (c:ℝ) by positivity),abs_of_nonneg (show 0 ≤ (c:ℝ)+1 by positivity),
          Nat.cast_add,Nat.cast_one,← exp_add]
        congr 1
        ring
      simp_rw [he,hs]
      have hp : 0 ≤ taper μ c 0 := (exp_pos _).le
      have h' : (2+μ)*exp (-1/μ) ≤ 1+μ := by
        have hz := exp_le_one_iff.mpr (show -1/μ ≤ 0 by
          exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hμ.le)
        linarith
      linarith [mul_le_mul_of_nonneg_right h' hp,ih c]

def prefixWeight (μ : ℝ) (c j : ℕ) := taper μ c j / (2*(1+μ))

theorem prefixWeight_pos {μ : ℝ} (hμ : 0 < μ) (c j : ℕ) : 0 < prefixWeight μ c j :=
  div_pos (exp_pos _) (by positivity)

theorem prefixWeight_sum {μ : ℝ} (hμ : 0 < μ) (N c : ℕ) :
    ∑ j ∈ Finset.range N, prefixWeight μ c j ≤ 1 := by
  unfold prefixWeight
  rw [← Finset.sum_div,div_le_one (by positivity)]
  exact (taper_sum hμ N c).trans (sub_le_self _ (mul_nonneg (by positivity) (exp_pos _).le))

variable [NeZero h]
theorem disp_error (r : Fin h) (k : ℕ) {F : ℝ} (hF : 0 ≤ F) :
    |(disp r k:ℝ)-⌊F/h⌋₊| ≤ 2+|(k:ℝ)-F|/h := by
  have hh : 0 < (h:ℝ) := Nat.cast_pos.mpr (NeZero.pos h)
  have hh' : 0 ≤ F/h := div_nonneg hF hh.le
  have hf := Nat.floor_le hh'
  have hc := Nat.lt_floor_add_one (F/h)
  have h₁ : (disp r k:ℝ) ≤ 1+(k:ℝ)/h := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hh,sub_mul,one_mul]
    have he : h*disp r k ≤ h+k := (Nat.mul_div_le _ _).trans (Nat.add_le_add r.isLt.le le_rfl)
    have he' : (h:ℝ)*disp r k ≤ h+k := by exact_mod_cast he
    linarith
  have h₂ : (k:ℝ)/h ≤ (disp r k:ℝ)+1 := by
    rw [div_le_iff₀ hh]
    have hs := disp_end r k
    have ht : k ≤ (disp r k+1)*h := by
      rw [add_mul,one_mul,mul_comm]
      have hn := (r+⟨k%h,Nat.mod_lt _ (NeZero.pos h)⟩ : Fin h).isLt
      omega
    exact_mod_cast ht
  rw [show |(k:ℝ)-F|/h = |(k:ℝ)/h-F/h| by rw [← sub_div,abs_div,abs_of_pos hh]]
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((k:ℝ)/h-F/h),neg_le_abs ((k:ℝ)/h-F/h)]

theorem prefix_log_bound (hq : q ∈ Interior) {μ R : ℝ} (hR : 0 < R)
    (hv : (n:ℝ)*q*(1-q) ≤ R^2) (hμ : 2+R/h ≤ μ) (r : Fin h) :
    -(log (2*exp 1*(1+μ))) ≤
    ∑ u, (masks hq n).pmf u *
      log (prefixWeight μ ⌊n*q/h⌋₊ (disp r (count u))) := by
  have hh : 0 < (h:ℝ) := Nat.cast_pos.mpr (NeZero.pos h)
  have hp : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have ht := count_deviation hq n hR hv
  have he := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
    mul_le_mul_of_nonneg_left (disp_error r (count u) (F := n*q) (mul_nonneg (by positivity) hq.1.le))
      ((masks hq n).nonneg u))
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul,
    ← mul_div_assoc,← Finset.sum_div] at he
  have hu := he.trans ((add_le_add le_rfl (div_le_div_of_nonneg_right ht hh.le)).trans hμ)
  have hb := (div_le_one hp).mpr hu
  have hl (c j) : log (prefixWeight μ c j) =
      -(|(j:ℝ)-c|/μ) - log (2*(1+μ)) := by
    rw [prefixWeight,taper,log_div (exp_pos _).ne' (by positivity),log_exp,neg_div]
  simp only [hl,mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    ← Finset.sum_mul,ProbDist.sum_one,one_mul,← mul_div_assoc,← Finset.sum_div]
  rw [show 2*exp 1*(1+μ) = 2*(1+μ)*exp 1 by ring,
    log_mul (by positivity) (exp_pos _).ne',log_exp]
  linarith

end

run_cmd do
  for result in #[``taper_step, ``taper_sum, ``prefixWeight_pos, ``prefixWeight_sum, ``disp_error, ``prefix_log_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
