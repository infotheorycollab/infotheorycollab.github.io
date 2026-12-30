import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.GVCenter
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellTail
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SphereDerivative
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.UniformRivals
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.EnsembleAffinity

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {m k : ℕ} {p d : ℝ}

def nearestHit (x y : Word m) (X : Fin k → Word m) : ℝ := by
  classical
  exact if ∃ j, wordWeight (mismatch y (X j)) ≤ wordWeight (mismatch y x) then 1 else 0

theorem ball_mass (hd : 0 < d ∧ d < 1/2) (w : ℝ) :
    ∑ u : Word m, ((2:ℝ)^m)⁻¹ * (if wordWeight u ≤ w then (1:ℝ) else 0) ≤
      exp (-(m:ℝ)*gvRate d + (w-m*d)*gvSlope d) := by
  let C := exp (-(m:ℝ)*gvRate d + (w-m*d)*gvSlope d)
  have h₀ : 0 < 1-d := by linarith [hd.2]
  calc
    _ ≤ ∑ u : Word m, rowProduct (1-d) d u*C := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hu := row_pos h₀ hd.1 u
      split
      next h =>
        rw [mul_one,word_change ⟨hd.1,by linarith [hd.2]⟩ u]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (sub_le_sub_right h _) (slope_positive hd).le))) hu.le
      next => rw [mul_zero]; exact (mul_pos hu (exp_pos _)).le
    _ = C := by rw [← Finset.sum_mul,row_mass,one_mul]

theorem nearest_mass (hd : 0 < d ∧ d < 1/2) (x y : Word m) (k : ℕ) :
    (∑ X : Fin k → Word m, listMass m k*nearestHit x y X) ≤
      min 1 (k*exp (-(m:ℝ)*gvRate d + (wordWeight (mismatch y x)-m*d)*gvSlope d)) := by
  classical
  let f := fun u : Word m =>
    if wordWeight u ≤ wordWeight (mismatch y x) then (1:ℝ) else 0
  have hf (u) : 0 ≤ f u := by unfold f; split <;> norm_num
  have he (X : Fin k → Word m) :
      nearestHit x y X ≤ ∑ j, f (mismatch y (X j)) := by
    unfold nearestHit
    split
    next h =>
      obtain ⟨j,hj⟩ := h
      simpa only [f,if_pos hj] using (Finset.single_le_sum
        (f:=fun a => f (mismatch y (X a))) (fun a _ => hf _) (Finset.mem_univ j))
    next => exact Finset.sum_nonneg fun _ _ => hf _
  refine le_min ?_ ?_
  · rw [← uniform_list_mass m k]
    refine Finset.sum_le_sum fun X _ => mul_le_of_le_one_right
      (by unfold listMass; positivity) ?_
    unfold nearestHit
    split <;> norm_num
  calc
    _ ≤ ∑ X : Fin k → Word m, listMass m k*(∑ j, f (mismatch y (X j))) :=
      Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (he X) (by unfold listMass; positivity)
    _ = (k:ℝ) * (∑ u, ((2:ℝ)^m)⁻¹*f u) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [uniform_mismatch y _ f]
      simp [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ball_mass hd _) (by positivity)

theorem high_change (hp : 0 < p ∧ p < 1/2) (hd : 0 < d ∧ d < 1/2) (u : Word m) :
    rowProduct (1-p) p u * exp ((wordWeight u-m*d)*(gvSlope p-gvSlope d)) =
      exp (-(m:ℝ)*bernCost d p)*rowProduct (1-d) d u := by
  have h₀ : 0 < 1-p := by linarith [hp.2]
  have h₁ : 0 < 1-d := by linarith [hd.2]
  have hu := row_pos h₀ hp.1 u
  have hv := row_pos h₁ hd.1 u
  apply log_injOn_pos (Set.mem_Ioi.mpr (mul_pos hu (exp_pos _)))
    (Set.mem_Ioi.mpr (mul_pos (exp_pos _) hv))
  rw [log_mul hu.ne' (exp_pos _).ne',log_mul (exp_pos _).ne' hv.ne',log_exp,log_exp,
    row_log h₀ hp.1,row_log h₁ hd.1]
  unfold bernCost gvSlope
  rw [log_div hp.1.ne' h₀.ne',log_div hd.1.ne' h₁.ne',log_div h₀.ne' hp.1.ne',
    log_div h₁.ne' hd.1.ne']
  ring

theorem high_tilt (hp : 0 < p ∧ p < 1/2) (hd : p < d ∧ d < 1/2)
    (hcrit : gvSlope p ≤ 2*gvSlope d) (hk : k ≤ 2*exp (m*gvRate d)) (x y : Word m) :
    rowProduct (1-p) p (mismatch y x) *
      (∑ X : Fin k → Word m, listMass m k*nearestHit x y X) ≤
      2*exp (-(m:ℝ)*bernCost d p)*rowProduct (1-d) d (mismatch y x) := by
  have hd₀ : 0 < d ∧ d < 1/2 := ⟨hp.1.trans hd.1,hd.2⟩
  let w := wordWeight (mismatch y x) - m*d
  rw [mul_assoc (2:ℝ),← high_change hp hd₀,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((nearest_mass hd₀ x y k).trans ?_)
    (row_pos (by linarith [hp.2]) hp.1 _).le
  rcases le_total 0 w with h|h
  · refine (min_le_left _ _).trans ?_
    have h₀ := one_le_exp_iff.mpr
      (mul_nonneg h (sub_nonneg.mpr (slope_strict hp.1 hd.1 hd.2).le))
    linarith only [h₀]
  · refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans ?_)
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      have he := mul_le_mul_of_nonpos_left (show gvSlope p-gvSlope d ≤ gvSlope d by linarith) h
      unfold w at he
      linarith only [he])) (by norm_num)

end
open Lean Elab Command in
run_cmd do
  for result in #[``ball_mass,``nearest_mass,``high_change,``high_tilt] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
variable {m k : ℕ} {p d : ℝ}

theorem row_mismatch (p : ℝ) (x y : Word m) :
    rowProduct (1-p) p (mismatch y x) = wordKernel p x y := by
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold mismatch
  cases x t <;> cases y t <;> simp

def nearestRisk (p : ℝ) (Y : Fin (k+1) → Word m) (i : Fin (k+1)) :=
  ∑ y, wordKernel p (Y i) y * nearestHit (Y i) y (Y ∘ i.succAbove)

theorem nearest_decoder (hp : 0 < p ∧ p < 1/2) (q : ℝ) (Y : Fin (k+1) → Word m) :
    noisyMinError p q m (k+1) ≤ 1/((k+1:ℕ):ℝ)*∑ i, nearestRisk p Y i := by
  classical
  have he (y : Word m) := Finset.exists_min_image Finset.univ
    (fun i => wordWeight (mismatch y (Y i))) Finset.univ_nonempty
  choose D _ hD using he
  let E : FeedbackEncoder (k+1) m := fun t i _ => Y i t
  refine (noisyMin_le_code (seedEncoder E (fun _ => false)) D).trans ?_
  rw [noisyAvgError_seed]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun y _ => ?_) (by positivity)
  change (if D y ≠ i then wordKernel p (Y i) y else 0) ≤ _
  unfold nearestHit
  split
  next h =>
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq h
    rw [if_pos (by exact ⟨j,by simpa [hj] using hD y i (Finset.mem_univ _)⟩),mul_one]
  next =>
    exact mul_nonneg (word_nonneg ⟨hp.1.le,by linarith [hp.2]⟩ _ _)
      (by split <;> norm_num)

theorem conditional_nearest (hp : 0 < p ∧ p < 1/2) (hd : p < d ∧ d < 1/2)
    (hcrit : gvSlope p ≤ 2*gvSlope d) (hk : k ≤ 2*exp (m*gvRate d))
    (x : Word m) (i : Fin (k+1)) :
    ∑ X : Fin k → Word m, listMass m k*nearestRisk p (Fin.insertNth i x X) i ≤
      2*exp (-(m:ℝ)*bernCost d p) := by
  have he (X : Fin k → Word m) : Fin.insertNth i x X ∘ i.succAbove = X := by
    funext j
    simp
  simp only [nearestRisk,Fin.insertNth_apply_same,he,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ y, 2*exp (-(m:ℝ)*bernCost d p)*wordKernel d x y := by
      refine Finset.sum_le_sum fun y _ => ?_
      simp_rw [mul_left_comm (listMass m k) (wordKernel p x y),← Finset.mul_sum]
      simpa only [row_mismatch,← Finset.mul_sum] using high_tilt hp hd hcrit hk x y
    _ = _ := by rw [← Finset.mul_sum,word_mass,mul_one]

theorem high_rate_code (hp : 0 < p ∧ p < 1/2) (hd : p < d ∧ d < 1/2)
    (hcrit : gvSlope p ≤ 2*gvSlope d) (hk : k ≤ 2*exp (m*gvRate d)) (q : ℝ) :
    noisyMinError p q m (k+1) ≤ 2*exp (-(m:ℝ)*bernCost d p) := by
  let B := 2*exp (-(m:ℝ)*bernCost d p)
  have he (i : Fin (k+1)) : iidMean (fun Y : Fin (k+1) → Word m => nearestRisk p Y i) ≤ B := by
    unfold iidMean
    rw [condition_one i]
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun x _ =>
      mul_le_mul_of_nonneg_left (conditional_nearest hp hd hcrit hk x i)
        (show 0 ≤ ((2:ℝ)^m)⁻¹ by positivity))).trans_eq ?_
    rw [← Finset.sum_mul,uniform_word_mass,one_mul]
  have h := iid_mono (fun Y : Fin (k+1) → Word m => nearest_decoder hp q Y)
  rw [iid_const,iid_mul,iid_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => he i)) (by positivity)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 1/((k+1:ℕ):ℝ)*(((k+1:ℕ):ℝ)*B) = B
  field_simp

end
open Lean Elab Command in
run_cmd do
  for result in #[``nearest_decoder,``conditional_nearest,``high_rate_code,``row_mismatch] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
