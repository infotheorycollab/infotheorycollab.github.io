import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.TiltIdentity
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BurnashevInterval
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.IdentificationThreshold

/-! The exact LP1 evaluation rate used in Table IV lies above the
optimized endpoint. A two-argument KL comparison will bound the older root. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real Set
noncomputable section
variable {p x y z : ℝ}

def lpArgument (d : ℝ) := 1/2-sqrt (d*(1-d))
def lpOne (p : ℝ) := binEntropy (lpArgument (shellDistance p))

theorem lp_argument (hx : 0 < x ∧ x < 1/2) :
    0 < lpArgument x ∧ lpArgument x ≤ 1/2 ∧ lpDistance (1/2) (lpArgument x) = x := by
  have hh : 0 ≤ x*(1-x) := mul_nonneg hx.1.le (by linarith [hx.2])
  have h₁ := sq_sqrt hh
  have h₂ := sqrt_nonneg (x*(1-x))
  have h₃ : 0 < 1/2-x := by linarith [hx.2]
  have ht : lpArgument x*(1-lpArgument x) = (1/2-x)^2 := by
    unfold lpArgument
    linarith only [h₁]
  refine ⟨?_,sub_le_self _ h₂,?_⟩
  · unfold lpArgument
    exact sub_pos.mpr (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/2) |>.mpr
      (by nlinarith [sq_pos_of_pos h₃]))
  rw [lpDistance,ht,sqrt_sq h₃.le,div_eq_iff (by positivity)]
  ring

theorem lp_endpoint (hp : 0 < p ∧ p < 1/2) : burnashevRate p ≤ lpOne p := by
  obtain ⟨d,hd,he,hm⟩ := burnashev_minimum hp
  obtain ⟨ht,ht',hg⟩ := lp_argument ⟨(random_parameters hp).1,(random_parameters hp).2.1⟩
  have hh := hm (1/2,lpArgument (shellDistance p)) ⟨ht.le,ht',le_rfl,hg⟩
  rw [he] at hh
  simpa [lpRate,lpOne,one_div] using hh

theorem kl_triangle (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z < 1/2) :
    bernCost z y + bernCost y x ≤ bernCost z x := by
  have hy := hx.trans_le hxy
  have hy' := hyz.trans_lt hz
  have h : gvSlope y ≤ gvSlope x := by
    rcases hxy.eq_or_lt with e|e
    · exact e ▸ le_rfl
    exact (slope_strict hx e hy').le
  rw [gvSlope,gvSlope,log_div (by linarith : 1-y ≠ 0) hy.ne',
    log_div (by linarith : 1-x ≠ 0) hx.ne'] at h
  unfold bernCost
  linarith only [mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr h)]

theorem kl_left (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z < 1/2) :
    bernCost y x ≤ bernCost z x := by
  have h := bern_nonneg (x:=z) (y:=y) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  exact (le_add_of_nonneg_left h).trans (kl_triangle hx hxy hyz hz)

theorem kl_right (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z < 1/2) :
    bernCost z y ≤ bernCost z x := by
  have h := bern_nonneg (x:=y) (y:=x) ⟨by linarith,by linarith⟩ ⟨hx,by linarith⟩
  exact (le_add_of_nonneg_right h).trans (kl_triangle hx hxy hyz hz)

end
open Lean Elab Command in
run_cmd do
  for result in #[``lp_argument,``lp_endpoint,``kl_triangle,``kl_left,``kl_right] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
