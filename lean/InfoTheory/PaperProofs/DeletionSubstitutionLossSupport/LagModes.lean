import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BoxCovariance
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LagSignal
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open InfoTheory Real MeasureTheory ProbabilityTheory Filter Topology
variable {b m : ℕ} {δ s T B : ℝ}
noncomputable section

def affineLag (l r t : ℝ) := (1-t)*l+t*r

def modeLeft (a : Bool) : ℝ := if a then 1 else -√3
def modeRight (a : Bool) : ℝ := if a then 1 else √3
def mode (a : Bool) := affineLag (modeLeft a) (modeRight a)

theorem lag_product (l r u v : ℝ) :
    (∫ t in (0:ℝ)..1, affineLag l r t * affineLag u v t) =
      l*u + (l*(v-u)+u*(r-l))/2 + (r-l)*(v-u)/3 := by
  let F (t : ℝ) := t*(l*u)+t^2*((l*(v-u)+u*(r-l))/2)+t^3*((r-l)*(v-u)/3)
  have hd (t : ℝ) : HasDerivAt F (affineLag l r t * affineLag u v t) t := by
    have h := hasDerivAt_id' t
    convert (((h.mul_const (l*u)).add
      ((h.pow 2).mul_const ((l*(v-u)+u*(r-l))/2))).add
      ((h.pow 3).mul_const ((r-l)*(v-u)/3))) using 1
    unfold affineLag
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by unfold affineLag; fun_prop :
      Continuous (fun t : ℝ => affineLag l r t * affineLag u v t)).intervalIntegrable _ _)]
  unfold F
  ring

theorem lag_mode (l r : ℝ) (a : Bool) :
    (∫ t in (0:ℝ)..1, affineLag l r t * mode a t) = Profile.coeff l r a := by
  rw [mode,lag_product]
  cases a
  · simp only [modeLeft,modeRight,Profile.coeff,Bool.false_eq_true,if_false]
    rw [show (12:ℝ) = 4*3 by norm_num,sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
    field_simp
    ring_nf
    norm_num
    ring
  · simp [modeLeft,modeRight,Profile.coeff]; ring

theorem mode_gram (a c : Bool) :
    (∫ t in (0:ℝ)..1, mode a t * mode c t) = if a = c then 1 else 0 := by
  unfold mode
  rw [lag_product]
  cases a <;> cases c <;> norm_num [modeLeft,modeRight]
  ring_nf
  norm_num

theorem integrate_band (hs : 0 < s) (i : ℕ) (g : ℝ → ℝ) :
    (∫ y in bandCell s i, g (y/s-i)) = s * ∫ t in (0:ℝ)..1, g t := by
  rw [bandCell,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_div_sub g hs.ne',mul_div_cancel_right₀ _ hs.ne',
    mul_div_cancel_right₀ _ hs.ne',sub_self,add_sub_cancel_left,smul_eq_mul]

theorem integrate_box (hd : 0 < δ) (hs : 0 < s) (u : Bins b m) (g : ℝ → ℝ) :
    (∫ z in boxSet δ s u, g (z.2/s-u.2.val)) = δ * (s * ∫ t in (0:ℝ)..1, g t) := by
  rw [Measure.volume_eq_prod,boxSet]
  have h := setIntegral_prod_mul (μ := volume) (ν := volume) (fun _ : ℝ => (1:ℝ))
    (fun y : ℝ => g (y/s-u.2.val)) (bandCell δ u.1.val) (bandCell s u.2.val)
  simpa only [one_mul,setIntegral_const,smul_eq_mul,mul_one,band_size hd,
    integrate_band hs u.2.val g] using h

end

run_cmd do
  for result in #[``lag_product, ``lag_mode, ``mode_gram, ``integrate_band, ``integrate_box] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
