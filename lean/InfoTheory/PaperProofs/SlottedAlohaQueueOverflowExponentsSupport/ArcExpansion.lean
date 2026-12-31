import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.SymmetricLoad

/-! Exact rationalized remainder for the AM--GM arc at vanishing QoS. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Small
open Set Real Filter Topology Asymptotics

def root (s t : ℝ) := √((1+t)*(1+(2-s^2)*t))
def lin (s : ℝ) := (3-s^2)/2
def rem (s t : ℝ) := (2-s^2-lin s^2)/(root s t+1+lin s*t)
def ac (s : ℝ) := (1-s)^2
def bc (s : ℝ) := -(1-s)^2*(1+s-s^2)
def ec (s t : ℝ) := 2 * rem s t + (lin s+s+t*rem s t)^2
def rc (s t : ℝ) :=
  (-2*s*rem s t-ac s*ec s t-bc s*(2*(lin s+s)+t*ec s t))/(root s t+t*s)^2

lemma rational (s t h j : ℝ) (he : h = 1 + lin s*t+t^2*j)
    (hq : h^2 = (1+t)*(1+(2-s^2)*t)) :
    (1+2*t)^2 - (h+t*s)^2 =
      t*((ac s+bc s*t)*(h+t*s)^2 +
        t^2*(-2*s*j-ac s*(2*j+(lin s+s+t*j)^2)-
          bc s*(2*(lin s+s)+t*(2*j+(lin s+s+t*j)^2)))) := by
  have h₁ : (1+2*t)^2 - (h+t*s)^2 = t*(1+s^2+2*t-2*h*s) := by
    linear_combination -hq
  rw [h₁,he]
  unfold ac bc lin
  ring

lemma exact_rem {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) :
    arc2Lam2 (s^2) (1+t) - (ac s+bc s*t) = t^2*rc s t := by
  have ha : 0 < 2-s^2 := by nlinarith
  have hb : 0 < lin s := by unfold lin;linarith
  have hx : 0 < root s t := by unfold root;positivity
  have hq : root s t ^ 2 = (1+t)*(1+(2-s^2)*t) := by
    unfold root;rw [sq_sqrt (by positivity)]
  have he : root s t = 1 + lin s*t+t^2*rem s t := by
    unfold rem
    field_simp
    unfold lin
    linear_combination hq
  have hh := rational s t (root s t) (rem s t) he hq
  unfold arc2Lam2
  rw [sqrt_sq hs.le,show 2*(1+t)-1-(1+t-1)*s^2 = 1+(2-s^2)*t by ring,
    show 2*(1+t)-1 = 1+2*t by ring,show 1+t-1=t by ring]
  change 1/t*((1+2*t)^2/(root s t+t*s)^2-1)-(ac s+bc s*t) = t^2*rc s t
  unfold rc ec
  field_simp
  linear_combination hh

lemma cont_rem (s : ℝ) : ContinuousAt (rc s) 0 := by
  have hc : ContinuousAt (root s) 0 := by unfold root;fun_prop
  have h₁ : root s 0+1+lin s*0 ≠ 0 := by norm_num [root]
  have h₂ : root s 0+0*s ≠ 0 := by norm_num [root]
  have hr : ContinuousAt (rem s) 0 := by unfold rem;fun_prop (disch:=assumption)
  unfold rc ec
  fun_prop (disch:=simp [root])

theorem arc2_small {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    (fun d => arc2Lam2 a (exp d) - (1-√a)^2*(1-(1+√a-a)*d)) =O[𝓝[>] 0]
      (fun d => d^2) := by
  have hs := sqrt_pos.mpr ha.1
  have hs' : √a < 1 := by nlinarith [sq_sqrt ha.1.le,ha.2]
  let K := |rc (√a) 0|+1
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), |arc2Lam2 a (1+t)-(ac (√a)+bc (√a)*t)| ≤ K*t^2 := by
    have hb := (cont_rem (√a)).abs.eventually (gt_mem_nhds
      (show |rc (√a) 0| < K from lt_add_one _))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hb] with t ht hr
    have h := exact_rem hs hs' ht
    rw [sq_sqrt ha.1.le] at h
    rw [h,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right hr.le (sq_nonneg _)
  have h := transfer (f:=arc2Lam2 a) (by unfold K;positivity) hh
  convert h using 1
  funext d
  unfold ac bc
  rw [sq_sqrt ha.1.le]
  ring

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Small
end
