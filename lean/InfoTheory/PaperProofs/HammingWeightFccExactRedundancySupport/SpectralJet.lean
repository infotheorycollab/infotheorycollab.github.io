module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.SpatialJet
/-! # Exact curvature bounds on spectral boxes -/
@[expose] public section
noncomputable section
open Real Set
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box

def near (l u w : ℝ) := max 0 (max (l-w) (w-u))
def far (l u w : ℝ) := max |l-w| |u-w|
def bump0 (s w x : ℝ) := decay s (x-w)
def bump1 (s w x : ℝ) := -(x-w)/s^2 * bump0 s w x
def bump2 (s w x : ℝ) := (((x-w)/s)^2-1)/s^2 * bump0 s w x
def bumpCap (s w l u : ℝ) := max 1 ((far l u w/s)^2)/s^2 * decay s (near l u w)

variable {l u x y : ℝ} (s w : ℝ)

theorem near_le (hx : x ∈ Icc l u) : near l u w ≤ |x-w| := by
  apply max_le (abs_nonneg _)
  exact max_le (by linarith [hx.1,le_abs_self (x-w)]) (by linarith [hx.2,neg_le_abs (x-w)])

theorem le_far (hx : x ∈ Icc l u) : |x-w| ≤ far l u w := by
  rw [abs_le]
  have ha : |l-w| ≤ far l u w := le_max_left _ _
  have hb : |u-w| ≤ far l u w := le_max_right _ _
  constructor <;> linarith [hx.1,hx.2,le_abs_self (u-w),neg_le_abs (l-w)]

theorem decay_anti (h : |x| ≤ |y|) : decay s y ≤ decay s x := by
  rw [decay,decay,exp_le_exp,div_pow,div_pow]
  have he : x^2 ≤ y^2 := sq_le_sq.mpr h
  linarith [div_le_div_of_nonneg_right he (sq_nonneg s)]

theorem bump_low (hx : x ∈ Icc l u) : decay s (far l u w) ≤ bump0 s w x :=
  decay_anti s ((le_far w hx).trans (le_abs_self _))

theorem bump_high (hx : x ∈ Icc l u) : bump0 s w x ≤ decay s (near l u w) := by
  apply decay_anti
  rw [abs_of_nonneg (show 0 ≤ near l u w from le_max_left _ _)]
  exact near_le w hx

theorem bump_d : Diff (bump0 s w) (bump1 s w) := by
  intro x
  have h := ((hasDerivAt_id' x).sub_const w).div_const s
  unfold bump1 bump0 decay
  convert (((h.pow 2).neg).div_const (2:ℝ)).exp using 1
  norm_num
  ring

theorem bump_dd : Diff (bump1 s w) (bump2 s w) := by
  intro x
  have h := ((hasDerivAt_id' x).sub_const w).neg.div_const (s^2)
  unfold bump1 bump2
  convert h.mul (bump_d s w x) using 1
  norm_num [bump1]
  ring

theorem bump_bound (hx : x ∈ Icc l u) : |bump2 s w x| ≤ bumpCap s w l u := by
  have hn : 0 ≤ bump0 s w x := by unfold bump0 decay;positivity
  rw [bump2,bumpCap,abs_mul,abs_of_nonneg hn,abs_div,abs_of_nonneg (sq_nonneg s)]
  apply mul_le_mul _ (bump_high _ _ hx) hn
    (div_nonneg (zero_le_one.trans (le_max_left _ _)) (sq_nonneg _))
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [abs_le]
  have hu : ((x-w)/s)^2 ≤ (far l u w/s)^2 := by
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_right (sq_le_sq.mpr ((le_far w hx).trans (le_abs_self _)))
      (sq_nonneg _)
  constructor
  · linarith [le_max_left (1:ℝ) ((far l u w/s)^2),sq_nonneg ((x-w)/s)]
  linarith [le_max_right (1:ℝ) ((far l u w/s)^2)]

def lor (s x : ℝ) := s^2/(s^2+x^2)
def lor1 (s x : ℝ) := -2*s^2*x/(s^2+x^2)^2
def lor2 (s x : ℝ) := 2*s^2*(3*x^2-s^2)/(s^2+x^2)^3

variable {s : ℝ}

theorem lor_d (h : 0 < s) : Diff (lor s) (lor1 s) := by
  intro x
  have hn : s^2+x^2 ≠ 0 := by positivity
  unfold lor lor1
  convert (hasDerivAt_const x (s^2)).div (((hasDerivAt_id' x).pow 2).const_add (s^2)) hn using 1
  norm_num
  ring

theorem lor_dd (h : 0 < s) : Diff (lor1 s) (lor2 s) := by
  intro x
  have hn : s^2+x^2 ≠ 0 := by positivity
  unfold lor1 lor2
  convert ((hasDerivAt_id' x).const_mul (-2*s^2)).div
    ((((hasDerivAt_id' x).pow 2).const_add (s^2)).pow 2) (pow_ne_zero _ hn) using 1
  norm_num
  field_simp
  ring

theorem lor_bound (h : 0 < s) (hl : 0 ≤ l) (hx : l ≤ x) :
    |lor2 s x| ≤ 6*s^2/(s^2+l^2)^2 := by
  have he : |3*x^2-s^2| ≤ 3*(s^2+x^2) := by rw [abs_le];constructor <;> nlinarith
  have hn : 0 < s^2+x^2 := by positivity
  rw [lor2,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*s^2),
    abs_of_pos (by positivity : 0 < (s^2+x^2)^3)]
  calc
    _ ≤ 2*s^2*(3*(s^2+x^2))/(s^2+x^2)^3 := by gcongr
    _ = 6*s^2/(s^2+x^2)^2 := by field_simp;norm_num
    _ ≤ _ := by gcongr

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box
