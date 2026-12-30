module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.SpectralJet
/-! # Atoms of the primal verified bracket -/
@[expose] public section
noncomputable section
open Real Set
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box

/-- The unmodulated normalized Gaussian is encoded by w=0, absorbing
its factor s/√(2π) into c. The exponential is normalized in the atom. -/
structure Atom where
  s : ℝ
  w : ℝ
  c : ℝ
  isLap : Bool
  spos : 0 < s
  wpos : 0 ≤ w

namespace Atom
variable (a : Atom) {l u x : ℝ}

def env (s x : ℝ) := s/2*exp (-s*x)
def amp (s : ℝ) := √(π/2)/s

def spatial (x : ℝ) := if a.isLap then env a.s x else osc a.s a.w x
def sp1 (x : ℝ) := if a.isLap then -a.s*env a.s x else r1 a.s a.w x
def sp2 (x : ℝ) := if a.isLap then a.s^2*env a.s x else r2 a.s a.w x
def sp3 (x : ℝ) := if a.isLap then -a.s^3*env a.s x else r3 a.s a.w x
def sp4 (x : ℝ) := if a.isLap then a.s^4*env a.s x else r4 a.s a.w x

def spectral (x : ℝ) := if a.isLap then lor a.s x else
  amp a.s*(bump0 a.s a.w x+bump0 a.s (-a.w) x)
def fr1 (x : ℝ) := if a.isLap then lor1 a.s x else
  amp a.s*(bump1 a.s a.w x+bump1 a.s (-a.w) x)
def fr2 (x : ℝ) := if a.isLap then lor2 a.s x else
  amp a.s*(bump2 a.s a.w x+bump2 a.s (-a.w) x)

theorem pair : Pair (fun x => a.spatial |x|) (fun y => a.spectral (ang y)) := by
  by_cases h : a.isLap = true
  · simpa only [spatial,spectral,env,lap,lor,h,ite_true] using lap_pair a.spos
  have he (x : ℝ) : osc a.s a.w |x| = osc a.s a.w x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,osc_even]
  simpa only [spatial,spectral,ite_eq_right h,he,amp,bump0,sub_neg_eq_add] using osc_pair a.spos a.w

theorem amp_pos : 0 < amp a.s := div_pos (by positivity) a.spos

theorem freq_nn (x : ℝ) : 0 ≤ a.spectral x := by
  unfold spectral lor bump0 decay amp
  have := a.spos
  split <;> positivity

theorem even (x : ℝ) : a.spectral (-x) = a.spectral x := by
  unfold spectral
  split
  · simp [lor]
  simp only [bump0,decay,show -x-a.w = -(x-(-a.w)) by ring,
    show -x-(-a.w) = -(x-a.w) by ring,neg_div,neg_sq,add_comm]

theorem env_diff (s x : ℝ) : HasDerivAt (env s) (-s*env s x) x := by
  unfold env
  convert ((hasDerivAt_id' x).const_mul (-s)).exp.const_mul (s/2) using 1
  ring

theorem spatial_d : Diff a.spatial a.sp1 := by
  intro x
  unfold spatial sp1
  by_cases h : a.isLap = true
  · simpa only [h,ite_true] using! env_diff a.s x
  simpa only [h,ite_false] using! osc1 a.s a.w x

theorem spatial_dd : Diff a.sp1 a.sp2 := by
  intro x
  unfold sp1 sp2
  by_cases h : a.isLap = true
  · simp only [ite_eq_left h]
    convert (env_diff a.s x).const_mul (-a.s) using 1
    ring
  simp only [ite_eq_right h]
  exact osc2 _ _ _

theorem spatial_ddd : Diff a.sp2 a.sp3 := by
  intro x
  unfold sp2 sp3
  by_cases h : a.isLap = true
  · simp only [ite_eq_left h]
    convert (env_diff a.s x).const_mul (a.s^2) using 1
    ring
  simp only [ite_eq_right h]
  exact osc3 _ _ _

theorem spatial_dddd : Diff a.sp3 a.sp4 := by
  intro x
  unfold sp3 sp4
  by_cases h : a.isLap = true
  · simp only [ite_eq_left h]
    convert (env_diff a.s x).const_mul (-a.s^3) using 1
    ring
  simp only [ite_eq_right h]
  exact osc4 _ _ _

theorem spectral_d : Diff a.spectral a.fr1 := by
  intro x
  unfold spectral fr1
  by_cases h : a.isLap = true
  · simp only [ite_eq_left h]
    exact lor_d a.spos x
  simp only [ite_eq_right h]
  exact ((bump_d a.s a.w x).add (bump_d a.s (-a.w) x)).const_mul _

theorem spectral_dd : Diff a.fr1 a.fr2 := by
  intro x
  unfold fr1 fr2
  by_cases h : a.isLap = true
  · simp only [ite_eq_left h]
    exact lor_dd a.spos x
  simp only [ite_eq_right h]
  exact ((bump_dd a.s a.w x).add (bump_dd a.s (-a.w) x)).const_mul _

def spBound (l u : ℝ) := if a.isLap then a.s^4*env a.s l
  else bell a.s l * estimate a.s (a.s^2*u+a.w)
def frBound (l u : ℝ) := if a.isLap then 6*a.s^2/(a.s^2+l^2)^2
  else amp a.s*(bumpCap a.s a.w l u+bumpCap a.s (-a.w) l u)

theorem sp_bound (hl : 0 ≤ l) (hx : x ∈ Icc l u) : |a.sp4 x| ≤ a.spBound l u := by
  unfold sp4 spBound
  split
  · have := a.spos
    unfold env
    rw [abs_of_nonneg (by positivity)]
    have he : -a.s*x ≤ -a.s*l := by nlinarith [hx.1]
    gcongr
  exact r4_bound _ _ a.wpos hl hx

theorem fr_bound (hl : 0 ≤ l) (hx : x ∈ Icc l u) : |a.fr2 x| ≤ a.frBound l u := by
  unfold fr2 frBound
  split
  · exact lor_bound a.spos hl hx.1
  rw [abs_mul,abs_of_pos a.amp_pos]
  apply mul_le_mul_of_nonneg_left _ a.amp_pos.le
  exact (abs_add_le _ _).trans (add_le_add (bump_bound _ _ hx) (bump_bound _ _ hx))

end Atom
end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box
