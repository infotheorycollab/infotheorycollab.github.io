module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Atoms

/-! # Monotone spikes and unbounded tails of the primal certificate -/
@[expose] public section
noncomputable section
open Real Set
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box.Atom

variable (a : Atom) {l u x : ℝ}

def spTail (l : ℝ) := if a.isLap then env a.s l else bell a.s l

theorem sp_tail (hl : 0 ≤ l) (hx : l ≤ x) : |a.spatial x| ≤ a.spTail l := by
  unfold spatial spTail
  split
  · have := a.spos
    unfold env
    rw [abs_of_nonneg (by positivity)]
    have he : -a.s*x ≤ -a.s*l := by nlinarith
    gcongr
  rw [osc,abs_mul,abs_of_nonneg (by unfold bell;positivity : 0 ≤ bell a.s x)]
  exact (mul_le_of_le_one_right (by unfold bell;positivity) (abs_cos_le_one _)).trans
    (bell_antitone _ hl hx)

theorem fr_tail (hl : a.w ≤ l) (hx : l ≤ x) : a.spectral x ≤ a.spectral l := by
  have hn := a.wpos.trans hl
  unfold spectral lor bump0
  split
  · have := a.spos
    gcongr
  apply mul_le_mul_of_nonneg_left _ a.amp_pos.le
  apply add_le_add <;> apply decay_anti
  · rw [abs_of_nonneg (by linarith : 0 ≤ l-a.w),abs_of_nonneg (by linarith : 0 ≤ x-a.w)]
    linarith
  rw [abs_of_nonneg (by linarith [a.wpos] : 0 ≤ l- -a.w),
    abs_of_nonneg (by linarith [a.wpos] : 0 ≤ x- -a.w)]
  linarith

theorem fr_major (hl : a.w ≤ l) (hx : l ≤ x) :
    a.c*a.spectral x ≤ max a.c 0 * a.spectral l := by
  apply (mul_le_mul_of_nonneg_right (le_max_left a.c 0) (a.freq_nn x)).trans
  exact mul_le_mul_of_nonneg_left (a.fr_tail hl hx) (le_max_right _ _)

def spike := a.isLap = false ∧ a.s < 1/2 ∧ a.c < 0
instance : Decidable a.spike := by unfold spike; infer_instance

def smooth := if a.spike then 0 else a.c
def penalty (l u : ℝ) := if a.spike then
  a.c * (amp a.s * decay a.s (far l u a.w)) else 0

theorem spike_upper (hx : x ∈ Icc l u) :
    a.c*a.spectral x ≤ a.smooth*a.spectral x + a.penalty l u := by
  unfold smooth penalty
  split
  next h =>
    rw [zero_mul,zero_add]
    apply mul_le_mul_of_nonpos_left _ h.2.2.le
    rw [spectral,h.1]
    simp only [Bool.false_eq_true,ite_false]
    apply mul_le_mul_of_nonneg_left _ a.amp_pos.le
    exact (bump_low _ _ hx).trans (le_add_of_nonneg_right (by unfold bump0 decay;positivity))
  rw [add_zero]

theorem freq_integrable :
    MeasureTheory.Integrable (fun w => a.spectral (ang w)) :=
  a.pair.hat_int (fun _ => a.freq_nn _)

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box.Atom
