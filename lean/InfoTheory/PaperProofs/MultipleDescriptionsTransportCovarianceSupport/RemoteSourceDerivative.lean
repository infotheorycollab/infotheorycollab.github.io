import InfoTheory.Known.Entropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.RemoteSource
open Real Set Filter Topology


def shift (r x : ℝ) := (1-r*x)/2
def gain (r x : ℝ) := log 2 - 2*binEntropy (shift r x) + binEntropy (shift 1 x)
def odds (r x : ℝ) := log (1-shift r x) - log (shift r x)
def speed (r x : ℝ) := r * odds r x - odds 1 x / 2
def curve (r x : ℝ) := 2*r^2/(1-(r*x)^2) - 1/(1-x^2)

variable {r x : ℝ}

theorem inside (hr : r ∈ Icc (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    shift r x ∈ Ioo (0:ℝ) 1 := by
  have h := (mul_le_mul_of_nonneg_right hr.2 hx.1).trans_lt (by simpa using hx.2 : 1*x < 1)
  unfold shift
  constructor <;> linarith [mul_nonneg hr.1 hx.1]

lemma shift_d (r x : ℝ) : HasDerivAt (shift r) (-r/2) x := by
  convert (((hasDerivAt_id' x).const_mul r).const_sub 1).div_const 2 using 1 <;> first | rfl | ring

lemma entropy_d (hr : r ∈ Icc (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (fun t => binEntropy (shift r t)) (odds r x * (-r/2)) x :=
  (hasDerivAt_binEntropy (inside hr hx).1.ne' (inside hr hx).2.ne).comp x (shift_d r x)

lemma odds_d (hr : r ∈ Icc (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (odds r) (2*r/(1-(r*x)^2)) x := by
  have ha := (inside hr hx).1.ne'
  have hb := sub_ne_zero.mpr (inside hr hx).2.ne'
  have hc : 1-(r*x)^2 = 4 * (1-shift r x) * shift r x := by unfold shift;ring
  convert (((shift_d r x).const_sub 1).log hb).sub ((shift_d r x).log ha) using 1 <;> try rfl
  rw [hc];field_simp;ring

theorem gain_d (hr : r ∈ Icc (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (gain r) (speed r x) x := by
  convert (((entropy_d hr hx).const_mul 2).const_sub (log 2)).add
    (entropy_d (r:=1) (by simp) hx) using 1 <;> try rfl
  unfold speed;ring

theorem speed_d (hr : r ∈ Icc (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (speed r) (curve r x) x := by
  convert ((odds_d hr hx).const_mul r).sub
    ((odds_d (r:=1) (by simp) hx).div_const 2) using 1 <;> try rfl
  unfold curve;rw [one_mul];ring

open Lean in
run_cmd do
  for n in #[``gain_d, ``speed_d] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.RemoteSource
end
