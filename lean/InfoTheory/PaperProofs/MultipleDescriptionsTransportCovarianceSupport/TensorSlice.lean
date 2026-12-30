import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.TensorParseval

/-! Correlations and the exact gap of the stationary OR slice. -/
noncomputable section
open InfoTheory.Bridge
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor

abbrev Pair := Bool × Bool
def left (a : Pair) := a.1
def right (a : Pair) := a.2
def either (a : Pair) := a.1 || a.2

structure Slice (D p : ℝ) : Prop where
  pos : 0 < D
  lo : 2*D < p
  hi : p < 1/2
  cubic : 2*p*(p-D)*(1-(p-D)) = D

namespace Slice
variable {D p : ℝ} (h : Slice D p)
include h

theorem ppos : 0 < p := by linarith [h.lo,h.pos]
theorem plt : p < 1 := by linarith [h.hi]
theorem mpos : 0 < p-D := by linarith [h.lo,h.pos]
theorem mlt : p-D < 1 := by linarith [h.hi,h.pos]

def law (h : Slice D p) : ProbDist Pair where
  pmf w := if w.1 then (if w.2 then p-2*D else D) else (if w.2 then D else 1-p)
  nonneg := by
    rintro ⟨a,b⟩; cases a <;> cases b <;> simp <;> linarith [h.lo,h.hi,h.pos]
  sum_one := by simp [Fintype.sum_prod_type,Fintype.sum_bool]; ring

theorem law_full : full h.law := by
  rintro ⟨a,b⟩; cases a <;> cases b <;> simp [law] <;> linarith [h.lo,h.hi,h.pos]

theorem side_left : (h.law.map left).pmf true = p-D := by
  simp [ProbDist.map,law,left,Fintype.sum_prod_type,Fintype.sum_bool]
  ring
theorem side_right : (h.law.map right).pmf true = p-D := by
  simp [ProbDist.map,law,right,Fintype.sum_prod_type,Fintype.sum_bool]
  ring
theorem center : (h.law.map either).pmf true = p := by
  simp [ProbDist.map,law,either,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

omit h in
private theorem full_of_prob {P : ProbDist Bool} {m : ℝ} (he : P.pmf true = m)
    (hm : 0 < m) (hm' : m < 1) : full P := by
  have := P.sum_one
  rw [Fintype.sum_bool] at this
  intro b; cases b <;> linarith

theorem left_full : full (h.law.map left) := full_of_prob h.side_left h.mpos h.mlt
theorem right_full : full (h.law.map right) := full_of_prob h.side_right h.mpos h.mlt
theorem either_full : full (h.law.map either) := full_of_prob h.center h.ppos h.plt

def rho (D p : ℝ) := (p - 2*D - (p-D)^2)/((p-D)*(1-(p-D)))
def corr (D p : ℝ) := ((p-D)*(1-p))/(scale (p-D)*scale p)

theorem gap : 0 < rho D p ∧ rho D p < corr D p ^ 2 ∧ corr D p ^ 2 < 1 ∧
    corr D p ^ 2 - rho D p = D^2/(p*(p-D)*(1-(p-D))) ∧
    D^2/(p*(p-D)*(1-(p-D))) = 2*D := by
  have hp := h.ppos
  have hm := h.mpos
  have hu := sub_pos.mpr h.plt
  have hv := sub_pos.mpr h.mlt
  have he : corr D p ^ 2 = (p-D)*(1-p)/(p*(1-(p-D))) := by
    rw [corr, div_pow, mul_pow (scale _),scale_sq h.mpos h.mlt, scale_sq h.ppos h.plt]
    field_simp
  have hg : corr D p ^ 2 - rho D p = D^2/(p*(p-D)*(1-(p-D))) := by
    rw [he,rho]
    field_simp
    ring
  have ht : D^2/(p*(p-D)*(1-(p-D))) = 2*D := by
    field_simp
    linarith [congrArg (fun x : ℝ => D*x) h.cubic]
  refine ⟨?_,by linarith [h.pos],?_,hg,ht⟩
  · unfold rho
    apply div_pos _ (mul_pos hm hv)
    linarith [mul_pos (show 0 < 1-2*p by linarith [h.hi]) (mul_pos hm hv),h.cubic]
  · rw [he,div_lt_iff₀ (mul_pos hp hv)]
    linarith [h.pos]

omit h in
private theorem standard_center {P : ProbDist Pair} {v : Pair → Bool} {u : ℝ}
    (he : (P.map v).pmf true = u) : centered P (standard P v) := by
  have h₁ := (P.map v).sum_one
  rw [Fintype.sum_bool] at h₁
  unfold centered standard
  simp only [Function.comp_apply, he]
  rw [← map_sum P v (std u), Fintype.sum_bool, he,
    show (P.map v).pmf false = 1-u by linarith]
  simp [std, bit]
  ring

omit h in
private theorem standard_unit {P : ProbDist Pair} {v : Pair → Bool} {u : ℝ}
    (he : (P.map v).pmf true = u) (hu : 0 < u) (hu' : u < 1) :
    dot P (standard P v) (standard P v) = 1 := by
  have h₁ := (P.map v).sum_one
  rw [Fintype.sum_bool] at h₁
  unfold dot standard
  simp only [Function.comp_apply, he, ← sq]
  rw [← map_sum P v (fun b => std u b ^ 2), Fintype.sum_bool, he,
    show (P.map v).pmf false = 1-u by linarith]
  simp only [std,bit,div_pow,scale_sq hu hu']
  have := sub_pos.mpr hu'
  simp
  field_simp
  ring

theorem frame : Frame h.law (standard h.law left) (standard h.law right)
    (standard h.law either) (rho D p) (corr D p) := by
  refine ⟨standard_center h.side_left,standard_center h.side_right,standard_center h.center,
    standard_unit h.side_left h.mpos h.mlt,standard_unit h.side_right h.mpos h.mlt,
    standard_unit h.center h.ppos h.plt,?_,?_,?_⟩
  · unfold dot standard rho
    rw [h.side_left,h.side_right]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Function.comp_apply,std,div_mul_div_comm,
      ← sq,scale_sq h.mpos h.mlt]
    simp [left,right,law,bit]
    ring
  all_goals
    unfold dot standard corr
    simp only [h.side_left,h.side_right,h.center]
    simp [Fintype.sum_prod_type,Fintype.sum_bool,std,left,right,either,law,bit]
    ring

end Slice

run_cmd do
  for result in [``Slice.gap, ``Slice.law_full, ``Slice.frame] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor
