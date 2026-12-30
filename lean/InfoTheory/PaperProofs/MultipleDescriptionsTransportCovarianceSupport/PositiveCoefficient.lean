import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveDirection
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveContinuous

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

namespace Path
variable {d v : ℝ} {eg : Bool} {P : Post}

def F (eg : Bool) (d v : ℝ) :=
  let m := q+v*U eg d
  let h := C eg d-v*U eg d^2
  bc (1/2) (v*T eg)*T eg^2 + factor m m (v*h) * h^2 +
    ∑ i, mass eg d v i * (bc d (v*direction eg d v i) * direction eg d v i^2)

theorem PathLaw.identity (h : PathLaw eg d v P) (hd : 0 < d) (hd' : d < 1/2)
    (hm : q+v*U eg d ∈ Ioo (0:ℝ) 1) : J d P = F eg d v * v^2 := by
  have ⟨ha,hb,_,_,hc⟩ := h.1.moments
  have hi := mf_eq (P := P) (by rw [ha];exact hm.1) (by rw [ha];exact hm.2)
    (by rw [hb];exact hm.1) (by rw [hb];exact hm.2)
  rw [mf,ha,hb,hc] at hi
  have hz : z d P =
      (∑ i, mass eg d v i * (bc d (v*direction eg d v i) * direction eg d v i^2))* v^2 := by
    rw [z,av,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.1.1,e,h.1.2,errorP,add_sub_cancel_left,binary_shape hd (by linarith : d < 1),bc]
    ring
  rw [J,central_eq (x_range P).1 (x_range P).2,h.x_eq hd',binary_shape (by norm_num : (0:ℝ) < 1/2)
    (by norm_num),hi,hz,F]
  unfold bc
  ring

lemma factor0 : factor q q 0 = K := by
  have ha := q_pos
  have ha' : 0 < 1-q := by linarith [q_lt]
  have := logtwo
  simp only [factor, coeff, zero_div, neg_zero, shape_zero]
  calc
    _ = 1/(2*log 2*(q*(1-q))^2) := by field_simp; ring
    _ = K := by rw [mul_pow,q_sq,K]; ring

lemma half : bc (1/2) 0 = L := by
  simp only [bc,coeff,neg_zero,zero_div,shape_zero,L]
  have := logtwo
  field_simp
  ring

theorem F_zero (hd : 0 < d) (hd' : d < 1/2) (eg : Bool) : F eg d 0 = gamma eg*K := by
  have hs : (∑ i, base q 0 i * (Ld d * direction eg d 0 i^2)) =
      Ld d * (V eg d)^2 * q^2 := by
    rw [← base_moments.2.2.2,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : y i = (i.1 || i.2.1)
    · rw [direction,mass_zero,mul_div_cancel_left₀ _ (support h).ne']
      ring
    simp [base,h]
  simp only [F,zero_mul,add_zero,sub_zero,half,factor0,mass_zero,bc_zero hd hd',hs]
  exact metric hd hd' eg

set_option maxHeartbeats 500000 in
theorem F_cont (hd : 0 < d) (hd' : d < 1/2) (eg : Bool) :
    ContinuousAt (F eg d) 0 := by
  have hh : ContinuousAt (fun v => bc (1/2) (v*T eg)) 0 := by
    unfold bc
    refine ContinuousAt.add ?_ ?_ <;> apply coeff_cont <;> first | fun_prop | norm_num
  have hf : ContinuousAt (fun v => factor (q+v*U eg d) (q+v*U eg d) (v*(C eg d-v*U eg d^2))) 0 := by
    have hq := q_pos
    have hq' : 0 < 1-q := by linarith [q_lt]
    unfold factor
    refine ContinuousAt.add (ContinuousAt.add (ContinuousAt.add ?_ ?_) ?_) ?_ <;>
      apply coeff_cont <;> first | fun_prop | simp <;> positivity
  have hc' : ContinuousAt (fun v => (C eg d-v*U eg d^2)^2) 0 := by fun_prop
  have ht : ContinuousAt (fun v => ∑ i, mass eg d v i * (bc d (v*direction eg d v i) * direction eg d v i^2)) 0 := by
    unfold ContinuousAt
    apply tendsto_finsetSum
    intro i _
    have hc := direction_cont eg d i
    have hb : ContinuousAt (fun v => bc d (v*direction eg d v i)) 0 :=
      bc_cont hd hd' (continuousAt_id.mul hc) (by simp)
    exact (mass_cont eg d i).continuousAt.mul (hb.mul (hc.pow 2))
  exact ((hh.mul (continuousAt_const (y := T eg^2))).add (hf.mul hc')).add ht
end Path

open Lean in
run_cmd do
  for n in #[``Path.PathLaw.identity, ``Path.F_zero, ``Path.F_cont] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
