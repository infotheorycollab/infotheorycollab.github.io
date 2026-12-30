import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositivePath

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

namespace Path
variable {d v : ℝ} {eg : Bool} {P : Post}

lemma unit (hd : 0 < d) (hd' : d < 1/2) (eg : Bool) :
    ((1-2*d)/(1+s))^2/K + weight eg q^2 / L + q^2/Ld d = 1/(gamma eg*K) := by
  rw [div_pow, show (1+s)^2=2 by unfold s; simpa using sq2]
  have h₁ := logtwo
  have h₂ := q_pos
  have h₃ : 0 < 1-d := by linarith
  cases eg <;> simp [weight,gamma,K,L,Ld] <;> field_simp <;> ring

lemma metric (hd : 0 < d) (hd' : d < 1/2) (eg : Bool) :
    L*T eg^2 + K*C eg d^2 + Ld d * (V eg d)^2 * q^2 = gamma eg*K := by
  have hl := Lpos
  have hld := Ldpos hd hd'
  have hk := K_pos
  have hs : 0 < 1+s := by linarith [s_pos]
  have hg := gamma_pos eg
  calc
    _ = (gamma eg*K)^2 * (((1-2*d)/(1+s))^2/K + weight eg q^2/L + q^2/Ld d) := by
      unfold T C V
      field_simp
      ring
    _ = _ := by rw [unit hd hd' eg]; field_simp

lemma value (hd : 0 < d) (hd' : d < 1/2) (eg : Bool) :
    (1-2*d)*(U eg d-Y₁ eg d) + V eg d*q*s = 1 := by
  have hq : (1+s)*q = s := by rw [s_eq];linarith [q_sq]
  have hA : 0 < 1-2*d := by linarith
  have hs : 0 < 1+s := by linarith [s_pos]
  have hU : U eg d-Y₁ eg d = C eg d/(1+s) - q*Y₁ eg d := by
    rw [U]
    field_simp
    linarith [congrArg (fun r => r*Y₁ eg d) hq]
  have ht : (1-2*d)*Y₁ eg d = T eg-V eg d*(q-s) := by
    rw [Y₁,mul_div_cancel₀ _ hA.ne']
  have hv : -q*T eg = weight eg q*T eg := by cases eg <;> simp [weight,T]
  have hl := Lpos
  have hld := Ldpos hd hd'
  have hk := K_pos
  have hg := gamma_pos eg
  rw [hU]
  calc
    _ = (1-2*d)/(1+s)*C eg d + weight eg q*T eg + q^2*V eg d := by
      rw [← hv,div_mul_eq_mul_div,mul_div_assoc]
      linarith only [congrArg (fun r => r*q) ht]
    _ = (gamma eg*K) * (((1-2*d)/(1+s))^2/K + weight eg q^2/L + q^2/Ld d) := by
      unfold T C V
      field_simp
    _ = _ := by rw [unit hd hd' eg]; field_simp

def PathLaw (eg : Bool) (d v : ℝ) (P : Post) :=
  Fits eg d v P ∧ ∀ i, mass eg d v i * direction eg d v i = base q 0 i * (V eg d * B q i)

lemma PathLaw.perturb (h : PathLaw eg d v P) (f : Cell → ℝ) :
    av P (fun i => f i * e d P i) =
      v * V eg d * (∑ i, base q 0 i * (f i * B q i)) := by
  rw [av,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.1.1,e,h.1.2,errorP,add_sub_cancel_left]
  linarith only [congrArg (fun r => v*f i*r) (h.2 i)]

lemma PathLaw.central (h : PathLaw eg d v P) : av P (e d P) = 0 := by
  have he := h.perturb (fun _ => 1)
  simp only [one_mul,base_moments.1,mul_zero] at he
  exact he

lemma PathLaw.x_eq (h : PathLaw eg d v P) (hd' : d < 1/2) : X P = v*T eg := by
  have hA : 0 < 1-2*d := by linarith
  rw [X_eq d,h.1.moments.2.2.1,h.perturb,base_moments.2.1,Y₁]
  field_simp
  ring

lemma PathLaw.gain (h : PathLaw eg d v P) (hd : 0 < d) (hd' : d < 1/2) :
    dx d P = v := by
  rw [dx,h.1.moments.2.2.2.1,h.perturb,base_moments.2.2.1]
  linarith only [congrArg (fun r => v*r) (value hd hd' eg)]

end Path

open Lean in
run_cmd do
  for n in #[``Path.metric, ``Path.value, ``Path.PathLaw.x_eq, ``Path.PathLaw.gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
