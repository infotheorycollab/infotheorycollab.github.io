import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositivePost

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

lemma av_side (P : Post) (f : Bool × Bool → ℝ) :
    av P (fun i => f (side i)) = ∑ u, (R P).pmf u * f u := by
  exact (Tensor.map_sum (law P.1) side f).symm

lemma moment_a (P : Post) : av P (fun i => one i.1) = a P := by
  refine (av_side P (fun r => one r.1)).trans ?_
  simp [a,ProbDist.fst,one,Fintype.sum_prod_type,Fintype.sum_bool]

lemma moment_b (P : Post) : av P (fun i => one i.2.1) = b P := by
  refine (av_side P (fun r => one r.2)).trans ?_
  simp [b,ProbDist.snd,one,Fintype.sum_prod_type,Fintype.sum_bool]

lemma moment_ab (P : Post) : av P (fun i => one i.1*one i.2.1) = c P + a P*b P := by
  refine (av_side P (fun r => one r.1*one r.2)).trans ?_
  simp [a,b,c,cov,one,Fintype.sum_prod_type,Fintype.sum_bool]

lemma av_le (P : Post) {f g : Cell → ℝ} (h : ∀ i, f i ≤ g i) : av P f ≤ av P g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w_nonneg P i)

lemma transport (P : Post) :
    1-a P-b P+2*Y P ≤ av P k ∧ a P+b P-1-2*Y P ≤ av P k ∧
    a P+b P-2*a P*b P-2*c P ≤ av P k := by
  have ha : av P (fun i => 2*one (y i)-one i.1-one i.2.1) ≤ av P k := by
    apply av_le; rintro ⟨x,v,z⟩; cases x <;> cases v <;> cases z <;> norm_num [one,y,k,ham]
  have hb : av P (fun i => one i.1+one i.2.1-2*one (y i)) ≤ av P k := by
    apply av_le; rintro ⟨x,v,z⟩; cases x <;> cases v <;> cases z <;> norm_num [one,y,k,ham]
  have hc : av P (fun i => one i.1+one i.2.1-2*(one i.1*one i.2.1)) ≤ av P k := by
    apply av_le; rintro ⟨x,v,z⟩; cases x <;> cases v <;> cases z <;> norm_num [one,y,k,ham]
  rw [av_sub,av_sub,av_mul,moment_a,moment_b] at ha
  rw [av_sub,av_add,av_mul,moment_a,moment_b] at hb
  rw [av_sub,av_add,av_mul,moment_a,moment_b,moment_ab] at hc
  unfold Y
  exact ⟨by linarith,by linarith,by linarith⟩

def u (o : ℝ) (P : Post) := o*((a P+b P)/2-1/2)+s/2
def mix (o : ℝ) (P : Post) := s-u o P
def dir (o : ℝ) (P : Post) := o*mix o P/(1+mix o P)
def B (r : ℝ) (i : Cell) := r*sign i+k i-s

lemma dual_transport (P : Post) {o : ℝ} (ho : o = 1 ∨ o = -1) (hm : 0 ≤ mix o P) :
    dy P ≤ c P/(1+mix o P) - dir o P*Y P := by
  obtain ⟨h1,h2,h3⟩ := transport P
  have hl : dy P ≤ u o P - o*Y P := by
    unfold dy u
    rcases ho with rfl|rfl <;> linarith
  have ht : dy P ≤ c P - mix o P * u o P := by
    unfold dy mix u
    have hq : s^2 + 2*s = 1 := by unfold s; linarith [sq2]
    rcases ho with rfl|rfl <;> linarith only [hq,h3,sq_nonneg (a P-b P)]
  rw [dir,div_mul_eq_mul_div,← sub_div,le_div_iff₀ (by linarith : 0 < 1+mix o P)]
  linarith [mul_le_mul_of_nonneg_left hl hm]

lemma dual_gain {d : ℝ} (hd' : d < 1/2) (P : Post) {o : ℝ} (ho : o = 1 ∨ o = -1)
    (hm : 0 ≤ mix o P) :
    gain d P ≤ (1-2*d)/(1+mix o P)*c P - dir o P*X P +
      av P (fun i => B (dir o P) i * e d P i) := by
  have hb (i : Cell) : B (dir o P) i * e d P i =
      dir o P*(sign i*e d P i) - (1-k i)*e d P i + (1-s)*e d P i := by unfold B; ring
  simp_rw [hb]
  rw [gain,dx,X_eq d,av_add,av_sub,av_mul,av_mul]
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left (dual_transport P ho hm) (by linarith : 0 ≤ 1-2*d)]

lemma moment_B (P : Post) (r : ℝ) :
    av P (fun i => B r i ^ 2) = r^2 + (1-s)^2 + (1-a P-b P+2*(c P+a P*b P)) -
      2*r*(1-a P-b P) + 2*r*(1-s)*(-2*Y P) - 2*(1-s)*(1-av P k) := by
  have he (i : Cell) : B r i ^ 2 =
      (r^2+(1-s)^2) + (1-one i.1-one i.2.1+2*(one i.1*one i.2.1)) -
      2*r*(1-one i.1-one i.2.1) + 2*r*(1-s)*(1-2*one (y i)) -
      2*(1-s)*(1-k i) := by
    rcases i with ⟨x,v,z⟩
    cases x <;> cases v <;> cases z <;> simp [B,k,ham,y,sign,one] <;> ring
  simp_rw [he]
  rw [av_sub,av_add,av_sub,av_add,av_const,av_add,av_sub,av_sub,av_const,moment_a,moment_b,
    av_mul,moment_ab,av_mul,av_sub,av_sub,av_const,moment_a,moment_b,av_mul,av_sub,av_const,
    av_mul,av_mul,av_sub,av_const,Y]
  ring

open Lean in
run_cmd do
  for n in #[``transport, ``dual_transport, ``dual_gain, ``moment_B] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
