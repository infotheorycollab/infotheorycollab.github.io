import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveZero

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

def L := 2/log 2
def Ld (d : ℝ) := 1/(2*log 2*d*(1-d))
def bc (d v : ℝ) := coeff d v + coeff (1-d) (-v)
def mf (P : Post) := factor (a P) (b P) (c P)
def ec (d : ℝ) (U P : Post) (i : Cell) := if e d U i = 0 then bc d (e d P i) else L
def weight (eg : Bool) (r : ℝ) : ℝ := if eg then 0 else -r
def normSq (eg : Bool) (d o : ℝ) (U P : Post) :=
  ((1-2*d)/(1+mix o P))^2 / mf P + weight eg (dir o P)^2 / L +
    av P (fun i => B (dir o P) i ^ 2 / ec d U P i)

variable {d o : ℝ} {U P : Post}
lemma Lpos : 0 < L := div_pos (by norm_num) logtwo

lemma Ldpos (hd : 0 < d) (hd' : d < 1/2) : 0 < Ld d := by
  unfold Ld; have := logtwo; have : 0 < 1-d := by linarith
  positivity

lemma bc_zero (hd : 0 < d) (hd' : d < 1/2) : bc d 0 = Ld d := by
  simp only [bc,coeff,zero_div,neg_zero,shape_zero,Ld]
  have := logtwo;have : 0 < 1-d := by linarith
  field_simp
  ring

lemma mf_eq (ha : 0 < a P) (ha' : a P < 1) (hb : 0 < b P) (hb' : b P < 1) :
    mutualInfo (R P) = mf P * (c P)^2 := mi_shape (R P) ha ha' hb hb'

lemma Optimal.mf_eq (h : Optimal P o) : mf P = K := by
  rw [mf,h.cov,← h.ca]
  have ha := h.range.1
  have ha' := sub_pos.mpr h.range.2
  have := logtwo
  simp only [factor, coeff, zero_div, neg_zero, shape_zero]
  calc
    _ = 1/(2*log 2*(a P*(1-a P))^2) := by field_simp; ring
    _ = K := by rw [h.prod,mul_pow,q_sq,K]; ring

lemma ec_valid (hd : 0 < d) (hd' : d < 1/2) (U P : Post) (i : Cell) :
    0 < ec d U P i ∧ ec d U P i * (e d P i)^2 ≤ binaryKL d (e d P i) := by
  rw [ec]
  split
  · have he := binary_shape hd (by linarith : d < 1) (e d P i)
    change _ = bc d (e d P i) * _ at he
    refine ⟨?_,he.symm.le⟩
    by_cases h : e d P i = 0
    · rw [h,bc_zero hd hd'];exact Ldpos hd hd'
    have ha := cell_lower hd hd' P i
    rw [he] at ha
    exact lt_of_lt_of_le Lpos (le_of_mul_le_mul_right ha (sq_pos_of_ne_zero h))
  exact ⟨Lpos,cell_lower hd hd' P i⟩

lemma young {r : ℝ} (hr : 0 < r) (t a x : ℝ) :
    2*t*(a*x) ≤ r*x^2 + t^2*(a^2/r) := by
  field_simp
  linarith only [sq_nonneg (r*x-t*a)]

lemma posterior_young (hd : 0 < d) (hd' : d < 1/2) (U P : Post) (r t : ℝ) :
    2*t*av P (fun i => B r i * e d P i) ≤
      z d P + t^2 * av P (fun i => B r i^2 / ec d U P i) := by
  rw [z,← av_mul,← av_mul,← av_add]
  refine av_le P fun i => (young (ec_valid hd hd' U P i).1 t _ _).trans ?_
  exact add_le_add_left (ec_valid hd hd' U P i).2 _

lemma gain_young (hd : 0 < d) (hd' : d < 1/2) (eg : Bool) (U P : Post)
    (hX : eg = true → X P = 0) (ho : o = 1 ∨ o = -1)
    (hm : 0 ≤ mix o P) (hf : 0 < mf P) (ha : 0 < a P) (ha' : a P < 1)
    (hb : 0 < b P) (hb' : b P < 1) (t : ℝ) (ht : 0 ≤ t) :
    2*t*gain d P ≤ J d P + t^2*normSq eg d o U P := by
  have hy := mul_le_mul_of_nonneg_left (dual_gain hd' P ho hm) (show 0 ≤ 2*t by positivity)
  have hx := young Lpos t (weight eg (dir o P)) (X P)
  have hw : weight eg (dir o P) * X P = -(dir o P * X P) := by
    cases eg
    · simp [weight]
    simp [hX rfl]
  rw [hw] at hx
  have hX' : L * X P ^ 2 ≤ 1 - binaryEntropy (1/2+X P) :=
    central_lower (x_range P).1 (x_range P).2
  rw [J,normSq,mf_eq ha ha' hb hb']
  linarith only [hy,hx,hX',posterior_young hd hd' U P (dir o P) t,
    young hf t ((1-2*d)/(1+mix o P)) (c P)]

lemma norm_optimal (hd : 0 < d) (hd' : d < 1/2) (eg : Bool)
    (hj : J d U = 0) (h : Optimal U o) : normSq eg d o U U = 1/(gamma eg*K) := by
  have he := (zero_errors hd hd' U hj).2.2
  have hm : av U (fun i => B (dir o U) i^2 / ec d U U i) = q^2/Ld d := by
    rw [← h.var,av,av,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases he i with hz|hz
    · simp [hz]
    simp [ec,hz,bc_zero hd hd',mul_div_assoc]
  rw [normSq,hm,h.mix_eq,h.mf_eq,h.dir_eq,div_pow,
    show (1+s)^2=2 by unfold s; simpa using sq2]
  have h₁ := logtwo
  have h₂ := q_pos
  have h₃ : 0 < 1-d := by linarith
  cases eg <;> rcases h.ori with rfl|rfl <;>
    simp [weight,gamma,K,L,Ld] <;> field_simp <;> ring

open Lean in
run_cmd do
  for n in #[``ec_valid, ``gain_young, ``norm_optimal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
