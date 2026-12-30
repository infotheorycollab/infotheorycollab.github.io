import InfoTheory.Known.Channels
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.Model

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

namespace Ratio
open Real

/-- Scalar contribution to the relative entropy in nats with linear terms
included so that each contribution is nonnegative on supported cells. -/
def gap (a q : ℝ) := a*(log a-log q)-a+q
def out (A : DMC X Y) (P : ProbDist X) (y : Y) := (A.joint P).snd.pmf y
def cell (A : DMC X Y) (P : ProbDist X) (x : X) (y : Y) :=
  P.pmf x * gap (A.trans x y) (out A P y)
def natInfo (A : DMC X Y) (P : ProbDist X) := ∑ x, ∑ y, cell A P x y

lemma mass_log {a : ℝ} (ha : 0 ≤ a) : negPLogP a * log 2 = -a*log a := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,negPLogP]
  rw [negPLogP,ite_eq_right h.not_ge,log2,mul_assoc,
    div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']

lemma natInfo_eq (A : DMC X Y) (P : ProbDist X) :
    natInfo A P = A.mutualInfo P * log 2 := by
  rw [Known.mutualInfo_eq_entropy_output_sub,shannonEntropy,sub_mul,Finset.sum_mul,
    Finset.sum_mul]
  unfold natInfo
  rw [Finset.sum_comm]
  have h : (∑ x, (P.pmf x * ∑ y, negPLogP (A.trans x y)) * log 2) =
      ∑ y, ∑ x, P.pmf x * (negPLogP (A.trans x y) * log 2) := by
    rw [Finset.sum_comm (f := fun y x => P.pmf x * (negPLogP (A.trans x y) * log 2))]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [h,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have he : ∑ x, P.pmf x * A.trans x y = out A P y := rfl
  rw [mass_log ((A.joint P).snd.nonneg _)]
  change _ = -out A P y * log (out A P y) - _
  simp only [cell,gap,mass_log (A.nonneg _ _),mul_sub,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  simp only [← mul_assoc,← Finset.sum_mul,he,P.sum_one,mul_neg,neg_mul,Finset.sum_neg_distrib]
  ring

lemma out_mem (A : DMC X Y) (P : ProbDist X) (y : Y) : out A P y ∈ Icc (0:ℝ) 1 :=
  ⟨(A.joint P).snd.nonneg y,Bridge.pmf_le_one _ _⟩

lemma row_mem (A : DMC X Y) (x : X) (y : Y) : A.trans x y ∈ Icc (0:ℝ) 1 :=
  ⟨A.nonneg _ _, (Finset.single_le_sum (f := A.trans x)
    (fun _ _ => A.nonneg _ _) (Finset.mem_univ y)).trans (A.sum_one x).le⟩

lemma out_lower (A : DMC X Y) (P : ProbDist X) (x : X) (y : Y) :
    P.pmf x * A.trans x y ≤ out A P y :=
  Finset.single_le_sum (f := fun i => P.pmf i * A.trans i y)
    (fun _ _ => mul_nonneg (P.nonneg _) (A.nonneg _ _)) (Finset.mem_univ x)

lemma gap_lower {a q : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (h : a = 0 ∨ 0 < q) : (a-q)^2 ≤ 4*gap a q := by
  rcases ha.1.eq_or_lt with e|hp
  · rw [← e,gap]; nlinarith [hq.1,hq.2]
  have hq' := h.resolve_left hp.ne'
  have u := sqrt_pos.mpr hp
  have v := sqrt_pos.mpr hq'
  have l := log_le_sub_one_of_pos (div_pos v u)
  rw [log_div v.ne' u.ne',log_sqrt hq.1,log_sqrt ha.1] at l
  have g : (sqrt a - sqrt q)^2 ≤ gap a q := by
    have j : a * (sqrt q / sqrt a) = sqrt a * sqrt q := by
      rw [← mul_div_assoc,div_eq_iff u.ne']
      nlinarith [congrArg (fun z : ℝ => z * sqrt q) (sq_sqrt hp.le)]
    unfold gap
    have k := mul_le_mul_of_nonneg_left l hp.le
    rw [mul_sub a _ 1,j] at k
    nlinarith [sq_sqrt hp.le,sq_sqrt hq.1]
  have m : (sqrt a + sqrt q)^2 ≤ 4 := by
    nlinarith [sq_sqrt hp.le,sq_sqrt hq.1,ha.2,hq.2,sq_nonneg (sqrt a-sqrt q)]
  have e : a-q = (sqrt a+sqrt q)*(sqrt a-sqrt q) := by
    nlinarith [sq_sqrt hp.le,sq_sqrt hq.1]
  rw [e,mul_pow]
  exact mul_le_mul m g (sq_nonneg _) (by norm_num)

lemma gap_upper {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    q * gap a q ≤ (a-q)^2 := by
  rcases ha.eq_or_lt with e|hp
  · rw [← e,gap]; ring_nf;exact le_rfl
  have h := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne',le_sub_iff_add_le,le_div_iff₀ hq] at h
  unfold gap
  nlinarith [mul_le_mul_of_nonneg_left h ha]

lemma cell_lower (A : DMC X Y) (P : ProbDist X) (x : X) (y : Y) :
    P.pmf x*(A.trans x y-out A P y)^2 ≤ 4*cell A P x y := by
  rcases (P.nonneg x).eq_or_lt with e|h
  · simp [cell,← e]
  have g := gap_lower (row_mem A x y) (out_mem A P y)
    ((A.nonneg x y).eq_or_lt.imp Eq.symm (fun k => (mul_pos h k).trans_le (out_lower A P x y)))
  unfold cell
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left g h.le

lemma cell_nonneg (A : DMC X Y) (P : ProbDist X) (x : X) (y : Y) :
    0 ≤ cell A P x y := by
  linarith [cell_lower A P x y,mul_nonneg (P.nonneg x) (sq_nonneg (A.trans x y-out A P y))]

lemma cell_le (A : DMC X Y) (P : ProbDist X) (x : X) (y : Y) :
    cell A P x y ≤ natInfo A P :=
  (Finset.single_le_sum (f := cell A P x) (fun _ _ => cell_nonneg _ _ _ _)
    (Finset.mem_univ y)).trans (Finset.single_le_sum (f := fun j => ∑ i, cell A P j i)
      (fun _ _ => Finset.sum_nonneg fun _ _ => cell_nonneg _ _ _ _) (Finset.mem_univ x))

lemma nat_nonneg (A : DMC X Y) (P : ProbDist X) : 0 ≤ natInfo A P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => cell_nonneg _ _ _ _

end Ratio

open Lean in
run_cmd do
  for n in #[``Ratio.natInfo_eq, ``Ratio.gap_lower, ``Ratio.gap_upper, ``Ratio.cell_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
