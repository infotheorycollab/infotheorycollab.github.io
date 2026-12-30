import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveBase
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.TensorLaw

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

abbrev Cell := Bool × Bool × Bool
abbrev Post := Table Cell × (Cell → ↥(Icc (0:ℝ) 1))
abbrev w (P : Post) (b : Cell) := P.1.val b
abbrev pr (P : Post) (b : Cell) := (P.2 b).val
def av (P : Post) (g : Cell → ℝ) := ∑ b, w P b * g b
def e (d : ℝ) (P : Post) (b : Cell) := pr P b - d
def one (x : Bool) : ℝ := if x then 1 else 0
def y (b : Cell) := b.2.2
def side (b : Cell) := (b.1,b.2.1)
def sign (b : Cell) := 1-2*one (y b)
def k (b : Cell) := ham (y b) b.1 + ham (y b) b.2.1
def Y (P : Post) := av P (fun b => one (y b)) - 1/2
def R (P : Post) := (law P.1).map side
def a (P : Post) := (R P).fst.pmf true
def b (P : Post) := (R P).snd.pmf true
def c (P : Post) := cov (R P)
def X (P : Post) := av P (fun i => one (y i) + sign i * pr P i) - 1/2
def dy (P : Post) := (s-av P k)/2
def dx (d : ℝ) (P : Post) := (1-2*d)*dy P - av P (fun i => (1-k i)*e d P i)
def gain (d : ℝ) (P : Post) := dx d P + (1-s)*av P (e d P)
def z (d : ℝ) (P : Post) := av P (fun i => binaryKL d (e d P i))
def J (d : ℝ) (P : Post) := (1-binaryEntropy (1/2+X P)) + mutualInfo (R P) + z d P

lemma w_nonneg (P : Post) (i : Cell) : 0 ≤ w P i := P.1.property.1 i
lemma w_sum (P : Post) : ∑ i, w P i = 1 := P.1.property.2
lemma pr_lo (P : Post) (i : Cell) : 0 ≤ pr P i := (P.2 i).property.1
lemma pr_hi (P : Post) (i : Cell) : pr P i ≤ 1 := (P.2 i).property.2

lemma av_const (P : Post) (r : ℝ) : av P (fun _ => r) = r := by
  rw [av,← Finset.sum_mul,w_sum,one_mul]
lemma av_add (P : Post) (f g : Cell → ℝ) :
    av P (fun i => f i+g i) = av P f + av P g := by simp [av,mul_add,Finset.sum_add_distrib]
lemma av_sub (P : Post) (f g : Cell → ℝ) :
    av P (fun i => f i-g i) = av P f - av P g := by simp [av,mul_sub,Finset.sum_sub_distrib]
lemma av_mul (P : Post) (r : ℝ) (f : Cell → ℝ) :
    av P (fun i => r*f i) = r*av P f := by simp [av,Finset.mul_sum,mul_left_comm]

theorem X_eq (d : ℝ) (P : Post) :
    X P = (1-2*d)*Y P + av P (fun i => sign i*e d P i) := by
  unfold X Y
  have he (i : Cell) : one (y i) + sign i*pr P i =
      d + (1-2*d)*one (y i) + sign i * e d P i := by unfold sign e; ring
  simp_rw [he]
  rw [av_add, av_add, av_const, av_mul]
  ring

def postProb (P : Post) (x : Bool) (i : Cell) :=
  if x = y i then 1-pr P i else pr P i

lemma post_expect (P : Post) (i : Cell) (f : Bool → ℝ) :
    ∑ x, w P i * postProb P x i * f x =
    w P i * ((1-pr P i)*f (y i) + pr P i*f (!(y i))) := by
  cases he : y i <;> simp [postProb,he,Fintype.sum_bool] <;> ring

def atom (P : Post) : Atom := by
  refine ⟨fun v => w P v.2 * postProb P v.1 v.2, fun v =>
    mul_nonneg (w_nonneg P v.2) ?_, ?_⟩
  · unfold postProb
    split
    · exact sub_nonneg.mpr (pr_hi P _)
    exact pr_lo P _
  · rw [Fintype.sum_prod_type_right, ← w_sum P]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa using post_expect P i (fun _ => 1)

lemma all_atoms (t : Atom) : ∃ P : Post, atom P = t := by
  let r i := t.val (y i,i) + t.val (!(y i),i)
  have he i : r i = ∑ x, t.val (x,i) := by
    unfold r; cases y i <;> simp [Fintype.sum_bool, add_comm]
  have hr i : 0 ≤ r i := add_nonneg (t.property.1 _) (t.property.1 _)
  have hs : ∑ i, r i = 1 := by simp_rw [he]; rw [← Fintype.sum_prod_type_right]; exact t.property.2
  have hu i : t.val (!(y i),i) / r i ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (t.property.1 _) (hr i),?_⟩
    rcases (hr i).eq_or_lt with h | h
    · simp [← h]
    rw [div_le_iff₀ h, one_mul]
    exact le_add_of_nonneg_left (t.property.1 _)
  let P : Post := (⟨r,hr,hs⟩,fun i => ⟨_,hu i⟩)
  refine ⟨P, Subtype.ext (funext ?_)⟩
  rintro ⟨x,i⟩
  change r i * (if x = y i then 1-t.val (!(y i),i)/r i else t.val (!(y i),i)/r i) = t.val (x,i)
  have hm : r i * (t.val (!(y i),i)/r i) = t.val (!(y i),i) := by
    rcases (hr i).eq_or_lt with h|h
    · rw [← h,zero_mul]; unfold r at h
      linarith [t.property.1 (y i,i), t.property.1 (!(y i),i)]
    exact mul_div_cancel₀ _ h.ne'
  split
  · rename_i h
    rw [mul_sub, mul_one, hm,h]
    unfold r; ring
  · rename_i h
    rw [show x = !(y i) by cases x <;> cases ht : y i <;> simp_all]
    exact hm

open Lean in
run_cmd do
  for n in #[``X_eq, ``atom, ``all_atoms] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
