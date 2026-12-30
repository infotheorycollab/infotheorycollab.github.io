import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Signal
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.PrivateInfo
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Layers
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset
namespace Signal
variable {X Z Y : Type} [Fintype X] [Fintype Z] [Fintype Y] [Nonempty Y]
  {n k : ℕ} (p : ProbDist X) (W : X → ProbDist Z) (d : X → Y → ℝ)
  {a : Signal X n} {b : Fin n → Signal X k}
  {s : Coordinates p.pmf n} {t : ∀ i, Coordinates (s.r i) k}

theorem common_info (ha : s.realizes a) :
    condMutualInfo (commonLaw p W a) = (Layer.ofChannel W d).common s.split := by
  apply Posterior.info_average _ W (q := p.pmf) s.split.own s.w s.r
    s.hw.1 s.hr s.split.coordinate
  intro x i z
  change p.pmf x * (a x).pmf i * (W x).pmf z = _
  rw [ha x i,mul_assoc]

theorem joint_factor (ha : s.realizes a) (hb : ∀ i, (t i).realizes (b i))
    (x : X) (j : Fin k) (i : Fin n) (z : Z) :
    (privateLaw p W a b).pmf (x,j,i,z) =
      s.w i * (t i).w j * ((t i).r j x * (W x).pmf z) := by
  change p.pmf x * (a x).pmf i * (b i x).pmf j * (W x).pmf z = _
  rw [ha x i,mul_assoc (s.w i),hb i x j]
  ring

theorem private_info (ha : s.realizes a) (hb : ∀ i, (t i).realizes (b i)) :
    condMutualInfo (privateLaw p W a b) =
      (Layer.ofChannel W d).priv s.split (fun i => (t i).split) :=
  Posterior.private_average _ W s.w s.r (fun i => (t i).w) (fun i => (t i).r)
    s.hw.1 s.hr (fun i => (t i).hw.1) (fun i => (t i).hr)
    (fun i => (t i).split.coordinate) (joint_factor p W ha hb)

def expected (a : Signal X n) (b : Fin n → Signal X k)
    (g : Fin n → Fin k → Z → Y) :=
  ∑ u : X × Fin k × Fin n × Z, (privateLaw p W a b).pmf u *
    d u.1 (g u.2.2.1 u.2.1 u.2.2.2)

theorem expected_eq (ha : s.realizes a) (hb : ∀ i, (t i).realizes (b i))
    (g : Fin n → Fin k → Z → Y) :
    expected p W d a b g = ∑ i, s.w i * ∑ j, (t i).w j *
      Posterior.risk W d ((t i).r j) (g i j) := by
  unfold expected
  rw [Fintype.sum_prod_type_right]
  simp only [Fintype.sum_prod_type,joint_factor p W ha hb]
  rw [sum_comm]
  simp only [Posterior.risk,Posterior.loss,mul_sum,mul_assoc]

theorem least_distortion (ha : s.realizes a) (hb : ∀ i, (t i).realizes (b i)) :
    IsLeast (Set.range (expected p W d a b))
      ((Layer.ofChannel W d).distortion s.split (fun i => (t i).split)) := by
  constructor
  · choose g hg using fun i j => Posterior.attained W d ((t i).r j)
    refine ⟨g,?_⟩
    rw [expected_eq p W d ha hb]
    apply sum_congr rfl
    intro i _
    apply congrArg (s.w i * ·)
    apply sum_congr rfl
    intro j _
    exact congrArg ((t i).w j * ·) (hg i j).symm
  · rintro _ ⟨g,rfl⟩
    rw [expected_eq p W d ha hb]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Posterior.bayes_le W d _ (g i j)) ((t i).hw.1 j)) (s.hw.1 i)

end Signal

open Lean in
run_cmd do
  for n in #[``Signal.common_info, ``Signal.joint_factor, ``Signal.private_info, ``Signal.expected_eq, ``Signal.least_distortion] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
