import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapModel
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityJoint
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerEntropy
import InfoTheory.Bridge.ChannelCoding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


open Shearer
open scoped Classical
variable {Ω : Type} [Fintype Ω]

def outputLaw (P : ProbDist Ω) (x : Ω → X) (W : DMC X Y) (f : Ω → A) :=
  ((Continuity.lift W x).joint P).map fun t => (t.2,f t.1)

def obs (P : ProbDist Ω) (x : Ω → X) (W : DMC X Y) (f : Ω → A) :=
  shannonEntropy (outputLaw P x W f)

def score (P : ProbDist Ω) (x : Ω → X) (W : DMC X Y) (f : Ω → A) (g : Ω → B) :=
  condMutualInfo (((Continuity.lift W x).joint P).map fun t => (f t.1,t.2,g t.1))

theorem score_eq (P : ProbDist Ω) (x : Ω → X) (W : DMC X Y) (f : Ω → A) (g : Ω → B) :
    score P x W f g = given P f g + obs P x W g - obs P x W (pair f g) := by
  let Q := (Continuity.lift W x).joint P
  have he : H Q (fun t => (f t.1,t.2,g t.1)) = H Q (fun t => (t.2,f t.1,g t.1)) := by
    apply H_eq;intro i j;simp;tauto
  unfold score condMutualInfo
  simp only [map_comp_eq,Function.comp_def]
  rw [Continuity.joint_input _ P (fun i => (f i,g i)),Continuity.joint_input _ P g]
  unfold H at he
  unfold obs outputLaw given H
  change shannonEntropy (P.map (pair f g)) + shannonEntropy (Q.map fun t => (t.2,g t.1)) -
    shannonEntropy (Q.map fun t => (f t.1,t.2,g t.1)) - _ = _
  rw [he]
  unfold Q pair
  ring

theorem output_mass (P : ProbDist Ω) (x : Ω → X) (W : DMC X Y) (f : Ω → A) (y : Y) (a : A) :
    (outputLaw P x W f).pmf (y,a) =
      ∑ i, if f i = a then P.pmf i * W.trans (x i) y else 0 := by
  simp only [outputLaw,ProbDist.map,DMC.joint,Continuity.lift,Fintype.sum_prod_type,Prod.mk.injEq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = a <;> simp [h]

lemma entropy_scale (P : ProbDist (Y × A)) {s : ℝ} (hs : 0 ≤ s) :
    ∑ y, ∑ a, negPLogP (s*P.pmf (y,a)) = s*shannonEntropy P + negPLogP s := by
  rw [← Fintype.sum_prod_type (f := fun t : Y × A => negPLogP (s*P.pmf t))]
  simp only [negPLogP_mul hs (P.nonneg _),Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,P.sum_one,one_mul,shannonEntropy]

theorem obs_tags (P : ProbDist Ω) (x : Ω → X) (W : DMC X Y) (V : DMC X Z)
    (f : Ω → A) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    obs P x (tags r hr W V) f =
    (1-r)*obs P x W f + r*obs P x V f + negPLogP (1-r) + negPLogP r := by
  have hl (y : Y) (a : A) : (outputLaw P x (tags r hr W V) f).pmf (.inl y,a) =
      (1-r)*(outputLaw P x W f).pmf (y,a) := by
    rw [output_mass,output_mass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [tags,Sum.elim_inl,mul_ite,mul_zero,mul_left_comm (P.pmf i)]
  have hu (z : Z) (a : A) : (outputLaw P x (tags r hr W V) f).pmf (.inr z,a) =
      r*(outputLaw P x V f).pmf (z,a) := by
    rw [output_mass,output_mass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [tags,Sum.elim_inr,mul_ite,mul_zero,mul_left_comm (P.pmf i)]
  unfold obs
  rw [shannonEntropy,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp_rw [hl,hu]
  rw [entropy_scale _ (sub_nonneg.mpr hr.2),entropy_scale _ hr.1]
  ring

theorem score_tags (P : ProbDist Ω) (x : Ω → X) (W : DMC X Y) (V : DMC X Z)
    (f : Ω → A) (g : Ω → B) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    score P x (tags r hr W V) f g =
      (1-r)*score P x W f g + r*score P x V f g := by
  simp only [score_eq,obs_tags]
  ring

open Lean in
run_cmd do
  for n in #[``score_eq, ``output_mass, ``obs_tags, ``score_tags] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
