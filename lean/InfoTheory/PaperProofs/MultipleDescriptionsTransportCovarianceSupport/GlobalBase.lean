import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureClosure
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology

open Structure InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

abbrev Bits := Symbols Bool Bool Bool Bool
abbrev Atom := Slice Bool Bool Bool Bool
def fair : ProbDist Bool := ProbDist.uniform
def ham (x y : Bool) : ℝ := if x = y then 0 else 1
def dHam : Dist Bool Bool Bool Bool := ⟨ham,ham,ham⟩
def sym (R d D : ℝ) : Point := ![R/2,R/2,d,D,D]
def caps (r s d l b : ℝ) : Point := ![r,s,d,l,b]
def sumRate (eg : Bool) (D : ℝ) := sInf {r | ∃ u v a b, caps u v 0 a b ∈ raw dHam fair eg ∧
  (a+b)/2 ≤ D ∧ r = u+v}

lemma fair_pmf (x : Bool) : fair.pmf x = 1/2 := by simp [fair,ProbDist.uniform]

lemma fair_entropy : shannonEntropy fair = 1 := by
  rw [shannonEntropy,Fintype.sum_bool,fair_pmf,fair_pmf]
  norm_num [negPLogP,log2,Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Real.log_inv,Real.log_pos (by norm_num : (1:ℝ)<2) |>.ne']
  <;> field_simp [Real.log_pos (by norm_num : (1:ℝ)<2) |>.ne']
  <;> ring

lemma rate_gap {Ω X A B C : Type} [Fintype Ω] [Fintype X] [Fintype A] [Fintype B] [Fintype C]
    (P : ProbDist Ω) (x : Ω → X) (a : Ω → A) (b : Ω → B) (v : Ω → C)
    (ha : determines v a) (hb : determines v b) :
    H P x + given P x v ≤ given P x a + given P x b + mi P a b := by
  have h : given P x v ≤ given P x (pair a b) :=
    given_le P x fun i j e => Prod.ext (ha i j e) (hb i j e)
  have k : H P (pair x (pair a b)) + H P x ≤ H P (pair x a) + H P (pair x b) :=
    H_sub P (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.fst e)
      (by intro i j;simp [pair];tauto)
  unfold mi given at *
  linarith

theorem individual_sum (t : Atom) :
    costs dHam fair t 0 + costs dHam fair t 1 ≤ costs dHam fair t 5 := by
  have g := rate_gap (law t) src fst snd Prod.snd
    (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg (fun v => v.2.1) e)
  simp [costs]
  unfold mi given at *
  linarith

open Lean in
run_cmd do
  for n in #[``fair_pmf, ``fair_entropy, ``rate_gap, ``individual_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
