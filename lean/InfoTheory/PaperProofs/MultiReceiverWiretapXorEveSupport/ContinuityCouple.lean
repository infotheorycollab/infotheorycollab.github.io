import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityProduct
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
open InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


def paired (W W' : DMC X Y) : DMC X (Y × Y) :=
  ⟨fun x => (maxCoupling (row W x) (row W' x)).pmf,
    fun x => (maxCoupling (row W x) (row W' x)).nonneg,
    fun x => (maxCoupling (row W x) (row W' x)).sum_one⟩

lemma paired_left (W W' : DMC X Y) (x : X) : (row (paired W W') x).map Prod.fst = row W x :=
  (map_left _).trans (maxCoupling_fst _ _)

lemma paired_right (W W' : DMC X Y) (x : X) : (row (paired W W') x).map Prod.snd = row W' x :=
  (map_right _).trans (maxCoupling_snd _ _)

def mismatch (t : Y × Y) : ℝ := by classical exact if t.2 ≠ t.1 then 1 else 0

lemma error_as_sum (P : ProbDist (Y × Y)) :
    estErrorProb P id = ∑ t, P.pmf t * mismatch t := by
  classical
  simp [estErrorProb,mismatch,mul_ite]

-- Local form of MarkovSource.sum_map_mul, avoiding the full Bridge import.
private lemma weighted_push (f : A → B) (P : ProbDist A) (g : B → ℝ) :
    ∑ b, (P.map f).pmf b * g b = ∑ a, P.pmf a * g (f a) := by
  classical
  simp only [ProbDist.map, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

lemma err_transmitted (D : DMC X Z) (f : Z → Y × Y) (P : ProbDist (A × X)) {δ : ℝ}
    (h : ∀ x, estErrorProb ((row D x).map f) id ≤ δ) :
    estErrorProb ((transmitted D P).map fun t => f t.2) id ≤ δ := by
  rw [error_as_sum,transmitted,map_comp_eq,weighted_push,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a, P.pmf a * δ := by
      refine Finset.sum_le_sum fun a _ => ?_
      have H := mul_le_mul_of_nonneg_left (h a.2) (P.nonneg a)
      rw [error_as_sum,weighted_push,Finset.mul_sum] at H
      simp only [DMC.joint,lift,Function.comp_def,mul_assoc]
      exact H
    _ = δ := by rw [← Finset.sum_mul,P.sum_one,one_mul]

theorem coord_err {W W' : DMC X Y} {δ : ℝ} (h : Close W W' δ) (p : Prefix X) (i : Fin p.n) :
    estErrorProb ((transmitted ((paired W W').power p.n) p.law).map fun t => t.2 i) id ≤ δ := by
  refine err_transmitted ((paired W W').power p.n) (fun y => y i) p.law ?_
  intro x
  rw [coordinate_power]
  exact (maxCoupling_estErrorProb (row W (x i)) (row W' (x i))).trans_le (h (x i))

open Lean in
run_cmd do
  for n in #[``coord_err, ``paired_left, ``paired_right] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
end
