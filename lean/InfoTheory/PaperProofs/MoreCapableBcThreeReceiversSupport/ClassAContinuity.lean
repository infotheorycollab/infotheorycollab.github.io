import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassACompression
import InfoTheory.Known.Channels
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
open Set Filter Topology
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open InfoTheory.Known

lemma entropy_cont : Continuous negPLogP := by
  have h : negPLogP = fun p => Real.negMulLog (max p 0) / Real.log 2 := by
    funext p
    rcases le_or_gt p 0 with hp | hp
    · simp [negPLogP,hp,max_eq_right hp]
    · rw [max_eq_left hp.le,Known.negPLogP_eq_negMulLog hp.le]
  rw [h]
  exact (Real.continuous_negMulLog.comp (continuous_id.max continuous_const)).div_const _

variable {S : Type} [TopologicalSpace S] {K : ℕ}

lemma mi_cont (A : DMC X Y) (p : S → ProbDist X)
    (hp : ∀ x, Continuous (fun s => (p s).pmf x)) :
    Continuous (fun s => A.mutualInfo (p s)) := by
  simp_rw [mutualInfo_eq_entropy_output_sub]
  apply Continuous.sub
  · apply continuous_finsetSum
    intro y _
    apply entropy_cont.comp
    change Continuous (fun s => ∑ x, (p s).pmf x * A.trans x y)
    exact continuous_finsetSum _ (fun x _ => (hp x).mul continuous_const)
  · exact continuous_finsetSum _ (fun x _ => (hp x).mul continuous_const)

def expect {D : Type} {N : ℕ} (f : D → ℝ) (p : Pack N D) :=
  ∑ i, p.2.1.val i * f (p.2.2 i)

lemma expect_cont (f : S → ℝ) (hf : Continuous f) :
    Continuous (expect f : Pack K S → ℝ) := by
  apply continuous_sigma_iff.mpr
  intro n
  change Continuous (fun p : Table (Fin n.val) × (Fin n.val → S) =>
    ∑ i, p.1.val i * f (p.2 i))
  exact continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
      (hf.comp ((continuous_apply i).comp continuous_snd)))

lemma table_cont (x : X) : Continuous (fun p : Table X => (law p).pmf x) :=
  (continuous_apply x).comp continuous_subtype_val

lemma layer_mix_cont (x : X) : Continuous (fun s : SmallLayer X => (layer s).mix.pmf x) :=
  expect_cont (K := Fintype.card X + 2) _ (table_cont x)

lemma layer_mi_cont (A : DMC X Y) :
    Continuous (fun s : SmallLayer X => A.mutualInfo (layer s).mix) :=
  mi_cont A (fun s => (layer s).mix) layer_mix_cont

lemma layer_avg_cont (A : DMC X Y) :
    Continuous (fun s : SmallLayer X => (layer s).avg A) :=
  expect_cont (K := Fintype.card X + 2) _ (mi_cont A law table_cont)

lemma layer_info_cont (A : DMC X Y) :
    Continuous (fun s : SmallLayer X => (layer s).info A) :=
  (layer_mi_cont A).sub (layer_avg_cont A)

lemma tower_mix_cont (x : X) :
    Continuous (fun s : SmallTower X => (tower s).outer.mix.pmf x) :=
  expect_cont (K := Fintype.card X + 4) _ (layer_mix_cont x)

lemma tower_mi_cont (A : DMC X Y) :
    Continuous (fun s : SmallTower X => A.mutualInfo (tower s).outer.mix) :=
  mi_cont A (fun s => (tower s).outer.mix) tower_mix_cont

lemma tower_avg_cont (A : DMC X Y) :
    Continuous (fun s : SmallTower X => (tower s).avg A) :=
  expect_cont (K := Fintype.card X + 4) _ (layer_avg_cont A)

lemma tower_outer_cont (A : DMC X Y) :
    Continuous (fun s : SmallTower X => (tower s).outer.avg A) :=
  expect_cont (K := Fintype.card X + 4) _ (layer_mi_cont A)

lemma tower_info_cont (A : DMC X Y) :
    Continuous (fun s : SmallTower X => (tower s).outer.info A) :=
  (tower_mi_cont A).sub (tower_outer_cont A)

lemma tower_middle_cont (A : DMC X Y) :
    Continuous (fun s : SmallTower X => (tower s).middle A) :=
  (tower_outer_cont A).sub (tower_avg_cont A)

example : CompactSpace (SmallLayer X) := inferInstance
example : CompactSpace (SmallTower X) := inferInstance

open Lean in
run_cmd do
  for n in #[``entropy_cont, ``mi_cont, ``expect, ``expect_cont, ``table_cont, ``layer_mix_cont, ``layer_mi_cont, ``layer_avg_cont, ``layer_info_cont, ``tower_mix_cont, ``tower_mi_cont, ``tower_avg_cont, ``tower_outer_cont, ``tower_info_cont, ``tower_middle_cont] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
end
