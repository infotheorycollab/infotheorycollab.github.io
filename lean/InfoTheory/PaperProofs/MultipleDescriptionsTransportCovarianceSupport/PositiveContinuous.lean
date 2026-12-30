import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveDual

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

variable {d o : ℝ} {U : Post}

@[fun_prop] theorem atom_cont : Continuous atom := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  change Continuous (fun P => w P v.2 * postProb P v.1 v.2)
  unfold postProb
  have hw : Continuous (fun P : Post => w P v.2) :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
  have hp : Continuous (fun P : Post => pr P v.2) :=
    continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd)
  split
  · exact hw.mul (continuous_const.sub hp)
  exact hw.mul hp

lemma J_cont (hd : 0 < d) (hd' : d < 1/2) : Continuous (J d) := by
  have h : J d = fun P => slack d (atom P) := funext fun P => (slack_eq hd hd' P).symm
  rw [h]
  unfold slack
  have hc := (costs_cont dHam Global.fair).comp atom_cont
  exact ((continuous_apply 5 |>.comp hc).sub continuous_const).add
    (continuous_const.mul ((continuous_apply 2 |>.comp hc).sub continuous_const))

lemma gain_cont (d : ℝ) : Continuous (gain d) := by
  have h : gain d = fun P => improvement d (atom P) := funext fun P => (gain_eq d P).symm
  rw [h]
  unfold improvement
  have hc := (costs_cont dHam Global.fair).comp atom_cont
  exact (continuous_const.sub (((continuous_apply 3 |>.comp hc).add
    (continuous_apply 4 |>.comp hc)).div_const _)).add
      (continuous_const.mul ((continuous_apply 2 |>.comp hc).sub continuous_const))

@[fun_prop] lemma a_cont : Continuous a := by
  rw [show a = fun P => av P (fun i => one i.1) from funext fun P => (moment_a P).symm]
  exact (cost_cont _).comp continuous_fst
@[fun_prop] lemma b_cont : Continuous b := by
  rw [show b = fun P => av P (fun i => one i.2.1) from funext fun P => (moment_b P).symm]
  exact (cost_cont _).comp continuous_fst
@[fun_prop] lemma c_cont : Continuous c := by
  rw [show c = fun P => av P (fun i => one i.1*one i.2.1) - a P*b P from
    funext fun P => by rw [moment_ab];ring]
  exact ((cost_cont _).comp continuous_fst).sub (a_cont.mul b_cont)
@[fun_prop] lemma mix_cont (o : ℝ) : Continuous (mix o) := by unfold mix u; fun_prop

lemma bc_cont {T : Type*} [TopologicalSpace T] {x : T} {v : T → ℝ}
    (hd : 0 < d) (hd' : d < 1/2) (hv : ContinuousAt v x) (hz : v x = 0) :
    ContinuousAt (fun i => bc d (v i)) x :=
  (coeff_cont (q := fun _ => d) continuousAt_const hv hd hz).add
    (coeff_cont (q := fun _ => 1-d) continuousAt_const hv.neg
      (show 0 < 1-d by linarith) (by simp [hz]))

lemma ec_cont (hd : 0 < d) (hd' : d < 1/2) (U : Post) (i : Cell) :
    ContinuousAt (fun P => ec d U P i) U := by
  by_cases he : e d U i = 0
  · simp only [ec,he,↓reduceIte]
    exact bc_cont (v := fun P => e d P i) hd hd' (by unfold e; fun_prop) he
  simp only [ec,he,↓reduceIte]
  exact continuousAt_const

lemma mf_cont {P : Post} (hc : c P = 0) (ha : 0 < a P) (ha' : a P < 1)
    (hb : 0 < b P) (hb' : b P < 1) : ContinuousAt mf P := by
  have h₁ := sub_pos.mpr ha'
  have h₂ := sub_pos.mpr hb'
  unfold mf factor
  refine ContinuousAt.add (ContinuousAt.add (ContinuousAt.add ?_ ?_) ?_) ?_ <;>
    apply coeff_cont <;> first | fun_prop | positivity | simp [hc]

lemma norm_cont (hd : 0 < d) (hd' : d < 1/2) (eg : Bool)
    (h : Optimal U o) : ContinuousAt (normSq eg d o U) U := by
  have ha := h.range
  have hb : 0 < b U ∧ b U < 1 := by rw [← h.ca]; exact ha
  have hm := mf_cont h.cov ha.1 ha.2 hb.1 hb.2
  have hn : mf U ≠ 0 := by rw [h.mf_eq]; exact K_pos.ne'
  have hr : 1+mix o U ≠ 0 := by rw [h.mix_eq]; linarith [s_pos]
  have hv : ContinuousAt (dir o) U :=
    (continuousAt_const.mul (mix_cont o).continuousAt).div
      (continuousAt_const.add (mix_cont o).continuousAt) hr
  have hw : ContinuousAt (fun P => weight eg (dir o P)) U := by
    cases eg
    · exact hv.neg
    exact continuousAt_const
  unfold normSq
  refine ContinuousAt.add (ContinuousAt.add ?_ (hw.pow 2 |>.div_const _)) ?_
  · exact ((continuousAt_const.div (continuousAt_const.add (mix_cont o).continuousAt)
      hr).pow 2).div hm hn
  change ContinuousAt (fun P => ∑ i, w P i * (B (dir o P) i ^ 2 / ec d U P i)) U
  unfold ContinuousAt; apply tendsto_finsetSum
  intro i _
  have hB : ContinuousAt (fun P => B (dir o P) i) U :=
    ((hv.mul continuousAt_const).add continuousAt_const).sub continuousAt_const
  have hw' : Continuous (fun P : Post => w P i) :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
  exact hw'.continuousAt.mul
    ((hB.pow 2).div (ec_cont hd hd' U i) (ec_valid hd hd' U U i).1.ne')

open Lean in
run_cmd do
  for n in #[``J_cont, ``gain_cont, ``norm_cont] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
