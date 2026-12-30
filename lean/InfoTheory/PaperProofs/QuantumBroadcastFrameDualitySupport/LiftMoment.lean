import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.LiftGram
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
open Matrix Real Set Filter Measured
open scoped Classical Matrix MatrixOrder ComplexOrder Topology ComplexConjugate
variable {U D G : Type} [Fintype U] [Fintype D] [DecidableEq U] [DecidableEq D]

lemma tr_eq {M : Op D} (hm : M.IsHermitian) (a : ℝ) :
    trPower a M = ∑ i, hm.eigenvalues i ^ a := by
  rw [trPower,hm.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  change ∑ i, (RCLike.ofReal (hm.eigenvalues i) : ℂ).re ^ a = _
  simp

lemma jensen {M : Op D} (hm : M.PosSemidef) (V : unitary (Op D)) {a : ℝ} (ha : 1 ≤ a) :
    (∑ i, readout V M i ^ a) ≤ trPower a M := by
  let P := transition (star V * hm.isHermitian.eigenvectorUnitary)
  let l := hm.isHermitian.eigenvalues
  rw [tr_eq hm.isHermitian]
  calc
    _ ≤ ∑ i, ∑ j, P i j * (l j ^ a) := by
      apply Finset.sum_le_sum
      intro i _
      rw [transition_eq hm.isHermitian]
      exact (convexOn_rpow ha).map_sum_le (t:=Finset.univ) (w:=P i) (p:=l)
        (fun j _ => Complex.normSq_nonneg _) (transition_row _ i)
        (fun j _ => hm.eigenvalues_nonneg j)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [P,← Finset.sum_mul,transition_col,one_mul,l]

lemma lower {V : Matrix D U ℂ} (h : UnitColumns V) {a : ℝ} (ha : 1 < a)
    {r : U → ℝ} (hr : r ∈ Renyi.unit a) : 1 ≤ trPower a (weighted V r) := by
  have he : trPower a (gram V r) = trPower a (weighted V r) :=
    gram_cycle V hr.1 (fun z => z.re ^ a) (by simp [zero_rpow (show a ≠ 0 by linarith)])
  rw [← he,← hr.2]
  simpa [readout,gram_diag h hr.1] using jensen (gram_psd V r) 1 ha.le

def moment (a : ℝ) (p : U → ℝ) (M : U → D → ℝ) := ∑ i, mix M p i ^ a

lemma cont_moment {a : ℝ} (ha : 1 < a) :
    Continuous (fun z : (U → ℝ) × (U → D → ℝ) => moment a z.1 z.2) := by
  unfold moment mix
  apply continuous_finsetSum
  intro i _
  exact (Real.continuous_rpow_const (show 0 ≤ a by linarith)).comp (by fun_prop)

lemma upper_moment (E : Ensemble U D) {a : ℝ} (ha : 1 < a)
    {p : U → ℝ} (hp : ∀ i, 0 ≤ p i) (W : unitary (Op D)) :
    moment a p (E.profile W) ≤ trPower a (E.state p) := by
  have e : mix (E.profile W) p = readout W (E.state p) :=
    funext (E.profile_mix W p)
  rw [moment,e]
  exact jensen (E.ps hp) W ha.le

lemma closed_max {X B : Type} [TopologicalSpace X] (f : X → ℝ)
    (hc : Continuous f) (g : B → X) (b : B) (v : ℝ)
    (he : f (g b) = v) (hu : ∀ y, f (g y) ≤ v) :
    IsGreatest (f '' closure (range g)) v := by
  refine ⟨⟨_,subset_closure (mem_range_self b),he⟩,?_⟩
  rintro _ ⟨M,hM,rfl⟩
  apply closure_minimal (t:={N | f N ≤ v}) _ (isClosed_le hc continuous_const) hM
  rintro _ ⟨W,rfl⟩
  exact hu W

lemma moment_eq (E : Ensemble U D) (a : ℝ) (p : U → ℝ) :
    moment a p (E.profile (E.chosen p)) = trPower a (E.state p) := by
  rw [moment,E.diagonal,tr_eq (E.hermitian p)]

lemma max_moment (E : Ensemble U D) {a : ℝ} (ha : 1 < a)
    {p : U → ℝ} (hp : ∀ i, 0 ≤ p i) :
    IsGreatest (moment a p '' closure (range E.profile)) (trPower a (E.state p)) := by
  apply closed_max _ _ E.profile (E.chosen p) _ (moment_eq E a p) (upper_moment E ha hp)
  unfold moment mix
  apply continuous_finsetSum
  intro i _
  exact (Real.continuous_rpow_const (show 0 ≤ a by linarith)).comp (by fun_prop)

lemma cont_weighted {V : Matrix D U ℂ} (h : UnitColumns V) {a : ℝ} (ha : 1 < a) :
    ContinuousOn (fun r => trPower a (weighted V r)) {r | ∀ i, 0 ≤ r i} := by
  let E := ensemble V h
  have hc := E.domain.continuous_sSup (f:=moment a) (cont_moment ha)
  apply hc.continuousOn.congr
  intro p hp
  dsimp only
  rw [← state_eq V h]
  exact (max_moment E ha hp).csSup_eq.symm

lemma root_in {a : ℝ} (ha : 1 < a) {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U) :
    Renyi.root a p ∈ Renyi.unit a := by
  rw [← Renyi.lift ha]
  exact mem_image_of_mem _ hp

lemma score_eq (V : Matrix D U ℂ) {a : ℝ} (ha : 1 < a)
    {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U) :
    score V p a = log (trPower a (weighted V (Renyi.root a p))) / (a-1) / log 2 := by
  rw [score,if_neg ha.ne',div]
  have e : trPower a (sandwiched V p a) = trPower a (weighted V (Renyi.root a p)) := by
    rw [sandwich_eq V hp.1 ha]
    exact gram_cycle V (root_in ha hp).1 (fun z => z.re ^ a)
      (by simp [zero_rpow (show a ≠ 0 by linarith)])
  rw [← e]; rfl

lemma continuous_score {V : Matrix D U ℂ} (h : UnitColumns V) {a : ℝ} (ha : 1 < a) :
    ContinuousOn (fun p => score V p a) (stdSimplex ℝ U) := by
  have hr : Continuous (Renyi.root (U:=U) a) := continuous_pi fun i =>
    (Real.continuous_rpow_const (show 0 ≤ a⁻¹ from inv_nonneg.mpr (by linarith))).comp
      (continuous_apply i)
  have hc := (cont_weighted h ha).comp (s:=stdSimplex ℝ U) hr.continuousOn
    (fun _ hp => (root_in ha hp).1)
  exact (((hc.log (fun _ hp => (one_pos.trans_le (lower h ha (root_in ha hp))).ne')).div_const
    (a-1)).div_const (log 2)).congr (fun _ hp => score_eq V ha hp)

open Lean in
run_cmd do
  for n in #[``tr_eq, ``jensen, ``lower, ``moment, ``cont_moment, ``upper_moment, ``closed_max, ``moment_eq, ``max_moment, ``cont_weighted, ``root_in, ``score_eq, ``continuous_score] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
end
