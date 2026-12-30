import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferVirtual
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


open ClassA
variable (A : DMC X Y) (B : DMC X Z)

def gap (t : ℝ) : ℝ := sSup (Set.range (fun P => t*A.mutualInfo P-B.mutualInfo P))
def penalty (W : DMC X V) (t : ℝ) := gap A W t + gap W B 1

theorem gap_max [Nonempty X] (t : ℝ) :
    IsGreatest (Set.range (fun P => t*A.mutualInfo P-B.mutualInfo P)) (gap A B t) := by
  haveI : Nonempty (Table X) := ⟨table ProbDist.uniform⟩
  have hc := (continuous_const (y:=t) |>.mul (mi_cont A law table_cont)).sub
    (mi_cont B law table_cont)
  obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have k : IsGreatest (Set.range (fun P => t*A.mutualInfo P-B.mutualInfo P))
      (t*A.mutualInfo (law s)-B.mutualInfo (law s)) := by
    refine ⟨⟨law s,rfl⟩,?_⟩
    rintro _ ⟨P,rfl⟩
    have h := hs (mem_univ (table P))
    change t*A.mutualInfo (law (table P))-B.mutualInfo (law (table P)) ≤
      t*A.mutualInfo (law s)-B.mutualInfo (law s) at h
    rw [show law (table P) = P from rfl] at h
    exact h
  unfold gap
  rw [k.csSup_eq]
  exact k

lemma gap_nonneg [Nonempty X] (t : ℝ) : 0 ≤ gap A B t := by
  simpa only [point_zero,mul_zero,sub_zero] using
    (gap_max A B t).2 (mem_range_self (point (Classical.arbitrary X)))

lemma penalty_nonneg [Nonempty X] (W : DMC X V) (t : ℝ) : 0 ≤ penalty A B W t :=
  add_nonneg (gap_nonneg A W t) (gap_nonneg W B 1)

def ratios := {z : ℝ | ∃ P, 0 < A.mutualInfo P ∧ z = B.mutualInfo P / A.mutualInfo P}
def kappa := if (ratios A B).Nonempty then sInf (ratios A B) else 1

lemma kappa_le (h : MC A B) : kappa A B ≤ 1 := by
  have hb : BddBelow (ratios A B) := by
    refine ⟨0,?_⟩
    rintro _ ⟨P,hp,rfl⟩
    exact div_nonneg (dmc_mutualInfo_nonneg ..) hp.le
  unfold kappa
  split
  · rename_i hn
    obtain ⟨_,P,hp,rfl⟩ := hn
    exact (csInf_le hb ⟨P,hp,rfl⟩).trans ((div_le_iff₀ hp).mpr (by simpa using h P))
  exact le_rfl

theorem kappa_bound {t : ℝ} (ht : t ≤ kappa A B) (P : ProbDist X) :
    t*A.mutualInfo P ≤ B.mutualInfo P := by
  rcases (dmc_mutualInfo_nonneg A P).eq_or_lt with he | hp
  · rw [← he,mul_zero]
    exact dmc_mutualInfo_nonneg ..
  have hm : B.mutualInfo P / A.mutualInfo P ∈ ratios A B := ⟨P,hp,rfl⟩
  have hb : BddBelow (ratios A B) := by
    refine ⟨0,?_⟩
    rintro _ ⟨Q,hq,rfl⟩
    exact div_nonneg (dmc_mutualInfo_nonneg ..) hq.le
  rw [kappa,if_pos (show (ratios A B).Nonempty from ⟨_,hm⟩)] at ht
  exact (le_div_iff₀ hp).mp (ht.trans (csInf_le hb hm))

open Lean in
run_cmd do
  for n in #[``gap, ``penalty, ``gap_max, ``gap_nonneg, ``penalty_nonneg, ``ratios, ``kappa, ``kappa_le, ``kappa_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
