import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardWitness

namespace InfoTheory.PaperProofs.Dmbc.Witness
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
variable {Ω V W : Type} [Fintype Ω] [Fintype V] [Fintype W]
abbrev BB := Bool × Bool

theorem hc_expect (P : ProbDist Ω) (x : Ω → BB) (v : Ω → V) (g : BB → W) :
    let Q := P.map (fun w => (v w,x w))
    Hc P (fun w => g (x w)) v =
      ∑ a, Q.fst.pmf a * shannonEntropy ((row Q a).map g) := by
  intro Q
  have h := map_extend Q.fst (row Q) (fun a => a) (fun _ => g)
    (fun a => (row Q a).map g) (fun _ => rfl)
  rw [extend_row,map_identity] at h
  have he := condEntropy_extend Q.fst (fun a => (row Q a).map g)
  rw [← h,map_comp_eq] at he
  unfold Q at he
  rw [map_comp_eq] at he
  exact he

def residualMI (P : ProbDist Ω) (x : Ω → BB) (v : Ω → V) :=
  Hc P (fun w => (x w).1) v + Hc P (fun w => (x w).2) v - Hc P x v

theorem residual_rows (P : ProbDist Ω) (x : Ω → BB) (v : Ω → V) :
    let Q := P.map (fun w => (v w,x w))
    residualMI P x v = ∑ a, Q.fst.pmf a * mutualInfo (row Q a) := by
  intro Q
  have h := hc_expect P x v id
  simp only [map_id',id_eq] at h
  unfold residualMI
  rw [hc_expect P x v Prod.fst,hc_expect P x v Prod.snd,h]
  simp only [Q,Known.Operational.map_fst_eq_fst,Known.Operational.map_snd_eq_snd,
    mutualInfo,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]

theorem independent_rows (P : ProbDist Ω) (x : Ω → BB) (v : Ω → V)
    (h : residualMI P x v = 0) :
    let Q := P.map (fun w => (v w,x w))
    ∀ a, Q.fst.pmf a ≠ 0 → row Q a = (row Q a).fst.prod (row Q a).snd := by
  intro Q a ha
  rw [residual_rows] at h
  have e := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (Q.fst.nonneg i) (mutualInfo_nonneg (row Q i))).mp h a (mem_univ a)
  exact (mutualInfo_eq_zero_iff_indep _).mp ((mul_eq_zero.mp e).resolve_left ha)

theorem residual_eq_cmi (P : ProbDist Ω) (x : Ω → BB) (v : Ω → V) :
    residualMI P x v = condMutualInfo (P.map fun w => ((x w).1,(x w).2,v w)) := by
  unfold residualMI
  have e : Hc P x v = Hc P (fun w => (x w).1) (fun w => ((x w).2,v w)) +
      Hc P (fun w => (x w).2) v := Hc_chain _ _ _ _
  rw [e]
  simp only [Hc_eq,H,condMutualInfo,map_comp_eq]
  ring!

def D38 := dsbs (3/8) (by norm_num) (by norm_num)
variable {Z : Type} [Fintype Z] (p : ProbDist Z)

theorem dsbs_base : base (Y := fun _ => Bool) (p.prod D38) proj =
    (1 + binaryEntropy (3/8),fun _ => 1) := by
  have h := base_eq (p.prod D38) Prod.fst Prod.snd (Y := fun _ => Bool) proj
  rw [map_identity] at h
  rw [h]
  refine Prod.ext ?_ (funext fun i => ?_)
  · change Hc (p.prod D38) Prod.snd Prod.fst = _
    rw [Hc_eq,H_swap,H,H,map_identity,Known.Operational.map_fst_eq_fst,prod_fst',
      shannonEntropy_prod,D38,dsbs_entropy]
    ring
  · change Hc (p.prod D38) (fun w => proj i w.2) Prod.fst = 1
    rw [Hc_eq,H_swap,H,H,map_prod' p D38 (fun a => a) (proj i),map_identity,
      Known.Operational.map_fst_eq_fst,prod_fst',shannonEntropy_prod,D38,dsbs_marg,← fair_uniform,
      fair_entropy]
    ring

theorem dsbs_J : Pair.J (Y := fun _ => Bool) (p.prod D38) proj = 1 - binaryEntropy (3/8) := by
  rw [Pair.J,dsbs_base]
  simp [T]
  ring

theorem tuple_source {a} (h : a ∈ tuples (Y := fun _ => Bool) (p.prod D38) proj)
    (ht : T a = Pair.J (Y := fun _ => Bool) (p.prod D38) proj) :
    ∃ (U : Type) (_ : Fintype U) (P : ProbDist ((Z × BB) × U)), P.fst = p.prod D38 ∧
      residualMI P (fun w => w.1.2) (fun w => (w.2,w.1.1)) = 0 ∧
      Hc P (fun w => w.1.2) (fun w => (w.2,w.1.1)) = 1 + binaryEntropy (3/8) - a.1 := by
  obtain ⟨U,hU,P,hP,_,hx,hi⟩ := tuple_repr _ _ h
  rw [dsbs_base] at hx hi
  refine ⟨U,hU,P,hP,?_,hx.symm⟩
  rw [dsbs_J] at ht
  have h0 := hi false
  have h1 := hi true
  simp only [proj,Bool.false_eq_true,ite_false,ite_true] at h0 h1
  simp [T] at ht
  unfold residualMI
  linarith

open Lean in
run_cmd do
  for decl in [``hc_expect, ``independent_rows, ``residual_eq_cmi, ``tuple_source] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Witness
