import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardModel
import InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport.FiniteEntropy

/-! Joint-law interpretation of the entropy coordinates and their data-processing bounds. -/
namespace InfoTheory.PaperProofs.Dmbc
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical

variable {Ω Z X U I W : Type} [Fintype Ω] [Fintype Z] [Fintype X] [Fintype U] [Fintype W]
  {Y : I → Type} [∀ i, Fintype (Y i)]

theorem hc_rows (P : ProbDist Ω) (x : Ω → X) (z : Ω → Z) :
    Hc P x z = ∑ a, rowEnt (fun b => (P.map (fun w => (z w,x w))).pmf (a,b)) := by
  let Q := P.map (fun w => (z w,x w))
  rw [Hc_eq, H_swap, H, H, ← fst_map_pair P z x]
  simp only [shannonEntropy, Fintype.sum_prod_type, ProbDist.fst, rowEnt, sum_sub_distrib]

theorem hc_rows_map (P : ProbDist Ω) (x : Ω → X) (z : Ω → Z) (g : X → W) :
    Hc P (fun w => g (x w)) z =
      ∑ a, rowEnt (pushRow g (fun b => (P.map (fun w => (z w,x w))).pmf (a,b))) := by
  rw [hc_rows]
  apply sum_congr rfl
  intro a _
  congr 1
  funext y
  rw [show (fun w => (z w,g (x w))) = (fun t : Z × X => (t.1,g t.2)) ∘
      (fun w => (z w,x w)) from rfl, ← map_comp_eq]
  let Q := P.map (fun w => (z w,x w))
  change (Q.map (fun t => (t.1,g t.2))).pmf (a,y) = pushRow g (fun b => Q.pmf (a,b)) y
  simp only [ProbDist.map, Fintype.sum_prod_type, Prod.mk.injEq, pushRow]
  rw [sum_eq_single a]
  · simp
  · intro b _ h
    simp [h]
  · simp

theorem base_eq (P : ProbDist Ω) (z : Ω → Z) (x : Ω → X) (f : ∀ i, X → Y i) :
    base (P.map (fun w => (z w,x w))) f =
    (Hc P x z, fun i => Hc P (fun w => f i (x w)) z) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [base, Prod.fst_sum, entVec, hc_rows]
  · simp only [base, Prod.snd_sum, entVec, Finset.sum_apply, hc_rows_map P x z (f i)]

theorem gains_eq (P : ProbDist Ω) (z : Ω → Z) (x : Ω → X) (u : Ω → U)
    (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i) (K : Z → X → U → ℝ)
    (hm : P.map (fun w => (z w, x w)) = μ)
    (hk : ∀ a b c, (P.map (fun w => ((z w,x w),u w))).pmf ((a,b),c) =
      μ.pmf (a,b) * K a b c) :
    gains μ f K = (Hc P x z - Hc P x (fun w => (u w,z w)),
      fun i => Hc P (fun w => f i (x w)) z - Hc P (fun w => f i (x w)) (fun w => (u w,z w))) := by
  have e : residual μ f K = base (P.map (fun w => ((u w,z w),x w))) f := by
    unfold residual base
    rw [Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro a _
    congr 1
    funext b
    rw [← hk]
    simp only [ProbDist.map, Prod.mk.injEq, and_assoc, and_comm, and_left_comm]
  rw [gains,e,base_eq,← hm,base_eq]
  rfl

theorem hc_mem_tuples (P : ProbDist Ω) (Z0 : Ω → Z) (x : Ω → X)
    (μ : ProbDist (Z × X)) (hμ : P.map (fun w => (Z0 w, x w)) = μ)
    (u : Ω → U) (f : ∀ i, X → Y i) :
    (Hc P x Z0 - Hc P x (fun w => (u w,Z0 w)),
      fun i => Hc P (fun w => f i (x w)) Z0 -
        Hc P (fun w => f i (x w)) (fun w => (u w,Z0 w))) ∈ tuples μ f := by
  have : Nonempty Ω := by
    by_contra! h
    simpa using P.sum_one
  have : Nonempty U := Nonempty.map u inferInstance
  let Q := P.map (fun w => ((Z0 w,x w),u w))
  have hq : Q.fst = μ := (fst_map_pair P _ _).trans hμ
  let K (z : Z) (x : X) := (row Q (z,x)).pmf
  refine ⟨U,inferInstance,K, fun a b => ⟨(row Q (a,b)).nonneg,(row Q (a,b)).sum_one⟩,
    gains_eq P Z0 x u μ f K hμ ?_⟩
  intro a b c
  have h := congrArg (fun D => D.pmf ((a,b),c)) (extend_row Q)
  rw [extend_pmf,hq] at h
  exact h.symm

variable (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i) (K : Z → X → U → ℝ) (hK : Valid K)

def auxJoint (μ : ProbDist (Z × X)) (K : Z → X → U → ℝ) (hK : Valid K) :=
  extend μ fun p => ⟨K p.1 p.2, (hK p.1 p.2).1, (hK p.1 p.2).2⟩

include hK in
theorem gains_joint :
    let P := auxJoint μ K hK
    let z := fun t : (Z × X) × U => t.1.1
    let x := fun t : (Z × X) × U => t.1.2
    let u := fun t : (Z × X) × U => t.2
    gains μ f K = (Hc P x z - Hc P x (fun w => (u w,z w)),
      fun i => Hc P (fun w => f i (x w)) z - Hc P (fun w => f i (x w)) (fun w => (u w,z w))) := by
  intro P z x u
  apply gains_eq P z x u
  · change P.map Prod.fst = μ
    rw [Known.Operational.map_fst_eq_fst]
    exact extend_fst _ _
  · intro a b c
    change (P.map id).pmf _ = _
    rw [map_id']
    rfl

include hK in
theorem gains_nonneg : 0 ≤ (gains μ f K).1 := by
  rw [gains_joint μ f K hK]
  exact sub_nonneg.mpr (Hc_drop _ _ _ _ Prod.snd (fun _ _ => rfl))

private theorem hc_f_le (P : ProbDist Ω) (z : Ω → Z) (x : Ω → X) (u : Ω → U) (g : X → W) :
    Hc P (fun w => g (x w)) z - Hc P (fun w => g (x w)) (fun w => (u w,z w)) ≤
    Hc P x z - Hc P x (fun w => (u w,z w)) := by
  let y := fun w => g (x w)
  have h (V : Type) [Fintype V] (v : Ω → V) :
      Hc P x v = Hc P x (fun w => (y w,v w)) + Hc P y v := by
    rw [← Hc_chain]
    exact le_antisymm (Hc_le_of_fun P _ _ _ (fun t _ => t.1) (fun _ _ => rfl))
      (Hc_le_of_fun P _ _ _ (fun t _ => (t,g t)) (fun _ _ => rfl))
  have hd := Hc_drop P x (fun w => (y w,u w,z w)) (fun w => (y w,z w))
    (fun t => (t.1,t.2.2)) (fun _ _ => rfl)
  rw [h _ z, h _ (fun w => (u w,z w))]
  unfold y at *
  linarith

include hK in
theorem gains_bounds (i : I) :
    0 ≤ (gains μ f K).2 i ∧ (gains μ f K).2 i ≤ (gains μ f K).1 := by
  rw [gains_joint μ f K hK]
  exact ⟨sub_nonneg.mpr (Hc_drop _ _ _ _ Prod.snd (fun _ _ => rfl)),
    hc_f_le _ _ _ _ (f i)⟩

open Lean in
run_cmd do
  for decl in [``hc_mem_tuples, ``gains_joint, ``gains_nonneg, ``gains_bounds] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc
