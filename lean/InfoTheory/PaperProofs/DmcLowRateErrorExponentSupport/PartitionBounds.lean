import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.PartitionDuality
import InfoTheory.Bridge.CoverThomas

/-! Elementary support and boundedness hypotheses for constant-composition duality. -/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open InfoTheory Set
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter
open scoped BigOperators

private lemma exists_shared_output {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) :
    ∃ y : β, ∀ x : Bool, 0 < W.trans x y := by
  have h : ∃ y : β, 0 < Real.sqrt (W.trans true y * W.trans false y) := by
    by_contra hn
    push Not at hn
    exact hW.1.not_ge (Finset.sum_nonpos fun y _ => hn y)
  obtain ⟨y, hy⟩ := h
  have hprod := Real.sqrt_pos.mp hy
  refine ⟨y, fun x => lt_of_le_of_ne (W.nonneg x y) ?_⟩
  intro hzero
  cases x <;> simp [← hzero] at hprod

private lemma condKL_linear_bound {β : Type*} [Fintype β]
    (W V : DMC Bool β) (P : ProbDist Bool) :
    condKL P V W ≤ max
      (∑ y, if V.trans false y ≤ 0 then 0 else V.trans false y * log2 (V.trans false y / W.trans false y))
      (∑ y, if V.trans true y ≤ 0 then 0 else V.trans true y * log2 (V.trans true y / W.trans true y)) := by
  let d : Bool → ℝ := fun x => ∑ y,
    if V.trans x y ≤ 0 then 0 else V.trans x y * log2 (V.trans x y / W.trans x y)
  change ∑ x, P.pmf x * d x ≤ max (d false) (d true)
  calc
    _ ≤ ∑ x, P.pmf x * max (d false) (d true) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (by cases x; exacts [le_max_left _ _, le_max_right _ _]) (P.nonneg x)
    _ = _ := by rw [← Finset.sum_mul, P.sum_one, one_mul]

private lemma exists_compatible_zero_information {β : Type*} [Fintype β]
    (W : DMC Bool β) (hW : DistinctOverlapping W) :
    ∃ V : DMC Bool β, SupportCompat W V ∧ ∀ P : ProbDist Bool, V.mutualInfo P = 0 := by
  classical
  obtain ⟨y, hy⟩ := exists_shared_output W hW
  let Q : ProbDist β :=
    { pmf := fun z => if z = y then 1 else 0
      nonneg := fun z => by split_ifs <;> norm_num
      sum_one := by simp }
  let V : DMC Bool β :=
    { trans := fun _ => Q.pmf
      nonneg := fun _ => Q.nonneg
      sum_one := fun _ => Q.sum_one }
  refine ⟨V, ?_, ?_⟩
  · intro x z hz
    have hzy : z ≠ y := fun e => (hy x).ne' (e ▸ hz)
    simp [V, Q, hzy]
  · intro P
    change InfoTheory.mutualInfo (P.prod Q) = 0
    have hfst : (P.prod Q).fst = P := by
      unfold ProbDist.fst ProbDist.prod
      congr
      funext x
      simp [← Finset.mul_sum, Q.sum_one]
    have hsnd : (P.prod Q).snd = Q := by
      unfold ProbDist.snd ProbDist.prod
      congr
      funext z
      change (∑ x : Bool, P.pmf x * Q.pmf z) = Q.pmf z
      rw [← Finset.sum_mul, P.sum_one, one_mul]
    rw [InfoTheory.Bridge.mutualInfo_eq_zero_iff_indep, hfst, hsnd]

/-- The constant-composition duality and uniform sphere-packing comparison,
with the support and boundedness facts supplied by overlap of the channel rows. -/
theorem partition_duality_of_overlap {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) (hSion : SionSlaterInput W) :
    (∀ (P : ProbDist Bool) (r : ℝ), 0 < r →
      SP W P r = sSup {v : ℝ | ∃ ρ : ℝ, 0 ≤ ρ ∧ v = GP W P ρ - ρ * r}) ∧
    (∀ ρ : ℝ, 0 ≤ ρ → sSup {v : ℝ | ∃ P : ProbDist Bool, v = GP W P ρ} = AW W ρ) ∧
    (∀ (P : ProbDist Bool) (r : ℝ), 0 < r → SP W P r ≤ spherePackingExponent W r) := by
  obtain ⟨V, hV, hmi⟩ := exists_compatible_zero_information W hW
  have hn (P : ProbDist Bool) (U : DMC Bool β) : 0 ≤ U.mutualInfo P :=
    InfoTheory.Bridge.mutualInfo_nonneg (U.joint P)
  let K := max
    (∑ y, if V.trans false y ≤ 0 then 0 else V.trans false y * log2 (V.trans false y / W.trans false y))
    (∑ y, if V.trans true y ≤ 0 then 0 else V.trans true y * log2 (V.trans true y / W.trans true y))
  have hg (P : ProbDist Bool) {ρ : ℝ} (hρ : 0 ≤ ρ) : GP W P ρ ≤ K := by
    have hu := GP_le_of_compat W P ρ hρ V hV fun U _ => hn P U
    rw [hmi P, mul_zero, add_zero] at hu
    exact hu.trans (condKL_linear_bound W V P)
  have hg_bdd (ρ : ℝ) (hρ : 0 ≤ ρ) :
      BddAbove {v : ℝ | ∃ P : ProbDist Bool, v = GP W P ρ} := by
    refine ⟨K, ?_⟩
    rintro v ⟨P, rfl⟩
    exact hg P hρ
  apply lem_partition_duality W hSion (fun P U _ => hn P U) (fun P => ⟨V, hV, hmi P⟩)
    _ hg_bdd
  intro r hr
  refine ⟨K, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  have hSup : sSup {v : ℝ | ∃ P : ProbDist Bool, v = GP W P ρ} ≤ K := by
    refine csSup_le ⟨_, ProbDist.uniform, rfl⟩ ?_
    rintro v ⟨P, rfl⟩
    exact hg P hρ
  have hA := (hSion.sion_minimax_ge ρ hρ).trans hSup
  exact (sub_le_self _ (mul_nonneg hρ hr.le)).trans hA

run_cmd do
  let result := ``partition_duality_of_overlap
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
