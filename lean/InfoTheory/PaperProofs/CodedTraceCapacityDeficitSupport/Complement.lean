import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TracePairs

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel

private theorem count_not (x y : List Bool) :
    subseqCount (x.map Bool.not) (y.map Bool.not) = subseqCount x y := by
  induction x generalizing y with
  | nil => cases y <;> simp [subseqCount]
  | cons a x ih =>
    cases y with
    | nil => simp [subseqCount]
    | cons b y =>
      have h := ih (b :: y)
      simp only [List.map_cons] at h
      simp [subseqCount, h, ih]

private def flipTrace {m : ℕ} (y : Trace m) : Trace m := ⟨y.1, fun i => !(y.2 i)⟩

private theorem flipTrace_flip {m : ℕ} (y : Trace m) : flipTrace (flipTrace y) = y := by
  cases y
  simp [flipTrace]

private theorem flip_deletion {m : ℕ} (q : ℝ) (x : Fin m → Bool) (y : Trace m) :
    deletionProb q (List.ofFn (fun i => !(x i))) (traceList (flipTrace y)) =
    deletionProb q (List.ofFn x) (traceList y) := by
  have e {n : ℕ} (u : Fin n → Bool) :
      List.ofFn (fun i => !(u i)) = (List.ofFn u).map Bool.not := by
    rw [List.map_ofFn]
    rfl
  unfold traceList flipTrace
  simp only [e, deletionProb, List.length_map, count_not]

variable (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (T : ℕ)
include hq hq'

theorem trace_complement_equiv (m : ℕ) :
    ∃ e : (Fin T → Trace m) ≃ (Fin T → Trace m), ∀ x y,
      (traceDMC q hq hq' T m).trans (fun i => !(x i)) (e y) =
      (traceDMC q hq hq' T m).trans x y := by
  let e : (Fin T → Trace m) ≃ (Fin T → Trace m) :=
    ⟨fun y i => flipTrace (y i), fun y i => flipTrace (y i),
      fun y => funext fun i => flipTrace_flip (y i), fun y => funext fun i => flipTrace_flip (y i)⟩
  exact ⟨e,fun x y => Finset.prod_congr (rfl : (Finset.univ : Finset (Fin T)) = Finset.univ) fun i _ => flip_deletion q x (y i)⟩

theorem trace_tv_flip {m : ℕ} (u v : Fin m → Bool) :
    let W := traceDMC q hq hq' T m
    tvDistance (dmcRow W (fun i => !(u i))) (dmcRow W (fun i => !(v i))) =
      tvDistance (dmcRow W u) (dmcRow W v) := by
  intro W
  obtain ⟨e,he⟩ := trace_complement_equiv q hq hq' T m
  unfold tvDistance
  rw [← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have h (x : Fin m → Bool) :
      (dmcRow W (fun i => !(x i))).pmf (e y) = (dmcRow W x).pmf y :=
    he x y
  rw [h,h]

/-- A noncomplementary hard pair and its complement yield two disjoint cells. -/
theorem trace_tv_double {m : ℕ} (hm : 0 < m)
    {u v : Fin m → Bool} (hne : u ≠ v) (hnc : v ≠ fun i => !(u i))
    (htv : tvDistance (dmcRow (traceDMC q hq hq' T m) u)
      (dmcRow (traceDMC q hq hq' T m) v) ≤ 1/4) :
    2 / ((m:ℝ) * 2 ^ m) < 1 - traceCapacity q hq hq' T := by
  let W := traceDMC q hq hq' T m
  let f (x : Fin m → Bool) (i : Fin m) := !(x i)
  have hself (x : Fin m → Bool) : x ≠ f x := by
    intro he
    have h := congrFun he ⟨0,hm⟩
    simp [f] at h
  have hsym : u ≠ f v := by
    intro he
    exact hnc (by simp [he, f])
  have hdiff : f u ≠ f v := by
    intro he
    exact hne (funext fun i => by simpa [f] using congrFun he i)
  let e : Bool × Bool ↪ (Fin m → Bool) :=
    ⟨fun x => if x.1 then f (if x.2 then v else u) else if x.2 then v else u, by
      rintro ⟨a,b⟩ ⟨c,d⟩
      change v ≠ f u at hnc
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [hne, hnc, hsym, hdiff, hself, Ne.symm hne, Ne.symm hnc, Ne.symm hsym,
          Ne.symm hdiff, Ne.symm (hself u), Ne.symm (hself v)]⟩
  let B (a : Bool) := rowChannel W (fun b => e (a,b))
  have h₀ : (B false).capacity ≤ 1/4 := (binaryCapacity_le_tv _).trans htv
  have h₁ : (B true).capacity ≤ 1/4 :=
    (binaryCapacity_le_tv _).trans ((trace_tv_flip q hq hq' T u v).le.trans htv)
  have hD : 2 * Real.log 2 < ∑ i, (2 - 2 ^ (B i).capacity) := by
    rw [Fintype.sum_bool]
    linarith [binary_chord (B false), binary_chord (B true), Real.log_two_lt_d9]
  obtain ⟨ha,hb,hc⟩ := trace_pair_deficit q hq hq' T hm e
  have hh := ha.trans (hb.trans hc)
  refine lt_of_lt_of_le ?_ (le_sub_comm.mpr hh)
  rw [mul_comm (m:ℝ), ← div_div (∑ i, (2 - 2 ^ (B i).capacity)), div_right_comm]
  exact div_lt_div_of_pos_right ((lt_div_iff₀ (Real.log_pos (by norm_num))).mpr hD) (by positivity)

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``trace_complement_equiv, ``trace_tv_flip, ``trace_tv_double] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
