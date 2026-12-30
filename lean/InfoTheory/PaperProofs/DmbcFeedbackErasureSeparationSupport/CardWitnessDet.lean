import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardWitnessWyner
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardWitnessRows
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardLog

namespace InfoTheory.PaperProofs.Dmbc.Witness
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
variable {U Z : Type} [Fintype U] [Fintype Z]

/-- Every rectangular restriction of the DSBS matrix which has rank one
has mass at most one half. All sixteen deterministic cells are included. -/
private theorem cell_bound (a b c d : ℝ)
    (ha : a = 5/16 ∨ a = 0) (hb : b = 3/16 ∨ b = 0)
    (hc : c = 3/16 ∨ c = 0) (hd : d = 5/16 ∨ d = 0)
    (he : a*d = b*c) : a+b+(c+d) ≤ 1/2 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> norm_num at *

variable (p : ProbDist Z) (K : Z × BB → U)

def cells := (p.prod D38).map (fun w => ((K w,w.1),w.2))

theorem cells_pmf (u : U) (z : Z) (b : BB) :
    (cells p K).pmf ((u,z),b) = p.pmf z * (if K (z,b) = u then D38.pmf b else 0) := by
  simp only [cells,ProbDist.map,Fintype.sum_prod_type,Prod.mk.injEq]
  rw [sum_eq_single z]
  · rw [sum_eq_single b.1]
    · rw [sum_eq_single b.2]
      · simp [ProbDist.prod,mul_ite]
      · intro i _ hi
        rcases b with ⟨a,b⟩; simp_all
      · simp
    · intro i _ hi
      rcases b with ⟨a,b⟩; simp_all
    · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem cell_le (h : residualMI (p.prod D38) Prod.snd (fun w => (K w,w.1)) = 0)
    (u : U) (z : Z) :
    (cells p K).fst.pmf (u,z) ≤ p.pmf z * (1/2) := by
  let Q := cells p K
  let m := Q.fst.pmf (u,z)
  by_cases hm : m = 0
  · rw [show (cells p K).fst.pmf (u,z) = 0 from hm]
    exact mul_nonneg (p.nonneg _) (by norm_num)
  have hp : p.pmf z ≠ 0 := by
    intro hz
    apply hm
    simp [m,Q,ProbDist.fst,cells_pmf,hz]
  let q := row Q (u,z)
  have eq : q = q.fst.prod q.snd := independent_rows _ _ _ h (u,z) hm
  let r (b : BB) := if K (z,b) = u then D38.pmf b else 0
  have e (b : BB) : m * q.pmf b = p.pmf z * r b := by
    have ha := congrArg (fun P => P.pmf ((u,z),b)) (extend_row Q)
    rw [extend_pmf] at ha
    exact ha.trans (cells_pmf p K u z b)
  have ed : r (true,true) * r (false,false) = r (true,false) * r (false,true) := by
    apply mul_left_cancel₀ (mul_ne_zero hp hp)
    rw [mul_mul_mul_comm, ← e, ← e, mul_mul_mul_comm (p.pmf z), ← e, ← e]
    rw [eq]
    simp only [ProbDist.prod]
    ring
  have he := cell_bound _ _ _ _ (by unfold r; split <;> norm_num [D38,dsbs])
    (by unfold r; split <;> norm_num [D38,dsbs])
    (by unfold r; split <;> norm_num [D38,dsbs])
    (by unfold r; split <;> norm_num [D38,dsbs]) ed
  have hs : (cells p K).fst.pmf (u,z) = ∑ b, p.pmf z * r b :=
    sum_congr (rfl : (univ : Finset BB) = univ) (fun b _ => cells_pmf p K u z b)
  rw [hs,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg _)
  simpa [Fintype.sum_prod_type] using he

theorem deterministic (h : residualMI (p.prod D38) Prod.snd (fun w => (K w,w.1)) = 0) :
    1 ≤ Hc (p.prod D38) K Prod.fst := by
  let P := p.prod D38
  let q (z : Z) (u : U) := (P.map (fun w => (w.1,K w))).pmf (z,u)
  have hn (z u) : 0 ≤ q z u := (P.map (fun w => (w.1,K w))).nonneg _
  have hs (z) : ∑ u, q z u = p.pmf z := by
    change (P.map (fun w => (w.1,K w))).fst.pmf z = _
    rw [fst_map_pair,Known.Operational.map_fst_eq_fst,prod_fst']
  have hu (z u) : q z u ≤ p.pmf z * (1/2) := by
    have he : (cells p K).fst = P.map (fun w => (K w,w.1)) := fst_map_pair _ _ _
    have hle := cell_le p K h u z
    rw [he] at hle
    have e : q z u = (P.map (fun w => (K w,w.1))).pmf (u,z) := by
      simp only [q,ProbDist.map,Prod.mk.injEq,and_comm]
    exact e.trans_le hle
  rw [hc_rows,← p.sum_one]
  apply sum_le_sum
  intro z _
  change p.pmf z ≤ rowEnt (q z)
  rw [rowEnt_eq_log _ (hn z),hs,← hs z]
  apply sum_le_sum
  intro u _
  rw [hs]
  rcases (hn z u).eq_or_lt with hz|hz
  · simp [← hz]
  have hp : 0 < p.pmf z := by linarith [hu z u]
  have he := Real.log_le_log (div_pos hz hp) ((div_le_iff₀ hp).mpr (by linarith [hu z u]) :
    q z u / p.pmf z ≤ 1/2)
  rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),Real.log_one] at he
  have hlog : log2 (q z u / p.pmf z) ≤ -1 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr (by linarith)
  exact le_mul_of_one_le_right hz.le (by linarith)

theorem deterministic_price
    (h : condMutualInfo ((p.prod D38).map fun w => (w.2.1,w.2.2,K w,w.1)) = 0) :
    1 ≤ Hc (p.prod D38) Prod.snd Prod.fst -
      Hc (p.prod D38) Prod.snd (fun w => (K w,w.1)) := by
  rw [Pair.hc_function _ Prod.snd Prod.fst K (fun b z => K (z,b)) (fun _ _ => rfl)]
  exact deterministic p K ((residual_eq_cmi _ _ _).trans h)

open Lean in
run_cmd do
  let decl := ``deterministic_price
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Witness
