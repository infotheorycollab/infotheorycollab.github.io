import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardWitnessRows
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardWitnessTangent

namespace InfoTheory.PaperProofs.Dmbc.Witness
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
variable {Ω V Z : Type} [Fintype Ω] [Fintype V] [Fintype Z]

def cross (a : BB) : ℝ := if a.1 = a.2 then 0 else 1

theorem binary (q : ProbDist Bool) :
    q.pmf false = 1 - q.pmf true ∧ shannonEntropy q = binaryEntropy (q.pmf true) := by
  have h := q.sum_one
  simp at h
  have e : q.pmf false = 1 - q.pmf true := by linarith
  exact ⟨e,by simp [shannonEntropy,binaryEntropy,e,add_comm]⟩

theorem product_bound (q : ProbDist BB) (hq : q = q.fst.prod q.snd) :
    shannonEntropy q ≤ 2 * binaryEntropy (1/4) +
      2 * log2 3 * ((∑ b, q.pmf b * cross b) - 3/8) := by
  have h (r s : ProbDist Bool) :
      shannonEntropy (r.prod s) ≤ 2 * binaryEntropy (1/4) +
      2 * log2 3 * ((∑ b, (r.prod s).pmf b * cross b) - 3/8) := by
    rw [shannonEntropy_prod,(binary r).2,(binary s).2]
    simp [Fintype.sum_prod_type,ProbDist.prod,cross,(binary r).1,(binary s).1]
    linarith [pair_quadratic (r.nonneg true) (pmf_le_one r true) (s.nonneg true) (pmf_le_one s true)]
  rw [hq]
  exact h _ _

theorem lower_entropy (P : ProbDist Ω) (x : Ω → BB) (v : Ω → V)
    (hx : P.map x = D38) (hi : residualMI P x v = 0) :
    Hc P x v ≤ 2 * binaryEntropy (1/4) := by
  let Q := P.map (fun w => (v w,x w))
  let e (a : V) := ∑ b, (row Q a).pmf b * cross b
  have he : ∑ a, Q.fst.pmf a * e a = 3/8 := by
    have h := sum_extend Q.fst (row Q) (fun _ b => cross b)
    rw [extend_row] at h
    change ∑ a, Q.fst.pmf a * ∑ b, (row Q a).pmf b * cross b = _
    rw [← h]
    change ∑ w, Q.pmf w * cross (Prod.snd w) = _
    rw [sum_pmf_mul_comp,Known.Operational.map_snd_eq_snd]
    have eq : Q.snd = D38 := (snd_map_pair _ _ _).trans hx
    rw [eq]
    norm_num [D38,dsbs,Fintype.sum_prod_type,cross]
  have h := hc_expect P x v id
  simp only [id_eq,map_id'] at h
  rw [h]
  refine le_trans (b := ∑ a, Q.fst.pmf a * (2 * binaryEntropy (1/4) +
      2 * log2 3 * (e a - 3/8))) (sum_le_sum fun a _ => ?_) ?_
  · by_cases ha : Q.fst.pmf a = 0
    · change Q.fst.pmf a * _ ≤ _
      simp [ha]
    · exact mul_le_mul_of_nonneg_left (product_bound _ (independent_rows P x v hi a ha))
        (Q.fst.nonneg a)
  · simp only [mul_add,mul_left_comm (Q.fst.pmf _) (2 * log2 3),mul_sub,
      sum_add_distrib,sum_sub_distrib,← sum_mul,Q.fst.sum_one,one_mul]
    simp only [← mul_sum, he]
    rw [← sum_mul,Q.fst.sum_one,one_mul,sub_self,add_zero]

def cost : ℝ := 1 + binaryEntropy (3/8) - 2 * binaryEntropy (1/4)

theorem price_lower (p : ProbDist Z) {a}
    (h : a ∈ tuples (Y := fun _ => Bool) (p.prod D38) proj)
    (ht : T a = Pair.J (Y := fun _ => Bool) (p.prod D38) proj) : cost ≤ a.1 := by
  obtain ⟨U,hU,P,hP,hi,he⟩ := tuple_source p h ht
  have hm : P.map (fun w => w.1.2) = D38 := by
    change P.map (Prod.snd ∘ Prod.fst) = _
    rw [← map_comp_eq,Known.Operational.map_fst_eq_fst,hP,
      Known.Operational.map_snd_eq_snd,prod_snd']
  have hl := lower_entropy P _ _ hm hi
  unfold cost
  linarith

open Lean in
run_cmd do
  let decl := ``price_lower
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Witness
