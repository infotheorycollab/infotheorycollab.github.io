import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Contraction
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

variable {I : Type} [Fintype I]

lemma sum_in_cone {K : Set (Space n)} (hk : ClosedCone K)
    (w : I → ℝ) (g : I → Space n) (hw : ∀ i, 0 ≤ w i)
    (hg : ∀ i, 0 < w i → g i ∈ K) : ∑ i, w i • g i ∈ K := by
  suffices ∀ S : Finset I, ∑ i ∈ S, w i • g i ∈ K from this univ
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact hk.zero
  | @insert i S hi ih =>
    rw [sum_insert hi]
    refine hk.add ?_ ih
    rcases (hw i).eq_or_lt with e|e
    · rw [← e,zero_smul];exact hk.zero
    exact hk.scale e.le (hg i e)

lemma zero_weighted {w d : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i)
    (hs : ∑ i, w i * d i = 0) {i : I} (hi : 0 < w i) : d i = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (hd j))).mp hs i (mem_univ _)
  exact (mul_eq_zero.mp h).resolve_left hi.ne'

lemma mixture_admissible (w : I → ℝ) (g : I → Space n)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, IsPolymatroid n (g i))
    (hm : ∑ i, w i • g i ∈ D.admissible) (i : I) (hi : 0 < w i) :
    g i ∈ D.admissible := by
  have evalAt (A : Finset (Fin n)) : (∑ j, w j • g j) A = ∑ j, w j * g j A := by
    rw [Finset.sum_apply]
    rfl
  obtain ⟨hs,he⟩ := hm
  constructor
  · unfold System.independent at hs ⊢
    let d (j : I) := (∑ a ∈ D.src, g j {a}) - g j D.src
    have hn (j : I) : 0 ≤ d j := sub_nonneg.mpr (sum_bound (hp j) _)
    apply Eq.symm
    apply sub_eq_zero.mp
    refine zero_weighted hw hn ?_ hi
    simp only [d,mul_sub,mul_sum,sum_sub_distrib]
    simp only [evalAt] at hs
    rw [sum_comm,hs,sub_self]
  · intro e he'
    let d (j : I) := g j (insert e (D.prev e)) - g j (D.prev e)
    have hn (j : I) : 0 ≤ d j := sub_nonneg.mpr ((hp j).2.1 _ _ (subset_insert ..))
    apply sub_eq_zero.mp
    refine zero_weighted hw hn ?_ hi
    have hs' := he e he'
    simp only [evalAt] at hs'
    simp only [d,mul_sub,sum_sub_distrib,hs',sub_self]

theorem contract_yyz {j : Fin n} (hj : j ∈ D.src) (hh : h ∈ D.yyz) :
    contract j h ∈ D.yyz := by
  apply generated_map (contract j) _ hh
  rintro x ⟨⟨k,P,hP⟩,ha⟩
  have h' : x = realize P := funext hP
  subst x
  have hq := contract_admissible (Known.entropic_isPolymatroid (realize_entropic P)) ha hj
  rw [contract_mixture] at hq ⊢
  apply sum_in_cone D.yyz_cone _ _ (ProbDist.nonneg _)
  intro i hi
  exact subset_generated _ ⟨realize_entropic _,mixture_admissible _ _ (ProbDist.nonneg _)
    (fun _ => Known.entropic_isPolymatroid (realize_entropic _)) hq i hi⟩

theorem contract_outer {j : Fin n} (hj : j ∈ D.src) (hh : h ∈ D.outer) :
    contract j h ∈ D.outer := by
  refine ⟨?_,contract_admissible (D.outer_poly hh) hh.2 hj⟩
  change contract j h ∈ {x | InAlmostEntropicCone n x}
  rw [← generated_entropy]
  refine generated_map _ ?_ (by rw [generated_entropy];exact hh.1)
  rintro x ⟨k,P,hP⟩
  rw [show x = realize P from funext hP,contract_mixture]
  exact sum_in_cone (generated_closed _) _ _ (ProbDist.nonneg _)
    (fun _ _ => subset_generated _ (realize_entropic _))

open Lean in
run_cmd do
  for n in #[``sum_in_cone, ``zero_weighted, ``mixture_admissible, ``contract_yyz, ``contract_outer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
