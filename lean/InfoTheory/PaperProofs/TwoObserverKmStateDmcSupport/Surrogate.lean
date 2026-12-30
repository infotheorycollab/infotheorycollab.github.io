import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.HammingBound

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer ShearerGibbsStability
open InfoTheory.Known.Operational
namespace Coupling

variable {G B C : Type} [Fintype G] [Fintype B] [Fintype C] {n : ℕ}

lemma supported_given {Ω A : Type} [Fintype Ω] [Fintype A] (P : ProbDist Ω)
    (x : Ω → A) {y z : Ω → B} (h : ∀ i, P.pmf i ≠ 0 → y i = z i) :
    given P x y = given P x z := by
  have eq {T : Type} [Fintype T] (f g : Ω → T) (e : ∀ i, P.pmf i ≠ 0 → f i = g i) :
      H P f = H P g := by
    unfold H
    congr 1
    apply probDist_eq_of_pmf
    intro t
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : P.pmf i = 0
    · simp [hp]
    simp [e i hp]
  unfold given
  exact congrArg₂ (· - ·) (eq _ _ (fun i hi => Prod.ext rfl (h i hi))) (eq _ _ h)

def state [AddCommGroup G] (t : B → Fin n → G) (x : Input G B n) := t x.2 + x.1

theorem surrogate [AddCommGroup G] (ν : ProbDist G) (P : ProbDist (Input G B n))
    (hp : P.fst = iidDist ν n) (hn : 0 < n) (hc : 2 ≤ Fintype.card G)
    (t : B → Fin n → G) (v : B → C) {d : ℝ} (hd : mutualInfo P ≤ d) :
    given ((iidDist ν n).prod P.snd) (state t) (v ∘ Prod.snd) / n ≤
      given P (state t) (v ∘ Prod.snd) / n +
        continuityCost (Fintype.card G) (Real.sqrt (Real.log 2 * d / (2*n))) := by
  obtain ⟨J,hf,hs,hfix,hcost⟩ := transport ν P hp
  let x := state t ∘ (Prod.snd : Input G B n × Input G B n → Input G B n)
  let y := state t ∘ (Prod.fst : Input G B n × Input G B n → Input G B n)
  let u := v ∘ (Prod.snd : Input G B n → B)
  have eq : mean J (fun z => hammingCount (x z) (y z)) =
      mean J (fun p => hammingCount p.1.1 p.2.1) := by
    unfold mean
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : J.pmf z = 0
    · simp [h]
    have he := hfix z.1 z.2 h
    simp [x,y,state,hammingCount,mismatch,he,eq_comm]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have bound : mean J (fun z => hammingCount (x z) (y z)) / n ≤
      Real.sqrt (Real.log 2 * d / (2*n)) := by
    rw [eq]
    refine (div_le_div_of_nonneg_right hcost hn'.le).trans ?_
    conv_lhs => rhs; rw [← Real.sqrt_sq hn'.le]
    rw [← Real.sqrt_div (by
      have := mutualInfo_nonneg P
      have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
      positivity)]
    apply Real.sqrt_le_sqrt
    field_simp
    exact hd
  have h := normalized_change J x y (u ∘ Prod.fst) hn hc bound
  rw [supported_given J x (y:=u ∘ Prod.fst) (z:=u ∘ Prod.snd)
    (fun i hi => congrArg v (hfix i.1 i.2 hi))] at h
  rw [← hs,← hf,← map_snd_eq_snd,← map_fst_eq_fst]
  simp only [given,H,map_comp_eq]
  exact h

end Coupling

open Lean in
run_cmd do
  for n in #[``Coupling.surrogate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
