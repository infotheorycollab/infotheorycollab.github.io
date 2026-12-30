import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Hamming

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer ShearerGibbsStability
variable {Ω G B : Type} [Fintype Ω] [Fintype G] [Fintype B] {n : ℕ}

def continuityCost (q : ℕ) (t : ℝ) :=
  Real.qaryEntropy q (min (1 - 1 / (q:ℝ)) t) / Real.log 2

lemma capped_cost {q : ℕ} (hq : 2 ≤ q) {u t : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (ht : u ≤ t) :
    Real.qaryEntropy q u ≤ Real.qaryEntropy q (min (1 - 1 / (q:ℝ)) t) := by
  have hm : 1 - 1 / (q:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  rcases le_total u (1 - 1 / (q:ℝ)) with h|h
  · have e := le_min h ht
    exact (Real.qaryEntropy_strictMonoOn hq).monotoneOn ⟨hu.1,h⟩
      ⟨hu.1.trans e,min_le_left _ _⟩ e
  rw [min_eq_left (h.trans ht)]
  exact (Real.qaryEntropy_strictAntiOn hq).antitoneOn ⟨le_rfl,hm⟩ ⟨h,hu.2⟩ h

theorem average_cost {q : ℕ} (hq : 2 ≤ q) (hn : 0 < n) (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : (∑ i, p i) / n ≤ t) :
    (∑ i, Real.qaryEntropy q (p i)) / Real.log 2 ≤ n * continuityCost q t := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let w := fun _ : Fin n => (n:ℝ)⁻¹
  have hw : ∑ i, w i = 1 := by simp [w,hn.ne']
  have hw' : ∀ i ∈ Finset.univ, 0 ≤ w i := fun _ _ => by unfold w;positivity
  have hm : (∑ i, p i) / n ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (hp i).1) hn'.le
    rw [div_le_iff₀ hn',one_mul]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hp i).2)
  have hj := (Real.strictConcaveOn_qaryEntropy (q:=q)).concaveOn.le_map_sum
    hw' hw (fun i _ => hp i)
  simp only [smul_eq_mul,w,inv_mul_eq_div,← Finset.sum_div] at hj
  have h := (div_le_iff₀ hn').mp (hj.trans (capped_cost hq hm ht))
  unfold continuityCost
  rw [← mul_div_assoc,mul_comm (n:ℝ)]
  exact div_le_div_of_nonneg_right h (Real.log_pos one_lt_two).le

theorem normalized_change (P : ProbDist Ω) (x y : Ω → Fin n → G) (b : Ω → B)
    (hn : 0 < n) (hc : 2 ≤ Fintype.card G) {t : ℝ}
    (ht : mean P (fun w => hammingCount (x w) (y w)) / n ≤ t) :
    given P x b / n ≤ given P y b / n + continuityCost (Fintype.card G) t := by
  let p := fun i => changeRate P (fun w => x w i) (fun w => y w i)
  have hp : (∑ i, p i) / n ≤ t := by
    unfold p changeRate mean
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact ht
  have h := average_cost hc hn p (fun _ => changeRate_mem _ _ _) hp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne',mul_comm _ (n:ℝ)]
  exact (conditional_change P x y b hc).trans (add_le_add le_rfl h)

open Lean in
run_cmd do
  for n in #[``capped_cost, ``average_cost, ``normalized_change] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
