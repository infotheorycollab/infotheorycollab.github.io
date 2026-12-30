import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DoeblinBound
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AgeMinorization

/-! Lemma 10. Geometric mixing in O_N(L) hidden steps. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

variable {n L : ℕ}

lemma age_coefficient (q L : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    mixEps q * ((ProbDist.uniform (α := Fin (L/2+1))).pmf 0*x) ≤
      (1/(8*(q:ℝ)))^(q-1)*(x/((L:ℝ)+1)) := by
  simp only [mixEps,ProbDist.uniform,Fintype.card_fin,Nat.cast_succ]
  have he : (L:ℝ)+1 ≤ 8*(↑(L/2:ℕ)+1:ℝ) := by
    exact_mod_cast (show L+1 ≤ 8*(L/2+1) by omega)
  rw [show ∀ a b : ℝ, a/8*(1/b*x) = a*(x/(8*b)) by
    intro a b; rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]; ring]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hx (by positivity) he) (by positivity)

def renewal_minorization (n L : ℕ) (hL : 8*mixCount n ≤ L) :
    Minorizes (renewalBlocks n L).chain (mixTime n L) (mixEps (mixCount n)) where
  ν := freshMixLaw n L
  lower := by
    intro f hf z
    rw [freshMixLaw_av,av,mul_sum]
    have hb (a : Fin (L/2+1)) := (age_coefficient (mixCount n) L (freshAt_nonneg f hf a.val)).trans
      (restrictAge_lower f hf hL a z)
    apply (sum_le_sum (fun a _ => hb a)).trans
    unfold HiddenBinary.act
    rw [← av_sum _ (fun a : Fin (L/2+1) => restrictAge f a.val)]
    apply sum_le_sum
    intro y _
    exact mul_le_mul_of_nonneg_left (restrictAge_le f hf y)
      (((renewalBlocks n L).chain.evolve (mixTime n L) z).nonneg y)

theorem renewal_mixing (n L : ℕ) (hL : 8*(2*(n+1)+4) ≤ L) :
    ∃ T : ℕ, 0 < T ∧ T ≤ (2*(n+1)+4)*((n+2)*L+8+L) ∧
      ∀ (z : (renewalBlocks n L).State) (j : ℕ),
      tvDistance ((renewalBlocks n L).chain.evolve j z) (renewalBlocks n L).stationary ≤
        (1-mixEps (2*(n+1)+4))^(j/T) := by
  rw [show 2*(n+1)+4 = mixCount n by unfold mixCount; ring] at hL ⊢
  obtain ⟨ht,hu⟩ := mixTime_bounds n L
  exact ⟨mixTime n L,ht,hu,(renewal_minorization n L hL).mixing⟩

end
run_cmd do
  for result in #[``age_coefficient, ``renewal_mixing] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
