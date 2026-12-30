import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.FiberMass

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open Finset
namespace Nested
variable {G K : Type} [Fintype G] [Nonempty G] [Fintype K] [AddCommGroup K]

def reward (a : G → K) (s : G → ℝ) (k : K) (e : G) :=
  if a e = k then s e else 0

def best (a : G → K) (s : G → ℝ) (k : K) :=
  Classical.choose (exists_max_image univ (reward a s k) univ_nonempty)

lemma reward_bound (a : G → K) (s : G → ℝ) (e : G) :
    s e ≤ reward a s (a e) (best a s (a e)) := by
  have h := (Classical.choose_spec
    (exists_max_image univ (reward a s (a e)) univ_nonempty)).2 e (mem_univ _)
  simpa [reward,best] using h

/-- Cauchy on the mass of each fiber. No rank assumption on the map. -/
theorem fiber_selection (p : G → ℝ) (hp : ∀ e, 0 ≤ p e)
    (a : G → K) (s : G → ℝ) (hs : ∀ e, s e ∈ Set.Icc (0:ℝ) 1) :
    2 * (∑ e, p e * s e) - collision p a ≤
      (∑ k, reward a s k (best a s k)) / Fintype.card K := by
  let f := fun k => reward a s k (best a s k)
  have he : (∑ k, mass p a k * f k) = ∑ e, p e * f (a e) := by
    unfold mass
    simp_rw [sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  have h₁ : (∑ e,p e * s e) ≤ ∑ k,mass p a k * f k := by
    rw [he]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (reward_bound a s i) (hp i)
  apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left h₁ (by norm_num)) le_rfl)
  rw [collision,mul_sum,mul_sum,← sum_sub_distrib,sum_div]
  apply sum_le_sum
  intro k _
  have h : f k ∈ Set.Icc (0:ℝ) 1 := by
    unfold f reward
    split
    · exact hs _
    exact ⟨le_rfl,zero_le_one⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg ((Fintype.card K : ℝ)*mass p a k - f k),
    mul_nonneg h.1 (sub_nonneg.mpr h.2)]

lemma choose_offset (P : ProbDist G) (a : G → K) (f : K → ℝ) :
    ∃ d : K, (∑ k,f k)/Fintype.card K ≤ ∑ t, P.pmf t * f (a t - d) := by
  let g := fun d => ∑ t, P.pmf t * f (a t - d)
  have e (t : G) : (∑ d, f (a t - d)) = ∑ k,f k :=
    Fintype.sum_equiv (Equiv.subLeft (a t)) _ _ fun _ => rfl
  have he : ∑ d, g d = ∑ k,f k := by
    unfold g
    rw [sum_comm]
    simp_rw [← mul_sum,e]
    rw [← sum_mul,P.sum_one,one_mul]
  obtain ⟨d,_,hd⟩ := exists_max_image univ g univ_nonempty
  refine ⟨d,?_⟩
  change _ ≤ g d
  rw [← he,div_le_iff₀ (by positivity)]
  simpa [mul_comm] using sum_le_sum (s:=univ) hd

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.fiber_selection, ``Nested.choose_offset] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
