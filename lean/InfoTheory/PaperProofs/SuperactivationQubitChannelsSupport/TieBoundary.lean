import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieFisher

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open Filter



lemma odd_scale (u x y : ℝ) :
    (fun i => u*odd x y i) = odd (u*x) (u*y) := by
  funext i
  fin_cases i <;> simp [odd]

lemma even_scale (u x y : ℝ) :
    (fun i => u*even x y i) = even (u*x) (u*y) := by
  funext i
  fin_cases i <;> rfl

lemma input_properties {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let ω := rho (fun i => scale b c d * center b c d i)
    IsState ω ∧ ω.PosDef ∧ Separable ω ∧
      trR ω = (2:ℂ)⁻¹ • (1:Single) ∧ trL ω = (2:ℂ)⁻¹ • (1:Single) := by
  have hs := norm_mass hb hc hd
  have hu := scale_pos hb hc hd
  have ha := mul_pos hu (mul_pos hb hc)
  have ht := mul_pos hu (mul_pos (show 0 < b+c+d by positivity) hd)
  have hω := rho_pd (even_pos ha ht)
  have hc' := rho_marginals (even (scale b c d*(b*c)) (scale b c d*((b+c+d)*d)))
  rw [even_sum hs,Complex.ofReal_one,one_div] at hc'
  dsimp only [center]
  rw [even_scale]
  exact ⟨⟨hω.posSemidef,by rw [rho_trace,even_sum hs,Complex.ofReal_one]⟩,
    hω,even_sep ha.le ht.le hs,hc'⟩

lemma perturbation_properties {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let D := rho (fun i => scale b c d * direction b c d i)
    Dᴴ = D ∧ D.trace = 0 ∧ D ≠ 0 ∧ trR D = 0 ∧ trL D = 0 := by
  have hu := scale_pos hb hc hd
  have hm : 0 < mass b c d := by unfold mass; positivity
  dsimp only [direction]
  rw [odd_scale]
  refine ⟨rho_hermitian _,by rw [rho_trace,odd_sum,Complex.ofReal_zero],odd_ne (by positivity),?_⟩
  have h (x y : ℝ) : trR (rho (odd x y)) = 0 ∧ trL (rho (odd x y)) = 0 := by
    simpa [odd_sum] using rho_marginals (odd x y)
  exact h _ _

lemma pos_tie {x y v : ℝ} (hv : 0 < v) (hx : x = v) (hy : y = v) :
    0 < x ∧ x = y := ⟨hx.symm ▸ hv,hx.trans hy.symm⟩

set_option maxHeartbeats 550000 in
/-- Exact receiver/environment midpoint tie at the full-support Pauli boundary.
Both outputs are faithful and the traceless perturbation preserves both
single-qubit marginals. -/
theorem boundary {p : Four → ℝ} (hp : Weights p)
    (hb : 0 < Real.sqrt (p 1)) (hc : 0 < Real.sqrt (p 2)) (hd : 0 < Real.sqrt (p 3))
    (ha : Real.sqrt (p 0) = Real.sqrt (p 1) + Real.sqrt (p 2) + Real.sqrt (p 3)) :
    let N := Pauli p hp
    ∃ ω D : Joint, IsState ω ∧ ω.PosDef ∧ Separable ω ∧
      trR ω = (2:ℂ)⁻¹ • (1:Single) ∧ trL ω = (2:ℂ)⁻¹ • (1:Single) ∧
      Dᴴ = D ∧ D.trace = 0 ∧ D ≠ 0 ∧ trR D = 0 ∧ trL D = 0 ∧
      BellDiag ω ∧ BellDiag D ∧ (N.refOut ω).PosDef ∧ (N.refEnv ω).PosDef ∧
      0 < Block.fisher (N.refOut ω) (N.refOut D) (1/2) ∧
      Block.fisher (N.refOut ω) (N.refOut D) (1/2) =
        Block.fisher (N.refEnv ω) (N.refEnv D) (1/2) := by
  have he : amp p = amps (Real.sqrt (p 1)) (Real.sqrt (p 2)) (Real.sqrt (p 3)) := by
    funext i
    fin_cases i <;> simp [amp,amps,ha]
  have hu := scale_pos hb hc hd
  obtain ⟨hs,hw,hsep,hr,hl⟩ := input_properties hb hc hd
  obtain ⟨hh,ht,hn,h₁,h₂⟩ := perturbation_properties hb hc hd
  obtain ⟨hp₁,hp₂,hb',he'⟩ := paired_scores hp hb hc hd hu he
  exact ⟨_,_,hs,hw,hsep,hr,hl,hh,ht,hn,h₁,h₂,rho_bell _,rho_bell _,hp₁,hp₂,
    pos_tie (mul_pos hu (q_pos hb hc hd)) hb' he'⟩

open Lean in
run_cmd do
  for n in #[``odd_scale, ``even_scale, ``input_properties, ``perturbation_properties, ``boundary] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
end
