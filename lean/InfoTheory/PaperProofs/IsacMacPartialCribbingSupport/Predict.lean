import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.DecodeBound
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.GainPositive
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode
open scoped Classical
namespace Strategy
variable {X K Y G S M : Type} [Fintype X] [Fintype K] [Fintype Y] [Nonempty Y]
  [Fintype S] [Fintype M] [Nonempty M]

theorem push (p : ProbDist X) (u : X → K) (f : K → ℝ) :
    ∑ x, p.pmf x * f (u x) = ∑ k, (p.map u).pmf k * f k := by
  simp only [ProbDist.map,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=univ (α:=K))]
  simp

def predict (p : ProbDist K) (W : K → ProbDist Y) (g : K → G) (v : G) :=
  if h : ∃ k, g k = v ∧ 0 < p.pmf k then fiberLaw p W g h.choose h.choose_spec.2
  else ProbDist.uniform

theorem predict_eq (p : ProbDist K) (W : K → ProbDist Y) (g : K → G)
    (k : K) (hk : 0 < p.pmf k) (y : Y) :
    (predict p W g (g k)).pmf y = jointMass p W g k y / fiber p g k := by
  have h : ∃ j, g j = g k ∧ 0 < p.pmf j := ⟨k,rfl,hk⟩
  rw [predict,dif_pos h]
  simp only [fiberLaw,jointMass,fiber,h.choose_spec.1]

theorem predict_gain (p : ProbDist X) (u : X → K) (W : K → ProbDist Y) (g : K → G) :
    expectation p (W ∘ u) (fun x y => log2 ((W (u x)).pmf y /
      (predict (p.map u) W g (g (u x))).pmf y)) = gain (p.map u) W g := by
  exact (push p u (fun k => ∑ y, (W k).pmf y * log2 ((W k).pmf y /
    (predict (p.map u) W g (g k)).pmf y))).trans (by
      apply sum_congr rfl
      intro k _
      rcases ((p.map u).nonneg k).eq_or_lt with h|h
      · rw [← h,zero_mul,zero_mul]
      simp only [predict_eq _ _ _ _ h,div_div_eq_mul_div])

theorem encoding_fano (p : ProbDist X) (u : X → K) (W : K → ProbDist Y) (g : K → G)
    (f : X → S) (m : X → M) (d : Y → M) (v : S → G)
    (hi : Function.Injective fun x => (f x,m x)) (hv : ∀ x, v (f x) = g (u x)) :
    shannonEntropy p - shannonEntropy (p.map f) ≤ gain (p.map u) W g +
      1 + expectation p (W ∘ u) (fun x y => miss (d y) (m x)) * log2 (Fintype.card M) := by
  let Q := predict (p.map u) W g ∘ v
  have ha : supports p (W ∘ u) f Q := by
    intro x hx y hy
    have h := hx.trans_le (side_lower p u x)
    rw [show Q (f x) = predict (p.map u) W g (g (u x)) by simp [Q,hv],predict_eq _ _ _ _ h]
    exact div_pos ((mul_pos h hy).trans_le (mass_lower _ _ _ _ _)) (h.trans_le (fiber_lower _ _ _))
  have h := Decode.bound p (W ∘ u) f m Q (fun _ => d) hi ha
  rw [expand_cost] at h
  simp only [Q,Function.comp_apply,hv] at h
  rwa [← predict_gain]
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.push, ``Strategy.predict, ``Strategy.predict_eq, ``Strategy.predict_gain, ``Strategy.encoding_fano] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
