import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Polynomial Finset
namespace Block
variable {d : ℕ}

def weight (a c : Fin d → ℝ) (s : ℝ) :=
  ∑ i, c i * (1-s) / ((1-s)*a i + s)

def denom (b : Fin d → ℝ) (s : ℝ) := ∏ i, (1+b i*(1-s))

theorem weights {p : ℝ[X]} (hd : 0 < d) (hp : p.natDegree ≤ d) (h1 : p.eval 1 = 0)
    {b : Fin d → ℝ} (hb : ∀ i, 0 < b i) (hi : Function.Injective b) :
    ∃ c, ∀ s ≤ (1:ℝ), weight (fun i => 1+b i) c s = p.eval s / denom b s := by
  let q := p /ₘ (X-C 1)
  have hq : (X-C 1)*q = p := mul_divByMonic_eq_iff_isRoot.mpr h1
  have hqd : q.degree < (univ : Finset (Fin d)).card := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [card_univ,Fintype.card_fin]
    apply WithBot.coe_lt_coe.mpr
    simp only [q,natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
    exact_mod_cast (show p.natDegree - 1 < d by omega)
  let v := fun i => 1 + (b i)⁻¹
  have hv : Function.Injective v := by
    intro i j h
    exact hi (inv_injective (add_left_cancel h))
  let w := Lagrange.nodalWeight univ v
  let z := ∏ i, -b i
  have hz : z ≠ 0 := prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (hb i).ne'
  refine ⟨fun i => b i*w i*q.eval (v i)/z, fun s hs => ?_⟩
  have hne (i) (_ : i ∈ univ) : s ≠ v i := ne_of_lt
    (hs.trans_lt (lt_add_of_pos_right _ (inv_pos.mpr (hb i))))
  have he := congrArg (eval s) (Lagrange.eq_interpolate hv.injOn hqd)
  rw [Lagrange.eval_interpolate_not_at_node _ hne,Lagrange.eval_nodal] at he
  let t := ∏ i, (s-v i)
  have ht : t ≠ 0 := prod_ne_zero_iff.mpr fun i h => sub_ne_zero.mpr (hne i h)
  have heq (i) : (1-s)*(1+b i)+s = -b i*(s-v i) := by
    have := hb i
    unfold v
    field_simp
    ring
  have hden : denom b s = z*t := by
    unfold denom z t
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [← heq]; ring
  rw [← hq,eval_mul,eval_sub,eval_X,eval_C,he,hden]
  change _ = (s-1)*(t*∑ i, w i * (s-v i)⁻¹ * q.eval (v i))/(z*t)
  rw [← mul_assoc,mul_sum,div_eq_mul_inv,Finset.sum_mul,weight]
  refine sum_congr rfl fun i h => ?_
  rw [heq]
  have hx := sub_ne_zero.mpr (hne i h)
  have := hb i
  field_simp
  <;> ring

end Block
open Lean in
run_cmd do
  for n in #[``Block.weights] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
