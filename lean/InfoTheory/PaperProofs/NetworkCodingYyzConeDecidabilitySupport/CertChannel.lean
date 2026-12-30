import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertCounts
import InfoTheory.Bridge.ChannelAchievability
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

open Bridge
variable [DecidableEq I]

/-- Replace a single uniform coordinate by a fresh independent symbol.
The explicit involution also covers singleton alphabets. -/
lemma refresh [Nonempty X] (i : I) (f : (I → X) → ℝ) :
    avg f = avg (fun x => avg (fun u => f (Function.update u i x))) := by
  let e : ((I → X) × X) ≃ ((I → X) × X) := {
    toFun p := (Function.update p.1 i p.2,p.1 i)
    invFun p := (Function.update p.1 i p.2,p.1 i)
    left_inv p := by simp
    right_inv p := by simp }
  have h := avg_change e (fun p => f p.1)
  rw [avg_pair,avg_pair] at h
  rw [avg_comm (fun x u => f (Function.update u i x))]
  simpa only [e,Equiv.coe_fn_mk,avg_const] using h.symm

variable [Nonempty X]

def channel (i : I) (f : (I → X) → Y) : DMC X Y where
  trans x := (ProbDist.uniform.map (fun u => f (Function.update u i x))).pmf
  nonneg x := (ProbDist.uniform.map (fun u => f (Function.update u i x))).nonneg
  sum_one x := (ProbDist.uniform.map (fun u => f (Function.update u i x))).sum_one

lemma channel_joint (i : I) (f : (I → X) → Y) :
    (channel i f).joint ProbDist.uniform =
      ProbDist.uniform.map (fun u => (u i,f u)) := by
  apply dist_ext
  rintro ⟨x,y⟩
  rw [map_indicator,refresh i]
  change (1:ℝ)/Fintype.card X * (ProbDist.uniform.map
    (fun u => f (Function.update u i x))).pmf y = _
  rw [map_indicator]
  unfold avg
  rw [Finset.sum_eq_single x]
  · simp
  · intro u _ hu; simp [hu]
  · simp

lemma channel_info (i : I) (f : (I → X) → Y) :
    (channel i f).mutualInfo ProbDist.uniform = info (fun u => u i) f := by
  rw [DMC.mutualInfo,channel_joint]
  rfl

lemma avg_prod (f : I → X → ℝ) :
    (∏ i, avg (f i)) = avg (fun u : I → X => ∏ i, f i (u i)) := by
  simp only [avg,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.prod_sum,
    Fintype.card_fun,Nat.cast_pow,div_pow,one_pow]

lemma channel_power (i : I) (f : (I → X) → Y) (x : Fin n → X) (y : Fin n → Y) :
    ((channel i f).power n).trans x y =
    (ProbDist.uniform.map (fun u : Fin n → I → X =>
      fun j => f (Function.update (u j) i (x j)))).pmf y := by
  rw [map_indicator]
  let g (j : Fin n) (u : I → X) : ℝ := if f (Function.update u i (x j)) = y j then 1 else 0
  have e : ((channel i f).power n).trans x y = ∏ j, avg (g j) :=
    by
      change (∏ j, (channel i f).trans (x j) (y j)) = _
      refine Finset.prod_congr rfl fun j _ => ?_
      exact map_indicator (fun u => f (Function.update u i (x j))) (y j)
  rw [e,avg_prod]
  apply congrArg avg
  funext u
  split
  · rename_i h
    refine Finset.prod_eq_one fun j _ => ?_
    exact ite_eq_left (congrFun h j)
  · rename_i h
    obtain ⟨j,hj⟩ : ∃ j, f (Function.update (u j) i (x j)) ≠ y j := by
      by_contra! e'
      exact h (funext e')
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    exact ite_eq_right hj

lemma channel_average (i : I) (f : (I → X) → Y) (x : Fin n → X) (g : (Fin n → Y) → ℝ) :
    avg (fun u : Fin n → I → X => g (fun j => f (Function.update (u j) i (x j)))) =
      ∑ y, ((channel i f).power n).trans x y * g y := by
  simp_rw [channel_power]
  exact (map_avg _ _).symm

open Lean in
run_cmd do
  for n in #[``refresh, ``channel, ``channel_joint, ``channel_info, ``avg_prod, ``channel_power, ``channel_average] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
