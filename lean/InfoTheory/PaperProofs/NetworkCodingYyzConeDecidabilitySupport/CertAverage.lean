import InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

def avg [Nonempty X] (f : X → ℝ) := (1:ℝ) / Fintype.card X * ∑ x, f x

lemma avg_mono [Nonempty X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

lemma avg_const [Nonempty X] (r : ℝ) : avg (fun _ : X => r) = r := by
  have hx : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [avg,hx]

lemma avg_comm [Nonempty X] [Nonempty Y] (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg,← Finset.mul_sum]
  rw [Finset.sum_comm,mul_left_comm]

lemma avg_pair [Nonempty X] [Nonempty Y] (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← Finset.mul_sum]
  ring

lemma avg_change [Nonempty X] [Nonempty Y] (e : X ≃ Y) (f : Y → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e,e.sum_comp]

lemma avg_sum [Nonempty X] (f : X → Y → ℝ) :
    avg (fun x => ∑ y, f x y) = ∑ y, avg (fun x => f x y) := by
  unfold avg
  rw [Finset.sum_comm,Finset.mul_sum]

lemma avg_eval [DecidableEq I] [Nonempty X] (i : I) (f : X → ℝ) :
    avg (fun u : I → X => f (u i)) = avg f := by
  let e : ((I → X) × X) ≃ ((I → X) × X) := {
    toFun p := (Function.update p.1 i p.2,p.1 i)
    invFun p := (Function.update p.1 i p.2,p.1 i)
    left_inv p := by simp
    right_inv p := by simp }
  have h := avg_change e (fun p => f p.2)
  rw [avg_pair,avg_pair] at h
  simpa only [e,Equiv.coe_fn_mk,avg_const] using h

lemma dist_ext {P Q : ProbDist X} (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P; cases Q; congr; exact funext h

lemma map_avg [Nonempty X] (f : X → Y) (g : Y → ℝ) :
    ∑ y, (ProbDist.uniform.map f).pmf y * g y = avg (fun x => g (f x)) := by
  simp only [ProbDist.map,ProbDist.uniform,Finset.sum_mul,ite_mul,zero_mul,avg]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

lemma map_indicator [Nonempty X] (f : X → Y) (y : Y) :
    (ProbDist.uniform.map f).pmf y = avg (fun x => if f x = y then 1 else 0) := by
  simpa [mul_ite] using map_avg f (fun z => if z = y then 1 else 0)

lemma map_eval [DecidableEq I] [Nonempty X] (i : I) :
    (ProbDist.uniform : ProbDist (I → X)).map (fun u => u i) = ProbDist.uniform := by
  apply dist_ext
  intro x
  rw [map_indicator,avg_eval i (fun y => if y = x then 1 else 0)]
  simp [avg,ProbDist.uniform]

lemma fst_pair [Nonempty X] (f : X → Y) (g : X → Z) :
    (ProbDist.uniform.map (fun x => (f x,g x))).fst = ProbDist.uniform.map f := by
  apply dist_ext
  intro y
  rw [map_indicator]
  have h := map_avg (fun x => (f x,g x)) (fun p => if p.1 = y then 1 else 0)
  rw [← h,Fintype.sum_prod_type,Finset.sum_eq_single y]
  · simp [ProbDist.fst]
  · intro u _ hu; simp [hu]
  · simp

lemma snd_pair [Nonempty X] (f : X → Y) (g : X → Z) :
    (ProbDist.uniform.map (fun x => (f x,g x))).snd = ProbDist.uniform.map g := by
  apply dist_ext
  intro z
  rw [map_indicator]
  have h := map_avg (fun x => (f x,g x)) (fun p => if p.2 = z then 1 else 0)
  simpa [ProbDist.snd,Fintype.sum_prod_type,mul_ite] using h

open Lean in
run_cmd do
  for n in #[``avg, ``avg_mono, ``avg_const, ``avg_comm, ``avg_pair, ``avg_change, ``avg_sum, ``avg_eval, ``dist_ext, ``map_avg, ``map_indicator, ``map_eval, ``fst_pair, ``snd_pair] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
