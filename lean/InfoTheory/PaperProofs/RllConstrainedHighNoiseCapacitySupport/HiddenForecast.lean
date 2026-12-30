import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenCondition

/-! The target channel V can expose the current input, or produce a
fresh channel output. W is applied only to the earlier sites. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {B X : Type} [Fintype B] [Fintype X] (W : DMC Bool B) (V : Bool → ProbDist Bool)

def forecast {n : ℕ} (P : ProbDist (Words (n+1))) :=
  mixLaw P (fun x => (V (x (Fin.last n))).prod (dmcRow (W.power n) (front n x)))

lemma forecast_test {n : ℕ} (P : ProbDist (Words (n+1))) (f : Bool × (Fin n → B) → ℝ) :
    av (forecast W V P) f =
    av P (fun x => av (V (x (Fin.last n))) (fun b =>
      av (dmcRow (W.power n) (front n x)) (fun y => f (b,y)))) := by
  rw [forecast,av_mixLaw]
  simp only [av,Fintype.sum_prod_type,ProbDist.prod,mul_sum,mul_assoc]

lemma forecast_mix {n : ℕ} (P : ProbDist X) (Q : X → ProbDist (Words (n+1))) :
    forecast W V (mixLaw P Q) = mixLaw P (fun x => forecast W V (Q x)) := by
  apply av_ext
  intro f
  simp only [forecast_test,av_mixLaw]

lemma forecast_prepend {n : ℕ} (x : Words (n+1)) (b : Bool)
    (f : Bool × (Fin (n+1) → B) → ℝ) :
    av (V ((Fin.cons b x : Words (n+2)) (Fin.last (n+1)))) (fun c =>
      av (dmcRow (W.power (n+1)) (front (n+1) (Fin.cons b x))) (fun y => f (c,y))) =
    av (V (x (Fin.last n))) (fun c =>
      av (dmcRow (W.power n) (front n x)) (fun y =>
      av (dmcRow W b) (fun z => f (c,Fin.cons z y)))) := by
  have he : (Fin.cons b x : Words (n+2)) (Fin.last (n+1)) = x (Fin.last n) :=
    by change (Fin.cons b x : Words (n+2)) (Fin.last n).succ = _; rw [Fin.cons_succ]
  rw [he]
  congr 1
  funext c
  unfold av
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => B).sum_comp,Fintype.sum_prod_type,sum_comm]
  have hv : front (n+1) (Fin.cons b x) = Fin.cons b (front n x) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [front]
    change (Fin.cons b x : Words (n+2)) j.castSucc.succ = _
    simp [front]
  simp only [hv,dmcRow,DMC.power,Fin.prod_univ_succ,Fin.consEquiv_apply,
    Fin.cons_zero,Fin.cons_succ,mul_sum]
  refine sum_congr rfl (fun y _ => sum_congr rfl (fun z _ => ?_))
  ring

lemma av_exchange {A C : Type} [Fintype A] [Fintype C]
    (P : ProbDist A) (R : ProbDist C) (f : A → C → ℝ) :
    av P (fun a => av R (f a)) = av R (fun c => av P (fun a => f a c)) := by
  unfold av
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun c _ => sum_congr rfl (fun a _ => ?_))
  ring

variable (H : HiddenBinary X)

lemma HiddenBinary.forecast_step (n : ℕ) (x : X) :
    condEntropy (forecast W V (H.future (n+2) x)) =
      condEntropy (forecast W V (mixLaw (H.step x) (H.future (n+1)))) := by
  let Q := forecast W V (mixLaw (H.step x) (H.future (n+1)))
  let P := dmcRow W (H.emit x)
  let g := (Fin.consEquiv fun _ : Fin (n+1) => B)
  suffices he : forecast W V (H.future (n+2) x) =
      (indexed P (fun _ => Q)).map (Prod.map id g) by
    rw [he]
    exact condition_prepend _ _ _ g.injective
  apply av_ext
  intro f
  rw [show av ((indexed P (fun _ => Q)).map (Prod.map id g)) f =
    av (indexed P (fun _ => Q)) (f ∘ Prod.map id g) from (sum_pmf_mul_comp _ _ _).symm,
    indexed_av]
  simp only [Function.comp_apply,Prod.map_apply,id_eq,g,Fin.consEquiv_apply]
  rw [av_exchange P Q (fun z u => f (u.1,Fin.cons z u.2))]
  unfold Q
  rw [forecast_test,forecast_test,H.cons,av_mixLaw]
  simp only [forecast_prepend]
  rfl

end
run_cmd do
  for result in #[``forecast_test, ``forecast_mix, ``forecast_prepend, ``av_exchange,
      ``HiddenBinary.forecast_step] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
