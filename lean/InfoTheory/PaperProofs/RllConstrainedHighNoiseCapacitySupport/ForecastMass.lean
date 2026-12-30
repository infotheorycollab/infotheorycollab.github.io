import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenRate
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PriorDeficit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnChain

/-! Reporting the conditional entropy deficit as a weighted sum over
earlier outputs, retaining the exact input-sign numerator on each fiber. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {B : Type} [Fintype B] (W : DMC Bool B) (V : Bool → ProbDist Bool)
  {n : ℕ} (P : ProbDist (Words (n+1)))

def massAt (y : Fin n → B) :=
  av P (fun x => (W.power n).trans (front n x) y)

def signAt (y : Fin n → B) :=
  av P (fun x => (W.power n).trans (front n x) y * spin (bitAt n x))

lemma forecast_slice (y : Fin n → B) (f : Bool → ℝ) :
    ∑ b, (forecast W V P).pmf (b,y) * f b =
      av P (fun x => (W.power n).trans (front n x) y * av (V (bitAt n x)) f) := by
  change (∑ b, av P (fun x => (V (x (Fin.last n))).pmf b *
    (W.power n).trans (front n x) y)*f b) = _
  unfold av
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have he : bitAt n x = x (Fin.last n) := by simp [bitAt]; rfl
  rw [he]
  apply sum_congr rfl
  intro b _
  ring

lemma forecast_mass (y : Fin n → B) : (forecast W V P).snd.pmf y = massAt W P y := by
  simpa only [ProbDist.snd,massAt,mul_one,av_const] using forecast_slice W V P y (fun _ => 1)

lemma forecast_marginal (f : (Fin n → B) → ℝ) :
    (∑ y, massAt W P y*f y) =
    av P (fun x => av (dmcRow (W.power n) (front n x)) f) := by
  unfold massAt av
  simp only [sum_mul,mul_sum,mul_assoc,dmcRow]
  rw [sum_comm]

lemma mass_total : ∑ y, massAt W P y = 1 := by
  simpa only [mul_one,av_const] using forecast_marginal W P (fun _ => 1)

lemma mass_pos (y : Fin n → B) : 0 ≤ massAt W P y :=
  (forecast_mass W diracDist P y) ▸ ((forecast W diracDist P).snd.nonneg y)

lemma sign_at_bound (y : Fin n → B) : |signAt W P y| ≤ massAt W P y := by
  apply av_abs_bound
  intro x
  have hn : 0 ≤ (W.power n).trans (front n x) y :=
    (dmcRow (W.power n) (front n x)).nonneg y
  rw [abs_mul,abs_of_nonneg hn]
  cases bitAt n x <;> simp [spin]

lemma forecast_deficit {β : ℝ} (hv : ∀ b, av (V b) spin = β*spin b) :
    forecastGap W V P =
      ∑ y, massAt W P y * deficit (β*signAt W P y/massAt W P y) := by
  let Q := forecast W V P
  have h := (outputGap_conditional (Q.map Prod.swap)).1
  unfold outputGap at h
  rw [fst_map_swap,shannonEntropy_swap] at h
  refine h.trans ?_
  apply sum_congr rfl
  intro y _
  have he : (Q.map Prod.swap).pmf (y,true) = Q.pmf (true,y) := by
    classical
    have h0 := sum_pmf_mul_comp Q Prod.swap (fun z => if z = (y,true) then (1:ℝ) else 0)
    simpa [Prod.swap_eq_iff_eq_swap] using h0.symm
  have hc := conditionalBit_mass (Q.map Prod.swap) y true
  rw [fst_map_swap,he] at hc
  have hm : Q.snd.pmf y = massAt W P y := forecast_mass W V P y
  rw [← hm]
  apply weighted_apply deficit
  by_cases hz : Q.snd.pmf y = 0
  · simp [hz]
  rw [meanSign,mul_sub,mul_one,mul_left_comm _ 2,hc,mul_div_cancel₀ _ hz]
  have hs : (∑ b, Q.pmf (b,y)*spin b) = β*signAt W P y := by
    unfold Q
    rw [forecast_slice,signAt,← av_scale]
    simp only [hv,mul_left_comm β]
  rw [← hs]
  change (∑ b, Q.pmf (b,y))-2*Q.pmf (true,y) = _
  simp [spin]
  ring

end
run_cmd do
  for result in #[``forecast_slice, ``forecast_mass, ``forecast_marginal, ``mass_total,
      ``mass_pos, ``sign_at_bound, ``forecast_deficit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
