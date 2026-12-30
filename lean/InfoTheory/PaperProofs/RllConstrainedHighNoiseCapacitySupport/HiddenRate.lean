import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenForecast
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortRates

/-! Conditioning on the hidden state K sites before the present
bounds the full entropy deficit by any uniform conditional bound. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter InfoTheory.Bridge InfoTheory.Known.Operational Finset
noncomputable section

variable {B X : Type} [Fintype B] [Fintype X] (W : DMC Bool B) (V : Bool → ProbDist Bool)

def forecastGap {n : ℕ} (P : ProbDist (Words (n+1))) :=
  Real.log 2 - Real.log 2*condEntropy (forecast W V P)

lemma forecast_mix_bound {n : ℕ} (P : ProbDist X) (Q : X → ProbDist (Words (n+1)))
    {C : ℝ} (h : ∀ x, forecastGap W V (Q x) ≤ C) :
    forecastGap W V (mixLaw P Q) ≤ C := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have he : av P (fun x => forecastGap W V (Q x)) ≤ C := by
    rw [← av_const P C]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)
  unfold forecastGap at *
  rw [av_sub,av_const,av_scale] at he
  rw [forecast_mix]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (condition_mix P (fun x => forecast W V (Q x))) hl.le) _).trans he

theorem HiddenBinary.forecast_bound (H : HiddenBinary X) {k : ℕ} {C : ℝ}
    (h : ∀ x, forecastGap W V (H.future (k+1) x) ≤ C) :
    ∀ᶠ n in atTop, forecastGap W V (H.source.law (n+1)) ≤ C := by
  filter_upwards [eventually_ge_atTop k] with n hn
  apply forecast_mix_bound W V H.stat (H.future (n+1))
  induction n,hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    intro x
    unfold forecastGap
    rw [HiddenBinary.forecast_step]
    exact forecast_mix_bound W V _ _ ih

lemma forecast_input (S : StationaryInput) (n : ℕ) :
    forecast W diracDist (S.law (n+1)) = inputPast W S n := by
  apply av_ext
  intro f
  rw [forecast_test,inputPast_test]
  simp [av,diracDist]

lemma forecast_channel (W : DMC Bool Bool) {n : ℕ} (P : ProbDist (Words (n+1))) :
    forecast W (dmcRow W) P =
      (((W.power (n+1)).joint P).snd).map
        (fun y => (y (Fin.last n),fun j : Fin n => y j.castSucc)) := by
  apply av_ext
  intro f
  rw [forecast_test]
  unfold av
  rw [← sum_pmf_mul_comp]
  simp only [ProbDist.snd,DMC.joint,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Fin.snocEquiv fun _ : Fin (n+1) => Bool).sum_comp,Fintype.sum_prod_type]
  simp only [dmcRow,DMC.power,Fin.snocEquiv_apply,Fin.prod_univ_castSucc,
    Fin.snoc_castSucc,Fin.snoc_last,mul_sum,front]
  refine sum_congr rfl (fun z _ => sum_congr rfl (fun y _ => ?_))
  ring

variable (H : HiddenBinary X) {k : ℕ} {C : ℝ}

theorem HiddenBinary.bec_bound (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (h : ∀ x, forecastGap (erasureDmc t ht hu) diracDist (H.future (k+1) x) ≤ C) :
    t*Real.log 2-stationaryNats (erasureDmc t ht hu) H.source ≤ t*C := by
  obtain ⟨R,hR,_,hl⟩ := bec_gap_limit H.source t ht hu
  rw [rate_nats hR]
  apply le_of_tendsto hl
  filter_upwards [HiddenBinary.forecast_bound _ _ H h] with n hn
  unfold forecastGap at hn
  rw [forecast_input] at hn
  exact mul_le_mul_of_nonneg_left hn ht

theorem HiddenBinary.bsc_bound (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : ∀ x, forecastGap (bsc p hp hu) (dmcRow (bsc p hp hu)) (H.future (k+1) x) ≤ C) :
    Real.log 2-Real.binEntropy p-stationaryNats (bsc p hp hu) H.source ≤ C := by
  obtain ⟨R,hR,_,hl⟩ := bsc_gap_limit H.source p hp hu
  rw [rate_nats hR]
  apply le_of_tendsto hl
  filter_upwards [HiddenBinary.forecast_bound _ _ H h] with n hn
  unfold forecastGap at hn
  rw [forecast_channel] at hn
  exact hn

end
run_cmd do
  for result in #[``forecast_mix_bound, ``HiddenBinary.forecast_bound, ``forecast_input, ``forecast_channel,
      ``HiddenBinary.bec_bound, ``HiddenBinary.bsc_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
