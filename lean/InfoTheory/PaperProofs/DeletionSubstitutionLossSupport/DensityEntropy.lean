import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WalshEntropy

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
open Real InfoTheory Quadratic
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def K : ℝ := 4*(9*exp 3)*(1+9*exp 3) + 3*exp 3/2

theorem density_entropy {d : Fn ι} {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ y, 0 ≤ d y) (hm : mean d = 1)
    (h4 : Fourth (fun y => d y - 1) (9*exp 3*r^2)) :
    |mean (fun y => d y * log (d y)) - moment (fun y => d y - 1) 2 / 2| ≤
      4*(9*exp 3)*(1+9*exp 3)*r^3 := by
  let e := fun y => d y*log (d y) - (d y-1) - (1/2:ℝ)*(d y-1)^2
  have he (y : Outcome ι) : |e y| ≤ 4*|d y-1|^3 := by
    have h := log_cubic (x := d y-1) (by linarith [hd y])
    rw [show 1+(d y-1)=d y by ring] at h
    unfold e
    rw [one_div,inv_mul_eq_div]
    exact h
  have hb := (avg_abs (zeroBias ι) e).trans (avg_mono (zeroBias ι) he)
  rw [avg_mul] at hb
  have ht := third_bound (by positivity : 0 ≤ 9*exp 3) hr h4
  unfold mean at ht hm
  unfold e at hb
  rw [avg_sub,avg_sub,avg_sub,hm,avg_const,avg_mul,sub_self,sub_zero,one_div,inv_mul_eq_div] at hb
  unfold moment mean
  exact hb.trans ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)).trans (le_of_eq (by ring)))

section
variable {J : Type} [Fintype J] [LinearOrder J] (P : ProbDist (Outcome J))

theorem base_one : base P (fun _ => 1) = 1 := by simp [base,P.sum_one]

theorem short_density (ρ : ℝ) (hz : Unbiased P) (S : Finset J)
    (hs : (S.card:ℝ)*ρ^2 ≤ 1) (hp : ∀ y, 0 ≤ mix P ρ S (fun _ => 1) y) :
    let d := mix P ρ S (fun _ => 1)
    |mean (fun y => d y * log (d y)) - ρ^4*pairSum P S/2| ≤ K*(S.card*ρ^2)^3 := by
  have hf := fourth_null P ρ S (f := fun _ => 1) (by simp) hz hs
  have he := second_error P ρ hz S hs
  unfold centered at hf he
  rw [base_one] at hf he
  have hd := density_entropy (by positivity : 0 ≤ (S.card:ℝ)*ρ^2) hp
    ((mix_mean P ρ _ _).trans (base_one P)) hf
  dsimp only
  unfold K
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hd).1,(abs_le.mp hd).2]

end

run_cmd do
  for result in #[``density_entropy, ``base_one, ``short_density] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
