import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RevealBudget

/-! The finite BEC block loss for the repaired source. The parity
argument bounds the total short-pair surcharge by T/2. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T : ℕ}

def singleCharge (n : ℕ) (m : Words T) :=
  ∑ i : Fin T, oneCost n * inclusion {i} m

def pairCharge (n : ℕ) (m : Words T) :=
  ∑ i : Fin T, ∑ a : Fin (n+1) ⊕ Fin T,
    secondBudget n T a * bothRevealed i (secondSite i a) m

lemma charge_cover (n : ℕ) (m : Words T) :
    revealCost (cellLaw n T) m ≤ singleCharge n m + pairCharge n m +
      largeCost (cellLaw n T) m := by
  have hs (i : Fin T) (_ : i ∈ univ) : 0 ≤ oneCost n * inclusion {i} m := by
    unfold oneCost inclusion
    split <;> positivity
  have hp (i : Fin T) (a : Fin (n+1) ⊕ Fin T) (_ : a ∈ univ) :
      0 ≤ secondBudget n T a * bothRevealed i (secondSite i a) m :=
    mul_nonneg (secondBudget_nonneg _) (both_nonneg _ _ _)
  have hsn : 0 ≤ singleCharge n m := sum_nonneg hs
  have hpn : 0 ≤ pairCharge n m := sum_nonneg fun i _ => sum_nonneg (hp i)
  unfold largeCost
  by_cases h : 3 ≤ (keptMask m).card
  · rw [ite_eq_left h]
    linarith only [hsn,hpn]
  rw [ite_eq_right h,add_zero]
  rcases (show (keptMask m).card = 0 ∨ (keptMask m).card = 1 ∨ (keptMask m).card = 2 by omega)
    with hm|hm|hm
  · exact (reveal_empty _ m (card_eq_zero.mp hm)).trans (add_nonneg hsn hpn)
  · obtain ⟨i,hi⟩ := card_eq_one.mp hm
    have hb := single_le_sum hs (mem_univ i)
    have hx : inclusion {i} m = 1 := by simp [inclusion,hi]
    rw [hx,mul_one] at hb
    exact (reveal_single n m i hi).trans (hb.trans (le_add_of_nonneg_right hpn))
  obtain ⟨i,j,hij,he⟩ := ordered_pair hm
  obtain ⟨a,ha,hc⟩ := two_budget n m i j hij he
  have hb := (single_le_sum (hp i) (mem_univ a)).trans
    (single_le_sum (fun l _ => sum_nonneg (hp l)) (mem_univ i))
  have hx : bothRevealed i (secondSite i a) m = 1 := by
    rw [ha]; simp [bothRevealed,hij.ne,inclusion,he]
  rw [hx,mul_one] at hb
  exact hc.trans (hb.trans (le_add_of_nonneg_left hsn))

variable (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)

lemma single_charge_mean (n T : ℕ) :
    av (revealLaw t ht hu T) (singleCharge n) = (T:ℝ)*t*oneCost n := by
  unfold singleCharge
  rw [av_finset_sum _ _ (fun i m => oneCost n * inclusion {i} m)]
  simp only [av_scale,reveal_probability,card_singleton,pow_one,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

lemma pair_charge_mean (n T : ℕ) :
    av (revealLaw t ht hu T) (pairCharge n) ≤
      (T:ℝ)*((((n:ℝ)+1)*(Real.log 2-1/2)+1/2+T/((n:ℝ)+1)^2)*t^2) := by
  let f := fun (i : Fin T) a m => secondBudget n T a * bothRevealed i (secondSite i a) m
  unfold pairCharge
  rw [av_finset_sum _ _ (fun i m => ∑ a, f i a m)]
  trans ∑ _i : Fin T, (((n:ℝ)+1)*(Real.log 2-1/2)+1/2+T/((n:ℝ)+1)^2)*t^2
  · refine sum_le_sum fun i _ => ?_
    rw [av_finset_sum _ _ (f i)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (secondBudget_sum n T) (sq_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun a _ => ?_
    unfold f
    rw [av_scale]
    exact mul_le_mul_of_nonneg_left (both_probability t ht hu i _) (secondBudget_nonneg a)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def becQ (n T : ℕ) (t : ℝ) :=
  (T:ℝ)*t*oneCost n + (T:ℝ)*((((n:ℝ)+1)*(Real.log 2-1/2)+1/2+T/((n:ℝ)+1)^2)*t^2) +
  ((T:ℝ)*t * ((T:ℝ)*t/(4*((n:ℝ)+1)^2) +
    t^2*((T:ℝ)*(n+1)/3 + (T:ℝ)^2/(4*((n:ℝ)+1)^3))) +
    (2*(T:ℝ)^2*(n+1)*t^3 + (T:ℝ)^3*t^3/(8*((n:ℝ)+1)^4)))

theorem bec_cell_loss (n T : ℕ) (hT : T*t ≤ 1) :
    T*(t*Real.log 2) - blockNats (erasureDmc t ht hu) (cellLaw n T) ≤ becQ n T t := by
  rw [bec_block_loss]
  let P := cellLaw n T
  change av (revealLaw t ht hu T) (revealCost P) ≤ _
  calc
    _ ≤ av (revealLaw t ht hu T) (fun m =>
        singleCharge n m + pairCharge n m + largeCost P m) := by
      refine sum_le_sum fun m _ => ?_
      exact mul_le_mul_of_nonneg_left (charge_cover n m) ((revealLaw t ht hu T).nonneg m)
    _ = av (revealLaw t ht hu T) (singleCharge n) +
        av (revealLaw t ht hu T) (pairCharge n) +
        av (revealLaw t ht hu T) (largeCost P) := by
      simp only [av,mul_add,sum_add_distrib]
    _ ≤ _ := add_le_add
      (add_le_add (single_charge_mean t ht hu n T).le (pair_charge_mean t ht hu n T))
      (large_cost_cell t ht hu n hT)

end
run_cmd do
  for result in #[``charge_cover, ``single_charge_mean, ``pair_charge_mean, ``bec_cell_loss] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
