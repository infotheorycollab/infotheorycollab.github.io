import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PieceVariation

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {n p H : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem interior_total (P : ProbDist (Word n)) (t L : ℕ) (ht : (t+2)*p ≤ n)
    (hH : 2*(2*(H:ℝ))^2 ≤ (p:ℝ)*(2*q*(1-q))) (hm : 8 ≤ (p:ℝ)*(2*q*(1-q)))
    (hp : 0 < p) (hh : 0 < H) :
    ∑ i ∈ Finset.range t, (segmentVariation hq P L ((i+1)*p) p + L) ≤
      (t:ℝ)*(shortCost ρ H L + 1 + L) + 192*(p*q)*blockLoss hr hq P := by
  have he (i : ℕ) : segmentVariation hq P L ((i+1)*p) p + L ≤
      shortCost ρ H L + 1 + L + 64*(p*q) *
        ∑ x, P.pmf x * avgFee ρ hq H (segment ((i+1)*p) p x) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
      mul_le_mul_of_nonneg_left
        (interior_variation hr hq (segment ((i+1)*p) p x) hp hh L) (P.nonneg x))
    simp only [mul_add,mul_one,mul_left_comm (P.pmf _) (64*(p*q)),
      Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,P.sum_one,one_mul] at h
    unfold segmentVariation
    linarith

  apply le_trans (Finset.sum_le_sum (fun i _ => he i))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum]
  have hq' := hq.1
  linarith [mul_le_mul_of_nonneg_left (fees hr hq P t ht hH hm)
    (by positivity : 0 ≤ 64*((p:ℝ)*q))]

noncomputable def rawVariation (hq : q ∈ Interior) (P : ProbDist (Word n)) (L : ℕ) :=
  ∑ x, P.pmf x * avgVariation hq L x

theorem whole_variation (P : ProbDist (Word n)) (L : ℕ)
    (hH : 2*(2*(H:ℝ))^2 ≤ (p:ℝ)*(2*q*(1-q))) (hm : 8 ≤ (p:ℝ)*(2*q*(1-q)))
    (hp : 0 < p) (hh : 0 < H) (hn : 2*p ≤ n) :
    rawVariation hq P L ≤ 3*(p*q) + L + ((n:ℝ)/p)*(shortCost ρ H L + 1 + L) +
      192*(p*q)*blockLoss hr hq P := by
  let t := n/p - 2
  have h2 : 2 ≤ n/p := (Nat.le_div_iff_mul_le hp).mpr hn
  have ht : (t+2)*p ≤ n := by unfold t; rw [Nat.sub_add_cancel h2]; exact Nat.div_mul_le_self _ _
  have hj : n-(t+1)*p ≤ 2*p := by
    have he := Nat.mod_add_div n p
    rw [Nat.mul_comm p,show n/p = t+2 from (Nat.sub_add_cancel h2).symm,Nat.add_mul] at he
    rw [Nat.add_mul,one_mul]
    have := Nat.mod_lt n hp
    omega
  have hs := piece_sum hq P L p t ht
  unfold segmentVariation at hs
  simp only [segment_self] at hs
  have he := interior_total hr hq P t L ht hH hm hp hh
  unfold segmentVariation at he
  have hi : (t:ℝ) ≤ (n:ℝ)/p := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (le_trans (Nat.mul_le_mul_right p (by omega : t ≤ t+2)) ht)
  have hq' := hq.1
  unfold rawVariation
  linarith [mul_le_mul_of_nonneg_right hi (by unfold shortCost; positivity :
    0 ≤ shortCost ρ H L + 1 + L),
    mul_le_mul_of_nonneg_right (show ((n-(t+1)*p:ℕ):ℝ) ≤ 2*p by exact_mod_cast hj) hq'.le]

run_cmd do
  for result in #[``interior_total, ``whole_variation] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
