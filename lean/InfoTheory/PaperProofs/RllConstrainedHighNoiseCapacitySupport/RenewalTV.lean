import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SignPairTV
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalCompare
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalApproximation

/-! Lemma 9(e). Binary outcomes encode signs by the bijection spin. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

variable {n L : ℕ}

lemma overlap_bound (n L k : ℕ) : |(-1:ℝ)^k * overlap n L k| ≤ 1 := by
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  unfold overlap
  apply (av_abs_bound (g := fun _ => (1:ℝ)) (fun z => by split <;> norm_num)).trans
  exact (av_const _ _).le

lemma renewal_delta_le (n : ℕ) (hL : 0 < L) :
    0 ≤ (renewalSource n L).bias ∧
    2*(renewalSource n L).bias+4/(renewalBlocks n L).mean ≤ renewalDelta n L ∧
    renewalDelta n L ≤ (2*((n:ℝ)+1+7))/L := by
  rw [renewalSource,renewal_bias hL,renewalDelta,renewal_mean]
  have hp : (0:ℝ)<L := by exact_mod_cast hL
  constructor
  · positivity
  constructor
  · rw [← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  apply div_le_div_of_nonneg_left (by positivity) hp
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem renewal_pair (n k : ℕ) (hL : 0 < L) :
    tvDistance (lagPair (renewalSource n L) k)
      (fairPair ((-1:ℝ)^k*overlap n L k) (overlap_bound n L k)) ≤ renewalDelta n L := by
  obtain ⟨h1,h2,h3⟩ := lagPair_means (renewalSource n L) k
  obtain ⟨g1,g2,g3⟩ := fairPair_means _ (overlap_bound n L k)
  obtain ⟨h0,h4,_⟩ := renewal_delta_le n hL
  apply (pair_tv_bound h1 h2 h3 g1 g2 g3 h0).trans
  rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  linarith only [renewal_corr n k hL,h4]

theorem renewal_tail_corr (n : ℕ) (hL : 0 < L) (k : ℕ) (hk : 2*L ≤ k) :
    |av ((renewalSource n L).law (k+1))
      (fun x => spin (bitAt 0 x)*spin (bitAt k x))| ≤ 2*renewalDelta n L := by
  have hh := (lagPair_means (renewalSource n L) k).2.2
  unfold av lagPair at hh
  rw [← InfoTheory.Bridge.sum_pmf_mul_comp] at hh
  unfold av
  rw [hh,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have h := renewal_corr n k hL
  rw [overlap_zero hL n hk,sub_zero] at h
  obtain ⟨h0,h4,_⟩ := renewal_delta_le n hL
  linarith only [h0,h4,h]

theorem renewal_profile_corr (n : ℕ) (hL : 0 < L) (k : ℕ) :
    |(renewalSource n L).r k-renewalProfile (n+1) (min 2 ((k:ℝ)/L))| ≤
    2*renewalDelta n L + 9/L := by
  have h := renewal_corr n k hL
  obtain ⟨h0,h4,_⟩ := renewal_delta_le n hL
  exact (abs_sub_le _ (overlap n L k) _).trans
    (add_le_add (by linarith only [h0,h4,h]) (overlap_profile hL n k))

end
run_cmd do
  for result in #[``overlap_bound, ``renewal_delta_le, ``renewal_pair, ``renewal_tail_corr,
      ``renewal_profile_corr] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
