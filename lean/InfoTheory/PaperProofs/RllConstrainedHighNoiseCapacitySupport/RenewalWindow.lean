import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.OneReveal
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalTV
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalMixing

/-! A uniform sign and one-past-symbol bound conditional on the
starting descriptor and age. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

structure WindowControl {m : ℕ} (P : ProbDist (Words (m+1))) (d : ℝ) (u : ℕ → ℝ) : Prop where
  mean : |av P (fun w => spin (bitAt m w))| ≤ d
  single : ∀ i : Fin m, OnePrediction P i.val (u (m-i.val))

lemma OnePrediction.cap {m i : ℕ} {P : ProbDist (Words (m+1))} {a b : ℝ}
    (h : OnePrediction P i a) (he : a ≤ b) : OnePrediction P i (min 1 b) := by
  intro c
  have hs : 0 ≤ av P (fun w => if bitAt i w = c then 1 else 0) :=
    sum_nonneg fun w _ => mul_nonneg (P.nonneg w) (by dsimp only; split <;> norm_num)
  rw [min_mul_of_nonneg _ _ hs,one_mul]
  refine le_min ?_ ((h c).trans (mul_le_mul_of_nonneg_right he hs))
  apply av_abs_bound
  intro w
  split
  · cases bitAt m w <;> norm_num [spin]
  simp

def profileAt (n L k : ℕ) := renewalProfile (n+1) (min 2 ((k:ℝ)/L))

def renewalError (n L : ℕ) (ρ : ℝ) := 9/(L:ℝ)+16*(ρ+renewalDelta n L)

def renewalEnvelope (n L : ℕ) (ρ : ℝ) (k : ℕ) :=
  min 1 (profileAt n L k + renewalError n L ρ)

lemma profileAt_mem (n L k : ℕ) : 0 ≤ profileAt n L k ∧ profileAt n L k ≤ 1 :=
  renewal_profile_mem _ (le_min (by norm_num) (by positivity)) (min_le_left _ _)

lemma profileAt_zero (n : ℕ) {L k : ℕ} (hL : 0 < L) (hk : 2*L ≤ k) :
    profileAt n L k = 0 := by
  have he : 2 ≤ (k:ℝ)/L := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hk)
  rw [profileAt,min_eq_left he]
  norm_num [renewalProfile]

lemma renewalEnvelope_mem (n L : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    0 ≤ renewalEnvelope n L ρ k ∧ renewalEnvelope n L ρ k ≤ 1 := by
  have hd : 0 ≤ renewalDelta n L := by
    rw [renewalDelta]
    exact div_nonneg (by positivity) (Blocks.mean_pos _).le
  exact ⟨le_min zero_le_one (add_nonneg (profileAt_mem n L k).1
    (by unfold renewalError; positivity)),min_le_left _ _⟩

theorem renewal_window (n : ℕ) {L K : ℕ} (hL : 0 < L) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall : ρ+renewalDelta n L ≤ 1/8)
    (hm : ∀ y j, K ≤ j → tvDistance ((renewalBlocks n L).chain.evolve j y)
      (renewalBlocks n L).stationary ≤ ρ) (x : (renewalBlocks n L).State) :
    WindowControl ((renewalBlocks n L).chain.future (2*K+1) x)
      ((renewalSource n L).bias+2*ρ) (renewalEnvelope n L ρ) := by
  let H := (renewalBlocks n L).chain
  obtain ⟨hb,hd,_⟩ := renewal_delta_le n hL
  change 0 ≤ H.source.bias at hb
  change 2*H.source.bias+_ ≤ _ at hd
  have he : 0 ≤ ρ+renewalDelta n L := add_nonneg hρ
    (hd.trans' (add_nonneg (by positivity) (div_nonneg (by norm_num) (Blocks.mean_pos _).le)))
  constructor
  · apply (split_abs _ H.source.bias).trans
    rw [abs_of_nonneg hb]
    have hh := (H.mean_close (2*K) x).trans (mul_le_mul_of_nonneg_left
      (hm x _ (by omega)) (by norm_num : (0:ℝ) ≤ 2))
    rw [add_comm]
    exact add_le_add le_rfl hh
  intro i
  let k := 2*K-i.val
  have hi : i.val+k = 2*K := by unfold k; omega
  have h : OnePrediction (H.future (i.val+k+1) x) i.val (renewalEnvelope n L ρ k) := by
    by_cases hc : K ≤ i.val
    · have hp : tvDistance (H.evolve i.val x) H.stat +
          tvDistance (lagPair H.source k)
            (fairPair ((-1:ℝ)^k*overlap n L k) (overlap_bound n L k)) ≤ ρ+renewalDelta n L :=
        add_le_add (hm x _ hc) (renewal_pair n k hL)
      apply (HiddenBinary.near_reveal i.val k x (overlap_bound n L k) hsmall he hp).cap
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      have huv : |overlap n L k-profileAt n L k| ≤ 9/(L:ℝ) := overlap_profile hL n k
      have hv : |overlap n L k| ≤ 9/(L:ℝ)+profileAt n L k := by
        apply (split_abs _ (profileAt n L k)).trans
        rw [abs_of_nonneg (profileAt_mem n L k).1]
        exact add_le_add huv le_rfl
      unfold renewalError
      linarith only [hv]
    have hf : ∀ y, |H.source.bias|+2*tvDistance (H.evolve k y) H.stat ≤ H.source.bias+2*ρ := by
      intro y
      rw [abs_of_nonneg hb]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm y k (by omega)) (by norm_num))
    apply (HiddenBinary.far_reveal i.val k x hf).cap
    unfold renewalError
    have hu : 0 ≤ 4/(renewalBlocks n L).mean := div_nonneg (by norm_num) (Blocks.mean_pos _).le
    linarith only [hd,hb,hρ,hu,(profileAt_mem n L k).1,show (0:ℝ) ≤ 9/L by positivity]
  rw [hi] at h
  exact h

end
run_cmd do
  for result in #[``OnePrediction.cap, ``profileAt_mem, ``profileAt_zero, ``renewalEnvelope_mem,
      ``renewal_window] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
