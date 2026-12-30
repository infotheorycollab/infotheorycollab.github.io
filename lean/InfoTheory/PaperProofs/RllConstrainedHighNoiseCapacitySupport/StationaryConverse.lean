import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ProfileConverse
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ProfileValues
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureRate
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SymmetricRate

/-! Lower bound in Theorem 1 for each stationary legal input. No
operational-capacity characterization or stationarization is assumed. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset Filter
open scoped Topology
noncomputable section

variable (S : StationaryInput)

/-- Every block of positive probability avoids consecutive ones. -/
def StationaryInput.Legal : Prop :=
  ∀ n (x : Words n), 0 < (S.law n).pmf x →
    ∀ i, i+1 < n → bitAt i x = true → bitAt (i+1) x = false

def lagSpin {n : ℕ} (k : ℕ) (x : Words n) :=
  (-1:ℝ)^k * spin (bitAt k x ^^ bitAt 0 x)

lemma av_lagSpin {n k : ℕ} (hk : k < n) :
    av (S.law n) (lagSpin k) = S.r k := by
  have h := S.moments.pair n k k hk le_rfl
  rw [Nat.sub_self] at h
  unfold lagSpin
  rw [av_scale, av_sign _ (fun x => bitAt k x ^^ bitAt 0 x)]
  exact h

lemma lagSpin_step (a b c : Bool) (k : ℕ) (h : b = true → c = false) :
    (-1:ℝ)^k * spin (b ^^ a) - spin b - spin c ≤ (-1:ℝ)^(k+1) * spin (c ^^ a) := by
  rw [pow_succ]
  rcases neg_one_pow_eq_or ℝ k with he|he <;>
    cases a <;> cases b <;> cases c <;> simp at h <;> norm_num [he, spin]

theorem stationary_lags (hL : S.Legal) :
    0 ≤ S.bias ∧ (∀ k : ℕ, 1-2*S.bias*k ≤ S.r k) ∧ ∀ k, S.r k ≤ 1 := by
  have hu (k : ℕ) : S.r k ≤ 1 := by
    rw [← av_lagSpin S (Nat.lt_succ_self k), ← av_const (S.law (k+1)) 1]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ ((S.law _).nonneg x)
    unfold lagSpin
    rcases neg_one_pow_eq_or ℝ k with he|he <;>
      cases (bitAt k x ^^ bitAt 0 x) <;> norm_num [he, spin]
  have hr (k : ℕ) : 1-2*S.bias*k ≤ S.r k := by
    induction k with
    | zero =>
      rw [← av_lagSpin S (Nat.lt_succ_self 0)]
      have he : @lagSpin 1 0 = fun _ => 1 := by
        funext x
        unfold lagSpin
        cases bitAt 0 x <;> simp [spin]
      rw [he, av_const]
      simp
    | succ k ih =>
      let P := S.law (k+2)
      have h : av P (fun x => lagSpin k x - spin (bitAt k x) - spin (bitAt (k+1) x)) ≤
          av P (lagSpin (k+1)) := by
        refine sum_le_sum fun x _ => ?_
        rcases (P.nonneg x).eq_or_lt with hz|hp
        · rw [← hz, zero_mul, zero_mul]
        exact mul_le_mul_of_nonneg_left
          (lagSpin_step (bitAt 0 x) (bitAt k x) (bitAt (k+1) x) k (hL _ x hp k (by omega))) hp.le
      unfold P at h
      rw [av_sub, av_sub, av_lagSpin S (by omega : k < k+2),
        av_lagSpin S (by omega : k+1 < k+2), av_sign _ (bitAt k), av_sign _ (bitAt (k+1)),
        S.moments.single (k+2) k (by omega), S.moments.single (k+2) (k+1) (by omega)] at h
      rw [Nat.cast_succ]
      linarith only [ih,h]
  have h := (hr 1).trans (hu 1)
  rw [Nat.cast_one] at h
  exact ⟨by linarith only [h],hr,hu⟩

theorem stationary_profile (hL : S.Legal) {t J : ℝ} (ht : 0 < t) (ht' : t ≤ 1/8)
    {F : ℝ → ℝ} (hF : ProfileData F J) :
    ∃ K : ℕ, 1 ≤ K ∧ K*t ≤ 1/2 ∧
    profileC J*t^(5/3:ℝ) - 7*t^2 ≤ (1-2*(K:ℝ)*t)*(t*S.bias^2/2) +
      t^2*(∑ j ∈ range K, F (S.r (j+1))) - (K:ℝ)^2*t^3 := by
  obtain ⟨hd,hr,hu⟩ := stationary_lags S hL
  exact ⟨⌊2*t^(-(1/3:ℝ))⌋₊, profile_converse ht ht' hd F hF.zero hF.one hF.mono
    hF.area hF.lower hF.upper S.r hr hu (fun _ => hF.nonneg _)⟩

theorem stationary_bec_converse (hL : S.Legal) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/8) :
    ∃ R, Tendsto (fun n : ℕ => Real.log 2 * (bec t ht.le (by linarith) n).mutualInfo (S.law n) / n)
      atTop (𝓝 R) ∧
      profileC (Real.log 2 - 1/2)*t^(5/3:ℝ) - 7*t^2 ≤ t*Real.log 2-R := by
  obtain ⟨R,hr,_,hpair⟩ := bec_pair_converse S ht.le (by linarith)
  obtain ⟨K,hk,hkt,h⟩ := stationary_profile S hL ht ht' profile_bec
  exact ⟨R,hr,h.trans (hpair K hk hkt)⟩

theorem stationary_bsc_converse (hL : S.Legal) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (ht : 0 < (1-2*p)^2) (ht' : (1-2*p)^2 ≤ 1/8) :
    let t := (1-2*p)^2
    ∃ R, Tendsto (fun n : ℕ => Real.log 2 * ((bsc p hp hu).power n).mutualInfo (S.law n) / n)
      atTop (𝓝 R) ∧
      profileC (1/6)*t^(5/3:ℝ) - 7*t^2 ≤ Real.log 2-Real.binEntropy p-R := by
  intro t
  obtain ⟨R,hr,_,hpair⟩ := bsc_pair_converse p hp hu S
  obtain ⟨K,hk,hkt,h⟩ := stationary_profile S hL ht ht' profile_bsc
  exact ⟨R,hr,h.trans (hpair K hk hkt)⟩

end
run_cmd do
  for result in #[``av_lagSpin, ``lagSpin_step, ``stationary_lags, ``stationary_profile,
      ``stationary_bec_converse, ``stationary_bsc_converse] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
