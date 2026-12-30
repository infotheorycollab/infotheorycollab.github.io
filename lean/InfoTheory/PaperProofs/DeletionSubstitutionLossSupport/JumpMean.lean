import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Conflict
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PrefixMean
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.JumpCell
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n j k D L : ℕ} {q w β γ t : ℝ}
noncomputable section

def localMean (hq : q ∈ Interior) (x : Word n) (z : Word k) (D y : ℕ) :=
  ∑ u, (masks hq n).pmf u * twoSided (extract u x) D y (bit z y)

theorem localMean_nonneg (hq : q ∈ Interior) (x : Word n) (z : Word k) (D y : ℕ) :
    0 ≤ localMean hq x z D y := by
  exact Finset.sum_nonneg fun u _ => mul_nonneg ((masks hq n).nonneg _)
    (add_nonneg (Finset.sum_nonneg (fun _ _ => (gap_bound _ _).1))
      (Finset.sum_nonneg (fun _ _ => (gap_bound _ _).1)))

theorem amount_mean (hq : q ∈ Interior) (x : Word n) (z : Word k) (y : ℕ)
    (hj : j ≤ n) {l : ℕ} (hl : l ≤ n) (hD : 0 < D)
    (ht : ⌊t*n⌋₊ ≤ n)
    (hj' : |j*q-(y:ℝ)| ≤ 1) (hl' : |l*q-((y+L:ℕ):ℝ)| ≤ 1)
    (hb : 0 < β) (hg : 0 < γ)
    (hv : |(⌊t*n⌋₊:ℝ)-j| * (q*(1-q)) ≤ β^2)
    (hw : |(l:ℝ)-j| * (q*(1-q)) ≤ γ^2) :
    (∑ u, (masks hq n).pmf u * amount q t x u j l y L (bit z y) (bit z (y+L))) ≤
      localMean hq x z D y + localMean hq x z D (y+L) +
        (β+2*γ+4*((n:ℝ)*q*(1-q)+1)/D) := by
  have hu := prefix_abs hq (a := fun _ => 1) (by simp) ht hj hb hv
  have hr := prefix_abs hq (a := fun _ => 1) (by simp) hl hj hg hw
  have hs := prefix_abs hq (a := indicatorOf x)
    (fun i => by unfold indicatorOf; cases x i <;> simp) hl hj hg hw
  simp only [amount,boundaryCharge,mul_add ((masks hq n).pmf _),Finset.sum_add_distrib,localMean]
  have h₁ := residual_avg hq hD x hj y hj' (bit z y)
  have h₂ := residual_avg hq hD x hl (y+L) hl' (bit z (y+L))
  rw [show 4*((n:ℝ)*q*(1-q)+1)/D = 2*(2*((n:ℝ)*q*(1-q)+1)/D) by ring]
  linarith only [hu,hr,hs,h₁,h₂]

theorem rounded_mean (hq : q ∈ Interior) (hw : 0 < w) (ht : ⌊t*n⌋₊ ≤ n)
    (hb : 0 < β) (hv : (n:ℝ)*q*(1-q) ≤ β^2) :
    ∑ u, (masks hq n).pmf u * (w*|rounded u t w|) ≤ 2*β := by
  let j := ⌊t*n⌋₊
  have hv' : |(j:ℝ)-0| * (q*(1-q)) ≤ β^2 := by
    rw [sub_zero,abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
      (mul_nonneg hq.1.le (sub_nonneg.mpr hq.2.le))).trans (by rwa [← mul_assoc])
  have he (u : Word n) :
      w*|rounded u t w| ≤ |prefixNoise q (fun _ => 1) j u| + |(count u:ℝ)-n*q| := by
    have h (u : Word n) :
        w*rounded u t w = prefixNoise q (fun _ => 1) j u -
          ((count u:ℝ)-n*q)*(j/n) := by
      rw [prefix_ones u q ht,rank_as_sum u ht,rounded,deviation,mul_div_cancel₀ _ hw.ne']
      rw [prefixSet,initial_card ht]
      change (∑ i ∈ initial n j, indicatorOf u i) - _ = _
      by_cases hn : n = 0
      · have hj : j = 0 := by omega
        simp [j,hn]
      field_simp
      ring
    rw [show w*|rounded u t w| = |w*rounded u t w| by rw [abs_mul,abs_of_pos hw],h]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)/n)]
    apply mul_le_of_le_one_right (abs_nonneg _)
    by_cases hn : n = 0
    · simp [hn]
    exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr ht)
  have hr := prefix_abs hq (a := fun _ => 1) (by simp) ht (Nat.zero_le n) hb
    (by simpa [j] using hv')
  have hz (u : Word n) : prefixNoise q (fun _ => 1) 0 u = 0 := by simp [prefixNoise,initial]
  simp only [hz,sub_zero] at hr
  have h := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (he u) ((masks hq n).nonneg u)
  simp only [mul_add,Finset.sum_add_distrib] at h
  rw [two_mul]
  exact h.trans (add_le_add hr (count_deviation hq n hb hv))

end

run_cmd do
  for result in #[``localMean_nonneg, ``amount_mean, ``rounded_mean] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
