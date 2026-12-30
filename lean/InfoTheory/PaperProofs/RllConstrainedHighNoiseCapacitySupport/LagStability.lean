import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.StableProfile

/-! One-edge control of stationary correlations, with the squared error
retained in the comparison with the triangular profile. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

variable (S : StationaryInput)

theorem stationary_steps (hL : S.Legal) (k : ℕ) :
    |S.r k| ≤ 1 ∧ |S.r (k+1)-S.r k| ≤ 2*S.bias := by
  have hl : -1 ≤ S.r k := by
    rw [← av_lagSpin S (Nat.lt_succ_self k), ← av_const (S.law (k+1)) (-1)]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ ((S.law _).nonneg x)
    unfold lagSpin
    rcases neg_one_pow_eq_or ℝ k with he|he <;>
      cases (bitAt k x ^^ bitAt 0 x) <;> norm_num [he,spin]
  refine ⟨abs_le.mpr ⟨hl,(stationary_lags S hL).2.2 k⟩,?_⟩
  let P := S.law (k+2)
  have bound (i j : ℕ) (hi : i < k+2) (hj : j < k+2)
      (h : ∀ x, 0 < P.pmf x → lagSpin i x - lagSpin j x - spin (bitAt k x) ≤
        spin (bitAt (k+1) x)) : S.r i - S.r j ≤ 2*S.bias := by
    have he : av P (fun x => lagSpin i x - lagSpin j x - spin (bitAt k x)) ≤
        av P (fun x => spin (bitAt (k+1) x)) := by
      refine sum_le_sum fun x _ => ?_
      rcases (P.nonneg x).eq_or_lt with hz|hp
      · rw [← hz,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (h x hp) hp.le
    unfold P at he
    rw [av_sub,av_sub,av_lagSpin S hi,av_lagSpin S hj,av_sign _ (bitAt k),
      av_sign _ (bitAt (k+1)),S.moments.single (k+2) k (by omega),
      S.moments.single (k+2) (k+1) (by omega)] at he
    linarith only [he]
  have he (x : Words (k+2)) (hp : 0 < P.pmf x) :
      lagSpin (k+1) x - lagSpin k x - spin (bitAt k x) ≤ spin (bitAt (k+1) x) := by
    have h := hL _ x hp k (by omega)
    unfold lagSpin
    rw [pow_succ]
    generalize bitAt k x = b at h ⊢
    generalize bitAt (k+1) x = c at h ⊢
    rcases neg_one_pow_eq_or ℝ k with e|e <;>
      cases bitAt 0 x <;> cases b <;> cases c <;> simp at h <;> norm_num [e,spin]
  refine abs_le.mpr ⟨?_,bound (k+1) k (by omega) (by omega) he⟩
  have h : S.r k - S.r (k+1) ≤ 2*S.bias := by
    apply bound k (k+1) (by omega) (by omega)
    intro x hx
    unfold lagSpin
    linarith only [lagSpin_step (bitAt 0 x) (bitAt k x) (bitAt (k+1) x) k
      (hL _ x hx k (by omega))]
  linarith only [h]

def ramp (d : ℝ) (k : ℕ) := max (1-2*d*k) 0

def lagError (k : ℕ) := S.r k - ramp S.bias k

def lagSquares (K : ℕ) := ∑ j ∈ range K, lagError S (j+1)^2

theorem stable_lag_sum (hL : S.Legal) {F : ℝ → ℝ} {J s : ℝ}
    (hF : StableProfile F J) (hs : 0 ≤ s) {K : ℕ} (hk : ⌊2*s⌋₊ ≤ K) :
    profileArea F s S.bias - 1 + lagSquares S K/2 ≤
      ∑ j ∈ range K, F (S.r (j+1)) := by
  obtain ⟨hd,hr,_⟩ := stationary_lags S hL
  have h1 : profileArea F s S.bias - 1 ≤
      ∑ j ∈ range K, F (ramp S.bias (j+1)) := by
    unfold profileArea
    rw [← profile_integral hs hd F hF.zero hF.mono]
    refine (sub_le_sub_left hF.one _).trans ((profile_sum hs hd F hF.zero hF.mono).trans ?_)
    simp only [ramp,Nat.cast_succ]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => hF.nonneg _
  refine (add_le_add h1 le_rfl).trans ?_
  unfold lagSquares lagError
  rw [Finset.sum_div,← sum_add_distrib]
  refine sum_le_sum fun j _ => hF.separation (le_max_right _ _)
    (stationary_steps S hL _).1 ?_
  unfold ramp
  rcases le_total (1-2*S.bias*((j+1:ℕ):ℝ)) 0 with h|h
  · exact Or.inr (max_eq_right h)
  exact Or.inl ((max_eq_left h).trans_le (hr _))

end
run_cmd do
  for result in #[``stationary_steps, ``stable_lag_sum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
