import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.MixedThresholdReception
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.MarginalRefutation
import Mathlib.Order.Interval.Finset.Fin
import Lean.Util.CollectAxioms

/-! Actual finite reception distributions realizing the shared Appendix A profile. -/

open Finset Set unitInterval

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def mprPerturbedProfile {N : ℕ} (hN : 3 ≤ N) (q ε δ₁ δ₂ δ₃ δ₄ : ℝ)
    (S : Finset (Fin N)) (i : Fin N) : ℝ := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let i₂ : Fin N := ⟨2, by omega⟩
  exact if i ∉ S then 0
    else if i = i₀ then
      let k_hi := (S.filter (fun j => 3 ≤ j.1)).card
      let k_23 := (S.filter (fun j => j = i₁ ∨ j = i₂)).card
      (if k_23 = 0 then 1 else if k_23 = 1 then ε else ε * (1 - δ₃)) * (1 - δ₄) ^ k_hi
    else if i = i₁ ∨ i = i₂ then
      let k_hi := (S.filter (fun j => 3 ≤ j.1)).card
      q * (if i₁ ∈ S ∧ i₂ ∈ S then 1 - δ₁ else 1) *
        (if i₀ ∈ S then 1 - δ₂ else 1) * (1 - δ₄) ^ k_hi
    else q * (1 - δ₄) ^ (S.card - 1)

private theorem mpr_extra_transmitters_card {N : ℕ} (hN : 3 ≤ N) (S : Finset (Fin N)) :
    (S.filter (fun i => 3 ≤ i.val)).card ≤ N - 3 := by
  let i₂ : Fin N := ⟨2, by omega⟩
  have hsub : S.filter (fun i => 3 ≤ i.val) ⊆ Finset.Ioi i₂ := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    apply Finset.mem_Ioi.mpr
    change 2 < i.val
    omega
  have h := Finset.card_le_card hsub
  rwa [Fin.card_Ioi, show i₂.val = 2 from rfl, show N - 1 - 2 = N - 3 by omega] at h

/-- The ordinary users' perturbed reception threshold lies between its
saturated lower comparator and its unthinned value. -/
theorem mpr_perturbed_profile_ordinary_bounds {N : ℕ} (hN : 3 ≤ N)
    (q ε δ₁ δ₂ δ₃ δ₄ : ℝ) (hq : 0 ≤ q)
    (hδ₁ : δ₁ ∈ Icc (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Icc (0 : ℝ) 1) (hδ₄ : δ₄ ∈ Icc (0 : ℝ) 1)
    (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) (hOrd : i.val = 1 ∨ i.val = 2) :
    q * (1 - δ₁) * (1 - δ₂) * (1 - δ₄) ^ (N - 3) ≤ mprPerturbedProfile hN q ε δ₁ δ₂ δ₃ δ₄ S i ∧
      mprPerturbedProfile hN q ε δ₁ δ₂ δ₃ δ₄ S i ≤ q := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let i₂ : Fin N := ⟨2, by omega⟩
  have h0 : i ≠ i₀ := by
    intro h
    have hv : i.val = 0 := congrArg Fin.val h
    omega
  have hOrd' : i = i₁ ∨ i = i₂ := hOrd.imp Fin.ext Fin.ext
  let a₁ : ℝ := if i₁ ∈ S ∧ i₂ ∈ S then 1 - δ₁ else 1
  let a₂ : ℝ := if i₀ ∈ S then 1 - δ₂ else 1
  let t : ℝ := (1 - δ₄) ^ (S.filter (fun j => 3 ≤ j.val)).card
  have ha₁ : 1 - δ₁ ≤ a₁ ∧ a₁ ≤ 1 := by
    dsimp only [a₁]
    split <;> constructor <;> linarith [hδ₁.1]
  have ha₂ : 1 - δ₂ ≤ a₂ ∧ a₂ ≤ 1 := by
    dsimp only [a₂]
    split <;> constructor <;> linarith [hδ₂.1]
  have ht₁ : t ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hδ₄.2) (sub_le_self _ hδ₄.1)
  have ht : (1 - δ₄) ^ (N - 3) ≤ t :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hδ₄.2) (sub_le_self _ hδ₄.1) (mpr_extra_transmitters_card hN S)
  have he : mprPerturbedProfile hN q ε δ₁ δ₂ δ₃ δ₄ S i = q * a₁ * a₂ * t := by
    simp only [mprPerturbedProfile, hi, not_true_eq_false, if_false]
    rw [if_neg h0, if_pos hOrd'] <;> rfl
  rw [he]
  have ha₁₀ := (sub_nonneg.mpr hδ₁.2).trans ha₁.1
  have ha₂₀ := (sub_nonneg.mpr hδ₂.2).trans ha₂.1
  refine ⟨?_, ?_⟩
  · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha₁.1 hq) ha₂.1
      (sub_nonneg.mpr hδ₂.2) (mul_nonneg hq ha₁₀)) ht
      (pow_nonneg (sub_nonneg.mpr hδ₄.2) _) (mul_nonneg (mul_nonneg hq ha₁₀) ha₂₀)
  · exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hq ha₁₀) ha₂₀) ht₁).trans
      ((mul_le_of_le_one_right (mul_nonneg hq ha₁₀) ha₂.2).trans
        (mul_le_of_le_one_right hq ha₁.2))

/-- The first user's threshold is bounded by its unthinned three-user
rule above and its uniformly thinned lower comparator below. -/
theorem mpr_perturbed_profile_first_bounds {N : ℕ} (hN : 3 ≤ N)
    (q ε δ₁ δ₂ δ₃ δ₄ : ℝ) (hε : 0 ≤ ε)
    (hδ₃ : δ₃ ∈ Icc (0 : ℝ) 1) (hδ₄ : δ₄ ∈ Icc (0 : ℝ) 1)
    (S : Finset (Fin N)) (h₀ : (⟨0, by omega⟩ : Fin N) ∈ S) :
    let k := (S.filter (fun j => j.val = 1 ∨ j.val = 2)).card
    let r := mprPerturbedProfile hN q ε δ₁ δ₂ δ₃ δ₄ S (⟨0, by omega⟩ : Fin N)
    (if k = 0 then 1 else ε * (1 - δ₃)) * (1 - δ₄) ^ (N - 3) ≤ r ∧
      r ≤ if k = 0 then 1 else ε := by
  intro k r
  let c : ℝ := if k = 0 then 1 else if k = 1 then ε else ε * (1 - δ₃)
  let t : ℝ := (1 - δ₄) ^ (S.filter (fun j => 3 ≤ j.val)).card
  have hk : (S.filter (fun j => j = (⟨1, by omega⟩ : Fin N) ∨ j = ⟨2, by omega⟩)).card = k := by
    congr 1
  have hr : r = c * t := by
    simp only [r, mprPerturbedProfile, h₀, not_true_eq_false, ite_false, ite_true, hk, c, t]
  have hc₀ : 0 ≤ c := by
    dsimp only [c]
    split <;> try exact zero_le_one
    split
    · exact hε
    · exact mul_nonneg hε (sub_nonneg.mpr hδ₃.2)
  have hc : (if k = 0 then 1 else ε * (1 - δ₃)) ≤ c ∧ c ≤ if k = 0 then 1 else ε := by
    have h := mul_le_of_le_one_right hε (sub_le_self 1 hδ₃.1)
    by_cases h0 : k = 0
    · simp [c, h0]
    · by_cases h1 : k = 1
      · simp [c, h0, h1, h]
      · simp [c, h0, h1, h]
  have ht₁ : t ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hδ₄.2) (sub_le_self _ hδ₄.1)
  have ht : (1 - δ₄) ^ (N - 3) ≤ t :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hδ₄.2) (sub_le_self _ hδ₄.1) (mpr_extra_transmitters_card hN S)
  rw [hr]
  exact ⟨mul_le_mul hc.1 ht (pow_nonneg (sub_nonneg.mpr hδ₄.2) _) hc₀,
    (mul_le_of_le_one_right hc₀ ht₁).trans hc.2⟩

/-- Each additional user has the constant lower service used in the
Appendix A comparison. -/
theorem mpr_perturbed_profile_extra_lower {N : ℕ} (hN : 3 ≤ N)
    (q ε δ₁ δ₂ δ₃ δ₄ : ℝ) (hq : 0 ≤ q) (hδ₄ : δ₄ ∈ Icc (0 : ℝ) 1)
    (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) (hHigh : 3 ≤ i.val) :
    q * (1 - δ₄) ^ (N - 1) ≤ mprPerturbedProfile hN q ε δ₁ δ₂ δ₃ δ₄ S i := by
  have h0 : i ≠ (⟨0, by omega⟩ : Fin N) := by
    intro h
    have hval : i.val = 0 := congrArg Fin.val h
    omega
  have h1 : i ≠ (⟨1, by omega⟩ : Fin N) := by
    intro h
    have hval : i.val = 1 := congrArg Fin.val h
    omega
  have h2 : i ≠ (⟨2, by omega⟩ : Fin N) := by
    intro h
    have hval : i.val = 2 := congrArg Fin.val h
    omega
  have hCard : S.card ≤ N := by simpa using Finset.card_le_univ S
  simp only [mprPerturbedProfile, hi, not_true_eq_false, if_false, h0, h1, h2, or_self]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr hδ₄.2) (sub_le_self _ hδ₄.1)
    (Nat.sub_le_sub_right hCard 1)) hq

/-- The published common profile is realized by two actual channel laws,
one independent and the other mixing common and independent marks for
users 2 and 3. All outcomes on transmitting sets of size at least two
have positive probability. -/
theorem mpr_perturbed_channels_realize_profile {N : ℕ} (hN : 3 ≤ N)
    (q ε δ₁ δ₂ δ₃ δ₄ : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    (hδ₃ : δ₃ ∈ Ioo (0 : ℝ) 1) (hδ₄ : δ₄ ∈ Ioo (0 : ℝ) 1)
    (γ : I) (hγ : 0 < (γ : ℝ)) :
    let r := mprPerturbedProfile hN q ε δ₁ δ₂ δ₃ δ₄
    ∃ p : Finset (Fin N) → Fin N → I,
    ∃ hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i,
      let A := mprMixedThresholdChannel p hp (⟨1, by omega⟩ : Fin N) (⟨2, by omega⟩ : Fin N) γ
      let J := mprIndependentThresholdChannel p hp
      (∀ S i, (p S i : ℝ) = r S i) ∧
      A.FullStochDom ∧ J.FullStochDom ∧
      (∀ S i, A.marginal S i = r S i ∧ J.marginal S i = r S i) ∧
      (∀ S i, i ∈ S → 0 < r S i ∧ r S i ≤ 1) ∧
      (∀ ⦃S T⦄, S ⊂ T → ∀ i ∈ S, r T i < r S i) ∧
      (∀ S R, 2 ≤ S.card → R ⊆ S → 0 < A.q S R ∧ 0 < J.q S R) := by
  intro r
  let i₁ : Fin N := ⟨1, by omega⟩
  let i₂ : Fin N := ⟨2, by omega⟩
  obtain ⟨hbounds, hstrict⟩ := theorem1_part2_N_user_marginals_strict_mono hN q ε δ₁ δ₂ δ₃ δ₄
    hq₀ hq₁ hε₀ hε₁ hδ₁ hδ₂ hδ₃ hδ₄
  change (∀ S i, i ∈ S → 0 < r S i ∧ r S i ≤ 1) at hbounds
  change (∀ ⦃S T⦄, S ⊂ T → ∀ i ∈ S, r T i < r S i) at hstrict
  have hz (S : Finset (Fin N)) (i : Fin N) (hi : i ∉ S) : r S i = 0 := by
    simp [r, mprPerturbedProfile, hi]
  have hr (S : Finset (Fin N)) (i : Fin N) : r S i ∈ Icc (0 : ℝ) 1 := by
    by_cases hi : i ∈ S
    · exact ⟨(hbounds S i hi).1.le, (hbounds S i hi).2⟩
    · rw [hz S i hi]
      exact ⟨le_rfl, zero_le_one⟩
  let p := fun S i => (⟨r S i, hr S i⟩ : I)
  have hp (S T : Finset (Fin N)) (hST : S ⊆ T) (i : Fin N) (hi : i ∈ S) : p T i ≤ p S i := by
    by_cases h : S = T
    · rw [h]
    · exact (hstrict (Finset.ssubset_iff_subset_ne.mpr ⟨hST, h⟩) i hi).le
  let A := mprMixedThresholdChannel p hp i₁ i₂ γ
  let J := mprIndependentThresholdChannel p hp
  have hproof := mpr_mixed_threshold_same_marginals p hp i₁ i₂ γ
  refine ⟨p, hp, fun _ _ => rfl, hproof.2.1, hproof.1, ?_, hbounds, hstrict, ?_⟩
  · intro S i
    by_cases hi : i ∈ S
    · have hJ : J.marginal S i = r S i :=
        mpr_independent_threshold_marginal p hp S i hi
      exact ⟨(hproof.2.2 S i).symm.trans hJ, hJ⟩
    · exact ⟨(A.marginal_eq_zero_of_not_mem hi).trans (hz S i hi).symm,
        (J.marginal_eq_zero_of_not_mem hi).trans (hz S i hi).symm⟩
  · intro S R hS hRS
    have hint (k : Fin N) (hk : k ∈ S) : 0 < (p S k : ℝ) ∧ (p S k : ℝ) < 1 := by
      refine ⟨(hbounds S k hk).1, ?_⟩
      have hsub : ({k} : Finset _) ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨singleton_subset_iff.mpr hk, ?_⟩
        intro h
        have hc := congrArg Finset.card h
        simp at hc
        omega
      exact (hstrict hsub k (by simp)).trans_le (hbounds {k} k (by simp)).2
    exact ⟨mpr_mixed_threshold_joint_positive p hp i₁ i₂ γ hγ S R hRS hint,
      mpr_independent_threshold_joint_positive p hp i₁ i₂ S R hRS hint⟩

/-- Uniform thinning of the first user's threshold. -/
def mprScaleFirstThreshold {N : ℕ} (β : I) (p : Finset (Fin N) → Fin N → I)
    (S : Finset (Fin N)) (i : Fin N) : I := if i.val = 0 then β * p S i else p S i

theorem mpr_scale_first_threshold_monotone {N : ℕ} (β : I) (p : Finset (Fin N) → Fin N → I)
    (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i) :
    ∀ S T, S ⊆ T → ∀ i ∈ S, mprScaleFirstThreshold β p T i ≤ mprScaleFirstThreshold β p S i := by
  intro S T hST i hi
  by_cases hzero : i.val = 0
  · have h := mul_le_mul_of_nonneg_left (show (p T i : ℝ) ≤ (p S i : ℝ) from hp S T hST i hi) β.2.1
    exact Subtype.coe_le_coe.mp (by simpa [mprScaleFirstThreshold, hzero] using h)
  · simpa [mprScaleFirstThreshold, hzero] using hp S T hST i hi

/-- The additional uniform thinning makes every feasible reception outcome
positive, including the first user's singleton transmitting set. -/
theorem mpr_scaled_first_threshold_joint_positive {N : ℕ} (β γ : I)
    (hβ₀ : 0 < (β : ℝ)) (hβ₁ : (β : ℝ) < 1) (hγ : 0 < (γ : ℝ))
    (p : Finset (Fin N) → Fin N → I) (hp : ∀ S T, S ⊆ T → ∀ i ∈ S, p T i ≤ p S i)
    (hPos : ∀ S i, i ∈ S → 0 < (p S i : ℝ))
    (hOrd : ∀ S i, i ∈ S → i.val ≠ 0 → (p S i : ℝ) < 1) (i j : Fin N) :
    let pβ := mprScaleFirstThreshold β p
    let hpβ := mpr_scale_first_threshold_monotone β p hp
    ∀ S R, R ⊆ S → 0 < (mprMixedThresholdChannel pβ hpβ i j γ).q S R ∧
      0 < (mprIndependentThresholdChannel pβ hpβ).q S R := by
  intro pβ hpβ S R hRS
  have hS (k : Fin N) (hk : k ∈ S) : 0 < (pβ S k : ℝ) ∧ (pβ S k : ℝ) < 1 := by
    by_cases h : k.val = 0
    · exact ⟨by simpa [pβ, mprScaleFirstThreshold, h] using mul_pos hβ₀ (hPos S k hk),
        by simpa [pβ, mprScaleFirstThreshold, h] using
          (mul_le_of_le_one_right hβ₀.le (p S k).2.2).trans_lt hβ₁⟩
    · simpa [pβ, mprScaleFirstThreshold, h] using ⟨hPos S k hk, hOrd S k hk h⟩
  exact ⟨mpr_mixed_threshold_joint_positive pβ hpβ i j γ hγ S R hRS hS,
    mpr_independent_threshold_joint_positive pβ hpβ i j S R hRS hS⟩

open Lean Elab Command in
run_cmd do
  for n in [``mpr_perturbed_profile_ordinary_bounds, ``mpr_perturbed_profile_first_bounds,
      ``mpr_perturbed_profile_extra_lower,
      ``mpr_perturbed_channels_realize_profile, ``mpr_scale_first_threshold_monotone,
      ``mpr_scaled_first_threshold_joint_positive] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
