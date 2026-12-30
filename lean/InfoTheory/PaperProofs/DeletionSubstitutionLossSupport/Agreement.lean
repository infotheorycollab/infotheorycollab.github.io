import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Stairs

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory MeasureTheory
variable {n : ℕ} {q R : ℝ} (hq : q ∈ Interior)

noncomputable def expectDiscord (x : Word n) (t : ℝ) :=
  ∑ u, (masks hq n).pmf u * discord q x u t

theorem expect_integrable (x : Word n) : Integrable (expectDiscord hq x) :=
  integrable_finsetSum _ (fun u _ => (discord_integrable q x u).const_mul _)

theorem site_nonneg (x : Word n) (D : ℕ) (i : Fin n) : 0 ≤ sitePart hq x D i := by
  unfold sitePart
  apply Finset.sum_nonneg
  intro u _
  apply mul_nonneg ((masks hq n).nonneg _)
  unfold marked
  split
  · exact local_nonneg _ _ _
  exact le_rfl

theorem rank_nonneg (x : Word n) (D k : ℕ) : 0 ≤ rankPart hq x D k := by
  unfold rankPart
  exact Finset.sum_nonneg fun u _ => mul_nonneg ((masks hq n).nonneg _) (local_nonneg _ _ _)

theorem expect_pointwise (x : Word n) (D : ℕ) (hR : 0 < R) (hv : (n:ℝ)*q*(1-q) ≤ R^2) (t : ℝ) :
    D * expectDiscord hq x t ≤
      stair q (fun i => sitePart hq x D i / q) t +
      stair 1 (fun i : Fin n => rankPart hq x D i.val) t +
      (Set.Ico 0 (n*q)).indicator (fun _ => 2+R) t := by

  by_cases ht : t ∈ Set.Ico 0 (n*q)
  · have he : t ∈ Set.Ico 0 ((n:ℝ)*1) :=
      ⟨ht.1, ht.2.trans_le (mul_le_mul_of_nonneg_left hq.2.le (Nat.cast_nonneg _))⟩
    obtain ⟨i,hi,h1⟩ := stair_value hq.1 (fun i => sitePart hq x D i / q) ht
    obtain ⟨k,hk,h2⟩ := stair_value zero_lt_one (fun i : Fin n => rankPart hq x D i.val) he
    rw [h1,h2,Set.indicator_of_mem ht]
    have hx : input q x t = x i := by unfold input; rw [← hi]; simp [bit]
    simp only [div_one] at hk
    rw [hk]
    simp only [expectDiscord,discord,Set.indicator_of_mem ht,hx]
    exact conflict_bound hq x D i hR hv (by rw [hi]; exact floor_error hq ht.1)
  simp only [expectDiscord,discord,Set.indicator_of_notMem ht,mul_zero,Finset.sum_const_zero,add_zero]
  exact add_nonneg (stair_nonneg (fun i => div_nonneg (site_nonneg hq x D i) hq.1.le) _)
    (stair_nonneg (fun _ => rank_nonneg hq x D _) _)

theorem expect_bound (x : Word n) (D : ℕ) (hR : 0 < R) (hv : (n:ℝ)*q*(1-q) ≤ R^2) :
    D * (∫ t, expectDiscord hq x t) ≤
      2 * (D * (avgVariation hq D x + D)) + n*q*(2+R) := by
  obtain ⟨hi,h1⟩ := stair_integral hq.1 (fun i => sitePart hq x D i / q)
  obtain ⟨hj,h2⟩ := stair_integral zero_lt_one (fun i : Fin n => rankPart hq x D i.val)
  have hk : Integrable ((Set.Ico 0 (n*q)).indicator (fun _ => 2+R)) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
  have he := integral_mono ((expect_integrable hq x).const_mul (D:ℝ))
    ((hi.add hj).add hk) (expect_pointwise hq x D hR hv)
  rw [integral_const_mul,integral_add' (hi.add hj) hk,integral_add' hi hj,h1,h2,
    integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le
      (mul_nonneg (Nat.cast_nonneg _) hq.1.le),sub_zero,smul_eq_mul,one_mul,
      ← Finset.sum_div,mul_div_cancel₀ _ hq.1.ne',Fin.sum_univ_eq_sum_range (rankPart hq x D)] at he
  linarith [sum_site hq x D,sum_ranks hq x D n]

run_cmd do
  for result in #[``expect_integrable, ``site_nonneg, ``rank_nonneg, ``expect_pointwise, ``expect_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
