import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.DualSpectrum
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.SpectrumProfile
import Mathlib.Topology.Order.Compact

/-! The uniform spectrum and list bounds with a common vanishing error. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Topology Classical
open CssStabilizerGvBarriers

theorem lowerSpectrumSlope_nonneg {R : ℝ} (hR : R ∈ Ioo 0 1) :
    0 ≤ lowerSpectrumSlope R := by
  have hc := criticalTilt_range hR
  exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos hc.1.le hc.2.le) (Real.log_nonneg (by norm_num)))

theorem spectrumProfile_nonneg {R x : ℝ} (hR : R ∈ Ioo 0 1) (hx : x ∈ Icc 0 1) :
    0 ≤ spectrumProfile R x := by
  have ha := contactWeight_range hR
  have hb := lowerSpectrumSlope_nonneg hR
  rcases le_or_gt x (contactWeight R) with hl | hl
  · rw [spectrumProfile_eq_left hR hl]
    exact mul_nonneg hb hx.1
  rcases le_or_gt (1-contactWeight R) x with hr | hr
  · rw [spectrumProfile_eq_right hR hr]
    exact mul_nonneg hb (sub_nonneg.2 hx.2)
  rw [spectrumProfile_eq_mid ⟨hl.le, hr.le⟩]
  have hmono (y : ℝ) (hy : y ∈ Icc (contactWeight R) (1/2)) :
      Real.binEntropy (contactWeight R) ≤ Real.binEntropy y := by
    apply Real.binEntropy_strictMonoOn.monotoneOn
    · exact ⟨ha.1.le,by linarith [ha.2]⟩
    · exact ⟨ha.1.le.trans hy.1, by linarith [hy.2]⟩
    · exact hy.1
  have hentropy : Real.binEntropy (contactWeight R) ≤ Real.binEntropy x := by
    rcases le_or_gt x (1/2) with hm | hm
    · exact hmono x ⟨hl.le,hm⟩
    · rw [← Real.binEntropy_one_sub x]
      exact hmono (1-x) ⟨by linarith [hr.le], by linarith⟩
  have hlog : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have he := div_le_div_of_nonneg_right hentropy hlog
  have hnon := mul_nonneg ha.1.le hb
  linarith [contact_entropy_identity hR]

theorem subspace_card_le_length {n : ℕ} (C : BitSubspace n) :
    (Fintype.card C : ℝ) ≤ (2:ℝ)^(n:ℝ) := by
  have h := Fintype.card_le_of_injective (fun c : C => c.val) Subtype.val_injective
  have hv : Fintype.card (BitVector n) = 2^n := by
    simp [BitVector, Fintype.card_fun, ZMod.card]
  rw [hv] at h
  rw [Real.rpow_natCast]
  exact_mod_cast h

private theorem weightCount_le_length {n : ℕ} (C : BitSubspace n) (j : ℕ) :
    (weightCount C j : ℝ) ≤ (2:ℝ)^(n:ℝ) := by
  refine le_trans ?_ (subspace_card_le_length C)
  exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset C)
    (fun c => bitWeight c.val = j))

private theorem maximalListCount_le_length {n : ℕ} (C : BitSubspace n) (j : ℕ) :
    (maximalListCount C j : ℝ) ≤ (2:ℝ)^(n:ℝ) := by
  have h : maximalListCount C j ≤ Fintype.card C := by
    unfold maximalListCount
    refine Finset.sup'_le _ _ (fun y _ => ?_)
    unfold listCount
    simpa only [Finset.card_univ] using
      Finset.card_filter_le (Finset.univ : Finset C) (fun c => bitWeight (c.val+y) ≤ j)
  exact (show (maximalListCount C j:ℝ) ≤ (Fintype.card C:ℝ) by exact_mod_cast h).trans
    (subspace_card_le_length C)

private theorem exists_vanishing_error {A : ℕ → Set ℝ}
    (hA : ∀ m, IsClosed (A m)) (hn : ∀ m, (1:ℝ) ∈ A m)
    (hb : ∀ m, A m ⊆ Icc 0 1)
    (hev : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ᶠ m in atTop, ε ∈ A m) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m, ε m ∈ A m := by
  let ε (m : ℕ) := sInf (A m)
  have hb' (m : ℕ) : BddBelow (A m) := ⟨0,fun _ hx => (hb m hx).1⟩
  have hc (m : ℕ) : IsCompact (A m) := isCompact_Icc.of_isClosed_subset (hA m) (hb m)
  have he (m : ℕ) : ε m ∈ A m := (hc m).sInf_mem ⟨1,hn m⟩
  refine ⟨ε,Metric.tendsto_nhds.2 ?_,he⟩
  intro δ hδ
  let ρ := min (δ/2) 1
  have hr : ρ ∈ Ioc (0:ℝ) 1 := ⟨lt_min (half_pos hδ) zero_lt_one, min_le_right _ _⟩
  filter_upwards [hev ρ hr] with m hm
  have hle : ε m ≤ ρ := csInf_le (hb' m) hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb m (he m)).1]
  exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))

theorem doubly_transitive_uniform_spectrum
    (hQ2 : Q2ErasureBound)
    (hPublished : PublishedErasureDecay)
    {N : ℕ → ℕ} {C : ∀ m, BitSubspace (N m)} {R : ℝ}
    (hR : R ∈ Ioo 0 1) (hN : Tendsto N atTop atTop)
    (hRate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R))
    (hDT : ∀ m, DoublyTransitive (C m)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m,
      (∀ j ≤ N m, (weightCount (C m) j : ℝ) ≤
        (2:ℝ)^((N m : ℝ) * (spectrumProfile R ((j:ℝ) / N m) + ε m))) ∧
      (∀ x ∈ Icc (0:ℝ) (1/2), (maximalListCount (C m) ⌊x * N m⌋₊ : ℝ) ≤
        (2:ℝ)^((N m : ℝ) * (spectrumProfile R x + ε m))) := by
  obtain ⟨hsmall,hwide⟩ := doubly_transitive_partition_bounds hQ2 hPublished
    hR hN hRate hDT
  let A (m : ℕ) := Icc (0:ℝ) 1 ∩
    (⋂ j : {j : ℕ // j ≤ N m}, {e : ℝ | (weightCount (C m) j : ℝ) ≤
      (2:ℝ)^((N m : ℝ) * (spectrumProfile R ((j.val:ℝ) / N m) + e))}) ∩
    (⋂ x : Icc (0:ℝ) (1/2), {e : ℝ | (maximalListCount (C m) ⌊x.val * N m⌋₊ : ℝ) ≤
      (2:ℝ)^((N m : ℝ) * (spectrumProfile R x.val + e))})
  have hA (m : ℕ) : IsClosed (A m) := by
    refine (isClosed_Icc.inter (isClosed_iInter fun j => ?_)).inter (isClosed_iInter fun x => ?_)
    all_goals apply isClosed_le continuous_const
    all_goals refine (Real.continuous_const_rpow (a := 2) (by norm_num)).comp ?_
    all_goals exact continuous_const.mul (continuous_const.add continuous_id)
  have hn (m : ℕ) : (1:ℝ) ∈ A m := by
    refine ⟨⟨⟨zero_le_one,le_rfl⟩,mem_iInter.2 fun j => ?_⟩, mem_iInter.2 fun x => ?_⟩
    · have hj : (j.val:ℝ)/N m ∈ Icc (0:ℝ) 1 := by
        by_cases hn' : N m = 0
        · simp [hn',zero_le_one]
        · have hpos : 0 < (N m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn'
          exact ⟨by positivity, (div_le_one hpos).2 (by exact_mod_cast j.property)⟩
      refine (weightCount_le_length (C m) j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have h := spectrumProfile_nonneg hR hj
      nlinarith [mul_nonneg (Nat.cast_nonneg (N m) : (0:ℝ) ≤ N m) h]
    · have hx := x.property
      refine (maximalListCount_le_length (C m) _).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have h := spectrumProfile_nonneg hR ⟨hx.1,hx.2.trans (by norm_num)⟩
      nlinarith [mul_nonneg (Nat.cast_nonneg (N m) : (0:ℝ) ≤ N m) h]
  have hev (ε : ℝ) (hε : ε ∈ Ioc (0:ℝ) 1) : ∀ᶠ m in atTop, ε ∈ A m := by
    have hWapprox (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) (ρ : ℝ) (hρ : 0 < ρ) :
        ∃ z ∈ Ioc (0:ℝ) ((criticalTilt R)⁻¹),
          tiltAffine (limitingFreeEnergy R z) z x < spectrumProfile R x + ρ := by
      have hz := profileTilt_bounds hR x
      exact ⟨profileTilt R x, ⟨(criticalTilt_range hR).1.trans_le hz.1,hz.2⟩,
        (profileTilt_attains hR x).trans_lt (lt_add_of_pos_right _ hρ)⟩
    have hLapprox (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) (ρ : ℝ) (hρ : 0 < ρ) :
        ∃ z ∈ Ioc (0:ℝ) 1, tiltAffine (limitingFreeEnergy R z) z x < spectrumProfile R x + ρ := by
      have hz := profileTilt_bounds hR x
      exact ⟨profileTilt R x, ⟨(criticalTilt_range hR).1.trans_le hz.1,profileTilt_le_one hR hx.2⟩,
        (profileTilt_attains hR x).trans_lt (lt_add_of_pos_right _ hρ)⟩
    have hW := uniform_weight_upper_bound hN (S := Ioc (0:ℝ) ((criticalTilt R)⁻¹)) (fun _ hz => hz.1)
      (spectrumProfile_continuous R) hwide hWapprox hε.1
    have hL := uniform_list_upper_bound hN (S := Ioc (0:ℝ) 1) Set.Subset.rfl
      (spectrumProfile_continuous R)
      (fun z hz ρ hρ => (hsmall z hz).eventually (eventually_lt_nhds (lt_add_of_pos_right _ hρ)))
      hLapprox hε.1
    filter_upwards [hW,hL] with m hw hl
    exact ⟨⟨⟨hε.1.le,hε.2⟩,mem_iInter.2 fun j => hw j j.property⟩,
      mem_iInter.2 fun x => hl x x.property⟩
  obtain ⟨ε,hε,hbounds⟩ := exists_vanishing_error hA hn (fun m _ h => h.1.1) hev
  refine ⟨ε,hε,fun m => ⟨?_,?_⟩⟩
  · intro j hj
    exact mem_iInter.1 (hbounds m).1.2 ⟨j,hj⟩
  · intro x hx
    exact mem_iInter.1 (hbounds m).2 ⟨x,hx⟩

open Lean in
run_cmd do
  for name in #[``lowerSpectrumSlope_nonneg, ``spectrumProfile_nonneg,
      ``subspace_card_le_length, ``doubly_transitive_uniform_spectrum] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
