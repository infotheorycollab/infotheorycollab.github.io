import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPathRewards
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RewardGammaIntegral

/-! The Fourier transform of the canonical DST derivative reward at a
lattice harmonic has the ordered inverse-product terminal weights. -/

noncomputable section

open MeasureTheory
open scoped Matrix

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private instance countable_dstFiniteWordLevels (s : ℕ) : Countable (DSTFiniteWordLevels s) := by
  let f (p : Σ n : ℕ, Fin n → List (Fin s)) : DSTFiniteWordLevels s :=
    (dstLevelPrefixEquiv s p.1 p.2).val
  apply Function.Surjective.countable (f := f)
  intro w
  let n := dstWordLevelCutoff w
  let q : {p : DSTFiniteWordLevels s // p.support ⊆ Finset.range n} :=
    ⟨w, dstWordLevel_support_subset_cutoff w⟩
  exact ⟨⟨n, (dstLevelPrefixEquiv s n).symm q⟩,
    congrArg Subtype.val ((dstLevelPrefixEquiv s n).apply_symm_apply q)⟩

private theorem dstFoldLast_eq_getLastD {α : Type*} (i : α) (path : List α) :
    path.foldl (fun _ j => j) i = path.getLastD i := by
  induction path generalizing i with
  | nil => rfl
  | cons j tail ih => simpa only [List.foldl_cons, List.getLastD_cons] using ih j

private theorem fourier_coe_eq_frequency (d : ℝ) (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle d) = Complex.exp
      (Complex.I * ((2 * Real.pi * (k : ℝ) / d : ℝ) : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem dstPathAtomWeight_fourier_phase {s : ℕ} (M : PosMarkov s) (V : Fin s → ℝ)
    (i : Fin s) {d : ℝ} (hd : M.IsLattice d) (k : ℤ) (p : DSTPathAtom s) :
    (dstPathAtomWeight M V i p : ℂ) * fourier k (Real.log (dstPathAtomRate M i p) : AddCircle d) =
      (dstPathAtomWeight M V i p : ℂ) * fourier k ((M.potential i - M.potential p.1 : ℝ) : AddCircle d) := by
  let levels := dstConsecutiveLevels 0 0 (dstWordLevelCutoff p.2)
  let words := dstLevelWordsOfFeed p.2 levels 0
  let path := (dstLabelledFeedPath p.2 levels 0).map Prod.snd
  by_cases hEnd : dstLevelWordsEnd i words = p.1
  · have hPathEnd : path.foldl (fun _ j => j) i = p.1 := by
      rw [dstFoldLast_eq_getLastD]
      exact (dstLabelledFeedPath_end p.2 levels 0 i).trans hEnd
    have hr : dstPathAtomRate M i p = transitionPathProduct M i path := rfl
    rw [hr, transitionPathProduct_log_mod_period M hd, hPathEnd]
  · have hW : dstPathAtomWeight M V i p = 0 := by
      change (if dstLevelWordsEnd i words = p.1 then dstLevelWordsWeight M i words else 0) * V p.1 = 0
      rw [ite_eq_right hEnd, zero_mul]
    simp only [hW, Complex.ofReal_zero, zero_mul]

/-- The Fourier transform at a lattice harmonic keeps the state phase
of each path only through its terminal state. -/
theorem integral_fourier_dstDerivativeReward {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) Set.univ)
    (hrec : ∀ i z, deriv (F i) z + F i z = a i + b i * z + ∑ j, F j (M.P i j * z))
    (i : Fin s) {d : ℝ} (hd : M.IsLattice d) (k : ℤ) :
    let V := M.prodUInv *ᵥ fun j => iteratedDeriv 2 (F j) 0
    let u : ℝ := 2 * Real.pi * (k : ℝ) / d
    (∫ x : ℝ, fourier (-k) (x : AddCircle d) * (dstDerivativeReward F i x : ℂ)) =
      Complex.Gamma (1 - Complex.I * (u : ℂ)) *
        ∑ j, ((M.prodU i j * V j : ℝ) : ℂ) * fourier k ((M.potential i - M.potential j : ℝ) : AddCircle d) := by
  intro V u
  let W := dstPathAtomWeight M V i
  let r := dstPathAtomRate M i
  let phase := fun j : Fin s => fourier k ((M.potential i - M.potential j : ℝ) : AddCircle d)
  have hW : Summable fun p : DSTPathAtom s => |W p| := by
    simpa only [W, Real.rpow_zero, mul_one] using summable_dstPathAtomWeight_shift M V i (a := 0) (by norm_num)
  have hr (p : DSTPathAtom s) : 0 < r p := (dstPathRate_pos_le_one M i p.2).1
  have hCoeff (p : DSTPathAtom s) : (W p : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (Real.log (r p) : ℂ)) =
      (W p : ℂ) * phase p.1 := by
    rw [← fourier_coe_eq_frequency]
    exact dstPathAtomWeight_fourier_phase M V i hd k p
  have hSummable : Summable fun p : DSTPathAtom s => (W p : ℂ) * phase p.1 := by
    apply Summable.of_norm
    refine hW.congr fun p => ?_
    dsimp only [phase]
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hValue (j : Fin s) : HasSum (fun p => W (j, p)) (M.prodU i j * V j) := by
    simpa only [W, dstPathAtomWeight, Nat.cast_zero, PosMarkov.prodUInvPartial, Matrix.one_mul] using
      (dstPathWeight_hasSum_natShift M 0 i j).mul_right (V j)
  calc
    _ = ∫ x : ℝ, ∑' p : DSTPathAtom s, (W p : ℂ) * tiltedRewardAtom u (r p) x := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [dstDerivativeReward_eq_path_series M F a b hF hrec, Complex.ofReal_tsum, ← tsum_mul_left]
      apply tsum_congr
      intro p
      have hFour : fourier (-k) (x : AddCircle d) = Complex.exp (-(Complex.I * (u : ℂ)) * (x : ℂ)) := by
        rw [fourier_coe_eq_frequency]
        congr 1
        simp only [u, Int.cast_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg]
        ring
      rw [hFour, tiltedRewardAtom, Complex.ofReal_mul]
      ring
    _ = _ := by
      have hAbs : Summable (fun p : DSTPathAtom s => ‖(W p : ℂ)‖) := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hW
      rw [integral_tsum_tiltedRewardAtom u r hr (fun p => (W p : ℂ)) hAbs]
      simp_rw [hCoeff]
      rw [hSummable.tsum_prod, tsum_fintype]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change (∑' p : DSTFiniteWordLevels s, (W (j, p) : ℂ) * phase j) =
        ((M.prodU i j * V j : ℝ) : ℂ) * phase j
      rw [tsum_mul_right, ← Complex.ofReal_tsum, (hValue j).tsum_eq]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
