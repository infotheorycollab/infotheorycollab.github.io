import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelPurePrefix
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelExponent
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelSufficientDepth

/-! Finite MDS occupancy estimates after an endpoint warmup. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def mdsDigitVariance (l : ℕ) : ℝ :=
  (∑ i : Fin l, (Real.logb (l : ℝ) ((i.val : ℝ) + 1) - mdsKernelExponent l) ^ 2) / l

noncomputable def mdsReflectedDigitVariance (l : ℕ) : ℝ :=
  (∑ i : Fin l, (Real.logb (l : ℝ) ((l - i.val : ℕ) : ℝ) - mdsKernelExponent l) ^ 2) / l

private def reverseKernelDigits (l n : ℕ) : KernelWord l n ≃ KernelWord l n where
  toFun w i := (w i).rev
  invFun w i := (w i).rev
  left_inv w := funext fun i => Fin.rev_rev (w i)
  right_inv w := funext fun i => Fin.rev_rev (w i)

theorem mdsGoodProduct_rev_digits {l n : ℕ} (w : KernelWord l n) :
    mdsGoodProduct (fun j => (w j).rev) = mdsBadProduct w := by
  simp only [mdsGoodProduct, mdsBadProduct, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fin.val_rev]
  have := (w j).isLt
  omega

/-- The suffix loses at most the sum of a Markov loss bound and the finite
    variance tail for the favorable partial-distance product. -/
theorem mdsKernel_growth_mass {l n : ℕ} (hl : 2 ≤ l) {η d : ℝ} (hη : 0 < η) (hd : 0 < d) :
    1 - η - n * mdsDigitVariance l / d ^ 2 ≤ kernelWordFraction (fun w : KernelWord l n =>
      normalizedPathLoss mdsBranchWeight (List.ofFn w) ≤ (2 * (l : ℝ)) / η ∧
      n * mdsKernelExponent l - d ≤ Real.logb (l : ℝ) (mdsGoodProduct w : ℝ)) := by
  let p (w : KernelWord l n) := (2 * (l : ℝ)) / η ≤ normalizedPathLoss mdsBranchWeight (List.ofFn w)
  let q (w : KernelWord l n) := d ≤ |Real.logb (l : ℝ) (mdsGoodProduct w : ℝ) - n * mdsKernelExponent l|
  have h := (kernelWordFraction_union_le p q).trans
    (add_le_add (mdsNormalizedLoss_small_fraction (n := n) hl hη) (mdsGoodProduct_log_deviation (n := n) hl hd))
  change kernelWordFraction (fun w => p w ∨ q w) ≤ η + n * mdsDigitVariance l / d ^ 2 at h
  have hLower : 1 - η - n * mdsDigitVariance l / d ^ 2 ≤ kernelWordFraction (fun w => ¬(p w ∨ q w)) := by
    rw [kernelWordFraction_complement (show 0 < l by omega)]
    linarith only [h]
  refine hLower.trans (kernelWordFraction_mono fun w hw => ?_)
  have hLoss : normalizedPathLoss mdsBranchWeight (List.ofFn w) < (2 * (l : ℝ)) / η :=
    not_le.mp fun h => hw (Or.inl h)
  have hLog := (abs_lt.mp (not_le.mp (show ¬q w from fun h => hw (Or.inr h)))).1
  exact ⟨hLoss.le, by linarith only [hLog]⟩

private theorem mdsKernel_growth_mass_reflected {l n : ℕ} (hl : 2 ≤ l) {η d : ℝ} (hη : 0 < η) (hd : 0 < d) :
    1 - η - n * mdsDigitVariance l / d ^ 2 ≤ kernelWordFraction (fun w : KernelWord l n =>
      normalizedPathLoss mdsBranchWeight (List.ofFn (fun j => (w j).rev)) ≤ (2 * (l : ℝ)) / η ∧
      n * mdsKernelExponent l - d ≤ Real.logb (l : ℝ) (mdsBadProduct w : ℝ)) := by
  simp_rw [← mdsGoodProduct_rev_digits]
  exact (mdsKernel_growth_mass (n := n) hl hη hd).trans_eq
    (kernelWordFraction_equiv (reverseKernelDigits l n) _).symm

private theorem mdsMixedPrefix_logb_target {l n : ℕ} (hl : 2 ≤ l) {d : ℝ} {a : ℕ}
    (h : n * mdsKernelExponent l - d ≤ Real.logb (l : ℝ) (a : ℝ)) (ha : 0 < a) :
    (l : ℝ) ^ (n * mdsKernelExponent l - d) ≤ (a : ℝ) := by
  have hL : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  calc
    _ ≤ (l : ℝ) ^ Real.logb (l : ℝ) (a : ℝ) := Real.rpow_le_rpow_of_exponent_le hL.le h
    _ = _ := Real.rpow_logb (zero_lt_one.trans hL) (ne_of_gt hL) (Nat.cast_pos.mpr ha)

def mdsThresholdSet {l m : ℕ} (z f : ℝ) (w : KernelWord l m) : Prop :=
  mdsErasurePath z w < Real.exp (-f * Real.log 2)

/-- The favorable endpoint mass and joint growth estimate yield genuinely
    pure prefixes at a specified remaining length. -/
theorem mdsKernel_pure_mass {l s n t : ℕ} (hl : 2 ≤ l) (z : MdsInterior) {f η d : ℝ}
    (hf : 1 ≤ f) (hη : 0 < η) (hd : 0 < d) :
    let q := 1 - η - n * mdsDigitVariance l / d ^ 2
    let D := (2 * (l : ℝ)) / η
    let p := mdsThresholdSet (l := l) (m := s + n + t) z.val f
    ((t : ℝ) + f < 2 * (l : ℝ) ^ (n * mdsKernelExponent l - d) →
      q * kernelWordFraction (fun w : KernelWord l s => D + 2 ≤ mdsEndpointLogDepth l (mdsInteriorPath z w)) ≤
        kernelPureFraction p (Nat.le_add_right (s + n) t)) ∧
    ((t : ℝ) + 1 < 2 * (l : ℝ) ^ (n * mdsKernelExponent l - d) →
      q * kernelWordFraction (fun w : KernelWord l s => D + 2 ≤ mdsEndpointLogDepth l (mdsInteriorReflect (mdsInteriorPath z w))) ≤
        kernelPureFraction (fun w => ¬p w) (Nat.le_add_right (s + n) t)) := by
  dsimp only
  let p : KernelWord l (s + n + t) → Prop := mdsThresholdSet z.val f
  let depth : s + n ≤ s + n + t := Nat.le_add_right (s + n) t
  constructor
  · intro hGoodTarget
    unfold kernelPureFraction
    refine kernelWordFraction_after_warmup (s := s) (t := n) _ (kernelPurePrefix p depth) _ ?_
    intro w hw
    refine (mdsKernel_growth_mass (n := n) hl hη hd).trans
      (kernelWordFraction_mono (q := fun v => kernelPurePrefix p depth (kernelJoinWords l s n (w, v)))
        fun v hv => ?_)
    refine (kernelPurePrefix_iff_suffix (s := s + n) (t := t) p (kernelJoinWords l s n (w, v))).mpr ?_
    intro u
    have ha : 0 < mdsGoodProduct v := by
      simp only [mdsGoodProduct, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
      exact Finset.prod_pos fun _ _ => Nat.succ_pos _
    have hTarget := hGoodTarget.trans_le (mul_le_mul_of_nonneg_left (mdsMixedPrefix_logb_target hl hv.2 ha) (by norm_num))
    have h := mdsInteriorPath_all_good_of_growth hl (mdsInteriorPath z w)
      ((by norm_num : (0 : ℝ) ≤ 1).trans hf) hw v hv.1 hTarget u
    change mdsErasurePath z.val (kernelJoinWords l (s + n) t (kernelJoinWords l s n (w, v), u)) < _
    rw [mdsErasurePath_join, mdsErasurePath_join, ← mdsInteriorPath_val z w]
    rwa [mdsErasurePath_join] at h
  · intro hBadTarget
    unfold kernelPureFraction
    refine kernelWordFraction_after_warmup (s := s) (t := n) _
      (kernelPurePrefix (fun w => ¬p w) depth) _ ?_
    intro w hw
    refine (mdsKernel_growth_mass_reflected (n := n) hl hη hd).trans
      (kernelWordFraction_mono (q := fun v => kernelPurePrefix (fun w => ¬p w) depth (kernelJoinWords l s n (w, v)))
        fun v hv => ?_)
    refine (kernelPurePrefix_iff_suffix (s := s + n) (t := t) (fun w => ¬p w)
      (kernelJoinWords l s n (w, v))).mpr ?_
    intro u
    have ha : 0 < mdsBadProduct v := by
      simp only [mdsBadProduct, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
      exact Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (v i).isLt
    have hTarget := hBadTarget.trans_le (mul_le_mul_of_nonneg_left (mdsMixedPrefix_logb_target hl hv.2 ha) (by norm_num))
    have h := mdsInteriorPath_all_bad_of_growth hl (mdsInteriorPath z w) hf hw v hv.1 hTarget u
    change ¬mdsErasurePath z.val (kernelJoinWords l (s + n) t (kernelJoinWords l s n (w, v), u)) < _
    rw [not_lt, mdsErasurePath_join, mdsErasurePath_join, ← mdsInteriorPath_val z w]
    rwa [mdsErasurePath_join] at h

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
