import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureEndpointSuffix
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelLogGrowth

/-! Exact extremal suffixes and the two products of MDS partial distances. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

def mdsGoodProduct {l n : ℕ} (w : Fin n → Fin l) : ℕ :=
  ((List.ofFn w).map (fun i => i.val + 1)).prod

def mdsBadProduct {l n : ℕ} (w : Fin n → Fin l) : ℕ :=
  ((List.ofFn w).map (fun i => l - i.val)).prod

theorem mdsErasurePath_unit {l n : ℕ} (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (w : Fin n → Fin l) :
    mdsErasurePath z w ∈ Set.Icc (0 : ℝ) 1 :=
  kernelScalarPath_list_unit (fun i x => mdsErasureStep x i) (fun i x hx => mdsErasureStep_unit x hx i)
    hz (List.ofFn w)

theorem mdsErasurePath_interior {l n : ℕ} (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) (w : Fin n → Fin l) :
    mdsErasurePath z w ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold mdsErasurePath
  generalize List.ofFn w = v
  induction v generalizing z with
  | nil => exact hz
  | cons i v ih => exact ih (mdsErasureStep z i) (mdsErasureStep_interior z hz i)

theorem mdsErasurePath_join {l s t : ℕ} (z : ℝ) (u : Fin s → Fin l) (v : Fin t → Fin l) :
    mdsErasurePath z (kernelJoinWords l s t (u, v)) = mdsErasurePath (mdsErasurePath z u) v :=
  kernelScalarPath_join (fun i x => mdsErasureStep x i) z u v

/-- The two deterministic product lower bounds hold simultaneously on every path. -/
theorem mdsErasurePath_endpoint_lower {l n : ℕ} (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (w : Fin n → Fin l) :
    z ^ mdsGoodProduct w ≤ mdsErasurePath z w ∧
      (1 - z) ^ mdsBadProduct w ≤ 1 - mdsErasurePath z w := by
  unfold mdsErasurePath mdsGoodProduct mdsBadProduct
  generalize List.ofFn w = v
  induction v generalizing z with
  | nil => simp
  | cons i v ih =>
    have hx := mdsErasureStep_unit z hz i
    obtain ⟨hGood, hBad⟩ := ih (mdsErasureStep z i) hx
    simp only [List.map_cons, List.prod_cons, List.foldl_cons, pow_mul]
    constructor
    · exact (pow_le_pow_left₀ (pow_nonneg hz.1 _) (kernelErasureTail_pow_le z hz i.isLt) _).trans hGood
    · have he : (1 - z) ^ (l - i.val) ≤ 1 - mdsErasureStep z i := by
        rw [mdsErasureStep_complement]
        exact kernelErasureTail_pow_le (1 - z) ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩ (Nat.sub_le _ _)
      exact (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hz.2) _) he _).trans hBad

/-- Every last-branch step raises the erasure probability to the kernel size. -/
theorem mdsErasurePath_last_suffix {l n : ℕ} (i : Fin l) (hi : i.val + 1 = l)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    mdsErasurePath z (fun _ : Fin n => i) = z ^ (l ^ n : ℕ) := by
  induction n generalizing z with
  | zero => simp [mdsErasurePath]
  | succ n ih =>
    have hHead (j : Fin (n + 1)) : (fun _ : Fin (n + 1) => i) j =
        Fin.cons (α := fun _ : Fin (n + 1) => Fin l) i (fun _ : Fin n => i) j := by
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    rw [funext hHead]
    unfold mdsErasurePath
    rw [List.ofFn_cons, List.foldl_cons]
    change mdsErasurePath (mdsErasureStep z i) (fun _ : Fin n => i) = _
    rw [ih _ (mdsErasureStep_unit z hz i), mdsErasureStep, hi, kernelErasureTail_all z hz,
      ← pow_mul, pow_succ, Nat.mul_comm l]

/-- On the first branch the complementary probability raises to the kernel size. -/
theorem mdsErasurePath_first_suffix {l n : ℕ} (i : Fin l) (hi : i.val = 0)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    1 - mdsErasurePath z (fun _ : Fin n => i) = (1 - z) ^ (l ^ n : ℕ) := by
  induction n generalizing z with
  | zero => simp [mdsErasurePath]
  | succ n ih =>
    have hHead (j : Fin (n + 1)) : (fun _ : Fin (n + 1) => i) j =
        Fin.cons (α := fun _ : Fin (n + 1) => Fin l) i (fun _ : Fin n => i) j := by
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    rw [funext hHead]
    unfold mdsErasurePath
    rw [List.ofFn_cons, List.foldl_cons]
    change 1 - mdsErasurePath (mdsErasureStep z i) (fun _ : Fin n => i) = _
    rw [ih _ (mdsErasureStep_unit z hz i), mdsErasureStep_complement, hi, Nat.sub_zero,
      kernelErasureTail_all (1 - z) ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩, ← pow_mul, pow_succ,
      Nat.mul_comm l]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
