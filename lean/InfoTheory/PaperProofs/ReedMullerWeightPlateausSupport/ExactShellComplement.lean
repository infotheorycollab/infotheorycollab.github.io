import InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerIndexed
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.SpectrumProfile

/-! Binary complementation for the exact Reed–Muller shells. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc (one_mem_rm_zero reedMullerCode_mono)
open CssStabilizerGvBarriers ReedMullerGeneralDmc Finset Set

private abbrev Word (m : ℕ) := BitVector m → ZMod 2

private theorem rmWordWeight_le_length {m : ℕ} (f : Word m) :
    rmWordWeight f ≤ 2^m := by
  classical
  unfold rmWordWeight
  exact (Finset.card_filter_le _ _).trans_eq (by simp [BitVector,ZMod.card])

private theorem rmWordWeight_add_one {m : ℕ} (f : Word m) :
    rmWordWeight (f+1) = 2^m-rmWordWeight f := by
  classical
  unfold rmWordWeight
  have he : ((Finset.univ : Finset (BitVector m)).filter fun x => (f+1) x = 1) =
      Finset.univ \ (Finset.univ.filter fun x => f x = 1) := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,Pi.add_apply,Pi.one_apply]
    exact (by decide : ∀ b : ZMod 2, b+1=1 ↔ ¬b=1) (f x)
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [BitVector,ZMod.card]

/-- Adding the all-one codeword is a bijection between complementary
layers of the full Reed–Muller code. -/
theorem indexedReedMuller_weightCount_complement (m r w : ℕ) (hw : w ≤ 2^m) :
    weightCount (indexedReedMuller m r) (2^m-w) = weightCount (indexedReedMuller m r) w := by
  rw [indexedReedMuller_weightCount,indexedReedMuller_weightCount]
  let c₁ : reedMullerCode m r :=
    ⟨1,reedMullerCode_mono m (Nat.zero_le r) (one_mem_rm_zero m)⟩
  let e := Equiv.addRight c₁
  apply Nat.card_congr (e.subtypeEquiv (p := fun c => rmWordWeight c.val = 2^m-w)
    (q := fun c => rmWordWeight c.val = w) _)
  intro c
  change rmWordWeight c.val = 2^m-w ↔ rmWordWeight (c.val+1) = w
  rw [rmWordWeight_add_one]
  have hc := rmWordWeight_le_length c.val
  omega

theorem spectrumProfile_complement {R : ℝ} (hR : R ∈ Set.Ioo 0 1) (x : ℝ) :
    spectrumProfile R (1-x) = spectrumProfile R x := by
  by_cases hl : x ≤ contactWeight R
  · rw [spectrumProfile_eq_left hR hl,spectrumProfile_eq_right hR (by linarith)]
    ring
  by_cases hu : 1-contactWeight R ≤ x
  · rw [spectrumProfile_eq_right hR hu,spectrumProfile_eq_left hR (by linarith)]
  · rw [spectrumProfile_eq_mid ⟨by linarith,by linarith⟩,
      spectrumProfile_eq_mid ⟨by linarith,by linarith⟩,Real.binEntropy_one_sub]

open Lean in
run_cmd do
  for name in #[``indexedReedMuller_weightCount_complement, ``spectrumProfile_complement] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
