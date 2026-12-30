import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BucketAverage
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BridgeCrop
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
noncomputable section

open MeasureTheory
open Bridge
open Profile (Space intensity)
open Observation (bitInfo)
variable {h n b m : ℕ} [NeZero h] [NeZero b] {ρ q w T δ s c : ℝ}

def alignmentError (x : Word n) (P : Space b m) (q w T δ c s : ℝ)
    (v : FrameBridgeState h n b) :=
  Tiling.roundingError x q w T δ c v.1.2 v.2 + Tiling.weightError x P c δ s v.2

theorem bucket_compare (hr : ρ ∈ Interior) (hr' : ρ ≤ 1/2)
    (hq : q ∈ Interior) (hw : 0 < w) (hT : 0 < T) (hδ : 0 ≤ δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hc : c = ρ^2*w)
    (P : Space b m) (x : Word n) (z0 : FrameState h n)
    (M : ℕ → Measure (Joined n b))
    (hC : ∀ k ≤ n, CountBridge k T (Tiling.knotTime δ)
      (fun y => roundedVector y T w (Tiling.knotTime δ)) (M k))
    (hi : Integrable (fun a => alignmentError x P q w T δ c s (bucketMap z0 a,a.2))
      (bucketMeasure hq M z0)) :
    bitInfo hr (fiberLaw (framePrior hq h n) frameLabel (frameLabel z0))
      (frameInput (frameLabel z0) x) ≤
      Profile.alignment (Profile.bridge T (Tiling.knotTime δ)) id δ s P +
      (count z0.2)*(22*ρ^4) + c*(h/w)*(∑ i, Tiling.changeAt x i) +
      (∫ a, alignmentError x P q w T δ c s (bucketMap z0 a,a.2) ∂bucketMeasure hq M z0)/2 := by
  obtain ⟨hp,hg,hz⟩ := bucket_joint hq z0 hC (frame_observed_pos hq z0)
  letI : IsProbabilityMeasure (bucketMeasure hq M z0) := hp
  refine (Profile.assess_upper hr hr' hδ hs P (frameInput (frameLabel z0) x) hg hz
    (r := 4*c*(h/w)*(∑ i, Tiling.changeAt x i)) hi ?_).trans ?_
  · intro a d
    have ha := bucket_label z0 a.1 a.1.2
    have hd := bucket_label z0 d.1 d.1.2
    change frameLabel (bucketMap z0 a) = frameLabel z0 at ha
    change frameLabel (bucketMap z0 d) = frameLabel z0 at hd
    have he := Tiling.crop_bridge (q:=q) (s:=s) x P (bucketMap z0 a) (bucketMap z0 d) a.2 d.2
      (ha.trans hd.symm) hw hT ht hc
    let F (j : ℕ) :=
      (4*ρ^2 * hammingDistVec (frameInput j x (bucketMap z0 a))
        (frameInput j x (bucketMap z0 d))) ≤
        (∑ i, 4*δ*Profile.intensity s (P i)*|a.2 i-d.2 i|) +
        4*c*(h/w)*(∑ i, Tiling.changeAt x i) +
        alignmentError x P q w T δ c s (bucketMap z0 a,a.2) +
        alignmentError x P q w T δ c s (bucketMap z0 d,d.2)
    change F (frameLabel (bucketMap z0 a)) at he
    exact ha ▸ he
  have hk : h*frameLabel z0-h ≤ count z0.2 := by
    have h₁ := (disp_crop z0.1 (count z0.2)).1
    change h*frameLabel z0-h = 0 ∨ h-z0.1.val + (h*frameLabel z0-h) ≤ count z0.2 at h₁
    rcases h₁ with h₁|h₁
    · simp [h₁]
    · exact (Nat.le_add_left _ _).trans h₁
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity : 0 ≤ 22*ρ^4)]

end

run_cmd do
  for result in #[``bucket_compare] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
