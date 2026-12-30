import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Bands
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Lift

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Metric Real
open scoped RealInnerProductSpace

variable {s r : ℝ} {n : ℕ}

theorem cap_pack (hs : 0 < s) (hr : s < r) {u : H n} (hu : ‖u‖ = 1)
    (T : Finset (H n)) (hT : Sep s (T : Set (H n)))
    (ht : ∀ p ∈ T, ‖p‖ = 1) (hc : ∀ p ∈ T, √(1-(s/r)^2) < ⟪u,p⟫) :
    (T.card : ℝ) ≤ M (n+1) r := by
  classical
  let t := √(1-(s/r)^2)
  have hp := hs.trans hr
  have hq : 0 < 1-(s/r)^2 := by
    have hh : s/r < 1 := (div_lt_one hp).2 hr
    nlinarith [div_pos hs hp]
  have htp : 0 < t := sqrt_pos_of_pos hq
  let f := (axialSplit n).symm
  have hsep : Sep s (T.image f : Set (E (n+1))) := by
    intro x hx y hy hn
    obtain ⟨p,h₁,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,h₂,rfl⟩ := Finset.mem_image.mp hy
    rw [f.isometry.dist_eq]
    exact hT h₁ h₂ (fun h => hn (congrArg f h))
  have he : hits (T.image f) (ball 0 (s/r)) (f (t • u)) = T.image f := by
    apply Finset.filter_true_of_mem
    intro x hx
    obtain ⟨p,h₁,rfl⟩ := Finset.mem_image.mp hx
    rw [mem_ball,dist_zero_right,← f.map_sub,f.norm_map,← sq_lt_sq₀ (norm_nonneg _)
      (div_pos hs hp).le,norm_sub_sq_real, ht p h₁, norm_smul,Real.norm_eq_abs,
      abs_of_pos htp,hu,mul_one, real_inner_smul_right, real_inner_comm]
    have he : t^2 = 1-(s/r)^2 := sq_sqrt hq.le
    nlinarith [mul_lt_mul_of_pos_left (show t < ⟪u,p⟫ from hc p h₁) htp]
  have hh := lift_count hs hp (T.image f) hsep (f (t • u))
  rwa [countAt,he, Finset.card_image_of_injective _ f.injective] at hh

theorem slice_finite (m : ℕ) (hs : 0 < s) (hr : s < r) :
    s^(m+2) * M (m+2) s ≤ ((m:ℝ)+2)*Z (m+2)*r^(m+2)*M (m+3) r := by
  let t := √(1-(s/r)^2)
  have hp := hs.trans hr
  have hq : 0 < 1-(s/r)^2 := by
    have hh : s/r < 1 := (div_lt_one hp).2 hr
    nlinarith [div_pos hs hp]
  have ht : 0 < t := sqrt_pos_of_pos hq
  have hu : t < 1 := (sqrt_lt' one_pos).2 (by nlinarith [div_pos hs hp])
  obtain ⟨S,hS,hsep,hcard⟩ := count_max (isCompact_sphere (0:H (m+2)) 1) hs
  have hunit : ∀ p ∈ S, ‖p‖ = 1 := fun p h => by simpa using hS h
  obtain ⟨u,hu',T,hT,hc,hall⟩ := choose_cap ht hu S hunit
  have hmax := cap_pack hs hr hu' T
    (fun _ hx _ hy => hsep (hT hx) (hT hy)) (fun p h => hunit p (hT h)) hall
  have he : slice (m+2) t = (s/r)^(m+2) := by
    rw [slice, show t^2 = 1-(s/r)^2 from sq_sqrt hq.le, sub_sub_cancel, sqrt_sq (div_pos hs hp).le]
  have hz : 0 < Z (m+2) := wallis_pos _
  have hh := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (body_lower m ht hu) hz.le) (Nat.cast_nonneg S.card)).trans (hc.trans hmax)
  rw [he,hcard,div_pow] at hh
  change s^(m+2) * (M (m+2) s:ℝ) ≤ _
  unfold M at hmax ⊢
  unfold M at hh
  field_simp at hh
  linarith

open Lean in
run_cmd do
  for result in [``cap_pack, ``slice_finite] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
