import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Phase
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Packing

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Metric

variable {n : ℕ} {x y : H n} {a s w c : ℝ}

theorem unit_coord (hx : ‖x‖ = 1) : x.fst^2 + ‖x.snd‖^2 = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x
  rwa [hx,one_pow, Real.norm_eq_abs, sq_abs, eq_comm] at h

theorem coord_le (hx : ‖x‖ = 1) : ‖x.snd‖ ≤ 1 := by
  nlinarith [unit_coord hx,sq_nonneg x.fst]

theorem gap_separation (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hu : c ≤ x.fst) (hv : c ≤ y.fst) (hc : 0 < c)
    (hh : 2*a ≤ c*|x.fst-y.fst|) :
    2*a ≤ dist x.snd y.snd := by
  have hh' : c*|x.fst-y.fst| ≤ |‖x.snd‖-‖y.snd‖| := by
    have h₁ := mul_le_mul_of_nonneg_left (show 2*c ≤ x.fst+y.fst by linarith)
      (abs_nonneg (x.fst-y.fst))
    have h₂ := mul_le_mul_of_nonneg_left (show ‖x.snd‖+‖y.snd‖ ≤ 2 by
      linarith [coord_le hx,coord_le hy]) (abs_nonneg (‖x.snd‖-‖y.snd‖))
    have he : |x.fst-y.fst| *(x.fst+y.fst) =
        |‖x.snd‖-‖y.snd‖| *(‖x.snd‖+‖y.snd‖) := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ x.fst+y.fst), ← abs_mul,
        ← abs_of_nonneg (by positivity : 0 ≤ ‖x.snd‖+‖y.snd‖), ← abs_mul]
      have hm : (x.fst-y.fst)*(x.fst+y.fst) =
          -((‖x.snd‖-‖y.snd‖)*(‖x.snd‖+‖y.snd‖)) := by
        nlinarith [unit_coord hx, unit_coord hy]
      rw [hm,abs_neg]
    linarith
  rw [dist_eq_norm]
  exact (hh.trans hh').trans (abs_norm_sub_norm_le _ _)

theorem same_band (hxy : 2*s ≤ dist x y) (hs : 0 < s)
    (hh : |x.fst-y.fst| ≤ w) (hw : (2*a)^2+w^2 ≤ (2*s)^2) :
    2*a ≤ dist x.snd y.snd := by
  have h := pow_le_pow_left₀ (by positivity) hxy 2
  rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2] at h
  change (2*s)^2 ≤ ‖x.fst-y.fst‖^2 + ‖x.snd-y.snd‖^2 at h
  rw [Real.norm_eq_abs] at h
  rw [dist_eq_norm]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hh 2,norm_nonneg (x.snd-y.snd)]

theorem project_many (T : Finset (H n)) (f : H n ≃ₗᵢ[ℝ] H n)
    (ha : 0 < a) (ht : ∀ p ∈ T, ‖p‖ = 1)
    (hs : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → 2*a ≤ dist (f p).snd (f q).snd) :
    ∃ S : Finset (E n), (∀ y ∈ S, ‖y‖ ≤ 1) ∧ Sep a (S:Set (E n)) ∧ S.card = T.card := by
  classical
  let g := fun p => (f p).snd
  refine ⟨T.image g,?_,?_,Finset.card_image_of_injOn ?_⟩
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact coord_le ((f.norm_map _).trans (ht p hp))
  · intro y hy z hz hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact hs p hp q hq (fun h => hn (congrArg g h))
  · intro p hp q hq he
    by_contra hn
    have hh : 2*a ≤ dist (g p) (g q) := hs p hp q hq hn
    rw [he,dist_self] at hh
    linarith

open Lean in
run_cmd do
  for result in [``unit_coord, ``coord_le, ``gap_separation, ``same_band, ``project_many] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
