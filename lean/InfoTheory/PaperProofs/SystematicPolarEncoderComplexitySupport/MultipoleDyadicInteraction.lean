import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.DyadicLevelAssignment
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleDyadicMoments
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyMultipoleFactorization

/-! One dyadic interaction layer evaluates its assigned entries exactly. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def dyadicLevelPartners (j : ℕ) (i : Fin (dyadicLevelBoxes j)) : Finset (Fin (dyadicLevelBoxes j)) := by
  classical
  exact Finset.univ.filter (dyadicLevelInteraction j i)

/-- The local coefficients obtained from the exact source moments. -/
noncomputable def dyadicLevelLocal {B D j : ℕ} (p : ℕ) (hB : 0 < B) (hj : j ≤ D)
    (source charge : Fin (dyadicLevelBoxes D * B) → ℂ) (center : Fin (dyadicLevelBoxes j) → ℂ)
    (i : Fin (dyadicLevelBoxes j)) (r : ℕ) : ℂ :=
  ∑ c ∈ dyadicLevelPartners j i, ∑ s ∈ Finset.range p,
    multipoleTranslationCoefficient (center i - center c) r s *
      dyadicSourceMoment hB hj source charge center c s

/-- At a target point, the interaction polynomial is exactly its truncated
    Cauchy sum over the pairs assigned to this level. -/
theorem dyadicLevelLocal_eval {B D : ℕ} (p : ℕ) (hB : 0 < B) (j : Fin (D + 1))
    (source charge : Fin (dyadicLevelBoxes D * B) → ℂ) (center : Fin (dyadicLevelBoxes j.val) → ℂ)
    (hSep : ∀ i c, dyadicLevelInteraction j.val i c → center i ≠ center c)
    (a : Fin (dyadicLevelBoxes D * B)) (x : ℂ) :
    (by
      classical
      let hj := Nat.le_of_lt_succ j.isLt
      let box := dyadicLevelBoxOf hB hj
      exact (∑ r ∈ Finset.range p, (x - center (box a)) ^ r *
        dyadicLevelLocal p hB hj source charge center (box a) r) =
      ∑ b ∈ Finset.univ.filter (fun b => dyadicPairLevel hB a b = some j),
        charge b * squareMultipoleKernel p (center (box a) - center (box b))
          (x - center (box a)) (source b - center (box b))) := by
  classical
  dsimp only
  let hj := Nat.le_of_lt_succ j.isLt
  let box := dyadicLevelBoxOf hB hj
  let i := box a
  let u := x - center i
  let P := dyadicLevelPartners j.val i
  let S := Finset.univ.filter (fun b => dyadicPairLevel hB a b = some j)
  let entry (b : Fin (dyadicLevelBoxes D * B)) :=
    charge b * squareMultipoleKernel p (center i - center (box b)) u (source b - center (box b))
  have hMap (b : Fin (dyadicLevelBoxes D * B)) (hb : b ∈ S) : box b ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (dyadicPairLevel_eq_some hB a b j).mp
      (Finset.mem_filter.mp hb).2⟩
  have hFiber (c : Fin (dyadicLevelBoxes j.val)) (hc : c ∈ P) :
      S.filter (fun b => box b = c) = Finset.univ.filter (fun b => box b = c) := by
    ext b
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨And.right, fun hb => ⟨?_,hb⟩⟩
    apply (dyadicPairLevel_eq_some hB a b j).mpr
    change dyadicLevelInteraction j.val i (box b)
    rw [hb]
    exact (Finset.mem_filter.mp hc).2
  have hTerm (c : Fin (dyadicLevelBoxes j.val)) (hc : c ∈ P) :
      (∑ r ∈ Finset.range p, u ^ r * ∑ s ∈ Finset.range p,
        multipoleTranslationCoefficient (center i - center c) r s *
          dyadicSourceMoment hB hj source charge center c s) =
      ∑ b ∈ S.filter (fun b => box b = c), entry b := by
    let J := {b : Fin (dyadicLevelBoxes D * B) // box b = c}
    have hD := sub_ne_zero.mpr (hSep i c (Finset.mem_filter.mp hc).2)
    have h := squareMultipole_box_action p (center i - center c) u hD
      (fun b : J => source b.val - center c) (fun b => charge b.val)
    have hConvert (F : Fin (dyadicLevelBoxes D * B) → ℂ) :
        (∑ b ∈ Finset.univ.filter (fun b => box b = c), F b) =
          ∑ b : J, F b.val := Finset.sum_subtype _ (fun _ => by simp) F
    have hMoment (s : ℕ) : dyadicSourceMoment hB hj source charge center c s =
        ∑ b : J, charge b.val * (source b.val - center c) ^ s :=
      hConvert (fun b => charge b * (source b - center c) ^ s)
    rw [hFiber c hc]
    calc
      _ = ∑ b : J, charge b.val * squareMultipoleKernel p (center i - center c) u (source b.val - center c) := by
        simp only [hMoment]
        exact h.symm
      _ = ∑ b ∈ Finset.univ.filter (fun b => box b = c),
          charge b * squareMultipoleKernel p (center i - center c) u (source b - center c) :=
        (hConvert (fun b => charge b *
          squareMultipoleKernel p (center i - center c) u (source b - center c))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b hb
        have hBox := (Finset.mem_filter.mp hb).2
        simp only [entry, hBox]
  change (∑ r ∈ Finset.range p, u ^ r * dyadicLevelLocal p hB hj source charge center i r) =
    ∑ b ∈ S, entry b
  have hSpread (r : ℕ) : u ^ r * dyadicLevelLocal p hB hj source charge center i r =
      ∑ c ∈ P, u ^ r * ∑ s ∈ Finset.range p,
        multipoleTranslationCoefficient (center i - center c) r s *
          dyadicSourceMoment hB hj source charge center c s := by
    rw [dyadicLevelLocal, Finset.mul_sum]
  simp only [hSpread]
  rw [Finset.sum_comm]
  calc
    _ = ∑ c ∈ P, ∑ b ∈ S.filter (fun b => box b = c), entry b := Finset.sum_congr rfl hTerm
    _ = _ := Finset.sum_fiberwise_of_maps_to hMap entry

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
