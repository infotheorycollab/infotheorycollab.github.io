import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Thinning

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge

variable {ρ q r : ℝ} {n : ℕ}
variable (hr : ρ ∈ Interior) (hq : q ∈ Interior) (hs : r ∈ Interior)
    (hp : r/q ∈ Interior)

noncomputable def masked (u : Word n) : DMC (Word n) (Output n) :=
  let law := fun x => (dmcRow (channel hr hq (count u)) (extract u x)).map
    (fun z => padded n (unpack z))
  { trans := fun x => (law x).pmf
    nonneg := fun x => (law x).nonneg
    sum_one := fun x => (law x).sum_one }

theorem masked_bound (u : Word n) :
    (masked hr hq u).capacity ≤ (channel hr hq (count u)).capacity :=
  pre_post_capacity _ _ (extract u) (fun z => padded n (unpack z)) (fun _ => rfl)

theorem mixture_row (x : Word n) (y : Output n) :
    (channel hr hs n).trans x y =
      ∑ u, (masks hp n).pmf u * (masked hr hq u).trans x y := by
  classical
  have h := thinning hr hq hs hp x (fun l => if padded n l = y then 1 else 0)
  rw [observe_padded hr hs x (fun z => if z = y then 1 else 0)] at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro u _
  simp only [observe, masked, ProbDist.map, dmcRow, mul_ite, mul_one, mul_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : padded n (unpack z) = y <;> simp [hz]

theorem mixture_capacity (n : ℕ) :
    (channel hr hs n).capacity ≤
      ∑ u, (masks hp n).pmf u * (channel hr hq (count u)).capacity := by
  unfold DMC.capacity
  refine csSup_le ⟨_,ProbDist.uniform,rfl⟩ ?_
  rintro _ ⟨P,rfl⟩
  let Q := fun u => (masked hr hq u).joint P
  have he : (channel hr hs n).joint P = mixtureDist (masks hp n) Q := by
    unfold Q mixtureDist DMC.joint
    congr
    funext z
    dsimp only
    rw [mixture_row hr hq hs hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold DMC.mutualInfo
  rw [he]
  apply le_trans (mutualInfo_mixture_le _ Q P (fun _ => dmc_joint_fst _ _))
  apply Finset.sum_le_sum
  intro u _
  exact mul_le_mul_of_nonneg_left
    ((dmc_mutualInfo_le_capacity (masked hr hq u) P).trans (masked_bound hr hq u))
    ((masks hp n).nonneg u)

run_cmd do
  for result in #[``masked_bound, ``mixture_row, ``mixture_capacity] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
