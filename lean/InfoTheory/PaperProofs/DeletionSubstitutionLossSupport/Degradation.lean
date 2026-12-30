import InfoTheory.Bridge.RateDistortion

/-! Degrading the substitution bias by independent flips before any finite
downstream channel. This applies even when the output length is random. -/
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge

abbrev Word (n : ℕ) := Fin n → Bool

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- Capacity cannot increase under a randomized encoder represented as a
mixture of deterministic maps independent of the message. -/
theorem preencode_le [Nonempty α] (U : DMC α γ) (V : DMC β γ)
    {ι : Type} [Fintype ι] (w : ProbDist ι) (f : ι → α → β)
    (h : ∀ x y, U.trans x y = ∑ t, w.pmf t * V.trans (f t x) y) :
    U.capacity ≤ V.capacity := by
  apply csSup_le (show {r : ℝ | ∃ P, r = U.mutualInfo P}.Nonempty from
    ⟨_, ProbDist.uniform, rfl⟩)
  rintro _ ⟨P,rfl⟩
  let Q := fun t => (dmcPrecomp V (f t)).joint P
  have he : U.joint P = mixtureDist w Q := by
    unfold Q mixtureDist dmcPrecomp DMC.joint
    congr
    funext z
    dsimp only
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold DMC.mutualInfo
  rw [he]
  apply le_trans (mutualInfo_mixture_le w Q P (fun _ => dmc_joint_fst _ _))
  calc
    _ ≤ ∑ t, w.pmf t * V.capacity := by
      apply Finset.sum_le_sum
      intro t _
      apply mul_le_mul_of_nonneg_left _ (w.nonneg t)
      unfold Q
      rw [dmcPrecomp_mutualInfo_eq]
      exact dmc_mutualInfo_le_capacity _ _
    _ = _ := by rw [← Finset.sum_mul, w.sum_one, one_mul]

noncomputable def cascade (U : DMC α β) (V : DMC β γ) : DMC α γ where
  trans x y := ∑ z, U.trans x z * V.trans z y
  nonneg x y := Finset.sum_nonneg fun z _ => mul_nonneg (U.nonneg x z) (V.nonneg z y)
  sum_one x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, V.sum_one, mul_one, U.sum_one]

noncomputable def symm (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :=
  bsc ((1-r)/2) (by linarith [hr.2]) (by linarith [hr.1])

theorem extra_flip {r s : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (he : r/s ∈ Set.Icc (0:ℝ) 1) (hp : 0 < s)
    (x z : Bool) :
    (symm r hr).trans x z = ∑ u : Bool,
      (symm (r/s) he).trans false u * (symm s hs).trans (x ^^ u) z := by
  cases x <;> cases z <;> simp [symm, bsc] <;> field_simp <;> ring

theorem degradation {n : ℕ} (V : DMC (Word n) γ) {r s : ℝ}
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) (hrs : r ≤ s) :
    (cascade ((symm r ⟨hr.1.le,hr.2.le⟩).power n) V).capacity ≤
      (cascade ((symm s ⟨hs.1.le,hs.2.le⟩).power n) V).capacity := by
  have he : r/s ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hr.1.le hs.1.le, (div_le_one hs.1).mpr hrs⟩
  let w := dmcRow ((symm (r/s) he).power n) (fun _ => false)
  apply preencode_le _ _ w (fun u x i => x i ^^ u i)
  intro x y
  simp only [cascade, w, dmcRow, DMC.power]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Word n))) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro z _
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.prod_mul_distrib]
  simp_rw [extra_flip (r := r) (s := s) ⟨hr.1.le, hr.2.le⟩ ⟨hs.1.le,hs.2.le⟩ he hs.1]
  rw [Fintype.prod_sum]

run_cmd do
  for result in #[``preencode_le, ``extra_flip, ``degradation] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
