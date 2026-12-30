import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Matroid

/-! A direct reduction on raw rank tables. Vanishing of the one-step Shannon
gaps forces additive splitting between unequal singleton-weight classes. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank
open Finset

variable {n : ℕ} {R h : Vector n}

/-- Every one-element increment of a matroid rank is zero or one. -/
structure UnitRank (R : Vector n) : Prop where
  poly : IsPolymatroid n R
  step : ∀ i S, R (insert i S) = R S ∨ R (insert i S) = R S + 1

theorem unitRank_matroidRank (M : Matroid (Fin n)) : UnitRank (matroidRank M) := by
  refine ⟨matroidRank_polymatroid M, fun i S => ?_⟩
  have ht (U : Set (Fin n)) : M.eRk U ≠ ⊤ := (M.isRkFinite_of_finite U.toFinite).eRk_lt_top.ne
  have hm := ENat.toNat_le_toNat (M.eRk_mono (Set.subset_insert i (S : Set (Fin n))))
    (ht _)
  have hu := ENat.toNat_le_toNat (M.eRk_insert_le_add_one i (S : Set (Fin n))) (by simp)
  rw [ENat.toNat_add (ht _) (by simp), ENat.toNat_one] at hu
  simp only [matroidRank, Finset.coe_insert]
  rcases (show (M.eRk (insert i (S : Set (Fin n)))).toNat = (M.eRk S).toNat ∨
      (M.eRk (insert i (S : Set (Fin n)))).toNat = (M.eRk S).toNat + 1 from by omega)
    with he|he
  · exact Or.inl (by rw [he])
  · exact Or.inr (by rw [he]; push_cast; rfl)

def Weights (R h : Vector n) : Prop :=
  ∀ i S, h (insert i S) - h S = h {i} * (R (insert i S) - R S)

theorem mixed_zero (hw : Weights R h) {i j : Fin n} (hne : h {i} ≠ h {j})
    (S : Finset (Fin n)) :
    R (insert i (insert j S)) - R (insert j S) = R (insert i S) - R S := by
  have hi := hw i (insert j S)
  have hj := hw j (insert i S)
  rw [Finset.insert_comm j i] at hj
  have he : (h {i} - h {j}) *
      (R (insert i (insert j S)) - R (insert j S) - (R (insert i S) - R S)) = 0 := by
    linarith only [hi, hj, hw i S, hw j S]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne))

private theorem ignore_other (hw : Weights R h) (i : Fin n) (U V : Finset (Fin n))
    (hne : ∀ j ∈ V, h {i} ≠ h {j}) :
    R (insert i (U ∪ V)) - R (U ∪ V) = R (insert i U) - R U := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert j V _ ih =>
    rw [Finset.union_insert, mixed_zero hw (hne j (by simp))]
    exact ih (fun l hl => hne l (by simp [hl]))

theorem split_rank (hR : UnitRank R) (hw : Weights R h) (U V : Finset (Fin n))
    (hne : ∀ i ∈ U, ∀ j ∈ V, h {i} ≠ h {j}) :
    R (U ∪ V) = R U + R V := by
  induction U using Finset.induction_on with
  | empty => simp [hR.poly.1]
  | @insert i U _ ih =>
    have hi := ignore_other hw i U V (hne i (by simp))
    have he := ih (fun l hl => hne l (by simp [hl]))
    rw [Finset.insert_union]
    linarith only [hi, he]

theorem UnitRank.single (hR : UnitRank R) (i : Fin n) : R {i} = 0 ∨ R {i} = 1 := by
  simpa [hR.poly.1] using hR.step i ∅

theorem UnitRank.restrict (hR : UnitRank R) (A : Finset (Fin n)) :
    UnitRank (fun S => R (S ∩ A)) := by
  refine ⟨⟨by simp [hR.poly.1], fun S T hst => hR.poly.2.1 _ _ (Finset.inter_subset_inter
    hst (Finset.Subset.refl _)), fun S T => ?_⟩, fun i S => ?_⟩
  · have he : (S ∩ A) ∩ (T ∩ A) = (S ∩ T) ∩ A := by ext; simp
    simpa only [he, Finset.union_inter_distrib_right] using hR.poly.2.2 (S ∩ A) (T ∩ A)
  · by_cases hi : i ∈ A
    · simpa [Finset.insert_inter_of_mem hi] using hR.step i (S ∩ A)
    · exact Or.inl (by rw [Finset.insert_inter_of_notMem hi])

theorem proportional (hR : UnitRank R) (hh : IsPolymatroid n h) (hw : Weights R h)
    {a : ℝ} (hs : ∀ i, R {i} = 1 → h {i} = a) : h = a • R := by
  ext S
  simp only [Pi.smul_apply, smul_eq_mul]
  induction S using Finset.induction_on with
  | empty => simp [hh.1, hR.poly.1]
  | @insert i S _ ih =>
    have hi := hw i S
    rcases hR.single i with hz|ho
    · have hm := hR.poly.2.1 S (insert i S) (Finset.subset_insert _ _)
      have hu := polymatroid_union_le hR.poly {i} S
      rw [Finset.singleton_union] at hu
      have he : R (insert i S) = R S := by linarith
      rw [he, sub_self, mul_zero] at hi
      rw [he, sub_eq_zero.mp hi, ih]
    · rw [hs i ho] at hi
      linarith only [hi, ih]

/-- A nonzero weight witness either displays the rank vector itself or splits
the raw table into two positive rank summands of rank at most two. -/
theorem weighted_dichotomy (hR : UnitRank R) (ht : R univ ≤ 3)
    (hh : h ∈ slice n) (hw : Weights R h) :
    InAlmostEntropicCone n R ∨
      ∃ P Q : Vector n, R = P + Q ∧ UnitRank P ∧ UnitRank Q ∧ P univ ≤ 2 ∧ Q univ ≤ 2 := by
  classical
  have hp := Known.almostEntropic_isPolymatroid hh.1
  have hex : ∃ i, 0 < h {i} := by
    by_contra! hbad
    have hle := (polymatroid_le_sum_singletons hp univ).trans
      (Finset.sum_nonpos (fun i _ => hbad i))
    linarith only [hh.2, hle]
  obtain ⟨i, hi⟩ := hex
  have hri : R {i} = 1 := by
    rcases hR.single i with he|he
    · have h₀ := hw i ∅
      simp [hp.1, hR.poly.1, he] at h₀
      exact (hi.ne' h₀).elim
    · exact he
  by_cases hsame : ∀ j, R {j} = 1 → h {j} = h {i}
  · left
    have hscale := almostEntropic_smul hh.1 (inv_nonneg.mpr hi.le)
    rw [proportional hR hp hw hsame, Pi.smul_apply, smul_eq_mul, hri, mul_one, inv_smul_smul₀ hi.ne'] at hscale
    exact hscale
  right
  push Not at hsame
  obtain ⟨j, hrj, hji⟩ := hsame
  let A := univ.filter fun l => h {l} = h {i}
  have hsplit (S : Finset (Fin n)) : R S = R (S ∩ A) + R (S ∩ Aᶜ) := by
    have he : S ∩ A ∪ S ∩ Aᶜ = S := by
      rw [← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]
    refine (congrArg R he.symm).trans (split_rank hR hw _ _ ?_)
    intro u hu v hv
    have heu := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
    have hev := Finset.mem_compl.mp (Finset.mem_inter.mp hv).2
    exact fun huv => hev (Finset.mem_filter.mpr ⟨mem_univ _, huv.symm.trans heu⟩)
  have hiA : R {i} ≤ R (univ ∩ A) := hR.poly.2.1 _ _ (by simp [A])
  have hjA : R {j} ≤ R (univ ∩ Aᶜ) := hR.poly.2.1 _ _ (by simp [A, hji])
  refine ⟨_, _, funext hsplit, hR.restrict A, hR.restrict Aᶜ, ?_, ?_⟩ <;>
    linarith only [hsplit univ, hri, hrj, hiA, hjA, ht]

end RawRank

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

/-! Classification of masks in a rank-at-most-two raw table. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank
open Finset

variable {n : ℕ} {R : Vector n}

noncomputable def line (R : Vector n) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => R {i,j} ≤ 1

private theorem line_mono (hR : UnitRank R) {i j : Fin n} (hj : R {j} = 1)
    (hij : R {i,j} ≤ 1) : line R j ⊆ line R i := by
  intro k hk
  have hjk := (mem_filter.mp hk).2
  have h₁ := hR.poly.2.1 {j} ({i,j} ∩ {j,k}) (by simp)
  have h₂ := hR.poly.2.1 {i,k} ({i,j} ∪ {j,k}) (by simp)
  have hu := hR.poly.2.2 {i,j} {j,k}
  exact mem_filter.mpr ⟨mem_univ _, by linarith⟩

theorem line_eq (hR : UnitRank R) {i j : Fin n} (hi : R {i} = 1) (hj : R {j} = 1)
    (hij : R {i,j} ≤ 1) : line R i = line R j :=
  Finset.Subset.antisymm (line_mono hR hi (by rwa [Finset.pair_comm])) (line_mono hR hj hij)

private theorem le_one (hR : UnitRank R) {i : Fin n} (hi : R {i} = 1)
    (S : Finset (Fin n)) (hs : ∀ j ∈ S, R {j} = 1 → line R j = line R i) :
    R (insert i S) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [hi]
  | @insert j S _ ih =>
    have hle : R {i,j} ≤ 1 := by
      rcases hR.single j with hz|ho
      · simpa [hi, hz] using polymatroid_union_le hR.poly {i} {j}
      · have hj : j ∈ line R j := by simp [line, ho]
        rw [hs j (by simp) ho] at hj
        exact (mem_filter.mp hj).2
    have hp := ih (fun l hl => hs l (by simp [hl]))
    have hi' := hR.poly.2.1 {i} ((insert i S) ∩ {i,j}) (by simp)
    have hu := hR.poly.2.2 (insert i S) {i,j}
    have he : insert i S ∪ {i,j} = insert i (insert j S) := by ext; simp
    rw [he] at hu
    linarith

theorem mask_cases (hR : UnitRank R) (ht : R univ ≤ 2) (S : Finset (Fin n)) :
    (R S = 0 ∧ ∀ i ∈ S, R {i} ≠ 1) ∨
    (R S = 1 ∧ ∃ i ∈ S, R {i} = 1 ∧ ∀ j ∈ S, R {j} = 1 → line R j = line R i) ∨
    (R S = 2 ∧ ∃ i ∈ S, ∃ j ∈ S, R {i} = 1 ∧ R {j} = 1 ∧ line R i ≠ line R j) := by
  classical
  by_cases h : ∃ i ∈ S, R {i} = 1
  · obtain ⟨i, hi, hri⟩ := h
    by_cases hs : ∀ j ∈ S, R {j} = 1 → line R j = line R i
    · have he := le_one hR hri S hs
      rw [insert_eq_of_mem hi] at he
      exact Or.inr (Or.inl ⟨le_antisymm he (hri ▸ hR.poly.2.1 {i} S
        (singleton_subset_iff.mpr hi)), i, hi, hri, hs⟩)
    push Not at hs
    obtain ⟨j, hj, hrj, hne⟩ := hs
    have hp : R {i,j} = 2 := by
      rcases hR.step i {j} with he|he
      · exact (hne (line_eq hR hri hrj (by rw [he, hrj])).symm).elim
      · rw [he, hrj]; norm_num
    have hm := hR.poly.2.1 {i,j} S (Finset.insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hj⟩)
    exact Or.inr (Or.inr ⟨le_antisymm ((hR.poly.2.1 S _ (subset_univ _)).trans ht)
      (hp ▸ hm), i, hi, j, hj, hri, hrj, Ne.symm hne⟩)
  · push Not at h
    have hz : ∑ i ∈ S, R {i} = 0 := sum_eq_zero fun i hi => (hR.single i).resolve_right (h i hi)
    exact Or.inl ⟨le_antisymm ((polymatroid_le_sum_singletons hR.poly S).trans_eq hz)
      (Known.polymatroid_nonneg hR.poly S), h⟩

end RawRank

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.unitRank_matroidRank,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.split_rank,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.UnitRank.restrict,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.proportional,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.weighted_dichotomy,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.line_eq,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.mask_cases] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
