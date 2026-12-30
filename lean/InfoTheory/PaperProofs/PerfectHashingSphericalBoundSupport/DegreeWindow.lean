import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.RankCertificate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Util.CollectAxioms

/-! Assembly and rank of a finite positive window of Schur levels. -/

open scoped BigOperators Matrix
open Matrix

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem rank_add_bound (A B : Matrix α α ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem rank_smul_bound (c : ℝ) (A : Matrix α α ℝ) :
    (c • A).rank ≤ A.rank := by
  unfold Matrix.rank
  apply Submodule.finrank_mono
  rintro y ⟨x, rfl⟩
  refine ⟨c • x, ?_⟩
  simp

private theorem rank_weighted_sum {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (E : ι → Matrix α α ℝ) :
    (∑ i ∈ s, a i • E i).rank ≤ ∑ i ∈ s, (E i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (rank_add_bound _ _).trans (Nat.add_le_add (rank_smul_bound _ _) ih)

private theorem sum_window_neighbors {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {w : ℕ} (hw : 2 ≤ w) (E : ℕ → V) (a U D B : ℕ → ℝ)
    (hzero : a 0 = 0) (hend : a w = 0) (hnext : a (w+1) = 0) :
    (∑ t ∈ Finset.Ico 1 w, a t •
      (U (t+1) • E (t+1) + B t • E t + D (t-1) • E (t-1))) =
      ∑ t ∈ Finset.range (w+1),
        (a (t-1)*U t + a t*B t + a (t+1)*D t) • E t := by
  simp_rw [smul_add, smul_smul, add_smul, Finset.sum_add_distrib]
  have hu : (∑ t ∈ Finset.Ico 1 w, (a t * U (t+1)) • E (t+1)) =
      ∑ t ∈ Finset.range (w+1), (a (t-1) * U t) • E t := by
    let F : ℕ → V := fun t => (a (t-1)*U t) • E t
    change (∑ t ∈ Finset.Ico 1 w, F (t+1)) = ∑ t ∈ Finset.range (w+1), F t
    rw [Finset.sum_Ico_add' F 1 w 1]
    apply Finset.sum_subset
    · intro t ht
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
    · intro t ht hnot
      have ht' := Finset.mem_range.mp ht
      have hsmall : t < 2 := by
        by_contra! h
        exact hnot (Finset.mem_Ico.mpr ⟨h, ht'⟩)
      have hz : t - 1 = 0 := by omega
      simp [F, hz, hzero]
  have hb : (∑ t ∈ Finset.Ico 1 w, (a t * B t) • E t) =
      ∑ t ∈ Finset.range (w+1), (a t * B t) • E t := by
    apply Finset.sum_subset
    · intro t ht
      exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp ht).2; omega)
    · intro t ht hnot
      have ht' := Finset.mem_range.mp ht
      have hh : t = 0 ∨ t = w := by
        by_contra! h
        exact hnot (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      rcases hh with h | h <;> simp [h, hzero, hend]
  have hd : (∑ t ∈ Finset.Ico 1 w, (a t * D (t-1)) • E (t-1)) =
      ∑ t ∈ Finset.range (w+1), (a (t+1) * D t) • E t := by
    let F : ℕ → V := fun t => (a (t+1)*D t) • E t
    have hshift : (∑ t ∈ Finset.Ico 1 w, (a t * D (t-1)) • E (t-1)) =
        ∑ t ∈ Finset.range (w-1), F t := by
      have he := (Finset.sum_Ico_add' (fun t => (a t * D (t-1)) • E (t-1)) 0 (w-1) 1).symm
      rw [Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ w), Nat.Ico_zero_eq_range] at he
      simpa [F] using he
    rw [hshift]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t ht hnot
    have ht' := Finset.mem_range.mp ht
    have hlarge : w-1 ≤ t := by simpa only [Finset.mem_range, not_lt] using hnot
    have hh : t+1 = w ∨ t+1 = w+1 := by omega
    rcases hh with h | h <;> simp [F, h, hend, hnext]
  rw [hu, hb, hd]

/-- Collect the adjacent coefficients of a finite window. Positivity of
the two boundary coefficients permits dropping the corresponding levels. -/
theorem schur_weighted_window
    {w : ℕ} (hw : 2 ≤ w) (T : Matrix α α ℝ) (E : ℕ → Matrix α α ℝ)
    (a U D B : ℕ → ℝ) (s : ℝ)
    (hzero : a 0 = 0) (hend : a w = 0) (hnext : a (w+1) = 0)
    (ha : ∀ t ∈ Finset.Ico 1 w, 0 < a t)
    (hE : ∀ t ≤ w, (E t).PosSemidef ∧ ∀ i, 0 < E t i i)
    (hrec : ∀ t ∈ Finset.Ico 1 w, (T ⊙ E t -
      (U (t+1) • E (t+1) + B t • E t + D (t-1) • E (t-1))).PosSemidef)
    (hcoeff : ∀ t ∈ Finset.range (w+1),
      (if t ∈ Finset.Ico 1 w then s * a t else 0) ≤ a (t-1)*U t + a t*B t + a (t+1)*D t) :
    let F := ∑ t ∈ Finset.Ico 1 w, a t • E t
    F.PosSemidef ∧ (∀ i, 0 < F i i) ∧ (T ⊙ F - s • F).PosSemidef := by
  let I := Finset.Ico 1 w
  let F := ∑ t ∈ I, a t • E t
  let G (t : ℕ) := U (t+1) • E (t+1) + B t • E t + D (t-1) • E (t-1)
  let gamma (t : ℕ) := a (t-1)*U t + a t*B t + a (t+1)*D t
  let target (t : ℕ) := if t ∈ I then s*a t else 0
  have hF : F.PosSemidef :=
    (Matrix.PosSemidef.addSubmonoid α ℝ).sum_mem fun t ht =>
      (hE t (by have := (Finset.mem_Ico.mp ht).2; omega)).1.smul (ha t ht).le
  have hdiag (i : α) : 0 < F i i := by
    unfold F
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_pos (fun t ht => mul_pos (ha t ht)
      ((hE t (by have := (Finset.mem_Ico.mp ht).2; omega)).2 i))
    exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hsum : (T ⊙ F - ∑ t ∈ I, a t • G t).PosSemidef := by
    have h := (Matrix.PosSemidef.addSubmonoid α ℝ).sum_mem
      (t := I) (f := fun t => a t • (T ⊙ E t - G t)) (fun t ht =>
        (hrec t ht).smul (ha t ht).le)
    change (∑ t ∈ I, a t • (T ⊙ E t - G t)).PosSemidef at h
    simp only [smul_sub, Finset.sum_sub_distrib] at h
    have he : T ⊙ F = ∑ t ∈ I, a t • (T ⊙ E t) := by
      ext i j
      simp only [F, Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [he]
    exact h
  have htarget : (∑ t ∈ Finset.range (w+1), target t • E t) = s • F := by
    rw [Finset.smul_sum]
    symm
    calc
      ∑ t ∈ I, s • (a t • E t) = ∑ t ∈ I, target t • E t :=
        Finset.sum_congr rfl fun t ht => by simp [target, ht, smul_smul]
      _ = _ := Finset.sum_subset
        (fun t ht => Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp ht).2; omega))
        (fun t _ ht => by simp [target, ht])
  have hdiff : ((∑ t ∈ Finset.range (w+1), gamma t • E t) - s • F).PosSemidef := by
    rw [← htarget, ← Finset.sum_sub_distrib]
    apply (Matrix.PosSemidef.addSubmonoid α ℝ).sum_mem
    intro t ht
    change (gamma t • E t - target t • E t).PosSemidef
    rw [← sub_smul]
    exact (hE t (by have := Finset.mem_range.mp ht; omega)).1.smul (sub_nonneg.mpr (hcoeff t ht))
  have he : (∑ t ∈ I, a t • G t) = ∑ t ∈ Finset.range (w+1), gamma t • E t :=
    sum_window_neighbors hw E a U D B hzero hend hnext
  rw [he] at hsum
  refine ⟨hF, hdiag, ?_⟩
  convert hsum.add hdiff using 1
  abel

/-- Rank of a weighted window within the first κ kernel levels. -/
theorem schur_window_rank (n κ L w : ℕ) (hκ : L + w ≤ κ) (a : ℕ → ℝ)
    (E : ℕ → Matrix α α ℝ) (hE : ∀ j ≤ κ, (E j).rank ≤ n.choose j * 3^j) :
    ((∑ t ∈ Finset.Ico 1 w, a t • E (L+t)).rank : ℝ) ≤
      ∑ j ∈ Finset.range (κ+1), (n.choose j : ℝ)*3^j := by
  have h : (∑ t ∈ Finset.Ico 1 w, a t • E (L+t)).rank ≤
      ∑ j ∈ Finset.range (κ+1), n.choose j * 3^j := by
    refine (rank_weighted_sum _ a (fun t => E (L+t))).trans ?_
    calc
      ∑ t ∈ Finset.Ico 1 w, (E (L+t)).rank ≤
          ∑ t ∈ Finset.Ico 1 w, n.choose (L+t) * 3^(L+t) :=
        Finset.sum_le_sum fun t ht => hE _ (by have := (Finset.mem_Ico.mp ht).2; omega)
      _ ≤ ∑ j ∈ Finset.range (κ+1), n.choose j * 3^j := by
        rw [Finset.sum_Ico_add (fun j => n.choose j * 3^j) 1 w L]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hj).2; omega))
          (fun j _ _ => Nat.zero_le _)
  exact_mod_cast h

run_cmd do
  for result in #[``schur_weighted_window, ``schur_window_rank] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
