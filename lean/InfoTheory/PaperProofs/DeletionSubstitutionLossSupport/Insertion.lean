import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Site

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {n m : ℕ} {q : ℝ} (hq : q ∈ Interior)

noncomputable def marked (x u : Word n) (i : Fin n) (D : ℕ) :=
  if u i then localError (survivors x u) D (rank u i.val) else 0

include hq in
theorem insertion_average (l r : List Bool) (b : Bool) (D k : ℕ) :
    (1-q)*(q*window (l++r) b D k) +
      q*(q*window (l++(b::r)) b D k - localError (l++(b::r)) D l.length) ≤
    q * (1 + |(k:ℝ)-l.length|) := by
  have h1 := window_insert l r b D k
  have he : window (l++(b::r)) b D l.length = localError (l++(b::r)) D l.length := by
    rw [local_insert,window_append]
  have h2 := window_move (l++(b::r)) b D k l.length
  rw [he] at h2
  have hp := hq.1
  linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_pos.mpr hq.2).le hp.le),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg q),sq_nonneg q]

noncomputable def difference (q : ℝ) (x u : Word n) (i : Fin n) (D k : ℕ) :=
  q*window (survivors x u) (x i) D k - marked x u i D

theorem center_difference (x : Word n) (b : Bool) (z : Word m) (D k : ℕ) :
    ∑ w, (masks hq (n+1+m)).pmf w * difference q (joinSite x b z) w (center n m) D k ≤
      ∑ u, (masks hq n).pmf u * (q * (1 + |(k:ℝ)-count u|)) := by
  rw [site_expectation]
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ ((masks hq n).nonneg _)
  apply le_trans (b := ∑ v, (masks hq m).pmf v * (q*(1+|(k:ℝ)-count u|)))
  · apply Finset.sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_left _ ((masks hq m).nonneg _)
    have h := insertion_average hq (survivors x u) (survivors z v) b D k
    rw [length_survivors] at h
    simpa only [difference,marked,survivors_site,at_center,rank_center,if_true,
      Bool.false_eq_true,if_false,sub_zero] using h
  rw [← Finset.sum_mul,ProbDist.sum_one,one_mul]

theorem site_difference (x : Word n) (i : Fin n) (D k : ℕ) :
    ∑ w, (masks hq n).pmf w * difference q x w i D k ≤
      ∑ u, (masks hq i.val).pmf u * (q * (1 + |(k:ℝ)-count u|)) := by
  obtain ⟨i,hi⟩ := i
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n from hi)
  obtain ⟨⟨y,z⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) (i+1) m).surjective x
  obtain ⟨⟨l,r⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) i 1).surjective y
  obtain ⟨b,rfl⟩ : ∃ b, one b = r := ⟨r 0,by funext j; rw [Subsingleton.elim j 0]; rfl⟩
  exact center_difference hq l b z D k

run_cmd do
  for result in #[``insertion_average, ``center_difference, ``site_difference] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
