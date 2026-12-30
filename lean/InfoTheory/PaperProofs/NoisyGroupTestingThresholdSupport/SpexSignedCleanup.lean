import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedUpdate

/-! Robust exact recovery by simultaneous signed-score iteration. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {n T : ℕ}
variable {pool : Fin T → Finset (Fin n)} {b : Fin T → Bool}
variable {S E active : Finset (Fin n)} {D : ℕ} {c : ℚ} {η : ℝ}

def Separated (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (active S : Finset (Fin n)) (D : ℕ) (c : ℚ) (η : ℝ) : Prop :=
  ∀ i ∈ active,
    (i ∈ S → ((c:ℝ)+η)*D < signedCount pool b S i) ∧
    (i ∉ S → (signedCount pool b S i : ℝ) < ((c:ℝ)-η)*D)

/-- A misclassified item must share many incident tests with other current
errors. The argument holds simultaneously for every estimate. -/
theorem errors_subset (hs : Separated pool b active S D c η) (he : errors S E ⊆ active) :
    errors S (update pool b active D c E) ⊆
      active.filter fun i => η*D ≤ ((affected pool (errors S E) i).card : ℝ) := by
  intro i hi
  have ha : i ∈ active := by
    by_contra hn
    apply hn
    apply he
    simpa only [errors, update, mem_union, mem_sdiff, mem_filter, mem_univ, true_and, if_neg hn]
      using hi
  refine mem_filter.mpr ⟨ha, ?_⟩
  have habs : |(signedCount pool b S i : ℝ) - signedCount pool b E i| ≤
      ((affected pool (errors S E) i).card : ℝ) := by
    exact_mod_cast score_perturbation pool b S E i
  have hu : i ∈ update pool b active D c E ↔ (c:ℝ)*D < signedCount pool b E i := by
    simp only [update, mem_filter, mem_univ, true_and, if_pos ha]
    norm_cast
  simp only [errors, mem_union, mem_sdiff] at hi
  rcases hi with ⟨h,h'⟩ | ⟨h,h'⟩
  · have hneg := le_of_not_gt (mt hu.mpr h')
    linarith only [(hs i ha).1 h, (abs_le.mp habs).2, hneg]
  · linarith only [(hs i ha).2 h', (abs_le.mp habs).1, hu.mp h]

/-- The expansion hypothesis only concerns ordinary rows, independent of
their displayed signs. It is required only up to the initial error budget. -/
def Expands (pool : Fin T → Finset (Fin n)) (active : Finset (Fin n))
    (D budget : ℕ) (η : ℝ) : Prop :=
  ∀ M ⊆ active, M.card ≤ budget →
    3*(active.filter fun i => η*D ≤ ((affected pool M i).card : ℝ)).card ≤ M.card

theorem cleanup_step {budget : ℕ} (hs : Separated pool b active S D c η)
    (hx : Expands pool active D budget η)
    (he : errors S E ⊆ active) (hb : (errors S E).card ≤ budget) :
    errors S (update pool b active D c E) ⊆ active ∧
      3*(errors S (update pool b active D c E)).card ≤ (errors S E).card := by
  have h := errors_subset hs he
  exact ⟨h.trans (filter_subset _ _),
    (Nat.mul_le_mul_left 3 (card_le_card h)).trans (hx _ he hb)⟩

/-- Run a deterministic number of steps using only the observed bits and
the initializer. The same proof allows any r with n < 3^r. -/
theorem cleanup_exact {budget r : ℕ} (hs : Separated pool b active S D c η)
    (hx : Expands pool active D budget η)
    (he : errors S E ⊆ active) (hb : (errors S E).card ≤ budget) (hr : n < 3^r) :
    (update pool b active D c)^[r] E = S := by
  let step := update pool b active D c
  let M (j : ℕ) := errors S (step^[j] E)
  have bound (j : ℕ) :
      M j ⊆ active ∧ (M j).card ≤ budget ∧ 3^j*(M j).card ≤ (M 0).card := by
    induction j with
    | zero => exact ⟨he,hb,by simp⟩
    | succ j ih =>
      have h := cleanup_step hs hx ih.1 ih.2.1
      have hnext : M (j+1) = errors S (step (step^[j] E)) := by
        simp only [M, Function.iterate_succ_apply']
      rw [hnext]
      refine ⟨h.1, (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) (h.2.trans ih.2.1)), ?_⟩
      rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ h.2).trans ih.2.2
  have hc : (M 0).card ≤ n := by simpa using card_le_univ (M 0)
  have hz : (M r).card = 0 := by
    by_contra hn
    have hu := Nat.mul_le_mul_left (3^r) (Nat.one_le_iff_ne_zero.mpr hn)
    rw [mul_one] at hu
    exact hr.not_ge (hu.trans ((bound r).2.2.trans hc))
  have hm := card_eq_zero.mp hz
  apply Finset.ext
  intro i
  have hi : i ∉ M r := by simp [hm]
  simp only [M, step, errors, mem_union, mem_sdiff] at hi
  tauto

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``errors_subset, ``cleanup_step, ``cleanup_exact] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
