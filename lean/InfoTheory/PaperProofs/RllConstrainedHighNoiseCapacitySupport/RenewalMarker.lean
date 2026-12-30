import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalData

/-! Physical legality and marker detection for a full descriptor. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

variable {n L : ℕ} (x : Descriptor n L)

lemma renewal_first (i : ℕ) (hi : i < 4) : blockRead x i = false := by
  simp [blockRead,show i < 6 by omega,show i ≠ 4 by omega]

lemma renewal_last : blockRead x ((renewalBlocks n L).last x) = true := by
  simp [renewalBlocks,blockRead,show ¬ (n+1)*L+x.1.val+7 < 6 by omega]

lemma renewal_legal_step (hL : 3 ≤ L) (i : ℕ) :
    blockRead x i = true → blockRead x (i+1) = false := by
  have hd := (data_structure x.2 hL (i-6)).1
  simp only [blockRead]
  split_ifs <;> (try simp only [decide_eq_true_eq,decide_eq_false_iff_not]) <;>
    first | omega | rw [show i+1-6 = i-6+1 by omega]; exact hd

theorem renewal_marker (hL : 3 ≤ L) (i : ℕ)
    (hi : i+3 ≤ (renewalBlocks n L).last x) :
    (∀ j < 4, blockRead x (i+j) = false) ↔ i = 0 := by
  constructor
  · intro h
    by_contra hn
    by_cases he : i ≤ 4
    · have := h (4-i) (by omega)
      rw [show i+(4-i) = 4 by omega] at this
      simp [blockRead] at this
    let D := (n+1)*L+x.1.val
    change i+3 ≤ D+7 at hi
    have hh : i+3 < D+7 := by
      by_contra! hh
      have := h 3 (by decide)
      rw [show i+3 = (renewalBlocks n L).last x from le_antisymm hi hh,renewal_last] at this
      contradiction
    have hD : 3 ≤ D := by unfold D; rw [Nat.succ_mul]; omega
    let k := if i = 5 then 1 else 0
    have hk : i+k ≥ 6 ∧ i+k+2 < D+6 ∧ k ≤ 1 := by unfold k; split <;> omega
    have hz (j : ℕ) (hj : j ≤ 2) : dataBit L x.2 (i+k-6+j) = false := by
      have hj' := h (k+j) (by omega)
      rw [blockRead,ite_eq_right (show ¬ i+(k+j)<6 by omega),
        ite_eq_left (show i+(k+j)<(n+1)*L+x.1.val+6 by unfold D at *; omega),
        show i+(k+j)-6 = i+k-6+j by omega] at hj'
      exact hj'
    have h0 := (data_structure x.2 hL (i+k-6)).2 (hz 0 (by decide)) (hz 1 (by decide))
    rw [hz 2 (by decide)] at h0
    contradiction
  rintro rfl j hj
  rw [zero_add,renewal_first x j hj]

end
run_cmd do
  for result in #[``renewal_first, ``renewal_last, ``renewal_legal_step, ``renewal_marker] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
