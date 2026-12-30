import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelPruningCircuit

/-! Counting the actual mixed nodes at every depth of a general-kernel tree. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

def kernelInitialWord {l s m : ℕ} (h : s ≤ m) (w : KernelWord l s) (v : KernelWord l m) : Prop :=
  ∀ i : Fin s, v (i.castLE h) = w i

def kernelMixedPrefix {l s m : ℕ} (p : KernelWord l m → Prop) (h : s ≤ m) (w : KernelWord l s) : Prop :=
  (∃ v, kernelInitialWord h w v ∧ p v) ∧ (∃ v, kernelInitialWord h w v ∧ ¬p v)

/-- Number of mixed prefixes at depth s in the actual selected word set. -/
noncomputable def kernelMixedCount {l m : ℕ} (p : KernelWord l m → Prop) (s : ℕ) : ℕ := by
  classical
  exact if h : s ≤ m then ∑ w : KernelWord l s, if kernelMixedPrefix p h w then 1 else 0 else 0

theorem kernelMixedCount_eq_filter {l m s : ℕ} (p : KernelWord l m → Prop) (h : s ≤ m) :
    kernelMixedCount p s = (by
      classical
      exact (Finset.univ.filter (kernelMixedPrefix p h)).card) := by
  classical
  rw [kernelMixedCount, dite_eq_left h, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem kernelInitialWord_join {l s t : ℕ} (w : KernelWord l s) (a : KernelWord l s × KernelWord l t) :
    kernelInitialWord (Nat.le_add_right s t) w (kernelJoinWords l s t a) ↔ a.1 = w := by
  change (∀ i : Fin s, Fin.append a.1 a.2 (Fin.castAdd t i) = w i) ↔ a.1 = w
  simp only [Fin.append_left, funext_iff]

theorem kernelMixedPrefix_iff_suffix {l s t : ℕ} (p : KernelWord l (s + t) → Prop) (w : KernelWord l s) :
    kernelMixedPrefix p (Nat.le_add_right s t) w ↔
      (∃ v, p (kernelJoinWords l s t (w, v))) ∧ (∃ v, ¬p (kernelJoinWords l s t (w, v))) := by
  have h (q : KernelWord l (s + t) → Prop) :
      (∃ v, kernelInitialWord (Nat.le_add_right s t) w v ∧ q v) ↔ ∃ v, q (kernelJoinWords l s t (w, v)) := by
    constructor
    · rintro ⟨v, hv, hq⟩
      obtain ⟨⟨w', v'⟩, rfl⟩ := (kernelJoinWords l s t).surjective v
      have he := (kernelInitialWord_join w (w', v')).mp hv
      change w' = w at he
      subst w'
      exact ⟨v', hq⟩
    · rintro ⟨v, hv⟩
      exact ⟨kernelJoinWords l s t (w, v), (kernelInitialWord_join w (w, v)).mpr rfl, hv⟩
  exact (h p).and (h (fun v => ¬p v))

private theorem kernelInitialWord_cons {l s m : ℕ} (h : s + 1 ≤ m + 1) (a b : Fin l)
    (w : KernelWord l s) (v : KernelWord l m) :
    kernelInitialWord h (Fin.cons a w) (Fin.cons b v) ↔
      b = a ∧ kernelInitialWord (Nat.le_of_succ_le_succ h) w v := by
  have hzero : (0 : Fin (s + 1)).castLE h = (0 : Fin (m + 1)) := rfl
  have hsucc (i : Fin s) : i.succ.castLE h = (i.castLE (Nat.le_of_succ_le_succ h)).succ := by
    ext
    rfl
  simp [kernelInitialWord, Fin.forall_fin_succ, hzero, hsucc]

private theorem exists_kernelInitialWord_cons {l s m : ℕ} (h : s + 1 ≤ m + 1) (b : Fin l)
    (w : KernelWord l s) (p : KernelWord l (m + 1) → Prop) :
    (∃ v, kernelInitialWord h (Fin.cons b w) v ∧ p v) ↔
      ∃ v, kernelInitialWord (Nat.le_of_succ_le_succ h) w v ∧ kernelHeadSlice p b v := by
  constructor
  · rintro ⟨v, hv, hp⟩
    obtain ⟨⟨c, u⟩, rfl⟩ := (kernelHeadWords l m).surjective v
    change kernelInitialWord h (Fin.cons b w) (Fin.cons c u) at hv
    rcases (kernelInitialWord_cons h b c w u).mp hv with ⟨rfl, hu⟩
    exact ⟨u, hu, hp⟩
  · rintro ⟨v, hv, hp⟩
    exact ⟨Fin.cons b v, (kernelInitialWord_cons h b b w v).mpr ⟨rfl, hv⟩, hp⟩

private theorem kernelMixedPrefix_cons {l s m : ℕ} (h : s + 1 ≤ m + 1) (b : Fin l)
    (w : KernelWord l s) (p : KernelWord l (m + 1) → Prop) :
    kernelMixedPrefix p h (Fin.cons b w) ↔
      kernelMixedPrefix (kernelHeadSlice p b) (Nat.le_of_succ_le_succ h) w := by
  unfold kernelMixedPrefix
  rw [exists_kernelInitialWord_cons h b w p, exists_kernelInitialWord_cons h b w (fun v => ¬p v)]
  rfl

private theorem kernelMixedCount_succ {l m : ℕ} (p : KernelWord l (m + 1) → Prop) (s : ℕ) :
    kernelMixedCount p (s + 1) = ∑ b : Fin l, kernelMixedCount (kernelHeadSlice p b) s := by
  classical
  by_cases h : s ≤ m
  · simp only [kernelMixedCount, dite_eq_left h, dite_eq_left (Nat.succ_le_succ h)]
    rw [← (kernelHeadWords l s).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, kernelMixedPrefix_cons]
  · simp [kernelMixedCount, h]

private theorem kernelMixedCount_zero {l m : ℕ} (p : KernelWord l m → Prop) :
    kernelMixedCount p 0 = (by
      classical
      exact if (∃ v, p v) ∧ (∃ v, ¬p v) then 1 else 0) := by
  classical
  have h (w : KernelWord l 0) :
      kernelMixedPrefix p (Nat.zero_le m) w ↔ (∃ v, p v) ∧ (∃ v, ¬p v) := by
    have hmatch (v : KernelWord l m) : kernelInitialWord (Nat.zero_le m) w v := fun j => Fin.elim0 j
    simp [kernelMixedPrefix, hmatch]
  simp [kernelMixedCount, h]

private theorem kernelMixedCount_all {l m : ℕ} (p : KernelWord l m → Prop) (h : ∀ v, p v) (s : ℕ) :
    kernelMixedCount p s = 0 := by
  classical
  by_cases hs : s ≤ m <;> simp [kernelMixedCount, hs, kernelMixedPrefix, h]

private theorem kernelMixedCount_none {l m : ℕ} (p : KernelWord l m → Prop) (h : ∀ v, ¬p v) (s : ℕ) :
    kernelMixedCount p s = 0 := by
  classical
  by_cases hs : s ≤ m <;> simp [kernelMixedCount, hs, kernelMixedPrefix, h]

/-- A mixed prefix uses each kernel circuit once per suffix fiber. -/
theorem kernelPrunedOccurrences_eq_mixed_counts {l m : ℕ} (p : KernelWord l m → Prop) :
    kernelPrunedOccurrences l m p = ∑ j ∈ Finset.range m, l ^ (m - (j + 1)) * kernelMixedCount p j := by
  classical
  induction m with
  | zero => simp [kernelPrunedOccurrences]
  | succ m ih =>
    rw [kernelPrunedOccurrences]
    by_cases h : (∀ v, p v) ∨ (∀ v, ¬p v)
    · rw [ite_eq_left h]
      rcases h with hAll | hNone
      · simp [kernelMixedCount_all p hAll]
      · simp [kernelMixedCount_none p hNone]
    · have hYes : ∃ v, p v := by push Not at h; exact h.2
      have hNo : ∃ v, ¬p v := by push Not at h; exact h.1
      rw [ite_eq_right h, Finset.sum_range_succ', kernelMixedCount_zero, ite_eq_left ⟨hYes, hNo⟩]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, mul_one, ih, kernelMixedCount_succ, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range m)]
      exact add_comm _ _

/-- The manuscript's mixed-prefix count normalized by the kernel size. -/
theorem kernelPrunedOccurrences_eq_normalized_density {l m : ℕ} (hl : 0 < l) (p : KernelWord l m → Prop) :
    (kernelPrunedOccurrences l m p : ℝ) =
      (l : ℝ) ^ m / l * ∑ j ∈ Finset.range m, (kernelMixedCount p j : ℝ) / (l : ℝ) ^ j := by
  rw [kernelPrunedOccurrences_eq_mixed_counts, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
  have hl₀ : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hPow : (l : ℝ) ^ m = (l : ℝ) ^ (m - (j + 1)) * (l : ℝ) ^ j * l := by
    rw [mul_assoc, ← pow_succ, ← pow_add, Nat.sub_add_cancel hjm]
  rw [Nat.cast_mul, Nat.cast_pow, hPow]
  field_simp [hl₀]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
