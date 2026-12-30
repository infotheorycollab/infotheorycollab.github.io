import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixedPrefixes
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SpectralIdentity

/-! A finite exact gate-count formula for canonical Reed–Muller prefix pruning. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Integer orders include the two pure endpoints, the empty code and the full code. -/
def reedMullerPruningPredicate {m : ℕ} (r : ℤ) (w : Word m) : Prop :=
  (wordWeight w : ℤ) ≤ r

private theorem pruning_weight_cons {m : ℕ} (b : Bool) (w : Word m) :
    wordWeight (Fin.cons b w) = (if b then 1 else 0) + wordWeight w := by
  unfold wordWeight
  rw [Fin.sum_univ_succ]
  rfl

private theorem pruning_weight_le {m : ℕ} (w : Word m) :
    wordWeight w ≤ m := by
  unfold wordWeight
  calc
    _ ≤ ∑ _i : Fin m, (1 : ℕ) := Finset.sum_le_sum fun i _ => by cases w i <;> simp
    _ = m := by simp

private theorem pruning_weight_append {s t : ℕ} (w : Word s) (v : Word t) :
    wordWeight (joinWords s t (w, v)) = wordWeight w + wordWeight v := by
  change (∑ i : Fin (s + t), if Fin.append w v i then 1 else 0) = _
  rw [Fin.sum_univ_add]
  simp [wordWeight]

/-- A prefix is mixed exactly when the all-zero completion is selected
and the all-one completion is unselected. -/
theorem reedMullerPruning_mixed_iff {s t : ℕ} (w : Word s) (r : ℕ) :
    MixedPrefix (reedMullerPruningPredicate (m := s + t) (r : ℤ))
        (Nat.le_add_right s t) w ↔ wordWeight w ≤ r ∧ r < wordWeight w + t := by
  rw [mixedPrefix_suffix]
  simp only [suffixSlice, reedMullerPruningPredicate, pruning_weight_append, Int.ofNat_le]
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have ht := pruning_weight_le v
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨fun _ => false, ?_⟩, ⟨fun _ => true, ?_⟩⟩
    · simpa [wordWeight] using hlo
    · simpa [wordWeight] using Nat.not_le.mpr hhi

private theorem pruning_weight_sum (m : ℕ) :
    2 * (∑ w : Word m, (wordWeight w : ℤ)) = (m : ℤ) * 2 ^ m := by
  induction m with
  | zero =>
    simp [wordWeight]
  | succ m ih =>
    rw [← (headWords m).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    change 2 * ((∑ w, (wordWeight (Fin.cons true w) : ℤ)) +
      ∑ w, (wordWeight (Fin.cons false w) : ℤ)) = _
    simp only [pruning_weight_cons, Bool.false_eq_true, ite_false, zero_add, ite_true,
      Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_one, Nat.cast_succ, pow_succ]
    linear_combination 2 * ih

private theorem pruning_weight_absolute_left (m : ℕ) :
    (∑ w : Word m, |2 * (wordWeight w : ℤ) - (2 * (-1 : ℤ) + 1)|) =
      ((m : ℤ) + 1) * 2 ^ m := by
  have h (w : Word m) : 0 ≤ 2 * (wordWeight w : ℤ) - (2 * (-1 : ℤ) + 1) := by
    have hw : 0 ≤ (wordWeight w : ℤ) := by positivity
    omega
  simp only [abs_of_nonneg (h _)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [pruning_weight_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem pruning_weight_absolute_right (m : ℕ) :
    (∑ w : Word m, |2 * (wordWeight w : ℤ) - (2 * (m : ℤ) + 1)|) =
      ((m : ℤ) + 1) * 2 ^ m := by
  have h (w : Word m) : 2 * (wordWeight w : ℤ) - (2 * (m : ℤ) + 1) ≤ 0 := by
    have hw : (wordWeight w : ℤ) ≤ m := by exact_mod_cast pruning_weight_le w
    omega
  simp only [abs_of_nonpos (h _), neg_sub]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [pruning_weight_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- The pruned encoder's normalized gate deficit equals the mean absolute
deviation of twice the terminal weight from the odd threshold, minus one. -/
theorem reedMullerPruning_exact_gates (m : ℕ) (r : ℤ) (hr₀ : -1 ≤ r) (hr₁ : r ≤ m) :
    ((PrunedCircuit.compile m (reedMullerPruningPredicate r)).gates : ℤ) +
      (∑ w : Word m, |2 * (wordWeight w : ℤ) - (2 * r + 1)|) =
      ((m : ℤ) + 1) * 2 ^ m := by
  classical
  induction m generalizing r with
  | zero =>
    have he : r = -1 ∨ r = 0 := by omega
    rcases he with rfl | rfl
    · rw [pruning_weight_absolute_left]
      simp [PrunedCircuit.compile, PrunedCircuit.gates, reedMullerPruningPredicate, wordWeight]
    · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, pruning_weight_absolute_right]
      simp [PrunedCircuit.compile, PrunedCircuit.gates, reedMullerPruningPredicate, wordWeight]
  | succ m ih =>
    by_cases htop : r = ((m + 1 : ℕ) : ℤ)
    · subst r
      have hall (w : Word (m + 1)) : reedMullerPruningPredicate (↑m + 1 : ℤ) w := by
        change (wordWeight w : ℤ) ≤ (m : ℤ) + 1
        exact_mod_cast pruning_weight_le w
      rw [pruning_weight_absolute_right]
      simp [PrunedCircuit.compile, PrunedCircuit.gates, hall]
    by_cases hbottom : r = -1
    · subst r
      have hnone (w : Word (m + 1)) : ¬reedMullerPruningPredicate (-1) w := by
        unfold reedMullerPruningPredicate
        omega
      rw [pruning_weight_absolute_left]
      simp [PrunedCircuit.compile, PrunedCircuit.gates, hnone]
    · have hleft := ih r (by omega) (by omega)
      have hright := ih (r - 1) (by omega) (by omega)
      have hnotall : ¬∀ w : Word (m + 1), reedMullerPruningPredicate r w := by
        intro h
        have hw := h (fun _ => true)
        simp [reedMullerPruningPredicate, wordWeight] at hw
        omega
      have hnotnone : ¬∀ w : Word (m + 1), ¬reedMullerPruningPredicate r w := by
        intro h
        have hw := h (fun _ => false)
        simp [reedMullerPruningPredicate, wordWeight] at hw
        omega
      have hslice₀ : headSlice (reedMullerPruningPredicate r) false =
          @reedMullerPruningPredicate m r := by
        funext w
        simp [headSlice, reedMullerPruningPredicate, pruning_weight_cons]
      have hslice₁ : headSlice (reedMullerPruningPredicate r) true =
          @reedMullerPruningPredicate m (r - 1) := by
        funext w
        apply propext
        simp only [headSlice, reedMullerPruningPredicate, pruning_weight_cons,
          ite_true, Nat.cast_add, Nat.cast_one]
        omega
      have habs : (∑ w : Word (m + 1), |2 * (wordWeight w : ℤ) - (2 * r + 1)|) =
          (∑ w : Word m, |2 * (wordWeight w : ℤ) - (2 * r + 1)|) +
          ∑ w : Word m, |2 * (wordWeight w : ℤ) - (2 * (r - 1) + 1)| := by
        rw [← (headWords m).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
        refine (add_comm _ _).trans ?_
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl
          intro w _
          simp [headWords, pruning_weight_cons]
        · apply Finset.sum_congr rfl
          intro w _
          congr 1
          simp only [headWords, Fin.consEquiv_apply, pruning_weight_cons, ite_true,
            Nat.cast_add, Nat.cast_one]
          ring
      rw [habs]
      simp only [PrunedCircuit.compile, ite_eq_right hnotall, ite_eq_right hnotnone,
        hslice₀, hslice₁, PrunedCircuit.gates, two_head_gate_layers, Nat.cast_add,
        Nat.cast_succ, pow_succ]
      push_cast
      linear_combination hleft + hright

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
