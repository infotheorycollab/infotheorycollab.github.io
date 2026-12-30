import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.MaskMoments

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

private theorem run_fold_offset (l : List Bool) (c : ℕ) (s : Option Bool) :
    (l.foldl appendSpeaker (c,s)).1 = c + (l.foldl appendSpeaker (0,s)).1 := by
  induction l generalizing c s with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, appendSpeaker, zero_add]
    rw [ih, ih (if s = some a then 0 else 1), Nat.add_assoc]

private theorem run_edit (l r : List Bool) (a : Bool) :
    |(runCount (l ++ a :: r) : ℝ) - (runCount (l ++ r) : ℝ)| ≤ 2 := by
  unfold runCount runState
  simp only [List.foldl_append]
  rcases h : l.foldl appendSpeaker (0, none) with ⟨n,prev⟩
  cases r with
  | nil =>
    simp only [List.foldl_cons, List.foldl_nil, appendSpeaker]
    split <;> push_cast <;> simp
  | cons b r =>
    simp only [List.foldl_cons, appendSpeaker]
    rw [run_fold_offset, run_fold_offset r (_ + _) (some b)]
    simp only [Option.some.injEq]
    push_cast
    split <;> split <;> split <;> norm_num <;> ring_nf <;> norm_num

private theorem delivered_edit {n : ℕ} (s e e' : Fin n → Bool) (i : Fin n)
    (h : ∀ j, j ≠ i → e j = e' j) :
    deliveredSpeakers s e = deliveredSpeakers s e' ∨
      ∃ l r, (deliveredSpeakers s e = l ++ s i :: r ∧ deliveredSpeakers s e' = l ++ r) ∨
        (deliveredSpeakers s e' = l ++ s i :: r ∧ deliveredSpeakers s e = l ++ r) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have de (u : Fin (n+1) → Bool) :
        deliveredSpeakers s u = deliveredSpeakers (Fin.init s) (Fin.init u) ++
          if u (Fin.last n) then [] else [s (Fin.last n)] := by
      conv_lhs => rw [← Fin.snoc_init_self s, ← Fin.snoc_init_self u, delivered_snoc]
    revert h
    refine Fin.lastCases ?_ (fun k => ?_) i
    · intro h
      have he : Fin.init e = Fin.init e' := funext fun j => h _ (Fin.castSucc_ne_last j)
      rw [de, de e', he]
      cases h₁ : e (Fin.last n) <;> cases h₂ : e' (Fin.last n)
      · exact Or.inl (by simp [h₁, h₂])
      · exact Or.inr ⟨deliveredSpeakers (Fin.init s) (Fin.init e'), [],
          Or.inl (by simp [h₁, h₂])⟩
      · exact Or.inr ⟨deliveredSpeakers (Fin.init s) (Fin.init e'), [],
          Or.inr (by simp [h₁, h₂])⟩
      · exact Or.inl (by simp [h₁, h₂])
    · intro h
      have he := h (Fin.last n) (Fin.castSucc_ne_last k).symm
      have hinit (j : Fin n) (hj : j ≠ k) : Fin.init e j = Fin.init e' j :=
        h j.castSucc (fun hm => hj (Fin.castSucc_injective _ hm))
      rw [de, de e', he]
      let tail := if e' (Fin.last n) then [] else [s (Fin.last n)]
      rcases ih (Fin.init s) (Fin.init e) (Fin.init e') k hinit with heq | ⟨l,r,hr | hr⟩
      · exact Or.inl (congrArg (· ++ tail) heq)
      · refine Or.inr ⟨l, r ++ tail, Or.inl ?_⟩
        rw [hr.1, hr.2]
        simp [List.append_assoc, tail, show Fin.init s k = s k.castSucc from rfl]
      · refine Or.inr ⟨l, r ++ tail, Or.inr ?_⟩
        rw [hr.1, hr.2]
        simp [List.append_assoc, tail, show Fin.init s k = s k.castSucc from rfl]

theorem runCount_boundedDifferences {n : ℕ} (s : Fin n → Bool) :
    maskBoundedDifferences (fun e => (runCount (deliveredSpeakers s e) : ℝ)) 2 := by
  intro i e e' he
  change |(runCount (deliveredSpeakers s e) : ℝ) -
    (runCount (deliveredSpeakers s e') : ℝ)| ≤ 2
  rcases delivered_edit s e e' i he with h | ⟨l,r,h | h⟩
  · rw [h, sub_self, abs_zero]
    norm_num
  · rw [h.1, h.2]
    exact run_edit l r (s i)
  · rw [h.1, h.2, abs_sub_comm]
    exact run_edit l r (s i)

theorem runCount_variance {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (s : Fin n → Bool) :
    maskVariance ε hε hε' (fun e => (runCount (deliveredSpeakers s e) : ℝ)) ≤ 4*n := by
  apply (maskVariance_bounded (d := 2) (by norm_num) _ (runCount_boundedDifferences s)).trans_eq
  ring

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
