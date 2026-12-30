import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTransducerComposition

/-! # Clear the reducer scratch fields while preserving the exact output -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCleanup

open StateTransition Turing TimedTransducer

abbrev Label (n : ℕ) := Fin (n + 1)

private def advance {n : ℕ} (i : Label n) : Label n :=
  ⟨min (i.val + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

private def go {K : Type} {Γ : K → Type} {n : ℕ} (i : Label n) : TM2.Stmt Γ (Label n) Bool :=
  .load (fun _ => false) (.goto (fun _ => i))

/-- Clear the specified tapes in order. A label recognizes an empty tape in the
same step that advances to the next one. -/
def program {K : Type} {Γ : K → Type} (keys : List K) (i : Label keys.length) :
    TM2.Stmt Γ (Label keys.length) Bool :=
  match keys[i.val]? with
  | some k => .pop k (fun _ symbol => symbol.isSome) (.branch id (go i) (go (advance i)))
  | none => .halt

def configuration {K : Type} {Γ : K → Type} {n : ℕ} (i : Option (Label n))
    (t : ∀ k, List (Γ k)) : TM2.Cfg Γ (Label n) Bool :=
  ⟨i, false, t⟩

def clearTapes {K : Type} [DecidableEq K] {Γ : K → Type}
    (keys : List K) (t : ∀ k, List (Γ k)) : ∀ k, List (Γ k) :=
  keys.foldl (fun t k => Function.update t k []) t

theorem clearTapes_apply {K : Type} [DecidableEq K] {Γ : K → Type}
    (keys : List K) (t : ∀ k, List (Γ k)) (k : K) :
    clearTapes keys t k = if k ∈ keys then [] else t k := by
  induction keys generalizing t with
  | nil => simp [clearTapes]
  | cons key keys ih =>
    simp only [clearTapes, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases hk : k = key
    · subst key
      simp [Function.update]
    · simp [List.mem_cons, Function.update, hk]

private theorem clearBit {K : Type} [DecidableEq K] {Γ : K → Type}
    (keys : List K) (i : Label keys.length) {k : K} (hkey : keys[i.val]? = some k)
    (t : ∀ j, List (Γ j)) (b : Γ k) (bits : List (Γ k)) :
    TM2.step (program keys) (configuration (some i) (Function.update t k (b :: bits))) =
      some (configuration (some i) (Function.update t k bits)) := by
  simp [configuration, TM2.step, program, hkey, go, Function.update_idem]

private theorem clearEnd {K : Type} [DecidableEq K] {Γ : K → Type}
    (keys : List K) (i : Label keys.length) {k : K} (hkey : keys[i.val]? = some k)
    (t : ∀ j, List (Γ j)) :
    TM2.step (program keys) (configuration (some i) (Function.update t k [])) =
      some (configuration (some (advance i)) (Function.update t k [])) := by
  simp [configuration, TM2.step, program, hkey, go, Function.update_idem]

private def clearOneInTime {K : Type} [DecidableEq K] {Γ : K → Type}
    (keys : List K) (i : Label keys.length) {k : K} (hkey : keys[i.val]? = some k)
    (t : ∀ j, List (Γ j)) (bits : List (Γ k)) :
    EvalsToInTime (TM2.step (program keys)) (configuration (some i) (Function.update t k bits))
      (some (configuration (some (advance i)) (Function.update t k []))) (bits.length + 1) := by
  induction bits with
  | nil => exact oneStep (clearEnd keys i hkey t)
  | cons b bits ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (bits.length + 1)] using
      thenRun (oneStep (clearBit keys i hkey t b bits)) ih

private def clearFromInTime {K : Type} [DecidableEq K] {Γ : K → Type}
    (keys : List K) (i : ℕ) (hi : i ≤ keys.length) (t : ∀ j, List (Γ j)) (B : ℕ)
    (hWidth : ∀ k ∈ keys.drop i, (t k).length ≤ B) :
    EvalsToInTime (TM2.step (program keys)) (configuration (some ⟨i, Nat.lt_succ_of_le hi⟩) t)
      (some (configuration none (clearTapes (keys.drop i) t))) ((keys.length - i) * (B + 1) + 1) := by
  by_cases h : i < keys.length
  · let k := keys[i]
    let index : Label keys.length := ⟨i, Nat.lt_succ_of_le hi⟩
    have hget : keys[index.val]? = some k := List.getElem?_eq_getElem h
    have hnext : advance index = ⟨i + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt h)⟩ := by
      apply Fin.ext
      exact min_eq_left (Nat.succ_le_of_lt h)
    have hdrop : keys.drop i = k :: keys.drop (i + 1) := List.drop_eq_getElem_cons h
    have hB : (t k).length ≤ B := hWidth k (by rw [hdrop]; exact List.mem_cons_self)
    have run := clearOneInTime keys index hget t (t k)
    rw [hnext, Function.update_eq_self] at run
    have hNext : ∀ j ∈ keys.drop (i + 1), ((Function.update t k []) j).length ≤ B := by
      intro j hj
      by_cases he : j = k
      · subst j
        simp
      · rw [Function.update_of_ne he]
        exact hWidth j (by rw [hdrop]; exact List.mem_cons_of_mem _ hj)
    have rest := clearFromInTime keys (i + 1) (Nat.succ_le_of_lt h) (Function.update t k []) B hNext
    have linked := thenRun run rest
    rw [hdrop, clearTapes, List.foldl_cons]
    refine enlargeTime linked ?_
    have hLen : keys.length - i = keys.length - (i + 1) + 1 := by omega
    rw [hLen, Nat.add_mul, Nat.one_mul]
    omega
  · have he : i = keys.length := by omega
    subst i
    simp only [List.drop_length, clearTapes, List.foldl_nil, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
    exact oneStep (by simp [configuration, TM2.step, program])
termination_by keys.length - i

/-- Clear a fixed finite list of field tapes and halt, preserving the output tape
when it is outside that list. The bound includes the terminal halt. -/
def clearInTime {K : Type} [DecidableEq K] {Γ : K → Type} (keys : List K)
    (t : ∀ j, List (Γ j)) (B : ℕ) (hWidth : ∀ k ∈ keys, (t k).length ≤ B) :
    EvalsToInTime (TM2.step (program keys))
      (configuration (some ⟨0, Nat.zero_lt_succ _⟩) t)
      (some (configuration none (clearTapes keys t))) (keys.length * (B + 1) + 1) := by
  simpa only [List.drop_zero, Nat.sub_zero] using
    clearFromInTime keys 0 (Nat.zero_le _) t B (by simpa only [List.drop_zero] using hWidth)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCleanup
