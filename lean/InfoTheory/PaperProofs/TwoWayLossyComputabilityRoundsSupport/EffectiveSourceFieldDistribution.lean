import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic

/-! # Distribute framed source words to a fixed set of stacks -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceFieldDistribution

open StateTransition Turing

abbrev Track (n : ℕ) := Fin n ⊕ Bool
abbrev Phase (n : ℕ) := Fin (n + 1) ⊕ Fin n

abbrev Alphabet {n : ℕ} : Track n → Type
  | .inl _ | .inr true => Bool
  | .inr false => Option Bool

private abbrev Local := Option (Option Bool)
private abbrev Command (n : ℕ) := TM2.Stmt (Alphabet (n := n)) (Phase n) Local

private def go {n : ℕ} (l : Phase n) : Command n :=
  .load (fun _ => none) (.goto (fun _ => l))

private def instructions {n : ℕ} : Phase n → Command n
  | .inl i =>
      if h : i.val < n then
        .pop (.inr false) (fun _ x => x)
          (.branch Option.isNone (.load (fun _ => none) .halt)
            (.branch (fun s => (s.getD none).isNone) (go (.inr ⟨i.val, h⟩))
              (.push (.inr true) (fun s => (s.getD none).getD false) (go (.inl i)))))
      else .halt
  | .inr i => .pop (.inr true) (fun _ bit => bit.map some)
      (.branch Option.isNone (go (.inl i.succ))
        (.push (.inl i) (fun s => (s.getD none).getD false) (go (.inr i))))

/-- A fixed alphabet-size producer can allocate a dedicated stack for
each incoming word. Slot indices are finite labels in this machine. -/
def machine (n : ℕ) : FinTM2 where
  K := Track n
  k₀ := .inr false
  k₁ := .inr false
  Γ := Alphabet
  Λ := Phase n
  main := .inl 0
  σ := Local
  initialState := none
  m := instructions

/-- The framing input alphabet is also the unit transfer alphabet. Later
stages read the installed word stacks from the ending configuration. -/
def auxiliary (n : ℕ) : TM2ComputableAux (Option Bool) (Option Bool) where
  tm := machine n
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem finiteAlphabet (n : ℕ) (k : (machine n).K) : Finite ((machine n).Γ k) := by
  change Finite (Alphabet k)
  rcases k with i | (_ | _) <;> infer_instance

private def tapes {n : ℕ} (input : List (Option Bool)) (scratch : List Bool)
    (words : Fin n → List Bool) : ∀ k : Track n, List (Alphabet k)
  | .inl j => words j
  | .inr false => input
  | .inr true => scratch

def config {n : ℕ} (phase : Option (Phase n)) (input : List (Option Bool)) (scratch : List Bool)
    (words : Fin n → List Bool) : (machine n).Cfg where
  l := phase
  var := none
  stk := tapes input scratch words

@[simp] theorem initial (n : ℕ) (input : List (Option Bool)) :
    initList (machine n) input = config (some (.inl 0)) input [] (fun _ : Fin n => []) := by
  unfold initList config
  congr 1
  funext k
  rcases k with j | (_ | _) <;> rfl

/-- The final configuration retains each payload on its own dedicated stack. -/
def installed {n : ℕ} (words : Fin n → List Bool) : (machine n).Cfg :=
  config none [] [] words

@[simp] theorem installed_word {n : ℕ} (words : Fin n → List Bool) (i : Fin n) :
    (installed words).stk (.inl i) = words i := rfl

attribute [local simp] machine config instructions go TM2.step TM2.stepAux

private theorem step_scan_bit {n : ℕ} (i : Fin (n + 1)) (hi : i.val < n)
    (b : Bool) (input : List (Option Bool)) (s : List Bool) (w : Fin n → List Bool) :
    (machine n).step (config (some (.inl i)) (some b :: input) s w) =
      some (config (some (.inl i)) input (b :: s) w) := by
  simp [hi, tapes]
  congr 2
  funext k
  rcases k with j | (_ | _) <;> simp [Function.update, tapes]

private theorem step_scan_end {n : ℕ} (i : Fin (n + 1)) (hi : i.val < n)
    (input : List (Option Bool)) (s : List Bool) (w : Fin n → List Bool) :
    (machine n).step (config (some (.inl i)) (none :: input) s w) =
      some (config (some (.inr ⟨i.val, hi⟩)) input s w) := by
  simp [hi, tapes]
  congr 2
  funext k
  rcases k with j | (_ | _) <;> simp [Function.update, tapes]

private theorem step_store_bit {n : ℕ} (i : Fin n) (b : Bool)
    (input : List (Option Bool)) (s : List Bool) (w : Fin n → List Bool) :
    (machine n).step (config (some (.inr i)) input (b :: s) w) =
      some (config (some (.inr i)) input s (Function.update w i (b :: w i))) := by
  simp [tapes]
  congr 2
  funext k
  rcases k with j | (_ | _)
  · by_cases h : j = i
    · subst j
      simp [Function.update, tapes]
    · simp [Function.update, tapes, h]
  all_goals simp [Function.update, tapes]

private theorem step_store_end {n : ℕ} (i : Fin n) (input : List (Option Bool)) (w : Fin n → List Bool) :
    (machine n).step (config (some (.inr i)) input [] w) =
      some (config (some (.inl i.succ)) input [] w) := by
  simp [tapes]
  congr 2
  funext k
  rcases k with j | (_ | _) <;> simp [Function.update, tapes]

private theorem step_done {n : ℕ} (i : Fin (n + 1)) (hi : n ≤ i.val) (w : Fin n → List Bool) :
    (machine n).step (config (some (.inl i)) [] [] w) = some (installed w) := by
  simp [Nat.not_lt.mpr hi, installed]
  rfl

private def before {n : ℕ} {a b c : (machine n).Cfg} {t : ℕ}
    (h : (machine n).step a = some b) (run : EvalsToInTime (machine n).step b (some c) t) :
    EvalsToInTime (machine n).step a (some c) (t + 1) :=
  EvalsToInTime.trans (machine n).step 1 t a b (some c) ⟨⟨1, h⟩, le_rfl⟩ run

private def scanWord {n : ℕ} (i : Fin (n + 1)) (hi : i.val < n) (word : List Bool)
    (input : List (Option Bool)) (s : List Bool) (w : Fin n → List Bool) :
    EvalsToInTime (machine n).step
      (config (some (.inl i)) (word.map some ++ none :: input) s w)
      (some (config (some (.inr ⟨i.val, hi⟩)) input (word.reverse ++ s) w))
      (word.length + 1) := by
  induction word generalizing s with
  | nil => exact ⟨⟨1, step_scan_end i hi input s w⟩, le_rfl⟩
  | cons b word ih =>
    simpa only [List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, List.length_cons] using
      before (step_scan_bit i hi b (word.map some ++ none :: input) s w) (ih (b :: s))

private def storeWord {n : ℕ} (i : Fin n) (scratch : List Bool)
    (input : List (Option Bool)) (w : Fin n → List Bool) :
    EvalsToInTime (machine n).step (config (some (.inr i)) input scratch w)
      (some (config (some (.inl i.succ)) input [] (Function.update w i (scratch.reverse ++ w i))))
      (scratch.length + 1) := by
  induction scratch generalizing w with
  | nil =>
    simpa only [List.reverse_nil, List.nil_append, Function.update_eq_self, List.length_nil, Nat.zero_add] using
      (show EvalsToInTime (machine n).step (config (some (.inr i)) input [] w)
        (some (config (some (.inl i.succ)) input [] w)) 1 from ⟨⟨1, step_store_end i input w⟩, le_rfl⟩)
  | cons b scratch ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append,
      Function.update_self, Function.update_idem, List.length_cons] using
      before (step_store_bit i b input scratch w) (ih (Function.update w i (b :: w i)))

/-- Frame a sequence of bit words using a separate end marker. -/
def frames (words : List (List Bool)) : List (Option Bool) :=
  words.flatMap fun word => word.map some ++ [none]

private def partialWords {n : ℕ} (atCount : ℕ) (words : Fin n → List Bool) : Fin n → List Bool :=
  fun j => if j.val < atCount then words j else []

private theorem partialWords_next {n i : ℕ} (hi : i < n) (w : Fin n → List Bool) :
    Function.update (partialWords i w) ⟨i, hi⟩ (w ⟨i, hi⟩) = partialWords (i + 1) w := by
  funext j
  by_cases h : j = ⟨i, hi⟩
  · subst j
    simp [partialWords]
  · have hv : j.val ≠ i := fun he => h (Fin.ext he)
    have ht : j.val < i + 1 ↔ j.val < i := by omega
    simp [Function.update_of_ne h, partialWords, ht]

private def runFrom {n : ℕ} (i : ℕ) (hi : i ≤ n) (w : Fin n → List Bool) :
    let todo := frames ((List.ofFn w).drop i)
    EvalsToInTime (machine n).step
      (config (some (.inl ⟨i, Nat.lt_succ_of_le hi⟩)) todo [] (partialWords i w))
      (some (installed w)) (2 * todo.length + 1) := by
  by_cases h : i < n
  · let j : Fin n := ⟨i, h⟩
    let tail := frames ((List.ofFn w).drop (i + 1))
    have hdrop : (List.ofFn w).drop i = w j :: (List.ofFn w).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa : i < (List.ofFn w).length), List.getElem_ofFn]
    have hread := scanWord (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)) h (w j) tail [] (partialWords i w)
    have hwrite := storeWord j (w j).reverse tail (partialWords i w)
    simp only [List.append_nil] at hread
    have hblank : partialWords i w j = [] := by simp [partialWords, j]
    simp only [List.reverse_reverse, List.length_reverse, hblank, List.append_nil] at hwrite
    rw [partialWords_next h w] at hwrite
    have hstep := EvalsToInTime.trans (machine n).step _ _ _ _ _ hread hwrite
    have hrest := runFrom (i + 1) (Nat.succ_le_of_lt h) w
    have hrun := EvalsToInTime.trans (machine n).step _ _ _ _ _ hstep hrest
    have htime : 2 * tail.length + 1 + ((w j).length + 1 + ((w j).length + 1)) =
        2 * (frames ((List.ofFn w).drop i)).length + 1 := by
      rw [hdrop]
      simp only [frames, List.flatMap_cons, List.length_append, List.length_map, List.length_singleton, tail]
      omega
    rw [htime] at hrun
    simpa only [hdrop, frames, List.flatMap_cons, List.append_assoc, List.singleton_append, tail] using hrun
  · have he : i = n := by omega
    subst i
    have hdrop : (List.ofFn w).drop n = [] := by simp
    have hp : partialWords n w = w := by
      funext j
      simp [partialWords, j.isLt]
    rw [hdrop]
    simp only [frames, List.flatMap_nil, List.length_nil, Nat.mul_zero, Nat.zero_add, hp]
    exact ⟨⟨1, step_done _ (le_refl n) w⟩, le_rfl⟩
termination_by n - i
decreasing_by omega

/-- Starting with the framed source words, the machine installs the exact
little-endian word on each dedicated stack in linear time. -/
def installInTime {n : ℕ} (words : Fin n → List Bool) :
    let input := frames (List.ofFn words)
    EvalsToInTime (machine n).step (initList (machine n) input)
      (some (installed words)) (2 * input.length + 1) := by
  dsimp only
  rw [initial]
  have hEmpty : partialWords 0 words = fun _ => [] := by
    funext j
    simp [partialWords]
  have hZero : (⟨0, Nat.lt_succ_of_le (Nat.zero_le n)⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
  simpa only [List.drop_zero, hEmpty, hZero] using runFrom 0 (Nat.zero_le n) words

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceFieldDistribution
