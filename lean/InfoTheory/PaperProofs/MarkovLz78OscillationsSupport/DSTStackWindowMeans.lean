import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackMeans
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTIndependentThinning
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordPrefix
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordThinning

/-! Changing a finite stack's sample window leaves its score expectation unchanged. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

theorem weightedListMean_const {α : Type*} [Fintype α] (P : α → ℝ)
    (hMass : ∑ a, P a = 1) (m : ℕ) (c : ℝ) : weightedListMean P m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [weightedListMean, ih, ← Finset.sum_mul, hMass, one_mul]

theorem weightedListMean_add {α : Type*} [Fintype α] (P : α → ℝ) (m : ℕ)
    (F G : List α → ℝ) : weightedListMean P m (fun xs => F xs + G xs) =
      weightedListMean P m F + weightedListMean P m G := by
  induction m generalizing F G with
  | zero => rfl
  | succ m ih => simp only [weightedListMean, ih, mul_add, Finset.sum_add_distrib]

theorem weightedListMean_sum {α β : Type*} [Fintype α] [Fintype β] (P : α → ℝ) (m : ℕ)
    (F : β → List α → ℝ) : weightedListMean P m (fun xs => ∑ b, F b xs) =
      ∑ b, weightedListMean P m (F b) := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih => simp only [weightedListMean, ih, Finset.mul_sum]; exact Finset.sum_comm

theorem weightedListMean_congr_length {α : Type*} [Fintype α] (P : α → ℝ) (m : ℕ)
    {F G : List α → ℝ} (h : ∀ xs, xs.length = m → F xs = G xs) :
    weightedListMean P m F = weightedListMean P m G := by
  induction m generalizing F G with
  | zero => exact h [] rfl
  | succ m ih =>
    simp only [weightedListMean]
    refine Finset.sum_congr rfl fun a _ => congrArg (P a * ·) (ih fun xs hLen => ?_)
    exact h (a :: xs) (by simp [hLen])

theorem weightedListMean_congr_support {α : Type*} [Fintype α] (P : α → ℝ) (m : ℕ)
    {F G : List α → ℝ} (h : ∀ xs, (∀ x ∈ xs, P x ≠ 0) → F xs = G xs) :
    weightedListMean P m F = weightedListMean P m G := by
  induction m generalizing F G with
  | zero => exact h [] (by simp)
  | succ m ih =>
    simp only [weightedListMean]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : P a = 0
    · simp [ha]
    · refine congrArg (P a * ·) (ih fun xs hSupport => ?_)
      apply h (a :: xs)
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hSupport b hb

theorem weightedListMean_map_pmf {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (p : PMF α) (proj : α → β) (m : ℕ) (F : List β → ℝ) :
    weightedListMean (fun a => (p a).toReal) m (fun xs => F (xs.map proj)) =
      weightedListMean (fun b => (p.map proj b).toReal) m F := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    simp only [weightedListMean, List.map_cons]
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pmf_map_apply_real_eq_fiber, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]
    exact congrArg ((p a).toReal * ·) (ih (fun xs => F (b :: xs)))

/-- A word is extended past its sampled horizon by a fixed letter, which
has no effect when the horizon covers the finite observation window. -/
def padStackWord {s n : ℕ} (pad : Fin s) (w : Fin (n + 1) → Fin s) (r : ℕ) : Fin s :=
  if hr : r < n + 1 then w ⟨r, hr⟩ else pad

def stackScore {s : ℕ} (score : ℕ → Fin s → ℝ) (stack : List (ℕ → Fin s)) : ℝ :=
  ((dstStackObservations ∅ stack).map (fun p => score p.1 p.2)).sum

def stackWindowMean {s : ℕ} (M : PosMarkov s) (i pad : Fin s) (n m : ℕ)
    (score : ℕ → Fin s → ℝ) : ℝ :=
  weightedListMean (fun w => (markovWordPMF M n i w).toReal) m fun xs =>
    stackScore score (xs.map (padStackWord pad))

private theorem wordPrefix_marginal {s : ℕ} (M : PosMarkov s) (i : Fin s)
    {k n : ℕ} (h : k ≤ n) :
    (markovWordPMF M n i).map (fun w j => w (Fin.castLE (Nat.succ_le_succ h) j)) =
      markovWordPMF M k i := by
  have hCompose : (fun (w : Fin (n + 1) → Fin s) j =>
      w (Fin.castLE (Nat.succ_le_succ h) j)) ∘ Fin.cons i =
        Fin.cons i ∘ (fun (w : Fin n → Fin s) j => w (Fin.castLE h j)) := by
    funext w j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [markovWordPMF, PMF.map_comp, hCompose, ← PMF.map_comp, markovSuffixPMF_prefix,
    markovWordPMF]

/-- The exact expectation at any sufficient horizon equals the expectation
at the smallest sufficient horizon, regardless of padding. -/
theorem stackWindowMean_reduce {s : ℕ} (M : PosMarkov s) (i pad : Fin s)
    {m n : ℕ} (h : m ≤ n) (score : ℕ → Fin s → ℝ) :
    stackWindowMean M i pad n m score = stackWindowMean M i i m m score := by
  unfold stackWindowMean
  let proj : (Fin (n + 1) → Fin s) → (Fin (m + 1) → Fin s) :=
    fun w j => w (Fin.castLE (Nat.succ_le_succ h) j)
  have hMap := weightedListMean_map_pmf (markovWordPMF M n i) proj m fun xs =>
    stackScore score (xs.map (padStackWord i))
  rw [show (markovWordPMF M n i).map proj = markovWordPMF M m i from wordPrefix_marginal M i h] at hMap
  rw [← hMap]
  refine weightedListMean_congr_length _ _ fun xs hLen => ?_
  have hEq : List.Forall₂ (fun x y => ∀ r < m + 1, x r = y r)
      (xs.map (padStackWord pad)) ((xs.map proj).map (padStackWord i)) := by
    clear hLen
    induction xs with
    | nil => exact List.Forall₂.nil
    | cons w xs ih =>
      refine List.Forall₂.cons (fun r hr => ?_) ih
      have hr' : r < n + 1 := hr.trans_le (Nat.succ_le_succ h)
      simp [padStackWord, hr, hr', proj]
  unfold stackScore
  rw [dstStackObservations_eq_of_window _ _ _ (N := m + 1) (by simp [hLen]) hEq]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
