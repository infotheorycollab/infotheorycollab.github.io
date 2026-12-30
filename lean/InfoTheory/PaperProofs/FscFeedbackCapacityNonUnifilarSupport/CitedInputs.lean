import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.OMinDefs

/-!
# Published theorems used as named hypotheses

* `WilkieTheorem`: A. J. Wilkie, *Model completeness results for expansions of the ordered field of
  real numbers by restricted Pfaffian functions and the exponential function*, J. Amer. Math. Soc. 9
  (1996), 1051–1094: the real exponential field is o-minimal.
* `RoteTheorem`: G. Rote, *Probabilistic finite automaton emptiness is undecidable for a fixed
  automaton*, MFCS 2025, LIPIcs 345, 86:1–86:18, Theorem 1(b) (strict acceptance).
-/

open FirstOrder Set

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

/-- Wilkie's theorem: the ordered real field with exponentiation is o-minimal. -/
def WilkieTheorem : Prop := OMinimal Lexp

/-- An instance of the conclusion: a definable half-line is a finite union of intervals. -/
theorem wilkie_instance (a : ℝ) : (univ : Set ℝ).Definable₁ Lexp (Set.Ioi a) ∧ IsFinUnion (Set.Ioi a) := by
  constructor
  · have h1 := (realExp_expands.lt).preimage_comp (![Sum.inr 0, Sum.inl 0] : Fin 2 → Fin 1 ⊕ Fin 1)
    have h2 : (univ : Set ℝ).Definable₁ Lexp {a} := Set.Definable.singleton_of_mem Lexp (mem_univ a)
    have h3 := h2.preimage_comp (![Sum.inr 0] : Fin 1 → Fin 1 ⊕ Fin 1)
    have h4 := (h1.inter h3).exists_of_finite
    unfold Set.Definable₁
    convert h4 using 1
    ext v
    constructor
    · intro hv; exact ⟨fun _ => a, hv, rfl⟩
    · rintro ⟨u, hu1, hu2⟩
      have hu2' : u 0 = a := hu2
      have hu1' : u 0 < v 0 := hu1
      rw [hu2'] at hu1'; exact hu1'
  · refine ⟨∅, {((a : EReal), ⊤)}, ?_⟩
    ext x
    simp

/-- The state law after reading the word `w` (in reading order) from the row vector `π`. -/
def readWord {m d : ℕ} (M : Fin m → Matrix (Fin d) (Fin d) ℚ) (π : Fin d → ℚ) (w : List (Fin m)) :
    Fin d → ℚ :=
  w.foldl (fun v j => Matrix.vecMul v (M j)) π

/-- The rational distribution with numerators `a` over their sum. -/
def ratDist {d : ℕ} (a : Fin d → ℕ) (i : Fin d) : ℚ := a i / ∑ k, (a k : ℚ)

/-- Rote's theorem: for six fixed positive doubly stochastic rational `7 × 7` matrices it is
undecidable, given a rational starting distribution, whether some word is accepted (state one) with
probability greater than `1/7`. -/
def RoteTheorem : Prop :=
  ∃ M : Fin 6 → Matrix (Fin 7) (Fin 7) ℚ,
    (∀ j s s', 0 < M j s s') ∧ (∀ j s, ∑ s', M j s s' = 1) ∧ (∀ j s', ∑ s, M j s s' = 1) ∧
    ¬ ComputablePred fun a : Fin 7 → ℕ =>
      0 < ∑ k, a k ∧ ∃ w : List (Fin 6), 1 / 7 < readWord M (ratDist a) w 0

/-- An instance of the objects in the cited statement: the uniform matrices are admissible, and with
them no word beats the cutpoint unless the starting distribution does. -/
theorem rote_instance : ∃ M : Fin 6 → Matrix (Fin 7) (Fin 7) ℚ,
    (∀ j s s', 0 < M j s s') ∧ (∀ j s, ∑ s', M j s s' = 1) ∧ (∀ j s', ∑ s, M j s s' = 1) ∧
    ∀ (a : Fin 7 → ℕ), 0 < ∑ k, a k → ∀ (w : List (Fin 6)) (j : Fin 6),
      readWord M (ratDist a) (w ++ [j]) 0 = 1 / 7 := by
  refine ⟨fun _ _ _ => 1 / 7, fun _ _ _ => by norm_num, fun _ _ => by simp, fun _ _ => by simp, ?_⟩
  intro a ha w j
  have hs : ∀ w : List (Fin 6), ∑ i, readWord (fun _ _ _ => 1 / 7) (ratDist a) w i = 1 := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      have h0 : (∑ k, (a k : ℚ)) ≠ 0 := by exact_mod_cast ha.ne'
      simp only [readWord, List.foldl_nil, ratDist]
      rw [← Finset.sum_div, div_self h0]
    | append_singleton w j ih =>
      simp only [readWord, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      simp only [Matrix.vecMul, dotProduct, ← Finset.sum_mul, ih]
      simp
  have h := hs w
  simp only [readWord, List.foldl_append, List.foldl_cons, List.foldl_nil] at h ⊢
  simp only [Matrix.vecMul, dotProduct, ← Finset.sum_mul, h, one_mul]

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
