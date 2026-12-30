import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexPrefix

/-! Weighted rational scores and their simultaneous perturbation bound. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

variable {n T : ℕ}

def score (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (w : Fin n → Fin T → Bool → ℚ) (E : Finset (Fin n)) (i : Fin n) :=
  ∑ j ∈ clean pool E i, w i j (b j)

theorem score_change (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    {w : Fin n → Fin T → Bool → ℚ} {C : ℝ} (hc : 0 ≤ C)
    (hw : ∀ i j y, |(w i j y:ℝ)| ≤ C) (A B : Finset (Fin n)) (i : Fin n) :
    |(score pool b w A i:ℝ)-score pool b w B i| ≤
      ((affected pool (errors A B) i).card : ℝ)*C := by
  let v (j : Fin T) := (w i j (b j):ℝ)
  let f (U : Finset (Fin n)) (j : Fin T) :=
    if i ∈ pool j ∧ Disjoint ((pool j).erase i) U then v j else 0
  have he (U) : (score pool b w U i:ℝ) = ∑ j, f U j := by
    simp [score, clean, sum_filter, f, v]
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [he, he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const, affected, sum_filter]
  apply sum_le_sum
  intro j _
  have hv : |v j| ≤ C := hw _ _ _
  by_cases hi : i ∈ pool j
  · by_cases hd : Disjoint ((pool j).erase i) (errors A B)
    · have hu : Disjoint ((pool j).erase i) A ↔ Disjoint ((pool j).erase i) B := by
        simp only [disjoint_left,errors,mem_union,mem_sdiff] at hd ⊢
        grind
      simp [f,hi,hd,hu]
    · simp only [f,hi,hd,not_false_eq_true,true_and,ite_true]
      split_ifs <;> simp [hv,hc]
  · simp [f,hi]

theorem errors_prefix (g : Fin n → ℕ) (s : ℕ) (S E : Finset (Fin n)) :
    errors (prefixSet g s S) (prefixSet g s E) = prefixSet g s (errors S E) := by
  ext i
  simp only [errors,prefixSet,mem_filter,mem_union,mem_sdiff]
  tauto

/-- Classifications are made in parallel within a compartment. -/
def prefixDecode (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (w : Fin n → Fin T → Bool → ℚ) (g : Fin n → ℕ) (τ : ℚ) : ℕ → Finset (Fin n)
  | 0 => ∅
  | t+1 =>
    let E := prefixDecode pool b w g τ t
    E ∪ (univ.filter fun i => g i = t ∧ τ < score pool b w E i)

theorem prefix_spec (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (w : Fin n → Fin T → Bool → ℚ) (g : Fin n → ℕ) (τ : ℚ) (t : ℕ) (i : Fin n) :
    i ∈ prefixDecode pool b w g τ t ↔
      g i < t ∧ τ < score pool b w (prefixDecode pool b w g τ (g i)) i := by
  induction t with
  | zero => simp [prefixDecode]
  | succ t ih =>
    rw [prefixDecode]
    simp only [mem_union,mem_filter,mem_univ,true_and,ih]
    by_cases hi : g i = t
    · simp [hi]
    · have hh : g i < t+1 ↔ g i < t := by omega
      simp [hi,hh]

theorem prefix_final (pool : Fin T → Finset (Fin n)) (b : Fin T → Bool)
    (w : Fin n → Fin T → Bool → ℚ) (g : Fin n → ℕ) (τ : ℚ)
    {L : ℕ} (hg : ∀ i, g i < L) (i : Fin n) :
    let E := prefixDecode pool b w g τ L
    i ∈ E ↔ τ < score pool b w (prefixSet g (g i) E) i := by
  have he : prefixSet g (g i) (prefixDecode pool b w g τ L) =
      prefixDecode pool b w g τ (g i) := by
    ext k
    rw [prefixSet,mem_filter,prefix_spec,prefix_spec]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hg k,h.2⟩,h.1⟩⟩
  dsimp only
  rw [he,prefix_spec, and_iff_right (hg i)]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``score_change,``errors_prefix,``prefix_final] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
