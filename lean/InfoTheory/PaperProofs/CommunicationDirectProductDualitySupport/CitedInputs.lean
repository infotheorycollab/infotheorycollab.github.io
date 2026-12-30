import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.TypeCount

/-! Published results assumed (not re-proved) in the Lean development, each stated in its
published generality as a named `Prop` and used as an explicit hypothesis.

* `CKShellBound`: Csiszár–Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, 2nd ed., Cambridge Univ. Press, 2011, Lemma 2.5 (sizes of `V`-shells, i.e. conditional
  type classes). The book itself was not accessible to us; the statement was checked against the
  restatement "Sizes of V-shells [Csiszár–Körner, Lemma 2.5]" in B. Nakiboğlu and L. Zheng,
  "Error-and-erasure decoding for block codes with feedback", arXiv:0903.4386: for `x ∈ 𝒳^n` of
  type `P` and a stochastic matrix `V` with nonempty `V`-shell `T_V(x)`,
  `(n+1)^{-|𝒳||𝒴|} 2^{n H(V|P)} ≤ |T_V(x)| ≤ 2^{n H(V|P)}`.

  Formulation used here. A joint `n`-type on `A × B` is the empirical law of some joint sequence
  `w ∈ (A × B)^n`; the requirement that the first coordinates of `w` have the type of `a` is the
  requirement that the joint type extends the type of `a`, and then the shell is nonempty. The
  shell `T_V(a)` is the set of `b ∈ B^n` such that `(a, b)` has the joint type of `w`, and
  `H(V|P)` is the conditional entropy `H(B | A)` under that joint type. The lower bound is written
  multiplied out, `2^{nH} ≤ (n+1)^{|A||B|} |T_V(a)|`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

open Classical in
/-- The `V`-shell of `a` for the joint type of `w`. -/
def shell {A B : Type} [Fintype B] {k : ℕ} (a : Fin k → A) (w : Fin k → A × B) :
    Finset (Fin k → B) :=
  Finset.univ.filter fun b => cnt (fun i => (a i, b i)) = cnt w

/-- `H(B | A)` under the joint type of `w`. -/
def shellEnt {A B : Type} [Fintype A] [Fintype B] (k : ℕ) [NeZero k] (w : Fin k → A × B) : ℝ :=
  condEntropy ((unif k).map fun i => ((w i).2, (w i).1))

/-- **Cited input (Csiszár–Körner 2011, Lemma 2.5).** Sizes of conditional type classes. -/
def CKShellBound : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (k : ℕ) [NeZero k] (a : Fin k → A)
    (w : Fin k → A × B), cnt (fun i => (w i).1) = cnt a →
      (2 : ℝ) ^ ((k : ℝ) * shellEnt k w) ≤
          ((k : ℝ) + 1) ^ (Fintype.card A * Fintype.card B) * (shell a w).card ∧
        ((shell a w).card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * shellEnt k w)

/-- Non-vacuity check of the cited statement: its instance `B = Unit`, where the shell is a single
sequence and `H(B | A) = 0`. -/
theorem ckShellBound_unit (A : Type) [Fintype A] (k : ℕ) [NeZero k] (a : Fin k → A)
    (w : Fin k → A × Unit) (h : cnt (fun i => (w i).1) = cnt a) :
    (2 : ℝ) ^ ((k : ℝ) * shellEnt k w) ≤
        ((k : ℝ) + 1) ^ (Fintype.card A * Fintype.card Unit) * (shell a w).card ∧
      ((shell a w).card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * shellEnt k w) := by
  have hH : shellEnt k w = 0 := by
    unfold shellEnt
    rw [condEntropy_map]
    have := ent_congr (unif k) (fun i => ((w i).2, (w i).1)) (fun i => (w i).1)
      (fun x => ((), x)) (fun p => p.2) (fun i => rfl) (fun i => rfl)
    linarith
  have hS : (shell a w).card = 1 := by
    classical
    rw [Finset.card_eq_one]
    refine ⟨fun _ => (), ?_⟩
    ext b
    simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; first | trivial | exact Subsingleton.elim _ _
    · intro _
      have hw : w = fun i => ((w i).1, ()) := funext fun i => rfl
      rw [hw]
      exact (cnt_map_eq h.symm (fun x => (x, ()))).trans rfl
  rw [hH, hS, mul_zero, Real.rpow_zero]
  refine ⟨?_, by norm_num⟩
  push_cast
  rw [mul_one]
  exact one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
