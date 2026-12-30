import Mathlib

/-!
# Finite-state channels, codes with and without feedback, capacities, directed information

Histories are lists with the *most recent* symbol first: the history of `y₁, …, yₙ` is
`[yₙ, …, y₁]`.  All logarithms are base two.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

/-- A finite-state channel; `W s x y s'` is the probability `W(y, s' | x, s)`. -/
structure FSC (X Y S : Type) [Fintype Y] [Fintype S] where
  W : S → X → Y → S → ℝ
  nonneg : ∀ s x y s', 0 ≤ W s x y s'
  sum_one : ∀ s x, ∑ y, ∑ s', W s x y s' = 1

/-- The history (most recent first) of a chronological sequence `z₁, …, zₙ`. -/
def hist {Z : Type} {n : ℕ} (z : Fin n → Z) : List Z := (List.ofFn z).reverse

/-- Sum over all length-`n` sequences of a function of the history. -/
noncomputable def hsum {Z : Type} [Fintype Z] (n : ℕ) (F : List Z → ℝ) : ℝ :=
  ∑ z : Fin n → Z, F (hist z)

variable {X Y S : Type} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]

namespace FSC

variable (C : FSC X Y S)

/-- Forward vector: `fwd s₀ h s = P(yⁿ, Sₙ = s ‖ xⁿ, s₀)` for `h` the history of `(xₜ, yₜ)`. -/
noncomputable def fwd (s₀ : S) : List (X × Y) → S → ℝ
  | [] => fun s => if s = s₀ then 1 else 0
  | z :: h => fun s' => ∑ s, fwd s₀ h s * C.W s z.1 z.2 s'

/-- The causally conditioned channel law `P(yⁿ ‖ xⁿ, s₀)`. -/
noncomputable def lik (s₀ : S) (h : List (X × Y)) : ℝ := ∑ s, C.fwd s₀ h s

end FSC

/-- The input/output history produced by the feedback strategy `f` along an output history. -/
def run (f : List Y → X) : List Y → List (X × Y)
  | [] => []
  | y :: h => (f h, y) :: run f h

/-- A code with `M` messages: the encoder sees the past outputs; the decoder sees all outputs. -/
structure Code (X Y : Type) (M : ℕ) where
  enc : Fin M → List Y → X
  dec : List Y → Fin M

/-- A code does not use feedback when inputs depend only on the message and on time. -/
def Code.NoFeedback {M : ℕ} (c : Code X Y M) : Prop :=
  ∀ m h h', h.length = h'.length → c.enc m h = c.enc m h'

/-- Average error probability at blocklength `n` from the initial state `s₀`. -/
noncomputable def Code.err {M : ℕ} (c : Code X Y M) (C : FSC X Y S) (n : ℕ) (s₀ : S) : ℝ :=
  (1 / (M : ℝ)) * ∑ m, hsum n (fun ys => if c.dec ys = m then 0 else C.lik s₀ (run (c.enc m) ys))

/-- `R` is achievable with feedback, uniformly over the initial state. -/
def FSC.AchievableFb (C : FSC X Y S) (R : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ (M : ℕ) (c : Code X Y M),
    (2 : ℝ) ^ ((n : ℝ) * R) ≤ M ∧ ∀ s₀, c.err C n s₀ ≤ ε

/-- `R` is achievable without feedback, uniformly over the initial state. -/
def FSC.AchievableNoFb (C : FSC X Y S) (R : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ (M : ℕ) (c : Code X Y M),
    c.NoFeedback ∧ (2 : ℝ) ^ ((n : ℝ) * R) ≤ M ∧ ∀ s₀, c.err C n s₀ ≤ ε

/-- Operational feedback capacity. -/
noncomputable def FSC.capFb (C : FSC X Y S) : ℝ := sSup {R | 0 ≤ R ∧ C.AchievableFb R}

/-- Operational capacity without feedback. -/
noncomputable def FSC.capNoFb (C : FSC X Y S) : ℝ := sSup {R | 0 ≤ R ∧ C.AchievableNoFb R}

/-- A causal input distribution `P(xₜ | xᵗ⁻¹, yᵗ⁻¹)`. -/
structure Policy (X Y : Type) [Fintype X] where
  p : List (X × Y) → X → ℝ
  nonneg : ∀ h x, 0 ≤ p h x
  sum_one : ∀ h, ∑ x, p h x = 1

/-- `P(xⁿ ‖ yⁿ⁻¹)`. -/
noncomputable def Policy.weight (π : Policy X Y) : List (X × Y) → ℝ
  | [] => 1
  | z :: h => π.weight h * π.p h z.1

/-- The joint law `P(xⁿ, yⁿ | s₀)`. -/
noncomputable def FSC.joint (C : FSC X Y S) (π : Policy X Y) (s₀ : S) (h : List (X × Y)) : ℝ :=
  π.weight h * C.lik s₀ h

/-- The output law `P_Y(yⁿ | s₀)`. -/
noncomputable def FSC.outLaw (C : FSC X Y S) (π : Policy X Y) (s₀ : S) (n : ℕ)
    (y : Fin n → Y) : ℝ :=
  ∑ x : Fin n → X, C.joint π s₀ (hist fun i => (x i, y i))

/-- Directed information `I_P(Xⁿ → Yⁿ | S₀ = s₀)` in bits. -/
noncomputable def FSC.dirInfo (C : FSC X Y S) (π : Policy X Y) (s₀ : S) (n : ℕ) : ℝ :=
  ∑ x : Fin n → X, ∑ y : Fin n → Y, C.joint π s₀ (hist fun i => (x i, y i)) *
    Real.logb 2 (C.lik s₀ (hist fun i => (x i, y i)) / C.outLaw π s₀ n y)

/-- A finite deterministic `Q`-graph with an initial node. -/
structure QGraph (Y Q : Type) where
  g : Q → Y → Q
  q₀ : Q

/-- Node reached after an output history. -/
def QGraph.node {Q : Type} (G : QGraph Y Q) : List Y → Q
  | [] => G.q₀
  | y :: h => G.g (G.node h) y

/-- A test output kernel on the nodes. -/
structure TestKernel (Y Q : Type) [Fintype Y] where
  T : Q → Y → ℝ
  nonneg : ∀ q y, 0 ≤ T q y
  sum_one : ∀ q, ∑ y, T q y = 1

/-- The product test law `T_{q₀}(yⁿ)`. -/
noncomputable def QGraph.testLaw {Q : Type} (G : QGraph Y Q) (T : TestKernel Y Q) : List Y → ℝ
  | [] => 1
  | y :: h => G.testLaw T h * T.T (G.node h) y

open Classical in
/-- The finite-horizon duality functional `E log (P(yⁿ‖xⁿ,s₀)/T(yⁿ))`, equal to `+∞` when an
output of positive probability has test probability zero. -/
noncomputable def FSC.dualVal {Q : Type} (C : FSC X Y S) (G : QGraph Y Q) (T : TestKernel Y Q)
    (π : Policy X Y) (s₀ : S) (n : ℕ) : EReal :=
  if ∃ z : Fin n → X × Y, C.joint π s₀ (hist z) ≠ 0 ∧ G.testLaw T ((hist z).map Prod.snd) = 0
  then ⊤
  else ((hsum n fun h => C.joint π s₀ h *
    Real.logb 2 (C.lik s₀ h / G.testLaw T (h.map Prod.snd)) : ℝ) : EReal)

/-- The `Q`-graph duality bound `U(T, Q, g; q₀)`. -/
noncomputable def FSC.dualBound {Q : Type} (C : FSC X Y S) (G : QGraph Y Q)
    (T : TestKernel Y Q) : EReal :=
  Filter.limsup (fun n : ℕ => ((1 / (n : ℝ) : ℝ) : EReal) *
    ⨆ (s₀ : S) (π : Policy X Y), C.dualVal G T π s₀ n) Filter.atTop

/-- A channel is unifilar when the next state is a function of state, input and output. -/
def FSC.Unifilar (C : FSC X Y S) : Prop :=
  ∃ f : S → X → Y → S, ∀ s x y s', C.W s x y s' ≠ 0 → s' = f s x y

/-- `C` admits an equivalent finite unifilar presentation: a unifilar channel on a finite state
space with a random initial state has the same causally conditioned law as `C` started from some
initial distribution. -/
def FSC.HasUnifilarPresentation (C : FSC X Y S) : Prop :=
  ∃ (S' : Type) (_ : Fintype S') (_ : DecidableEq S') (C' : FSC X Y S') (lam : S → ℝ) (mu : S' → ℝ),
    C'.Unifilar ∧ (∀ s, 0 ≤ lam s) ∧ ∑ s, lam s = 1 ∧ (∀ s, 0 ≤ mu s) ∧ ∑ s, mu s = 1 ∧
    ∀ h : List (X × Y), ∑ s, lam s * C.lik s h = ∑ s, mu s * C'.lik s h

/-! ### Sums over histories -/

theorem hist_snoc {Z : Type} {n : ℕ} (z : Fin n → Z) (a : Z) :
    hist (Fin.snoc z a : Fin (n + 1) → Z) = a :: hist z := by
  unfold hist
  rw [List.ofFn_succ']
  simp

@[simp] theorem hist_length {Z : Type} {n : ℕ} (z : Fin n → Z) : (hist z).length = n := by
  simp [hist]

theorem hist_map {Z Z' : Type} {n : ℕ} (z : Fin n → Z) (φ : Z → Z') :
    (hist z).map φ = hist (fun i => φ (z i)) := by
  simp [hist, List.map_ofFn, Function.comp_def]

@[simp] theorem hsum_zero {Z : Type} [Fintype Z] (F : List Z → ℝ) : hsum 0 F = F [] := by
  simp [hsum, hist]

theorem sum_snoc {Z : Type} [Fintype Z] {n : ℕ} (F : (Fin (n + 1) → Z) → ℝ) :
    ∑ z : Fin (n + 1) → Z, F z = ∑ z : Fin n → Z, ∑ a, F (Fin.snoc z a) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Z)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem hsum_succ {Z : Type} [Fintype Z] (n : ℕ) (F : List Z → ℝ) :
    hsum (n + 1) F = hsum n (fun h => ∑ a, F (a :: h)) := by
  unfold hsum
  rw [sum_snoc]
  simp [hist_snoc]

theorem hsum_congr {Z : Type} [Fintype Z] {n : ℕ} {F G : List Z → ℝ}
    (h : ∀ l, l.length = n → F l = G l) : hsum n F = hsum n G :=
  Finset.sum_congr rfl fun z _ => h _ (hist_length z)

theorem hsum_mono {Z : Type} [Fintype Z] {n : ℕ} {F G : List Z → ℝ}
    (h : ∀ l, l.length = n → F l ≤ G l) : hsum n F ≤ hsum n G :=
  Finset.sum_le_sum fun z _ => h _ (hist_length z)

theorem hsum_nonneg {Z : Type} [Fintype Z] {n : ℕ} {F : List Z → ℝ}
    (h : ∀ l, l.length = n → 0 ≤ F l) : 0 ≤ hsum n F :=
  Finset.sum_nonneg fun z _ => h _ (hist_length z)

theorem hsum_add {Z : Type} [Fintype Z] (n : ℕ) (F G : List Z → ℝ) :
    hsum n (fun l => F l + G l) = hsum n F + hsum n G := Finset.sum_add_distrib

theorem hsum_sub {Z : Type} [Fintype Z] (n : ℕ) (F G : List Z → ℝ) :
    hsum n (fun l => F l - G l) = hsum n F - hsum n G := Finset.sum_sub_distrib _ _

theorem hsum_const_mul {Z : Type} [Fintype Z] (n : ℕ) (c : ℝ) (F : List Z → ℝ) :
    hsum n (fun l => c * F l) = c * hsum n F := (Finset.mul_sum _ _ _).symm

theorem hsum_sum {Z I : Type} [Fintype Z] (t : Finset I) (n : ℕ) (F : I → List Z → ℝ) :
    hsum n (fun l => ∑ i ∈ t, F i l) = ∑ i ∈ t, hsum n (F i) := Finset.sum_comm

@[simp] theorem run_length (f : List Y → X) (h : List Y) : (run f h).length = h.length := by
  induction h with
  | nil => rfl
  | cons y h ih => simp [run, ih]

@[simp] theorem run_snd (f : List Y → X) (h : List Y) : (run f h).map Prod.snd = h := by
  induction h with
  | nil => rfl
  | cons y h ih => simp [run, ih]

/-- Splitting a sum over input/output histories. -/
theorem hsum_prod (n : ℕ) (F : List (X × Y) → ℝ) :
    hsum n F = ∑ y : Fin n → Y, ∑ x : Fin n → X, F (hist fun i => (x i, y i)) := by
  unfold hsum
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => Y)) _ _
    (fun z => rfl)

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
