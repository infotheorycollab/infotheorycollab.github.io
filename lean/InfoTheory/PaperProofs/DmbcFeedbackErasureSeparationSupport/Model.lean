import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Region

/-! Operational model for a causal generalized Dueck broadcast channel.
A path is parameterized by the noise stream. Strict causality makes it equivalent
to feedback of past outputs because the maps are bijective in their noise argument. -/
namespace InfoTheory.PaperProofs.Dmbc
noncomputable section
open scoped Classical

abbrev Bundle {I : Type} (C : Type) (P : I → Type) := C × (∀ i, P i)
abbrev Msg {I : Type} (M : I → Type) := ∀ i, M i

variable {I X Z Y : Type} {Xp Zp Yp M : I → Type} {n : ℕ}

abbrev Enc (M : I → Type) (Z0 X0 : Type) (n : ℕ) :=
  Msg M → (Fin n → Z0) → Fin n → X0

abbrev Dec (M : I → Type) (Y : Type) (Yp : I → Type) (n : ℕ) :=
  ∀ i, (Fin n → Y) → (Fin n → Yp i) → M i

/-- With feedback, past noise can be used. Without feedback the whole encoding
is a function of the messages alone. -/
def Causal {A B : Type} (fb : Bool) (e : Enc M A B n) :=
  ∀ m z w t, (∀ j, fb = true → j < t → z j = w j) → e m z t = e m w t

variable (φ : X → Z ≃ Y) (ψ : ∀ i, Xp i → Zp i ≃ Yp i)

def symbol (x : Bundle X Xp) : Bundle Z Zp ≃ Bundle Y Yp :=
  (φ x.1).prodCongr (Equiv.piCongrRight (fun i ↦ ψ i (x.2 i)))

def output (e : Enc M (Bundle Z Zp) (Bundle X Xp) n)
    (m : Msg M) (z : Fin n → Bundle Z Zp) (t : Fin n) : Bundle Y Yp :=
  symbol φ ψ (e m z t) (z t)

def success (e : Enc M (Bundle Z Zp) (Bundle X Xp) n)
    (d : Dec M Y Yp n) (m : Msg M) (z : Fin n → Bundle Z Zp) :=
  ∀ i, d i (fun t ↦ (output φ ψ e m z t).1) (fun t ↦ (output φ ψ e m z t).2 i) = m i

variable [Fintype I] [Fintype Z] [∀ i, Fintype (Zp i)]
  (μ : ProbDist (Bundle Z Zp))

def iid {A : Type} [Fintype A] (p : ProbDist A) (n : ℕ) : ProbDist (Fin n → A) where
  pmf z := ∏ t, p.pmf (z t)
  nonneg z := Finset.prod_nonneg fun _ _ ↦ p.nonneg _
  sum_one := by
    rw [← Fintype.prod_sum]
    simp [p.sum_one]

def error [∀ i, Fintype (M i)] (e : Enc M (Bundle Z Zp) (Bundle X Xp) n)
    (d : Dec M Y Yp n) : ℝ :=
  (∑ m : Msg M, ∑ z, if success φ ψ e d m z then 0 else (iid μ n).pmf z) /
    (Fintype.card (Msg M) : ℝ)

def count (n : ℕ) (r : ℝ) : ℕ := max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊

def achievable (fb : Bool) (R : I → ℝ) : Prop :=
  (∀ i, 0 ≤ R i) ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (e : Enc (fun i ↦ Fin (count n (R i))) (Bundle Z Zp) (Bundle X Xp) n)
      (d : Dec (fun i ↦ Fin (count n (R i))) Y Yp n), Causal fb e ∧ error φ ψ μ e d ≤ ε

def capacity (fb : Bool) := closure {R | achievable φ ψ μ fb R}

def uniformizes {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B ≃ C) (p : ProbDist B) :=
  ∃ π : ProbDist A, ∀ b, 0 < p.pmf b → ∀ c,
    (∑ a, if f a b = c then π.pmf a else 0) = 1 / (Fintype.card C : ℝ)

def Uniformizable [Fintype X] [Fintype Y] [∀ i, Fintype (Xp i)] [∀ i, Fintype (Yp i)] :=
  uniformizes φ μ.fst ∧ ∀ i, uniformizes (ψ i) (μ.map fun z ↦ z.2 i)

def common (μ : ProbDist (Bundle Z Zp)) :=
  log2 (Fintype.card Z) - shannonEntropy μ.fst

def baseline (μ : ProbDist (Bundle Z Zp)) (i : I) :=
  log2 (Fintype.card (Zp i)) - (shannonEntropy (μ.map (fun z ↦ (z.1,z.2 i))) - shannonEntropy μ.fst)

end
end InfoTheory.PaperProofs.Dmbc
