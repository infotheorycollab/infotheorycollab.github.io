import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Entropy
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The objects of the paper

* `KChan α β` : a quantum channel `L(ℂ^α) → L(ℂ^β)` in Kraus form.
* `psi w`     : the canonical purification `∑ₐ √w(a) |a⟩_R |a⟩_A` of the diagonal source `diag(w)`.
* `omega w N` : the output `(id_R ⊗ N)(|ψ⟩⟨ψ|)` on `R ⊗ B`.
* `IsPurif ω M` : the vector `|Ψ⟩ = ∑ M((a,x),(b,y)) |a x b y⟩` on `R X B Y` satisfies
  `Tr_{XY} |Ψ⟩⟨Ψ| = ω`; then `Ψ_{RX} = M Mᴴ`.
* `Ep ω` : entanglement of purification, the infimum of `S(Ψ_{RX})` over all finite ancillas.
* `copyFid`, `avgDist` : the per-copy marginal entanglement fidelity and the average per-symbol
  distortion of a `k`-copy channel.
* `Ek w k D` : the `k`-letter quantity `E_p^{(k)}(ρ^{⊗k}, D)`; `E1`, `Eq` for the qubit source.
* `RQ w D` : the operational unassisted quantum rate–distortion function.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Filter Topology
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

/-- A quantum channel in Kraus form, from `ℂ^α` to `ℂ^β`. -/
structure KChan (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] where
  n : ℕ
  K : Fin n → Matrix β α ℂ
  tp : ∑ j, (K j)ᴴ * K j = 1

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Amplitude `⟨a, a'|ψ⟩` of the canonical purification of `diag(w)`. -/
def psi (w : α → ℝ) (a a' : α) : ℂ := if a = a' then (Real.sqrt (w a) : ℂ) else 0

/-- The reference–output state `(id_R ⊗ N)(|ψ⟩⟨ψ|)`. -/
def omega (w : α → ℝ) (N : KChan α β) : Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun i i' => ∑ j, ((Real.sqrt (w i.1) : ℂ) * N.K j i.2 i.1) *
    star ((Real.sqrt (w i'.1) : ℂ) * N.K j i'.2 i'.1)

/-- `M` is the coefficient matrix (rows `R X`, columns `B Y`) of a purification of `ω`. -/
def IsPurif {X Y : Type} [Fintype X] [Fintype Y] (ω : Matrix (α × β) (α × β) ℂ)
    (M : Matrix (α × X) (β × Y) ℂ) : Prop :=
  ∀ a b a' b', ∑ x, ∑ y, M (a, x) (b, y) * star (M (a', x) (b', y)) = ω (a, b) (a', b')

/-- Entanglement of purification of `ω` across `R : B`, in bits: the infimum of
`S(Ψ_{RX}) = S(M Mᴴ)` over purifications with arbitrary finite ancillas `X`, `Y`. -/
def Ep (ω : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sInf {r | ∃ (X Y : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Fintype Y)
    (_ : DecidableEq Y) (M : Matrix (α × X) (β × Y) ℂ), IsPurif ω M ∧ S (M * Mᴴ) = r}

/-- Weights of `ρ^{⊗k}` on the product basis. -/
def prodW (w : α → ℝ) (k : ℕ) : (Fin k → α) → ℝ := fun f => ∏ i, w (f i)

/-- Entanglement fidelity of the marginal of `ω` on the `i`-th reference/output pair with the
canonical purification of `diag(w)`. -/
def copyFid (w : α → ℝ) {k : ℕ}
    (ω : Matrix ((Fin k → α) × (Fin k → α)) ((Fin k → α) × (Fin k → α)) ℂ) (i : Fin k) : ℝ :=
  (∑ f : Fin k → α, ∑ g : Fin k → α, ∑ c : α,
    star (psi w (f i) (g i)) * ω (f, g) (Function.update f i c, Function.update g i c) *
      psi w c c).re

/-- Average per-symbol entanglement-fidelity distortion of a `k`-copy channel. -/
def avgDist (w : α → ℝ) (k : ℕ) (N : KChan (Fin k → α) (Fin k → α)) : ℝ :=
  (1 / (k : ℝ)) * ∑ i, (1 - copyFid w (omega (prodW w k) N) i)

/-- The `k`-letter entanglement of purification `E_p^{(k)}(ρ^{⊗k}, D)`. -/
def Ek (w : α → ℝ) (k : ℕ) (D : ℝ) : ℝ :=
  sInf {e | ∃ N : KChan (Fin k → α) (Fin k → α), avgDist w k N ≤ D ∧
    Ep (omega (prodW w k) N) = e}

/-- The qubit source `ρ_p = diag(p, 1-p)`. -/
def qw (p : ℝ) : Fin 2 → ℝ := ![p, 1 - p]

/-- `E_k(p, D)` for the qubit source. -/
def Eq (p : ℝ) (k : ℕ) (D : ℝ) : ℝ := Ek (qw p) k D

/-- `E_1(p, D)`. -/
def E1 (p D : ℝ) : ℝ := Eq p 1 D

/-! ### Operational rate–distortion function (Datta–Hsieh–Wilde, Sec. II) -/

/-- Sequential composition `Dec ∘ Enc` of two Kraus channels. -/
def KChan.comp {γ : Type} [Fintype γ] [DecidableEq γ] (E : KChan α β) (Dc : KChan β γ) :
    KChan α γ where
  n := Dc.n * E.n
  K := fun j => Dc.K (finProdFinEquiv.symm j).1 * E.K (finProdFinEquiv.symm j).2
  tp := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, conjTranspose_mul]
    rw [Finset.sum_comm]
    calc ∑ y, ∑ x, (E.K y)ᴴ * (Dc.K x)ᴴ * (Dc.K x * E.K y)
        = ∑ y, (E.K y)ᴴ * (∑ x, (Dc.K x)ᴴ * Dc.K x) * E.K y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Matrix.mul_assoc]
      _ = 1 := by simp only [Dc.tp, Matrix.mul_one, E.tp]

/-- `(R, D)` is achievable: a sequence of codes `Enc_n : A^n → M_n`, `Dec_n : M_n → B^n` with
`dim M_n ≤ 2^{nR}` whose average distortion converges to a limit at most `D`. -/
def Achievable (w : α → ℝ) (R D : ℝ) : Prop :=
  ∃ (m : ℕ → ℕ) (Enc : ∀ n, KChan (Fin n → α) (Fin (m n)))
    (Dec : ∀ n, KChan (Fin (m n)) (Fin n → α)),
    (∀ n, (m n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R)) ∧
    ∃ L, Tendsto (fun n => avgDist w n ((Enc n).comp (Dec n))) atTop (𝓝 L) ∧ L ≤ D

/-- The unassisted quantum rate–distortion function (infimum of achievable nonnegative rates). -/
def RQ (w : α → ℝ) (D : ℝ) : ℝ := sInf {R | 0 ≤ R ∧ Achievable w R D}

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
