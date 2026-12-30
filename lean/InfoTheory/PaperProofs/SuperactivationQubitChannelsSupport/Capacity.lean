import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.States
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq A] [DecidableEq B]

def projector (v : X → ℂ) : Op X := Matrix.of fun x y => v x * conj (v y)
def Normalized (v : X → ℂ) := ∑ i, v i * conj (v i) = 1

lemma projector_state {v : X → ℂ} (hv : Normalized v) : IsState (projector v) := by
  let M : Matrix X Unit ℂ := Matrix.of fun x _ => v x
  have h : projector v = M * Mᴴ := by
    ext i j
    simp [M,projector, Matrix.mul_apply]
  exact ⟨h.symm ▸ posSemidef_self_mul_conjTranspose M, hv⟩

lemma projector_apply (V : Matrix A X ℂ) (v : X → ℂ) :
    V * projector v * Vᴴ = projector (V.mulVec v) := by
  ext i j
  simp only [projector,Matrix.mul_apply,Matrix.of_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Matrix.mulVec,dotProduct,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma pure_entropies (v : A × B → ℂ) :
    S (trR (projector v)) = S (trL (projector v)) := by
  let M : Matrix A B ℂ := Matrix.of fun i j => v (i,j)
  have h : trR (projector v) = M * Mᴴ := by
    ext i j
    simp [trR,M,projector,Matrix.mul_apply]
  have k : trL (projector v) = (Mᴴ * M)ᵀ := by
    ext i j
    simp [trL,M,projector,Matrix.mul_apply,mul_comm]
  rw [h,k,S_cycle,S,S,Matrix.charpoly_transpose]

variable (N : Chan X A B)

lemma Chan.ic_pure (v : X → ℂ) : N.ic (projector v) = 0 := by
  rw [Chan.ic,Chan.out,Chan.env,projector_apply,pure_entropies,sub_self]

lemma Chan.ic_le {ρ : Op X} (h : IsState ρ) : N.ic ρ ≤ log2 (Fintype.card A) :=
  (sub_le_self _ (S_nonneg (N.env_state h))).trans (S_le (N.out_state h))

lemma Chan.ic_le_Q1 {ρ : Op X} (h : IsState ρ) : N.ic ρ ≤ N.Q1 := by
  apply le_csSup _ (show N.ic ρ ∈ {r | ∃ τ : Op X, IsState τ ∧ N.ic τ = r} from ⟨ρ,h,rfl⟩)
  refine ⟨log2 (Fintype.card A),?_⟩
  rintro _ ⟨τ,hτ,rfl⟩
  exact N.ic_le hτ

lemma point_norm (x : X) : Normalized (fun i => if i = x then 1 else 0) := by
  simp [Normalized]

variable [Nonempty X]

lemma Chan.Q1_nonneg : 0 ≤ N.Q1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa [Chan.ic_pure] using N.ic_le_Q1 (projector_state (point_norm x))

lemma Chan.Q1_le {r : ℝ} (h : ∀ ρ : Op X, IsState ρ → N.ic ρ ≤ r) : N.Q1 ≤ r := by
  obtain ⟨x⟩ := ‹Nonempty X›
  apply csSup_le
  · exact ⟨_, _, projector_state (point_norm x),rfl⟩
  rintro _ ⟨ρ,hρ,rfl⟩
  exact h ρ hρ

lemma Chan.block_le_Q {n : ℕ} (hn : 0 < n) : (N.power n).Q1 / (n:ℝ) ≤ N.Q := by
  unfold Q
  apply le_csSup _ (show (N.power n).Q1 / (n:ℝ) ∈
    {r | ∃ k : ℕ, 0 < k ∧ (N.power k).Q1 / (k:ℝ) = r} from ⟨n,hn,rfl⟩)
  refine ⟨log2 (Fintype.card A),?_⟩
  rintro _ ⟨k,hk,rfl⟩
  apply (div_le_iff₀ (by exact_mod_cast hk : 0 < (k:ℝ))).mpr
  apply Chan.Q1_le
  intro ρ hρ
  refine ((N.power k).ic_le hρ).trans_eq ?_
  rw [Fintype.card_fun,Fintype.card_fin, Nat.cast_pow,log2,log2, Real.log_pow]
  ring

lemma Chan.Q_nonneg : 0 ≤ N.Q :=
  le_trans (div_nonneg (N.power 1).Q1_nonneg (by simp)) (N.block_le_Q (by decide : 0 < 1))

lemma Chan.Q_le {r : ℝ} (h : ∀ n : ℕ, 0 < n → (N.power n).Q1 / (n:ℝ) ≤ r) : N.Q ≤ r := by
  apply csSup_le
  · exact ⟨_,1,by decide,rfl⟩
  rintro _ ⟨n,hn,rfl⟩
  exact h n hn


open Lean in
run_cmd do
  for n in #[``projector, ``Normalized, ``projector_state, ``projector_apply, ``pure_entropies, ``Chan.ic_pure, ``Chan.ic_le, ``Chan.ic_le_Q1, ``point_norm, ``Chan.Q1_nonneg, ``Chan.Q1_le, ``Chan.block_le_Q, ``Chan.Q_nonneg, ``Chan.Q_le] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
