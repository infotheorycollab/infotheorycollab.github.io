import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.KvLattice
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassMean

/-! Hard lists and exact algebraic certificates as blockwise score tests. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Finset
open scoped Classical
variable {I A B : Type} [Fintype I] [Fintype A]

structure Hard (I A B : Type) where
  lists : I → B → Finset A
  ℓ : ℕ
  g : ℕ
  pos : 0 < ℓ
  size : ∀ i b, (lists i b).card ≤ ℓ

def Hard.rule (H : Hard I A B) : Rule I A B where
  z i b a := if a ∈ H.lists i b then 1 else 0
  nonneg := by intros;split <;> norm_num
  le_one := by intros;split <;> norm_num
  size := H.ℓ
  lists i b := by
    rw [Fintype.sum_ite_mem,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast H.size i b
  cut := H.g

def agree (x : I → A) (L : I → Finset A) := (univ.filter fun i => x i ∈ L i).card

theorem Hard.hits (H : Hard I A B) (x : I → A) (y : I → B) :
    Hits H.rule x y ↔ H.g ≤ agree x (fun i => H.lists i (y i)) := by
  simp only [Hits,Hard.rule,agree,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le

structure Soft (I A B : Type) [Fintype A] where
  base : I → B → A → ℕ
  mult : (I → B) → I → A → ℕ
  local_score : ∀ y i a, KV.score (mult y i) a = KV.score (base i (y i)) a

def Soft.rule (M : Soft I A B) (D : ℕ) : Rule I A B where
  z i b := KV.score (M.base i b)
  nonneg := fun _ _ => KV.score_nonneg _
  le_one := fun _ _ => KV.score_le _
  size := 1
  lists := fun _ _ => KV.score_sum _
  cut := D

theorem Soft.hits (M : Soft I A B) {D : ℕ} (hD : 0 < D)
    {x : I → A} {y : I → B} (hc : KV.Certified D (M.mult y) x) :
    Hits (M.rule D) x y := by
  have h := KV.score_cut hD hc
  simp only [M.local_score] at h
  exact h.le

lemma scaled_score (m : A → ℕ) (a : A) {v : ℝ} (hv : 0 < v) {m' : A → ℕ}
    (he : ∀ x, (m' x:ℝ) = v*m x) : KV.score m' a = KV.score m a := by
  unfold KV.score KV.square
  simp_rw [he,mul_pow]
  rw [← mul_sum,mul_div_mul_left _ _ (sq_pos_of_pos hv).ne']

open Lean in
run_cmd do
  for n in #[``Hard, ``Hard.rule, ``agree, ``Hard.hits, ``Soft,
      ``Soft.rule, ``Soft.hits, ``scaled_score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
