import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RawFamily

/-! Height of the basis/flat penalty after relabeling. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank
open Finset
variable {m n : ℕ}

private theorem sum_bound {α : Type} {s : Finset α} {N : ℕ} (hs : s.card ≤ N)
    (f : α → ℤ) {K : ℕ} (hf : ∀ i, |f i| ≤ (K : ℤ)) : |∑ i ∈ s, f i| ≤ ((N*K : ℕ) : ℤ) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hf i)).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

def height (n b : ℕ) : ℕ := 2^n * (b * (2^n * (n+3) + 2^n * 2) + 1)

theorem prim_height : Primrec₂ height := by
  have hp : Primrec (fun p : ℕ × ℕ => 2^p.1) := prim_pow2.comp Primrec.fst
  exact (Primrec.nat_mul.comp hp (Primrec.succ.comp (Primrec.nat_mul.comp Primrec.snd
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hp (Primrec.nat_add.comp Primrec.fst
      (Primrec.const 3))) (Primrec.nat_mul.comp hp (Primrec.const 2)))))).to₂

noncomputable def shifted (M : Matroid (Fin m)) (s : Finset (Fin m) → Finset (Fin m))
    (k : ℕ) (S : Finset (Fin m)) : ℤ :=
  k * integerMatroidPenalty (matroidBases M) (matroidFlats M) s S - if S = univ then 1 else 0

noncomputable def liftShift (M : Matroid (Fin m)) (s : Finset (Fin m) → Finset (Fin m))
    (k : ℕ) (e : Fin m ↪ Fin n) (S : Finset (Fin n)) : ℤ :=
  ∑ T : Finset (Fin m), if T.map e = S then shifted M s k T else 0

theorem liftShift_eq (M : Matroid (Fin m)) (s : Finset (Fin m) → Finset (Fin m))
    (k : ℕ) (e : Fin m ↪ Fin n) :
    (fun S => (liftShift M s k e S : ℝ)) =
      embedCoeffs e ((k : ℝ) • matroidPenalty M s - topCoord m) := by
  ext S
  simp [embedCoeffs,liftShift,shifted,matroidPenalty,topCoord]


theorem height_bound (M : Matroid (Fin m)) (s : Finset (Fin m) → Finset (Fin m))
    (k : ℕ) (e : Fin m ↪ Fin n) (S : Finset (Fin n)) :
    |liftShift M s k e S| ≤ (height n k : ℤ) := by
  have hm : m ≤ n := by simpa using Fintype.card_le_of_embedding e
  have hcard (U : Finset (Finset (Fin m))) : U.card ≤ 2^n := by
    apply (card_le_univ U).trans
    simp only [Fintype.card_finset,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) hm
  unfold height liftShift
  refine sum_bound (hcard _) _ (fun T => ?_)
  split_ifs
  · let δ (X : Finset (Fin m)) : ℤ := if X = T then 1 else 0
    have hd (X) : |δ X| ≤ 1 := by unfold δ; split <;> simp
    have hB (B : Finset (Fin m)) :
        |(δ univ - δ B) + ((∑ x ∈ B, δ {x}) - δ B)| ≤ ((n+3 : ℕ) : ℤ) := by
      have hbn : B.card ≤ n := (card_le_univ B).trans (by simpa using hm)
      have hx := sum_bound hbn (fun i => δ {i}) (K := 1) (by simpa using fun i => hd {i})
      have hu := hd univ
      have hb := hd B
      rw [abs_le] at hx hu hb ⊢
      omega
    have hF (F : Finset (Fin m)) : |δ F - δ (s F)| ≤ ((2 : ℕ) : ℤ) := by
      have hf := hd F
      have hs := hd (s F)
      rw [abs_le] at hf hs ⊢
      omega
    have hP : |integerMatroidPenalty (matroidBases M) (matroidFlats M) s T| ≤
        ((2^n * (n+3) + 2^n * 2 : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add (sum_bound (hcard _) _ hB) (sum_bound (hcard _) _ hF))
    unfold shifted
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,Int.abs_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    exact add_le_add (mul_le_mul_of_nonneg_left hP (by positivity)) (by split <;> simp)
  · rw [abs_zero]; positivity

end RawRank

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.prim_height,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.liftShift_eq,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.height_bound] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
