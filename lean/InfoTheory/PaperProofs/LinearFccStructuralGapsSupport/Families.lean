module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Bch

/-! Realization of the linear code families including both auxiliary extensions
and the pair of projections for the distance-seven code. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

def Family (K : Type) [Field K] [Fintype K] [DecidableEq K] (d u a : ℕ) :=
  ∀ s : ℕ, 0 < s → ∀ k : ℕ, k + (a*s+1) ≤ Fintype.card K ^ (u*s) →
    linearLength K k d ≤ k + (a*s+1)

variable (K : Type) [Field K] [Fintype K] [DecidableEq K]

theorem bch_family (n : ℕ) : Family K (n+2) 1 (n-n/Fintype.card K) := by
  intro s hs k hk
  apply with_extension K hs
  intro L _ _ _ hd
  have h := bch_code (K := K) (L := L) n
  rw [hd] at h
  rw [one_mul] at hk
  exact code_length h hk

theorem cubic_family : Family K 5 3 7 := by
  intro s hs k hk
  apply with_tower K hs (show 0 < 3 by decide)
  intro Q L _ _ _ _ _ _ _ _ hQ hL
  have h := cubic_code Q L hQ hL
  rw [Module.card_eq_pow_finrank (K := K) (V := Q),hQ,←pow_mul,mul_comm s] at h
  exact code_length h hk

theorem projected_family : Family K 7 5 23 := by
  intro s hs k hk
  apply with_tower K hs (show 0 < 5 by decide)
  intro Q L _ _ _ _ _ _ _ _ hQ hL
  apply with_extension Q (show 0 < 4 by decide)
  intro E _ _ _ hE
  let e := LinearEquiv.ofFinrankEq (R := Q) L (E × Q)
    (by rw [finrank_prod,finrank_self,hE,hL])
  let f := (LinearMap.fst Q E Q).comp e.toLinearMap
  let g := (Algebra.linearMap Q E).comp ((LinearMap.snd Q E Q).comp e.toLinearMap)
  have hp (x : L) (hx : f x = 0) (hy : g x = 0) : x = 0 := by
    apply e.injective
    rw [map_zero]
    exact Prod.ext hx ((map_eq_zero (algebraMap Q E)).mp hy)
  have h := projected_code Q E L hQ hL hE f g hp
  rw [mul_comm 5,pow_mul,← hQ,← Module.card_eq_pow_finrank (K := K) (V := Q),hQ] at hk
  exact code_length h hk

def FieldBezout := ∀ (L : Type) [Field L] [Fintype L], SimpleBezout L

theorem step_pos (n : ℕ) : 0 < stepSize n :=
  prod_pos fun _ hp => Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos

theorem jbn_family (hB : FieldBezout) {n : ℕ} (hc : n < ringChar K) :
    Family K (n+3) ((n+1)*stepSize n) ((n*(n+1)+1)*stepSize n) := by
  intro s hs k hk
  apply with_tower K (Nat.mul_pos (step_pos n) hs) (Nat.succ_pos n)
  intro Q L _ _ _ _ _ _ _ _ hQ hL
  have h := jbn_code (hB L) hc hL (by rw [hQ]; exact dvd_mul_right _ _)
  rw [Module.card_eq_pow_finrank (K := K) (V := Q),hQ,←pow_mul,mul_comm _ (n+1),
    ←mul_assoc (n+1),←mul_assoc _ (stepSize n) s] at h
  exact code_length h hk

end InfoTheory.PaperProofs.LinearFccStructuralGaps
