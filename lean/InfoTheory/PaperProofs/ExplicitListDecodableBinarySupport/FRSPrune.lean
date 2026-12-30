import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FRSFiber
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
open Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {K W N w ℓ D : ℕ} {r η : ℝ}

theorem prune [Fintype F] {γ : F} (hγ : Function.Injective (fun i : Fin (W*N) => γ^i.val))
    (hw : 0 < W) (hk : (K:ℝ) ≤ r*W*N) (hn : 0 < N) (he : 0 < η)
    (hu : η ≤ 1) (hl : 0 < ℓ)
    (S : Fin N → Finset (Fin W → F)) (hs : ∀ i, (S i).card ≤ ℓ)
    (d : ℕ) (A B : Finset (Fin K → F)) (ha : Closed A)
    (hc : A.card ≤ Fintype.card F^d) (hb : B ⊆ A)
    (hg : ∀ p ∈ B, (r+η)*N ≤ Pass.agree (folded γ K W N p) S) :
    (B.card:ℝ) ≤ ((ℓ:ℝ)/η)^d := by
  induction d generalizing A B with
  | zero =>
    rw [pow_zero] at hc ⊢
    exact_mod_cast (card_le_card hb).trans hc
  | succ d ih =>
    by_cases ht : A.card ≤ 1
    · have hq : (1:ℝ) ≤ ℓ/η := (one_le_div he).mpr (hu.trans (by exact_mod_cast hl))
      exact le_trans (by exact_mod_cast (card_le_card hb).trans ht) (one_le_pow₀ hq)
    obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp (lt_of_not_ge ht)
    let X := folded γ K W N
    let I := univ.filter (fun i => X y i = X z i)
    have hi : I.card*W < K := lt_of_not_ge (fun h =>
      hyz (from_bundles hγ (I:=I) (fun _ heq => (mem_filter.mp heq).2) h))
    have hir : (I.card:ℝ) ≤ r*N := by
      apply le_of_mul_le_mul_right _ (by exact_mod_cast hw : (0:ℝ)<W)
      rw [mul_right_comm r]
      exact le_trans (by exact_mod_cast hi.le) hk
    let L : ℝ := ((ℓ:ℝ)/η)^d
    have hlp : 0 ≤ L := by unfold L; positivity
    have hcount (i : Fin N) :
        ((B.filter (fun p => X p i ∈ S i)).card:ℝ) ≤
        (if X y i = X z i then (B.card:ℝ) else 0) + ℓ*L := by
      split_ifs with hi'
      · exact (show ((B.filter (fun p => X p i ∈ S i)).card:ℝ) ≤ B.card by
          exact_mod_cast card_filter_le B _).trans (le_add_of_nonneg_right (by positivity))
      rw [zero_add, show X = folded γ K W N from rfl, by_value, Nat.cast_sum]
      calc
        _ ≤ ∑ _b ∈ S i, L := by
          refine sum_le_sum fun b _ => ih _ _ (fiber_closed ha γ i b)
            (fiber_card ha hy hz hi' b hc) (filter_subset_filter _ hb) ?_
          exact fun p hp => hg p (mem_filter.mp hp).1
        _ ≤ ℓ*L := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) hlp
    have ht : (B.card:ℝ)*((r+η)*N) ≤ I.card*(B.card:ℝ) + N*(ℓ*L) := by
      calc
        _ = ∑ _p ∈ B, (r+η)*N := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ p ∈ B, (Pass.agree (X p) S : ℝ) := sum_le_sum hg
        _ = _ := incidences S B
        _ ≤ _ := sum_le_sum (fun i _ => hcount i)
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
            nsmul_eq_mul,nsmul_eq_mul]
    rw [pow_succ]
    change (B.card:ℝ) ≤ L * (ℓ/η)
    rw [← mul_div_assoc,le_div_iff₀ he]
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hn : (0:ℝ)<N)
    linarith [mul_le_mul_of_nonneg_right hir (Nat.cast_nonneg (α:=ℝ) B.card)]

open Lean in
run_cmd do
  for n in #[``prune] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.FRS
end
