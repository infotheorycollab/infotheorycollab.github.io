import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Average

/-! Marginal identities for translated input and mask windows. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Mask Align

variable (X : StationaryLaw) {m : ℕ}

theorem input_window (f : Word m → ℝ) (a N : ℕ) (h : a+m ≤ N) :
    (∑ x : Word N, X.prob (List.ofFn x) * f (slice (padded x) a m)) =
      ∑ x : Word m, X.prob (List.ofFn x) * f x := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc,← Equiv.sum_comp (joinEquiv a (m+b)),Fintype.sum_prod_type,sum_comm]
  have hh (x : Word a) (z : Word (m+b)) :
      slice (padded (Fin.append x z)) a m = slice (padded z) 0 m := by
    simpa using slice_right (r := m) x z 0
  simp only [joinEquiv,Equiv.coe_fn_mk,List.ofFn_fin_append,hh,← sum_mul,X.marginal_left]
  rw [← Equiv.sum_comp (joinEquiv m b),Fintype.sum_prod_type]
  simp only [joinEquiv,Equiv.coe_fn_mk,List.ofFn_fin_append,slice_left,← sum_mul,X.marginal_right]

theorem avg_window (f : Word m → Word m → ℝ) (d : ℝ) (a N : ℕ) (h : a+m ≤ N) :
    X.avg d N (fun x D => f (slice x a m) (slice D a m)) =
      ∑ x : Word m, X.prob (List.ofFn x) * ∑ D : Word m, weight d D * f x D := by
  unfold avg
  simp_rw [Mask.marginal d (f _) a N h]
  exact X.input_window (fun x => ∑ D : Word m, weight d D * f x D) a N h

theorem avg_separate (f : Word m → ℝ) {r : ℕ} (g : Word r → ℝ) (d : ℝ)
    (a b N : ℕ) (ha : a+m ≤ N) (hb : b+r ≤ N) :
    X.avg d N (fun x D => f (slice x a m) * g (slice D b r)) =
      (∑ x : Word m, X.prob (List.ofFn x) * f x) * ∑ D : Word r, weight d D * g D := by
  unfold avg
  have hh (x : Word N) :
      (∑ D : Word N, weight d D * (f (slice (padded x) a m) * g (slice (padded D) b r))) =
      f (slice (padded x) a m) * ∑ D : Word r, weight d D * g D := by
    rw [← Mask.marginal d g b N hb,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [hh]
  simp only [← mul_assoc,← sum_mul,X.input_window f a N ha]

open Lean in
run_cmd do
  for nm in #[``input_window,``avg_window,``avg_separate] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
