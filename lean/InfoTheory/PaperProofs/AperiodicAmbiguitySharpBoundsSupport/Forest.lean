module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Phases

/-! Exponential bound for ordered edges with a fresh first vertex. No
independence assumption on overlapping summands is required. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar Real
open scoped ComplexConjugate
open Complex (I)

theorem rotate_edge {α : Type} [Fintype α] (e : Equiv.Perm α) (X Y : α → ℂ)
    (hx : ∀ u, X (e u) = I * X u) (hy : ∀ u, Y (e u) = Y u)
    (b : ℝ) (hb : ∀ u, ‖X u‖ = b) :
    ∑ u, exp (X u + Y u).re ≤ exp (b^2/4) * ∑ u, exp (Y u).re := by
  let F := fun a : ℂ => ∑ u, exp (a*X u + Y u).re
  have ht (a : ℂ) : F a = F (a*I) := by
    unfold F
    rw [← Equiv.sum_comp e (fun u => exp (a*X u + Y u).re)]
    simp only [hx, hy, mul_assoc]
  have h1 : F 1 = F I := by simpa using ht 1
  have h2 : F I = F (-1) := by simpa using ht I
  have h3 : F (-1) = F (-I) := by simpa using ht (-1)
  have h : F 1 + F I + F (-1) + F (-I) ≤ 4 * (exp (b^2/4) * ∑ u, exp (Y u).re) := by
    unfold F
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum]
    refine sum_le_sum fun u _ => ?_
    simp only [Complex.add_re, exp_add, one_mul, neg_mul]
    have he := four_point (X u)
    rw [hb] at he
    convert mul_le_mul_of_nonneg_right he (exp_pos (Y u).re).le using 1 <;> ring
  have hh : F 1 ≤ exp (b^2/4) * ∑ u, exp (Y u).re := by linarith
  simpa only [F, one_mul] using hh

variable {β : Type} [DecidableEq β] [Fintype β] {m : ℕ}
abbrev PhaseSpace (β : Type) := β → ZMod 4

def term (l r : Fin m → β) (c : Fin m → ℂ) (u : PhaseSpace β) (i : Fin m) :=
    ZMod.stdAddChar (u (l i)) * conj (ZMod.stdAddChar (u (r i))) * c i

theorem forest (l r : Fin m → β) (c : Fin m → ℂ) (b : ℝ)
    (hl : Function.Injective l) (hr : ∀ i j, i ≤ j → l i ≠ r j) (hc : ∀ i, ‖c i‖ = b)
    (s : Finset (Fin m)) :
    ∑ u, exp (∑ i ∈ s, term l r c u i).re ≤
      Fintype.card (PhaseSpace β) * exp (s.card * b^2/4) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    let k := s.min' h
    have hk : k ∈ s := min'_mem _ _
    let t := s.erase k
    have ht : k ∉ t := notMem_erase _ _
    have hs : insert k t = s := insert_erase hk
    have hi := ih t (erase_ssubset hk)
    let e := Equiv.addRight (fun x : β => if x = l k then (1 : ZMod 4) else 0)
    let X := fun u => term l r c u k
    let Y := fun u => ∑ i ∈ t, term l r c u i
    have hx (u) : X (e u) = I * X u := by
      have hne := (hr k k le_rfl).symm
      simp [X, term, e, hne, map_add_eq_mul, quartic_root]
      ring
    have hy (u) : Y (e u) = Y u := by
      refine sum_congr rfl fun i h => ?_
      have hl' : l i ≠ l k := hl.ne (mem_erase.mp h).1
      have hr' := (hr k i (min'_le _ _ (mem_erase.mp h).2)).symm
      simp [term, e, hl', hr']
    have hn (u) : ‖X u‖ = b := by simp [X, term, hc, ZMod.stdAddChar_apply]
    calc
      _ = ∑ u, exp (X u + Y u).re := by
        rw [← hs]
        simp only [sum_insert ht, X, Y]
      _ ≤ _ := rotate_edge e X Y hx hy b hn
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (exp_pos _).le
      _ = _ := by
        have hc' : s.card = t.card + 1 := by rw [← hs, card_insert_of_notMem ht]
        rw [hc', mul_left_comm, ← exp_add]
        push_cast
        ring_nf

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
