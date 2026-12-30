import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapTruncation

/-! The complex geometric gap average is unchanged by adjoining unused trailing gaps. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {t : ℂ} {C : ℝ}

theorem gap_absolute {F : (Fin n → ℕ) → ℂ} (hf : ∀ k, ‖F k‖ ≤ C) (ht : ‖t‖ < 1) :
    Summable (fun k => ‖gapTerm t F k‖) := by
  simpa using (weighted_gap_bound (t := t) hf (show (0:ℝ) ≤ 1 by norm_num)
    (by simpa using ht)).1

theorem gap_unit (ht : ‖t‖ < 1) (n : ℕ) :
    HasSum (gapTerm (n := n) t (fun _ => 1)) 1 := by
  have hu : 1-t ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [← h,norm_one] at ht
    exact lt_irrefl _ ht)
  induction n with
  | zero =>
    convert hasSum_fintype (gapTerm (n := 0) t (fun _ => 1)) using 1
    simp [gapTerm]
  | succ n ih =>
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n+1) → ℕ) := Fin.consEquiv (fun _ => ℕ)
    have hh : HasSum (fun i : ℕ => (1-t)*t^i) 1 := by
      simpa only [mul_inv_cancel₀ hu] using (hasSum_geometric_of_norm_lt_one ht).mul_left (1-t)
    have ha : Summable (fun i : ℕ => ‖(1-t) * t^i‖) := by
      simp only [norm_mul,norm_pow]
      exact (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left _
    have hb := gap_absolute (n := n) (F := fun _ => 1) (C := 1) (by simp) ht
    have hc := summable_mul_of_summable_norm (f := fun i : ℕ => (1-t)*t^i)
      (g := gapTerm (n := n) t (fun _ => 1)) ha hb
    have hs := HasSum.mul hh ih hc
    rw [← e.hasSum_iff]
    convert hs using 1
    · funext p
      simp [e,gapTerm,Fin.sum_univ_succ,pow_add,pow_succ]
      ring
    · simp

theorem gap_extend {m : ℕ} (h : m ≤ n) (ht : ‖t‖ < 1)
    (F : (Fin m → ℕ) → ℂ) (hf : ∀ k, ‖F k‖ ≤ C) :
    gapSum t (fun k : Fin n → ℕ => F (k ∘ Fin.castLE h)) = gapSum t F := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have ha := gap_absolute hf ht
  have hb := gap_absolute (n := r) (F := fun _ => 1) (C := 1) (by simp) ht
  have hs := HasSum.mul ha.of_norm.hasSum (gap_unit ht r) (summable_mul_of_summable_norm ha hb)
  rw [mul_one] at hs
  unfold gapSum
  apply HasSum.tsum_eq
  rw [← (Fin.appendEquiv (α := ℕ) m r).hasSum_iff]
  convert hs using 1
  funext p
  have he : Fin.append p.1 p.2 ∘ Fin.castLE h = p.1 := by
    funext i
    exact Fin.append_left _ _ _
  simp only [Function.comp_apply,Fin.appendEquiv,Equiv.coe_fn_mk,gapTerm,he,Fin.sum_univ_add,
    Fin.append_left,Fin.append_right,pow_add]
  ring

open Lean in
run_cmd do
  for nm in #[``gap_absolute,``gap_unit,``gap_extend] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
