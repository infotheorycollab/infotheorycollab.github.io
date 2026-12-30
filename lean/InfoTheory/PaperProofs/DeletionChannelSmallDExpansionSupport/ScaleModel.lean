import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Expansion

/-! An abstract geometric approximation by analytic pressures. The angular bound and the radius are unchanged by using one common smaller constant. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

structure ScaleModel (P : ℕ → ℂ → ℂ) (E : ℝ → ℂ) (N : ℕ) (b c B : ℝ) : Prop where
  start : 6 ≤ N
  pos : 0 < b
  decay : 0 < c
  bound : 4 ≤ B
  disk : ∀ L, N ≤ L → DiskBound (P L) (b/L) 4
  zero : ∀ L, N ≤ L → P L 0 = 0
  pair : ∀ L, N ≤ L → ∀ z : ℂ, ‖z‖ ≤ b/(L+1:ℝ) →
    ‖P (L+1) z - P L z‖ ≤ B * exp (-c*L)
  real_bound : ∀ L, N ≤ L → ∀ x : ℝ, 0 ≤ x → x ≤ b/(L * log L) →
    ‖E x - P L x‖ ≤ B * exp (-c*L)

def radius (b : ℝ) (N : ℕ) := b/(2*(N:ℝ)^2)

variable {P : ℕ → ℂ → ℂ} {E : ℝ → ℂ} {N : ℕ} {b c B : ℝ}

theorem radius_le (hb : 0 < b) (hn : 6 ≤ N) (k : ℕ) :
    2*radius b N / (k+1:ℝ) ≤ b / ((N:ℝ)+k) := by
  have ht : (6:ℝ) ≤ N := by exact_mod_cast hn
  have hs : (N:ℝ)+k ≤ N*(k+1:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) k]
  have hu : (N:ℝ) ≤ (N:ℝ)^2 := by nlinarith
  unfold radius
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (k:ℝ)+1)]

theorem ScaleModel.to_pieces (h : ScaleModel P E N b c B) :
    Pieces (pieces (fun k => P (N+k))) (radius b N) c B := by
  have hn := h.start
  have hb := h.pos
  have hc := h.decay
  have hu := h.bound
  have ha : 0 < radius b N := by unfold radius; positivity
  refine ⟨ha,hc,by linarith,?_,?_⟩
  · intro k
    have hr := radius_le hb hn k
    refine ⟨by positivity,by positivity,?_,?_⟩
    · intro z hz
      have hz' : ‖z‖ ≤ b/((N+k:ℕ):ℝ) := by rw [Nat.cast_add]; exact le_trans hz hr
      have hh := (h.disk (N+k) (by omega)).analytic z hz'
      cases k with
      | zero => exact hh
      | succ k =>
        have h₁ := (h.disk (N+k) (by omega)).analytic z
          (le_trans hz' (div_le_div_of_nonneg_left hb.le (by positivity) (by push_cast; linarith)))
        exact hh.sub h₁
    · intro z hz
      have hz' := hz.trans hr
      cases k with
      | zero =>
        simpa [pieces] using ((h.disk N le_rfl).bound z (by simpa using hz')).trans hu
      | succ k =>
        apply le_trans (h.pair (N+k) (by omega) z (by push_cast at hz' ⊢; rwa [add_assoc]))
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (by exact_mod_cast (show k+1 ≤ N+k by omega))
          (by linarith)
  · intro k
    cases k with
    | zero => exact h.zero N le_rfl
    | succ k => simp [pieces,h.zero _ (show N+(k+1) ≥ N by omega),
        h.zero _ (show N+k ≥ N by omega)]

open Lean in
run_cmd do
  for nm in #[``radius_le,``ScaleModel.to_pieces] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
