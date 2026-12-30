import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ShiftTail

/-! The normalized shortened probabilities have a common bound and an error linear in the maximal length times the deletion parameter. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

def rawRatio (a : ℝ) (t z : ℂ) (i : ℕ) := rawC a t z (i+1)*(2:ℂ)^(i+1)

def rawConstant (K : ℝ) := 2*K*(1+tailConstant)
def rawCap (K : ℝ) := K+rawConstant K

variable {a K : ℝ} {t z : ℂ} {k i : ℕ}

theorem rawConstant_nonneg (hK : 0 ≤ K) : 0 ≤ rawConstant K := by
  have := tail_nonneg
  unfold rawConstant
  positivity

theorem ScoreBound.approx (h : ScoreBound a t k K) (hi : i < k)
    (hz : (k:ℝ)*‖z‖ ≤ 1/2) :
    ‖rawRatio a t z i - (1+t*centered a i)‖ ≤ rawConstant K*(k*‖z‖) := by
  obtain ⟨hs,hb⟩ := h.shift hi hz
  have hu : (i+1:ℝ) ≤ k := by exact_mod_cast hi
  have ht : (↑(i+1:ℕ):ℝ)*‖z‖ ≤ k*‖z‖ :=
    mul_le_mul_of_nonneg_right (by simpa using hu) (norm_nonneg z)
  obtain ⟨hx,hy⟩ := stay_bound (ht.trans hz)
  have hw : ‖1+t*centered a i‖ ≤ K := by simpa using h i hi 0
  have hK := (norm_nonneg _).trans hw
  rw [rawRatio,rawShift_sum a t z i hs]
  let x := (1-z)^(i+1)
  let y := 1+t*centered a i
  let S := ∑' j, rawShift a t z i j
  rw [show x*S-y = x*(S-y)+(x-1)*y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul hy hb (norm_nonneg _) (by norm_num))
    (mul_le_mul hx hw (norm_nonneg _) (by positivity))).trans ?_
  unfold rawConstant
  linarith [mul_le_mul_of_nonneg_right ht hK]

theorem ScoreBound.cap (h : ScoreBound a t k K) (hi : i < k)
    (hz : (k:ℝ)*‖z‖ ≤ 1/2) : ‖rawRatio a t z i‖ ≤ rawCap K := by
  have hw : ‖1+t*centered a i‖ ≤ K := by simpa using h i hi 0
  have hn := rawConstant_nonneg ((norm_nonneg _).trans hw)
  have ht := (norm_sub_norm_le _ _).trans (h.approx hi hz)
  unfold rawCap
  linarith [mul_le_mul_of_nonneg_left hz hn]

open Lean in
run_cmd do
  for nm in #[``rawConstant_nonneg,``ScoreBound.approx,``ScoreBound.cap] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
