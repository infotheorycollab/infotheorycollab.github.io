import Mathlib.Analysis.Complex.LocallyUniformLimit
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LastRun

/-! Uniform geometric envelopes propagate through tail summation. The bounds are chosen for the fixed deletion disk. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Renewal

def ρ := (10001/20000 : ℝ)

theorem rho_range : 1/2 ≤ ρ ∧ ρ ≤ 2/3 := by norm_num [ρ]

theorem rho_pos : 0 < ρ := by norm_num [ρ]

theorem rho_lt : ρ < 1 := by norm_num [ρ]

def region (τ : ℝ) := {t : ℂ | ‖t‖ < τ}

def suffix (v : ℂ → ℕ → ℂ) (t : ℂ) (k : ℕ) := ∑' j : ℕ, v t (j+k)

structure Envelope (v : ℂ → ℕ → ℂ) (τ B : ℝ) : Prop where
  nonneg : 0 ≤ B
  diff : ∀ k, DifferentiableOn ℂ (fun t => v t k) (region τ)
  bound : ∀ t, ‖t‖ < τ → ∀ k, ‖v t k‖ ≤ B*ρ^k

variable {v : ℂ → ℕ → ℂ} {τ B : ℝ}

theorem Envelope.restrict (h : Envelope v τ B) {δ : ℝ} (he : δ ≤ τ) :
    Envelope v δ B := by
  exact ⟨h.nonneg,fun k => (h.diff k).mono (fun _ ht => lt_of_lt_of_le ht he),
    fun t ht => h.bound t (ht.trans_le he)⟩

theorem Envelope.suffix (h : Envelope v τ B) :
    Envelope (Embedding.suffix v) τ (3*B) := by
  have hb := h.nonneg
  have hr := rho_pos
  have hh (k) := (hasSum_geometric_of_lt_one hr.le rho_lt).mul_left (B*ρ^k)
  have ht (k j : ℕ) (t : ℂ) (hz : t ∈ region τ) : ‖v t (j+k)‖ ≤ B*ρ^k * ρ^j := by
    rw [mul_assoc,← pow_add,Nat.add_comm k]
    exact h.bound t hz _
  refine ⟨by positivity,fun k => ?_,?_⟩
  · exact Complex.differentiableOn_tsum_of_summable_norm (F := fun j t => v t (j+k))
      (hh k).summable (fun j => h.diff _) (isOpen_lt continuous_norm continuous_const) (ht k)
  intro t hz k
  have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg (v t (j+k)))
    (fun j => ht k j t hz) (hh k).summable
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine (hs.tsum_le_tsum (fun j => ht k j t hz) (hh k).summable).trans ?_
  rw [(hh k).tsum_eq]
  have hw : (1-ρ)⁻¹ ≤ 3 := by norm_num [ρ]
  exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ B*ρ^k)).trans_eq (by ring)

theorem suffix_real {p : RunLaw} {t : ℂ} (h : ∀ k, v t k = (p.mass k:ℂ)) (k : ℕ) :
    suffix v t k = (p.tail k:ℂ) := by
  have ht := p.total.summable.sum_add_tsum_nat_add k
  rw [p.total.tsum_eq] at ht
  simp_rw [suffix,h,← Complex.ofReal_tsum,RunLaw.tail]
  exact congrArg Complex.ofReal (by linarith)

open Lean in
run_cmd do
  for nm in #[``rho_range,``rho_pos,``rho_lt,``Envelope.restrict,``Envelope.suffix,``suffix_real] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
