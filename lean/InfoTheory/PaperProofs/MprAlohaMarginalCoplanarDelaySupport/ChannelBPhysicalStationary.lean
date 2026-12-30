import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBActualProjection
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBExactProbabilities
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBComplexPGF
import Lean.Util.CollectAxioms

/-! The rational invariant law governs the ordinary-user pair in the actual
three-user half-capture queue. -/

open Set unitInterval

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def channelBHalfNetworkKernel (ε : I) (p lam : Fin 3 → I) :
    (Fin 3 → ℕ) → PMF (Fin 3 → ℕ) :=
  mprQueueKernel (channelB ((1 : ℝ) / 2) ε (by norm_num) le_rfl ε.2.1 ε.2.2)
    (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
    (fun i => (p i : ℝ)) (fun i => (p i).2)

/-- The ordinary-user projection follows the autonomous half-capture law
for every initial law of the actual three-user queue. -/
theorem channel_b_physical_pair_bind (ε : I) (p lam : Fin 3 → I)
    (hp₂ : p 1 = 1) (hp₃ : p 2 = 1) (ν : PMF (Fin 3 → ℕ)) :
    (ν.bind (channelBHalfNetworkKernel ε p lam)).map (mprQueuePair 1 2) =
      (ν.map (mprQueuePair 1 2)).bind (channelBHalfKernel (lam 1) (lam 2)) := by
  rw [PMF.map_bind, PMF.bind_map]
  exact congrArg (ν.bind) (funext (channelB_actual_half_kernel ε p lam hp₂ hp₃))

/-- The exact invariant PGF of the actual projected pair. Its invariance does
not require stability of the first user's queue. -/
theorem channel_b_physical_stationary_pgf (ε : I) (p lam : Fin 3 → I)
    (hp₂ : p 1 = 1) (hp₃ : p 2 = 1)
    (h₂ : 0 < (lam 1 : ℝ)) (h₂h : (lam 1 : ℝ) < 1/2)
    (h₃ : 0 < (lam 2 : ℝ)) (h₃h : (lam 2 : ℝ) < 1/2) :
    ∃ π : PMF (ℕ × ℕ),
      (∀ ν : PMF (Fin 3 → ℕ), ν.map (mprQueuePair 1 2) = π →
        (ν.bind (channelBHalfNetworkKernel ε p lam)).map (mprQueuePair 1 2) = π) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        mprPairPGF π x y = channelB_PGF (lam 1) (lam 2) x y := by
  obtain ⟨π, ⟨hπ, hpgf⟩, _⟩ := channel_b_half_actual_stationary (lam 1) (lam 2) h₂ h₂h h₃ h₃h
  refine ⟨π, ?_, hpgf⟩
  intro ν hν
  rw [channel_b_physical_pair_bind ε p lam hp₂ hp₃, hν, hπ]

/-- The physical invariant pair has the exact empty and joint-busy probabilities. -/
theorem channel_b_physical_stationary_probabilities (ε : I) (p lam : Fin 3 → I)
    (hp₂ : p 1 = 1) (hp₃ : p 2 = 1)
    (h₂ : 0 < (lam 1 : ℝ)) (h₂h : (lam 1 : ℝ) < 1/2)
    (h₃ : 0 < (lam 2 : ℝ)) (h₃h : (lam 2 : ℝ) < 1/2) :
    let a : ℝ := lam 1
    let b : ℝ := lam 2
    ∃ π : PMF (ℕ × ℕ),
      (∀ ν : PMF (Fin 3 → ℕ), ν.map (mprQueuePair 1 2) = π →
        (ν.bind (channelBHalfNetworkKernel ε p lam)).map (mprQueuePair 1 2) = π) ∧
      (π (0,0)).toReal = (1 - 2*a) * (1 - 2*b) * (1 - a - b) / ((1 - a) * (1 - b)) ∧
      mprExpectation π (fun q => mprBusyTest q.1 * mprBusyTest q.2) =
        4*a*b - a*b*(1 - 2*a)*(1 - 2*b) / ((1 - a) * (1 - b)) := by
  obtain ⟨π, hπ, h00, h11⟩ := channel_b_half_actual_probabilities (lam 1) (lam 2) h₂ h₂h h₃ h₃h
  exact ⟨π, fun ν hν => by rw [channel_b_physical_pair_bind ε p lam hp₂ hp₃, hν, hπ], h00, h11⟩

/-- The unique invariant law of the physical ordinary-user pair has the
displayed rational PGF on the entire closed complex unit bidisk. -/
theorem channel_b_physical_stationary_complex_pgf (ε : I) (p lam : Fin 3 → I)
    (hp₂ : p 1 = 1) (hp₃ : p 2 = 1)
    (h₂ : 0 < (lam 1 : ℝ)) (h₂h : (lam 1 : ℝ) < 1/2)
    (h₃ : 0 < (lam 2 : ℝ)) (h₃h : (lam 2 : ℝ) < 1/2) :
    let r := (1 - (lam 1 : ℝ)) / lam 1
    let s := (1 - (lam 2 : ℝ)) / lam 2
    ∃ π : PMF (ℕ × ℕ),
      (∀ ν : PMF (Fin 3 → ℕ), ν.map (mprQueuePair 1 2) = π →
        (ν.bind (channelBHalfNetworkKernel ε p lam)).map (mprQueuePair 1 2) = π) ∧
      (∀ ν : PMF (ℕ × ℕ), ν.bind (channelBHalfKernel (lam 1) (lam 2)) = ν ↔ ν = π) ∧
      ∀ (x y : ℂ), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        (∑' z : ℕ × ℕ, ((π z).toReal : ℂ) * (x ^ z.1 * y ^ z.2)) =
          (channelBRationalNorm r s : ℂ) *
            ((x + r) * (y + s) * ((r : ℂ) * s - x * y) /
              (((r : ℂ) - x) * ((s : ℂ) - y) * ((r : ℂ) * s - x) * ((r : ℂ) * s - y))) := by
  intro r s
  obtain ⟨⟨hr, hs, _⟩, _, _, _, _⟩ := theorem2_part1_rational_pgf h₂ h₂h h₃ h₃h
  obtain ⟨π, ⟨hπ, hpgf⟩, _⟩ := channel_b_half_actual_stationary (lam 1) (lam 2) h₂ h₂h h₃ h₃h
  have hcoeff : π = channelBCoefficientPMF r s hr hs := by
    apply channel_b_pgf_injective
    intro x hx y hy
    exact (hpgf x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)).trans
      (channel_b_coefficient_pmf_pgf hr hs hx.1.le hx.2.le hy.1.le hy.2.le).symm
  refine ⟨π, ?_, ?_, ?_⟩
  · intro ν hν
    rw [channel_b_physical_pair_bind ε p lam hp₂ hp₃, hν, hπ]
  · intro ν
    refine ⟨fun hν => channelBHalf_invariant_unique _ _ (h₂h.trans (by norm_num))
      (h₃h.trans (by norm_num)) ν π hν hπ, ?_⟩
    rintro rfl
    exact hπ
  · intro x y hx hy
    rw [hcoeff]
    exact channel_b_coefficient_pmf_pgf_complex hr hs hx hy

open Lean Elab Command in
run_cmd do
  for n in [``channel_b_physical_pair_bind, ``channel_b_physical_stationary_pgf,
      ``channel_b_physical_stationary_probabilities, ``channel_b_physical_stationary_complex_pgf] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
