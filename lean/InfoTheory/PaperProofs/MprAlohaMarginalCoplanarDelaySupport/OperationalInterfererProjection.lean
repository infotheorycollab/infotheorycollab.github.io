import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.PointwiseReceptionLaw
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererQueueKernels
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalDynamics
import Lean.Util.CollectAxioms

/-! Exact autonomy of two interferers with reception eligibility given by exogenous marks. -/

open Set unitInterval

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def mprQueuePair {N : ℕ} (i j : Fin N) (q : Fin N → ℕ) : ℕ × ℕ := (q i, q j)

/-- Access and reception eligibility determine the two potential service bits. -/
def mprMarkInterfererLaw {N : ℕ} {Ω : Type*} (p : Fin N → ℝ)
    (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) (P : PMF Ω)
    (i j : Fin N) (eᵢ eⱼ : Ω → Bool) : PMF (Bool × Bool) :=
  (mprAttemptsPMF p hp).bind fun B => P.map fun w => (B i && eᵢ w, B j && eⱼ w)

private theorem mpr_queueStep_marked_coordinate {N : ℕ} {Ω : Type*}
    (decode : Ω → Finset (Fin N) → Finset (Fin N)) (i : Fin N) (e : Ω → Bool)
    (h : ∀ w S, i ∈ decode w S ↔ i ∈ S ∧ e w = true)
    (w : Ω) (Q : Fin N → ℕ) (B : Fin N → Bool) (A : Fin N → ℕ) :
    queueStep Q (decode w (mprTransmitSet Q B)) A i =
      Q i - (B i && e w).toNat + A i := by
  simp only [queueStep, h w _, mem_mprTransmitSet]
  by_cases hQ : Q i = 0
  · simp [hQ]
  · have hpos : 0 < Q i := Nat.pos_of_ne_zero hQ
    cases hb : B i <;> cases hw : e w <;> simp [hpos]

/-- Projection of the full slot transition to two queues with exogenous eligibility. -/
theorem mpr_marked_queue_kernel_pair {N : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (decode : Ω → Finset (Fin N) → Finset (Fin N))
    (hsub : ∀ w S, decode w S ⊆ S) (i j : Fin N) (eᵢ eⱼ : Ω → Bool)
    (hᵢ : ∀ w S, i ∈ decode w S ↔ i ∈ S ∧ eᵢ w = true)
    (hⱼ : ∀ w S, j ∈ decode w S ↔ j ∈ S ∧ eⱼ w = true)
    (arrivals : PMF (Fin N → ℕ)) (lamᵢ lamⱼ : I)
    (hA : arrivals.map (mprQueuePair i j) =
      (mprIndependentPair (mprBernoulli lamᵢ) (mprBernoulli lamⱼ)).map
        (fun a => (a.1.toNat, a.2.toNat)))
    (p : Fin N → ℝ) (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) (Q : Fin N → ℕ) :
    (mprQueueKernel (mprChannelOfMarks P decode hsub) arrivals p hp Q).map (mprQueuePair i j) =
      mprInterfererKernel lamᵢ lamⱼ (mprMarkInterfererLaw p hp P i j eᵢ eⱼ) (mprQueuePair i j Q) := by
  have hpoint (B : Fin N → Bool) (w : Ω) :
      (arrivals.map (queueStep Q (decode w (mprTransmitSet Q B)))).map (mprQueuePair i j) =
        (arrivals.map (mprQueuePair i j)).map
          (fun a => (Q i - (B i && eᵢ w).toNat + a.1, Q j - (B j && eⱼ w).toNat + a.2)) := by
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext A
    exact Prod.ext (mpr_queueStep_marked_coordinate decode i eᵢ hᵢ w Q B A)
      (mpr_queueStep_marked_coordinate decode j eⱼ hⱼ w Q B A)
  simp only [mprQueueKernel, mprInterfererKernel, mprMarkInterfererLaw, PMF.map_bind, PMF.bind_bind,
    mpr_marked_reception_pmf, PMF.bind_map, Function.comp_apply]
  simp_rw [hpoint, hA, PMF.map_comp]
  rfl

/-- A single-step projection identifies the exact empty-start law at each slot. -/
theorem mpr_queue_iterate_pair {N : ℕ} (C : MprChannel N) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) (i j : Fin N)
    (K : (ℕ × ℕ) → PMF (ℕ × ℕ)) (ν : ℕ → PMF (ℕ × ℕ))
    (hK : ∀ Q, (mprQueueKernel C arrivals p hp Q).map (mprQueuePair i j) =
      K (mprQueuePair i j Q))
    (h₀ : ν 0 = PMF.pure (0, 0))
    (hs : ∀ n, ν (n + 1) = (ν n).bind K) (n : ℕ) :
    (mprQueueIterate C arrivals p hp n).map (mprQueuePair i j) = ν n := by
  induction n with
  | zero =>
      simp only [mprQueueIterate, h₀, PMF.pure_map, mprQueuePair, Pi.zero_apply]
  | succ n ih =>
      simp only [mprQueueIterate, PMF.map_bind, hK, hs, ← ih, PMF.bind_map]
      rfl

open Lean Elab Command in
run_cmd do
  for n in [``mpr_marked_queue_kernel_pair, ``mpr_queue_iterate_pair] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
