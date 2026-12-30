import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererQueueKernels
import Lean.Util.CollectAxioms

/-! Empty-start queue probabilities of the autonomous two-interferer kernel. -/

open unitInterval

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def mprInterfererIterate (lam₂ lam₃ : I) (D : PMF (Bool × Bool)) : ℕ → PMF (ℕ × ℕ)
  | 0 => PMF.pure (0, 0)
  | n + 1 => (mprInterfererIterate lam₂ lam₃ D n).bind (mprInterfererKernel lam₂ lam₃ D)

def mprGeoIterate (lam srv : I) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | n + 1 => (mprGeoIterate lam srv n).bind (mprGeoGeoKernel lam srv)

theorem mpr_interferer_iterate_fst (lam₂ lam₃ srv₂ : I) (D : PMF (Bool × Bool))
    (hD : D.map Prod.fst = mprBernoulli srv₂) (n : ℕ) :
    (mprInterfererIterate lam₂ lam₃ D n).map Prod.fst = mprGeoIterate lam₂ srv₂ n := by
  induction n with
  | zero => simp [mprInterfererIterate, mprGeoIterate, PMF.pure_map]
  | succ n ih =>
    simp only [mprInterfererIterate, mprGeoIterate, PMF.map_bind,
      mpr_interferer_kernel_fst lam₂ lam₃ D srv₂ hD, ← ih, PMF.bind_map]
    rfl

open Lean Elab Command in
run_cmd do
  for n in [``mprInterfererIterate, ``mprGeoIterate, ``mpr_interferer_iterate_fst] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
