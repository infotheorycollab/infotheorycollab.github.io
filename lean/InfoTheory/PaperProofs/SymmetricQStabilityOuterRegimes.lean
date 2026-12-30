import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Defs
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Hypercontractivity
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Expansion
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.RationalBounds
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.MajorityPhases
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.GaussianLindeberg
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Variational
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Rademacher
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.GaussianPhase
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.DictatorRegime

/-!
# Symmetric $q$-Stability of Balanced Boolean Functions in Both Outer High-Noise Regimes

Guarded entry module for `paper/symmetric-q-stability-outer-regimes/main.tex`
(full §1.6 closure of all 9 numbered analytical results — Theorems 1–5, Propositions 1–2,
and Lemmas 1–2 — plus supporting Bonami–Beckner hypercontractivity):

- **Hypercontractivity Foundations:**
  `noiseOp_l2_le_lp`, `noiseOp_lq_le_l2`
- **Theorem 1 (`thm:expansion`):**
  `thm_expansion` — dimension-uniform $O(q^{-2})$ expansion of $2^{q-1} S_q(g, c/q)$
  and antipodal level-2 cancellation
- **Theorem 2 (`thm:majority-phases`):**
  `thm_majority_phases` — exact $1 \to 3 \to 5 \to \infty$ odd-majority phase diagram
  with golden-ratio threshold $c_{1,3} = 2 \operatorname{arcosh}((1+\sqrt{5})/2)$
- **Proposition 1 (`prop:variational`):**
  `prop_variational` — variational characterization of $V(c)$ and finite-dimensional
  Lindeberg approximation $V(c) - V_K(c) \le 3 c^2 / (K + 1)^{1/4}$
- **Proposition 2 (`prop:single-weight`):**
  `prop_single_weight` — single-macroscopic-weight exclusion
- **Theorem 3 (`thm:rademacher`):**
  `thm_rademacher_adaptive`, `thm_rademacher_global`, `thm_rademacher` — adaptive
  $C_{\mathrm{F}}(b_0)$ and global $C = 47/100$ fourth-power Rademacher comparison
- **Lemma 1 (`lem:jensen-entropy`):**
  `lem_jensen_entropy` — exact convex-Jensen binary entropy lower bound
- **Theorem 4 (`thm:gaussian-phase`):**
  `thm_gaussian_phase` — Gaussian-phase limit $V(c) = c^2/\pi$, $O_c(q^{-2})$ optimality
  of wide odd majorities, and $\Omega_{c,A}(q^2)$ Fourier-support rigidity for $c \ge 17/5$
- **Lemma 2 (`lem:dictator-leading`):**
  `lem_dictator_leading` — leading-order dictator stability and $V(c) = \log\cosh c$
  on $0 < c \le 3/2$
- **Theorem 5 (`thm:dictator-finite-q`):**
  `thm_dictator_finite_q` — exact finite-$q$, dimension-uniform dictator optimality for
  all real $q \ge q_0$ and $0 < q\rho \le 3/2$
-/

open Lean InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes in
run_cmd do
  for result in [
      -- Hypercontractivity foundations
      ``noiseOp_l2_le_lp,
      ``noiseOp_lq_le_l2,
      -- Theorem 1 (thm:expansion)
      ``thm_expansion,
      -- Theorem 2 (thm:majority-phases)
      ``thm_majority_phases,
      -- Proposition 1 (prop:variational)
      ``prop_variational,
      -- Proposition 2 (prop:single-weight)
      ``prop_single_weight,
      -- Theorem 3 (thm:rademacher)
      ``thm_rademacher_adaptive,
      ``thm_rademacher_global,
      ``thm_rademacher,
      -- Lemma 1 (lem:jensen-entropy)
      ``lem_jensen_entropy,
      -- Theorem 4 (thm:gaussian-phase)
      ``thm_gaussian_phase,
      -- Lemma 2 (lem:dictator-leading)
      ``lem_dictator_leading,
      -- Theorem 5 (thm:dictator-finite-q)
      ``thm_dictator_finite_q] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
