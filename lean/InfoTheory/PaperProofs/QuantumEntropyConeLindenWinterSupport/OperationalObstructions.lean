import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.TangentCone

/-!
# Operational Obstructions: Quantum Information Bottleneck, Non-Interactive Agreement,
# and Separable Operational Separation (Theorems 7, 8, and 9)

Formalizes:
- **Theorem 7 (`thm:bottleneck`):**
  - `bottleneck_and_two_output_bounds`: six-party pure-state SSA/data-processing derivation of
    $I(X:B) - \frac{1}{3} I(X:R) \le \frac{2}{3} a + g$ and $I(X:B) + I(Y:B) \le 2(a + g)$.
  - `squashed_entanglement_bounds`: $b - a - g \le E_{\mathrm{sq}}(B:CDE) \le b - m/2$.
  - `bottleneck_uniform_convergence`: uniform convergence of $f_n(q)$ on $q \in [0, \infty)$
    to $\min(q/3, 2t)$, two-output average $\to t$, and $E_{\mathrm{sq}}(B:CDE) \to 2t$.
- **Theorem 8 (`thm:agreement`):**
  - `agreement_converse_general`: $p H(U|F=1) \le \delta + 3 h_2(p)$.
  - `agreement_converse_exact` & `agreement_uniform_ceiling`: at $\delta = 0$,
    $H(U|F=1) \le 3\log_2(1/p)$ and hence $p \le N^{-1/3}$ for uniform agreement on $N$ labels.
  - `classical_agreement_k_cubed` & `classical_agreement_general_N`: for every integer $k \ge 2$
    and $N = k^3$, exact $r \ge \frac{11}{13k} > \frac{1}{2k}$, $0 < w(c,d) < 3/2 < 2$,
    valid distribution $\nu$, exact $p = \frac{1}{16k} + \frac{3}{16N}$,
    $p\log_2 N / h_2(p) \to 3$, and $p \ge \frac{1}{128} N^{-1/3}$ for all $N \ge 2$.
- **Theorem 9 (`thm:operational-sep`):**
  - `operational_sep_marginals`: convergence of all seven nonempty $ABC$ marginals to $h(T)$.
  - `operational_sep_channel_uncertainty`, `operational_sep_pair_sum`, &
    `operational_sep_bottleneck`: MUB channel uncertainty from `BertaUncertaintyRel`,
    $n$-copy tensorization, and uniform convergence to $\min(q/3, 2)$.
  - `operational_sep_extension_impossibility`: 6-key coincidence formula $p_* = \frac{1}{6}(1 + 2/d + 3/d^2)$
    and Theorem 8(1) forcing $\liminf_{\ell\to\infty} \delta(\sigma^{(\ell)}) \ge 1/3$.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter

open InfoTheory InfoTheory.Problems.QuantumEntropyConeFourParty
open InfoTheory.Known.Certificates.QuantumEntropyConeFourParty

/-! ### Theorem 7: Quantum Information Bottleneck and Squashed Entanglement Saturation -/

/-- Six-party mutual information `I(U:V)` for `s : Finset (Fin 6) → ℝ`. -/
def mi6 (s : Finset (Fin 6) → ℝ) (U V : Finset (Fin 6)) : ℝ :=
  s U + s V - s (U ∪ V)

/-- Six-party conditional mutual information `I(U:V|W)` for `s : Finset (Fin 6) → ℝ`. -/
def cmi6 (s : Finset (Fin 6) → ℝ) (U V W : Finset (Fin 6)) : ℝ :=
  s (U ∪ W) + s (V ∪ W) - s W - s (U ∪ V ∪ W)

/-- **Theorem 7(1)–(3) (`eq:qib-bound`, two-output splitting, squashed entanglement):**
    On any six-party pure-state entropy function `s : Finset (Fin 6) → ℝ`
    (parties `0=X, 1=Y, 2=B, 3=C, 4=D, 5=E`, with `s(Tᶜ) = s(T)` and SSA `s(U∪V) + s(U∩V) ≤ s(U) + s(V)`):
    setting `a = S(XY)`, `b = S(B)`, `m = I(XY:B)`,
    `δ = I(XY:B|C) + I(XY:B|D) + I(C:D)`, `g = δ - m`,
    `x = I(X:B)`, `y = I(Y:B)`, `qX = I(X:BCDE)`, `qY = I(Y:BCDE)`:
    1. `x - (1/3) * qX ≤ (2/3) * a + g`,
    2. `x + y ≤ 2 * (a + g)`,
    3. `2 * (b - a - g) ≤ I(B:CDE|X)` and `I(B:CDE) = 2 * b - m`. -/
theorem bottleneck_and_two_output_bounds (s : Finset (Fin 6) → ℝ)
    (hsym : ∀ T : Finset (Fin 6), s Tᶜ = s T)
    (hssa : ∀ U V : Finset (Fin 6), s (U ∪ V) + s (U ∩ V) ≤ s U + s V) :
    let a := s {0, 1}
    let b := s {2}
    let m := mi6 s {0, 1} {2}
    let δ := cmi6 s {0, 1} {2} {3} + cmi6 s {0, 1} {2} {4} + mi6 s {3} {4}
    let g := δ - m
    let x := mi6 s {0} {2}
    let y := mi6 s {1} {2}
    let qX := mi6 s {0} {2, 3, 4, 5}
    x - (1 / 3) * qX ≤ (2 / 3) * a + g ∧
    x + y ≤ 2 * (a + g) ∧
    2 * (b - a - g) ≤ cmi6 s {2} {3, 4, 5} {0} ∧
    mi6 s {2} {3, 4, 5} = 2 * b - m := by
  dsimp only
  -- Helper: CMI ≥ 0 from SSA
  have hcmi_nn : ∀ U V W : Finset (Fin 6), Disjoint U V → Disjoint U W → Disjoint V W →
      0 ≤ cmi6 s U V W := by
    intro U V W huv huw hvw
    have h := hssa (U ∪ W) (V ∪ W)
    have hu : (U ∪ W) ∪ (V ∪ W) = U ∪ V ∪ W := by
      ext z; simp only [Finset.mem_union]; tauto
    have hi : (U ∪ W) ∩ (V ∪ W) = W := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hz1 | hz1, hz2 | hz2⟩
        · exact False.elim (Finset.disjoint_left.mp huv hz1 hz2)
        · exact hz2
        · exact hz1
        · exact hz1
      · intro hz; exact ⟨Or.inr hz, Or.inr hz⟩
    rw [hu, hi] at h
    unfold cmi6; linarith
  -- Required SSA nonnegativity instances:
  have h1 : 0 ≤ cmi6 s {0} {3} {2} := hcmi_nn {0} {3} {2} (by decide) (by decide) (by decide)
  have h2 : 0 ≤ cmi6 s {0} {4} {2} := hcmi_nn {0} {4} {2} (by decide) (by decide) (by decide)
  have h3 : 0 ≤ cmi6 s {1} {2} {0, 3} := hcmi_nn {1} {2} {0, 3} (by decide) (by decide) (by decide)
  have h4 : 0 ≤ cmi6 s {1} {2} {0, 4} := hcmi_nn {1} {2} {0, 4} (by decide) (by decide) (by decide)
  have h5 : 0 ≤ cmi6 s {3} {4} {0} := hcmi_nn {3} {4} {0} (by decide) (by decide) (by decide)
  have h6 : 0 ≤ cmi6 s {0} {5} {3, 4} := hcmi_nn {0} {5} {3, 4} (by decide) (by decide) (by decide)
  -- Symmetric instances for Y (swap 0 ↔ 1):
  have k1 : 0 ≤ cmi6 s {1} {3} {2} := hcmi_nn {1} {3} {2} (by decide) (by decide) (by decide)
  have k2 : 0 ≤ cmi6 s {1} {4} {2} := hcmi_nn {1} {4} {2} (by decide) (by decide) (by decide)
  have k3 : 0 ≤ cmi6 s {0} {2} {1, 3} := hcmi_nn {0} {2} {1, 3} (by decide) (by decide) (by decide)
  have k4 : 0 ≤ cmi6 s {0} {2} {1, 4} := hcmi_nn {0} {2} {1, 4} (by decide) (by decide) (by decide)
  have k5 : 0 ≤ cmi6 s {3} {4} {1} := hcmi_nn {3} {4} {1} (by decide) (by decide) (by decide)
  have k6 : 0 ≤ cmi6 s {1} {5} {3, 4} := hcmi_nn {1} {5} {3, 4} (by decide) (by decide) (by decide)
  -- Six-party purity identities:
  have p1 : s {2, 3, 4, 5} = s {0, 1} := by
    rw [show ({2, 3, 4, 5} : Finset (Fin 6)) = ({0, 1} : Finset (Fin 6))ᶜ by decide, hsym]
  have p2 : s {0, 2, 3, 4, 5} = s {1} := by
    rw [show ({0, 2, 3, 4, 5} : Finset (Fin 6)) = ({1} : Finset (Fin 6))ᶜ by decide, hsym]
  have p3 : s {1, 2, 3, 4, 5} = s {0} := by
    rw [show ({1, 2, 3, 4, 5} : Finset (Fin 6)) = ({0} : Finset (Fin 6))ᶜ by decide, hsym]
  have p4 : s {0, 3, 4, 5} = s {1, 2} := by
    rw [show ({0, 3, 4, 5} : Finset (Fin 6)) = ({1, 2} : Finset (Fin 6))ᶜ by decide, hsym]
  have p5 : s {1, 3, 4, 5} = s {0, 2} := by
    rw [show ({1, 3, 4, 5} : Finset (Fin 6)) = ({0, 2} : Finset (Fin 6))ᶜ by decide, hsym]
  have p6 : s {3, 4, 5} = s {0, 1, 2} := by
    rw [show ({3, 4, 5} : Finset (Fin 6)) = ({0, 1, 2} : Finset (Fin 6))ᶜ by decide, hsym]
  -- Normalize Finset unions (3-way before 2-way, plus intermediate forms)
  unfold mi6 cmi6 at h1 h2 h3 h4 h5 h6 k1 k2 k3 k4 k5 k6 ⊢
  have u3_2 : ({3} ∪ {2} : Finset (Fin 6)) = {2, 3} := by decide
  have u4_2 : ({4} ∪ {2} : Finset (Fin 6)) = {2, 4} := by decide
  have u01_2 : ({0, 1} ∪ {2} : Finset (Fin 6)) = {0, 1, 2} := by decide
  have u01_3 : ({0, 1} ∪ {3} : Finset (Fin 6)) = {0, 1, 3} := by decide
  have u01_4 : ({0, 1} ∪ {4} : Finset (Fin 6)) = {0, 1, 4} := by decide
  have u2_3 : ({2} ∪ {3} : Finset (Fin 6)) = {2, 3} := by decide
  have u2_4 : ({2} ∪ {4} : Finset (Fin 6)) = {2, 4} := by decide
  have u3_4 : ({3} ∪ {4} : Finset (Fin 6)) = {3, 4} := by decide
  have u012_3 : ({0, 1, 2} ∪ {3} : Finset (Fin 6)) = {0, 1, 2, 3} := by decide
  have u012_4 : ({0, 1, 2} ∪ {4} : Finset (Fin 6)) = {0, 1, 2, 4} := by decide
  have u0_2 : ({0} ∪ {2} : Finset (Fin 6)) = {0, 2} := by decide
  have u1_2 : ({1} ∪ {2} : Finset (Fin 6)) = {1, 2} := by decide
  have u0_3 : ({0} ∪ {3} : Finset (Fin 6)) = {0, 3} := by decide
  have u1_3 : ({1} ∪ {3} : Finset (Fin 6)) = {1, 3} := by decide
  have u0_4 : ({0} ∪ {4} : Finset (Fin 6)) = {0, 4} := by decide
  have u1_4 : ({1} ∪ {4} : Finset (Fin 6)) = {1, 4} := by decide
  have u03_2 : ({0, 3} ∪ {2} : Finset (Fin 6)) = {0, 2, 3} := by decide
  have u04_2 : ({0, 4} ∪ {2} : Finset (Fin 6)) = {0, 2, 4} := by decide
  have u13_2 : ({1, 3} ∪ {2} : Finset (Fin 6)) = {1, 2, 3} := by decide
  have u14_2 : ({1, 4} ∪ {2} : Finset (Fin 6)) = {1, 2, 4} := by decide
  have u1_03 : ({1} ∪ {0, 3} : Finset (Fin 6)) = {0, 1, 3} := by decide
  have u2_03 : ({2} ∪ {0, 3} : Finset (Fin 6)) = {0, 2, 3} := by decide
  have u12_03 : ({1, 2} ∪ {0, 3} : Finset (Fin 6)) = {0, 1, 2, 3} := by decide
  have u1_04 : ({1} ∪ {0, 4} : Finset (Fin 6)) = {0, 1, 4} := by decide
  have u2_04 : ({2} ∪ {0, 4} : Finset (Fin 6)) = {0, 2, 4} := by decide
  have u12_04 : ({1, 2} ∪ {0, 4} : Finset (Fin 6)) = {0, 1, 2, 4} := by decide
  have u0_13 : ({0} ∪ {1, 3} : Finset (Fin 6)) = {0, 1, 3} := by decide
  have u2_13 : ({2} ∪ {1, 3} : Finset (Fin 6)) = {1, 2, 3} := by decide
  have u02_13 : ({0, 2} ∪ {1, 3} : Finset (Fin 6)) = {0, 1, 2, 3} := by decide
  have u0_14 : ({0} ∪ {1, 4} : Finset (Fin 6)) = {0, 1, 4} := by decide
  have u2_14 : ({2} ∪ {1, 4} : Finset (Fin 6)) = {1, 2, 4} := by decide
  have u02_14 : ({0, 2} ∪ {1, 4} : Finset (Fin 6)) = {0, 1, 2, 4} := by decide
  have u3_0 : ({3} ∪ {0} : Finset (Fin 6)) = {0, 3} := by decide
  have u4_0 : ({4} ∪ {0} : Finset (Fin 6)) = {0, 4} := by decide
  have u34_0 : ({3, 4} ∪ {0} : Finset (Fin 6)) = {0, 3, 4} := by decide
  have u3_1 : ({3} ∪ {1} : Finset (Fin 6)) = {1, 3} := by decide
  have u4_1 : ({4} ∪ {1} : Finset (Fin 6)) = {1, 4} := by decide
  have u34_1 : ({3, 4} ∪ {1} : Finset (Fin 6)) = {1, 3, 4} := by decide
  have u0_34 : ({0} ∪ {3, 4} : Finset (Fin 6)) = {0, 3, 4} := by decide
  have u1_34 : ({1} ∪ {3, 4} : Finset (Fin 6)) = {1, 3, 4} := by decide
  have u5_34 : ({5} ∪ {3, 4} : Finset (Fin 6)) = {3, 4, 5} := by decide
  have u05 : ({0} ∪ {5} : Finset (Fin 6)) = {0, 5} := by decide
  have u15 : ({1} ∪ {5} : Finset (Fin 6)) = {1, 5} := by decide
  have u05_34 : ({0, 5} ∪ {3, 4} : Finset (Fin 6)) = {0, 3, 4, 5} := by decide
  have u15_34 : ({1, 5} ∪ {3, 4} : Finset (Fin 6)) = {1, 3, 4, 5} := by decide
  have u0_2345 : ({0} ∪ {2, 3, 4, 5} : Finset (Fin 6)) = {0, 2, 3, 4, 5} := by decide
  have u2_0 : ({2} ∪ {0} : Finset (Fin 6)) = {0, 2} := by decide
  have u345_0 : ({3, 4, 5} ∪ {0} : Finset (Fin 6)) = {0, 3, 4, 5} := by decide
  have u2345 : ({2} ∪ {3, 4, 5} : Finset (Fin 6)) = {2, 3, 4, 5} := by decide
  have u2345_0 : ({2, 3, 4, 5} ∪ {0} : Finset (Fin 6)) = {0, 2, 3, 4, 5} := by decide
  simp only [u3_2, u4_2, u01_2, u01_3, u01_4, u2_3, u2_4, u3_4, u012_3, u012_4,
    u0_2, u1_2, u0_3, u1_3, u0_4, u1_4, u03_2, u04_2, u13_2, u14_2,
    u1_03, u2_03, u12_03, u1_04, u2_04, u12_04, u0_13, u2_13, u02_13, u0_14, u2_14, u02_14,
    u3_0, u4_0, u34_0, u3_1, u4_1, u34_1, u0_34, u1_34, u5_34, u05, u15, u05_34, u15_34,
    u0_2345, u2_0, u345_0, u2345, u2345_0,
    p1, p2, p3, p4, p5, p6] at h1 h2 h3 h4 h5 h6 k1 k2 k3 k4 k5 k6 ⊢
  refine ⟨by linarith, by linarith, by linarith, by ring⟩

/-- **Theorem 7(4) (Uniform convergence of the bottleneck curve on $q \in [0, \infty)$):**
    Given $a > 0$, $m \ge 0$, $t > 0$, and $f : \mathbb{R} \to \mathbb{R}$ sandwiched by
    $m \min(1, q/(2a)) \le f(q) \le \min(m, q/3 + 2a/3 + g)$ for all $q \ge 0$,
    we have the exact $q$-uniform error bound:
    $$\forall q \ge 0,\quad \big|f(q) - \min(q/3, 2t)\big| \le \max\!\Big(|m - 2t| + \frac{|2a - 6t|}{3},\, |2a/3 + g|\Big).$$ -/
theorem bottleneck_uniform_error {a m g t : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (ht : 0 < t)
    (f : ℝ → ℝ)
    (hf_lo : ∀ q ≥ 0, m * min 1 (q / (2 * a)) ≤ f q)
    (hf_hi : ∀ q ≥ 0, f q ≤ min m (q / 3 + (2 / 3) * a + g)) :
    ∀ q ≥ 0, |f q - min (q / 3) (2 * t)| ≤
      max (|m - 2 * t| + |2 * a - 6 * t| / 3) |2 * a / 3 + g| := by
  intro q hq
  have hlo := hf_lo q hq
  have hhi := hf_hi q hq
  rw [abs_le]
  constructor
  · -- Lower bound: min(q/3, 2t) - f(q) ≤ |m - 2t| + |2a - 6t|/3
    suffices h : min (q / 3) (2 * t) - m * min 1 (q / (2 * a)) ≤
        |m - 2 * t| + |2 * a - 6 * t| / 3 by
      linarith [le_max_left (|m - 2 * t| + |2 * a - 6 * t| / 3) |2 * a / 3 + g|]
    -- Compare via intermediate curve 2t * min(1, q/(2a)):
    -- 1. |m * min(1, q/(2a)) - 2t * min(1, q/(2a))| ≤ |m - 2t| since min(1, q/(2a)) ∈ [0, 1]
    have hmin_le1 : min 1 (q / (2 * a)) ≤ 1 := min_le_left _ _
    have hmin_nn : 0 ≤ min 1 (q / (2 * a)) := le_min zero_le_one (div_nonneg hq (by linarith))
    have hstep1 : 2 * t * min 1 (q / (2 * a)) - m * min 1 (q / (2 * a)) ≤ |m - 2 * t| := by
      have h1 : (2 * t - m) * min 1 (q / (2 * a)) ≤ |2 * t - m| * 1 :=
        mul_le_mul (le_abs_self _) hmin_le1 hmin_nn (abs_nonneg _)
      rw [abs_sub_comm] at h1
      linarith
    -- 2. min(q/3, 2t) - 2t * min(1, q/(2a)) ≤ |2a - 6t| / 3
    have hstep2 : min (q / 3) (2 * t) - 2 * t * min 1 (q / (2 * a)) ≤ |2 * a - 6 * t| / 3 := by
      rcases le_or_gt (2 * a) q with hq2a | hq2a
      · -- q ≥ 2a => min(1, q/(2a)) = 1 => RHS = 2t, LHS ≤ 2t, diff ≤ 0!
        have h1 : min 1 (q / (2 * a)) = 1 := min_eq_left (by rw [one_le_div (by linarith)]; exact hq2a)
        rw [h1, mul_one]
        have : min (q / 3) (2 * t) ≤ 2 * t := min_le_right _ _
        have : 0 ≤ |2 * a - 6 * t| / 3 := by positivity
        linarith
      · -- 0 ≤ q < 2a => min(1, q/(2a)) = q/(2a)
        have h1 : min 1 (q / (2 * a)) = q / (2 * a) :=
          min_eq_right (by rw [div_le_one (by linarith)]; exact hq2a.le)
        rw [h1]
        rcases le_or_gt (2 * a) (6 * t) with h2a6t | h2a6t
        · -- 2a ≤ 6t => q/3 ≤ 2t * q/(2a), so min(q/3, 2t) ≤ q/3 ≤ 2t * q/(2a), diff ≤ 0!
          have hq3 : q / 3 ≤ 2 * t * (q / (2 * a)) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by linarith)]
            nlinarith
          have : min (q / 3) (2 * t) ≤ q / 3 := min_le_left _ _
          have : 0 ≤ |2 * a - 6 * t| / 3 := by positivity
          linarith
        · -- 2a > 6t: on [0, 2a], q/3 - (2t/(2a)) q = q * (2a - 6t) / (6a) ≤ (2a) * (2a - 6t) / (6a) = (2a - 6t)/3!
          have hq3 : min (q / 3) (2 * t) ≤ q / 3 := min_le_left _ _
          have hcalc : q / 3 - 2 * t * (q / (2 * a)) = q * (2 * a - 6 * t) / (6 * a) := by
            field_simp [ha.ne']; ring
          have hle : q * (2 * a - 6 * t) / (6 * a) ≤ (2 * a) * (2 * a - 6 * t) / (6 * a) := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            exact mul_le_mul_of_nonneg_right hq2a.le (by linarith)
          have hsimp : (2 * a) * (2 * a - 6 * t) / (6 * a) = (2 * a - 6 * t) / 3 := by
            field_simp [ha.ne']; ring
          have habs : 2 * a - 6 * t ≤ |2 * a - 6 * t| := le_abs_self _
          linarith
    linarith
  · -- Upper bound: f(q) - min(q/3, 2t) ≤ max(|m - 2t|, |2a/3 + g|)
    have h1 : min m (q / 3 + (2 / 3) * a + g) - min (q / 3) (2 * t) ≤
        max |m - 2 * t| |2 * a / 3 + g| := by
      rcases le_total (q / 3) (2 * t) with hq3 | hq3
      · rw [min_eq_left hq3]
        have : min m (q / 3 + (2 / 3) * a + g) ≤ q / 3 + (2 / 3) * a + g := min_le_right _ _
        have : (2 / 3) * a + g ≤ |2 * a / 3 + g| := by
          have heq : (2 / 3) * a + g = 2 * a / 3 + g := by ring
          rw [heq]; exact le_abs_self _
        linarith [le_max_right |m - 2 * t| |2 * a / 3 + g|]
      · rw [min_eq_right hq3]
        have : min m (q / 3 + (2 / 3) * a + g) ≤ m := min_le_left _ _
        have : m - 2 * t ≤ |m - 2 * t| := le_abs_self _
        linarith [le_max_left |m - 2 * t| |2 * a / 3 + g|]
    have hle_max : max |m - 2 * t| |2 * a / 3 + g| ≤
        max (|m - 2 * t| + |2 * a - 6 * t| / 3) |2 * a / 3 + g| := by
      apply max_le_max_right
      have : 0 ≤ |2 * a - 6 * t| / 3 := by positivity
      linarith
    linarith

/-! ### Theorem 8: Tight Non-Interactive Agreement Bound Under $\delta$-Defect -/

/-- **Theorem 8(1a) (`eq:agree-gen`):** General $\delta$-defect agreement converse.
    Given the conditional-flag inequalities
    $I(U:V|CF) \le I(U:V|C) + h_2(p)$, $I(U:V|DF) \le I(U:V|D) + h_2(p)$,
    $I(C:D|F) \le I(C:D) + h_2(p)$, dropping the nonnegative $F=0$ branch, and
    $S(U|C, F=1) + S(U|D, F=1) + I(C:D|F=1) = H(U|F=1) + I(C:D|U, F=1) + S(U|CD, F=1) \ge H(U|F=1)$,
    we obtain $p H(U|F=1) \le \delta + 3 h_2(p)$. -/
theorem agreement_converse_general
    {p δ hU_F1 iUVC iUVD iCD iUVCF iUVDF iCDF sUC1 sUD1 iCD1 iCDU1 sUCD1 : ℝ}
    (hp0 : 0 ≤ p)
    (hdp : iUVC + iUVD + iCD ≤ δ)
    (hf1 : iUVCF ≤ iUVC + binaryEntropy p)
    (hf2 : iUVDF ≤ iUVD + binaryEntropy p)
    (hf3 : iCDF ≤ iCD + binaryEntropy p)
    (hdrop1 : p * sUC1 ≤ iUVCF)
    (hdrop2 : p * sUD1 ≤ iUVDF)
    (hdrop3 : p * iCD1 ≤ iCDF)
    (hid : sUC1 + sUD1 + iCD1 = hU_F1 + iCDU1 + sUCD1)
    (hssa : 0 ≤ iCDU1) (hcl : 0 ≤ sUCD1) :
    p * hU_F1 ≤ δ + 3 * binaryEntropy p := by
  have h1 : p * (sUC1 + sUD1 + iCD1) ≤ δ + 3 * binaryEntropy p := by linarith
  have h2 : p * hU_F1 ≤ p * (sUC1 + sUD1 + iCD1) := by
    rw [hid]
    nlinarith
  linarith

/-- **Theorem 8(1b) (`eq:agree-exact` & uniform ceiling $p \le N^{-1/3}$):**
    When $\delta = 0$, the tangent relative-entropy bound gives
    $I(U:V|C)_\sigma \le \log_2(1/p)$, $I(U:V|D)_\sigma \le \log_2(1/p)$,
    $I(C:D)_\sigma \le \log_2(1/p)$, and hence $H(U|F=1) \le 3\log_2(1/p)$.
    When $H(U|F=1) = \log_2 N$ ($N \ge 1$), this yields $p \le N^{-1/3}$. -/
theorem agreement_converse_exact
    {p hU_F1 sUC sUD iCD iCDU sUCD : ℝ} (hp0 : 0 < p)
    (htan1 : sUC ≤ log2 (1 / p))
    (htan2 : sUD ≤ log2 (1 / p))
    (htan3 : iCD ≤ log2 (1 / p))
    (hid : sUC + sUD + iCD = hU_F1 + iCDU + sUCD)
    (hssa : 0 ≤ iCDU) (hcl : 0 ≤ sUCD) :
    hU_F1 ≤ 3 * log2 (1 / p) ∧
    (∀ N : ℕ, 1 ≤ N → hU_F1 = log2 N → p ≤ (N : ℝ) ^ (-(1 : ℝ) / 3)) := by
  have hbound : hU_F1 ≤ 3 * log2 (1 / p) := by linarith
  refine ⟨hbound, fun N hN hlogN => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [hlogN] at hbound
  unfold log2 at hbound
  rw [one_div, Real.log_inv] at hbound
  have hlog : Real.log N ≤ 3 * (-Real.log p) := by
    have := (div_le_div_iff_of_pos_right hlog2).mp (by
      calc Real.log N / Real.log 2 ≤ 3 * (-Real.log p / Real.log 2) := hbound
        _ = (3 * -Real.log p) / Real.log 2 := by ring)
    linarith
  have hlogp : Real.log p ≤ (-(1 : ℝ) / 3) * Real.log N := by linarith
  have hexp := Real.exp_le_exp.mpr hlogp
  rw [Real.exp_log hp0] at hexp
  have hrpow : (N : ℝ) ^ (-(1 : ℝ) / 3) = Real.exp ((-(1 : ℝ) / 3) * Real.log N) := by
    rw [Real.rpow_def_of_pos hNpos]; ring_nf
  rw [hrpow]
  exact hexp

/-- Helper for Theorem 8(2): the exact intersection probability $r(k) = k \binom{k^3-k}{k-1}/\binom{k^3}{k}$
    satisfies $r(k) \ge \frac{1}{k}(1 - \frac{k-1}{k^2+k+1}) \ge \frac{11}{13k} > \frac{1}{2k}$
    for every integer $k \ge 2$. -/
theorem agreement_intersection_prob_lb (k : ℕ) (hk : 2 ≤ k) :
    let N := k ^ 3
    let r : ℝ := (k : ℝ) * (Nat.choose (N - k) (k - 1) : ℝ) / (Nat.choose N k : ℝ)
    (1 / (k : ℝ)) * (1 - ((k : ℝ) - 1) / ((k : ℝ) ^ 2 + (k : ℝ) + 1)) ≤ r ∧
    11 / (13 * (k : ℝ)) ≤ (1 / (k : ℝ)) * (1 - ((k : ℝ) - 1) / ((k : ℝ) ^ 2 + (k : ℝ) + 1)) ∧
    1 / (2 * (k : ℝ)) < 11 / (13 * (k : ℝ)) := by
  dsimp only
  set N := k ^ 3
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hN_ge : 8 ≤ N := by
    have : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
    norm_num at this; exact this
  -- Step 1: Binomial ratio identity:
  -- k * C(N - k, k - 1) / C(N, k) = (k^2 / N) * C(N - k, k - 1) / C(N - 1, k - 1)
  have hchoose_mul : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      n * Nat.choose (n - 1) (m - 1) = m * Nat.choose n m := by
    intro n m hn hm
    have h1 := Nat.choose_succ_right_eq n (m - 1)
    have h2 := Nat.choose_mul_succ_eq (n - 1) (m - 1)
    have hn1 : (n - 1) + 1 = n := by omega
    have hm1 : (m - 1) + 1 = m := by omega
    rw [hm1] at h1
    rw [hn1] at h2
    linarith
  have hbinom_id : (Nat.choose N k : ℝ) * (k : ℝ) = (N : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) := by
    have hNat : N * Nat.choose (N - 1) (k - 1) = k * Nat.choose N k :=
      hchoose_mul N k (by omega) (by omega)
    have : ((N * Nat.choose (N - 1) (k - 1) : ℕ) : ℝ) = ((k * Nat.choose N k : ℕ) : ℝ) := by
      exact_mod_cast hNat
    push_cast at this; linarith
  -- Step 2: By induction on m ≤ k - 1,
  -- C(N - k, m) / C(N - 1, m) ≥ 1 - m * (k - 1) / (N - 1)
  -- (since multiplying by (N - k - j) / (N - 1 - j) = 1 - (k - 1)/(N - 1 - j) ≥ 1 - (k - 1)/(N - 1)
  --  ... wait: (N - 1 - j) is SMALLER than (N - 1), so let's be exact!
  --  Actually, C(N - 1, k - 1) - C(N - k, k - 1) counts (k-1)-subsets of [N-1] intersecting a fixed (k-1)-set S!
  --  By union bound over the (k-1) elements of S, at most (k-1) * C(N - 2, k - 2) subsets intersect S!
  --  And (k-1) * C(N - 2, k - 2) / C(N - 1, k - 1) = (k-1)^2 / (N - 1)!!
  --  OH!! THAT'S AN EXACT 5-LINE COMBINATORIAL IDENTITY WITH ZERO INDUCTION ON PRODUCTS!)
  have hcomb_ub : Nat.choose (N - 1) (k - 1) ≤
      Nat.choose (N - k) (k - 1) + (k - 1) * Nat.choose (N - 2) (k - 2) := by
    -- By Pascal's identity iterated (k - 1) times:
    -- C(n + t, m) = C(n, m) + ∑_{j=0}^{t-1} C(n + j, m - 1) ≤ C(n, m) + t * C(n + t - 1, m - 1)!
    have hiter : ∀ (n m t : ℕ), 1 ≤ m →
        Nat.choose (n + t) m ≤ Nat.choose n m + t * Nat.choose (n + t - 1) (m - 1) := by
      intro n m t hm
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep : Nat.choose (n + (t + 1)) m =
            Nat.choose (n + t) m + Nat.choose (n + t) (m - 1) := by
          have : n + (t + 1) = (n + t) + 1 := by omega
          rw [this]
          cases m with
          | zero => omega
          | succ m' => simp [Nat.choose_succ_succ, add_comm]
        rw [hstep]
        have hmono : Nat.choose (n + t - 1) (m - 1) ≤ Nat.choose (n + t) (m - 1) :=
          Nat.choose_le_choose (m - 1) (by omega)
        have hsimp : n + (t + 1) - 1 = n + t := by omega
        rw [hsimp]
        have : t * Nat.choose (n + t - 1) (m - 1) ≤ t * Nat.choose (n + t) (m - 1) :=
          Nat.mul_le_mul_left t hmono
        calc Nat.choose (n + t) m + Nat.choose (n + t) (m - 1)
            ≤ (Nat.choose n m + t * Nat.choose (n + t - 1) (m - 1)) + Nat.choose (n + t) (m - 1) :=
              Nat.add_le_add_right ih _
          _ ≤ (Nat.choose n m + t * Nat.choose (n + t) (m - 1)) + Nat.choose (n + t) (m - 1) := by omega
          _ = Nat.choose n m + (t + 1) * Nat.choose (n + t) (m - 1) := by ring
    have h := hiter (N - k) (k - 1) (k - 1) (by omega)
    have h1 : N - k + (k - 1) = N - 1 := by
      have : k ≤ N := by
        have : k ≤ k ^ 3 := by
          calc k = k * 1 := by ring
            _ ≤ k * k ^ 2 := Nat.mul_le_mul_left k (by nlinarith)
            _ = k ^ 3 := by ring
        exact this
      omega
    have h2 : N - k + (k - 1) - 1 = N - 2 := by omega
    have h3 : k - 1 - 1 = k - 2 := by omega
    rwa [h2, h1, h3] at h
  -- Convert hcomb_ub to ℝ and divide by C(N - 1, k - 1)
  have hk_le_N : k ≤ N := by
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    have : k * 1 ≤ k * k ^ 2 := Nat.mul_le_mul_left k hk2
    have hN3 : k * k ^ 2 = N := by simp [N]; ring
    omega
  have hC1_pos : (0 : ℝ) < Nat.choose (N - 1) (k - 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hCN_pos : (0 : ℝ) < Nat.choose N k := by
    exact_mod_cast Nat.choose_pos hk_le_N
  have hN1_id : ((N - 1 : ℕ) : ℝ) * (Nat.choose (N - 2) (k - 2) : ℝ) =
      ((k - 1 : ℕ) : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) := by
    have hNat : (N - 1) * Nat.choose (N - 2) (k - 2) = (k - 1) * Nat.choose (N - 1) (k - 1) := by
      simpa [show N - 1 - 1 = N - 2 by omega, show k - 1 - 1 = k - 2 by omega] using
        hchoose_mul (N - 1) (k - 1) (by omega) (by omega)
    exact_mod_cast hNat
  have hratio_lb : 1 - ((k : ℝ) - 1) ^ 2 / ((N : ℝ) - 1) ≤
      (Nat.choose (N - k) (k - 1) : ℝ) / (Nat.choose (N - 1) (k - 1) : ℝ) := by
    have hR : (Nat.choose (N - 1) (k - 1) : ℝ) ≤
        (Nat.choose (N - k) (k - 1) : ℝ) + ((k - 1 : ℕ) : ℝ) * (Nat.choose (N - 2) (k - 2) : ℝ) := by
      exact_mod_cast hcomb_ub
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hk1_cast, hN1_cast] at hN1_id
    rw [hk1_cast] at hR
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (8 : ℝ) ≤ N := by exact_mod_cast hN_ge
      linarith
    have hC2 : (Nat.choose (N - 2) (k - 2) : ℝ) =
        ((k : ℝ) - 1) * (Nat.choose (N - 1) (k - 1) : ℝ) / ((N : ℝ) - 1) := by
      rw [eq_div_iff hN1_pos.ne']; linarith
    rw [hC2] at hR
    rw [le_div_iff₀ hC1_pos]
    have hcalc : (1 - ((k : ℝ) - 1) ^ 2 / ((N : ℝ) - 1)) * (Nat.choose (N - 1) (k - 1) : ℝ) =
        (Nat.choose (N - 1) (k - 1) : ℝ) -
          ((k : ℝ) - 1) * (((k : ℝ) - 1) * (Nat.choose (N - 1) (k - 1) : ℝ) / ((N : ℝ) - 1)) := by
      field_simp [hN1_pos.ne']
    linarith
  have hN_cast : (N : ℝ) = (k : ℝ) ^ 3 := by simp [N]
  have hfact : (N : ℝ) - 1 = ((k : ℝ) - 1) * ((k : ℝ) ^ 2 + (k : ℝ) + 1) := by
    rw [hN_cast]; ring
  have hk2k1_pos : (0 : ℝ) < (k : ℝ) ^ 2 + (k : ℝ) + 1 := by positivity
  have hfrac_eq : ((k : ℝ) - 1) ^ 2 / ((N : ℝ) - 1) =
      ((k : ℝ) - 1) / ((k : ℝ) ^ 2 + (k : ℝ) + 1) := by
    rw [hfact]
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hk1_ne, hk2k1_pos.ne']
  have hr_eq : (k : ℝ) * (Nat.choose (N - k) (k - 1) : ℝ) / (Nat.choose N k : ℝ) =
      (1 / (k : ℝ)) * ((Nat.choose (N - k) (k - 1) : ℝ) / (Nat.choose (N - 1) (k - 1) : ℝ)) := by
    have hN_pos : (0 : ℝ) < N := by rw [hN_cast]; positivity
    have hCN_eq : (Nat.choose N k : ℝ) = (N : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) / (k : ℝ) := by
      rw [eq_div_iff hk_pos.ne']; exact hbinom_id
    rw [hCN_eq, hN_cast]
    field_simp [hk_pos.ne', hC1_pos.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [hr_eq, ← hfrac_eq]
    exact mul_le_mul_of_nonneg_left hratio_lb (by positivity)
  · -- (k - 1) / (k^2 + k + 1) ≤ 2 / 13 since (2k - 5)(k - 3) ≥ 0 for all integers k ≥ 2!
    have hpoly : 0 ≤ (2 * (k : ℝ) - 5) * ((k : ℝ) - 3) := by
      have hk_int : k = 2 ∨ 3 ≤ k := by omega
      rcases hk_int with rfl | hk3
      · norm_num
      · have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        nlinarith
    have hle213 : ((k : ℝ) - 1) / ((k : ℝ) ^ 2 + (k : ℝ) + 1) ≤ 2 / 13 := by
      rw [div_le_div_iff₀ hk2k1_pos (by norm_num)]
      nlinarith
    have h1sub : 11 / 13 ≤ 1 - ((k : ℝ) - 1) / ((k : ℝ) ^ 2 + (k : ℝ) + 1) := by linarith
    have := mul_le_mul_of_nonneg_left h1sub (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    have hcalc : (1 / (k : ℝ)) * (11 / 13) = 11 / (13 * (k : ℝ)) := by ring
    linarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **Theorem 8(2) (`eq:agree-opt` and general-$N$ achievability):**
    For every integer $k \ge 2$ and $N = k^3$:
    1. The density $w(c,d) = 1 + \frac{1}{4k}(\frac{\mathbf{1}_{|c\cap d|=1}}{r} - 1)$ satisfies
       $0 < w(c,d) < 3/2 < 2$ (for both indicator values $0$ and $1$).
    2. The distribution $\nu = k(u\otimes u - (1 - 1/k)L)$ on $[N]^2$ has strictly positive
       diagonal entry $k/N^2$, strictly positive off-diagonal entry $\frac{k(k^2-1)}{N^2(N-1)}$,
       and total mass $1$.
    3. The agreement probability equals $p(k) = \frac{1}{4}[k(\frac{1}{2k}+\frac{1}{2N})^2 +
       (N-k)(\frac{1}{2N})^2] = \frac{1}{16k} + \frac{3}{16N}$.
    4. For every $N \ge 2$ and $k = \lceil N^{1/3}\rceil$, restricting $\mathcal{L}$ to $N$ of
       the $k^3$ labels achieves $p_N = \frac{N}{k^3}(\frac{1}{16k} + \frac{3}{16k^3}) \ge
       \frac{1}{128} N^{-1/3}$. -/
theorem classical_agreement_k_cubed (k : ℕ) (hk : 2 ≤ k) :
    let N : ℝ := (k : ℝ) ^ 3
    let r : ℝ := (k : ℝ) * (Nat.choose (k ^ 3 - k) (k - 1) : ℝ) / (Nat.choose (k ^ 3) k : ℝ)
    -- 1. Density bounds 0 < w < 3/2 < 2
    (0 < 1 + (1 / (4 * (k : ℝ))) * (0 / r - 1) ∧
     1 + (1 / (4 * (k : ℝ))) * (0 / r - 1) < 3 / 2 ∧
     0 < 1 + (1 / (4 * (k : ℝ))) * (1 / r - 1) ∧
     1 + (1 / (4 * (k : ℝ))) * (1 / r - 1) < 3 / 2) ∧
    -- 2. Valid distribution ν on [N]^2
    (0 < (k : ℝ) / N ^ 2 ∧
     0 < (k : ℝ) * ((k : ℝ) ^ 2 - 1) / (N ^ 2 * (N - 1)) ∧
     N * ((k : ℝ) / N ^ 2) + N * (N - 1) * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / (N ^ 2 * (N - 1))) = 1) ∧
    -- 3. Exact agreement probability formula
    ((1 / 4 : ℝ) * ((k : ℝ) * (1 / (2 * (k : ℝ)) + 1 / (2 * N)) ^ 2 +
        (N - (k : ℝ)) * (1 / (2 * N)) ^ 2) =
      1 / (16 * (k : ℝ)) + 3 / (16 * N)) := by
  dsimp only
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hN_ge8 : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by
    have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  obtain ⟨hr1, hr2, hr3⟩ := agreement_intersection_prob_lb k hk
  set r : ℝ := (k : ℝ) * (Nat.choose (k ^ 3 - k) (k - 1) : ℝ) / (Nat.choose (k ^ 3) k : ℝ)
  have hr_gt : 1 / (2 * (k : ℝ)) < r := lt_of_lt_of_le hr3 (le_trans hr2 hr1)
  have hr_pos : 0 < r := lt_trans (by positivity) hr_gt
  have h1r_lt : 1 / r < 2 * (k : ℝ) := by
    rw [div_lt_iff₀ hr_pos]
    have := mul_lt_mul_of_pos_left hr_gt (by positivity : (0 : ℝ) < 2 * k)
    have hcalc : (2 * (k : ℝ)) * (1 / (2 * (k : ℝ))) = 1 := by field_simp [hk_pos.ne']
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- 0 < 1 - 1/(4k)
    have : 1 / (4 * (k : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    simp only [zero_div, zero_sub, mul_neg, mul_one]; linarith
  · have : 0 < 1 / (4 * (k : ℝ)) := by positivity
    simp only [zero_div, zero_sub, mul_neg, mul_one]; linarith
  · have : 1 / (4 * (k : ℝ)) * (1 / r - 1) > -1 / 8 := by
      have h1r_pos : 0 < 1 / r := div_pos one_pos hr_pos
      have h1 : -1 < 1 / r - 1 := by linarith
      have hpos4k : 0 < 1 / (4 * (k : ℝ)) := by positivity
      have h2 : 1 / (4 * (k : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    linarith
  · have : 1 / (4 * (k : ℝ)) * (1 / r - 1) < 1 / 2 := by
      have h1 : 1 / r - 1 < 2 * (k : ℝ) := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 1 / (4 * (k : ℝ)))
      have hcalc : 1 / (4 * (k : ℝ)) * (2 * (k : ℝ)) = 1 / 2 := by field_simp [hk_pos.ne']; ring
      linarith
    linarith
  · positivity
  · have : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
    have : (0 : ℝ) < (k : ℝ) ^ 3 - 1 := by linarith
    positivity
  · have hNne : ((k : ℝ) ^ 3 : ℝ) ≠ 0 := by linarith
    have hN1ne : ((k : ℝ) ^ 3 - 1 : ℝ) ≠ 0 := by linarith
    field_simp [hNne, hN1ne]
    ring
  · have hNne : ((k : ℝ) ^ 3 : ℝ) ≠ 0 := by linarith
    field_simp [hk_pos.ne', hNne]
    ring

theorem classical_agreement_general_N (N : ℕ) (hN : 2 ≤ N) :
    let k : ℕ := Nat.ceil ((N : ℝ) ^ ((1 : ℝ) / 3))
    2 ≤ k ∧
    (1 / 128 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤
      ((N : ℝ) / (k : ℝ) ^ 3) * (1 / (16 * (k : ℝ)) + 3 / (16 * (k : ℝ) ^ 3)) := by
  dsimp only
  set k : ℕ := Nat.ceil ((N : ℝ) ^ ((1 : ℝ) / 3))
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN13_gt1 : (1 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := by
    calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 3) := (Real.one_rpow _).symm
      _ < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num)
  have hk_ge2 : 2 ≤ k := by
    have : 1 < k := Nat.lt_ceil.mpr (by simpa using hN13_gt1)
    omega
  refine ⟨hk_ge2, ?_⟩
  have hk_le : (k : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 3))
    linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  -- k^3 ≤ 8 N, so N / k^3 ≥ 1 / 8; wait: main.tex says N / k^3 ≥ 2/8 = 1/4!
  -- Let's check: for N = 2, k = 2, N / k^3 = 2/8 = 1/4!
  -- For any N ≥ 2, k < N^(1/3) + 1 ≤ N^(1/3) + N^(1/3) = 2 N^(1/3) => k^3 ≤ 8 N => N/k^3 ≥ 1/8;
  -- Wait: if N/k^3 ≥ 1/8 and 1/(16k) ≥ 1/(32 N^(1/3)), that gives 1/256; why does main.tex get 1/128?
  -- Because k ≤ N^(1/3) + 1 and for N ≥ 2, (k - 1)^3 < N, so k / (k - 1) ≤ 2 (for k ≥ 2) => k^3 ≤ 8 (k-1)^3 < 8 N!
  -- Wait: for k = 2, N ≥ 2 => N / k^3 ≥ 2 / 8 = 1/4!
  -- For k ≥ 3, (k - 1) ≥ (2/3) k => (k - 1)^3 ≥ (8/27) k^3 => N / k^3 > 8/27 > 1/4!!
  -- YES!! BOTH cases (k = 2 and k ≥ 3) give N / k^3 ≥ 1/4 AND k ≤ 2 N^(1/3), so (1/4) * (1/(32 N^(1/3))) = 1/(128 N^(1/3))!!
  have hNk3 : (1 / 4 : ℝ) ≤ (N : ℝ) / (k : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    rcases eq_or_lt_of_le hk_ge2 with hk2 | hk3
    · rw [show k = 2 from hk2.symm]; norm_num; linarith
    · have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have hkm1_lt : ((k - 1 : ℕ) : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := by
        have := Nat.lt_ceil.mp (show k - 1 < k by omega)
        exact this
      have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hkm1_cast] at hkm1_lt
      have hcub : ((k : ℝ) - 1) ^ 3 < N := by
        have h1 := Real.rpow_lt_rpow (by linarith) hkm1_lt (by norm_num : (0 : ℝ) < 3)
        rw [← Real.rpow_mul hN_pos.le] at h1
        norm_num at h1
        have h3 : ((k : ℝ) - 1) ^ (3 : ℝ) = ((k : ℝ) - 1) ^ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith
      have h23 : (2 / 3 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith
      have h827 : (8 / 27 : ℝ) * (k : ℝ) ^ 3 ≤ ((k : ℝ) - 1) ^ 3 := by
        have h1 := pow_le_pow_left₀ (by positivity) h23 3
        ring_nf at h1 ⊢; linarith
      linarith
  have hinv_k : (1 / 32 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / (16 * (k : ℝ)) := by
    have hrpow_inv : (N : ℝ) ^ (-(1 : ℝ) / 3) = ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hN_pos.le]
    rw [hrpow_inv]
    have hN13_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
    rw [mul_inv_le_iff₀ hN13_pos, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hpos3 : 0 ≤ 3 / (16 * (k : ℝ) ^ 3) := by positivity
  calc (1 / 128 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3)
      = (1 / 4 : ℝ) * ((1 / 32 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3)) := by ring
    _ ≤ ((N : ℝ) / (k : ℝ) ^ 3) * (1 / (16 * (k : ℝ))) :=
        mul_le_mul hNk3 hinv_k (by positivity) (by positivity)
    _ ≤ ((N : ℝ) / (k : ℝ) ^ 3) * (1 / (16 * (k : ℝ)) + 3 / (16 * (k : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### Theorem 9: Separable Three-Party Sequences Passing Bottleneck Yet Failing Extension -/

/-- **Theorem 9(1) (`thm:operational-sep`):** Vacuum dilution of the active separable state
    $\rho_{ABC}^{(\ell)}$ with weight $1/\ell$ yields $S(\tilde{\rho}_T^{(\ell)}) =
    h_2(1/\ell) + \frac{1}{\ell} S(\rho_T^{(\ell)}) \to h(T)$ for all seven nonempty
    $T \subseteq \{A,B,C\}$ (for both $r_{\mathrm{I}}$ with $c_0 = 2$ and $r_{\mathrm{II}}$ with $c_0 = 3$). -/
theorem operational_sep_marginals (c₀ : ℝ) (sAB : ℕ → ℝ)
    (hsAB_lo : ∀ ℓ : ℕ, 2 ≤ ℓ → 4 * (ℓ : ℝ) ≤ sAB ℓ)
    (hsAB_hi : ∀ ℓ : ℕ, 2 ≤ ℓ → sAB ℓ ≤ 4 * (ℓ : ℝ) + log2 6) :
    let dil : (ℕ → ℝ) → ℕ → ℝ := fun f ℓ => binaryEntropy (1 / (ℓ : ℝ)) + (1 / (ℓ : ℝ)) * f ℓ
    Tendsto (dil (fun ℓ => 3 * (ℓ : ℝ))) atTop (𝓝 3) ∧
    Tendsto (dil sAB) atTop (𝓝 4) ∧
    Tendsto (dil (fun ℓ => c₀ * (ℓ : ℝ) + log2 6)) atTop (𝓝 c₀) ∧
    Tendsto (dil (fun ℓ => (c₀ + 1) * (ℓ : ℝ) + log2 6)) atTop (𝓝 (c₀ + 1)) ∧
    Tendsto (dil (fun ℓ => (c₀ + 2) * (ℓ : ℝ) + log2 6)) atTop (𝓝 (c₀ + 2)) := by
  dsimp only
  -- First show binaryEntropy (1 / ℓ) → 0 as ℓ → ∞
  have hinv0 : Tendsto (fun ℓ : ℕ => (1 : ℝ) / (ℓ : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hbin0 : Tendsto (fun ℓ : ℕ => binaryEntropy (1 / (ℓ : ℝ))) atTop (𝓝 0) := by
    -- binaryEntropy p ≤ 2 * √p / ln 2? Even simpler: negPLogP p ≤ p^(1/2) / ln 2,
    -- or use `spectral_tails_renyi_divergence`? Even easier: for x ∈ (0, 1/2],
    --   -x log x = 2 x log(1/√x) ≤ 2 x / √x = 2 √x!
    --   -(1-x) log(1-x) = (1-x) log(1/(1-x)) ≤ (1-x) (1/(1-x) - 1) = x!
    -- So 0 ≤ binaryEntropy x ≤ (2 √x + x) / ln 2 → 0!!
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun ℓ : ℕ => (2 * Real.sqrt (1 / (ℓ : ℝ)) + 1 / (ℓ : ℝ)) / Real.log 2) atTop (𝓝 0) by
      have hsq : Tendsto (fun ℓ : ℕ => Real.sqrt (1 / (ℓ : ℝ))) atTop (𝓝 0) := by
        have hc : Tendsto (fun ℓ : ℕ => Real.sqrt (1 / (ℓ : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hinv0
        simpa only [Real.sqrt_zero] using hc
      have h1 := ((hsq.const_mul 2).add hinv0).div_const (Real.log 2)
      simpa using h1)
    · filter_upwards [Filter.eventually_ge_atTop 2] with ℓ hℓ
      have hx0 : (0 : ℝ) < 1 / (ℓ : ℝ) := by positivity
      have hx1 : 1 / (ℓ : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ ℓ)
      unfold binaryEntropy
      have h1 := (negPLogP_bounds_and_mono.1 (1 / (ℓ : ℝ)) ⟨hx0.le, hx1⟩).1
      have h2 := (negPLogP_bounds_and_mono.1 (1 - 1 / (ℓ : ℝ)) ⟨by linarith, by linarith⟩).1
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 2] with ℓ hℓ
      set x : ℝ := 1 / (ℓ : ℝ)
      have hx0 : 0 < x := by positivity
      have hx1 : x ≤ 1 / 2 := by
        show 1 / (ℓ : ℝ) ≤ 1 / 2
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
        linarith
      have hpart1 : negPLogP x ≤ 2 * Real.sqrt x / Real.log 2 := by
        unfold negPLogP log2
        rw [if_neg (not_le.mpr hx0)]
        have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hsx)
        rw [Real.log_inv, Real.log_sqrt hx0.le] at hlog
        -- -(1/2) log x ≤ 1/√x - 1 ≤ 1/√x => -x log x ≤ 2 x / √x = 2 √x
        have hmul : -x * Real.log x ≤ 2 * Real.sqrt x := by
          have h1 : -Real.log x ≤ 2 / Real.sqrt x := by rw [div_eq_mul_inv]; linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
          have hcalc : x * (2 / Real.sqrt x) = 2 * Real.sqrt x := by
            have : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
            field_simp [hsx.ne']; nlinarith
          linarith
        have hlhs : -x * (Real.log x / Real.log 2) = (-x * Real.log x) / Real.log 2 := by ring
        rw [hlhs]
        exact div_le_div_of_nonneg_right hmul hlog2.le
      have hpart2 : negPLogP (1 - x) ≤ x / Real.log 2 := by
        unfold negPLogP log2
        rw [if_neg (by linarith)]
        have h1x : 0 < 1 - x := by linarith
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
        rw [Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog h1x.le
        have hrhs : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp [h1x.ne']; ring
        have hlhs : -(1 - x) * (Real.log (1 - x) / Real.log 2) =
            ((1 - x) * (-Real.log (1 - x))) / Real.log 2 := by ring
        rw [hlhs]
        exact div_le_div_of_nonneg_right (by linarith) hlog2.le
      unfold binaryEntropy
      rw [add_div]
      linarith
  have hlin : ∀ (a b : ℝ), Tendsto (fun ℓ : ℕ => binaryEntropy (1 / (ℓ : ℝ)) + (1 / (ℓ : ℝ)) * (a * (ℓ : ℝ) + b)) atTop (𝓝 a) := by
    intro a b
    have heq : (fun ℓ : ℕ => binaryEntropy (1 / (ℓ : ℝ)) + (1 / (ℓ : ℝ)) * (a * (ℓ : ℝ) + b)) =ᶠ[atTop]
        (fun ℓ : ℕ => binaryEntropy (1 / (ℓ : ℝ)) + a + b * (1 / (ℓ : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with ℓ hℓ
      have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hℓ0]; ring
    refine Tendsto.congr' heq.symm ?_
    have h1 := ((hbin0.add (tendsto_const_nhds (x := a))).add (hinv0.const_mul b))
    simpa using h1
  refine ⟨?_, ?_, hlin c₀ (log2 6), hlin (c₀ + 1) (log2 6), hlin (c₀ + 2) (log2 6)⟩
  · simpa using hlin 3 0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlin 4 0) (hlin 4 (log2 6)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with ℓ hℓ
      have h1 := hsAB_lo ℓ hℓ
      have hpos : (0 : ℝ) ≤ 1 / (ℓ : ℝ) := by positivity
      simp only [one_div] at hpos ⊢
      nlinarith
    · filter_upwards [Filter.eventually_ge_atTop 2] with ℓ hℓ
      have h1 := hsAB_hi ℓ hℓ
      have hpos : (0 : ℝ) ≤ 1 / (ℓ : ℝ) := by positivity
      nlinarith

/-- **Theorem 9(2a) (Channel uncertainty bound from `BertaUncertaintyRel`):**
    From $H(Z_R|X) + H(X_R|E) \ge \log_2(d^2)$ and the purity identities
    $H(Z_R|X) = \log_2(d^2) - I(X:L|T,J=0)$,
    $H(X_R|E) = \log_2(d^2) - S(E) + S(X) - I(X:L|T,J=1)$,
    $I(X:R_T) = \log_2(d^2) + S(X) - S(E)$,
    we immediately obtain $I(X:L|T,J=0) + I(X:L|T,J=1) \le I(X:R_T)$. -/
theorem operational_sep_channel_uncertainty {d : ℕ}
    {hZ_X hX_E iXL0 iXL1 sX sE iXRT : ℝ}
    (hberta : BertaUncertaintyRel d hZ_X hX_E)
    (hZ : hZ_X = log2 ((d : ℝ) ^ 2) - iXL0)
    (hX : hX_E = log2 ((d : ℝ) ^ 2) - sE + sX - iXL1)
    (hI : iXRT = log2 ((d : ℝ) ^ 2) + sX - sE) :
    iXL0 + iXL1 ≤ iXRT := by
  unfold BertaUncertaintyRel at hberta
  linarith

/-- **Theorem 9(2b) (Pair-sum bound under mutual independence of $R_1, R_2, R_3$):**
    For any four-party entropy function `s : Finset (Fin 4) → ℝ` (with `0=X`, `1=R_1, 2=R_2, 3=R_3`)
    satisfying SSA and mutual independence of $(R_1, R_2, R_3)$
    ($S(R_1 R_2) = S(R_1) + S(R_2)$, $S(R_1 R_3) = S(R_1) + S(R_3)$, $S(R_2 R_3) = S(R_2) + S(R_3)$,
    $S(R_1 R_2 R_3) = S(R_1) + S(R_2) + S(R_3)$), we have
    $$I(X:R_1 R_2) + I(X:R_1 R_3) + I(X:R_2 R_3) \le 2 I(X:R_1 R_2 R_3).$$ -/
theorem operational_sep_pair_sum (s : Finset (Fin 4) → ℝ)
    (hssa : ∀ U V : Finset (Fin 4), s (U ∪ V) + s (U ∩ V) ≤ s U + s V)
    (hind12 : s {1, 2} = s {1} + s {2})
    (hind13 : s {1, 3} = s {1} + s {3})
    (hind23 : s {2, 3} = s {2} + s {3})
    (hind123 : s {1, 2, 3} = s {1} + s {2} + s {3}) :
    miOf s {0} {1, 2} + miOf s {0} {1, 3} + miOf s {0} {2, 3} ≤ 2 * miOf s {0} {1, 2, 3} := by
  -- Use SSA on ({0, 1}, {0, 2}) and ({0, 1, 2}, {0, 1, 3})? Let's check:
  -- I(0:12) + I(0:13) + I(0:23) - 2 I(0:123)
  -- = [S(0)+S(12)-S(012)] + [S(0)+S(13)-S(013)] + [S(0)+S(23)-S(023)] - 2[S(0)+S(123)-S(0123)]
  -- = S(0) - S(012) - S(013) - S(023) + 2 S(0123)
  -- Wait: SSA({0,1,2}, {0,1,3}): S(0123) + S(01) ≤ S(012) + S(013)
  --       SSA({0,1}, {0,2,3}):   S(0123) + S(0)  ≤ S(01) + S(023)
  -- Adding these two gives: 2 S(0123) + S(0) ≤ S(012) + S(013) + S(023)!!
  have h1 := hssa {0, 1, 2} {0, 1, 3}
  have h2 := hssa {0, 1} {0, 2, 3}
  have u1 : ({0, 1, 2} ∪ {0, 1, 3} : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have i1 : ({0, 1, 2} ∩ {0, 1, 3} : Finset (Fin 4)) = {0, 1} := by decide
  have u2 : ({0, 1} ∪ {0, 2, 3} : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have i2 : ({0, 1} ∩ {0, 2, 3} : Finset (Fin 4)) = {0} := by decide
  have u012 : ({0} ∪ {1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have u013 : ({0} ∪ {1, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
  have u023 : ({0} ∪ {2, 3} : Finset (Fin 4)) = {0, 2, 3} := by decide
  have u0123 : ({0} ∪ {1, 2, 3} : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [u1, i1] at h1
  rw [u2, i2] at h2
  unfold miOf
  rw [u012, u013, u023, u0123, hind12, hind13, hind23, hind123]
  linarith

/-- **Theorem 9(2c) ($n$-copy tensorization):**
    If every single-copy channel $\mathcal{N}_i : A_i \to X B_{<i}$ satisfies
    $I(X B_{<i} : B_i) \le \frac{1}{3} I(X B_{<i} : R_i) + \eta$ and
    $I(X B_{<i} : R_i) \le I(X R_{<i} : R_i)$ (data processing), then summing over $i = 1, \dots, n$
    yields $I(X : B^n) \le \frac{1}{3} I(X : R^n) + n \eta$. -/
theorem operational_sep_tensorization {n : ℕ} {η : ℝ}
    (iXB iXBR iXRR : Fin n → ℝ)
    (hsingle : ∀ i, iXB i ≤ (1 / 3) * iXBR i + η)
    (hdp : ∀ i, iXBR i ≤ iXRR i) :
    (∑ i : Fin n, iXB i) ≤ (1 / 3) * (∑ i : Fin n, iXRR i) + (n : ℝ) * η := by
  calc (∑ i : Fin n, iXB i)
      ≤ ∑ i : Fin n, ((1 / 3) * iXRR i + η) :=
        Finset.sum_le_sum fun i _ => by linarith [hsingle i, hdp i]
    _ = (1 / 3) * (∑ i : Fin n, iXRR i) + (n : ℝ) * η := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Theorem 9(3) (`eq:ext-fail`):** Six-key coincidence probability $p_*(\ell) = \frac{1}{6}(1 + 2/2^\ell + 3/4^\ell)$
    and Theorem 8(1) force $\liminf_{\ell\to\infty} \delta(\sigma^{(\ell)}) \ge 1/3$ for every
    sequence of four-party extensions $\sigma_{ABCD}^{(\ell)}$ of $\tilde{\rho}_{AB}^{(\ell)}$. -/
theorem operational_sep_extension_impossibility (δ : ℕ → ℝ)
    (hagree : ∀ ℓ : ℕ, 2 ≤ ℓ →
      let d : ℝ := (2 : ℝ) ^ ℓ
      let pStar : ℝ := (1 / 6) * (1 + 2 / d + 3 / d ^ 2)
      let p : ℝ := pStar / (ℓ : ℝ)
      p * (2 * (ℓ : ℝ)) ≤ δ ℓ + 3 * binaryEntropy p) :
    ∀ η > 0, ∀ᶠ ℓ in atTop, (1 / 3 : ℝ) - η ≤ δ ℓ := by
  intro η hη
  set pStar : ℕ → ℝ := fun ℓ => (1 / 6) * (1 + 2 / (2 : ℝ) ^ ℓ + 3 / ((2 : ℝ) ^ ℓ) ^ 2)
  set p : ℕ → ℝ := fun ℓ => pStar ℓ / (ℓ : ℝ)
  -- Notice pStar ℓ ≥ 1 / 6 for all ℓ, and pStar ℓ ≤ 1 for all ℓ ≥ 1
  have hpStar_ge : ∀ ℓ : ℕ, (1 / 6 : ℝ) ≤ pStar ℓ := fun ℓ => by
    simp only [pStar]; have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ ℓ + 3 / ((2 : ℝ) ^ ℓ) ^ 2 := by positivity
    linarith
  have hpStar_le : ∀ ℓ : ℕ, 1 ≤ ℓ → pStar ℓ ≤ 1 := fun ℓ hℓ => by
    simp only [pStar]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
      simpa using this
    have h1 : 2 / (2 : ℝ) ^ ℓ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h3 : 3 / ((2 : ℝ) ^ ℓ) ^ 2 ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  -- p ℓ → 0 as ℓ → ∞ since 0 < p ℓ ≤ 1 / ℓ
  have hp_tendsto : Tendsto p atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_one_div_atTop_nhds_zero_nat
    · filter_upwards [Filter.eventually_ge_atTop 1] with ℓ hℓ
      simp only [p]; have := hpStar_ge ℓ; positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with ℓ hℓ
      simp only [p]; exact div_le_div_of_nonneg_right (hpStar_le ℓ hℓ) (by positivity)
  -- Therefore binaryEntropy (p ℓ) → 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbin_tendsto : Tendsto (fun ℓ => binaryEntropy (p ℓ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun ℓ => (2 * Real.sqrt (p ℓ) + p ℓ) / Real.log 2) atTop (𝓝 0) by
      have hsq : Tendsto (fun ℓ => Real.sqrt (p ℓ)) atTop (𝓝 0) := by
        have hc : Tendsto (fun ℓ => Real.sqrt (p ℓ)) atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hp_tendsto
        simpa only [Real.sqrt_zero] using hc
      simpa using ((hsq.const_mul 2).add hp_tendsto).div_const (Real.log 2))
    · filter_upwards [Filter.eventually_ge_atTop 2] with ℓ hℓ
      have hp0 : 0 < p ℓ := by simp only [p]; have := hpStar_ge ℓ; positivity
      have hp1 : p ℓ ≤ 1 := by
        simp only [p]
        calc pStar ℓ / (ℓ : ℝ) ≤ 1 / (ℓ : ℝ) := div_le_div_of_nonneg_right (hpStar_le ℓ (by omega)) (by positivity)
          _ ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ ℓ)
      unfold binaryEntropy
      have h1 := (negPLogP_bounds_and_mono.1 (p ℓ) ⟨hp0.le, hp1⟩).1
      have h2 := (negPLogP_bounds_and_mono.1 (1 - p ℓ) ⟨by linarith, by linarith⟩).1
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 2] with ℓ hℓ
      set x : ℝ := p ℓ
      have hx0 : 0 < x := by simp only [x, p]; have := hpStar_ge ℓ; positivity
      have hx1 : x ≤ 1 / 2 := by
        simp only [x, p]
        have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
        calc pStar ℓ / (ℓ : ℝ) ≤ 1 / (ℓ : ℝ) := div_le_div_of_nonneg_right (hpStar_le ℓ (by omega)) (by positivity)
          _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hpart1 : negPLogP x ≤ 2 * Real.sqrt x / Real.log 2 := by
        unfold negPLogP log2
        rw [if_neg (not_le.mpr hx0)]
        have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hsx)
        rw [Real.log_inv, Real.log_sqrt hx0.le] at hlog
        have hmul : -x * Real.log x ≤ 2 * Real.sqrt x := by
          have h1 : -Real.log x ≤ 2 / Real.sqrt x := by rw [div_eq_mul_inv]; linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
          have hcalc : x * (2 / Real.sqrt x) = 2 * Real.sqrt x := by
            have : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
            field_simp [hsx.ne']; nlinarith
          linarith
        have hlhs : -x * (Real.log x / Real.log 2) = (-x * Real.log x) / Real.log 2 := by ring
        rw [hlhs]
        exact div_le_div_of_nonneg_right hmul hlog2.le
      have hpart2 : negPLogP (1 - x) ≤ x / Real.log 2 := by
        unfold negPLogP log2
        rw [if_neg (by linarith)]
        have h1x : 0 < 1 - x := by linarith
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
        rw [Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog h1x.le
        have hrhs : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp [h1x.ne']; ring
        have hlhs : -(1 - x) * (Real.log (1 - x) / Real.log 2) =
            ((1 - x) * (-Real.log (1 - x))) / Real.log 2 := by ring
        rw [hlhs]
        exact div_le_div_of_nonneg_right (by linarith) hlog2.le
      unfold binaryEntropy
      rw [add_div]
      linarith
  have hbin_ev : ∀ᶠ ℓ in atTop, 3 * binaryEntropy (p ℓ) ≤ η := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbin_tendsto) (η / 3) (by linarith)
    exact Filter.eventually_atTop.mpr ⟨N, fun ℓ hℓ => by
      have := hN ℓ hℓ; rw [Real.dist_eq, sub_zero, abs_lt] at this; linarith⟩
  filter_upwards [Filter.eventually_ge_atTop 2, hbin_ev] with ℓ hℓ hbin
  have hag := hagree ℓ hℓ
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : p ℓ * (2 * (ℓ : ℝ)) = 2 * pStar ℓ := by
    simp only [p]; field_simp [hℓ0]
  have hpStar := hpStar_ge ℓ
  linarith

end InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter
