import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CountMoments
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussLaw

/-!
# Published theorems assumed as explicit hypotheses

Every declaration here is a named proposition about standard objects.  Nothing is declared as an axiom:
theorems that rely on one of these inputs carry it as an explicit hypothesis.
-/

open scoped BigOperators Matrix
open Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-- Binary relative entropy in nats, `D(Bern(p) ‖ Bern(q))`. -/
noncomputable def binKL (p q : ℝ) : ℝ := p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- **Cited input.** Sharp upper bound for binomial estimation under forward KL loss:
`min_{p̂} max_p n E D(p ‖ p̂(K)) ≤ 1/2 + o(1)` for `K ~ Bin(n, p)`.

Source: D. Braess and T. Sauer, *Bernstein polynomials and learning theory*, J. Approx. Theory 128 (2004), 187-206.
The version read is the restatement in S. Kamath, A. Orlitsky, D. Pichapati and A. T. Suresh,
*On learning distributions from their samples*, COLT 2015, PMLR 40: equation (2), and the entry "KL" of its list of
binary examples, which states `r_{2,n}^{KL} = 1/(2n) + o(1/n)`, attained by an explicit varying add-constant estimator with
all probabilities strictly between zero and one. Only the upper bound for alphabet size two is assumed here. -/
def BinomialKLUpper : Prop :=
  ∀ c : ℝ, 1 / 2 < c → ∀ᶠ n : ℕ in atTop, ∃ est : ℕ → ℝ, (∀ y, 0 < est y ∧ est y < 1) ∧
    ∀ p, 0 ≤ p → p ≤ 1 → (n : ℝ) * binE n p (fun y => binKL p (est y)) ≤ c

/-- Sanity instance: with no data the loss is zero after scaling. -/
lemma binomialKL_instance_zero : ∃ est : ℕ → ℝ, (∀ y, 0 < est y ∧ est y < 1) ∧
    ∀ p, 0 ≤ p → p ≤ 1 → ((0 : ℕ) : ℝ) * binE 0 p (fun y => binKL p (est y)) ≤ 1 / 2 :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, fun p _ _ => by simp⟩

/-- Sanity instance: for one observation the constant rule `1/2` already has scaled risk at most `log 2`. -/
lemma binomialKL_instance_one : ∃ est : ℕ → ℝ, (∀ y, 0 < est y ∧ est y < 1) ∧
    ∀ p, 0 ≤ p → p ≤ 1 → ((1 : ℕ) : ℝ) * binE 1 p (fun y => binKL p (est y)) ≤ Real.log 2 := by
  refine ⟨fun _ => 1 / 2, fun _ => by norm_num, fun p h0 h1 => ?_⟩
  rw [binE_one, Nat.cast_one, one_mul]
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * Real.log (x / (1 / 2)) ≤ x * Real.log 2 := by
    intro x hx hx1
    rcases hx.eq_or_lt with h | h
    · rw [← h]; simp
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hx
      rw [div_le_iff₀ (by norm_num)]; linarith
  have h2 := key p h0 h1
  have h3 := key (1 - p) (by linarith) (by linarith)
  unfold binKL
  have e : (1:ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e]
  calc _ ≤ p * Real.log 2 + (1 - p) * Real.log 2 := add_le_add h2 h3
    _ = _ := by ring

/-! ### Mutual information as a function of the matrix signal-to-noise ratio -/

section MatrixSNR
variable {d m : ℕ}

/-- Posterior of the label `j`, prior `w`, given the sufficient statistic `t` of the Gaussian model with inputs `x j` and
matrix signal-to-noise ratio `B`: the observation `B^{1/2} x_j + N` is equivalent to `T ~ N(B x_j, B)`. -/
noncomputable def postM (w : Fin m → ℝ) (x : Fin m → Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) (j : Fin m) : ℝ :=
  w j * Real.exp (x j ⬝ᵥ t.ofLp - x j ⬝ᵥ B *ᵥ x j / 2) /
    ∑ i, w i * Real.exp (x i ⬝ᵥ t.ofLp - x i ⬝ᵥ B *ᵥ x i / 2)

/-- `I(X; B^{1/2} X + N)` for the finitely supported input `P(X = x_j) = w_j`: prior entropy minus posterior entropy. -/
noncomputable def gMI (w : Fin m → ℝ) (x : Fin m → Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  shannonEntropyNat w - ∑ j, w j * ∫ t, shannonEntropyNat (postM w x B t) ∂(gN (B *ᵥ x j) B)

/-- Covariance matrix of the finitely supported law `P` on the points `x`. -/
noncomputable def covF (P : Fin m → ℝ) (x : Fin m → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c => ∑ j, P j * (x j r * x j c) - (∑ j, P j * x j r) * ∑ j, P j * x j c

/-- **Cited input.** Gradient and Hessian of mutual information in the matrix signal-to-noise ratio:
`∇I(B) = E[Cov(X | Y)]/2` and `∇²I(B) = -E[Cov(X | Y) ⊗ Cov(X | Y)]/2` at positive definite `B`, written here along
symmetric directions `H` and only for finitely supported inputs.

Source: G. Reeves, H. D. Pfister and A. Dytso, *Mutual information as a function of matrix SNR for linear Gaussian
channels*, ISIT 2018, pp. 1754-1758, Lemma 4, equations (12) and (13), stated there for an arbitrary random vector `X`
and matrix signal-to-noise ratio in the interior of the positive semidefinite cone.  The version read is the published
conference paper in the NSF Public Access Repository (record 10084196); the same formulas are restated in G. Reeves,
V. Mayya and A. Volfovsky, arXiv:1907.02496v1, equations (7)-(10). -/
def GaussianMIDerivatives : Prop :=
  ∀ (d m : ℕ) (w : Fin m → ℝ) (x : Fin m → Fin d → ℝ) (B H : Matrix (Fin d) (Fin d) ℝ),
    (∀ j, 0 ≤ w j) → ∑ j, w j = 1 → B.PosDef → H.IsSymm →
    HasDerivAt (fun s : ℝ => gMI w x (B + s • H))
      ((∑ j, w j * ∫ t, (H * covF (postM w x B t) x).trace ∂(gN (B *ᵥ x j) B)) / 2) 0 ∧
    HasDerivAt (fun s : ℝ => ∑ j, w j *
        ∫ t, (H * covF (postM w x (B + s • H) t) x).trace ∂(gN ((B + s • H) *ᵥ x j) (B + s • H)))
      (-∑ j, w j * ∫ t, (H * covF (postM w x B t) x * (H * covF (postM w x B t) x)).trace ∂(gN (B *ᵥ x j) B)) 0

/-- Sanity instance: for a deterministic input the information, gradient and Hessian all vanish. -/
lemma gaussianMI_instance_one (w : Fin 1 → ℝ) (x : Fin 1 → Fin d → ℝ) (B H : Matrix (Fin d) (Fin d) ℝ)
    (hw : ∑ j, w j = 1) :
    HasDerivAt (fun s : ℝ => gMI w x (B + s • H))
      ((∑ j, w j * ∫ t, (H * covF (postM w x B t) x).trace ∂(gN (B *ᵥ x j) B)) / 2) 0 ∧
    HasDerivAt (fun s : ℝ => ∑ j, w j *
        ∫ t, (H * covF (postM w x (B + s • H) t) x).trace ∂(gN ((B + s • H) *ᵥ x j) (B + s • H)))
      (-∑ j, w j * ∫ t, (H * covF (postM w x B t) x * (H * covF (postM w x B t) x)).trace ∂(gN (B *ᵥ x j) B)) 0 := by
  have hw1 : w 0 = 1 := by simpa using hw
  have hp : ∀ (C : Matrix (Fin d) (Fin d) ℝ) t, postM w x C t = fun _ => 1 := by
    intro C t; funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [postM, hw1, (Real.exp_pos _).ne']
  have hc : covF (fun _ : Fin 1 => (1:ℝ)) x = 0 := by
    ext r c; simp [covF]
  have he : shannonEntropyNat (fun _ : Fin 1 => (1:ℝ)) = 0 := by simp [shannonEntropyNat]
  have hwf : w = fun _ => 1 := by funext j; obtain rfl : j = 0 := Subsingleton.elim _ _; exact hw1
  constructor
  · simp only [gMI, hp, hc, he]
    rw [hwf, he]; simpa using hasDerivAt_const (0:ℝ) (0:ℝ)
  · simp only [hp, hc]; simpa using hasDerivAt_const (0:ℝ) (0:ℝ)

end MatrixSNR

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
