import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernarySystem
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryStationarity
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryWeightPerturbation

/-! # Finite-dark-current smoothness of the optimized binary branch -/

open Filter Set
open scoped Topology ContDiff

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Testing divergence for the centered binary endpoint mixture. -/
noncomputable def centeredBinaryTestingDiv (b a p s : ℝ) : ℝ :=
  poissonKL ((b + a / 2 + s / 2) ^ 2) (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) p)

theorem centeredTernaryDiv_at_binary (b a p t s : ℝ) :
    centeredPoissonTernaryDiv b ((a, p, 0, t), s) = centeredBinaryTestingDiv b a p s := by
  change poissonSignedTernaryDivergence
      ![b ^ 2, (b + (a + t) / 2) ^ 2, (b + a) ^ 2, p, 0, (b + (a + s) / 2) ^ 2] =
    centeredBinaryTestingDiv b a p s
  unfold poissonSignedTernaryDivergence centeredBinaryTestingDiv twoPointQ
  change poissonKL ((b + (a + s) / 2) ^ 2) (fun y =>
      (1 - p - 0) * poissonPmf (b ^ 2) y +
        0 * poissonPmf ((b + (a + t) / 2) ^ 2) y + p * poissonPmf ((b + a) ^ 2) y) = _
  simp only [sub_zero, zero_mul, add_zero]
  rw [show b + (a + s) / 2 = b + a / 2 + s / 2 by ring,
    show (b + a) ^ 2 = b ^ 2 + (2 * b * a + a ^ 2) by ring]

theorem centeredBinaryTestingDiv_left (b a p : ℝ) :
    centeredBinaryTestingDiv b a p (-a) = poissonKL (b ^ 2)
      (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) p) := by
  unfold centeredBinaryTestingDiv
  rw [show b + a / 2 + -a / 2 = b by ring]

theorem centeredBinaryTestingDiv_right (b a p : ℝ) :
    centeredBinaryTestingDiv b a p a = poissonKL ((b + a) ^ 2)
      (twoPointQ (b ^ 2) (2 * b * a + a ^ 2) p) := by
  unfold centeredBinaryTestingDiv
  rw [show b + a / 2 + a / 2 = b + a by ring]

/-- The binary face has two stationary equations, one in the endpoint weight
and one in the central testing coordinate. -/
noncomputable def centeredBinaryStationarity (b : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (centeredPoissonBinaryEndpointDifference b x.1 x.2.1,
    deriv (centeredBinaryTestingDiv b x.1 x.2.1) x.2.2)

theorem centeredBinaryStationarity_eq (b : ℝ) (x : ℝ × ℝ × ℝ) :
    centeredBinaryStationarity b x =
      ((poissonTernaryKKTSystem b (x.1, x.2.1, 0, x.2.2)).1,
        (poissonTernaryKKTSystem b (x.1, x.2.1, 0, x.2.2)).2.2) := by
  unfold centeredBinaryStationarity poissonTernaryKKTSystem
  dsimp only
  simp only [centeredTernaryDiv_at_binary, centeredBinaryTestingDiv_left,
    centeredBinaryTestingDiv_right, centeredPoissonBinaryEndpointDifference]

/-- The actual binary stationary equations are jointly smooth near an interior
choice of weight and central position. -/
theorem centeredBinaryStationarity_contDiffAt {a b p t : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hp₀ : 0 < p) (hp₁ : p < 1)
    (htₗ : -a < t) (htᵣ : t < a) (k : ℕ) :
    ContDiffAt ℝ k (centeredBinaryStationarity b) (a, p, t) := by
  let γ := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1, (0 : ℝ), x.2.2)
  have hγ : ContDiff ℝ k γ := by unfold γ; fun_prop
  have h := (poissonTernaryKKTSystem_contDiffAt hb ha hp₀ hp₁ htₗ htᵣ k).comp
    (a, p, t) hγ.contDiffAt
  rw [show centeredBinaryStationarity b = fun x =>
    ((poissonTernaryKKTSystem b (γ x)).1, (poissonTernaryKKTSystem b (γ x)).2.2) from
      funext (centeredBinaryStationarity_eq b)]
  exact h.fst.prodMk h.snd.snd

/-- The actual central contrast is jointly smooth at an interior point of
the binary face. -/
theorem centeredBinaryCentralContrast_contDiffAt {a b p t : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hp₀ : 0 < p) (hp₁ : p < 1)
    (htₗ : -a < t) (htᵣ : t < a) (k : ℕ) :
    ContDiffAt ℝ k (fun x : ℝ × ℝ × ℝ =>
      poissonBinaryRowContrast (b ^ 2) (2 * b * x.1 + x.1 ^ 2)
        ((b + x.1 / 2 + x.2.2 / 2) ^ 2) x.2.1) (a, p, t) := by
  let γ := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1, (0 : ℝ), x.2.2)
  have hγ : ContDiff ℝ k γ := by unfold γ; fun_prop
  have h := (poissonTernaryKKTSystem_contDiffAt hb ha hp₀ hp₁ htₗ htᵣ k).comp
    (a, p, t) hγ.contDiffAt
  have hEq (x : ℝ × ℝ × ℝ) :
      poissonBinaryRowContrast (b ^ 2) (2 * b * x.1 + x.1 ^ 2)
        ((b + x.1 / 2 + x.2.2 / 2) ^ 2) x.2.1 =
      (poissonTernaryKKTSystem b (γ x)).2.1 - (poissonTernaryKKTSystem b (γ x)).1 / 2 := by
    unfold poissonTernaryKKTSystem γ
    dsimp only
    rw [centeredTernaryDiv_at_binary, centeredTernaryDiv_at_binary,
      centeredTernaryDiv_at_binary, centeredBinaryTestingDiv_left, centeredBinaryTestingDiv_right]
    unfold centeredBinaryTestingDiv poissonBinaryRowContrast
    rw [show b ^ 2 + (2 * b * x.1 + x.1 ^ 2) = (b + x.1) ^ 2 by ring]
    ring
  simp_rw [hEq]
  exact h.snd.fst.sub (h.fst.div_const 2)

/-- The actual binary testing divergence has joint derivatives in width,
endpoint weight and test position. -/
theorem centeredBinaryTestingDiv_contDiffAt {a b p t : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hp₀ : 0 < p) (hp₁ : p < 1)
    (ht : -a ≤ t) (k : ℕ) :
    ContDiffAt ℝ k (fun x : ℝ × ℝ × ℝ => centeredBinaryTestingDiv b x.1 x.2.1 x.2.2)
      (a, p, t) := by
  let γ := fun x : ℝ × ℝ × ℝ => ((x.1, x.2.1, (0 : ℝ), (0 : ℝ)), x.2.2)
  have hγ : ContDiff ℝ k γ := by unfold γ; fun_prop
  have h := (centeredPoissonTernaryDiv_contDiffAt hb ha hp₀ hp₁
    (show -a < 0 from neg_lt_zero.mpr ha) ha ht k).comp (a, p, t) hγ.contDiffAt
  have hEq : (fun x => centeredPoissonTernaryDiv b (γ x)) =
      fun x : ℝ × ℝ × ℝ => centeredBinaryTestingDiv b x.1 x.2.1 x.2.2 := by
    funext x
    exact centeredTernaryDiv_at_binary b x.1 x.2.1 0 x.2.2
  rw [← hEq]
  exact h

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredTernaryDiv_at_binary,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredBinaryTestingDiv_left,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredBinaryTestingDiv_right,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredBinaryStationarity_eq,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredBinaryStationarity_contDiffAt,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredBinaryCentralContrast_contDiffAt,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredBinaryTestingDiv_contDiffAt] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
