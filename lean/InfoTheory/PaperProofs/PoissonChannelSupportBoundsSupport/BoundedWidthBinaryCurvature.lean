import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Defs

/-!
# Uniform binary weight curvature

Poisson rows have an explicit square-root affinity. It gives a positive lower bound
for the weight curvature whenever the separation in square-root coordinates is positive.
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma poissonPmf_geometric_mean {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (y : ℕ) :
    Real.sqrt (poissonPmf u y * poissonPmf v y) =
      Real.exp (-((Real.sqrt u - Real.sqrt v) ^ 2) / 2) *
        poissonPmf (Real.sqrt u * Real.sqrt v) y := by
  have hgeom : 0 ≤ Real.sqrt u * Real.sqrt v := by positivity
  have hr : 0 ≤ Real.exp (-((Real.sqrt u - Real.sqrt v) ^ 2) / 2) *
      poissonPmf (Real.sqrt u * Real.sqrt v) y :=
    mul_nonneg (Real.exp_pos _).le (poissonPmf_nonneg hgeom y)
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hr).mp
  rw [Real.sq_sqrt (mul_nonneg (poissonPmf_nonneg hu y) (poissonPmf_nonneg hv y))]
  unfold poissonPmf
  have hexp : Real.exp (-((Real.sqrt u - Real.sqrt v) ^ 2) / 2) *
      Real.exp (-(Real.sqrt u * Real.sqrt v)) = Real.exp (-(u + v) / 2) := by
    rw [← Real.exp_add]
    apply congrArg Real.exp
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hexp₂ : Real.exp (-(u + v) / 2) ^ 2 = Real.exp (-u) * Real.exp (-v) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hpow : ((Real.sqrt u * Real.sqrt v) ^ y) ^ 2 = u ^ y * v ^ y := by
    rw [← pow_mul, mul_comm y 2, pow_mul, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv, mul_pow]
  calc
    Real.exp (-u) * u ^ y / (y.factorial : ℝ) *
        (Real.exp (-v) * v ^ y / (y.factorial : ℝ)) =
      (Real.exp (-u) * Real.exp (-v)) * (u ^ y * v ^ y) / (y.factorial : ℝ) ^ 2 := by ring
    _ = (Real.exp (-(u + v) / 2) * (Real.sqrt u * Real.sqrt v) ^ y /
        (y.factorial : ℝ)) ^ 2 := by rw [div_pow, mul_pow, hexp₂, hpow]
    _ = (Real.exp (-((Real.sqrt u - Real.sqrt v) ^ 2) / 2) *
        (Real.exp (-(Real.sqrt u * Real.sqrt v)) * (Real.sqrt u * Real.sqrt v) ^ y /
          (y.factorial : ℝ))) ^ 2 := by rw [← hexp]; ring

/-- Closed form for the square-root affinity of two Poisson output rows. -/
theorem poissonPmf_sqrt_affinity {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    HasSum (fun y => Real.sqrt (poissonPmf u y * poissonPmf v y))
      (Real.exp (-((Real.sqrt u - Real.sqrt v) ^ 2) / 2)) := by
  simpa only [mul_one, poissonPmf_geometric_mean hu hv] using
    (poissonPmf_hasSum_one (show 0 ≤ Real.sqrt u * Real.sqrt v by positivity)).mul_left
      (Real.exp (-((Real.sqrt u - Real.sqrt v) ^ 2) / 2))

private lemma sq_sqrt_diff_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (x - y) ^ 2 / (x + y) := by
  apply (le_div_iff₀ hxy).2
  calc
    (Real.sqrt x - Real.sqrt y) ^ 2 * (x + y) ≤
        (Real.sqrt x - Real.sqrt y) ^ 2 * (Real.sqrt x + Real.sqrt y) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
        mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
    _ = (Real.sqrt x ^ 2 - Real.sqrt y ^ 2) ^ 2 := by ring
    _ = (x - y) ^ 2 := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- Uniform lower bound on the binary Gram diagonal for weights in a compact interior interval. -/
theorem poisson_binary_gram_ge {u v p : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4) :
    let f := fun y : ℕ => (poissonPmf v y - poissonPmf u y) ^ 2 /
      ((1 - p) * poissonPmf u y + p * poissonPmf v y)
    Summable f ∧
      2 * (1 - Real.exp (-((Real.sqrt u - Real.sqrt v) ^ 2) / 2)) ≤ ∑' y, f y := by
  intro f
  let s := fun y : ℕ => poissonPmf u y + poissonPmf v y
  let d := fun y : ℕ => poissonPmf v y - poissonPmf u y
  let Q := fun y : ℕ => (1 - p) * poissonPmf u y + p * poissonPmf v y
  have hQ (y : ℕ) : s y / 4 ≤ Q y ∧ Q y ≤ s y := by
    dsimp [s, Q]
    have hu' := (poissonPmf_pos hu y).le
    have hv' := (poissonPmf_pos hv y).le
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ 1 - p - 1 / 4 by linarith) hu',
        mul_nonneg (sub_nonneg.mpr hpl) hv']
    · nlinarith [mul_nonneg (show 0 ≤ 1 - p by linarith) hv',
        mul_nonneg (show 0 ≤ p by linarith) hu']
  have hs0 (y : ℕ) : 0 < s y := add_pos (poissonPmf_pos hu y) (poissonPmf_pos hv y)
  have hQ0 (y : ℕ) : 0 < Q y := (by linarith [hs0 y] : 0 < s y / 4).trans_le (hQ y).1
  have hdom (y : ℕ) : f y ≤ 4 * s y := by
    change d y ^ 2 / Q y ≤ 4 * s y
    apply (div_le_iff₀ (hQ0 y)).2
    have habs : |d y| ≤ s y := by
      dsimp only [d, s]
      exact abs_le.mpr ⟨by linarith [(poissonPmf_pos hv y).le],
        by linarith [(poissonPmf_pos hu y).le]⟩
    calc
      d y ^ 2 = |d y| ^ 2 := (sq_abs _).symm
      _ ≤ s y ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (4 * s y) * (s y / 4) := by ring
      _ ≤ 4 * s y * Q y := mul_le_mul_of_nonneg_left (hQ y).1 (by linarith [hs0 y])
  have hs : HasSum s (1 + 1) := (poissonPmf_hasSum_one hu.le).add (poissonPmf_hasSum_one hv.le)
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun y => div_nonneg (sq_nonneg (d y)) (hQ0 y).le) hdom (hs.summable.mul_left 4)
  let h := fun y : ℕ => (Real.sqrt (poissonPmf u y) - Real.sqrt (poissonPmf v y)) ^ 2
  have hpoint (y : ℕ) : h y = s y - 2 * Real.sqrt (poissonPmf u y * poissonPmf v y) := by
    dsimp [h, s]
    rw [sub_sq, Real.sq_sqrt (poissonPmf_nonneg hu.le y), Real.sq_sqrt (poissonPmf_nonneg hv.le y),
      Real.sqrt_mul (poissonPmf_nonneg hu.le y)]
    ring
  have hh : HasSum h (2 * (1 - Real.exp (-((Real.sqrt u - Real.sqrt v) ^ 2) / 2))) := by
    rw [show h = fun y => s y - 2 * Real.sqrt (poissonPmf u y * poissonPmf v y) from funext hpoint]
    convert hs.sub ((poissonPmf_sqrt_affinity hu.le hv.le).mul_left 2) using 1
    ring
  refine ⟨hf, ?_⟩
  rw [← hh.tsum_eq]
  apply Summable.tsum_le_tsum _ hh.summable hf
  intro y
  change h y ≤ d y ^ 2 / Q y
  calc
    h y ≤ d y ^ 2 / s y := by
      unfold h d s
      rw [show poissonPmf v y - poissonPmf u y = -(poissonPmf u y - poissonPmf v y) by ring,
        neg_sq]
      exact sq_sqrt_diff_le (poissonPmf_nonneg hu.le y) (poissonPmf_nonneg hv.le y) (hs0 y)
    _ ≤ d y ^ 2 / Q y := div_le_div_of_nonneg_left (sq_nonneg _) (hQ0 y) (hQ y).2

/-- A centered channel has a weight-curvature bound depending only on its width. -/
theorem centered_poisson_binary_gram_ge {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4) :
    let f := fun y : ℕ => (poissonPmf ((b + a) ^ 2) y - poissonPmf (b ^ 2) y) ^ 2 /
      ((1 - p) * poissonPmf (b ^ 2) y + p * poissonPmf ((b + a) ^ 2) y)
    Summable f ∧ 2 * (1 - Real.exp (-(a ^ 2) / 2)) ≤ ∑' y, f y := by
  have h := poisson_binary_gram_ge (u := b ^ 2) (v := (b + a) ^ 2)
    (by positivity) (by positivity) hpl hpr
  dsimp only at h ⊢
  rwa [Real.sqrt_sq hb.le, Real.sqrt_sq (add_nonneg hb.le ha.le),
    show b - (b + a) = -a by ring, neg_sq] at h

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonPmf_sqrt_affinity,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_binary_gram_ge,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_gram_ge] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
