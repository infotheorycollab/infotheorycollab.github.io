import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryStationaritySmooth

/-! # The width derivative of the stationary binary contrast -/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma hasDerivAt_triple_path {F : ℝ × ℝ × ℝ → ℝ} {x y z : ℝ → ℝ} {a x' y' z' : ℝ}
    (hf : DifferentiableAt ℝ F (x a, y a, z a))
    (hx : HasDerivAt x x' a) (hy : HasDerivAt y y' a) (hz : HasDerivAt z z' a) :
    HasDerivAt (fun u => F (x u, y u, z u))
      (x' * deriv (fun v => F (v, y a, z a)) (x a) +
        y' * deriv (fun v => F (x a, v, z a)) (y a) +
        z' * deriv (fun v => F (x a, y a, v)) (z a)) a := by
  let L := fderiv ℝ F (x a, y a, z a)
  have hL : HasFDerivAt F L (x a, y a, z a) := hf.hasFDerivAt
  have h₁ : deriv (fun v => F (v, y a, z a)) (x a) = L (1, 0, 0) := by
    exact (hL.comp_hasDerivAt (x a) ((hasDerivAt_id (x a)).prodMk
      ((hasDerivAt_const (x a) (y a)).prodMk (hasDerivAt_const (x a) (z a))))).deriv
  have h₂ : deriv (fun v => F (x a, v, z a)) (y a) = L (0, 1, 0) := by
    exact (hL.comp_hasDerivAt (y a) ((hasDerivAt_const (y a) (x a)).prodMk
      ((hasDerivAt_id (y a)).prodMk (hasDerivAt_const (y a) (z a))))).deriv
  have h₃ : deriv (fun v => F (x a, y a, v)) (z a) = L (0, 0, 1) := by
    exact (hL.comp_hasDerivAt (z a) ((hasDerivAt_const (z a) (x a)).prodMk
      ((hasDerivAt_const (z a) (y a)).prodMk (hasDerivAt_id (z a))))).deriv
  rw [h₁, h₂, h₃]
  refine (hL.comp_hasDerivAt a (hx.prodMk (hy.prodMk hz))).congr_deriv ?_
  change L (x', y', z') = _
  rw [show (x', y', z') = x' • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
    y' • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + z' • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_add, map_smul, map_smul, map_smul]
  rfl

/-- The endpoint divergence constraint derivative is the sum of the two
moving-endpoint width derivatives and the derivative in the binary weight. -/
theorem centeredBinaryEndpointDifference_hasDerivAt_path {b a : ℝ} {p : ℝ → ℝ} {p' : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hp₀ : 0 < p a) (hp₁ : p a < 1)
    (hp : HasDerivAt p p' a) :
    let f := centeredBinaryTestingDiv b
    let F := fun v => centeredPoissonBinaryEndpointDifference b a v
    let w := fun t => deriv (fun x => f x (p a) t) a
    let s := deriv (f a (p a))
    HasDerivAt (fun x => centeredPoissonBinaryEndpointDifference b x (p x))
      (w a - w (-a) + s a + s (-a) + p' * deriv F (p a)) a := by
  intro f F w s
  let G := fun x : ℝ × ℝ × ℝ => f x.1 x.2.1 x.2.2
  let DRight := fun x => f x (p x) x
  let DLeft := fun x => f x (p x) (-x)
  have hdRight := (centeredBinaryTestingDiv_contDiffAt hb ha hp₀ hp₁
    (show -a ≤ a by linarith) 1).differentiableAt (by norm_num)
  have hdLeft := (centeredBinaryTestingDiv_contDiffAt hb ha hp₀ hp₁
    (show -a ≤ -a by rfl) 1).differentiableAt (by norm_num)
  have hRight := hasDerivAt_triple_path (F := G) hdRight (hasDerivAt_id a) hp (hasDerivAt_id a)
  have hLeft := hasDerivAt_triple_path (F := G) hdLeft (hasDerivAt_id a) hp (hasDerivAt_neg' a)
  have hEq (x v : ℝ) :
      f x v x - f x v (-x) = centeredPoissonBinaryEndpointDifference b x v := by
    unfold f centeredBinaryTestingDiv centeredPoissonBinaryEndpointDifference
    rw [show b + x / 2 + x / 2 = b + x by ring, show b + x / 2 + -x / 2 = b by ring]
  have hFunc : DRight - DLeft = fun x => centeredPoissonBinaryEndpointDifference b x (p x) := by
    funext x
    exact hEq x (p x)
  have h := hRight.sub hLeft
  change HasDerivAt (DRight - DLeft) _ a at h
  rw [hFunc] at h
  have hPRight : HasDerivAt (fun v => f a v a) (deriv (fun v => f a v a) (p a)) (p a) := by
    simpa only [id_eq, zero_mul, one_mul, zero_add, add_zero] using hasDerivAt_triple_path
      (F := G) hdRight (hasDerivAt_const (p a) a) (hasDerivAt_id (p a)) (hasDerivAt_const (p a) a)
  have hPLeft : HasDerivAt (fun v => f a v (-a)) (deriv (fun v => f a v (-a)) (p a)) (p a) := by
    simpa only [id_eq, zero_mul, one_mul, zero_add, add_zero] using hasDerivAt_triple_path
      (F := G) hdLeft (hasDerivAt_const (p a) a) (hasDerivAt_id (p a)) (hasDerivAt_const (p a) (-a))
  have hPart : deriv F (p a) = deriv (fun v => f a v a) (p a) -
      deriv (fun v => f a v (-a)) (p a) := by
    rw [show F = (fun v => f a v a) - (fun v => f a v (-a)) from (funext (hEq a)).symm]
    exact (hPRight.sub hPLeft).deriv
  refine h.congr_deriv ?_
  change (1 * w a + p' * deriv (fun v => f a v a) (p a) + 1 * s a) -
    (1 * w (-a) + p' * deriv (fun v => f a v (-a)) (p a) + (-1) * s (-a)) = _
  rw [hPart]
  ring

set_option maxHeartbeats 800000 in
/-- The central contrast derivative along the optimized binary branch has no
term from movement of the central testing point, by stationarity. -/
theorem centeredBinaryCriticalContrast_hasDerivAt_path {b a : ℝ} {p t : ℝ → ℝ} {p' t' : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hp₀ : 0 < p a) (hp₁ : p a < 1)
    (ht₀ : -a < t a) (ht₁ : t a < a) (hp : HasDerivAt p p' a) (ht : HasDerivAt t t' a)
    (hcrit : deriv (centeredBinaryTestingDiv b a (p a)) (t a) = 0) :
    let f := centeredBinaryTestingDiv b
    let F := fun x v s => poissonBinaryRowContrast (b ^ 2) (2 * b * x + x ^ 2)
      ((b + x / 2 + s / 2) ^ 2) v
    let w := fun t => deriv (fun x => f x (p a) t) a
    let s := deriv (f a (p a))
    HasDerivAt (fun x => F x (p x) (t x))
      (w (t a) - (w a + w (-a) + s a - s (-a)) / 2 +
        p' * deriv (fun v => F a v (t a)) (p a)) a := by
  intro f F w s
  let G := fun x : ℝ × ℝ × ℝ => f x.1 x.2.1 x.2.2
  have hdLeft := (centeredBinaryTestingDiv_contDiffAt hb ha hp₀ hp₁
    (show -a ≤ -a by rfl) 1).differentiableAt (by norm_num)
  have hd₀ := (centeredBinaryTestingDiv_contDiffAt hb ha hp₀ hp₁
    ht₀.le 1).differentiableAt (by norm_num)
  have hF := (centeredBinaryCentralContrast_contDiffAt hb ha hp₀ hp₁ ht₀ ht₁ 1).differentiableAt
    (by norm_num)
  let p₀ := fun _ : ℝ => p a
  have hpConst : HasDerivAt p₀ 0 a := hasDerivAt_const a (p a)
  have hLeft := hasDerivAt_triple_path (F := G) hdLeft (hasDerivAt_id a) hpConst (hasDerivAt_neg' a)
  have h₀ := hasDerivAt_triple_path (F := G) hd₀ (hasDerivAt_id a) hpConst (hasDerivAt_const a (t a))
  have hE := centeredBinaryEndpointDifference_hasDerivAt_path (p := p₀) hb ha hp₀ hp₁ hpConst
  simp only [id_eq, zero_mul, one_mul, zero_add, add_zero, neg_one_mul] at hLeft h₀ hE
  have hEq (x v u : ℝ) :
      F x v u = f x v u - f x v (-x) - centeredPoissonBinaryEndpointDifference b x v / 2 := by
    unfold F f poissonBinaryRowContrast centeredBinaryTestingDiv centeredPoissonBinaryEndpointDifference
    rw [show b + x / 2 + -x / 2 = b by ring,
      show b ^ 2 + (2 * b * x + x ^ 2) = (b + x) ^ 2 by ring]
    ring
  have hwidth := (h₀.sub hLeft).sub (hE.div_const 2)
  have hEqA : (fun x => F x (p a) (t a)) =
      ((fun x => f x (p a) (t a)) - (fun x => f x (p a) (-x))) -
        (fun x => centeredPoissonBinaryEndpointDifference b x (p a) / 2) := by
    funext x
    exact hEq x (p a) (t a)
  have hW : deriv (fun x => F x (p a) (t a)) a =
      w (t a) - (w a + w (-a) + s a - s (-a)) / 2 := by
    rw [hEqA, hwidth.deriv]
    unfold w s
    ring
  have hEqT : (fun u => F a (p a) u) =
      (fun u => f a (p a) u - f a (p a) (-a) - centeredPoissonBinaryEndpointDifference b a (p a) / 2) :=
    funext (hEq a (p a))
  have hT : deriv (fun u => F a (p a) u) (t a) = 0 := by
    have hTest : HasDerivAt (fun u => f a (p a) u) (deriv (f a (p a)) (t a)) (t a) := by
      simpa only [id_eq, zero_mul, one_mul, zero_add, add_zero] using hasDerivAt_triple_path
        (F := G) hd₀ (hasDerivAt_const (t a) a) (hasDerivAt_const (t a) (p a)) (hasDerivAt_id (t a))
    have h0' := (hTest.sub_const (f a (p a) (-a))).sub_const
      (centeredPoissonBinaryEndpointDifference b a (p a) / 2)
    rw [hEqT, h0'.deriv]
    exact hcrit
  have h := hasDerivAt_triple_path
    (F := fun x : ℝ × ℝ × ℝ => F x.1 x.2.1 x.2.2) hF (hasDerivAt_id a) hp ht
  simp only [id_eq, one_mul, hW, hT, mul_zero, add_zero] at h
  exact h

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredBinaryEndpointDifference_hasDerivAt_path,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredBinaryCriticalContrast_hasDerivAt_path] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
