import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernarySmoothness
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryJacobians
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryWeightDerivatives

/-!
# The centered Poisson stationarity equations

The first two equations compare the upper endpoint and middle atom to
the lower endpoint. The last equation differentiates the testing row
with respect to its location at the proposed middle atom.
-/

open Filter
open scoped ContDiff Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private abbrev BranchParameters := ℝ × (ℝ × ℝ × ℝ)

private noncomputable def centeredTernaryIntensities (b : ℝ) (w : BranchParameters × ℝ) :
    Fin 6 → ℝ :=
  ![b ^ 2, (b + (w.1.1 + w.1.2.2.2) / 2) ^ 2, (b + w.1.1) ^ 2,
    w.1.2.1, w.1.2.2.1, (b + (w.1.1 + w.2) / 2) ^ 2]

/-- Divergence of a centered testing row from the three-atom output.
The branch inputs are half-width, right weight, middle weight and middle
location. The final argument is the testing row location. -/
noncomputable def centeredPoissonTernaryDiv (b : ℝ) (w : BranchParameters × ℝ) : ℝ :=
  poissonSignedTernaryDivergence (centeredTernaryIntensities b w)

/-- All fixed finite mixed derivatives of the centered divergence exist
at a binary face with a proposed interior middle atom. -/
theorem centeredPoissonTernaryDiv_contDiffAt
    {b a p t s : ℝ} (hb : 0 < b) (ha : 0 < a) (hp : 0 < p) (hpp : p < 1)
    (htₗ : -a < t) (htᵣ : t < a) (hs : -a ≤ s) (k : ℕ) :
    ContDiffAt ℝ k (centeredPoissonTernaryDiv b) ((a, p, 0, t), s) := by
  have hlow : b < b + (a + t) / 2 := by linarith only [htₗ]
  have hhigh : b + (a + t) / 2 < b + a := by linarith only [htᵣ]
  have htest : 0 < b + (a + s) / 2 := by linarith only [hs, hb]
  have hm := poissonSignedTernaryDivergence_contDiffAt
    (sq_pos_of_pos hb) (pow_lt_pow_left₀ hlow hb.le (by norm_num : 2 ≠ 0))
    (pow_lt_pow_left₀ hhigh (hb.trans hlow).le (by norm_num : 2 ≠ 0))
    hp hpp (sq_pos_of_pos htest) k
  have hcoordinates : ContDiff ℝ k (centeredTernaryIntensities b) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [centeredTernaryIntensities] <;> fun_prop
  exact hm.comp ((a, p, 0, t), s) hcoordinates.contDiffAt

/-- Centered endpoint and middle-row contrasts and the middle-row
stationarity equation. -/
noncomputable def poissonTernaryKKTSystem (b : ℝ) (w : BranchParameters) : ℝ × ℝ × ℝ :=
  let d := fun s => centeredPoissonTernaryDiv b (w, s)
  (d w.1 - d (-w.1), d w.2.2.2 - d (-w.1), deriv d w.2.2.2)

/-- The actual three-equation system is jointly smooth at the binary
face, allowing the middle weight to vary in both directions. -/
theorem poissonTernaryKKTSystem_contDiffAt
    {b a p t : ℝ} (hb : 0 < b) (ha : 0 < a) (hp : 0 < p) (hpp : p < 1)
    (htₗ : -a < t) (htᵣ : t < a) (k : ℕ) :
    ContDiffAt ℝ k (poissonTernaryKKTSystem b) (a, p, 0, t) := by
  let x : BranchParameters := (a, p, 0, t)
  let D := centeredPoissonTernaryDiv b
  let γ : BranchParameters → BranchParameters × ℝ := fun w => (w, w.2.2.2)
  have hplus : ContDiffAt ℝ k D (x, a) := centeredPoissonTernaryDiv_contDiffAt hb ha hp hpp htₗ htᵣ
    (show -a ≤ a by linarith) k
  have hminus : ContDiffAt ℝ k D (x, -a) := centeredPoissonTernaryDiv_contDiffAt hb ha hp hpp htₗ htᵣ
    (show -a ≤ -a by rfl) k
  have hmid : ContDiffAt ℝ (k + 1) D (x, t) := by
    exact_mod_cast centeredPoissonTernaryDiv_contDiffAt hb ha hp hpp htₗ htᵣ htₗ.le (k + 1)
  have hplus' : ContDiffAt ℝ k (fun w => D (w, w.1)) x :=
    ContDiffAt.comp (g := D) (f := fun w : BranchParameters => (w, w.1)) x hplus
      (contDiffAt_id.prodMk contDiffAt_fst)
  have hminus' : ContDiffAt ℝ k (fun w => D (w, -w.1)) x :=
    ContDiffAt.comp (g := D) (f := fun w : BranchParameters => (w, -w.1)) x hminus
      (contDiffAt_id.prodMk contDiffAt_fst.neg)
  have hγ (n : ℕ∞ω) : ContDiffAt ℝ n γ x := by unfold γ; fun_prop
  have hmid' : ContDiffAt ℝ k (fun w => D (γ w)) x :=
    ContDiffAt.comp (g := D) (f := γ) x (hmid.of_le (by simp)) (hγ k)
  let e : BranchParameters × ℝ := (0, 1)
  let F := fun w => (fderiv ℝ D (γ w)) e
  have hF : ContDiffAt ℝ k F x :=
    (ContinuousLinearMap.apply ℝ ℝ e).contDiff.contDiffAt.comp x
      (ContDiffAt.comp (g := fderiv ℝ D) (f := γ) x (hmid.fderiv_right le_rfl) (hγ k))
  have hγlim : Tendsto γ (𝓝 x) (𝓝 (x, t)) := (hγ 0).continuousAt.tendsto
  have hnear : ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ D (γ w) :=
    (hγlim.eventually (hmid.eventually (by simp))).mono fun _ h =>
      h.differentiableAt (by exact_mod_cast Nat.succ_ne_zero k)
  have hEq : (fun w : BranchParameters => deriv (fun s => D (w, s)) w.2.2.2) =ᶠ[𝓝 x] F := by
    filter_upwards [hnear] with w h
    have hvertical : HasDerivAt (fun s : ℝ => (w, s)) e w.2.2.2 :=
      (hasDerivAt_const w.2.2.2 w).prodMk (hasDerivAt_id w.2.2.2)
    exact (h.hasFDerivAt.comp_hasDerivAt w.2.2.2 hvertical).deriv
  exact (hplus'.sub hminus').prodMk
    ((hmid'.sub hminus').prodMk (hF.congr_of_eventuallyEq hEq))

/-- The optimized binary face uses a fixed output law when the proposed
middle location moves. -/
private theorem centeredPoissonTernaryDiv_binary_location_irrelevant (b a p t t' s : ℝ) :
    centeredPoissonTernaryDiv b ((a, p, 0, t), s) =
      centeredPoissonTernaryDiv b ((a, p, 0, t'), s) := by
  simp [centeredPoissonTernaryDiv, centeredTernaryIntensities, poissonSignedTernaryDivergence]

private theorem centeredTernaryContrast_hasDerivAt_weight_line
    {b a p t s dp dq : ℝ} (hb : 0 < b) (ha : 0 < a) (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4)
    (htl : -a ≤ t) (htr : t ≤ a) (hsl : -a ≤ s) (hsr : s ≤ a) :
    let lo := b ^ 2
    let u := (b + (a + t) / 2) ^ 2
    let hi := (b + a) ^ 2
    let v := (b + (a + s) / 2) ^ 2
    let Q := fun y => (1 - p) * poissonPmf lo y + p * poissonPmf hi y
    let D := fun y => dp * (poissonPmf hi y - poissonPmf lo y) +
      dq * (poissonPmf u y - poissonPmf lo y)
    HasDerivAt (fun r : ℝ =>
      centeredPoissonTernaryDiv b ((a, p + r * dp, r * dq, t), s) -
      centeredPoissonTernaryDiv b ((a, p + r * dp, r * dq, t), -a))
      (-(∑' y, (poissonPmf v y - poissonPmf lo y) * D y / Q y)) 0 := by
  intro lo u hi v Q D
  have hmem {s : ℝ} (h₁ : -a ≤ s) (h₂ : s ≤ a) :
      lo ≤ (b + (a + s) / 2) ^ 2 ∧ (b + (a + s) / 2) ^ 2 ≤ hi := by
    have hl : b ≤ b + (a + s) / 2 := by linarith only [h₁]
    have hh : b + (a + s) / 2 ≤ b + a := by linarith only [h₂]
    exact ⟨pow_le_pow_left₀ hb.le hl 2, pow_le_pow_left₀ (hb.le.trans hl) hh 2⟩
  have hu := hmem htl htr
  have hv := hmem hsl hsr
  have h := poissonTernaryContrast_hasDerivAt_weights
    (p' := dp) (q' := dq) (sq_pos_of_pos hb) hu.1 hu.2 hv.1 hv.2 hpl hpr
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  have hQ : (fun y => (1 - (p + r * dp) - r * dq) * poissonPmf lo y +
      r * dq * poissonPmf u y + (p + r * dp) * poissonPmf hi y) =
      (fun y => Q y + r * D y) := by
    funext y
    dsimp [Q, D]
    ring
  change (centeredPoissonTernaryDiv b ((a, p + r * dp, r * dq, t), s) -
    centeredPoissonTernaryDiv b ((a, p + r * dp, r * dq, t), -a)) =
      (poissonKL v (fun y => Q y + r * D y) - poissonKL lo (fun y => Q y + r * D y))
  rw [← hQ]
  let R := fun y => (1 - (p + r * dp) - r * dq) * poissonPmf lo y +
    r * dq * poissonPmf u y + (p + r * dp) * poissonPmf hi y
  change poissonKL v R - poissonKL ((b + (a + -a) / 2) ^ 2) R =
    poissonKL v R - poissonKL lo R
  have hl : (b + (a + -a) / 2) ^ 2 = lo := by dsimp [lo]; ring
  rw [hl]

set_option maxHeartbeats 1000000 in
/-- Identification of the block Jacobian of the actual KKT map at the
binary contact. The two weight rows are the countable Poisson Gram block. -/
theorem poissonTernaryKKTSystem_partial_eq_jacobian
    {b a p t : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4) (htₗ : -a < t) (htᵣ : t < a)
    (hstationary : deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s)) t = 0) :
    let lo := b ^ 2
    let u := (b + (a + t) / 2) ^ 2
    let hi := (b + a) ^ 2
    let Q := fun y => (1 - p) * poissonPmf lo y + p * poissonPmf hi y
    let d₁ := fun y => poissonPmf hi y - poissonPmf lo y
    let d₂ := fun y => poissonPmf u y - poissonPmf lo y
    ∃ Lp Lq : ℝ,
      fderiv ℝ (poissonTernaryKKTSystem b) (a, p, 0, t) ∘L
        ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ) =
      ternaryStationaryJacobian (∑' y, d₁ y ^ 2 / Q y) (∑' y, d₁ y * d₂ y / Q y)
        (∑' y, d₂ y ^ 2 / Q y) Lp Lq
        (deriv (deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s))) t) := by
  intro lo u hi Q d₁ d₂
  let F := poissonTernaryKKTSystem b
  let x : BranchParameters := (a, p, 0, t)
  let G := fderiv ℝ F x ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)
  let ep : ℝ × ℝ × ℝ := (1, 0, 0)
  let eq : ℝ × ℝ × ℝ := (0, 1, 0)
  let et : ℝ × ℝ × ℝ := (0, 0, 1)
  have hp : 0 < p := by linarith
  have hpp : p < 1 := by linarith
  have hFc : ContDiffAt ℝ 1 F x := poissonTernaryKKTSystem_contDiffAt hb ha hp hpp htₗ htᵣ 1
  have hF := hFc.differentiableAt one_ne_zero
  have hdir (h : ℝ × ℝ × ℝ) :
      HasDerivAt (fun r : ℝ => F (a, (p, 0, t) + r • h)) (G h) 0 := by
    have hline : HasDerivAt (fun r : ℝ => (a, (p, 0, t) + r • h)) (0, h) 0 := by
      have hline' := (hasDerivAt_const (0 : ℝ) (p, 0, t)).add ((hasDerivAt_id' (0 : ℝ)).smul_const h)
      have hs : HasDerivAt (fun r : ℝ => (p, 0, t) + r • h) h 0 := by
        rw [show (fun r : ℝ => (p, 0, t) + r • h) = (fun _ : ℝ => (p, 0, t)) +
          (fun r : ℝ => r • h) by rfl]
        simpa only [zero_add, one_smul] using hline'
      exact (hasDerivAt_const (0 : ℝ) a).prodMk hs
    exact hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [x])
  have hproj₁ (h : ℝ × ℝ × ℝ) :
      HasDerivAt (fun r : ℝ => (F (a, (p, 0, t) + r • h)).1) ((G h).1) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 (hdir h)
  have hproj₂ (h : ℝ × ℝ × ℝ) :
      HasDerivAt (fun r : ℝ => (F (a, (p, 0, t) + r • h)).2.1) ((G h).2.1) 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘L (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 (hdir h)
  have hproj₃ (h : ℝ × ℝ × ℝ) :
      HasDerivAt (fun r : ℝ => (F (a, (p, 0, t) + r • h)).2.2) ((G h).2.2) 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 (hdir h)
  have hhi : (b + (a + a) / 2) ^ 2 = hi := by dsimp [hi]; ring
  have hweightPath (r dp dq : ℝ) :
      (p, 0, t) + r • (dp, dq, (0 : ℝ)) = (p + r * dp, r * dq, t) := by
    simp [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  have hweight₁ (dp dq : ℝ) :
      HasDerivAt (fun r : ℝ => (F (a, (p, 0, t) + r • (dp, dq, (0 : ℝ)))).1)
        (-(∑' y, d₁ y * (dp * d₁ y + dq * d₂ y) / Q y)) 0 := by
    have hd := centeredTernaryContrast_hasDerivAt_weight_line (dp := dp) (dq := dq)
      hb ha hpl hpr htₗ.le htᵣ.le (by linarith : -a ≤ a) le_rfl
    have hval : (-(∑' y, (poissonPmf ((b + (a + a) / 2) ^ 2) y - poissonPmf lo y) *
        (dp * d₁ y + dq * d₂ y) / Q y)) = -(∑' y, d₁ y * (dp * d₁ y + dq * d₂ y) / Q y) := by
      rw [hhi]
    refine (hd.congr_deriv hval).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [hweightPath]
    rfl
  have hweight₂ (dp dq : ℝ) :
      HasDerivAt (fun r : ℝ => (F (a, (p, 0, t) + r • (dp, dq, (0 : ℝ)))).2.1)
        (-(∑' y, d₂ y * (dp * d₁ y + dq * d₂ y) / Q y)) 0 := by
    have hd := centeredTernaryContrast_hasDerivAt_weight_line (dp := dp) (dq := dq)
      hb ha hpl hpr htₗ.le htᵣ.le htₗ.le htᵣ.le
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [hweightPath]
    rfl
  have h₁₁ : (G ep).1 = -(∑' y, d₁ y ^ 2 / Q y) := by
    have hh := (hproj₁ ep).unique (hweight₁ 1 0)
    simpa only [one_mul, zero_mul, add_zero, pow_two] using hh
  have h₁₂ : (G eq).1 = -(∑' y, d₁ y * d₂ y / Q y) := by
    have hh := (hproj₁ eq).unique (hweight₁ 0 1)
    simpa only [one_mul, zero_mul, zero_add] using hh
  have h₂₁ : (G ep).2.1 = -(∑' y, d₁ y * d₂ y / Q y) := by
    have hh := (hproj₂ ep).unique (hweight₂ 1 0)
    simpa only [one_mul, zero_mul, add_zero, mul_comm] using hh
  have h₂₂ : (G eq).2.1 = -(∑' y, d₂ y ^ 2 / Q y) := by
    have hh := (hproj₂ eq).unique (hweight₂ 0 1)
    simpa only [one_mul, zero_mul, zero_add, pow_two] using hh
  let D := fun s => centeredPoissonTernaryDiv b (x, s)
  have hD : ContDiffAt ℝ 2 D t := by
    have h : ContDiffAt ℝ 2 (centeredPoissonTernaryDiv b) (x, t) :=
      centeredPoissonTernaryDiv_contDiffAt hb ha hp hpp htₗ htᵣ htₗ.le 2
    exact h.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have h₁t : (G et).1 = 0 := by
    apply (hproj₁ et).unique
    apply (hasDerivAt_const (0 : ℝ) (D a - D (-a))).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro r
    simp only [et, F, poissonTernaryKKTSystem, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.mk_add_mk, Prod.smul_mk,
      Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]
    rw [centeredPoissonTernaryDiv_binary_location_irrelevant b a p (t + r) t a,
      centeredPoissonTernaryDiv_binary_location_irrelevant b a p (t + r) t (-a)]
  have hmove : HasDerivAt (fun r : ℝ => t + r) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add t
  have h₂t : (G et).2.1 = 0 := by
    apply (hproj₂ et).unique
    have hD' : HasDerivAt D 0 t :=
      (hD.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)).hasDerivAt.congr_deriv hstationary
    have hh := (hD'.comp_of_eq 0 hmove (by simp)).sub_const (D (-a))
    simp only [one_mul, zero_mul] at hh
    apply hh.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro r
    simp only [et, F, poissonTernaryKKTSystem, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.mk_add_mk, Prod.smul_mk,
      Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero, Function.comp_apply]
    rw [centeredPoissonTernaryDiv_binary_location_irrelevant b a p (t + r) t (t + r),
      centeredPoissonTernaryDiv_binary_location_irrelevant b a p (t + r) t (-a)]
  have h₃t : (G et).2.2 = deriv (deriv D) t := by
    apply (hproj₃ et).unique
    have hDD := (hD.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hh := hDD.hasDerivAt.comp_of_eq 0 hmove (by simp)
    simp only [mul_one] at hh
    apply hh.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro r
    have he : (p, 0, t) + r • et = (p, 0, t + r) := by
      simp [et, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    dsimp only
    rw [he]
    change deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t + r), s)) (t + r) =
      deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s)) (t + r)
    exact congrArg (fun D : ℝ → ℝ => deriv D (t + r))
      (funext (centeredPoissonTernaryDiv_binary_location_irrelevant b a p (t + r) t))
  refine ⟨(G ep).2.2, (G eq).2.2, ?_⟩
  change G = _
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = z.1 • ep + z.2.1 • eq + z.2.2 • et := by
    simp [ep, eq, et, Prod.mk.eta]
  calc
    G z = z.1 • G ep + z.2.1 • G eq + z.2.2 • G et := by
      conv_lhs => rw [hz, map_add, map_add, map_smul, map_smul, map_smul]
    _ = _ := by
      rw [ternaryStationaryJacobian_apply]
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, h₁₁, h₁₂, h₁t, mul_zero, add_zero]
        ring
      · apply Prod.ext
        · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul,
            h₂₁, h₂₂, h₂t, mul_zero, add_zero]
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h₃t]
          change _ = (G ep).2.2 * z.1 + (G eq).2.2 * z.2.1 + deriv (deriv D) t * z.2.2
          ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredPoissonTernaryDiv_contDiffAt,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTernaryKKTSystem_contDiffAt,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTernaryKKTSystem_partial_eq_jacobian] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
