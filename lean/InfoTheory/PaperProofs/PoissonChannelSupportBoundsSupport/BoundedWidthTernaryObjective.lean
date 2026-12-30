import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernarySystem
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryOptimality
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBranchGain
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MomentCompressionConsequences
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The mutual-information objective of the centered ternary family

Its signed extension is smooth at the binary face. Its weight gradient there
is given by the actual divergence contrasts.
-/

open Filter Set
open scoped ContDiff Topology BigOperators
open InfoTheory
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private abbrev Params := ℝ × (ℝ × ℝ × ℝ)

/-- The sum of the three actual conditional divergences, weighted using the
signed masses of the centered parameterization. -/
noncomputable def centeredPoissonTernaryMI (b : ℝ) (w : Params) : ℝ :=
  (1 - w.2.1 - w.2.2.1) * centeredPoissonTernaryDiv b (w, -w.1) +
    w.2.2.1 * centeredPoissonTernaryDiv b (w, w.2.2.2) +
    w.2.1 * centeredPoissonTernaryDiv b (w, w.1)

theorem centeredPoissonTernaryMI_contDiffAt {b a p t : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hp : 0 < p) (hpp : p < 1) (htₗ : -a < t) (htᵣ : t < a) (k : ℕ) :
    ContDiffAt ℝ k (centeredPoissonTernaryMI b) (a, p, 0, t) := by
  let x : Params := (a, p, 0, t)
  let D := centeredPoissonTernaryDiv b
  have hL : ContDiffAt ℝ k D (x, -a) :=
    centeredPoissonTernaryDiv_contDiffAt hb ha hp hpp htₗ htᵣ le_rfl k
  have hM : ContDiffAt ℝ k D (x, t) :=
    centeredPoissonTernaryDiv_contDiffAt hb ha hp hpp htₗ htᵣ htₗ.le k
  have hR : ContDiffAt ℝ k D (x, a) :=
    centeredPoissonTernaryDiv_contDiffAt hb ha hp hpp htₗ htᵣ (by linarith) k
  have hl := ContDiffAt.comp (g := D) (f := fun w : Params => (w, -w.1)) x hL
    (contDiffAt_id.prodMk contDiffAt_fst.neg)
  have hm := ContDiffAt.comp (g := D) (f := fun w : Params => (w, w.2.2.2)) x hM
    (contDiffAt_id.prodMk contDiffAt_snd.snd.snd)
  have hr := ContDiffAt.comp (g := D) (f := fun w : Params => (w, w.1)) x hR
    (contDiffAt_id.prodMk contDiffAt_fst)
  exact (((contDiffAt_const.sub contDiffAt_snd.fst).sub contDiffAt_snd.snd.fst).mul hl).add
    (contDiffAt_snd.snd.fst.mul hm) |>.add (contDiffAt_snd.fst.mul hr)

/-- The derivative in the three optimizing coordinates at the binary
face. The location direction disappears when the middle mass is zero. -/
theorem centeredPoissonTernaryMI_binary_partial {b a p t : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4) (htₗ : -a < t) (htᵣ : t < a)
    (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (centeredPoissonTernaryMI b) (a, p, 0, t) (0, v) =
      v.1 * (poissonTernaryKKTSystem b (a, p, 0, t)).1 +
        v.2.1 * (poissonTernaryKKTSystem b (a, p, 0, t)).2.1 := by
  let x : Params := (a, p, 0, t)
  let J := centeredPoissonTernaryMI b
  let e : ℝ × ℝ × ℝ := (v.1, v.2.1, 0)
  let w : ℝ × ℝ × ℝ := (0, 0, v.2.2)
  have hJ : ContDiffAt ℝ 1 J x := centeredPoissonTernaryMI_contDiffAt hb ha
    (by linarith) (by linarith) htₗ htᵣ 1
  have hd (r : ℝ × ℝ × ℝ) :
      HasDerivAt (fun s : ℝ => J (a, (p, 0, t) + s • r)) (fderiv ℝ J x (0, r)) 0 := by
    have hs : HasDerivAt (fun s : ℝ => (p, 0, t) + s • r) r 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (p, 0, t)).add ((hasDerivAt_id' (0 : ℝ)).smul_const r)
      change HasDerivAt (fun s : ℝ => (p, 0, t) + s • r) (0 + (1 : ℝ) • r) 0 at h
      simpa only [one_smul, zero_add] using h
    exact (hJ.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const (0 : ℝ) a).prodMk hs) (by simp [x])
  let lo := b ^ 2
  let mid := (b + (a + t) / 2) ^ 2
  let hi := (b + a) ^ 2
  let Q (y : ℕ) := (1 - p) * poissonPmf lo y + p * poissonPmf hi y
  let D (y : ℕ) := v.1 * (poissonPmf hi y - poissonPmf lo y) +
    v.2.1 * (poissonPmf mid y - poissonPmf lo y)
  have hlow : b ≤ b + (a + t) / 2 := by linarith only [htₗ]
  have hhigh : b + (a + t) / 2 ≤ b + a := by linarith only [htᵣ]
  have hmid : lo ≤ mid := pow_le_pow_left₀ hb.le hlow 2
  have hhi : mid ≤ hi := pow_le_pow_left₀ (hb.le.trans hlow) hhigh 2
  have hp := poissonTernaryObjective_hasDerivAt_weights_at_binary
    (dp := v.1) (dq := v.2.1) (sq_pos_of_pos hb) hmid hhi hpl hpr
  have hrow (u s : ℝ) : centeredPoissonTernaryDiv b ((a, p, 0, u), s) =
      poissonKL ((b + (a + s) / 2) ^ 2) Q := by
    change poissonKL ((b + (a + s) / 2) ^ 2)
      (fun y => (1 - p - 0) * poissonPmf lo y +
        0 * poissonPmf ((b + (a + u) / 2) ^ 2) y + p * poissonPmf hi y) = _
    simp only [sub_zero, zero_mul, add_zero, Q]
  have hlo' : (b + (a + -a) / 2) ^ 2 = lo := by dsimp [lo]; ring
  have hhi' : (b + (a + a) / 2) ^ 2 = hi := by dsimp [hi]; ring
  have heq (s : ℝ) : J (a, (p, 0, t) + s • e) =
      (1 - (p + s * v.1) - s * v.2.1) * poissonKL lo (fun y => Q y + s * D y) +
        s * v.2.1 * poissonKL mid (fun y => Q y + s * D y) +
        (p + s * v.1) * poissonKL hi (fun y => Q y + s * D y) := by
    have hpath : (p, 0, t) + s • e = (p + s * v.1, s * v.2.1, t) := by
      simp [e, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    have hout : (fun y => (1 - (p + s * v.1) - s * v.2.1) * poissonPmf lo y +
        s * v.2.1 * poissonPmf mid y + (p + s * v.1) * poissonPmf hi y) =
        (fun y => Q y + s * D y) := by
      funext y
      dsimp [Q, D]
      ring
    rw [hpath, ← hout]
    let Q' := fun y => (1 - (p + s * v.1) - s * v.2.1) * poissonPmf lo y +
      s * v.2.1 * poissonPmf mid y + (p + s * v.1) * poissonPmf hi y
    change (1 - (p + s * v.1) - s * v.2.1) * poissonKL ((b + (a + -a) / 2) ^ 2) Q' +
      s * v.2.1 * poissonKL mid Q' + (p + s * v.1) * poissonKL ((b + (a + a) / 2) ^ 2) Q' = _
    rw [hlo', hhi']
  have hev := (hd e).unique (hp.congr_of_eventuallyEq (Eventually.of_forall heq))
  have hw : fderiv ℝ J x (0, w) = 0 := by
    apply (hd w).unique
    apply (hasDerivAt_const (0 : ℝ) (J x)).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro s
    have hpath : (p, 0, t) + s • w = (p, 0, t + s * v.2.2) := by
      simp [w, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    dsimp only
    rw [hpath]
    change (1 - p - 0) * _ + 0 * _ + p * _ = _
    rw [zero_mul, add_zero]
    have hh (r : ℝ) : centeredPoissonTernaryDiv b ((a, p, 0, t + s * v.2.2), r) =
      centeredPoissonTernaryDiv b ((a, p, 0, t), r) := by
      rw [hrow, hrow]
    rw [hh, hh]
    simp [J, x, centeredPoissonTernaryMI]
  have hv : (0, v) = ((0 : ℝ), e) + (0, w) := by simp [e, w, Prod.mk.eta]
  change fderiv ℝ J x (0, v) = _
  rw [hv, map_add, hev, hw, add_zero]
  change _ = v.1 * (centeredPoissonTernaryDiv b (x, a) -
      centeredPoissonTernaryDiv b (x, -a)) +
    v.2.1 * (centeredPoissonTernaryDiv b (x, t) - centeredPoissonTernaryDiv b (x, -a))
  dsimp only [x]
  simp only [hrow, hlo', hhi'] <;> rfl

/-- Feasible centered ternary objectives are bounded by peak-only
capacity, including on their binary edge. -/
theorem centeredPoissonTernaryMI_le_cap {b a p q t : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hp : 0 < p) (hq : 0 ≤ q) (hw : 0 ≤ 1 - p - q)
    (htₗ : -a < t) (htᵣ : t < a) :
    centeredPoissonTernaryMI b (a, p, q, t) ≤
      dtpcCapNats (b ^ 2) (2 * b * a + a ^ 2) (2 * b * a + a ^ 2) := by
  let A := 2 * b * a + a ^ 2
  let x := (b + (a + t) / 2) ^ 2 - b ^ 2
  let pts : Fin 3 → ℝ := ![0, x, A]
  let mass : ProbDist (Fin 3) :=
    { pmf := ![1 - p - q, q, p]
      nonneg := by
        intro i
        fin_cases i
        · exact hw
        · exact hq
        · exact hp.le
      sum_one := by rw [Fin.sum_univ_three]; simp }
  have hA : A + b ^ 2 = (b + a) ^ 2 := by dsimp [A]; ring
  have hxmean : x + b ^ 2 = (b + (a + t) / 2) ^ 2 := by dsimp [x]; ring
  have hₗ : b < b + (a + t) / 2 := by linarith only [htₗ]
  have hᵣ : b + (a + t) / 2 < b + a := by linarith only [htᵣ]
  have hx : 0 < x := by
    have hh := pow_lt_pow_left₀ (n := 2) hₗ hb.le (by norm_num)
    linarith only [hh, hxmean]
  have hxA : x < A := by
    have hh := pow_lt_pow_left₀ (n := 2) hᵣ (hb.le.trans hₗ.le) (by norm_num)
    linarith only [hh, hA, hxmean]
  have hpts : ∀ i, 0 ≤ pts i ∧ pts i ≤ A := by
    intro i
    fin_cases i <;> simp [pts, hx.le, hxA.le, hx.le.trans hxA.le]
  have hsame : dtpcMINats (b ^ 2) pts mass = centeredPoissonTernaryMI b (a, p, q, t) := by
    rw [dtpcMINats_eq_avg_poissonKL_sub_outputPmf (sq_pos_of_pos hb) pts (fun i => (hpts i).1)
      mass pts (fun i => (hpts i).1) mass (2 : Fin 3) hp]
    have hs : countableRelativeEntropy (outputPmf (b ^ 2) pts mass) (outputPmf (b ^ 2) pts mass) = 0 := by
      simp [countableRelativeEntropy, relativeTerm_self]
    rw [hs, sub_zero, Fin.sum_univ_three]
    let Q := poissonTernaryOutput (b ^ 2) A x p q
    have hout : outputPmf (b ^ 2) pts mass = Q := by
      ext y
      simp [outputPmf, pts, mass, Q, Fin.sum_univ_three, poissonTernaryOutput]
    have htest (v : ℝ) : centeredPoissonTernaryDiv b ((a, p, q, t), v) =
        poissonKL ((b + (a + v) / 2) ^ 2) Q := by
      have hQ : Q = fun y => (1 - p - q) * poissonPmf (b ^ 2) y +
          q * poissonPmf ((b + (a + t) / 2) ^ 2) y + p * poissonPmf ((b + a) ^ 2) y := by
        funext y
        change (1 - p - q) * poissonPmf (b ^ 2) y + q * poissonPmf (x + b ^ 2) y +
          p * poissonPmf (A + b ^ 2) y = _
        rw [hA, hxmean]
      rw [hQ]
      rfl
    unfold centeredPoissonTernaryMI
    rw [htest, htest, htest, hout]
    have hleft : (b + (a + -a) / 2) ^ 2 = b ^ 2 := by ring
    have hright : (b + (a + a) / 2) ^ 2 = (b + a) ^ 2 := by ring
    simp [pts, mass, hleft, hright, hA, hxmean]
  have hmean : ∑ i : Fin 3, mass.pmf i * pts i ≤ A := by
    calc
      _ ≤ ∑ i : Fin 3, mass.pmf i * A :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpts i).2 (mass.nonneg i)
      _ = A := by rw [← Finset.sum_mul, mass.sum_one, one_mul]
  exact hsame ▸ dtpcMINats_le_dtpcCapNats (sq_pos_of_pos hb).le pts mass hpts hmean

/-- At any interior ternary optimizer, the gradient in the three
optimizing coordinates vanishes. -/
theorem centeredPoissonTernaryMI_stationary_of_optimal {b a p q t : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) (hw : 0 < 1 - p - q)
    (htₗ : -a < t) (htᵣ : t < a)
    (hcap : centeredPoissonTernaryMI b (a, p, q, t) =
      dtpcCapNats (b ^ 2) (2 * b * a + a ^ 2) (2 * b * a + a ^ 2))
    (hJ : DifferentiableAt ℝ (centeredPoissonTernaryMI b) (a, p, q, t)) :
    ∀ v : ℝ × ℝ × ℝ, fderiv ℝ (centeredPoissonTernaryMI b) (a, p, q, t) (0, v) = 0 := by
  let x : ℝ × ℝ × ℝ := (p, q, t)
  let J (z : ℝ × ℝ × ℝ) := centeredPoissonTernaryMI b (a, z)
  have hfeasible : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 x,
      0 < z.1 ∧ 0 < z.2.1 ∧ 0 < 1 - z.1 - z.2.1 ∧ -a < z.2.2 ∧ z.2.2 < a := by
    have hL : ContinuousAt (fun z : ℝ × ℝ × ℝ => 1 - z.1 - z.2.1) x :=
      (continuousAt_const.sub continuousAt_fst).sub continuousAt_snd.fst
    exact (continuousAt_fst.eventually (Ioi_mem_nhds hp)).and
      ((continuousAt_snd.fst.eventually (Ioi_mem_nhds hq)).and
        ((hL.eventually (Ioi_mem_nhds hw)).and
          (continuousAt_snd.snd.eventually (Ioo_mem_nhds htₗ htᵣ))))
  have hmax : IsLocalMax J x := by
    filter_upwards [hfeasible] with z hz
    change centeredPoissonTernaryMI b (a, z) ≤ centeredPoissonTernaryMI b (a, p, q, t)
    rw [hcap]
    exact centeredPoissonTernaryMI_le_cap hb ha hz.1 hz.2.1.le hz.2.2.1.le hz.2.2.2.1 hz.2.2.2.2
  have hfd : HasFDerivAt J
      (fderiv ℝ (centeredPoissonTernaryMI b) (a, x) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)) x := by
    have hpath : HasFDerivAt (fun z : ℝ × ℝ × ℝ => (a, z))
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)) x :=
      (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
    exact hJ.hasFDerivAt.comp x hpath
  have h0 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ) => L) hmax.fderiv_eq_zero
  rw [hfd.fderiv] at h0
  intro v
  exact DFunLike.congr_fun h0 v

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredPoissonTernaryMI_contDiffAt,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredPoissonTernaryMI_binary_partial,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredPoissonTernaryMI_le_cap,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredPoissonTernaryMI_stationary_of_optimal] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
