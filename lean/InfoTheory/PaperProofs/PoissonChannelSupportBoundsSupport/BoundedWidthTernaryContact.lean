import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernarySystem
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthThreeContactStability
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryOptimality

/-!
# Global divergence inequality for the stationary Poisson branch

The fixed testing interval after normalizing by the half-width allows the
endpoint slopes and middle curvature to transfer the entire reference gap.
-/

open Filter Set
open scoped ContDiff Topology
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem partial_test_contDiffAt {n : ℕ∞ω} {F : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hn : n + 1 ≠ ∞) (hF : ContDiffAt ℝ (n + 1) F x) :
    ContDiffAt ℝ n (fun w : ℝ × ℝ => deriv (fun t => F (w.1, t)) w.2) x := by
  let e : ℝ × ℝ := (0, 1)
  have hD := (ContinuousLinearMap.apply ℝ ℝ e).contDiff.contDiffAt.comp x
    (hF.fderiv_right (m := n) le_rfl)
  apply hD.congr_of_eventuallyEq
  filter_upwards [hF.eventually hn] with w hw
  have hd := hw.differentiableAt (by simp : n + 1 ≠ 0)
  have hpath : HasDerivAt (fun t => (w.1, t)) e w.2 :=
    (hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2)
  exact (hd.hasFDerivAt.comp_hasDerivAt w.2 hpath).deriv

private theorem test_deriv_scale {D : ℝ → ℝ} {a t : ℝ}
    (hD : DifferentiableAt ℝ D (a * t)) :
    deriv (fun y => D (a * y)) t = a * deriv D (a * t) := by
  have hd : HasDerivAt (fun y : ℝ => a * y) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h := (hD.hasDerivAt.comp t hd).deriv
  exact h.trans (mul_comm _ _)

private theorem test_deriv2_scale {D : ℝ → ℝ} {a t : ℝ}
    (hD : ContDiffAt ℝ 2 D (a * t)) :
    deriv (deriv (fun y => D (a * y))) t = a ^ 2 * deriv (deriv D) (a * t) := by
  have hd : HasDerivAt (fun y : ℝ => a * y) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hdd := (hD.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsum := (hdd.hasDerivAt.comp t hd).const_mul a
  have hp : ∀ᶠ y in 𝓝 t, DifferentiableAt ℝ D (a * y) :=
    hd.continuousAt.eventually ((hD.eventually (by simp)).mono
      fun _ h => h.differentiableAt (by norm_num))
  have heq : deriv (fun y => D (a * y)) =ᶠ[𝓝 t] fun y => a * deriv D (a * y) :=
    hp.mono fun _ hy => test_deriv_scale hy
  rw [(hsum.congr_of_eventuallyEq heq).deriv]
  ring

/-- At a nondegenerate binary contact, the stationary ternary branch
satisfies the global divergence inequality for nearby half-widths. -/
theorem poissonTernaryStationaryBranch_eventually_KKT
    {b a p t : ℝ} {z : ℝ → ℝ × ℝ × ℝ}
    (hb : 0 < b) (ha : 0 < a) (hp : 0 < p) (hpp : p < 1)
    (htₗ : -a < t) (htᵣ : t < a)
    (hz₀ : z a = (p, 0, t)) (hz : ContDiffAt ℝ 3 z a)
    (hzero : ∀ᶠ u in 𝓝 a, poissonTernaryKKTSystem b (u, z u) = 0)
    (hneg : deriv (deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s))) t < 0)
    (hleft : deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s)) (-a) < 0)
    (hright : 0 < deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s)) a)
    (hgap : ∀ s ∈ Icc (-a) a, s ≠ -a → s ≠ t → s ≠ a →
      centeredPoissonTernaryDiv b ((a, p, 0, t), s) <
        centeredPoissonTernaryDiv b ((a, p, 0, t), -a)) :
    ∀ᶠ u in 𝓝 a, ∀ s ∈ Icc (-u) u, centeredPoissonTernaryDiv b ((u, z u), s) ≤
      centeredPoissonTernaryDiv b ((u, z u), -u) := by
  let D (u s : ℝ) := centeredPoissonTernaryDiv b ((u, z u), s)
  let F (w : ℝ × ℝ) := D w.1 (w.1 * w.2)
  let c (u : ℝ) := (z u).2.2 / u
  let d (u : ℝ) := (z u).2.2
  have hc₀ : c a = t / a := by simp [c, hz₀]
  have hcₗ : -1 < c a := by rw [hc₀, lt_div_iff₀ ha]; linarith
  have hcᵣ : c a < 1 := by rw [hc₀, div_lt_iff₀ ha]; linarith
  have hc : ContinuousAt c a := hz.continuousAt.snd.snd.div continuousAt_id ha.ne'
  have hrescale {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) : a * v ∈ Icc (-a) a :=
    ⟨by simpa using mul_le_mul_of_nonneg_left hv.1 ha.le,
      by simpa using mul_le_mul_of_nonneg_left hv.2 ha.le⟩
  have hD (v : ℝ) (hv : -a ≤ v) :
      ContDiffAt ℝ 3 (fun w : ℝ × ℝ => D w.1 w.2) (a, v) := by
    let γ : ℝ × ℝ → _ := fun w => ((w.1, z w.1), w.2)
    have hγ : ContDiffAt ℝ 3 γ (a, v) :=
      (contDiffAt_fst.prodMk (hz.comp (a, v) contDiffAt_fst)).prodMk contDiffAt_snd
    have hs := centeredPoissonTernaryDiv_contDiffAt hb ha hp hpp htₗ htᵣ hv 3
    have hγa : γ (a, v) = ((a, p, 0, t), v) := by simp [γ, hz₀]
    have hs' : ContDiffAt ℝ 3 (centeredPoissonTernaryDiv b) (γ (a, v)) := hγa.symm ▸ hs
    exact hs'.comp (a, v) hγ
  have hF (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ 3 F (a, v) :=
    ContDiffAt.comp (g := fun w : ℝ × ℝ => D w.1 w.2)
      (f := fun w : ℝ × ℝ => (w.1, w.1 * w.2)) (a, v) (hD (a * v) (hrescale hv).1)
      (contDiffAt_fst.prodMk (contDiffAt_fst.mul contDiffAt_snd))
  let f : ℝ → ℝ → ℝ := fun u v => F (u, v)
  let g : ℝ × ℝ → ℝ := fun w => deriv (f w.1) w.2
  let g₂ : ℝ × ℝ → ℝ := fun w => deriv (deriv (f w.1)) w.2
  have hg (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ 2 g (a, v) :=
    partial_test_contDiffAt (n := 2) (by norm_num) (hF v hv)
  have hg₂ (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 1) :
      ContDiffAt ℝ 1 g₂ (a, v) := partial_test_contDiffAt (n := 1) (by norm_num) (hg v hv)
  have hslice {n : ℕ∞ω} {G : ℝ × ℝ → ℝ} {u v : ℝ}
      (h : ContDiffAt ℝ n G (u, v)) : ContDiffAt ℝ n (fun y => G (u, y)) v :=
    h.comp v (contDiffAt_const.prodMk contDiffAt_id)
  have hder (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 1) :
      g (a, v) = a * deriv (D a) (a * v) :=
    test_deriv_scale ((hslice (hD (a * v) (hrescale hv).1)).differentiableAt (by norm_num))
  have hcIn : c a ∈ Icc (-1 : ℝ) 1 := ⟨hcₗ.le, hcᵣ.le⟩
  have haC : a * c a = t := by rw [hc₀]; field_simp
  have hgLeft : g (a, -1) < 0 := by
    rw [hder _ ⟨le_rfl, by norm_num⟩, mul_neg_one]
    exact mul_neg_of_pos_of_neg ha (by simpa [D, hz₀] using hleft)
  have hgRight : 0 < g (a, 1) := by
    rw [hder _ ⟨by norm_num, le_rfl⟩, mul_one]
    exact mul_pos ha (by simpa [D, hz₀] using hright)
  have hgMid : g₂ (a, c a) < 0 := by
    have hDₐ := (hslice (hD (a * c a) (hrescale hcIn).1)).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
    change deriv (deriv (fun y => D a (a * y))) (c a) < 0
    rw [test_deriv2_scale hDₐ, haC]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos ha) (by simpa [D, hz₀] using hneg)
  have hposA : ∀ᶠ u in 𝓝 a, 0 < u := Ioi_mem_nhds ha
  have hDnear : ∀ᶠ u in 𝓝 a, DifferentiableAt ℝ (D u) (d u) := by
    have hpath : ContinuousAt (fun u => (u, d u)) a :=
      continuousAt_id.prodMk hz.continuousAt.snd.snd
    have ht' : (a, d a) = (a, t) := by simp [d, hz₀]
    have hh : ContDiffAt ℝ 3 (fun w : ℝ × ℝ => D w.1 w.2) (a, d a) :=
      ht'.symm ▸ hD t htₗ.le
    have he := hpath.eventually (hh.eventually (by norm_num))
    exact he.mono fun _ hu => (hslice hu).differentiableAt (by norm_num)
  have hcts : ∀ᶠ u in 𝓝 a, f u (c u) ≤ f u (-1) ∧ f u 1 = f u (-1) ∧ deriv (f u) (c u) = 0 := by
    filter_upwards [hzero, hposA, hDnear] with u hu hu₀ hud
    have hm : u * c u = d u := by dsimp [c, d]; field_simp
    have hu₁ := congrArg Prod.fst hu
    have hu₂ := congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) hu
    have hu₃ := congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) hu
    change D u u - D u (-u) = 0 at hu₁
    change D u (d u) - D u (-u) = 0 at hu₂
    change deriv (D u) (d u) = 0 at hu₃
    have hscale := test_deriv_scale (a := u) (t := c u) (D := D u) (hm.symm ▸ hud)
    refine ⟨?_, ?_, ?_⟩
    · simpa [f, F, hm] using (sub_eq_zero.mp hu₂).le
    · simpa [f, F] using sub_eq_zero.mp hu₁
    · change deriv (fun y => D u (u * y)) (c u) = 0
      rw [hscale, hm, hu₃, mul_zero]
  have hlocal : ∀ᶠ u in 𝓝 a, ∀ v ∈ Icc (-1 : ℝ) 1, f u v ≤ f u (-1) := by
    refine threeContact_eventually_upperBound hcₗ hcᵣ hc
      (fun v hv => (hF v hv).continuousAt) ?_ ?_
      ((hg (-1) ⟨le_rfl, by norm_num⟩).continuousAt.eventually (Iio_mem_nhds hgLeft))
      ((hg 1 ⟨by norm_num, le_rfl⟩).continuousAt.eventually (Ioi_mem_nhds hgRight)) ?_ hcts
    · intro v hv hnₗ hnm hnᵣ
      have hnₗ' : a * v ≠ -a := by
        intro h
        apply hnₗ
        apply mul_left_cancel₀ ha.ne'
        simpa using h
      have hnm' : a * v ≠ t := fun h => hnm (mul_left_cancel₀ ha.ne' (h.trans haC.symm))
      have hnᵣ' : a * v ≠ a := by
        intro h
        apply hnᵣ
        apply mul_left_cancel₀ ha.ne'
        simpa using h
      simpa [f, F, D, hz₀] using hgap (a * v) (hrescale hv) hnₗ' hnm' hnᵣ'
    · apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro v hv
      exact ((hF v hv).eventually (by norm_num)).mono fun (_, _) hw =>
        (hslice hw).differentiableAt (by norm_num)
    · exact (((hg (c a) hcIn).eventually (by norm_num)).mono fun (_, _) h =>
          (hslice h).differentiableAt (by norm_num)).and
        ((hg₂ (c a) hcIn).continuousAt.eventually (Iio_mem_nhds hgMid))
  filter_upwards [hlocal, hposA] with u hu hu₀ s hs
  have hsn : s / u ∈ Icc (-1 : ℝ) 1 := ⟨(le_div_iff₀ hu₀).2 (by simpa using hs.1),
    (div_le_iff₀ hu₀).2 (by simpa using hs.2)⟩
  have hm : u * (s / u) = s := by field_simp
  simpa [f, F, D, hm] using hu (s / u) hsn

/-- A positive stationary ternary law satisfying the centered divergence
inequality realizes the actual Poisson optimizer. -/
theorem poissonOptimizer_of_centeredTernaryKKT {b a p q t : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) (hw : 0 < 1 - p - q)
    (htₗ : -a < t) (htᵣ : t < a)
    (hzero : poissonTernaryKKTSystem b (a, p, q, t) = 0)
    (hgap : ∀ s ∈ Icc (-a) a, centeredPoissonTernaryDiv b ((a, p, q, t), s) ≤
      centeredPoissonTernaryDiv b ((a, p, q, t), -a)) :
    dtpcCapNats (b ^ 2) (2 * b * a + a ^ 2) (2 * b * a + a ^ 2) =
        centeredPoissonTernaryDiv b ((a, p, q, t), -a) ∧
      ∃ opt : ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2), opt.k = 3 ∧
        ∃ i, opt.pts i = (b + (a + t) / 2) ^ 2 - b ^ 2 ∧ opt.w.pmf i = q := by
  let A := 2 * b * a + a ^ 2
  let x := (b + (a + t) / 2) ^ 2 - b ^ 2
  let Q := poissonTernaryOutput (b ^ 2) A x p q
  let D := fun s => centeredPoissonTernaryDiv b ((a, p, q, t), s)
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
  have hQ : Q = fun y => (1 - p - q) * poissonPmf (b ^ 2) y +
      q * poissonPmf ((b + (a + t) / 2) ^ 2) y + p * poissonPmf ((b + a) ^ 2) y := by
    funext y
    change (1 - p - q) * poissonPmf (b ^ 2) y + q * poissonPmf (x + b ^ 2) y +
      p * poissonPmf (A + b ^ 2) y = _
    rw [hA, hxmean]
  have hD (s : ℝ) : D s = poissonKL ((b + (a + s) / 2) ^ 2) Q := by
    rw [hQ]
    rfl
  have hL : D (-a) = poissonKL (b ^ 2) Q := by
    rw [hD]
    congr 1
    ring
  have hR : D a = poissonKL (A + b ^ 2) Q := by
    rw [hD, hA]
    congr 1
    ring
  have hM : D t = poissonKL (x + b ^ 2) Q := by rw [hD, hxmean]
  have hur := congrArg Prod.fst hzero
  have hum := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hzero
  change D a - D (-a) = 0 at hur
  change D t - D (-a) = 0 at hum
  have hgQ (v : ℝ) (hv₀ : 0 ≤ v) (hvA : v ≤ A) :
      poissonKL (v + b ^ 2) Q ≤ poissonKL (b ^ 2) Q := by
    let r := Real.sqrt (v + b ^ 2)
    let s := (2 * (r - b) - a) / a
    have hr : r ^ 2 = v + b ^ 2 := Real.sq_sqrt (by positivity)
    have hbr : b ≤ r := by
      have hh := Real.sqrt_le_sqrt (show b ^ 2 ≤ v + b ^ 2 by linarith)
      simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hb] using hh
    have hrb : r ≤ b + a := by
      have hh := Real.sqrt_le_sqrt (show v + b ^ 2 ≤ (b + a) ^ 2 by linarith only [hvA, hA])
      simpa only [Real.sqrt_sq_eq_abs, abs_of_pos (add_pos hb ha)] using hh
    have hs : s * a ∈ Icc (-a) a := by
      have hsa : s * a = 2 * (r - b) - a := by dsimp [s]; field_simp
      exact ⟨by linarith only [hsa, hbr], by linarith only [hsa, hrb]⟩
    have hs' : b + (a + s * a) / 2 = r := by dsimp [s]; field_simp; ring
    have hg := hgap (s * a) hs
    change D (s * a) ≤ D (-a) at hg
    rwa [hD, hs', hr, hL] at hg
  obtain ⟨opt, hk, hout, hi, hix, hiq⟩ :=
    poissonTernaryOptimizer_of_kkt (sq_pos_of_pos hb) hx hxA hp hq hw hgQ
      (hR.symm.trans ((sub_eq_zero.mp hur).trans hL))
      (hM.symm.trans ((sub_eq_zero.mp hum).trans hL))
  obtain ⟨j, hj⟩ := opt.endpoints.1
  have hj' := opt.kkt_eq j
  change poissonKL (opt.pts j + b ^ 2) opt.optQ = _ at hj'
  rw [hj, zero_add, hout, ← hL] at hj'
  exact ⟨hj'.symm, opt, hk, hi, hix, hiq⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTernaryStationaryBranch_eventually_KKT,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonOptimizer_of_centeredTernaryKKT] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
