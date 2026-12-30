import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryStationaritySmooth
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryObjectiveBridge
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryCapacity

/-! The local capacity jump at the threshold of the actual binary optimizer. -/

open Filter Set
open scoped BigOperators Topology ContDiff

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- At a transverse threshold on the endpoint-optimal binary branch, the
actual peak-constrained capacity has the stated jump and right gain limit. -/
theorem poisson_capacity_jump_at_binary_threshold {b a l r : ℝ} {β : ℝ → ℝ × ℝ}
    (hb : 0 < b) (ha : 0 < a) (haI : a ∈ Ioo l r)
    (hβ : ∀ x ∈ Icc l r, ContDiffAt ℝ 2 β x ∧ centeredBinaryStationarity b (x, β x) = (0, 0) ∧
      (β x).1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ (β x).2 ∈ Ioo (-x) x)
    (hcap : ∀ x ∈ Icc l r, x ≤ a →
      dtpcCapNats (b ^ 2) (2 * b * x + x ^ 2) (2 * b * x + x ^ 2) =
        binaryMI (b ^ 2) (2 * b * x + x ^ 2) (β x).1) :
    let g (u : ℝ) := poissonBinaryRowContrast (b ^ 2) (2 * b * u + u ^ 2)
      ((b + u / 2 + (β u).2 / 2) ^ 2) (β u).1
    let f := centeredBinaryTestingDiv b a (β a).1
    let cap (u : ℝ) := dtpcCapNats (b ^ 2) (2 * b * u + u ^ 2) (2 * b * u + u ^ 2)
    let binary (u : ℝ) := binaryMI (b ^ 2) (2 * b * u + u ^ 2) (β u).1
    let L := poissonPmf (b ^ 2)
    let M := poissonPmf ((b + (a + (β a).2) / 2) ^ 2)
    let R := poissonPmf ((b + a) ^ 2)
    let Q y := (1 - (β a).1) * L y + (β a).1 * R y
    let D₁ y := R y - L y
    let D₂ y := M y - L y
    let S := (∑' y, D₂ y ^ 2 / Q y) - (∑' y, D₁ y * D₂ y / Q y) ^ 2 / (∑' y, D₁ y ^ 2 / Q y)
    g a = 0 → DifferentiableAt ℝ g a → 0 < deriv g a →
    deriv f (-a) < 0 → 0 < deriv f a → deriv (deriv f) (β a).2 < 0 →
    (∀ x ∈ Icc (-a) a, x ≠ -a → x ≠ (β a).2 → x ≠ a → f x < f (-a)) →
    0 < S ∧ ContDiffAt ℝ 1 cap a ∧
      HasDerivWithinAt (deriv cap) (deriv (deriv binary) a) (Iio a) a ∧
      HasDerivWithinAt (deriv cap) (deriv (deriv binary) a + (deriv g a) ^ 2 / S) (Ioi a) a ∧
      Tendsto (fun u => (cap u - binary u) / (u - a) ^ 2) (𝓝[>] a) (𝓝 ((deriv g a) ^ 2 / (2 * S))) ∧
      ∃ z : ℝ → ℝ × ℝ × ℝ, HasDerivAt (fun u => (z u).2.1) (deriv g a / S) a ∧
        z a = ((β a).1, 0, (β a).2) ∧
        Tendsto (fun u => (z u).2.1 / (u - a)) (𝓝[>] a) (𝓝 (deriv g a / S)) ∧
        ∀ᶠ u in 𝓝[>] a, -u < (z u).2.2 ∧ (z u).2.2 < u ∧
          ∃ opt : ShamaiOptimizer (b ^ 2) (2 * b * u + u ^ 2), opt.k = 3 ∧
            ∃ i, opt.pts i = (b + (u + (z u).2.2) / 2) ^ 2 - b ^ 2 ∧ opt.w.pmf i = (z u).2.1 := by
  intro g f cap binary L M R Q D₁ D₂ S hzero hdiff hg hleft hright hneg hgap
  let bin (u : ℝ) : ℝ × ℝ × ℝ := ((β u).1, 0, (β u).2)
  have haI' : a ∈ Icc l r := Ioo_subset_Icc_self haI
  have hNear : ∀ᶠ x in 𝓝 a, x ∈ Icc l r ∧ 0 < x := by
    filter_upwards [Icc_mem_nhds haI.1 haI.2, Ioi_mem_nhds ha] with x hx hxPos
    exact ⟨hx, hxPos⟩
  have hstat (u : ℝ) (hu : u ∈ Icc l r) :
      (poissonTernaryKKTSystem b (u, bin u)).1 = 0 ∧
        (poissonTernaryKKTSystem b (u, bin u)).2.2 = 0 := by
    have h := (hβ u hu).2.1
    rw [centeredBinaryStationarity_eq] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hmid (u : ℝ) (hu : u ∈ Icc l r) : (poissonTernaryKKTSystem b (u, bin u)).2.1 = g u := by
    have hbal := congrArg Prod.fst (hβ u hu).2.1
    change centeredPoissonBinaryEndpointDifference b u (β u).1 = 0 at hbal
    unfold centeredPoissonBinaryEndpointDifference at hbal
    have h := (centeredBinary_midContrast_eq_ternaryKKT (t := (β u).2) (sub_eq_zero.mp hbal)).2
    simpa only [bin, g, poissonBinaryRowContrast,
      show b ^ 2 + (2 * b * u + u ^ 2) = (b + u) ^ 2 by ring] using h
  have hKzero : poissonTernaryKKTSystem b (a, bin a) = 0 := by
    exact Prod.ext (hstat a haI').1 (Prod.ext ((hmid a haI').trans hzero) (hstat a haI').2)
  have hCross : HasDerivAt (fun x => (poissonTernaryKKTSystem b (x, bin x)).2.1) (deriv g a) a :=
    hdiff.hasDerivAt.congr_of_eventuallyEq (hNear.mono fun x hx => hmid x hx.1)
  have hbin : ContDiffAt ℝ 2 bin a :=
    ((hβ a haI').1.fst).prodMk (contDiffAt_const.prodMk (hβ a haI').1.snd)
  have hVal : (fun x => centeredPoissonTernaryMI b (x, bin x)) =ᶠ[𝓝 a] binary := by
    filter_upwards [hNear] with x hx
    have hp := (hβ x hx.1).2.2.1
    exact centeredPoissonTernaryMI_binary_eq hb hx.2 (by linarith only [hp.1]) (by linarith only [hp.2])
  have hcapL : ∀ᶠ x in 𝓝 a, x ≤ a → cap x = centeredPoissonTernaryMI b (x, bin x) := by
    filter_upwards [hNear, hVal] with x hx hval hxa
    exact (hcap x hx.1 hxa).trans hval.symm
  have hform : (fun s => centeredPoissonTernaryDiv b ((a, (β a).1, 0, (β a).2), s)) = f :=
    funext (centeredTernaryDiv_at_binary b a (β a).1 (β a).2)
  have hAt := (hβ a haI').2.2
  obtain ⟨hS, hcap₁, hcap₂l, hcap₂r, hgain, hz⟩ :=
    poissonTernaryCapacity_of_transverse_contact hb ha hAt.1.1 hAt.1.2 hAt.2.1 hAt.2.2
      hKzero (by rw [hform]; exact hneg) (by rw [hform]; exact hleft) (by rw [hform]; exact hright)
      (by simpa only [centeredTernaryDiv_at_binary] using hgap) hg (rfl : bin a = _) hbin
      (hNear.mono fun x hx => (hstat x hx.1).1) (Eventually.of_forall fun _ => rfl) hCross hcapL
  have hVal₂ := hVal.deriv.deriv_eq
  rw [hVal₂] at hcap₂l hcap₂r
  have hgain' : Tendsto (fun x => (cap x - binary x) / (x - a) ^ 2) (𝓝[>] a)
      (𝓝 ((deriv g a) ^ 2 / (2 * S))) := hgain.congr' <|
    (hVal.filter_mono nhdsWithin_le_nhds).mono fun x hx => by rw [hx]
  exact ⟨hS, hcap₁, hcap₂l, hcap₂r, hgain', hz⟩

run_cmd do
  let result := ``poisson_capacity_jump_at_binary_threshold
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
