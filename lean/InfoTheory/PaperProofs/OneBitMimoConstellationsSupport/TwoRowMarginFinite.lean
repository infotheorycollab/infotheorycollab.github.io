import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.AnalyticLevelSetGraph
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowDegenerateOrigin
import Mathlib.Topology.DiscreteSubset

/-! Finiteness of the maximizers in the nonorthogonal two-margin model. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter Real Set
open scoped Topology

/-- Global maximizers of the payoff written in the two received coordinates. -/
def marginPayoffMaximizers (a c b k : ℝ) : Set (ℝ × ℝ) :=
  {z | ∀ w : ℝ × ℝ, marginPayoff a c b k w.1 w.2 ≤ marginPayoff a c b k z.1 z.2}

private theorem marginPayoffMaximizers_swap (a c b k : ℝ) :
    Prod.swap '' marginPayoffMaximizers a c b k = marginPayoffMaximizers c a b k := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    intro x
    change marginPayoff c a b k x.1 x.2 ≤ marginPayoff c a b k w.2 w.1
    rw [marginPayoff_swap a c b k x.2 x.1, marginPayoff_swap a c b k w.1 w.2]
    exact hw x.swap
  · intro hz
    refine ⟨z.swap, ?_, Prod.swap_swap z⟩
    intro x
    change marginPayoff a c b k x.1 x.2 ≤ marginPayoff a c b k z.2 z.1
    rw [marginPayoff_swap c a b k x.2 x.1, marginPayoff_swap c a b k z.1 z.2]
    exact hz x.swap

private theorem marginPayoffMaximizers_neg (a c b k : ℝ) :
    (fun z : ℝ × ℝ => -z) '' marginPayoffMaximizers a c b k = marginPayoffMaximizers a c b k := by
  have hF (z : ℝ × ℝ) : marginPayoff a c b k (-z.1) (-z.2) = marginPayoff a c b k z.1 z.2 := by
    have h (x : ℝ) : gaussianDivergence (-x) = gaussianDivergence x := by
      simp only [gaussianDivergence, neg_neg, gaussianPlus_neg, binEntropy_one_sub]
    simp only [marginPayoff, h, gaussianSignMean_odd, neg_sq]
    ring
  have hneg {z : ℝ × ℝ} (hz : z ∈ marginPayoffMaximizers a c b k) :
      -z ∈ marginPayoffMaximizers a c b k := by
    intro w
    change marginPayoff a c b k w.1 w.2 ≤ marginPayoff a c b k (-z.1) (-z.2)
    rw [hF z]
    exact hz w
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hneg hw
  · exact fun hz => ⟨-z, hneg hz, neg_neg z⟩

private theorem marginPayoff_accPt_larger_fst {a c b k : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ marginPayoffMaximizers a c b k) (hv : marginCurvatureVV c b z.1 z.2 ≠ 0)
    (ha : AccPt z (𝓟 (marginPayoffMaximizers a c b k))) :
    ∃ w : ℝ × ℝ, z.1 < w.1 ∧ AccPt w (𝓟 (marginPayoffMaximizers a c b k)) := by
  let F := fun w : ℝ × ℝ => marginPayoff a c b k w.1 w.2
  let G := fun w : ℝ × ℝ => marginPayoff_u c b k w.2 w.1
  let M := F z
  have hzF : ∀ w, F w ≤ M := hz
  have hlev : marginPayoffMaximizers a c b k = {w | F w = M} := by
    ext w
    constructor
    · intro hw
      exact le_antisymm (hzF w) (hw z)
    · intro hw y
      exact (hzF y).trans_eq hw.symm
  have hG (w : ℝ × ℝ) (hw : F w = M) : G w = 0 := by
    apply marginPayoff_u_zero_of_max (c := a)
    intro t s
    rw [marginPayoff_swap a c b k s t, marginPayoff_swap a c b k w.1 w.2]
    exact (hzF (s,t)).trans_eq hw.symm
  have hV : fderiv ℝ G z (0,1) ≠ 0 := by
    change fderiv ℝ G (z.1,z.2) (0,1) ≠ 0
    rw [show fderiv ℝ G (z.1,z.2) (0,1) = _ from fderiv_marginPayoff_v_snd c b k z.1 z.2]
    exact hv
  rw [hlev] at ha ⊢
  exact analyticLevelSet_accPt_larger_fst (analyticAt_marginPayoff a c b k z)
    (analyticAt_marginPayoff_v c b k z) hV (hG z rfl) hG ha

private theorem marginPayoff_accPt_larger_snd {a c b k : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ marginPayoffMaximizers a c b k) (hu : marginCurvatureUU a b z.1 z.2 ≠ 0)
    (ha : AccPt z (𝓟 (marginPayoffMaximizers a c b k))) :
    ∃ w : ℝ × ℝ, z.2 < w.2 ∧ AccPt w (𝓟 (marginPayoffMaximizers a c b k)) := by
  have hz' : z.swap ∈ marginPayoffMaximizers c a b k := by
    rw [← marginPayoffMaximizers_swap]
    exact ⟨z, hz, rfl⟩
  have hswap : Function.Injective (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    fun _ _ h => by simpa only [Prod.swap_swap] using congrArg Prod.swap h
  have ha' : AccPt z.swap (𝓟 (marginPayoffMaximizers c a b k)) := by
    simpa only [Filter.map_principal, marginPayoffMaximizers_swap] using
      ha.map continuous_swap.continuousAt hswap
  obtain ⟨w, hw, hacc⟩ := marginPayoff_accPt_larger_fst hz' hu ha'
  refine ⟨w.swap, hw, ?_⟩
  simpa only [Filter.map_principal, marginPayoffMaximizers_swap] using
    hacc.map continuous_swap.continuousAt hswap

private theorem marginPayoff_strict_curvatures_of_ne_zero {a c b k : ℝ} {z : ℝ × ℝ}
    (hb : 0 ≤ b) (hk : 0 < k) (hz : z ∈ marginPayoffMaximizers a c b k) (hn : z ≠ 0) :
    marginCurvatureUU a b z.1 z.2 < 0 ∧ marginCurvatureVV c b z.1 z.2 < 0 := by
  have hne : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra! he
    exact hn (Prod.ext he.1 he.2)
  have hS : z.swap ∈ marginPayoffMaximizers c a b k := by
    rw [← marginPayoffMaximizers_swap]
    exact ⟨z, hz, rfl⟩
  exact ⟨marginPayoff_curvatureUU_neg_at_nonzero_max hb hk (fun x y => hz (x,y)) hne,
    marginPayoff_curvatureUU_neg_at_nonzero_max hb hk (fun x y => hS (x,y)) hne.symm⟩

private theorem marginPayoff_accPt_eq_zero {a c b k : ℝ} (hb : 0 ≤ b) (hk : 0 < k)
    (hc : IsCompact (marginPayoffMaximizers a c b k)) :
    ∀ z ∈ derivedSet (marginPayoffMaximizers a c b k), z = 0 := by
  let S := marginPayoffMaximizers a c b k
  let A := derivedSet S
  have hAS : A ⊆ S := (isClosed_iff_derivedSet_subset S).mp hc.isClosed
  have hAc : IsCompact A := hc.of_isClosed_subset (isClosed_derivedSet S) hAS
  have hno_pos (f : ℝ × ℝ → ℝ) (hf : Continuous f)
      (hstep : ∀ z ∈ A, 0 < f z → ∃ w ∈ A, f z < f w) : ∀ z ∈ A, f z ≤ 0 := by
    intro z hz
    by_contra! hp
    obtain ⟨x, hx, hm⟩ := hAc.exists_isMaxOn ⟨z,hz⟩ hf.continuousOn
    obtain ⟨w, hw, hlt⟩ := hstep x hx (hp.trans_le (hm hz))
    exact hlt.not_ge (hm hw)
  have hfst : ∀ z ∈ A, z.1 ≤ 0 := hno_pos Prod.fst continuous_fst fun z hz hp => by
    have hne : z ≠ 0 := fun h => hp.ne' (congrArg Prod.fst h)
    have hV := (marginPayoff_strict_curvatures_of_ne_zero hb hk (hAS hz) hne).2.ne
    obtain ⟨w, hw, hA⟩ := marginPayoff_accPt_larger_fst (hAS hz) hV hz
    exact ⟨w, hA, hw⟩
  have hsnd : ∀ z ∈ A, z.2 ≤ 0 := hno_pos Prod.snd continuous_snd fun z hz hp => by
    have hne : z ≠ 0 := fun h => hp.ne' (congrArg Prod.snd h)
    have hU := (marginPayoff_strict_curvatures_of_ne_zero hb hk (hAS hz) hne).1.ne
    obtain ⟨w, hw, hA⟩ := marginPayoff_accPt_larger_snd (hAS hz) hU hz
    exact ⟨w, hA, hw⟩
  intro z hz
  have hz' : -z ∈ A := by
    have ha : AccPt z (𝓟 S) := hz
    simpa only [A, mem_derivedSet, S, Filter.map_principal, marginPayoffMaximizers_neg] using
      ha.map continuous_neg.continuousAt neg_injective
  exact Prod.ext (le_antisymm (hfst z hz) (neg_nonpos.mp (hfst (-z) hz')))
    (le_antisymm (hsnd z hz) (neg_nonpos.mp (hsnd (-z) hz')))

/-- A compact maximizing set for nonorthogonal received coordinates is finite.
The positive definite power cost handles the degenerate Hessian at the origin. -/
theorem finite_marginPayoffMaximizers {a c b k : ℝ} (hb : 0 ≤ b) (hk : 0 < k)
    (hpd : k ^ 2 < 4 * a * c) (hc : IsCompact (marginPayoffMaximizers a c b k)) :
    (marginPayoffMaximizers a c b k).Finite := by
  let S := marginPayoffMaximizers a c b k
  have hA₀ := marginPayoff_accPt_eq_zero hb hk hc
  apply hc.finite
  apply isDiscrete_iff_nhdsNE.mpr
  intro z _
  by_contra hacc
  have hz : z ∈ derivedSet S := ⟨hacc⟩
  have hzero := hA₀ z hz
  subst z
  have hzS : (0 : ℝ × ℝ) ∈ S := (isClosed_iff_derivedSet_subset S).mp hc.isClosed hz
  by_cases hu : marginCurvatureUU a b 0 0 = 0
  · by_cases hv : marginCurvatureVV c b 0 0 = 0
    · have hmax : ∀ x y, marginPayoff a c b k x y ≤ marginPayoff a c b k 0 0 :=
        fun x y => hzS (x,y)
      have h₁ := marginPayoff_curvature_nonpos_of_max hmax 1 1
      have h₂ := marginPayoff_curvature_nonpos_of_max hmax 1 (-1)
      have hUV : marginCurvatureUV b k 0 0 = 0 := by
        rw [hu, hv] at h₁ h₂
        linarith only [h₁, h₂]
      have ha : a = gaussianSignDensity 0 ^ 2 / 2 := by
        simp only [marginCurvatureUU, gaussianDivergence_secondDeriv_zero, mul_zero, zero_mul, add_zero] at hu
        linarith only [hu]
      have hc' : c = gaussianSignDensity 0 ^ 2 / 2 := by
        simp only [marginCurvatureVV, marginCurvatureUU, gaussianDivergence_secondDeriv_zero,
          mul_zero, zero_mul, add_zero] at hv
        linarith only [hv]
      have hk' : k = b * gaussianSignDensity 0 ^ 2 := by
        unfold marginCurvatureUV at hUV
        nlinarith only [hUV]
      have hpd' : b * gaussianSignDensity 0 ^ 2 < gaussianSignDensity 0 ^ 2 := by
        rw [← hk']
        have h : k ^ 2 < (gaussianSignDensity 0 ^ 2) ^ 2 := by
          rw [ha, hc'] at hpd
          nlinarith only [hpd]
        exact (sq_lt_sq₀ hk.le (sq_nonneg _)).mp h
      apply marginPayoff_origin_not_accPt_degenerate hb hpd'
      simpa only [mem_derivedSet, S, marginPayoffMaximizers, ha, hc', hk'] using hz
    · obtain ⟨w, hw, hwA⟩ := marginPayoff_accPt_larger_fst hzS hv hz
      exact hw.ne (congrArg Prod.fst (hA₀ w hwA)).symm
  · obtain ⟨w, hw, hwA⟩ := marginPayoff_accPt_larger_snd hzS hu hz
    exact hw.ne (congrArg Prod.snd (hA₀ w hwA)).symm

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let axioms ← Lean.collectAxioms ``finite_marginPayoffMaximizers
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "the Gaussian maximizer finiteness proof depends on disallowed axioms: {extra}"
