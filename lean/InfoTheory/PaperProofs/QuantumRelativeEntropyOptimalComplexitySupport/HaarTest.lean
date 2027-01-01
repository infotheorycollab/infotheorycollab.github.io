import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.HaarRate
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.LabelFrame

/-! A recovered entropy estimate distinguishes the two ensembles using
a fixed threshold. The tail cost of the physical subsampler is 1/12. -/
noncomputable section
open Matrix Finset Real Function MeasureTheory InfoTheory
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Recovery (Op Hist power GroupE uniform)
open Lobatto Spectral Toss RareBlock Product
attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel
variable {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
  {d B P m : ℕ} {a κ ε p t : ℝ}

def accurate (p κ ε : ℝ) (M : ι → Op (Hist m (Fin (d+1)))) (val : ι → ℝ) :=
  ∀ (A C : DensityMatrix (d+1)), A.mat=fixed d p → A.mat ≤ (κ:ℂ) • C.mat →
    (∑ i, if ε < |val i-entropyD A C| then (M i * power m C.mat).trace.re else 0) ≤ 1/3

theorem subsampled_test [Nonempty D]
    (M : ι → Op (Hist m (Fin (d+1)))) (val : ι → ℝ)
    (hM : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i=1) (ha : accurate p κ ε M val)
    {V : Matrix (Fin (d+1)) D ℂ} (hv : Vᴴ*V=1) {R : Op (Fin (d+1))}
    (hR : R.PosSemidef) (hR' : R.trace=1) (ht : t ∈ Set.Icc (0:ℝ) 1) (c : ℝ) :
    ∃ H : Op (Hist (subCap 12 m t) D), 0 ≤ H ∧ H ≤ 1 ∧
      ∀ (ω : Op D), ω.PosSemidef → ω.trace=1 →
        ∀ A C : DensityMatrix (d+1), A.mat=fixed d p → A.mat ≤ (κ:ℂ) • C.mat →
          C.mat=((1-t:ℝ):ℂ) • R+(t:ℂ) • (V*ω*Vᴴ) →
          let u := (H*power (subCap 12 m t) ω).trace.re
          u ∈ Set.Icc (0:ℝ) 1 ∧
            (entropyD A C+ε < c → u ≤ 5/12) ∧ (c < entropyD A C-ε → 1-u ≤ 5/12) := by
  let n := subCap 12 m t
  let N := subsamplePOVM 12 (le_refl t) R V M
  have hn (i : ι) : (N i).PosSemidef := subsamplePOVM_pos _ ht _ _ _ hM i
  have hn' : ∑ i, N i=1 := subsamplePOVM_complete _ _ hR hR' hv hs
  let S := univ.filter fun i => c ≤ val i
  let H := ∑ i ∈ S, N i
  have hH : 0 ≤ H := (Matrix.posSemidef_sum _ fun i _ => hn i).nonneg
  have hH' : H ≤ 1 := by
    rw [← sub_nonneg,← hn',← Finset.sum_add_sum_compl S N]
    unfold H
    rw [add_sub_cancel_left]
    exact (Matrix.posSemidef_sum _ fun i _ => hn i).nonneg
  refine ⟨H,hH,hH',?_⟩
  intro ω hw hw' A C hA hAC hC u
  have htr : (power n ω).trace=1 := by rw [power_tr,hw',one_pow]
  have herr (s : Finset ι) (he : ∀ i ∈ s, ε < |val i-entropyD A C|) :
      ((∑ i ∈ s, N i)*power n ω).trace.re ≤ 5/12 := by
    have he' := subsamplePOVM_event (by norm_num : 0 < 12) ht (le_refl t)
      hR hR' hv hM hs hw hw' s
    rw [← hC] at he'
    have he₁ : (∑ i ∈ s, (M i*power m C.mat).trace.re) ≤ 1/3 := by
      apply le_trans _ (ha A C hA hAC)
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun i hi => mem_filter.mpr ⟨mem_univ _,he _ hi⟩
      exact fun i _ _ => Observation.expectation_nonneg (hM i).nonneg (power_pos C.posSemidef _)
    rw [Finset.sum_mul,trace_sum,Complex.re_sum]
    unfold N n
    push_cast at he'
    linarith only [he',he₁]
  refine ⟨effect (power_pos hw _) htr hH hH',?_,?_⟩
  · intro hlt
    exact herr S (fun i hi => by linarith [(mem_filter.mp hi).2,le_abs_self (val i-entropyD A C)])
  intro hlt
  have hsub : ∑ i ∈ Sᶜ, N i=1-H := by rw [← hn',← sum_add_sum_compl S N];unfold H;abel
  have hsum := herr Sᶜ (fun i hi => by
    have hi' : ¬c ≤ val i := fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i,h⟩)
    linarith [neg_le_abs (val i-entropyD A C)])
  rw [hsub,Matrix.sub_mul,Matrix.one_mul,trace_sub,htr,Complex.sub_re,Complex.one_re] at hsum
  exact hsum

variable [Nonempty (Space B P)] {μ ν : Law} {k : ℕ}

theorem active_floor (e : Fin d ≃ Space B P) (hd : 0 < d)
    (hp : 0 < P) (hp' : 3*B ≤ P) (hr : (d:ℝ)=(B:ℝ)+P)
    (ha : 0 ≤ a) (he : 0 < ε) (h₁ : p=1000*ε) (h₂ : p ≤ 1/2) (hk : 2 ≤ κ)
    (hq : (1+a)*(p/κ) ≤ 1/2)
    (h : Atoms μ) (h' : Atoms ν) (hμ : μ (fun _ => 1)=1)
    (hν : ν (fun _ => 1)=1) (hm₁ : μ id=1) (hm₂ : ν id=1)
    (hmatch : ∀ i : ℕ, i ≤ k → μ (fun x => x^i)=ν (fun x => x^i))
    (hc : B*(2*(phi a 2)^2+8) ≤ ((d:ℝ)/1000)^2/24)
    (hwidth : B*√(8*(1/2:ℝ)^k) < 1/12)
    (hsep : 1/100 < target B P a d μ-target B P a d ν)
    (M : ι → Op (Hist m (Fin (d+1)))) (val : ι → ℝ)
    (hM : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i=1) (hacc : accurate p κ ε M val) :
    (d:ℝ)^2/128 < 12*m*(a*(p/κ)) := by
  let t := a*(p/κ)
  have hk' : 0 < κ := by linarith
  have hpos : 0 < p := by linarith
  have ht : t ∈ Set.Icc (0:ℝ) 1 := by
    unfold t
    exact ⟨by positivity,by linarith [show 0 < p/κ by positivity]⟩
  have htz : 0 < 1-t := by unfold t; linarith [show 0 < p/κ by positivity]
  have hR : p/κ/(1-t) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by positivity,(div_le_one htz).mpr ?_⟩
    unfold t; linarith
  obtain ⟨hR,hR'⟩ := Toss.base hd hR
  have hV : (pad d*wire e)ᴴ*(pad d*wire e)=1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (pad d)ᴴ,pad_iso,
      Matrix.one_mul,wire_iso]
  let mid := (target B P a d μ+target B P a d ν)/2
  let c := bias a p κ-p*mid
  obtain ⟨H,hH,hH',hprob⟩ := subsampled_test M val hM hs hacc hV hR hR' ht c
  have hpoint (x : Fin B → ℝ) (hx : inRange x) (u : GroupE (Space B P)) :
      let f := test H u (spectrum P x d)
      f ∈ Set.Icc (0:ℝ) 1 ∧
      (|score P a d x-target B P a d μ| ≤ 1/1000 → f ≤ 5/12) ∧
      (|score P a d x-target B P a d ν| ≤ 1/1000 → 1-f ≤ 5/12) := by
    obtain ⟨hw,hw',A,C,hA,hC,hAC,hD⟩ := realized e hd hp (by omega) hr ha hpos h₂ hk hq hx u
    obtain ⟨hu,h₀,h₁'⟩ := hprob _ hw hw' A C hA hAC hC
    refine ⟨hu,?_,?_⟩
    · intro hscore
      apply h₀
      rw [hD]
      unfold c
      have hv : 1/1000 < score P a d x-mid := by unfold mid;linarith [(abs_le.mp hscore).1]
      nlinarith [mul_lt_mul_of_pos_left hv hpos]
    intro hscore
    apply h₁'
    rw [hD]
    unfold c
    have hv : 1/1000 < mid-score P a d x := by unfold mid;linarith [(abs_le.mp hscore).2]
    nlinarith [mul_lt_mul_of_pos_left hv hpos]
  have hi (x : Fin B → ℝ) : Integrable (fun u => test H u (spectrum P x d)) (uniform _) :=
    (test_cont H _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu (x : Fin B → ℝ) (z : ℝ) (hz : ∀ u, test H u (spectrum P x d) ≤ z) :
      haar_test H d x ≤ z := by
    simpa [haar_test] using integral_mono (hi x) (integrable_const z) hz
  refine lt_of_lt_of_le (ensemble_test h h' hμ hν hm₁ hm₂ hmatch ha hp hp' hr hc hwidth
      hH hH' ?_ ?_ ?_) ?_
  · intro x hx
    exact ⟨integral_nonneg (fun u => (hpoint x hx u).1.1),hu x 1 (fun u => (hpoint x hx u).1.2)⟩
  · exact fun x hx hnear => hu x _ fun u => (hpoint x hx u).2.1 hnear
  · intro x hx hnear
    have hlow : (7:ℝ)/12 ≤ haar_test H d x := by
      have hu' (u : GroupE (Space B P)) : (7:ℝ)/12 ≤ test H u (spectrum P x d) := by
        linarith [(hpoint x hx u).2.2 hnear]
      simpa [haar_test] using integral_mono (integrable_const ((7:ℝ)/12)) (hi x) hu'
    linarith
  · simpa [subCap,t] using Nat.floor_le (show 0 ≤ ((12:ℕ):ℝ)*m*t by have := ht.1;positivity)
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
