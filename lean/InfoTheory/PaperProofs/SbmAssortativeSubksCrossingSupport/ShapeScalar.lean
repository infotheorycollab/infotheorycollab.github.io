import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Kernel
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapeCurvature
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The scalar hybrid divergence at a single coordinate, including the exact
second derivative for a finite sum of Potts channels. -/
open Set Filter Topology
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section
set_option linter.deprecated false

def phi (q c t z : ℝ) :=
  (pottsDen q t z * Real.log (pottsDen q t z) + c/2 * (pottsDen q t z - 1)^2)/q

def psi (q c t z : ℝ) := t*(Real.log (pottsDen q t z) + 1 + c*(pottsDen q t z - 1))

def curvature (q c t z : ℝ) := q*t^2/pottsDen q t z + c*q*t^2

variable {q c t p z μ : ℝ} {n : ℕ}

theorem continuous_phi (q c t : ℝ) : Continuous (phi q c t) := by
  have d : Continuous (pottsDen q t) := by unfold pottsDen; fun_prop
  exact ((Real.continuous_mul_log.comp d).add
    (continuous_const.mul ((d.sub continuous_const).pow 2))).div_const _

theorem phi_first (hq : 0 < q) (hz : 0 < pottsDen q t z) :
    HasDerivAt (phi q c t) (psi q c t z) z := by
  have d : HasDerivAt (pottsDen q t) (q*t) z := by
    unfold pottsDen; simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (q*t)).const_add (1-t)
  have hd := (((Real.hasDerivAt_mul_log hz.ne').comp z d).add
    (((d.sub_const 1).pow 2).const_mul (c/2))).div_const q
  convert hd using 1
  · rfl
  · unfold psi
    field_simp
    ring

theorem phi_second (hz : 0 < pottsDen q t z) :
    HasDerivAt (psi q c t) (curvature q c t z) z := by
  have d : HasDerivAt (pottsDen q t) (q*t) z := by
    unfold pottsDen; simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (q*t)).const_add (1-t)
  have hd := (((d.log hz.ne').add_const 1).add ((d.sub_const 1).const_mul c)).const_mul t
  convert hd using 1
  · rfl
  · unfold curvature
    ring

def contrast (F : ℝ → ℝ → ℝ) (p t μ : ℝ) (n : ℕ) (z : ℝ) :=
  (∑ k ∈ Finset.range n, p^k * F (t^(k+1)) z) - μ * F 1 z

def mass (p t : ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, p^k * (t^(k+1))^2

theorem contrast_deriv {F G : ℝ → ℝ → ℝ}
    (h : ∀ k < n, HasDerivAt (F (t^(k+1))) (G (t^(k+1)) z) z)
    (h₁ : HasDerivAt (F 1) (G 1 z) z) :
    HasDerivAt (contrast F p t μ n) (contrast G p t μ n z) z := by
  unfold contrast
  apply HasDerivAt.sub
  · exact HasDerivAt.fun_sum fun i hi => (h i (Finset.mem_range.mp hi)).const_mul _
  · exact h₁.const_mul _

theorem contrast_scale (hz : 0 < z) (hq : 0 < q) :
    z * contrast (curvature q c) p t μ n z =
      pottsTrace q p t n z - μ - c*q*(μ-mass p t n)*z := by
  have base : z * curvature q c 1 z = 1 + c*q*z := by
    simp [curvature,pottsDen]
    field_simp
  have aux : z * (∑ k ∈ Finset.range n, p^k * curvature q c (t^(k+1)) z) =
      pottsTrace q p t n z + c*q*z*mass p t n := by
    rw [pottsTrace,mass,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold curvature pottsG
    ring
  rw [contrast,mul_sub,aux,mul_left_comm z μ,base]
  ring

theorem contrast_boundary (hq : 0 < q) (hμ : 0 < μ)
    (h : ∀ k < n, 0 < pottsDen q (t^(k+1)) 0) :
    Tendsto (contrast (psi q c) p t μ n) (𝓝[>] 0) atTop := by
  have hc : ContinuousAt (fun z => ∑ k ∈ Finset.range n, p^k * psi q c (t^(k+1)) z) 0 := by
    have hd : HasDerivAt (fun z => ∑ k ∈ Finset.range n, p^k * psi q c (t^(k+1)) z)
        (∑ k ∈ Finset.range n, p^k * curvature q c (t^(k+1)) 0) 0 :=
      HasDerivAt.fun_sum fun k hk => (phi_second (h k (Finset.mem_range.mp hk))).const_mul _
    exact hd.continuousAt
  have hd : Tendsto (pottsDen q 1) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h0 : ContinuousAt (pottsDen q 1) 0 := by unfold pottsDen; fun_prop
      simpa [pottsDen] using h0.continuousWithinAt (s := Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa [pottsDen] using mul_pos hq (show 0 < z from hz)
  have hd' := (tendsto_nhdsWithin_iff.mp hd).1
  have low : Tendsto (psi q c 1) (𝓝[>] 0) atBot := by
    unfold psi
    simp only [one_mul]
    exact ((Real.tendsto_log_nhdsGT_zero.comp hd).atBot_add tendsto_const_nhds).atBot_add
      (tendsto_const_nhds.mul (hd'.sub tendsto_const_nhds))
  unfold contrast
  simpa only [contrast,sub_eq_add_neg,neg_mul] using
    (hc.continuousWithinAt (s := Ioi 0)).tendsto.add_atTop
      (low.const_mul_atBot_of_neg (neg_lt_zero.mpr hμ))

theorem contrast_shape (hq : 0 < q) (hμ : 0 < μ)
    (h : ∀ k < n, ∀ x ∈ Icc (0:ℝ) 1, 0 < pottsDen q (t^(k+1)) x)
    (hc : (ConcaveOn ℝ (Icc (0:ℝ) 1) (pottsTrace q p t n) ∧
      μ + c*q*(μ-mass p t n) < pottsTrace q p t n 1) ∨
      ConvexOn ℝ (Icc (0:ℝ) 1) (pottsTrace q p t n)) :
    ShapeCondition (contrast (phi q c) p t μ n)
      (contrast (psi q c) p t μ n) (contrast (curvature q c) p t μ n) := by
  have d (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : 0 < pottsDen q 1 x := by
    simpa [pottsDen] using mul_pos hq hx.1
  constructor
  · apply Continuous.continuousOn
    unfold contrast
    exact (continuous_finsetSum _ fun _ _ => continuous_const.mul
      (continuous_phi _ _ _)).sub (continuous_const.mul (continuous_phi _ _ _))
  · intro x hx
    exact contrast_deriv (fun k hk => phi_first hq (h k hk x ⟨hx.1.le,hx.2⟩))
      (phi_first hq (d x hx))
  · intro x hx
    exact contrast_deriv (fun k hk => phi_second (h k hk x ⟨hx.1.le,hx.2⟩))
      (phi_second (d x hx))
  · exact contrast_boundary hq hμ (fun k hk => h k hk 0 (left_mem_Icc.mpr zero_le_one))
  · let b := c*q*(μ-mass p t n)
    apply shape_crossing (K := fun z => pottsTrace q p t n z - μ - b*z)
      (fun x hx => (contrast_scale hx.1 hq).symm)
    have line : ConvexOn ℝ (Icc (0:ℝ) 1) (fun z => μ + b*z) ∧
        ConcaveOn ℝ (Icc (0:ℝ) 1) (fun z => μ + b*z) := by
      constructor <;> refine ⟨convex_Icc _ _, ?_⟩ <;>
        intro x _ y _ u v _ _ huv <;> simp only [smul_eq_mul] <;>
        nlinarith [congrArg (fun z => μ*z) huv]
    rcases hc with ⟨conc,h1⟩ | conv
    · left
      refine ⟨?_, by simp only [mul_one,b]; linarith⟩
      simpa only [Pi.sub_def,← sub_sub] using conc.sub line.1
    · right
      refine ⟨?_, by simp [pottsTrace,pottsG,hμ]⟩
      simpa only [Pi.sub_def,← sub_sub] using conv.sub line.2

theorem pottsDen_power (hq : 3 ≤ q) (ht : t < 1) (ht' : -1 < (q-1)*t)
    (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < pottsDen q (t^(k+1)) x := by
  have qp : 0 < q := by linarith
  have small : t^(k+1) < 1 ∧ -1 < (q-1)*t^(k+1) := by
    by_cases h : 0 ≤ t
    · exact ⟨pow_lt_one₀ h ht (by omega), by
        have := mul_nonneg (by linarith : 0 ≤ q-1) (pow_nonneg h (k+1)); linarith⟩
    have tn := lt_of_not_ge h
    have tl : -1 < t := by nlinarith
    have ub : |t^(k+1)| ≤ -t := by
      rw [abs_pow,abs_of_neg tn,pow_succ]
      exact mul_le_of_le_one_left (by linarith) (pow_le_one₀ (by linarith) (by linarith))
    obtain ⟨l,r⟩ := abs_le.mp ub
    exact ⟨by linarith,ht'.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by linarith))⟩
  unfold pottsDen
  by_cases h : 0 ≤ t^(k+1)
  · linarith [mul_nonneg (mul_nonneg qp.le h) hx.1, small.1]
  · linarith [mul_le_mul_of_nonpos_left hx.2 (mul_nonpos_of_nonneg_of_nonpos qp.le
      (le_of_not_ge h)),small.2]

variable {r : ℕ}

theorem hybrid_potts (hr : 0 < r) (P : Fin r → ℝ) :
    hybrid c (potts t P) = ∑ i, phi r c t (P i) := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  unfold hybrid
  apply Finset.sum_congr rfl
  intro i _
  have den : pottsDen r t (P i) = r * potts t P i := by
    unfold pottsDen potts
    field_simp
  rw [phi,den]
  field_simp

theorem phi_heavy (hr : 0 < r) (x : ℝ) :
    phi r c t ((1-x)/r+x) + (r-1 : ℝ)*phi r c t ((1-x)/r) =
      F r (t*x) + c*(r-1)/2*(t*x)^2 := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have d₁ : pottsDen r t ((1-x)/r+x) = 1 + (r-1:ℝ)*(t*x) := by
    unfold pottsDen; field_simp; ring
  have d₂ : pottsDen r t ((1-x)/r) = 1-t*x := by
    unfold pottsDen; field_simp; ring
  unfold phi F
  rw [d₁,d₂]
  field_simp
  ring

def hybridF (r : ℕ) (c x : ℝ) := F r x + c*(r-1)/2*x^2

theorem finite_contraction (hr : 3 ≤ r) (P : Fin r → ℝ) (hP : P ∈ stdSimplex ℝ (Fin r))
    (ht : t < 1) (hl : -1 < (r-1:ℝ)*t) (hp : 0 ≤ p) (hp' : p ≤ 1) (hμ : 0 < μ)
    (edge : 0 ≤ t → μ + c*r*(μ-mass p t (2*n)) < pottsTrace r p t (2*n) 1)
    (test : ∀ x ∈ Ico (0:ℝ) 1,
      ∑ k ∈ Finset.range (2*n), p^k * hybridF r c (t^(k+1)*x) ≤ μ * hybridF r c x) :
    ∑ k ∈ Finset.range (2*n), p^k * hybrid c (potts (t^(k+1)) P) ≤ μ * hybrid c P := by
  have rp : 0 < r := by omega
  have rq : (3:ℝ) ≤ r := by exact_mod_cast hr
  have s : ShapeCondition (contrast (phi r c) p t μ (2*n))
      (contrast (psi r c) p t μ (2*n)) (contrast (curvature r c) p t μ (2*n)) := by
    apply contrast_shape (by linarith) hμ (fun k _ => pottsDen_power rq ht hl k)
    by_cases pos : 0 ≤ t
    · exact Or.inl ⟨concave_pottsTrace (by linarith) pos ht hp _,edge pos⟩
    · right
      simpa only [neg_neg] using convex_pottsTrace rq (a := -t) (by linarith)
        (by linarith) hp hp' n
  have hs := shape_bound s rp hP (B := 0)
  have hx (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
      contrast (phi r c) p t μ (2*n) ((1-x)/r+x) +
        (r-1:ℝ)*contrast (phi r c) p t μ (2*n) ((1-x)/r) ≤ 0 := by
    have e (u : ℝ) := show phi r c u ((1-x)/r+x) + (r-1:ℝ)*phi r c u ((1-x)/r) =
        hybridF r c (u*x) from phi_heavy rp x
    have e₁ := e 1
    rw [one_mul] at e₁
    have h := test x hx
    rw [← e₁] at h
    simp_rw [← e,mul_add,Finset.sum_add_distrib] at h
    unfold contrast
    rw [mul_sub,Finset.mul_sum]
    simp_rw [mul_left_comm (r-1:ℝ) (p^_)]
    linarith
  specialize hs hx
  have one : potts 1 P = P := by ext; simp [potts]
  have un := hybrid_potts (c := c) (t := 1) rp P
  rw [one] at un
  simp_rw [hybrid_potts rp,un,Finset.mul_sum]
  unfold contrast at hs
  rw [Finset.sum_sub_distrib,Finset.sum_comm] at hs
  exact sub_nonpos.mp hs

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

open Lean InfoTheory.PaperProofs.SbmAssortativeSubksCrossing in
run_cmd do
  for ax in ← Lean.collectAxioms ``finite_contraction do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
