module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Lattice
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Finset Real Filter Topology

/-! Strict separation of the lattice limits by rational interpolation. If the
even and odd sums agreed, they would agree on every translate of the kernel.
Finite linear combinations of translates can suppress every point except
zero in the limit, contradicting that equality. -/

def knot (δ : ℝ) (i : ℤ) := exp (i * δ)

def zeroFactor (δ : ℝ) (i k : ℤ) : ℝ :=
  if i = 0 then 1 else (if 0 < i then -1 else 1) *
    ((knot δ k - knot δ i) / (knot δ k + knot δ i))

def cutKernel (δ : ℝ) (S : Finset ℤ) (j k : ℤ) :=
  kernelG (((k:ℝ) - j)*δ) * ∏ i ∈ S, zeroFactor δ i k

def layerSum (δ : ℝ) (S : Finset ℤ) (j b : ℤ) :=
  ∑' k : ℤ, cutKernel δ S j (b + 2*k)

theorem knot_pos (δ : ℝ) (i : ℤ) : 0 < knot δ i := exp_pos _

theorem zeroFactor_bound (δ : ℝ) (i k : ℤ) : |zeroFactor δ i k| ≤ 1 := by
  have hi := knot_pos δ i
  have hk := knot_pos δ k
  unfold zeroFactor
  split
  · simp
  rw [abs_mul, show |(if 0 < i then (-1:ℝ) else 1)| = 1 by split <;> simp, one_mul,
    abs_div, abs_of_pos (add_pos hk hi), div_le_iff₀ (by positivity), one_mul, abs_le]
  constructor <;> linarith

theorem product_bound (δ : ℝ) (S : Finset ℤ) (k : ℤ) :
    |∏ i ∈ S, zeroFactor δ i k| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun i _ => abs_nonneg (zeroFactor δ i k))
    (fun i _ => zeroFactor_bound δ i k)

theorem layer_summable {δ : ℝ} (hδ : 0 < δ) (S : Finset ℤ) (j b : ℤ) :
    Summable (fun k : ℤ => cutKernel δ S j (b + 2*k)) := by
  refine (kernelG_summable hδ.ne' (((b:ℝ) - j)*δ)).of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs, cutKernel, abs_mul, abs_of_nonneg (kernelG_nonneg _)]
  push_cast
  rw [show (b+2*(k:ℝ)-j)*δ = (b-j)*δ + 2*k*δ by ring]
  exact mul_le_of_le_one_right (kernelG_nonneg _) (product_bound _ _ _)

theorem kernel_shift (δ : ℝ) (k j : ℤ) :
    kernelG (((k:ℝ)-j)*δ) = exp (k*δ/2)*exp (j*δ/2)/(knot δ k+knot δ j) := by
  rw [kernelG, knot, knot, sub_mul, sub_div, exp_sub, exp_sub,
    show exp (j*δ) = exp (j*δ/2)*exp (j*δ/2) by rw [← exp_add, add_halves]]
  field_simp
  ring

theorem cut_recurrence {δ : ℝ} (hδ : 0 < δ) {S : Finset ℤ} {i j : ℤ}
    (hi : i ∉ S) (hne : j ≠ i) (hz : i ≠ 0) :
    ∃ c d : ℝ, ∀ k : ℤ, cutKernel δ (insert i S) j k =
      c * cutKernel δ S j k + d * cutKernel δ S i k := by
  let s : ℝ := if 0 < i then -1 else 1
  refine ⟨s*(knot δ j + knot δ i)/(knot δ j - knot δ i),
    -s*2*exp (j*δ/2)*exp (i*δ/2)/(knot δ j - knot δ i), fun k => ?_⟩
  have hx : knot δ j - knot δ i ≠ 0 := by
    rw [sub_ne_zero, knot, knot, Ne, exp_injective.eq_iff, mul_left_inj' hδ.ne', Int.cast_inj]
    exact hne
  simp only [cutKernel, prod_insert hi, kernel_shift]
  rw [zeroFactor, ite_eq_right hz]
  have he : exp (i*δ/2)*exp (i*δ/2) = knot δ i := by rw [← exp_add, add_halves]; rfl
  have hp := knot_pos δ i
  have hq := knot_pos δ j
  have hr := knot_pos δ k
  change _ * (s * _ * _) = _
  field_simp
  rw [mul_comm (i:ℝ) δ] at he
  linear_combination 2*s*(∏ i ∈ S, zeroFactor δ i k)*(knot δ k+knot δ j)*he

theorem cuts_equal {δ : ℝ} (hδ : 0 < δ) (he : lattice δ 0 = lattice δ δ)
    (S : Finset ℤ) (j : ℤ) (hj : j ∉ S) : layerSum δ S j 0 = layerSum δ S j 1 := by
  induction S using Finset.induction_on generalizing j with
  | empty =>
    have hb (b : ℤ) (r : ℤ) (a : ℝ) (ha : ((b:ℝ)-j)*δ = a+2*r*δ) :
        (√(π/2))⁻¹ * layerSum δ ∅ j b = lattice δ a := by
      unfold layerSum lattice
      congr 1
      rw [← (Equiv.addRight r).tsum_eq (fun k : ℤ => kernelG (a + 2*k*δ))]
      apply tsum_congr
      intro k
      simp only [cutKernel, prod_empty, mul_one, Equiv.coe_addRight]
      congr 1
      push_cast
      linarith
    apply mul_left_cancel₀ (show (√(π/2))⁻¹ ≠ 0 by positivity)
    rcases show -j = 2*((-j)/2) ∨ -j = 1 + 2*((-j)/2) by omega with h | h
    · have hj : -(j:ℝ) = 2*↑((-j)/2) := by exact_mod_cast h
      rw [hb 0 ((-j)/2) 0, hb 1 ((-j)/2) δ, he] <;> push_cast <;>
        linear_combination δ * hj
    · have hj : -(j:ℝ) = 1+2*↑((-j)/2) := by exact_mod_cast h
      rw [hb 0 ((-j)/2) δ, hb 1 ((-j)/2+1) 0, he] <;> push_cast <;>
        linear_combination δ * hj
  | @insert i S hi ih =>
    simp only [mem_insert, not_or] at hj
    by_cases hz : i = 0
    · subst i
      simpa [layerSum, cutKernel, prod_insert hi, show ∀ k, zeroFactor δ 0 k = 1 by
        intro k; simp [zeroFactor]] using ih j hj.2
    obtain ⟨c,d,h⟩ := cut_recurrence hδ hi hj.1 hz
    have hb (b : ℤ) : layerSum δ (insert i S) j b =
        c * layerSum δ S j b + d * layerSum δ S i b := by
      unfold layerSum
      simp_rw [h]
      rw [Summable.tsum_add ((layer_summable hδ S j b).mul_left c)
        ((layer_summable hδ S i b).mul_left d), tsum_mul_left, tsum_mul_left]
    rw [hb, hb, ih j hj.2, ih i hi]

theorem sum_decay {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℤ => exp (-|k*δ|)) := by
  have hk := summable_geometric_of_lt_one (exp_pos (-δ)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  rw [summable_int_iff_summable_nat_and_neg]
  simpa [abs_mul, abs_of_pos hδ, ← exp_nat_mul] using And.intro hk hk

theorem kept_origin {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun S : Finset ℤ => ∏ i ∈ S, zeroFactor δ i 0) atTop (𝓝 c) := by
  let f (i : ℤ) := zeroFactor δ i 0 - 1
  have ha i : 1 + f i = zeroFactor δ i 0 := by unfold f; ring
  have hn (i : ℤ) : 1 + f i ≠ 0 := by
    rw [ha, zeroFactor]
    split
    · exact one_ne_zero
    next hi =>
      have hk : knot δ 0 ≠ knot δ i := by
        rw [knot, knot, Ne, exp_injective.eq_iff, mul_left_inj' hδ.ne', Int.cast_inj]
        exact Ne.symm hi
      exact mul_ne_zero (by split <;> norm_num)
        (div_ne_zero (sub_ne_zero.mpr hk) (add_pos (knot_pos _ _) (knot_pos _ _)).ne')
  have hu : Summable (fun i => ‖f i‖) := by
    apply ((sum_decay hδ).mul_left 2).of_nonneg_of_le (fun i => norm_nonneg _)
    intro i
    rw [Real.norm_eq_abs]
    have hh : knot δ 0 = 1 := by simp [knot]
    have hp := knot_pos δ i
    unfold f
    rw [zeroFactor, hh]
    rcases lt_trichotomy i 0 with h|h|h
    · rw [ite_eq_right h.ne, ite_eq_right (not_lt.mpr h.le), one_mul,
        abs_of_nonpos (show (i:ℝ)*δ ≤ 0 by exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h.le) hδ.le), neg_neg]
      change |(1-knot δ i)/(1+knot δ i)-1| ≤ 2*knot δ i
      rw [abs_le]
      constructor <;> field_simp <;> nlinarith
    · rw [ite_eq_left h, sub_self, abs_zero]; positivity
    · rw [ite_eq_right h.ne', ite_eq_left h, abs_of_pos (show 0 < (i:ℝ)*δ by positivity), exp_neg]
      change |(-1)*((1-knot δ i)/(1+knot δ i))-1| ≤ 2*(knot δ i)⁻¹
      rw [abs_le]
      constructor <;> field_simp <;> nlinarith
  have ht := tprod_one_add_ne_zero_of_summable hn hu
  have hm := (multipliable_one_add_of_summable hu).hasProd
  simp_rw [ha] at hm ht
  exact ⟨_, ht, hm⟩

theorem strict_difference {δ : ℝ} (hδ : 0 < δ) : lattice δ 0 ≠ lattice δ δ := by
  intro he
  obtain ⟨c, hc, ht⟩ := kept_origin hδ
  have hp (b : ℤ) : Tendsto (fun S : Finset ℤ => layerSum δ (S.erase 0) 0 b) atTop
      (𝓝 (∑' k : ℤ, if b + 2*k = 0 then kernelG 0*c else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (kernelG_summable hδ.ne' (b*δ)) ?_ ?_
    · intro k
      by_cases hk : b+2*k = 0
      · simp only [cutKernel, hk, ite_true, Int.cast_zero, sub_self, zero_mul]
        refine (ht.const_mul _).congr fun S => ?_
        rw [prod_erase S (f := fun i => zeroFactor δ i 0) (show zeroFactor δ 0 0 = 1 by simp [zeroFactor])]
      rw [ite_eq_right hk]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ({b+2*k} : Finset ℤ)] with S hS
      have hi : b+2*k ∈ S.erase 0 := mem_erase.mpr ⟨hk,hS (mem_singleton_self _)⟩
      rw [cutKernel, prod_eq_zero hi (by simp [zeroFactor, hk]), mul_zero]
    · exact Eventually.of_forall fun S k => by
        simp only [cutKernel, Int.cast_zero, sub_zero, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (kernelG_nonneg _)]
        push_cast
        rw [add_mul]
        exact mul_le_of_le_one_right (kernelG_nonneg _) (product_bound _ _ _)
  have h₀ := hp 0
  have h₁ := hp 1
  have hz : ∀ k : ℤ, 1 + 2*k ≠ 0 := by intro k; omega
  simp only [zero_add, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, tsum_ite_eq] at h₀
  simp only [hz, ite_false, tsum_zero] at h₁
  have hv := tendsto_nhds_unique (h₀.congr fun (S : Finset ℤ) => cuts_equal hδ he (S.erase 0) 0
    (notMem_erase _ _)) h₁
  exact mul_ne_zero (show kernelG 0 ≠ 0 by unfold kernelG; positivity) hc hv

theorem uniform_bound {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (b : ℝ) (k : ℤ) :
    ‖kernelG (b*x+2*k*x)‖ ≤ exp (|b*δ|/2)*exp (-|k*δ|) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (kernelG_nonneg _), ← exp_add]
  apply (kernelG_upper _).trans
  rw [exp_le_exp, ← add_mul, abs_mul, abs_of_pos (hδ.trans_le hx)]
  have h := mul_le_mul_of_nonneg_left hx (abs_nonneg (b+2*(k:ℝ)))
  rw [← abs_of_pos hδ, ← abs_mul] at h
  have he := abs_sub_le ((b+2*(k:ℝ))*δ) 0 (b*δ)
  rw [sub_zero, zero_sub, abs_neg, show (b+2*(k:ℝ))*δ-b*δ = 2*(k*δ) by ring, abs_mul (2:ℝ),
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  linarith

theorem lattice_continuous {δ : ℝ} (hδ : 0 < δ) (b : ℝ) :
    ContinuousOn (fun x => lattice x (b*x)) (Set.Ici δ) := by
  unfold lattice
  refine continuousOn_const.mul (continuousOn_tsum ?_
    ((sum_decay hδ).mul_left (exp (|b*δ|/2))) (fun k x hx => uniform_bound hδ hx _ _))
  intro i
  unfold kernelG
  exact (Continuous.div (by fun_prop) (by fun_prop) (by intro; positivity)).continuousOn

theorem lattice_vanish :
    Tendsto (fun x : ℝ => lattice x x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => ∑' k : ℤ, kernelG (1*x+2*k*x)) atTop
      (𝓝 (∑' _k : ℤ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((sum_decay zero_lt_one).mul_left (exp (|(1:ℝ)*1|/2))) ?_ ?_
    · intro k
      have he : (1:ℝ)+2*k ≠ 0 := by exact_mod_cast (show (1:ℤ)+2*k ≠ 0 by omega)
      have hm : Tendsto (fun x : ℝ => -|1*x+2*k*x|/2) atTop atBot := by
        refine ((tendsto_const_mul_atBot_of_neg (show -|1+2*(k:ℝ)|/2 < 0 by
          have := abs_pos.mpr he; linarith)).mpr tendsto_id).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        rw [id, ← add_mul, abs_mul, abs_of_pos hx]
        ring
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp hm) (fun _ => kernelG_nonneg _) (fun _ => kernelG_upper _)
    · filter_upwards [eventually_ge_atTop 1] with x hx k
      exact uniform_bound zero_lt_one hx 1 k
  simpa [lattice] using ht.const_mul (√(π/2))⁻¹

theorem lattice_strict {δ : ℝ} (hδ : 0 < δ) : lattice δ δ < lattice δ 0 := by
  have hpos : 0 < (√(π/2))⁻¹ * kernelG 0 := by unfold kernelG; positivity
  obtain ⟨x,hx,hh⟩ := ((eventually_ge_atTop δ).and (lattice_vanish.eventually
    (gt_mem_nhds hpos))).exists
  have hu : lattice x x < lattice x 0 := by
    refine hh.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa using (kernelG_summable (hδ.trans_le hx).ne' 0).le_tsum 0
      (fun _ _ => kernelG_nonneg _)
  by_contra! hc
  have ht : ContinuousOn (fun t => lattice t 0 - lattice t t) (Set.Icc δ x) := by
    simpa only [zero_mul, one_mul] using!
      ((lattice_continuous hδ 0).sub (lattice_continuous hδ 1)).mono Set.Icc_subset_Ici_self
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hx ht
    (show (0:ℝ) ∈ Set.Icc (lattice δ 0 - lattice δ δ) (lattice x 0 - lattice x x)
      from ⟨sub_nonpos.mpr hc, sub_nonneg.mpr hu.le⟩)
  exact strict_difference (hδ.trans_le hy.1) (sub_eq_zero.mp he)

def latticeConstant (h σ shift : ℝ) :=
  h / (√(2*π)*σ) * ∑' k : ℤ, kernelG ((k + shift) * h)

theorem lattice_as_constant {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    latticeConstant (2*δ) δ s = lattice δ (s*(2*δ)) := by
  unfold latticeConstant lattice
  congr 1
  · have hs : √(2*π) = 2 * √(π/2) := by
      rw [show 2*π = 2^2*(π/2) by ring, sqrt_mul (by positivity), sqrt_sq (by positivity)]
    rw [hs]
    field_simp
  · apply tsum_congr
    intro k
    ring_nf

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J]
variable {A : Op J} {a : J → ℂ}

omit [DecidableEq J] in
theorem two_values {δ : ℝ} {q L : J → ℝ} (hδ : 0 < δ)
    (he : ∀ g : ℝ → ℝ, ∑ j, q j * g (L j) = (g δ + g (-δ))/2) :
    (∃ i j, i ≠ j ∧ L i = δ ∧ L j = -δ) ∧
    (∑ i, q i * L i) = 0 ∧ (∑ i, q i * (L i)^2) = δ^2 := by
  have hi : ∃ i, L i = δ := by
    by_contra! h
    have hh := he (fun x => if x = δ then 1 else 0)
    simp [h, show -δ ≠ δ by linarith] at hh
  have hj : ∃ j, L j = -δ := by
    by_contra! h
    have hh := he (fun x => if x = -δ then 1 else 0)
    simp [h, show δ ≠ -δ by linarith] at hh
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,hj⟩ := hj
  refine ⟨⟨i,j,?_,hi,hj⟩,?_,?_⟩
  · intro h
    subst i
    linarith
  · simpa using he (fun x => x)
  · exact (he (fun x => x^2)).trans (by ring)

/-- The two qubit eigenvalues are the two active spectral values in
the formula below. The same conclusion holds for every dimension. -/
theorem reflection_lattice (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hle : A ≤ 1)
    (hnc : ¬Commute (ket a) A) :
    let B := sandwich (reflection a) A
    let ρ := pair A B
    let D := spectral (relative_pd hA (reflection_pd ha hA)).posSemidef
    let W := weights (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a))
    let L := log ∘ D.s
    let q := tilted W L (1/2)
    let σ := √(∑ i, q i * (L i)^2)
    let f := rescaled (exponentInf (harmonic a ρ)) (harmonic a ρ)
    (∑ i, q i * L i) = 0 ∧ 0 < σ ∧
    ∃ i j, i ≠ j ∧
      let h := |log (D.s i / D.s j)|
      Tendsto (fun m => f (2*m)) atTop (𝓝 (latticeConstant h σ 0)) ∧
      Tendsto (fun m => f (2*m+1)) atTop (𝓝 (latticeConstant h σ (1/2))) ∧
      latticeConstant h σ (1/2) < latticeConstant h σ 0 := by
  let D := spectral (relative_pd hA (reflection_pd ha hA)).posSemidef
  have hs : ∀ i, 0 < D.s i := (relative_pd hA (reflection_pd ha hA)).eigenvalues_pos
  obtain ⟨δ,hδ,hq,hw⟩ := reflection_walk ha hA hle hnc
  obtain ⟨⟨i,j,hne,hi,hj⟩,h₀,h₂⟩ := two_values hδ hq
  have hd : |log (D.s i / D.s j)| = 2*δ := by
    change log (D.s i) = δ at hi
    change log (D.s j) = -δ at hj
    rw [log_div (hs i).ne' (hs j).ne', hi, hj, sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  refine ⟨h₀,?_,i,j,hne,?_⟩
  · rw [h₂, sqrt_sq hδ.le]
    exact hδ
  dsimp only
  rw [h₂, sqrt_sq hδ.le, hd, lattice_as_constant hδ, lattice_as_constant hδ,
    zero_mul, show 1/2*(2*δ) = δ by ring]
  refine ⟨?_,?_,lattice_strict hδ⟩
  · simp only [rescaled,hw]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using walk_even hδ.ne'
  · simp only [rescaled,hw]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      using walk_odd hδ.ne'

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
