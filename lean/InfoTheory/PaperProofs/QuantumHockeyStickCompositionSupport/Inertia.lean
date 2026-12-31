module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.RankLimit
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Positive inertia via definite compressions, including singular congruences and rectangular witnesses. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Testing
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B V : Op ι}

def dimensions (A : Op ι) : Set ℕ :=
  {n | ∃ (α : Type) (_ : Fintype α) (W : Matrix ι α ℂ),
    (Wᴴ*A*W).PosDef ∧ Fintype.card α = n}

def count (A : Op ι) : ℝ := (sSup (dimensions A) : ℕ)

omit [DecidableEq ι] in
theorem compressed_rank {α : Type} [Fintype α] {W : Matrix ι α ℂ}
    (h : (Wᴴ*A*W).PosDef) : Fintype.card α ≤ A.rank := by
  classical
  rw [← rank_of_isUnit _ h.isUnit]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

omit [DecidableEq ι] in
theorem dim_bounded (A : Op ι) : BddAbove (dimensions A) := by
  refine ⟨A.rank,?_⟩
  rintro n ⟨α,t,W,h,rfl⟩
  exact compressed_rank h

omit [DecidableEq ι] in
theorem count_le (h : dimensions A ⊆ dimensions B) : count A ≤ count B :=
  Nat.cast_le.mpr (csSup_le_csSup' (dim_bounded B) h)

omit [DecidableEq ι] in
theorem count_congr_le (V A : Op ι) : count (Vᴴ*A*V) ≤ count A := by
  apply count_le
  rintro n ⟨α,t,W,h,rfl⟩
  exact ⟨α,t,V*W,by simpa only [conjTranspose_mul,Matrix.mul_assoc] using h,rfl⟩

theorem count_congr (V Z A : Op ι) (hz : V*Z=1) : count (Vᴴ*A*V)=count A := by
  apply le_antisymm (count_congr_le V A)
  have hh := count_congr_le Z (Vᴴ*A*V)
  rwa [← Matrix.mul_assoc _ _ V,← Matrix.mul_assoc Zᴴ Vᴴ A,← conjTranspose_mul,hz,
    conjTranspose_one,one_mul,Matrix.mul_assoc,hz,mul_one] at hh

omit [DecidableEq ι] in
theorem count_mono (h : (B-A).PosSemidef) : count A ≤ count B := by
  apply count_le
  rintro n ⟨α,t,W,hv,rfl⟩
  refine ⟨α,t,W,?_,rfl⟩
  have hh := hv.add_posSemidef (h.conjTranspose_mul_mul_same W)
  rwa [Matrix.mul_sub,Matrix.sub_mul,add_sub_cancel] at hh

theorem count_switch_le (V : Op ι) : count (Vᴴ*V-1) ≤ count (V*Vᴴ-1) := by
  apply le_trans _ (count_congr_le V _)
  apply count_mono
  have h := posSemidef_conjTranspose_mul_self (Vᴴ*V-1)
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_one] at h
  simpa only [sub_mul,mul_sub,one_mul,mul_one,Matrix.mul_assoc] using h

theorem count_switch (V : Op ι) : count (Vᴴ*V-1)=count (V*Vᴴ-1) := by
  exact le_antisymm (count_switch_le V) (by simpa using count_switch_le Vᴴ)

theorem count_diagonal (d : ι → ℝ) :
    count (lawDiag d) = ∑ i, if 0 < d i then (1 : ℝ) else 0 := by
  classical
  let α := {i // 0 < d i}
  have he : count (lawDiag d) = (Fintype.card α : ℝ) := by
    unfold count
    congr 1
    apply le_antisymm
    · apply csSup_le'
      rintro n ⟨β,t,W,h,rfl⟩
      let p := fun i => max (d i) 0
      have hp : (lawDiag p-lawDiag d).PosSemidef := by
        rw [lawDiag,lawDiag,diagonal_sub]
        apply PosSemidef.diagonal
        intro i
        change (0 : ℂ) ≤ (p i : ℂ)-d i
        exact sub_nonneg.mpr (by exact_mod_cast le_max_left (d i) 0)
      have hb := h.add_posSemidef (hp.conjTranspose_mul_mul_same W)
      rw [Matrix.mul_sub,Matrix.sub_mul,add_sub_cancel] at hb
      apply le_trans (compressed_rank hb)
      rw [lawDiag,rank_diagonal]
      have hh : (fun i => (p i : ℂ) ≠ 0) = (fun i => 0 < d i) := by
        funext i
        by_cases hi : 0 < d i
        · simp [p,max_eq_left hi.le,hi.ne',hi]
        simp [p,max_eq_right (le_of_not_gt hi),hi]
      exact le_of_eq (Fintype.card_congr (Equiv.subtypeEquivRight fun i => Iff.of_eq (congrFun hh i)))
    apply le_csSup (dim_bounded _)
    let W : Matrix ι α ℂ := of fun i j => if i=j.val then 1 else 0
    have hw : Wᴴ*lawDiag d*W = diagonal (fun i : α => (d i.val : ℂ)) := by
      ext i j
      simp only [Matrix.mul_apply,lawDiag,conjTranspose_apply,W,of_apply]
      simp [diagonal_apply,eq_comm]
      split_ifs with h1 h2 h3
      · rw [h2]
      · exact False.elim (h2 (Subtype.ext h1))
      · exact False.elim (h1 (congrArg Subtype.val h3))
      rfl
    refine ⟨α,inferInstance,W,?_,rfl⟩
    rw [hw,posDef_diagonal_iff]
    intro i
    exact_mod_cast i.property
  rw [he]
  simp [α,Fintype.card_subtype]

structure Eig (A U : Op ι) (d : ι → ℝ) : Prop where
  uv : U*Uᴴ=1
  vu : Uᴴ*U=1
  rep : A=U*lawDiag d*Uᴴ

theorem eig (h : A.IsHermitian) : Eig A h.eigenvectorUnitary h.eigenvalues :=
  ⟨h.eigenvectorUnitary.2.2,h.eigenvectorUnitary.2.1,h.spectral_theorem⟩

variable {d : ι → ℝ}

theorem Eig.count_eq (h : Eig A V d) :
    count A = ∑ i, if 0 < d i then (1 : ℝ) else 0 := by
  rw [← count_diagonal,h.rep]
  simpa only [conjTranspose_conjTranspose] using count_congr Vᴴ V (lawDiag d) h.vu

theorem Eig.affine (h : Eig A V d) (a b : ℝ) :
    Eig ((a : ℂ) • A-(b : ℂ) • (1 : Op ι)) V (fun i => a*d i-b) := by
  refine ⟨h.uv,h.vu,?_⟩
  have he : lawDiag (fun i => a*d i-b)=(a : ℂ) • lawDiag d-(b : ℂ) • (1 : Op ι) := by
    ext i j
    by_cases hi : i=j <;> simp [lawDiag,hi]
  rw [he,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,
    smul_mul_assoc,h.uv,h.rep]

theorem Eig.shift (h : Eig A V d) (r : ℝ) :
    count (A-(r : ℂ) • (1 : Op ι)) = ∑ i, if r < d i then (1 : ℝ) else 0 := by
  simpa only [Complex.ofReal_one,one_smul,one_mul,sub_pos] using (h.affine 1 r).count_eq

theorem Eig.scale (h : Eig A V d) (t : ℝ) :
    count ((t : ℂ) • A-1) = ∑ i, if 1 < t*d i then (1 : ℝ) else 0 := by
  simpa only [Complex.ofReal_one,one_smul,sub_pos] using (h.affine t 1).count_eq

end Testing

open Lean in
run_cmd do
  for n in #[``Testing.count_mono, ``Testing.count_switch, ``Testing.Eig.count_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact scalar Mellin integrals on the positive half-line including both zero endpoints. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open MeasureTheory Set Filter Topology
namespace Testing
variable {s x y : ℝ}

abbrev ray := volume.restrict (Ioi (0 : ℝ))

theorem ae_ray : ∀ᵐ t ∂ray, 0 < t := ae_restrict_mem measurableSet_Ioi

def density (s t : ℝ) := s*(1-s)*t^(s-2)

theorem density_pos (hs : 0 < s) (hu : s < 1) {t : ℝ} (ht : 0 < t) :
    0 < density s t := by
  have h := sub_pos.mpr hu
  unfold density
  positivity

theorem weighted_tail (hs : 0 < s) (hu : s < 1) (hx : 0 ≤ x) :
    Integrable (fun t => density s t * (if 1 < t*x then (1 : ℝ) else 0)) ray ∧
    (∫ t, density s t * (if 1 < t*x then (1 : ℝ) else 0) ∂ray) = s*x^(1-s) := by
  rcases hx.eq_or_lt with hx|hx
  · norm_num [← hx,Real.zero_rpow (sub_pos.mpr hu).ne']
  have hx' : 0 < 1/x := by positivity
  have he : (fun t => density s t * (if 1 < t*x then (1 : ℝ) else 0)) =
      (Ioi (1/x)).indicator (density s) := by
    funext t
    simp only [indicator,Set.mem_Ioi,div_lt_iff₀ hx,mul_ite,mul_one,mul_zero]
  have h1 : IntegrableOn (density s) (Ioi (1/x)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : s-2 < -1) hx').const_mul _
  rw [he,integrable_indicator_iff measurableSet_Ioi,integral_indicator measurableSet_Ioi,
    IntegrableOn,ray,Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr
      (Ioi_subset_Ioi hx'.le)]
  refine ⟨h1,?_⟩
  unfold density
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : s-2 < -1) hx',
    show s-2+1= -(1-s) by ring,one_div,Real.inv_rpow hx.le,Real.rpow_neg hx.le,inv_inv]
  have h := sub_pos.mpr hu
  field_simp

theorem weighted_min (hs : 0 < s) (hu : s < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Integrable (fun t => density s t * min x (t*y)) ray ∧
    (∫ t, density s t * min x (t*y) ∂ray) = x^s*y^(1-s) := by
  have hq := sub_pos.mpr hu
  rcases hy.eq_or_lt with hy|hy
  · simp [← hy,min_eq_right hx,Real.zero_rpow hq.ne']
  rcases hx.eq_or_lt with hx|hx
  · have he : (fun t => density s t*min x (t*y)) =ᵐ[ray] fun _ => (0 : ℝ) := by
      filter_upwards [ae_ray] with t ht
      rw [← hx,min_eq_left (mul_pos ht hy).le,mul_zero]
    rw [integral_congr_ae he,integrable_congr he]
    simp [← hx,Real.zero_rpow hs.ne']
  let u := x/y
  have h0 : 0 < u := div_pos hx hy
  let f := fun t => density s t*min x (t*y)
  let f₁ := fun t : ℝ => (s*(1-s)*y)*t^(s-1)
  let f₂ := fun t : ℝ => (s*(1-s)*x)*t^(s-2)
  have hl : EqOn f f₁ (Ioc 0 u) := by
    intro t ht
    have ht' : t*y ≤ x := (le_div_iff₀ hy).mp ht.2
    unfold f density f₁
    rw [min_eq_right ht',show s-1=s-2+1 by ring,Real.rpow_add ht.1,Real.rpow_one]
    ring
  have hr : EqOn f f₂ (Ioi u) := by
    intro t ht
    have ht' : x < t*y := (div_lt_iff₀ hy).mp ht
    unfold f density f₂
    rw [min_eq_left ht'.le];ring
  have hi : IntegrableOn f₁ (Ioc 0 u) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u) (by linarith : -1 < s-1)
    have h' := h.def'
    rw [uIoc_of_le h0.le] at h'
    exact h'.const_mul _
  have hj : IntegrableOn f₂ (Ioi u) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : s-2 < -1) h0).const_mul _
  have hi' := hi.congr_fun hl.symm measurableSet_Ioc
  have hj' := hj.congr_fun hr.symm measurableSet_Ioi
  have hd : Disjoint (Ioc 0 u) (Ioi u) := disjoint_left.mpr fun _ ht ht' => ht'.not_ge ht.2
  change IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) = _
  rw [← Ioc_union_Ioi_eq_Ioi h0.le,integrableOn_union,setIntegral_union hd measurableSet_Ioi hi' hj',
    setIntegral_congr_fun measurableSet_Ioc hl,setIntegral_congr_fun measurableSet_Ioi hr]
  refine ⟨⟨hi',hj'⟩,?_⟩
  unfold f₁ f₂
  rw [integral_const_mul,integral_const_mul,← intervalIntegral.integral_of_le h0.le,
    integral_rpow (Or.inl (by linarith : -1 < s-1)),integral_Ioi_rpow_of_lt
      (by linarith : s-2 < -1) h0,show s-1+1=s by ring,Real.zero_rpow hs.ne',
    show s-2+1=s-1 by ring,Real.rpow_sub h0,Real.rpow_one,Real.rpow_sub hy,
    Real.rpow_one]
  unfold u
  rw [Real.div_rpow hx.le hy.le]
  have hh := Real.rpow_pos_of_pos hy s
  have hh' : s-1 ≠ 0 := sub_ne_zero.mpr hu.ne
  field_simp
  ring

theorem floor_kernel (hs : 0 < s) (hu : s < 1) :
    Integrable (fun t => density s t * min 1 (t*1)) ray ∧
    (∫ t, density s t * min 1 (t*1) ∂ray) = 1 := by
  simpa using weighted_min hs hu zero_le_one zero_le_one
end Testing

open Lean in
run_cmd do
  for n in #[``Testing.weighted_tail, ``Testing.weighted_min] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Layer integrals, Bayes errors, integrability and the lower Audenaert inequality. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open MeasureTheory Set Filter Topology Helstrom
namespace Testing
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B V : Op ι} {d : ι → ℝ} {s t : ℝ}

def layer (A : Op ι) (r : ℝ) := count (A-(r : ℂ) • (1 : Op ι))

def posTrace (A : Op ι) := ∫ r, layer A r ∂ray

def minimum (A B : Op ι) := A.trace.re-posTrace (A-B)

def HT (A B : Op ι) (s : ℝ) := ∫ t, density s t * minimum A ((t : ℂ) • B) ∂ray

theorem single_layer (x : ℝ) :
    Integrable (fun r => if r < x then (1 : ℝ) else 0) ray ∧
      (∫ r, if r < x then (1 : ℝ) else 0 ∂ray) = max x 0 := by
  have he : (fun r => if r < x then (1 : ℝ) else 0) =
      (Iio x).indicator (fun _ => (1 : ℝ)) := by ext;simp [indicator]
  rw [he,integrable_indicator_iff measurableSet_Iio,integral_indicator measurableSet_Iio,
    IntegrableOn,ray,Measure.restrict_restrict measurableSet_Iio,Set.inter_comm,Ioi_inter_Iio]
  constructor
  · exact (integrableOn_const (by rw [Real.volume_Ioo];finiteness))
  rw [integral_const,measureReal_restrict_apply_univ,Real.volume_real_Ioo,sub_zero,smul_eq_mul,mul_one]

theorem layer_integrable (h : A.IsHermitian) : Integrable (layer A) ray := by
  unfold layer
  simp only [(eig h).shift]
  exact integrable_finsetSum _ fun i _ => (single_layer _).1

theorem Eig.trace_layer (h : Eig A V d) : posTrace A=∑ i, max (d i) 0 := by
  simp only [posTrace,layer,h.shift]
  rw [integral_finsetSum _ (fun _ _ => (single_layer _).1)]
  exact sum_congr rfl fun i _ => (single_layer _).2

theorem Eig.optimal (h : Eig A V d) : Optimum A (posTrace A) := by
  have ho := Slope.diagonal_score d (fun _ => 0) 0
  simp only [Complex.ofReal_zero,zero_smul,sub_zero,zero_mul] at ho
  rw [h.trace_layer,h.rep]
  constructor
  · intro T ht
    have h0 := ho.1 _ (Slope.conjugate_effect h.vu ht)
    rw [trace_mul_comm T, lift_score]
    rw [trace_mul_comm]
    exact h0
  obtain ⟨T,ht,he⟩ := ho.2
  have h1 := Slope.conjugate_effect (U := Vᴴ) (by rw [conjTranspose_conjTranspose,h.uv]) ht
  rw [conjTranspose_conjTranspose] at h1
  refine ⟨_,h1,?_⟩
  rw [lift_score,← Matrix.mul_assoc Vᴴ,← Matrix.mul_assoc Vᴴ,h.vu,one_mul,Matrix.mul_assoc _ Vᴴ V,h.vu,mul_one,he]

theorem error (ha : A.PosSemidef) (hb : B.PosSemidef) : Error A B (minimum A B) := by
  refine ⟨ha,hb,?_⟩
  rw [minimum,sub_sub_cancel]
  exact (eig (ha.isHermitian.sub hb.isHermitian)).optimal

theorem posTrace_psd (ha : A.PosSemidef) : posTrace A=A.trace.re :=
  (eig ha.isHermitian).optimal.unique (psd_optimum ha)

theorem minimum_symm (ha : A.PosSemidef) (hb : B.PosSemidef) : minimum A B=minimum B A :=
  (error ha hb).flip.unique (error hb ha)

theorem cost_scaled (A B T : Op ι) (t : ℝ) :
    Cost A ((t : ℂ) • B) T=A.trace.re-(T*A).trace.re+t*(T*B).trace.re := by
  simp [Cost,mul_sub,trace_sub,trace_smul];ring

theorem min_scale_lower (ha : A.PosSemidef) (hb : B.PosSemidef) (ht : 0 ≤ t) :
    min 1 (t*1)*minimum A B ≤ minimum A ((t : ℂ) • B) := by
  obtain ⟨T,hT,he⟩ := (error ha (hb.smul (show (0 : ℂ) ≤ t by exact_mod_cast ht))).attained
  have h1 := (error ha hb).le hT
  have h2 := psd_bound hT ha
  have h3 := positivePairing hT.1 hb
  rw [cost_scaled] at he
  rw [Cost,mul_sub,trace_sub,Complex.sub_re] at h1
  rw [mul_one]
  rcases le_total t 1 with hh|hh
  · rw [min_eq_right hh]
    linarith [mul_le_mul_of_nonneg_left h1 ht,
      mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h2)]
  rw [min_eq_left hh,one_mul]
  linarith [mul_nonneg (sub_nonneg.mpr hh) h3]

theorem min_scale_mono (ha : A.PosSemidef) (hb : B.PosSemidef) :
    MonotoneOn (fun t : ℝ => minimum A ((t : ℂ) • B)) (Ioi 0) := by
  intro t ht u hu h
  obtain ⟨T,hT,he⟩ := (error ha (hb.smul
    (show (0 : ℂ) ≤ u by exact_mod_cast (show 0 < u from hu).le))).attained
  have hi := (error ha (hb.smul
    (show (0 : ℂ) ≤ t by exact_mod_cast (show 0 < t from ht).le))).le hT
  rw [cost_scaled] at hi he
  linarith [mul_le_mul_of_nonneg_right h (positivePairing hT.1 hb)]

theorem min_scale_upper (ha : A.PosSemidef) (hb : B.PosSemidef) (ht : 0 ≤ t) :
    0 ≤ minimum A ((t : ℂ) • B) ∧ minimum A ((t : ℂ) • B) ≤ min A.trace.re (t*B.trace.re) := by
  obtain ⟨h1,h2,h3⟩ := (error ha (hb.smul (show (0 : ℂ) ≤ t by exact_mod_cast ht))).bounds
  simp [trace_smul] at h3
  exact ⟨h1,le_min h2 h3⟩

theorem ht_integrable (ha : A.PosSemidef) (hb : B.PosSemidef) (hs : 0 < s) (hu : s < 1) :
    Integrable (fun t => density s t*minimum A ((t : ℂ) • B)) ray := by
  have hm : AEMeasurable (fun t : ℝ => minimum A ((t : ℂ) • B)) ray :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioi (min_scale_mono ha hb)
  have hd : Measurable (density s) := by unfold density;fun_prop
  apply (weighted_min hs hu (psd_trace ha) (psd_trace hb)).1.mono'
    (hd.aemeasurable.mul hm).aestronglyMeasurable
  filter_upwards [ae_ray] with t ht
  have hh := min_scale_upper ha hb ht.le
  have h0 := density_pos hs hu ht
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg h0.le hh.1)]
  exact mul_le_mul_of_nonneg_left hh.2 h0.le

theorem ht_floor (ha : A.PosSemidef) (hb : B.PosSemidef) (hs : 0 < s) (hu : s < 1) :
    minimum A B ≤ HT A B s := by
  obtain ⟨hi,he⟩ := floor_kernel hs hu
  have h1 : minimum A B = ∫ t, density s t * min 1 (t*1) * minimum A B ∂ray := by
    rw [integral_mul_const,he,one_mul]
  rw [h1]
  apply integral_mono_ae (hi.mul_const _) (ht_integrable ha hb hs hu)
  filter_upwards [ae_ray] with t ht
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (min_scale_lower ha hb ht.le) (density_pos hs hu ht).le

end Testing

open Lean in
run_cmd do
  for n in #[``Testing.Eig.optimal, ``Testing.error, ``Testing.ht_integrable, ``Testing.ht_floor] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Measurable inertia and cancellation before exchanging the common-shift integrals. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open MeasureTheory Set Filter Topology
namespace Testing
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Op ι} {s t : ℝ}

theorem layer_antitone (A : Op ι) : Antitone (layer A) := by
  intro a b h
  apply count_mono
  rw [show A-(a : ℂ) • (1 : Op ι)-(A-(b : ℂ) • 1) =
    ((b-a : ℝ) : ℂ) • (1 : Op ι) by rw [Complex.ofReal_sub];module]
  exact PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr h)

theorem layer_rational (h : A.IsHermitian) (r : ℝ) :
    ∃ q : ℚ, r < q ∧ layer A q=layer A r := by
  let d := h.eigenvalues
  have hv : ∀ᶠ v in 𝓝[>] r, ∀ i, r < d i → v < d i := by
    apply eventually_all.2
    intro i
    by_cases hi : r < d i
    · have h0 : ∀ᶠ v in 𝓝[>] r, v < d i := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi)
      exact h0.mono fun _ h _ => h
    exact Eventually.of_forall fun _ hh => False.elim (hi hh)
  have h0 : ∀ᶠ v in 𝓝[>] r, r < v := self_mem_nhdsWithin
  obtain ⟨v,hv,h0⟩ := (hv.and h0).exists
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn h0
  refine ⟨q,h1,?_⟩
  rw [layer,layer,(eig h).shift,(eig h).shift]
  exact sum_congr rfl fun i _ => by
    simp only [show ((q : ℝ)<h.eigenvalues i) ↔ r<h.eigenvalues i from
      ⟨fun hh => h1.trans hh,fun hh => h2.trans (hv i hh)⟩]

theorem layer_measurable (ha : A.IsHermitian) (hb : B.PosSemidef) :
    Measurable (fun z : ℝ × ℝ => layer ((z.1 : ℂ) • B-A) z.2) := by
  have hh (t : ℝ) : ((t : ℂ) • B-A).IsHermitian := by
    apply Matrix.IsHermitian.sub _ ha
    simp [Matrix.IsHermitian,conjTranspose_smul,show Bᴴ=B from hb.isHermitian]
  have hm (q : ℚ) : Monotone (fun t : ℝ => layer ((t : ℂ) • B-A) q) := by
    intro t u h
    apply count_mono
    rw [show (u : ℂ) • B-A-((q : ℝ) : ℂ) • (1 : Op ι) -
        ((t : ℂ) • B-A-((q : ℝ) : ℂ) • (1 : Op ι)) = ((u-t : ℝ) : ℂ) • B by
          rw [Complex.ofReal_sub];module]
    exact hb.smul (by exact_mod_cast sub_nonneg.mpr h)
  apply measurable_of_Ioi
  intro x
  let U := fun q : ℚ => {z : ℝ × ℝ | z.2 < q ∧ x < layer ((z.1 : ℂ) • B-A) q}
  have hU (q : ℚ) : MeasurableSet (U q) :=
    (measurable_snd measurableSet_Iio).inter
      (((hm q).measurable.comp measurable_fst) measurableSet_Ioi)
  have he : (fun z : ℝ × ℝ => layer ((z.1 : ℂ) • B-A) z.2) ⁻¹' Ioi x = ⋃ q, U q := by
    ext z
    constructor
    · intro h
      obtain ⟨q,hq,he⟩ := layer_rational (hh z.1) z.2
      exact mem_iUnion.mpr ⟨q,hq,by rw [he];exact h⟩
    intro h
    obtain ⟨q,hq,hq'⟩ := mem_iUnion.mp h
    exact hq'.trans_le (layer_antitone _ hq.le)
  rw [he]
  exact MeasurableSet.iUnion hU

def kernel (s : ℝ) (A B : Op ι) (t r : ℝ) :=
  density s t*(layer ((t : ℂ) • B) r - layer ((t : ℂ) • B-A) r)

theorem kernel_measurable (ha : A.PosSemidef) (hb : B.PosSemidef) (s : ℝ) :
    Measurable (Function.uncurry (kernel s A B)) := by
  have h0 : Measurable (fun z : ℝ × ℝ => layer ((z.1 : ℂ) • B) z.2) := by
    simpa only [sub_zero] using layer_measurable (A := (0 : Op ι)) (by simp [Matrix.IsHermitian]) hb
  have h1 : Measurable (density s) := by unfold density;fun_prop
  exact (h1.comp measurable_fst).mul (h0.sub (layer_measurable ha.isHermitian hb))

theorem kernel_pos (ha : A.PosSemidef) (B : Op ι) (hs : 0 < s) (hu : s < 1)
    (ht : 0 < t) (r : ℝ) : 0 ≤ kernel s A B t r := by
  apply mul_nonneg (density_pos hs hu ht).le
  apply sub_nonneg.mpr
  apply count_mono
  rw [show (t : ℂ) • B-(r : ℂ) • (1 : Op ι) -
    ((t : ℂ) • B-A-(r : ℂ) • (1 : Op ι))=A by abel]
  exact ha

theorem kernel_outer (ha : A.PosSemidef) (hb : B.PosSemidef) (s : ℝ) (ht : 0 < t) :
    Integrable (kernel s A B t) ray ∧
      (∫ r, kernel s A B t r ∂ray)=density s t*minimum A ((t : ℂ) • B) := by
  have h0 := hb.smul (show (0 : ℂ) ≤ t by exact_mod_cast ht.le)
  have hi := layer_integrable h0.isHermitian
  have hj := layer_integrable (h0.isHermitian.sub ha.isHermitian)
  refine ⟨(hi.sub hj).const_mul _,?_⟩
  unfold kernel
  rw [integral_const_mul,integral_sub hi hj,minimum_symm ha h0,minimum,← posTrace_psd h0]
  rfl

theorem kernel_integrable (ha : A.PosSemidef) (hb : B.PosSemidef) (hs : 0 < s) (hu : s < 1) :
    Integrable (Function.uncurry (kernel s A B)) (ray.prod ray) := by
  apply (integrable_prod_iff (kernel_measurable ha hb s).aestronglyMeasurable).mpr
  constructor
  · exact ae_ray.mono fun t ht => (kernel_outer ha hb s ht).1
  apply (ht_integrable ha hb hs hu).congr
  filter_upwards [ae_ray] with t ht
  rw [← (kernel_outer ha hb s ht).2]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => (Real.norm_of_nonneg (kernel_pos ha B hs hu ht r)).symm

theorem swap_integrals (ha : A.PosSemidef) (hb : B.PosSemidef) (hs : 0 < s) (hu : s < 1) :
    Integrable (fun r => ∫ t, kernel s A B t r ∂ray) ray ∧
      HT A B s = ∫ r, ∫ t, kernel s A B t r ∂ray ∂ray := by
  have h := kernel_integrable ha hb hs hu
  refine ⟨h.integral_prod_right,?_⟩
  rw [← integral_integral_swap h]
  exact integral_congr_ae (ae_ray.mono fun _ ht => (kernel_outer ha hb s ht).2.symm)
end Testing

open Lean in
run_cmd do
  for n in #[``Testing.kernel_integrable, ``Testing.swap_integrals] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
