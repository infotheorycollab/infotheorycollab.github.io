import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.TiltedGaussian

/-!
# Finite lists under reverse KL

Exponential comparisons with a diagonal Gaussian yield conditional
variance bounds for an arbitrary finite decomposition of the output law.
The measures in the decomposition can have zero mass.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.GaussianList
open Classical

private lemma majorant {X : Type*} [MeasurableSpace X] {Q M : Measure X}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure M] (hd : klDiv Q M ≠ ⊤)
    {g : X → ℝ} (hg : ∫ x, Real.exp (g x) ∂M = 1) :
    ∃ f : X → ℝ, Integrable f Q ∧ (∫ x, f x ∂Q) ≤ 1 ∧
      0 ≤ f ∧ ∀ x, Real.exp (g x - llr Q M x) = f x := by
  obtain ⟨ha,_⟩ := klDiv_ne_top_iff.mp hd
  let f := fun x => Real.exp (g x-llr Q M x)
  have he : f =ᵐ[Q] fun x => (M.rnDeriv Q x).toReal • Real.exp (g x) := by
    filter_upwards [exp_neg_llr ha] with x hx
    unfold f
    rw [sub_eq_add_neg,Real.exp_add,hx,smul_eq_mul,mul_comm]
  have hi : Integrable (fun x => Real.exp (g x)) M :=
    Integrable.of_integral_ne_zero (by rw [hg]; norm_num)
  have hr := Measure.withDensity_rnDeriv_le M Q
  have hm := Measure.measurable_rnDeriv M Q
  have ht := Measure.rnDeriv_lt_top M Q
  refine ⟨f, ((integrable_withDensity_iff_integrable_smul' hm ht).mp
    (hi.mono_measure hr)).congr he.symm, ?_, fun _ => (Real.exp_pos _).le,
    fun _ => rfl⟩
  rw [integral_congr_ae he,← integral_withDensity_eq_integral_toReal_smul hm ht,← hg]
  exact integral_mono_measure hr (Eventually.of_forall fun _ => (Real.exp_pos _).le) hi

/-- A sum of subprobabilities can be tested cell by cell, at a price of
at most the logarithm of the number of labels. -/
theorem submeasure_test {X I : Type*} [MeasurableSpace X] [Fintype I]
    {Q M : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure M]
    (hd : klDiv Q M ≠ ⊤) {B : ℝ} (hB : (Fintype.card I : ℝ) ≤ Real.exp B)
    (p : I → Measure X) (hp : ∑ i,p i = Q) (g : I → X → ℝ)
    (hi : ∀ i, Integrable (g i) (p i)) (hg : ∀ i, ∫ x, Real.exp (g i x) ∂M = 1) :
    ∑ i, ∫ x, g i x ∂p i ≤ (klDiv Q M).toReal + B := by
  obtain ⟨ha,hl⟩ := klDiv_ne_top_iff.mp hd
  choose f hfi hfe hfn hf using fun i => majorant hd (hg i)
  let T := fun x => (∑ i,f i x) / Real.exp B
  have hs : Integrable (fun x => ∑ i,f i x) Q :=
    integrable_finsetSum _ fun i _ => hfi i
  have ht : Integrable T Q := hs.div_const _
  have htle : (∫ x,T x ∂Q) ≤ 1 := by
    unfold T
    rw [integral_div,integral_finsetSum _ (fun i _ => hfi i),div_le_iff₀ (Real.exp_pos _),one_mul]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hfe i)).trans
      (by simpa using hB)
  let H := fun x => llr Q M x + B + T x - 1
  have hH : Integrable H Q :=
    ((hl.add (integrable_const _)).add ht).sub (integrable_const _)
  have hle : ∀ i, p i ≤ Q := by
    intro i
    rw [← hp]
    exact Finset.single_le_sum (f := p) (fun _ _ => bot_le) (Finset.mem_univ i)
  have hHi := fun i => hH.mono_measure (hle i)
  have hbound : (∫ x,H x ∂Q) ≤ (klDiv Q M).toReal + B := by
    unfold H
    rw [integral_sub (show Integrable (fun x => llr Q M x + B + T x) Q from
      (hl.add (integrable_const _)).add ht) (integrable_const _),
      integral_add (show Integrable (fun x => llr Q M x + B) Q from
        hl.add (integrable_const _)) ht,
      integral_add hl (integrable_const _),integral_const,integral_const,
      probReal_univ,smul_eq_mul,smul_eq_mul,one_mul,one_mul,
      toReal_klDiv_of_measure_eq ha (by simp)]
    linarith
  apply le_trans _ hbound
  rw [← hp,integral_finsetSum_measure (fun i _ => hHi i)]
  refine Finset.sum_le_sum fun i _ => integral_mono (hi i) (hHi i) fun x => ?_
  have hh : Real.exp (g i x-llr Q M x-B) ≤ T x := by
    rw [Real.exp_sub]
    unfold T
    apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
    rw [hf]
    exact Finset.single_le_sum (f := fun j => f j x) (fun j _ => hfn j x) (Finset.mem_univ _)
  unfold H
  linarith [Real.add_one_le_exp (g i x-llr Q M x-B)]

noncomputable def score (v w y x : ℝ) :=
  x^2/(2*v) - (x-y)^2/(2*w) + Real.log (v/w)/2

private lemma score_exp {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (y : ℝ) :
    (∫ x, Real.exp (score v w y x) ∂gaussianReal 0 v.toNNReal) = 1 := by
  have hvn : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hwn : w.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hw).ne'
  have he : ∀ x : ℝ, gaussianPDFReal 0 v.toNNReal x *
      Real.exp (score v w y x) = gaussianPDFReal y w.toNNReal x := by
    intro x
    unfold score gaussianPDFReal
    rw [Real.coe_toNNReal _ hv.le,Real.coe_toNNReal _ hw.le,sub_zero,
      mul_assoc,← Real.exp_add,
      show -x^2/(2*v)+(x^2/(2*v)-(x-y)^2/(2*w)+Real.log (v/w)/2) =
        Real.log (v/w)/2+ -(x-y)^2/(2*w) by ring,
      Real.exp_add,Real.exp_half,Real.exp_log (by positivity),← mul_assoc]
    congr 1
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
      Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_div hv.le]
    field_simp
  rw [integral_gaussianReal_eq_integral_smul hvn]
  change (∫ x, gaussianPDFReal 0 v.toNNReal x * Real.exp (score v w y x)) = 1
  simp_rw [he,integral_gaussianPDFReal_eq_one y hwn]

abbrev Word (d n : ℕ) := Fin n → Fin d → ℝ
noncomputable def law {d : ℕ} (lam : Fin d → ℝ) (n : ℕ) :=
  GeneralCode.iidMeasure (vecGaussMeasure lam) n

instance {d : ℕ} (lam : Fin d → ℝ) (n : ℕ) : IsProbabilityMeasure (law lam n) := by
  unfold law GeneralCode.iidMeasure; infer_instance

noncomputable def blockScore {d n : ℕ} (lam w : Fin d → ℝ) (y x : Word d n) :=
  ∑ i, ∑ t, score (lam i) (w i) (y t i) (x t i)

lemma blockScore_exp {d n : ℕ} {lam w : Fin d → ℝ}
    (hl : ∀ i, 0 < lam i) (hw : ∀ i, 0 < w i) (y : Word d n) :
    (∫ x, Real.exp (blockScore lam w y x) ∂law lam n) = 1 := by
  let f := fun t i x => Real.exp (score (lam i) (w i) (y t i) x)
  let g := fun t (x : Fin d → ℝ) => ∏ i, f t i (x i)
  have he : ∀ t, (∫ x,g t x ∂vecGaussMeasure lam) = 1 := by
    intro t
    unfold g vecGaussMeasure
    rw [integral_fintype_prod_eq_prod (f t)]
    exact Finset.prod_eq_one fun i _ => score_exp (hl i) (hw i) (y t i)
  unfold blockScore
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin d)) (t := Finset.univ (α := Fin n)),
    Real.exp_sum]
  change (∫ x, ∏ t, g t (x t) ∂Measure.pi (fun _ : Fin n => vecGaussMeasure lam)) = _
  rw [integral_fintype_prod_eq_prod g]
  exact Finset.prod_eq_one fun t _ => he t

def SquareInt {d n : ℕ} (Q : Measure (Word d n)) :=
  ∀ t i, Integrable (fun x => (x t i)^2) Q

/-- Finite reverse KL against a nondegenerate Gaussian forces finite second
moments on every coordinate. -/
theorem squareInt_of_kl {d n : ℕ} {lam : Fin d → ℝ}
    (hl : ∀ i, 0 < lam i) {Q : Measure (Word d n)} [IsProbabilityMeasure Q]
    (hd : klDiv Q (law lam n) ≠ ⊤) : SquareInt Q := by
  let w := fun i => 2*lam i
  have hw : ∀ i, 0 < w i := fun i => mul_pos (by norm_num) (hl i)
  obtain ⟨f,hfi,_,_,hf⟩ := majorant hd (blockScore_exp hl hw (0 : Word d n))
  have hll := (klDiv_ne_top_iff.mp hd).2
  let c := ∑ i, ∑ _ : Fin n, Real.log (lam i/w i)/2
  let H := fun x => f x + llr Q (law lam n) x - c
  have hi : Integrable H Q := (hfi.add hll).sub (integrable_const _)
  intro t i
  have hli := hl i
  apply (hi.const_mul (4*lam i)).mono' (by apply Measurable.aestronglyMeasurable;unfold Word;fun_prop)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hh : blockScore lam w 0 x ≤ f x + llr Q (law lam n) x := by
    linarith [hf x,Real.add_one_le_exp (blockScore lam w 0 x-llr Q (law lam n) x)]
  have he : blockScore lam w 0 x = (∑ j,∑ s, (x s j)^2/(4*lam j)) + c := by
    unfold blockScore c
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
    have hj := hl j
    simp only [score,w,Pi.zero_apply,sub_zero]
    field_simp
    ring
  have hu : (x t i)^2/(4*lam i) ≤ ∑ j,∑ s, (x s j)^2/(4*lam j) := by
    have hnn : ∀ j s, 0 ≤ (x s j)^2/(4*lam j) := fun j s =>
      div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hl j).le)
    exact (Finset.single_le_sum (f := fun s => (x s i)^2/(4*lam i))
      (fun s _ => hnn i s) (Finset.mem_univ t)).trans
      (Finset.single_le_sum (f := fun j => ∑ s, (x s j)^2/(4*lam j))
        (fun j _ => Finset.sum_nonneg fun s _ => hnn j s) (Finset.mem_univ i))
  change _ ≤ 4*lam i*H x
  rw [mul_comm,← div_le_iff₀ (by positivity)]
  unfold H
  linarith

noncomputable def power {d n : ℕ} (i : Fin d) (x : Word d n) :=
  ∑ t, (x t i)^2

noncomputable def err {d n : ℕ} (i : Fin d) (y x : Word d n) :=
  ∑ t, (x t i - y t i)^2

noncomputable def avgPower {d n : ℕ} (Q : Measure (Word d n)) (i : Fin d) :=
  (∫ x,power i x ∂Q) / n

noncomputable def avgError {d n : ℕ} {I : Type*} [Fintype I]
    (p : I → Measure (Word d n)) (y : I → Word d n) (i : Fin d) :=
  (∑ m,∫ x,err i (y m) x ∂p m) / n

theorem SquareInt.mono {d n : ℕ} {Q p : Measure (Word d n)}
    (h : SquareInt Q) (hp : p ≤ Q) : SquareInt p :=
  fun t i => (h t i).mono_measure hp

theorem SquareInt.power {d n : ℕ} {Q : Measure (Word d n)}
    (h : SquareInt Q) (i : Fin d) : Integrable (GaussianList.power i) Q :=
  integrable_finsetSum _ fun t _ => h t i

theorem SquareInt.err {d n : ℕ} {Q : Measure (Word d n)} [IsFiniteMeasure Q]
    (h : SquareInt Q) (i : Fin d) (y : Word d n) : Integrable (GaussianList.err i y) Q := by
  apply integrable_finsetSum
  intro t _
  apply (((h t i).add (integrable_const ((y t i)^2))).const_mul 2).mono' (by apply Measurable.aestronglyMeasurable;unfold Word;fun_prop)
  apply Eventually.of_forall
  intro x
  change ‖(x t i-y t i)^2‖ ≤ 2*((x t i)^2+(y t i)^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (x t i + y t i)]

noncomputable def contribution (v l w e : ℝ) :=
  v/(2*l) - e/(2*w) + Real.log (l/w)/2

/-- Testing inequality for a finite family of submeasures. -/
def AdmitsTests {X I : Type*} [MeasurableSpace X] [Fintype I]
    (M : Measure X) (p : I → Measure X) (B : ℝ) : Prop :=
  ∀ g : I → X → ℝ, (∀ i, Integrable (g i) (p i)) →
    (∀ i, ∫ x, Real.exp (g i x) ∂M = 1) → ∑ i, ∫ x,g i x ∂p i ≤ B

theorem score_budget {I : Type*} [Fintype I] {d n : ℕ} (hn : 0 < n)
    {lam w : Fin d → ℝ} (hl : ∀ i, 0 < lam i) (hw : ∀ i, 0 < w i)
    {Q : Measure (Word d n)} [IsProbabilityMeasure Q]
    {B : ℝ} (hq : SquareInt Q) (p : I → Measure (Word d n)) (hp : ∑ i,p i = Q)
    (ht : AdmitsTests (law lam n) p B) (y : I → Word d n) :
    ∑ i, contribution (avgPower Q i) (lam i) (w i) (avgError p y i) ≤ B/n := by
  have hle : ∀ m, p m ≤ Q := by
    intro m
    rw [← hp]
    exact Finset.single_le_sum (f := p) (fun _ _ => bot_le) (Finset.mem_univ m)
  have : ∀ m, IsFiniteMeasure (p m) := fun m => isFiniteMeasure_of_le _ (hle m)
  let F := fun i (x : Word d n) => power i x/(2*lam i) + (n:ℝ)*(Real.log (lam i/w i)/2)
  let G := fun m i x => err i (y m) x/(2*w i)
  have hf : ∀ i, Integrable (F i) Q :=
    fun i => ((hq.power i).div_const _).add (integrable_const _)
  have hf' := fun m i => (hf i).mono_measure (hle m)
  have hg : ∀ m i, Integrable (G m i) (p m) :=
    fun m i => (((hq.mono (hle m)).err i (y m)).div_const _)
  have he : ∀ m x, (∑ i, (F i x - G m i x)) = blockScore lam w (y m) x := by
    intro m x
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F,G,score,power,err,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hi : ∀ m, Integrable (fun x => ∑ i, (F i x-G m i x)) (p m) :=
    fun m => integrable_finsetSum _ fun i _ => (hf' m i).sub (hg m i)
  have hh := ht _ hi (by
    intro m
    simp_rw [he]
    exact blockScore_exp hl hw _)
  have hswap : ∀ m, (∫ x, ∑ i, (F i x-G m i x) ∂p m) =
      ∑ i, ∫ x, F i x-G m i x ∂p m := fun m =>
    integral_finsetSum _ (fun i _ => (hf' m i).sub (hg m i))
  simp_rw [hswap] at hh
  rw [Finset.sum_comm] at hh
  refine le_trans ?_ (div_le_div_of_nonneg_right hh (Nat.cast_nonneg n))
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have he' : ∀ m, (∫ x,F i x-G m i x ∂p m) =
      (∫ x,F i x ∂p m) - (∫ x,err i (y m) x ∂p m)/(2*w i) := by
    intro m
    rw [integral_sub (hf' m i) (hg m i)]
    unfold G
    rw [integral_div]
  simp_rw [he']
  rw [Finset.sum_sub_distrib, ← integral_finsetSum_measure (fun m _ => hf' m i),hp,
    ← Finset.sum_div]
  unfold F contribution avgPower avgError
  rw [integral_add ((hq.power i).div_const _) (integrable_const _),
    integral_div,integral_const,probReal_univ,smul_eq_mul,one_mul]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  apply le_of_eq
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  field_simp
  ring

/-- Rate budget for arbitrary positive Gaussian test variances. -/
theorem test_budget {I : Type*} [Fintype I] {d n : ℕ} (hn : 0 < n)
    {lam w : Fin d → ℝ} (hl : ∀ i, 0 < lam i) (hw : ∀ i, 0 < w i)
    {Q : Measure (Word d n)} [IsProbabilityMeasure Q]
    {B : ℝ} (hB : (Fintype.card I : ℝ) ≤ Real.exp B)
    (hd : klDiv Q (law lam n) ≠ ⊤) (p : I → Measure (Word d n)) (hp : ∑ i,p i = Q)
    (y : I → Word d n) :
    ∑ i, contribution (avgPower Q i) (lam i) (w i) (avgError p y i) ≤
      ((klDiv Q (law lam n)).toReal + B)/n := by
  exact score_budget hn hl hw (squareInt_of_kl hl hd) p hp (submeasure_test hd hB p hp) y

theorem variance_of_tests {I : Type*} [Fintype I] {d n : ℕ} (hn : 0 < n)
    {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    {Q : Measure (Word d n)} [IsProbabilityMeasure Q]
    {B : ℝ} (hq : SquareInt Q) (p : I → Measure (Word d n)) (hp : ∑ i,p i = Q)
    (ht : AdmitsTests (law lam n) p B) (y : I → Word d n) :
    (∀ i, 0 < avgError p y i) ∧
    ∑ i, (avgPower Q i/(2*lam i) - 1/2 + Real.log (lam i/avgError p y i)/2) ≤
      B/n := by
  let e := avgError p y
  let v := avgPower Q
  let B' := B/n
  have h : ∀ w : Fin d → ℝ, (∀ i, 0 < w i) →
      ∑ i, contribution (v i) (lam i) (w i) (e i) ≤ B' :=
    fun _ hw => score_budget hn hl hw hq p hp ht y
  have he : ∀ i, 0 < e i := by
    intro i
    by_contra! hi
    let g := fun j => contribution (v j) (lam j) (lam j) (e j)
    let L := |B' - ∑ j, g j| + 1
    have hL : 0 < L := by unfold L; positivity
    let w := fun j => if i = j then lam j/Real.exp (2*L) else lam j
    have hw : ∀ j, 0 < w j := by
      intro j
      have hj := hl j
      unfold w
      split <;> positivity
    have hu : ∀ j, g j + (if i = j then L else 0) ≤
        contribution (v j) (lam j) (w j) (e j) := by
      intro j
      by_cases hij : i = j
      · subst j
        have hli := hl i
        have heq : lam i / w i = Real.exp (2*L) := by
          simp only [w,ite_true]
          field_simp
        have hwi : w i ≤ lam i := by
          simp only [w,ite_true]
          exact div_le_self hli.le (Real.one_le_exp_iff.mpr (by positivity))
        have hh : e i/(2*w i) ≤ e i/(2*lam i) := by
          have hwi' := hw i
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hi (sub_nonneg.mpr hwi)]
        simp only [g,contribution,ite_true,heq,Real.log_exp,div_self hli.ne',Real.log_one]
        linarith
      · simp [g,w,hij]
    have hh := (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu j)).trans (h w hw)
    rw [Finset.sum_add_distrib] at hh
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hh
    unfold L at hh
    linarith [le_abs_self (B' - ∑ j, g j)]
  refine ⟨he,le_trans ?_ (h e he)⟩
  refine Finset.sum_le_sum fun i _ => ?_
  have hr : e i / (2*e i) = 1/2 := by have := he i; field_simp
  unfold contribution
  rw [hr]

theorem variance_budget {I : Type*} [Fintype I] {d n : ℕ} (hn : 0 < n)
    {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    {Q : Measure (Word d n)} [IsProbabilityMeasure Q]
    {B : ℝ} (hB : (Fintype.card I : ℝ) ≤ Real.exp B)
    (hd : klDiv Q (law lam n) ≠ ⊤) (p : I → Measure (Word d n)) (hp : ∑ i,p i = Q)
    (y : I → Word d n) :
    (∀ i, 0 < avgError p y i) ∧
    ∑ i, (avgPower Q i/(2*lam i) - 1/2 + Real.log (lam i/avgError p y i)/2) ≤
      ((klDiv Q (law lam n)).toReal + B)/n := by
  exact variance_of_tests hn hl (squareInt_of_kl hl hd) p hp (submeasure_test hd hB p hp) y

lemma power_law {d n : ℕ} (hn : 0 < n) {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    (i : Fin d) : avgPower (law lam n) i = lam i := by
  have hq := squareInt_of_kl (n := n) hl
    (show klDiv (law lam n) (law lam n) ≠ ⊤ by simp)
  have h : Integrable (fun x : Fin d → ℝ => (x i)^2) (vecGaussMeasure lam) :=
    integrable_comp_eval (μ := fun j => gaussianReal 0 (lam j).toNNReal)
      (f := fun x : ℝ => x^2) (i := i) (memLp_id_gaussianReal 2).integrable_sq
  have he : ∀ t : Fin n, (∫ x : Word d n, (x t i)^2 ∂law lam n) = lam i := by
    intro t
    unfold law GeneralCode.iidMeasure
    rw [integral_comp_eval (μ := fun _ : Fin n => vecGaussMeasure lam)
      (i := t) (f := fun x : Fin d → ℝ => (x i)^2) h.aestronglyMeasurable]
    unfold vecGaussMeasure
    rw [integral_comp_eval (μ := fun j => gaussianReal 0 (lam j).toNNReal)
      (i := i) (f := fun t : ℝ => t^2) (measurable_id.pow_const 2).aestronglyMeasurable]
    have hvar : Var[fun t : ℝ => t; gaussianReal 0 (lam i).toNNReal] =
        ((lam i).toNNReal : ℝ) := variance_fun_id_gaussianReal
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    simpa [Real.coe_toNNReal _ (hl i).le] using hvar
  unfold avgPower power
  rw [integral_finsetSum _ (fun t _ => hq t i)]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

/-- The number of seeds is absent from the source-side rate budget.
Use the same test variance for each seed and optimize after averaging. -/
theorem seed_budget {d n K L : ℕ} (hn : 0 < n) (hK : 0 < K)
    {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    {R : ℝ} (hR : (L : ℝ) ≤ 2^((n:ℝ)*R))
    (p : Fin L × Fin K → Measure (Word d n)) (hp : ∑ i,p i = law lam n)
    (hk : ∀ k, ∑ m, (K : ℝ≥0∞) • p (m,k) = law lam n)
    (y : Fin L × Fin K → Word d n) :
    (∀ i, 0 < avgError p y i) ∧
    ∑ i, (1/2 : ℝ)*log2 (lam i/avgError p y i) ≤ R := by
  have hd : klDiv (law lam n) (law lam n) ≠ ⊤ := by simp
  let e := avgError p y
  have hcard : (Fintype.card (Fin L × Fin K) : ℝ) ≤
      Real.exp (Fintype.card (Fin L × Fin K) : ℝ) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have he : ∀ i, 0 < e i := (variance_budget hn hl hcard hd p hp y).1
  refine ⟨he,?_⟩
  let z := fun k m => (K : ℝ≥0∞) • p (m,k)
  let E := fun k => avgError (z k) (fun m => y (m,k))
  have hsum : ∀ i, ∑ k,E k i = (K : ℝ)*e i := by
    intro i
    unfold E e avgError z
    simp only [integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,
      ← Finset.mul_sum,← Finset.sum_div,Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin K)) (t := Finset.univ (α := Fin L))]
    ring
  let F := fun k i => contribution (lam i) (lam i) (e i) (E k i)
  have hk' : ∀ k, ∑ i,F k i ≤ Real.log 2 * R := by
    intro k
    have hc : (Fintype.card (Fin L) : ℝ) ≤ Real.exp (Real.log 2 * ((n:ℝ)*R)) := by
      rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Fintype.card_fin]
      exact hR
    have ht := test_budget hn hl he hc hd (z k) (hk k) (fun m => y (m,k))
    simp only [power_law hn hl, klDiv_self,ENNReal.toReal_zero,zero_add] at ht
    refine ht.trans (le_of_eq ?_)
    field_simp

  have heq : ∀ i, ∑ k,F k i = (K : ℝ) * (Real.log (lam i/e i)/2) := by
    intro i
    unfold F contribution
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_div (f := fun k => E k i),hsum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have := hl i
    have := he i
    field_simp
    ring
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hk' k)
  rw [Finset.sum_comm] at hs
  simp only [heq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [← Finset.mul_sum] at hs
  have hh := (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<K)).mp hs
  apply (mul_le_mul_iff_right₀ hl2).mp
  rw [Finset.mul_sum]
  apply le_trans _ hh
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  unfold log2 e
  field_simp

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.GaussianList
