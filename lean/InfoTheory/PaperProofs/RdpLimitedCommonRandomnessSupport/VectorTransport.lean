import Mathlib.Probability.Kernel.Disintegration.Integral
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianMoments

/-!
# Vector Gaussian W₂ converse

A target coupling first splits according to each private decoder
label, then aggregates by message and common seed. The coarse and
fine conditional variances yield separate rate budgets.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.GaussianList
open Classical

variable {d n : ℕ} {I J : Type*} [Fintype I] [Fintype J]

private lemma split_rates {S T : ℝ} (hT : 0 ≤ T) {a b : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) (hA : ∑ i,a i ≤ S)
    (hB : ∑ i,b i ≤ S+T) :
    ∃ s t : Fin d → ℝ, (∀ i, a i ≤ s i) ∧ (∀ i, 0 ≤ s i) ∧
      (∀ i, 0 ≤ t i) ∧ (∀ i,s i+t i = b i) ∧ (∑ i,s i ≤ S) ∧ ∑ i,t i ≤ T := by
  by_cases hl : ∑ i,b i - ∑ i,a i ≤ T
  · refine ⟨a,fun i => b i-a i,fun _ => le_rfl,ha,
      fun i => sub_nonneg.mpr (hab i),fun _ => by ring,hA,?_⟩
    rw [Finset.sum_sub_distrib]
    exact hl
  push Not at hl
  let z := T / ((∑ i,b i) - ∑ i,a i)
  have hp : 0 < (∑ i,b i) - ∑ i,a i := hT.trans_lt hl
  have hz : 0 ≤ z := div_nonneg hT hp.le
  have hz' : z ≤ 1 := (div_le_one hp).mpr hl.le
  let t := fun i => z*(b i-a i)
  have ht : ∀ i,0 ≤ t i := fun i => mul_nonneg hz (sub_nonneg.mpr (hab i))
  have hs : ∀ i,a i ≤ b i-t i := by
    intro i
    unfold t
    nlinarith [mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr (hab i))]
  have he : ∑ i,t i = T := by
    unfold t
    rw [← Finset.mul_sum,Finset.sum_sub_distrib]
    exact div_mul_cancel₀ _ hp.ne'
  refine ⟨fun i => b i-t i,t,hs,fun i => (ha i).trans (hs i),ht,fun _ => by ring,?_,he.le⟩
  rw [Finset.sum_sub_distrib,he]
  linarith

noncomputable def rate (v w : ℝ) := (1/2:ℝ)*log2 (v/w)

lemma rate_nonneg {v w : ℝ} (hw : 0 < w) (hwv : w ≤ v) :
    0 ≤ rate v w := by
  exact mul_nonneg (by norm_num)
    (div_nonneg (Real.log_nonneg ((one_le_div hw).mpr hwv)) (Real.log_pos one_lt_two).le)

lemma rate_identity {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    v*(2:ℝ)^(-(2*rate v w)) = w := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold rate log2
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    show Real.log 2 * -(2*(1/2*(Real.log (v/w)/Real.log 2))) =
      -Real.log (v/w) by field_simp,Real.exp_neg,Real.exp_log (by positivity),inv_div,
    mul_div_cancel₀ _ hv.ne']

private lemma gaussian_budget {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    (hn : 0 < n) {R : ℝ} (hR : (Fintype.card I : ℝ) ≤ 2^((n:ℝ)*R))
    (p : I → Measure (Word d n)) (hp : ∑ a,p a = law lam n) :
    let w := avgError p (fun a => center (p a))
    (∀ i, 0 < w i) ∧ ∑ i, rate (lam i) (w i) ≤ R := by
  intro w
  have hb : (Fintype.card I:ℝ) ≤ Real.exp (Real.log 2 * ((n:ℝ)*R)) := by
    rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact hR
  obtain ⟨hw,hh⟩ := variance_budget hn hl hb (show klDiv (law lam n) (law lam n) ≠ ⊤ by simp)
    p hp (fun a => center (p a))
  refine ⟨hw,?_⟩
  simp only [klDiv_self,ENNReal.toReal_zero,zero_add,power_law hn hl] at hh
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  apply (mul_le_mul_iff_right₀ hlog).mp
  rw [Finset.mul_sum]
  refine le_trans ?_ (hh.trans (le_of_eq ?_))
  · refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    have hli := hl i
    unfold rate log2 w
    field_simp
    ring
  · field_simp

private def Transport {d n : ℕ} (lam : Fin d → ℝ) (Q : Measure (Word d n)) (P : ℝ) :=
  ∃ π : Measure (Word d n × Word d n), IsCoupling (law lam n) Q π ∧
    ((n : ℝ≥0∞)⁻¹ * ∫⁻ p, (∑ t, sqEuclidDist (p.1 t) (p.2 t)) ∂π).toEReal ≤ (P : EReal)

/-- Lift the coupling to arbitrary labels producing a finite output.
A Markov kernel on outputs handles ties without injectivity assumptions. -/
private lemma lift_transport {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    (hn : 0 < n) {P : ℝ}
    {Q : Measure (Word d n)} [IsProbabilityMeasure Q]
    (hP : Transport lam Q P)
    (w : I → ℝ≥0∞) (y : I → Word d n) (hQ : ∑ a, w a • Measure.dirac (y a) = Q) :
    ∃ z : I → Measure (Word d n), (∑ a,z a = law lam n) ∧
      (∀ a,z a Set.univ = w a) ∧ ∑ i,avgError z y i ≤ P := by
  obtain ⟨π,⟨hπ,hfst,hsnd⟩,hc⟩ := hP
  let ρ := π.map Prod.swap
  have : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have hf : ρ.fst = Q := (Measure.fst_map_swap (ρ := π)).trans hsnd
  let z := fun a => w a • ρ.condKernel (y a)
  have he : ∀ g : Word d n × Word d n → ℝ≥0∞, Measurable g →
      (∑ a, ∫⁻ x,g (y a,x) ∂z a) = ∫⁻ b, g (Prod.swap b) ∂π := by
    intro g hg
    have hh := Measure.lintegral_condKernel (ρ := ρ) hg
    rw [hf,← hQ,lintegral_finsetSum_measure] at hh
    unfold ρ at hh
    rw [lintegral_map hg measurable_swap] at hh
    simpa only [z,ρ,lintegral_smul_measure,lintegral_dirac] using hh
  have hz : ∑ a,z a = law lam n := by
    ext S hS
    let g := S.indicator (fun _ => (1:ℝ≥0∞))
    have hg : Measurable g := measurable_const.indicator hS
    have h := he (fun b => g b.2) (hg.comp measurable_snd)
    have h' : (∫⁻ b,g b.1 ∂π) = ∫⁻ x,g x ∂law lam n :=
      (lintegral_map hg measurable_fst).symm.trans (by rw [hfst])
    simp only [Prod.snd_swap,h',g,lintegral_indicator hS,setLIntegral_const,one_mul] at h
    simpa only [FunLike.coe_sum,Finset.sum_apply] using h
  refine ⟨z,hz,fun a => by simp [z],?_⟩
  have : ∀ a, IsFiniteMeasure (z a) := fun a => isFiniteMeasure_of_le _ (cell_le hz a)
  have hM := squareInt_of_kl hl (show klDiv (law lam n) (law lam n) ≠ ⊤ by simp)
  let G := fun (b : Word d n × Word d n) => ∑ t,sqEuclidDist (b.2 t) (b.1 t)
  have hG : Measurable G := by unfold G Word sqEuclidDist; fun_prop
  have hnn : ∀ i a x, 0 ≤ err i (y a) x := fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hj : ∀ a, ENNReal.ofReal (∑ i,∫ x,err i (y a) x ∂z a) =
      ∫⁻ x,G (y a,x) ∂z a := by
    intro a
    have hi := fun i => (hM.mono (cell_le hz a)).err i (y a)
    rw [← integral_finsetSum _ (fun i _ => hi i),
      ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ (fun i _ => hi i))
        (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => hnn i a x)]
    refine lintegral_congr fun x => ?_
    unfold err G sqEuclidDist
    rw [Finset.sum_comm,ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hP0 := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hc)
  rw [show (P:EReal) = (ENNReal.ofReal P).toEReal by
    rw [EReal.coe_ennreal_ofReal,max_eq_left hP0], EReal.coe_ennreal_le_coe_ennreal_iff,
    ENNReal.inv_mul_le_iff (by exact_mod_cast hn.ne') (by simp)] at hc
  unfold avgError
  rw [← Finset.sum_div,Finset.sum_comm,div_le_iff₀ (by positivity : (0:ℝ)<n),mul_comm P]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg n) hP0)).mp
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun i _ => integral_nonneg (hnn i a))]
  simp_rw [hj]
  rw [he G hG]
  exact hc

noncomputable def weighted (w : I → ℝ) (x : I → Word d n) (i : Fin d) :=
  (∑ a,w a * power i (x a))/n

private lemma weighted_reverse (w : I → ℝ) (hw : ∀ a, 0 ≤ w a)
    (X Y : I → Word d n) (i : Fin d) :
    (Real.sqrt (weighted w X i)-Real.sqrt (weighted w Y i))^2 ≤
      weighted w (X-Y) i := by
  let T := fun (x : I → Word d n) (j : I × Fin n) =>
    Real.sqrt (w j.1 / n) * x j.1 j.2 i
  have hT : ∀ x : I → Word d n, ∑ j, (T x j)^2 = weighted w x i := by
    intro x
    unfold weighted
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold power
    rw [Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [T,mul_pow,Real.sq_sqrt (div_nonneg (hw a) (Nat.cast_nonneg n))]
    ring
  have hn : ∀ x : I → Word d n,0 ≤ weighted w x i := by
    intro x
    rw [← hT]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (T X) (T Y)
  rw [hT,hT] at hh
  have he : ∑ j, (T (X-Y) j)^2 = ∑ j, (T Y j)^2 + ∑ j, (T X j)^2 -
      2 * ∑ j, T X j*T Y j := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [T,Pi.sub_apply]
    ring
  rw [hT,hT,hT] at he
  rw [he,sub_sq,Real.sq_sqrt (hn X),Real.sq_sqrt (hn Y)]
  linarith

private lemma nested_energy (w : I × J → ℝ) (v : I → ℝ)
    (X : I × J → Word d n) (A : I → Word d n) (i : Fin d)
    (hm : ∀ a, ∑ j,w (a,j) = v a)
    (hc : ∀ a t, ∑ j,w (a,j) * X (a,j) t i = v a * A a t i) :
    weighted w X i = weighted v A i + weighted w (fun b => X b-A b.1) i := by
  unfold weighted
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← add_div,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [power,Finset.mul_sum,Pi.sub_apply]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he : ∀ j, w (a,j) * (X (a,j) t i - A a t i)^2 =
      w (a,j) * (X (a,j) t i)^2 + w (a,j) * (A a t i)^2 -
        (w (a,j) * X (a,j) t i) * (2*A a t i) := by
    intro j; ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
    hm,hc]
  ring

private lemma nested_variance {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    (_hn : 0 < n) (z : I × J → Measure (Word d n)) (hz : ∑ b,z b = law lam n)
    (y : I × J → Word d n) (q : I → Measure (Word d n))
    (hq : ∀ a,q a = ∑ j, z (a,j) Set.univ • Measure.dirac (y (a,j))) :
    let u := fun a => ∑ j,z (a,j)
    let E := avgError z (fun b => center (z b))
    let U := avgError u (fun a => center (u a))
    let V := avgError q (fun a => center (q a))
    ∀ i, E i ≤ U i ∧ E i +
      (Real.sqrt (between u i) - Real.sqrt (between q i))^2 +
      (Real.sqrt (U i-E i) - Real.sqrt (V i))^2 ≤ avgError z y i := by
  intro u E U V i
  let w := fun b => (z b).real Set.univ
  let v := fun a => (u a).real Set.univ
  let X := fun b => center (z b)
  let A := fun a => center (u a)
  let B := fun a => center (q a)
  have hM := squareInt_of_kl hl (show klDiv (law lam n) (law lam n) ≠ ⊤ by simp)
  have hu : ∑ a,u a = law lam n := by rwa [Fintype.sum_prod_type] at hz
  have : ∀ a, IsFiniteMeasure (u a) := fun a => isFiniteMeasure_of_le _ (cell_le hu a)
  have : ∀ b, IsFiniteMeasure (z b) := fun b => isFiniteMeasure_of_le _ (cell_le hz b)
  have hqmass : ∀ a,q a Set.univ = u a Set.univ := by
    intro a
    rw [hq]
    simp [u]
  have : ∀ a, IsFiniteMeasure (q a) := fun a => ⟨by rw [hqmass]; finiteness⟩
  have hw : ∀ b,0 ≤ w b := fun _ => measureReal_nonneg
  have hv : ∀ a,0 ≤ v a := fun _ => measureReal_nonneg
  have hm : ∀ a, ∑ j,w (a,j) = v a := by
    intro a
    simp only [w,v,u,measureReal_def,FunLike.coe_sum,Finset.sum_apply,
      ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
  have hm' : ∀ a,(q a).real Set.univ = v a := by
    intro a
    rw [measureReal_def,hqmass]
    rfl

  have hc : ∀ a t, ∑ j,w (a,j) * X (a,j) t i = v a * A a t i := by
    intro a t
    have hi : ∀ j, Integrable (fun x => x t i) (z (a,j)) := fun j =>
      ((memLp_two_iff_integrable_sq (by apply Measurable.aestronglyMeasurable;unfold Word;fun_prop)).mpr
        ((hM.mono (cell_le hz (a,j))) t i)).integrable (by norm_num)
    unfold w X v A
    simp_rw [← center_mass]
    exact (integral_finsetSum_measure (fun j _ => hi j)).symm
  have hd : ∀ a t, ∑ j,w (a,j) * y (a,j) t i = v a * B a t i := by
    intro a t
    unfold B
    rw [← hm',← center_mass,hq,integral_finsetSum_measure
      (fun j _ => (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _))]
    simp only [integral_smul_measure,integral_dirac,smul_eq_mul,w,measureReal_def]
  let X' := fun b => X b-A b.1
  let Y' := fun b => y b-B b.1
  have hX : weighted w X' i = U i - E i := by
    have h1 := decomposition hM z hz i
    have h2 := decomposition hM u hu i
    change _ = E i + weighted w X i at h1
    change _ = U i + weighted v A i at h2
    have he : weighted w X i = weighted v A i + weighted w X' i :=
      nested_energy w v X A i hm hc
    linarith
  have hY : weighted w Y' i = V i := by
    unfold weighted V avgError
    rw [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = ∫ x, err i (B a) x ∂q a
    rw [hq,integral_finsetSum_measure
      (fun j _ => (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _))]
    simp only [integral_smul_measure,integral_dirac,smul_eq_mul,w,measureReal_def]
    rfl
  have heq : weighted w (X-y) i =
      weighted v (A-B) i + weighted w (X'-Y') i := by
    have hlin : ∀ a t, ∑ j,w (a,j) * (X-y) (a,j) t i = v a * (A-B) a t i := by
      intro a t
      simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,hc,hd]
    rw [nested_energy w v (X-y) (A-B) i hm hlin]
    have hs : (fun b => (X-y) b-(A-B) b.1) = X'-Y' := by
      funext b t j
      simp only [Pi.sub_apply,X',Y']
      ring
    rw [hs]
  have hcost : avgError z y i = E i + weighted w (X-y) i := by
    unfold E avgError weighted
    rw [← add_div,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => pythagoras (hM.mono (cell_le hz b)) i (y b)
  have hb : between q i = weighted v B i := by
    unfold between weighted B
    simp_rw [hm']
  have hBE : between u i = weighted v A i := rfl
  have hxy := weighted_reverse w hw X' Y' i
  rw [hX,hY] at hxy
  refine ⟨sub_nonneg.mp (hX ▸ (show 0 ≤ weighted w X' i from
    div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (hw b)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))),?_⟩
  rw [hb,hBE,hcost,heq,add_assoc]
  exact add_le_add le_rfl (add_le_add (weighted_reverse v hv A B i) hxy)

private lemma vector_w2_extract {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    {R Rc Rd : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) :
    ∀ (n : ℕ) (C : GeneralCode (Fin d → ℝ) (n + 1) R Rc (Rd : ℝ)) (Dn Pn : ℝ),
    C.distortion (vecGaussMeasure lam) sqEuclidDist ≤ (Dn : EReal) →
    Transport lam (C.outputMeasure (vecGaussMeasure lam)) Pn →
    ∃ r s t x0 y0 y1 z0 z1 z2 : Fin d → ℝ,
      (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ t i) ∧
      (∑ i, r i ≤ R) ∧ (∑ i, s i ≤ R + Rc) ∧ (∑ i, t i ≤ Rd) ∧
      (∀ i, 0 ≤ x0 i) ∧ (∀ i, 0 ≤ y0 i) ∧ (∀ i, 0 ≤ y1 i) ∧
      (∀ i, 0 ≤ z0 i) ∧ (∀ i, 0 ≤ z1 i) ∧
      (∀ i, x0 i ≤ w2A (lam i) (r i)) ∧
      (∀ i, z0 i ≤ w2B (lam i) (s i)) ∧
      (∀ i, lam i * (2 : ℝ) ^ (-(2 * (s i + t i))) ≤ (z2 i) ^ 2) ∧
      (∀ i, (z0 i) ^ 2 + (z1 i) ^ 2 + (z2 i) ^ 2 = lam i) ∧
      (∑ i, (lam i - (x0 i) ^ 2 + (x0 i - y0 i) ^ 2 + (y1 i) ^ 2) ≤ Dn) ∧
      (∑ i, ((z2 i) ^ 2 + (z0 i - y0 i) ^ 2 + (z1 i - y1 i) ^ 2) ≤ Pn) := by
  intro m C D P hD hP
  let N := m+1
  have hn : 0 < N := Nat.succ_pos m
  let K := floorPow2 N Rc
  let L := floorPow2 N Rd
  let μ := vecGaussMeasure lam
  let Q := C.outputMeasure μ
  let A := Fin C.M × Fin K
  have : IsProbabilityMeasure Q := C.isProbabilityMeasure_outputMeasure _ hRc
  obtain ⟨f,hf⟩ := C.hRd Rd rfl hRd
  have hL : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast (floorPow2_pos N hRd).ne'
  have hQi : SquareInt Q := by
    intro t i
    unfold Q GeneralCode.outputMeasure
    refine integrable_finsetSum_measure.mpr fun a _ => integrable_finsetSum_measure.mpr fun k _ => ?_
    have hfin : C.msgSeedProb μ a k ≠ ⊤ := by
      have hh := C.sum_msgSeedProb μ hRc
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [← hh]
        exact (Finset.single_le_sum (f := fun j => C.msgSeedProb μ a j)
          (fun _ _ => bot_le) (Finset.mem_univ k)).trans
            (Finset.single_le_sum (f := fun b => ∑ j,C.msgSeedProb μ b j)
              (fun _ _ => bot_le) (Finset.mem_univ a)))
    rw [hf]
    exact ((integrable_finsetSum_measure.mpr fun j _ => integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr hL)).smul_measure hfin
  obtain ⟨p,q,hp,hk,hq,hqp,hcost⟩ := extract_cells C hl hn hRc hQi hD
  let w := fun b : A × Fin L => p b.1 Set.univ * (L:ℝ≥0∞)⁻¹
  let y := fun b : A × Fin L => f (b.1.1,b.1.2,b.2)
  have hat : ∀ a, q a = ∑ j, w (a,j) • Measure.dirac (y (a,j)) := by
    rintro ⟨a,k⟩
    rw [hqp,hf]
    simp only [Finset.smul_sum,smul_smul]
    rfl
  have hQ : ∑ b,w b • Measure.dirac (y b) = Q := by
    rw [Fintype.sum_prod_type]
    simp_rw [← hat]
    exact hq
  obtain ⟨z,hz,hm,hP'⟩ := lift_transport hl hn hP w y hQ
  let u := fun a => ∑ j,z (a,j)
  have hs : ∑ a,u a = law lam N := by rwa [Fintype.sum_prod_type] at hz
  have hnest := nested_variance hl hn z hz y q (by simp_rw [hm];exact hat)
  let U := avgError u (fun a => center (u a))
  let E := avgError z (fun a => center (z a))
  let V := avgError q (fun a => center (q a))
  let F := avgError p (fun a => center (p a))
  have hM := squareInt_of_kl hl (show klDiv (law lam N) (law lam N) ≠ ⊤ by simp)
  have hX : ∀ i, lam i = F i + between p i := by
    intro i
    rw [← power_law hn hl i]
    exact decomposition hM p hp i
  have hZ : ∀ i, lam i = U i + between u i := by
    intro i
    rw [← power_law hn hl i]
    exact decomposition hM u hs i
  have hY : ∀ i, avgPower Q i = V i + between q i := decomposition hQi q hq
  have hMcard : (C.M : ℝ) ≤ 2^((N:ℝ)*R) :=
    (Nat.cast_le.mpr C.hM_le).trans (floorPow2_le N hR)
  have hA : (Fintype.card A : ℝ) ≤ 2^((N:ℝ)*(R+Rc)) := by
    unfold A
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,
      mul_add,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hMcard (floorPow2_le N hRc) (by positivity) (by positivity)
  have hB : (Fintype.card (A × Fin L) : ℝ) ≤ 2^((N:ℝ)*(R+Rc+Rd)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
      mul_add,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hA (floorPow2_le N hRd) (by positivity) (by positivity)
  obtain ⟨hF,hr⟩ := seed_budget hn (floorPow2_pos N hRc) hl hMcard p hp hk (fun a => center (p a))
  obtain ⟨hU,ha⟩ := gaussian_budget hl hn hA u hs
  obtain ⟨hE,hb⟩ := gaussian_budget hl hn hB z hz
  change ∀ i, 0 < F i at hF
  change ∀ i, 0 < U i at hU
  change ∀ i, 0 < E i at hE
  let r := fun i => rate (lam i) (F i)
  let a := fun i => rate (lam i) (U i)
  let b := fun i => rate (lam i) (E i)
  have hEU : ∀ i, E i ≤ U i := fun i => (hnest i).1
  have hr0 : ∀ i,0 ≤ r i := fun i => rate_nonneg (hF i)
    ((le_add_of_nonneg_right (between_nonneg p i)).trans_eq (hX i).symm)
  have ha0 : ∀ i,0 ≤ a i := fun i => rate_nonneg (hU i)
    ((le_add_of_nonneg_right (between_nonneg u i)).trans_eq (hZ i).symm)
  have hab : ∀ i,a i ≤ b i := by
    intro i
    have hli := hl i
    have hui := hU i
    unfold a b rate log2
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hli.le (hE i) (hEU i)))
      (Real.log_pos one_lt_two).le) (by norm_num)
  obtain ⟨s,t,has,hs0,ht0,hst,hs',ht'⟩ := split_rates hRd ha0 hab ha hb
  have hV : ∀ i,0 ≤ V i := fun i => div_nonneg
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)
  refine ⟨r,s,t,fun i => Real.sqrt (between p i),fun i => Real.sqrt (between q i),
    fun i => Real.sqrt (V i),fun i => Real.sqrt (between u i),
    fun i => Real.sqrt (U i-E i),fun i => Real.sqrt (E i),
    hr0,hs0,ht0,hr,hs',ht',fun _ => Real.sqrt_nonneg _,fun _ => Real.sqrt_nonneg _,
    fun _ => Real.sqrt_nonneg _,fun _ => Real.sqrt_nonneg _,fun _ => Real.sqrt_nonneg _,
    ?_,?_,?_,?_,?_,?_⟩
  · intro i
    apply Real.sqrt_le_sqrt
    unfold r
    rw [mul_sub,mul_one,rate_identity (hl i) (hF i)]
    linarith [hX i]
  · intro i
    apply Real.sqrt_le_sqrt
    rw [mul_sub,mul_one]
    have hlt := mul_le_mul_of_nonneg_left (rpow_neg_two_anti (has i)) (hl i).le
    unfold a at hlt
    rw [rate_identity (hl i) (hU i)] at hlt
    linarith [hZ i]
  · intro i
    rw [hst,Real.sq_sqrt (hE i).le]
    exact (rate_identity (hl i) (hE i)).le
  · intro i
    rw [Real.sq_sqrt (between_nonneg _ _),Real.sq_sqrt (sub_nonneg.mpr (hEU i)),
      Real.sq_sqrt (hE i).le]
    linarith [hZ i]
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) hcost
    rw [sub_sq, Real.sq_sqrt (between_nonneg p i),Real.sq_sqrt (between_nonneg q i),
      Real.sq_sqrt (hV i)]
    change _ ≤ lam i + avgPower Q i - _
    linarith [hY i]
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) hP'
    rw [Real.sq_sqrt (hE i).le]
    exact (hnest i).2

/-- Any finite private seed code satisfies the required vector projection
bounds. Only the existence of the optimal Gaussian transport is assumed. -/
theorem vector_w2_bridge {lam : Fin d → ℝ} (hl : ∀ i, 0 < lam i)
    {R Rc Rd : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hopt : CitedOptimalCoupling (vecGaussMeasure lam)) :
    GaussW2CodeConverseBridge lam R Rc Rd := by
  constructor
  intro m C D P hD hP
  have : IsProbabilityMeasure (C.outputMeasure (vecGaussMeasure lam)) :=
    C.isProbabilityMeasure_outputMeasure _ hRc
  exact vector_w2_extract hl hR hRc hRd m C D P hD
    (hopt.exists_optimal _ (Nat.succ_pos m) _ P hP)

/-- Strictly approximate transport suffices because the operational
constraints are limits. No optimal coupling assumption is used. -/
theorem gaussian_w2_given_synthesis {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i)
    {R Rc Rd P : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hAch : GaussW2CodebookAchievability lam R Rc Rd P) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R Rc (Rd : ℝ) P =
      gaussW2Formula lam R Rc Rd P ∧
    (generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R Rc (Rd : ℝ) P ≠ ⊤ ↔
      gaussDR lam (R + Rc + Rd) ≤ P) := by
  have heq : generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R Rc (Rd : ℝ) P =
      gaussW2Formula lam R Rc Rd P := by
    apply le_antisymm
    · by_cases hfeas : gaussDR lam (R + Rc + Rd) ≤ P
      · obtain ⟨r, s, t, hmem, hval⟩ := w2OptVal_attained hlam hR hRc hRd hfeas
        rw [hval]
        exact sInf_le ⟨w2Obj lam r s t P, rfl, hAch.achieve_triple r s t hmem⟩
      · push Not at hfeas
        rw [(w2OptVal_eq_top_iff hlam hR hRc hRd).mpr hfeas]
        exact le_top
    · refine le_sInf ?_
      rintro x ⟨D, rfl, ⟨C, hD_ls, hP_ls⟩⟩
      have hseq : ∀ k : ℕ, ∃ q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ),
          w2Feasible lam R Rc Rd (P + 1 / ((k + 1 : ℕ) : ℝ)) q.1 q.2.1 q.2.2 ∧
          w2Obj lam q.1 q.2.1 q.2.2 (P + 1 / ((k + 1 : ℕ) : ℝ)) ≤ D + 1 / ((k + 1 : ℕ) : ℝ) := fun k => by
        have hk_pos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        have hev := (eventually_le_of_limsup_le hk_pos hD_ls).and (eventually_le_of_limsup_le (half_pos hk_pos) hP_ls)
        obtain ⟨n, hDn, hPn⟩ := hev.exists
        have hstrict := hPn.trans_lt (EReal.coe_lt_coe_iff.mpr
          (show P + 1 / ((k + 1 : ℕ) : ℝ) / 2 < P + 1 / ((k + 1 : ℕ) : ℝ) by linarith))
        unfold generalPerW2 at hstrict
        obtain ⟨_,⟨π,hcouple,rfl⟩,hcost⟩ := sInf_lt_iff.mp hstrict
        obtain ⟨r, s, t, x0, y0, y1, z0, z1, z2, hr, hs, ht, hrS, hsS, htS,
          hx0, hy0, hy1, hz0, hz1, hx0_le, hz0_le, hz2_ge, hvarz, hDn_ge, hPn_ge⟩ :=
          vector_w2_extract hlam hR hRc hRd n (C n) (D + 1 / ((k + 1 : ℕ) : ℝ)) (P + 1 / ((k + 1 : ℕ) : ℝ)) hDn ⟨π,hcouple,hcost.le⟩
        exact ⟨(r, s, t), gauss_w2_L2_projection_converse hlam hr hs ht hrS hsS htS
          hx0 hy0 hy1 hz0 hz1 hx0_le hz0_le hz2_ge hvarz hDn_ge hPn_ge⟩
      let qn : ℕ → (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) := fun k => (hseq k).choose
      have hlim_D : limsup (fun k => ((D + 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal)) atTop ≤ (D : EReal) :=
        limsup_coe_le_of_tendsto (Eventually.of_forall fun _ => le_rfl) (by
          have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
          simpa using tendsto_const_nhds.add h)
      have hlim_P : limsup (fun k => ((P + 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal)) atTop ≤ (P : EReal) :=
        limsup_coe_le_of_tendsto (Eventually.of_forall fun _ => le_rfl) (by
          have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
          simpa using tendsto_const_nhds.add h)
      exact gauss_w2_converse_limit hlam hR hRc hRd qn
        (fun k => D + 1 / ((k + 1 : ℕ) : ℝ)) (fun k => P + 1 / ((k + 1 : ℕ) : ℝ))
        (Eventually.of_forall fun k => (hseq k).choose_spec.1)
        (Eventually.of_forall fun k => (hseq k).choose_spec.2) hlim_D hlim_P
  refine ⟨heq, ?_⟩
  rw [heq, ne_eq, w2OptVal_eq_top_iff hlam hR hRc hRd, not_lt]

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.GaussianList
