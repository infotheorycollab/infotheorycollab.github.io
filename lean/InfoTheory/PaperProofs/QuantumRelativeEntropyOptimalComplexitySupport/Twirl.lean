module
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Analytic.Constructions
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Recovery
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Module

/-! Unitary covariance supplies the right-linearity used in the universal
purification channel. Analytic continuation avoids a Schur decomposition. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Recovery
open Matrix Finset NormedSpace Filter
open scoped Matrix Kronecker Topology Matrix.Norms.L2Operator

lemma extend_unitaries {B : Type*} [CStarAlgebra B] {f g : B → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (h : ∀ u ∈ unitary B, f u = g u) : f=g := by
  have hExp (X : B) : f (exp X) = g (exp X) := by
    let S := (2⁻¹:ℂ) • (X - star X)
    let T := (-Complex.I/2) • (X + star X)
    have hs : star S = -S := by
      simp only [S,star_smul,star_sub,star_star,Complex.star_def,map_inv₀,map_ofNat]
      module
    have ht : star T = -T := by
      simp only [T,star_smul,star_add,star_star,Complex.star_def,map_div₀,map_neg,
        Complex.conj_I,map_ofNat]
      module
    let F (z : ℂ) := exp (S+z • T)
    have ha : AnalyticOnNhd ℂ F Set.univ := by
      intro z _
      exact (exp_analytic (𝕂:=ℂ) (S+z • T)).comp (f:=fun w : ℂ => S+w • T)
        (show AnalyticAt ℂ (fun w : ℂ => S+w • T) z from analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    have hh : f ∘ F = g ∘ F := by
      apply AnalyticOnNhd.eq_of_frequently_eq (z₀:=(0:ℂ))
        (hf.comp ha (Set.mapsTo_univ _ _)) (hg.comp ha (Set.mapsTo_univ _ _))
      have hr : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
            (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
        · exact eventually_mem_nhdsWithin.mono fun x hx => by simpa using hx
      apply hr.frequently
      apply Eventually.frequently
      apply Eventually.of_forall
      intro t
      apply h
      let +nondep : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
      apply exp_mem_unitary_of_mem_skewAdjoint
      rw [skewAdjoint.mem_iff,star_add,hs,star_smul,ht,Complex.star_def,
        Complex.conj_ofReal,smul_neg,neg_add]
    have hI : F Complex.I = exp X := by
      unfold F S T
      congr 1
      match_scalars <;> simp [div_eq_mul_inv,← mul_assoc,Complex.I_mul_I] <;> ring
    simpa only [Function.comp_apply,hI] using congrFun hh Complex.I
  have hmap : map exp (𝓝 (0:B)) = 𝓝 (exp (0:B)) :=
    (hasStrictFDerivAt_exp_zero (𝕂:=ℂ) (𝔸:=B)).map_nhds_eq_of_surj (by exact LinearMap.range_eq_top.mpr (fun x => ⟨x,rfl⟩))
  apply hf.eq_of_eventuallyEq hg (z₀:=exp (0:B))
  rw [Filter.EventuallyEq,← hmap, Filter.eventually_map]
  exact Eventually.of_forall hExp

variable {D E H : Type} [Fintype D] [Fintype E] [Fintype H]
  [DecidableEq D] [DecidableEq E] [DecidableEq H] {m : ℕ}
abbrev Hist (m : ℕ) (D : Type) := Fin m → D
def power (m : ℕ) (X : Matrix D E ℂ) : Matrix (Hist m D) (Hist m E) ℂ :=
  Matrix.of fun i j => ∏ k, X (i k) (j k)

omit [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H] [DecidableEq E] in
lemma power_mul (m : ℕ) (X : Matrix D E ℂ) (Y : Matrix E H ℂ) :
    power m (X*Y) = power m X * power m Y := by
  ext i j
  simp only [power,Matrix.of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun x _ => prod_mul_distrib

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
lemma power_adj (m : ℕ) (X : Matrix D E ℂ) :
    power m Xᴴ = (power m X)ᴴ := by
  ext i j
  simp [power]

omit [Fintype D] in
lemma power_one (m : ℕ) : power m (1:Op D) = 1 := by
  ext i j
  by_cases h : i=j
  · simp [power,h,Matrix.one_apply]
  rw [Matrix.one_apply,ite_eq_right h]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ k) (by simp [hk])

lemma analytic_entry (i j : E) (x : Op E) : AnalyticAt ℂ (fun y : Op E => y i j) x := by
  let l : Op E →ₗ[ℂ] ℂ := {toFun := fun y => y i j, map_add' := by intros;rfl,
                           map_smul' := by intros;rfl}
  exact l.toContinuousLinearMap.analyticAt x

lemma power_extend {A : Joint D (Hist m E)}
    (h : ∀ U ∈ unitary (Op E), A*R D (power m U)=R D (power m U)*A) (X : Op E) :
    A*R D (power m X)=R D (power m X)*A := by
  ext i j
  let f := fun x : Op E => (A*R D (power m x)) i j
  let g := fun x : Op E => (R D (power m x)*A) i j
  have ha (s t : Hist m E × D) (x : Op E) :
      AnalyticAt ℂ (fun y => R D (power m y) s t) x := by
    rcases s with ⟨s,a⟩
    rcases t with ⟨t,b⟩
    simp only [R,power,kronecker_apply,transpose_apply,Matrix.of_apply]
    apply AnalyticAt.mul _ analyticAt_const
    exact univ.analyticAt_fun_prod fun k _ => analytic_entry _ _ x
  have hf : AnalyticOnNhd ℂ f Set.univ := by
    intro x _
    simp only [f,Matrix.mul_apply]
    exact univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (ha _ _ _)
  have hg : AnalyticOnNhd ℂ g Set.univ := by
    intro x _
    simp only [g,Matrix.mul_apply]
    exact univ.analyticAt_fun_sum fun i _ => (ha _ _ _).mul analyticAt_const
  exact congrFun (extend_unitaries hf hg (fun u hu => by simp [f,g,h u hu])) X

abbrev PowMat (m : ℕ) (D E : Type) := Matrix (Hist m D) (Hist m E) ℂ
abbrev Space (m : ℕ) (D E : Type) := Joint (Hist m D) (Hist m E)
def words (m : ℕ) (D E : Type) : Submodule ℂ (PowMat m D E) :=
  Submodule.span ℂ (Set.range (power m : Matrix D E ℂ → _))

lemma product_right {A : Joint H (Hist m E)}
    (h : ∀ X : Op E, A*R H (power m X)=R H (power m X)*A)
    {Y Z : PowMat m D E} (hy : Y ∈ words m D E) (hz : Z ∈ words m D E) :
    A*R H (Yᴴ*Z)=R H (Yᴴ*Z)*A := by
  unfold words at hy hz
  induction hy,hz using Submodule.span_induction₂ with
  | mem_mem _ _ hx hy =>
    obtain ⟨X,rfl⟩ := hx
    obtain ⟨Y,rfl⟩ := hy
    rw [← power_adj,← power_mul]
    exact h _
  | zero_left | zero_right => simp [R]
  | add_left _ _ _ _ _ _ ih jh | add_right _ _ _ _ _ _ ih jh =>
    simp only [R,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,
      transpose_add,add_kronecker] at *
    rw [ih,jh]
  | smul_left _ _ _ _ _ ih | smul_right _ _ _ _ _ ih =>
    simp only [R,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      transpose_smul,smul_kronecker] at *
    rw [ih]

omit [DecidableEq D] [DecidableEq E] in
lemma words_right {X : PowMat m D E} (hx : X ∈ words m D E) (Y : Op E) :
    X*power m Y ∈ words m D E := by
  unfold words at *
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨U,rfl⟩ := h
    rw [← power_mul]
    exact Submodule.subset_span ⟨_,rfl⟩
  | zero => simp
  | add _ _ _ _ h k => rw [Matrix.add_mul]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h

def flatten : Matrix D E ℂ →ₗ[ℂ] EuclideanSpace ℂ (E × D) where
  toFun X := WithLp.toLp 2 X.vec
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def proj (m : ℕ) (D E : Type) [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] :
    Space m D E :=
  toEuclideanLin.symm (((words m D E).map flatten).starProjection.toLinearMap)

lemma proj_adj : star (proj m D E)=proj m D E := by
  apply isSymmetric_toEuclideanLin_iff.mp
  rw [proj,LinearEquiv.apply_symm_apply]
  exact Submodule.starProjection_isSymmetric _

lemma proj_vec (X : PowMat m D E) :
    proj m D E *ᵥ X.vec = X.vec ↔ X ∈ words m D E := by
  have hi : Function.Injective (flatten (D:=Hist m D) (E:=Hist m E)) := by
    intro x y h
    exact vec_inj.mp (congrArg (WithLp.ofLp) h)
  have hc : toEuclideanLin (proj m D E) (flatten X) = flatten X ↔ X ∈ words m D E := by
    rw [proj,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe,
      Submodule.starProjection_eq_self_iff]
    constructor
    · rintro ⟨Y,hy,he⟩
      rwa [← hi he]
    · exact fun h => ⟨_,h,rfl⟩
  change WithLp.toLp 2 (proj m D E *ᵥ X.vec) = WithLp.toLp 2 X.vec ↔ _ at hc
  rw [← hc]
  exact WithLp.toLp_injective 2 |>.eq_iff |>.symm

lemma proj_slice (s : Hist m E × Hist m D) : slice (proj m D E) s ∈ words m D E := by
  have hi : flatten (slice (proj m D E) s) ∈ (words m D E).map flatten := by
    let b : EuclideanSpace ℂ (Hist m E × Hist m D) := WithLp.toLp 2 (Pi.single s 1)
    have he : flatten (slice (proj m D E) s) = toEuclideanLin (proj m D E) b := by
      change WithLp.toLp 2 ((proj m D E).col s) = WithLp.toLp 2 (proj m D E *ᵥ Pi.single s 1)
      rw [mulVec_single_one]
    rw [he,proj,LinearEquiv.apply_symm_apply]
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨X,hx,he⟩ := hi
  have heq : X = slice (proj m D E) s := vec_inj.mp (congrArg WithLp.ofLp he)
  rw [← heq]
  exact hx

lemma proj_col (s : Hist m E × Hist m D) :
    proj m D E *ᵥ (proj m D E).col s = (proj m D E).col s :=
  (proj_vec _).mpr (proj_slice s)

lemma proj_star : IsStarProjection (proj m D E) := by
  refine ⟨?_,proj_adj⟩
  apply Matrix.ext
  intro i j
  exact congrFun (proj_col j) i

lemma proj_right (Y : Op E) :
    proj m D E * R (Hist m D) (power m Y) * proj m D E =
      R (Hist m D) (power m Y) * proj m D E := by
  have ht (s : Hist m E × Hist m D) :
      (proj m D E * R (Hist m D) (power m Y) * proj m D E).col s =
        (R (Hist m D) (power m Y) * proj m D E).col s := by
    rw [Matrix.mul_assoc,col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,← vec_slice,right_vec]
    exact (proj_vec _).mpr (words_right (proj_slice _) Y)
  exact Matrix.ext fun i j => congrFun (ht j) i

lemma R_star (Y : Op E) : star (R D Y) = R D Yᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : j=l
  · simp [R,h]
  · simp [R,Matrix.one_apply,h,Ne.symm h]

lemma proj_linear : RightLinear (proj m D E) (proj m D E) := by
  intro i j
  apply product_right _ (proj_slice i) (proj_slice j)
  intro X
  have ht := congrArg star (proj_right (m:=m) (D:=D) Xᴴ)
  rw [star_mul,star_mul,star_mul,proj_adj,R_star,← power_adj,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,proj_right] at ht
  exact ht.symm

def pure (Y : Matrix D E ℂ) : Joint D E := vecMulVec Y.vec (star Y.vec)

omit [Fintype D] [DecidableEq D] [DecidableEq E] in
lemma marg_pure (Y : Matrix D E ℂ) : marg (pure Y) = Y*Yᴴ := by
  ext i j
  simp [marg,pure,Matrix.mul_apply,vecMulVec_apply,vec]

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
lemma pure_adj (Y : Matrix D E ℂ) : star (pure Y) = pure Y := by
  ext i j
  simp [pure,vecMulVec_apply,mul_comm]

lemma supported (X : Matrix D E ℂ) :
    pure (power m X) * proj m D E = pure (power m X) := by
  have h : proj m D E * pure (power m X) = pure (power m X) := by
    rw [pure,mul_vecMulVec,(proj_vec _).mpr (Submodule.subset_span ⟨X,rfl⟩)]
  have t := congrArg star h
  rwa [star_mul,proj_adj,pure_adj] at t

lemma pure_action (X : Matrix D E ℂ) (Y : Op E) :
    R D Y * pure X * star (R D Y) = pure (X*Y) := by
  have h : R D Y * pure X = vecMulVec (X*Y).vec (star X.vec) := by
    rw [pure,mul_vecMulVec,right_vec]
  have he : star (R D Y) = (R D Y)ᴴ := rfl
  rw [h,he,vecMulVec_mul,← Matrix.star_mulVec,right_vec,pure]

lemma R_mul (Y Z : Op E) : R D Y*R D Z=R D (Z*Y) := by
  rw [R,R,R,← mul_kronecker_mul,transpose_mul,one_mul]

lemma action_unitary (u : unitary (Op E)) :
    star (R (Hist m D) (power m u.val)) * R (Hist m D) (power m u.val) = 1 := by
  rw [R_star,R_mul,← power_adj,← power_mul,← star_eq_conjTranspose,u.property.2,
    power_one,R,transpose_one,one_kronecker_one]

open MeasureTheory MeasureTheory.Measure
abbrev GroupE (E : Type) [Fintype E] [DecidableEq E] := unitary (Op E)

variable [Nonempty E]

local instance compact_unitaries : CompactSpace (GroupE E) := by
  apply isCompact_iff_compactSpace.mp
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_unitary, (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : Op E) 1)).subset ?_⟩
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary hu]

local instance group_measurable : MeasurableSpace (GroupE E) := borel _
local instance group_borel : BorelSpace (GroupE E) := ⟨rfl⟩

def uniform (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] : Measure (GroupE E) :=
  haarMeasure ⟨⟨Set.univ,isCompact_univ⟩, by simp⟩

instance uniform_probability : IsProbabilityMeasure (uniform E) := by
  constructor
  unfold uniform
  exact haarMeasure_self (K₀:=⟨⟨(Set.univ : Set (GroupE E)),isCompact_univ⟩, by simp⟩)

instance uniform_invariant : IsMulLeftInvariant (uniform E) := by
  unfold uniform
  infer_instance

def sample (m : ℕ) (X : Matrix D E ℂ) (u : GroupE E) :=
  pure (power m (X * (u⁻¹).val))

def twirl (m : ℕ) (X : Matrix D E ℂ) : Space m D E :=
  ∫ u, sample m X u ∂uniform E

lemma sample_cont (m : ℕ) (X : Matrix D E ℂ) : Continuous (sample m X) := by
  apply continuous_matrix
  intro i j
  have hc : Continuous fun u : GroupE E => X*(u⁻¹).val :=
    continuous_const.matrix_mul (continuous_subtype_val.comp continuous_inv)
  simp only [sample,pure,vecMulVec_apply,Pi.star_apply,vec,power,Matrix.of_apply]
  exact (continuous_finsetProd _ fun _ _ => hc.matrix_elem _ _).mul
    (continuous_finsetProd _ fun _ _ => hc.matrix_elem _ _).star

lemma sample_int (m : ℕ) (X : Matrix D E ℂ) : Integrable (sample m X) (uniform E) :=
  (sample_cont m X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma twirl_adj (m : ℕ) (X : Matrix D E ℂ) : star (twirl m X) = twirl m X := by
  let l : Space m D E →ₗ[ℝ] Space m D E :=
    {toFun := star, map_add' := star_add, map_smul' := fun r x => by simp [star_smul]}
  have h := (l.toContinuousLinearMap.integral_comp_comm (sample_int m X)).symm
  change star (twirl m X) = ∫ u, star (sample m X u) ∂uniform E at h
  simpa only [sample,pure_adj,twirl] using h

lemma twirl_support (m : ℕ) (X : Matrix D E ℂ) : twirl m X * proj m D E = twirl m X := by
  rw [twirl,← integral_mul_const_of_integrable (sample_int m X)]
  simp only [sample,supported]

lemma twirl_marg (m : ℕ) (X : Matrix D E ℂ) :
    marg (twirl m X) = power m (X*Xᴴ) := by
  let l : Space m D E →ₗ[ℝ] Op (Hist m D) :=
    {toFun := marg
     map_add' := fun A B => by ext; simp [marg,sum_add_distrib]
     map_smul' := fun r A => by ext; simp [marg,Finset.smul_sum]}
  have h := (l.toContinuousLinearMap.integral_comp_comm (sample_int m X)).symm
  change marg (twirl m X) = ∫ u, marg (sample m X u) ∂uniform E at h
  have he (u : GroupE E) : marg (sample m X u) = power m (X*Xᴴ) := by
    rw [sample,marg_pure,← power_adj,← power_mul,conjTranspose_mul,← star_eq_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc (u⁻¹).val,(u⁻¹).property.2,Matrix.one_mul]
  rw [h]
  simp_rw [he]
  simp

lemma sample_cov (m : ℕ) (X : Matrix D E ℂ) (u v : GroupE E) :
    let T := R (Hist m D) (power m v.val)
    T*sample m X u*star T = sample m X (v⁻¹*u) := by
  intro T
  unfold T sample
  rw [pure_action,← power_mul,Matrix.mul_assoc,_root_.mul_inv_rev,inv_inv]
  rfl

lemma twirl_commutes (m : ℕ) (X : Matrix D E ℂ) (v : GroupE E) :
    let T := R (Hist m D) (power m v.val)
    twirl m X*T=T*twirl m X := by
  intro T
  have hh (u : GroupE E) : sample m X (v⁻¹*u)*T = T*sample m X u := by
    rw [← sample_cov m X u v]
    change T * _ * star T * T = T * _
    rw [Matrix.mul_assoc,show star T*T=1 from action_unitary _,mul_one]
  rw [twirl,← integral_mul_const_of_integrable (sample_int m X),
    ← integral_const_mul_of_integrable (sample_int m X)]
  calc
    _ = ∫ u, sample m X (v⁻¹*u)*T ∂uniform E :=
      (integral_mul_left_eq_self (μ:=uniform E) (fun u => sample m X u*T) v⁻¹).symm
    _ = _ := by simp_rw [hh]

lemma twirl_linear (m : ℕ) (X : Matrix D E ℂ) :
    RightLinear (twirl m X) (proj m D E) := by
  intro i j
  apply product_right _ (proj_slice i) (proj_slice j)
  exact power_extend fun u hu => twirl_commutes m X ⟨u,hu⟩

/-- The channel depends only on the two dimensions and copy count.
For every factor X of the input state, the output is the average of
m copies of one common purification, with a single Haar environment. -/
theorem universal_purification (m : ℕ) (D E : Type) [Fintype D] [Fintype E]
    [DecidableEq D] [DecidableEq E] [Nonempty E] :
    ∃ K : Option (Hist m E) → Matrix (Hist m E × Hist m D) (Hist m D) ℂ,
      (∑ i, (K i)ᴴ*K i) = 1 ∧
      ∀ X : Matrix D E ℂ, ∑ i, K i * power m (X*Xᴴ) * (K i)ᴴ = twirl m X := by
  let e : Hist m E := fun _ => Classical.arbitrary E
  refine ⟨kraus (proj m D E) e,trace_preserving proj_star proj_linear _,fun X => ?_⟩
  rw [← twirl_marg]
  exact channel proj_star proj_linear _ (twirl_support m X) (twirl_linear m X) (twirl_adj m X)

open scoped ComplexOrder
lemma rank_factor (E : Type) [Fintype E] [DecidableEq E] {ρ : Op D} (hp : ρ.PosSemidef)
    (hr : ρ.rank ≤ Fintype.card E) : ∃ X : Matrix D E ℂ, X*Xᴴ=ρ := by
  let e := hp.1.eigenvalues
  have hs : Fintype.card {i // e i ≠ 0} ≤ Fintype.card E := by
    rwa [hp.1.rank_eq_card_non_zero_eigs] at hr
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hs
  let M : Matrix D E ℂ := Matrix.of fun i k =>
    if h : e i ≠ 0 then if f ⟨i,h⟩ = k then (Real.sqrt (e i):ℂ) else 0 else 0
  have he : M*Mᴴ = diagonal (RCLike.ofReal ∘ e) := by
    ext i j
    by_cases hi : e i = 0
    · by_cases h : i = j
      · subst j; simp [M,Matrix.mul_apply,hi]
      · simp [M,Matrix.mul_apply,hi,diagonal_apply,h]
    by_cases hj : e j = 0
    · have hn : i ≠ j := by rintro rfl; contradiction
      simp [M,Matrix.mul_apply,hj,hi,diagonal_apply,hn]
    by_cases hij : i=j
    · subst j
      have hn : 0 ≤ e i := hp.eigenvalues_nonneg i
      simp [M,Matrix.mul_apply,hi,← Complex.ofReal_mul,Real.mul_self_sqrt hn]
    have hn : f ⟨j,hj⟩ ≠ f ⟨i,hi⟩ := fun h => hij (congrArg Subtype.val (f.injective h)).symm
    simp [M,Matrix.mul_apply,hi,hj,diagonal_apply,hij,hn]
  refine ⟨hp.1.eigenvectorUnitary.val * M,?_⟩
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ M,he]
  exact hp.1.spectral_theorem.symm

theorem rank_purification (m : ℕ) (D E : Type) [Fintype D] [Fintype E]
    [DecidableEq D] [DecidableEq E] [Nonempty E] :
    ∃ K : Option (Hist m E) → Matrix (Hist m E × Hist m D) (Hist m D) ℂ,
      (∑ i, (K i)ᴴ*K i) = 1 ∧
      ∀ ρ : Op D, ρ.PosSemidef → ρ.rank ≤ Fintype.card E →
        ∃ X : Matrix D E ℂ, X*Xᴴ=ρ ∧
          ∑ i, K i * power m ρ * (K i)ᴴ = twirl m X := by
  obtain ⟨K,hk,h⟩ := universal_purification m D E
  refine ⟨K,hk,fun ρ hp hr => ?_⟩
  obtain ⟨X,hX⟩ := rank_factor E hp hr
  exact ⟨X,hX,by rw [← hX,h]⟩

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Recovery
end
