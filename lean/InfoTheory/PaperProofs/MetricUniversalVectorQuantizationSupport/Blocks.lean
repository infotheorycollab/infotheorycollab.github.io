module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Reserve
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
noncomputable section

/-! ## Blocks -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
variable {n m : ℕ} {C : Finset (Space n)} {D : Finset (Space m)} {r : ℝ}

def source (μ : Measure ℝ) (n : ℕ) := Measure.pi fun _ : Fin n => μ
instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (source μ n) := by unfold source;infer_instance
def memoryless (μ : Measure ℝ) (r : ℝ) (n : ℕ) := oracle (source μ n) r 1

def concat (z : Vec n × Vec m) : Vec (n+m) :=
  fun i => Sum.elim z.1 z.2 (finSumFinEquiv.symm i)
def pair (z : Space n × Space m) := toLp 2 (concat (ofLp z.1,ofLp z.2))
def book (C : Finset (Space n)) (D : Finset (Space m)) : Finset (Space (n+m)) := by
  classical
  exact (C ×ˢ D).image pair

theorem present (hc : C.Nonempty) (hd : D.Nonempty) : (book C D).Nonempty := by
  classical
  exact (hc.product hd).image _

theorem cost (hc : (C.card:ℝ) ≤ (2:ℝ)^(n*r)) (hd : (D.card:ℝ) ≤ (2:ℝ)^(m*r)) :
    ((book C D).card:ℝ) ≤ (2:ℝ)^(((n+m:ℕ):ℝ)*r) := by
  classical
  rw [Nat.cast_add,add_mul,Real.rpow_add (by norm_num)]
  refine le_trans ?_ (mul_le_mul hc hd (Nat.cast_nonneg _) (by positivity))
  exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_product C D) :
    (book C D).card ≤ C.card*D.card)

theorem join (z : Vec n × Vec m) (u : Space n × Space m) :
    loss 1 (concat z) (pair u) = loss 1 z.1 u.1 + loss 1 z.2 u.2 := by
  unfold loss
  rw [←Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  simp [concat,pair]

theorem combine (hc : C.Nonempty) (hd : D.Nonempty) (z : Vec n × Vec m) :
    nearest 1 (unit _) (present hc hd) (concat z) ≤
      nearest 1 (unit _) hc z.1+nearest 1 (unit _) hd z.2 := by
  classical
  obtain ⟨u,hu,he⟩ := Finset.exists_mem_eq_inf' hc (loss 1 z.1)
  obtain ⟨v,hv,hf⟩ := Finset.exists_mem_eq_inf' hd (loss 1 z.2)
  have hm : pair (u,v) ∈ book C D :=
    Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hu,hv⟩)
  refine (Finset.inf'_le (loss 1 (concat z)) hm).trans_eq ?_
  rw [join]
  exact congrArg₂ (·+·) he.symm hf.symm

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
theorem pairing : MeasurePreserving (concat (n:=n) (m:=m))
    ((source μ n).prod (source μ m)) (source μ (n+m)) := by
  have h := (measurePreserving_arrowCongr' (fun _ => μ)
    (fun _ : Fin (n+m) => μ) finSumFinEquiv (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id _)).comp
    (measurePreserving_sumPiEquivProdPi_symm (X:=fun _ : Fin n ⊕ Fin m => ℝ) (fun _ => μ))
  exact h

theorem integrable (hi : Integrable (fun w : ℝ => w^2) μ) (hc : C.Nonempty) :
    Integrable (nearest 1 (unit n) hc) (source μ n) := by
  obtain ⟨v,hv⟩ := hc
  have hg (i : Fin n) : Integrable (fun w : Vec n => 2*(w i)^2+2*(v i)^2) (source μ n) :=
    (((measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable hi).const_mul
      2).add (integrable_const _)
  refine (integrable_finsetSum Finset.univ (fun i _ => hg i)).mono'
    (nearest_cont _ _ _).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (min_nonneg (x:=1) (C:=C) (fun _ => zero_le_one) (unit n) ⟨v,hv⟩ _)]
  refine (Finset.inf'_le (loss 1 w) hv).trans ?_
  exact Finset.sum_le_sum fun i _ => by simp;nlinarith [sq_nonneg (w i+v i)]

omit [IsProbabilityMeasure μ] in
theorem iid_risk (h : C.Nonempty) :
    (n:ℝ)*risk (source μ n) 1 (unit n) h =
      ∫ w, nearest 1 (unit n) h w ∂source μ n := by
  rw [risk,integral_div]
  by_cases hn : n=0
  · subst n
    have hz (w : Vec 0) : nearest 1 (unit 0) h w = 0 := by
      obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_inf' h (loss 1 w)
      exact hv.trans (by simp [loss])
    simp [hz]
  exact mul_div_cancel₀ _ (by exact_mod_cast hn)

theorem joint (hi : Integrable (fun w : ℝ => w^2) μ) (hc : C.Nonempty) (hd : D.Nonempty) :
    ((n+m:ℕ):ℝ)*risk (source μ (n+m)) 1 (unit _) (present hc hd) ≤
      n*risk (source μ n) 1 (unit _) hc + m*risk (source μ m) 1 (unit _) hd := by
  have hm := pairing (n:=n) (m:=m) μ
  rw [iid_risk,iid_risk,iid_risk]
  conv => lhs; rw [←hm.map_eq,integral_map hm.measurable.aemeasurable
    (nearest_cont _ _ _).aestronglyMeasurable]
  have h₁ := (measurePreserving_fst (μ:=source μ n) (ν:=source μ m)).integrable_comp_of_integrable (integrable μ hi hc)
  have h₂ := (measurePreserving_snd (μ:=source μ n) (ν:=source μ m)).integrable_comp_of_integrable (integrable μ hi hd)
  refine (integral_mono (hm.integrable_comp_of_integrable (integrable μ hi (present hc hd)))
    (h₁.add h₂) (combine hc hd)).trans_eq ?_
  erw [integral_add h₁ h₂]
  simp [integral_fun_fst,integral_fun_snd]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Limit -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
variable {n m : ℕ} {r ε : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem approximate (hr : 0 < r) (he : 0 < ε) (n : ℕ) :
    ∃ C : Finset (Space n), ∃ hC : C.Nonempty, (C.card:ℝ) ≤ (2:ℝ)^(n*r) ∧
      n*risk (source μ n) 1 (unit n) hC ≤ n*memoryless μ r n+ε := by
  have hx : 0 < ε/((n:ℝ)+1) := by positivity
  obtain ⟨z,⟨C,hC,hc,rfl⟩,hz⟩ := exists_lt_of_csInf_lt
    (Intrinsic.nonempty (source μ n) hr 1)
    (lt_add_of_pos_right _ hx)
  refine ⟨C,hC,hc,?_⟩
  have hh : (n:ℝ)*(ε/(n+1)) ≤ ε := by field_simp;linarith
  unfold memoryless oracle
  linarith [mul_le_mul_of_nonneg_left hz.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem subadditive (hi : Integrable (fun w : ℝ => w^2) μ) (hr : 0 < r) :
    Subadditive (fun n => n*memoryless μ r n) := by
  intro n m
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨C,hC,hc,hv⟩ := approximate μ hr (half_pos he) n
  obtain ⟨D,hD,hd,hw⟩ := approximate μ hr (half_pos he) m
  have ht := oracle_upper (ν:=source μ (n+m)) (fun _ => zero_le_one)
    (present hC hD) (cost hc hd)
  refine ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans (joint μ hi hC hD)).trans ?_
  linarith

def value (μ : Measure ℝ) (r : ℝ) := limUnder atTop (memoryless μ r)

theorem limit (hi : Integrable (fun w : ℝ => w^2) μ) (hr : 0 < r) :
    Tendsto (memoryless μ r) atTop (𝓝 (value μ r)) := by
  have hh := subadditive μ hi hr
  have hb : BddBelow (Set.range fun n : ℕ => (n:ℝ)*memoryless μ r n/n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    have hn : 0 ≤ memoryless μ r n := le_csInf (Intrinsic.nonempty _ hr _) (by
      rintro _ ⟨C,hC,_,rfl⟩
      exact integral_nonneg fun w => div_nonneg
        (min_nonneg (fun _ => zero_le_one) _ _ _) (Nat.cast_nonneg _))
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hn) (Nat.cast_nonneg _)
  have ht : Tendsto (memoryless μ r) atTop (𝓝 hh.lim) := by
    refine (hh.tendsto_lim hb).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hn)
  rwa [value,ht.limUnder_eq]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Random -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
variable {n N : ℕ} {r ε D p : ℝ} {μ ρ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

def dist (w z : Vec n) := ∑ i, (w i-z i)^2
def independent (ρ : Measure ℝ) (n N : ℕ) := Measure.pi fun _ : Fin N => source ρ n
instance (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (n N : ℕ) :
    IsProbabilityMeasure (independent ρ n N) := by unfold independent;infer_instance

theorem failure {E : Set (Vec n)} (hm : MeasurableSet E) (hp : p ≤ (source ρ n).real E) :
    (independent ρ n N).real {Z | ∀ j, Z j ∉ E} ≤ Real.exp (-p*N) := by
  have hh : {Z : Fin N → Vec n | ∀ j, Z j ∉ E} =
      Set.pi (Set.univ : Set (Fin N)) (fun _ => Eᶜ) := by ext;simp [Set.mem_pi]
  rw [hh,measureReal_def,independent,Measure.pi_pi]
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  change ((source ρ n).real Eᶜ)^N ≤ _
  have hb : (source ρ n).real Eᶜ ≤ Real.exp (-p) := by
    rw [measureReal_compl hm,probReal_univ]
    linarith [Real.add_one_le_exp (-p)]
  rw [mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ measureReal_nonneg hb _

theorem random (hn : 0 < (n:ℝ)) (hi : Integrable (fun w : ℝ => w^2) μ)
    (hD : 0 ≤ D) (hr : (N:ℝ)+1 ≤ (2:ℝ)^(n*r)) (he : Real.exp (-p*N) < ε)
    {S : Set ℝ} (hm : MeasurableSet S) (hs : ∀ᵐ w ∂μ, w ∈ S) (hb : ∀ w ∈ S, w^2 ≤ 3)
    (hp : ∀ w : Vec n, (∀ i, w i ∈ S) →
      p ≤ (source ρ n).real {z | dist w z ≤ n*D}) :
    memoryless μ r n ≤ D+3*ε := by
  classical
  let E := {z : (Fin N → Vec n) × Vec n | (∀ i, z.2 i ∈ S) ∧
    ∀ j, ¬dist z.2 (z.1 j) ≤ n*D}
  have hE : MeasurableSet E := by
    simp only [E,Set.ofPred_and,Set.ofPred_forall]
    apply MeasurableSet.inter
    · exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp measurable_snd) hm
    apply MeasurableSet.iInter
    intro j
    unfold dist
    exact (measurableSet_le (f:=fun z : (Fin N → Vec n) × Vec n => ∑ i, (z.2 i-z.1 j i)^2) (by fun_prop) measurable_const).compl
  obtain ⟨Z,hZ⟩ := choose_section (ν:=independent ρ n N) (source μ n) hE
    (Real.exp_pos _).le he (by
      intro w
      by_cases hx : ∀ i, w i ∈ S
      · refine le_trans (measureReal_mono ?_) (failure
          (N:=N) (measurableSet_le (by unfold dist;fun_prop) measurable_const) (hp w hx))
        exact fun _ hz => hz.2
      rw [show {Ω | (Ω,w) ∈ E} = ∅ from Set.eq_empty_of_forall_notMem fun _ hz => hx hz.1,
        measureReal_empty]
      exact (Real.exp_pos _).le)
  let C := insert (0:Space n) (Finset.univ.image fun j => toLp 2 (Z j))
  have h0 : (0:Space n) ∈ C := Finset.mem_insert_self _ _
  have hC : C.Nonempty := ⟨0,h0⟩
  have hc : (C.card:ℝ) ≤ (2:ℝ)^(n*r) := by
    have h : C.card ≤ N+1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans_eq (by simp)) 1)
    exact le_trans (by exact_mod_cast h) hr
  let T := {w | (Z,w) ∈ E}
  have ht : MeasurableSet T := (measurable_const.prodMk measurable_id) hE
  have hu : Integrable (T.indicator (fun _ => (3:ℝ))) (source μ n) :=
    (integrable_const _).indicator ht
  refine (oracle_upper (ν:=source μ n) (fun _ => zero_le_one) hC hc).trans ?_
  refine (integral_mono_ae ((integrable μ hi hC).div_const _) ((integrable_const D).add hu)
    ?_).trans ?_
  · have hh : ∀ᵐ w ∂source μ n, ∀ i, w i ∈ S := ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hs
    filter_upwards [hh] with w hw
    by_cases hx : w ∈ T
    · rw [Pi.add_apply,Set.indicator_of_mem hx]
      refine le_trans ?_ (le_add_of_nonneg_left hD)
      rw [div_le_iff₀ hn]
      refine (Finset.inf'_le (loss 1 w) h0).trans ?_
      simpa [loss,mul_comm] using Finset.sum_le_sum (s:=Finset.univ) fun i _ => hb _ (hw i)
    rw [Pi.add_apply,Set.indicator_of_notMem hx,add_zero,div_le_iff₀' hn]
    obtain ⟨j,hj⟩ : ∃ j, dist w (Z j) ≤ n*D := by
      by_contra! h
      exact hx ⟨hw,fun j => (h j).not_ge⟩
    have hv : toLp 2 (Z j) ∈ C := Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact (Finset.inf'_le (loss 1 w) hv).trans (by simpa [loss,dist] using hj)
  erw [integral_add (integrable_const D) hu,integral_const,probReal_univ,one_smul,
    integral_indicator_const _ ht]
  change D + (source μ n).real T*3 ≤ _
  change (source μ n).real T ≤ ε at hZ
  linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Kernel -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
variable {n : ℕ} {s r D : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ]

def mg (μ : Measure ℝ) (s v : ℝ) := ∫ z, Real.exp (-s*(v-z)^2) ∂μ

theorem mg_pos (hs : 0 ≤ s) (v : ℝ) : 0 < mg μ s v := by
  apply integral_exp_pos
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem factor (s : ℝ) (w : Vec n) :
    (∫ z, Real.exp (-s*dist w z) ∂source μ n) = ∏ i, mg μ s (w i) := by
  unfold dist source mg
  simp_rw [Finset.mul_sum,Real.exp_sum]
  exact integral_fintype_prod_eq_prod (fun i z => Real.exp (-s*(w i-z)^2))

theorem measurable_exp (hs : 0 ≤ s) (w : Vec n) :
    Integrable (fun z => Real.exp (-s*dist w z)) (source μ n) := by
  apply Integrable.of_integral_ne_zero
  rw [factor]
  exact (Finset.prod_pos fun i _ => mg_pos μ hs (w i)).ne'

theorem iid_lower (hi : Integrable (fun w : ℝ => w^2) μ)
    (hr : 0 < r) (hs : 0 < s) (hm : ∀ v, mg μ s v ≤ Real.exp (-(s*D+Real.log 2*r))) :
    D ≤ value μ r := by
  refine ge_of_tendsto (limit μ hi hr) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine le_csInf (Intrinsic.nonempty _ hr _) ?_
  rintro _ ⟨C,hC,hc,rfl⟩
  let B := s*D+Real.log 2*r
  have hv (v : Space n) :
      (∫ w, Real.exp (n*B-s*loss 1 w v) ∂source μ n) ∈ Set.Ioc (0:ℝ) 1 := by
    have hh (w : Vec n) : loss 1 w v = dist (ofLp v) w := by
      unfold loss dist
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.one_apply,one_mul,sub_sq_comm]
    simp_rw [hh,sub_eq_add_neg,←neg_mul,Real.exp_add]
    rw [integral_const_mul,factor]
    have ht := Finset.prod_pos (s:=Finset.univ) fun i _ => mg_pos μ hs.le (v i)
    refine ⟨mul_pos (Real.exp_pos _) ht,?_⟩
    rw [←le_inv_mul_iff₀ (Real.exp_pos _),mul_one]
    rw [←Real.exp_neg,←mul_neg,Real.exp_nat_mul]
    refine (Finset.prod_le_prod₀ (fun i _ => (mg_pos μ hs.le (v i)).le)
      (fun i _ => hm (v i))).trans_eq ?_
    simp [B]
  rw [Real.rpow_def_of_pos (by norm_num)] at hc
  have hh := Intrinsic.dual hC (unit n) (integrable_const _) (integrable μ hi hC) hc hv
  rw [integral_const,probReal_univ,one_smul] at hh
  rw [risk,integral_div,le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hs
  unfold B at hh
  linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Shell -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
variable {n : ℕ} {s h l D A B C : ℝ} (ρ : Measure ℝ) [IsProbabilityMeasure ρ]

theorem shell (w : Vec n) (hs : 0 < s) (hh : 0 < h) (hu : h < s)
    (ha : ∀ i, Real.exp A ≤ mg ρ s (w i))
    (hb : ∀ i, mg ρ (s+h) (w i) ≤ Real.exp B)
    (hc : ∀ i, mg ρ (s-h) (w i) ≤ Real.exp C)
    (hp : Real.exp (n*(B+h*l-A)) ≤ 1/4)
    (hq : Real.exp (n*(C-h*D-A)) ≤ 1/4) :
    Real.exp (n*(A+s*l))/2 ≤ (source ρ n).real {z | dist w z ≤ n*D} := by
  let E := {z | dist w z ≤ n*D}
  have hE : MeasurableSet E := measurableSet_le (by unfold dist;fun_prop) measurable_const
  let a := Real.exp (h*(n*l))
  let b := Real.exp (-h*(n*D))
  let c := Real.exp (-s*(n*l))
  let f := fun u z => Real.exp (-u*dist w z)
  have ht (z : Vec n) :
      f s z ≤ (a*f (s+h) z + b*f (s-h) z) + E.indicator (fun _ => c) z := by
    have ha' : 0 ≤ a*f (s+h) z := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have hb' : 0 ≤ b*f (s-h) z := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have hc' : 0 ≤ E.indicator (fun _ => c) z :=
      Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    by_cases hz : dist w z ≤ n*l
    · refine le_trans ?_ ((le_add_of_nonneg_right hb').trans (le_add_of_nonneg_right hc'))
      unfold f a
      rw [←Real.exp_add,Real.exp_le_exp]
      nlinarith
    by_cases hv : z ∈ E
    · rw [Set.indicator_of_mem hv]
      refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg ha' hb'))
      unfold f c;rw [Real.exp_le_exp];nlinarith
    change ¬dist w z ≤ n*D at hv
    refine le_trans ?_ ((le_add_of_nonneg_left ha').trans (le_add_of_nonneg_right hc'))
    unfold f b;rw [←Real.exp_add,Real.exp_le_exp];nlinarith
  have hi := (measurable_exp ρ (add_pos hs hh).le w).const_mul a
  have hj := (measurable_exp ρ (sub_nonneg.mpr hu.le) w).const_mul b
  have hk := (integrable_const (μ:=source ρ n) c).indicator hE
  have hv := integral_mono (measurable_exp ρ hs.le w) ((hi.add hj).add hk) ht
  simp only [Pi.add_apply] at hv
  erw [integral_add (hi.add hj) hk,integral_add hi hj,integral_const_mul,integral_const_mul,
    integral_indicator_const _ hE,factor,factor,factor] at hv
  have hp' : Real.exp (n*A) ≤ ∏ i, mg ρ s (w i) := by
    rw [Real.exp_nat_mul]
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun _ _ => (Real.exp_pos _).le) (fun i _ => ha i)
  have hb' : a*(∏ i, mg ρ (s+h) (w i)) ≤ Real.exp (n*A)/4 := by
    refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun i _ => (mg_pos ρ (add_pos hs hh).le _).le) (fun i _ => hb i)) (Real.exp_pos _).le).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_nat_mul,←Real.exp_add,
      show h*(n*l)+n*B=n*(B+h*l-A)+n*A by ring,Real.exp_add]
    linarith [mul_le_mul_of_nonneg_right hp (Real.exp_pos (n*A)).le]
  have hc' : b*(∏ i, mg ρ (s-h) (w i)) ≤ Real.exp (n*A)/4 := by
    refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun i _ => (mg_pos ρ (sub_nonneg.mpr hu.le) _).le) (fun i _ => hc i)) (Real.exp_pos _).le).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_nat_mul,←Real.exp_add,
      show -h*(n*D)+n*C=n*(C-h*D-A)+n*A by ring,Real.exp_add]
    linarith [mul_le_mul_of_nonneg_right hq (Real.exp_pos (n*A)).le]
  apply le_of_mul_le_mul_right _ (show 0 < c from Real.exp_pos _)
  rw [div_mul_eq_mul_div,show Real.exp (n*(A+s*l))*c = Real.exp (n*A) by
    unfold c;rw [←Real.exp_add];congr 1;ring]
  change _ ≤ (source ρ n).real E*c
  change _ ≤ _ + (source ρ n).real E*c at hv
  linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Exponential -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
variable {r s h l D A B C : ℝ} (μ ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

theorem quarter {a : ℝ} (ha : a < 0) :
    ∀ᶠ n : ℕ in atTop, Real.exp (n*a) ≤ 1/4 := by
  filter_upwards [eventually_exp 4 0 (neg_pos.mpr ha)] with n hn
  rw [pow_zero,mul_one,neg_mul,mul_comm a,Real.exp_neg] at hn
  rw [one_div,le_inv_comm₀ (Real.exp_pos _) (by norm_num)]
  exact hn

theorem achievability (hi : Integrable (fun w : ℝ => w^2) μ)
    (hr : 0 < r) (hD : 0 ≤ D) {S : Set ℝ}
    (hm : MeasurableSet S) (hw : ∀ᵐ w ∂μ, w ∈ S) (hv : ∀ w ∈ S, w^2 ≤ 3)
    (hs : 0 < s) (hh : 0 < h) (hu : h < s)
    (ha : ∀ w ∈ S, Real.exp A ≤ mg ρ s w)
    (hb : ∀ w ∈ S, mg ρ (s+h) w ≤ Real.exp B)
    (hc : ∀ w ∈ S, mg ρ (s-h) w ≤ Real.exp C)
    (hp : B+h*l < A) (hq : C-h*D < A) (ht : 0 < A+s*l+Real.log 2*r) :
    value μ r ≤ D := by
  apply le_of_forall_pos_le_add
  intro ε he
  have he' : 0 < ε/3 := by positivity
  have hp' : 0 < Real.log 2*r := mul_pos (Real.log_pos (by norm_num)) hr
  refine le_of_tendsto (limit μ hi hr) ?_
  filter_upwards [large 1,quarter (sub_neg.mpr hp),quarter (sub_neg.mpr hq),
    eventually_exp 4 0 hp',eventually_exp (4*(1-Real.log (ε/3))) 0 ht] with n hn hu' hv' hc' hd'
  let v := Real.exp ((Real.log 2*r)*n)
  let N := ⌈v/2⌉₊
  let p := Real.exp (n*(A+s*l))/2
  have hi' : Real.exp (-p*N) < ε/3 := by
    rw [←Real.lt_log_iff_exp_lt he']
    have hp'' : 0 < p := by unfold p;positivity
    have hn' : v/2 ≤ (N:ℝ) := Nat.le_ceil _
    have hv'' : p*(v/2) = Real.exp ((A+s*l+Real.log 2*r)*n)/4 := by
      unfold p v
      rw [show (A+s*l+Real.log 2*r)*n=n*(A+s*l)+(Real.log 2*r)*n by ring,Real.exp_add]
      ring
    rw [pow_zero,mul_one] at hd'
    linarith [mul_le_mul_of_nonneg_left hn' hp''.le]
  have hc'' : (N:ℝ)+1 ≤ (2:ℝ)^(n*r) := by
    rw [Real.rpow_def_of_pos (by norm_num),show Real.log 2*(n*r)=Real.log 2*r*n by ring]
    rw [pow_zero,mul_one] at hc'
    have hn'' : (N:ℝ) < v/2+1 := Nat.ceil_lt_add_one (by unfold v;positivity)
    unfold v at hn'';linarith
  refine (random (by linarith : 0 < (n:ℝ)) hi hD hc'' hi' hm hw hv (ρ:=ρ) ?_).trans (by linarith)
  exact fun w hmem => shell ρ w hs hh hu (fun i => ha _ (hmem i))
    (fun i => hb _ (hmem i)) (fun i => hc _ (hmem i)) hu' hv'

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Coin -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
open scoped ENNReal
namespace Coin
variable {m s v x r : ℝ}

def signLaw (m : ℝ) : Measure ℝ :=
  (2:ℝ≥0∞)⁻¹ • (Measure.dirac m + Measure.dirac (-m))

instance prob (m : ℝ) : IsProbabilityMeasure (signLaw m) := by
  constructor
  simp [signLaw, ENNReal.inv_two_add_inv_two]

theorem eval (m : ℝ) (f : ℝ → ℝ) :
    (∫ z, f z ∂signLaw m) = (f m+f (-m))/2 := by
  rw [signLaw,integral_smul_measure,integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)),integral_dirac,integral_dirac]
  norm_num;ring

def faces : Set ℝ := {1,-1}

theorem support : ∀ᵐ z ∂signLaw 1, z ∈ faces := by
  rw [ae_iff]
  simp [signLaw,faces,Measure.dirac_apply]

theorem second : Integrable (fun z : ℝ => z^2) (signLaw 1) :=
  Integrable.of_integral_ne_zero (by rw [eval];norm_num)

def logMG (s m : ℝ) := -s*(1+m^2)+Real.log (Real.cosh (2*s*m))

theorem explicit (s v : ℝ) :
    mg (signLaw 1) s v = Real.exp (logMG s v) := by
  rw [mg,eval,logMG,Real.exp_add,Real.exp_log (Real.cosh_pos _),Real.cosh_eq,
    ←mul_div_assoc,mul_add,←Real.exp_add,←Real.exp_add]
  congr 3 <;> ring

theorem reverse (s m w : ℝ) (hw : w ∈ faces) :
    mg (signLaw m) s w = Real.exp (logMG s m) := by
  rw [←explicit,mg,mg,eval,eval]
  rcases hw with rfl|hw
  · congr 3 <;> ring
  rw [Set.mem_singleton_iff] at hw
  rw [hw,add_comm]
  congr 3 <;> ring

end Coin

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Information -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
namespace Coin
open Set
variable {r x m : ℝ}

def info (x : ℝ) := ((1+x)*Real.log (1+x)+(1-x)*Real.log (1-x))/2
def penalty (x : ℝ) := Real.artanh x/(2*x)
def diff (x : ℝ) := x/(1-x^2)-Real.artanh x

theorem safe (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < 1-x^2 := by
  nlinarith [hx.1,hx.2]

theorem identity (hx : x ∈ Ioo (-1:ℝ) 1) :
    Real.artanh x = (Real.log (1+x)-Real.log (1-x))/2 := by
  rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self hx), Real.log_div
    (by linarith [hx.1]) (by linarith [hx.2])];ring

theorem slope (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt Real.artanh (1/(1-x^2)) x := by
  have hp : 0 < 1+x := by linarith [hx.1]
  have hn : 0 < 1-x := by linarith [hx.2]
  have hh := ((((hasDerivAt_id' x).const_add 1).log hp.ne').sub
    (((hasDerivAt_id' x).const_sub 1).log hn.ne')).div_const 2
  refine (hh.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact identity hy
  rw [show 1-x^2=(1+x)*(1-x) by ring];field_simp;ring

theorem info_slope (hx : x ∈ Ioo (-1:ℝ) 1) : HasDerivAt info (Real.artanh x) x := by
  have hp : 0 < 1+x := by linarith [hx.1]
  have hn : 0 < 1-x := by linarith [hx.2]
  have hh := (((Real.hasDerivAt_mul_log hp.ne').comp x ((hasDerivAt_id' x).const_add 1)).add
    ((Real.hasDerivAt_mul_log hn.ne').comp x ((hasDerivAt_id' x).const_sub 1))).div_const 2
  exact hh.congr_deriv (by rw [identity hx];ring)

theorem wider (hx : x ∈ Ioo (0:ℝ) 1) : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩

theorem growth (hx : x ∈ Ioo (0:ℝ) 1) : 0 < diff x := by
  have hd (y : ℝ) (hy : y ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt diff (2*y^2/(1-y^2)^2) y := by
    have ht := safe hy
    refine ((((hasDerivAt_id' y).div (((hasDerivAt_id' y).pow 2).const_sub 1) ht.ne').sub
      (slope hy))).congr_deriv ?_
    simp only [Pi.pow_apply];field_simp;ring
  have hm : StrictMonoOn diff (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun y hy =>
      (hd _ ⟨by linarith [hy.1],hy.2⟩).continuousAt.continuousWithinAt) ?_
    rw [interior_Ico]
    intro y hy
    rw [(hd y (wider hy)).deriv]
    have := hy.1
    have := safe (wider hy)
    positivity
  simpa [diff] using hm (left_mem_Ico.mpr zero_lt_one) (Ioo_subset_Ico_self hx) hx.1

theorem penalty_mono : StrictMonoOn penalty (Ioo 0 1) := by
  have hd (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
      HasDerivAt penalty (diff y/(2*y^2)) y := by
    have := hy.1
    have ht := safe (wider hy)
    refine ((slope (wider hy)).div ((hasDerivAt_id' y).const_mul 2) (by positivity)).congr_deriv ?_
    unfold diff;field_simp
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun y hy =>
    (hd y hy).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  intro y hy
  rw [(hd y hy).deriv]
  have := hy.1
  exact div_pos (growth hy) (by positivity)

theorem info_cont : Continuous info :=
  ((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const _

theorem info_mono : StrictMonoOn info (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) info_cont.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(info_slope (wider hx)).deriv]
  exact Real.artanh_pos hx

theorem info_zero : info 0 = 0 := by simp [info]
theorem info_one : info 1 = Real.log 2 := by norm_num [info]

end Coin

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Binary -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
namespace Coin
open Set
variable {r m : ℝ}

theorem root (hr : 0 < r) (hu : r < 1) :
    ∃! m : ℝ, m ∈ Ioo (0:ℝ) 1 ∧ info m = Real.log 2*r := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m,hm,he⟩ := intermediate_value_Icc zero_le_one info_cont.continuousOn
    (show Real.log 2*r ∈ Icc (info 0) (info 1) by rw [info_zero,info_one];constructor <;> nlinarith)
  refine ⟨m,⟨⟨?_,?_⟩,he⟩,fun y hy => info_mono.injOn (Ioo_subset_Icc_self hy.1) hm
    (hy.2.trans he.symm)⟩
  · exact hm.1.lt_of_ne fun h => by rw [←h,info_zero] at he;nlinarith
  · exact hm.2.lt_of_ne fun h => by rw [h,info_one] at he;nlinarith

theorem better (hm : m ∈ Ioo (0:ℝ) 1) :
    1-m^2 < Real.exp (-2*info m) := by
  let f := fun x => -2*info x-Real.log (1-x^2)
  have hd (x) (hx : x ∈ Ioo (-1:ℝ) 1) : HasDerivAt f (2*diff x) x := by
    refine (((info_slope hx).const_mul (-2)).sub
      ((((hasDerivAt_id' x).pow 2).const_sub 1).log (safe hx).ne')).congr_deriv ?_
    unfold diff;simp only [Pi.pow_apply];ring
  have hh : StrictMonoOn f (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun y hy =>
      (hd _ ⟨by linarith [hy.1],hy.2⟩).continuousAt.continuousWithinAt) ?_
    rw [interior_Ico]
    intro y hy
    rw [(hd y (wider hy)).deriv]
    exact mul_pos (by norm_num) (growth hy)
  have ht := hh (left_mem_Ico.mpr zero_lt_one) (Ioo_subset_Ico_self hm) hm.1
  rw [show f 0=0 by simp [f,info_zero]] at ht
  exact (Real.log_lt_iff_lt_exp (safe (wider hm))).mp (sub_pos.mp ht)

end Coin

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Saddle -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
namespace Coin
open Set
variable {s r m v : ℝ}

theorem ppos (hm : m ∈ Ioo (0:ℝ) 1) : 0 < penalty m :=
  div_pos (Real.artanh_pos hm) (mul_pos (by norm_num) hm.1)

theorem critical (hm : m ∈ Ioo (0:ℝ) 1) :
    2*penalty m*m = Real.artanh m := by
  have := hm.1
  unfold penalty;field_simp

theorem optimum (hm : m ∈ Ioo (0:ℝ) 1) :
    logMG (penalty m) m = -(penalty m*(1-m^2)+info m) := by
  have hh := wider hm
  have ht := safe hh
  rw [logMG,critical hm,Real.cosh_artanh hh,Real.log_div one_ne_zero (by positivity),
    Real.log_one,Real.log_sqrt ht.le, show 1-m^2=(1+m)*(1-m) by ring,
    Real.log_mul (by linarith [hh.1]) (by linarith [hh.2])]
  unfold info
  have hk := critical hm
  rw [identity hh] at hk
  linear_combination -m*hk

theorem argder (s v : ℝ) :
    HasDerivAt (logMG s) (2*s*(Real.tanh (2*s*v)-v)) v := by
  have ht := (Real.cosh_pos (2*s*v)).ne'
  refine (((((hasDerivAt_id' v).pow 2).const_add 1).const_mul (-s)).add
    (((hasDerivAt_id' v).const_mul (2*s)).cosh.log ht)).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

theorem varder (hm : m ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => logMG s m) (-(1-m^2)) (penalty m) := by
  have ht := (Real.cosh_pos (2*penalty m*m)).ne'
  refine ((((hasDerivAt_id' (penalty m)).neg.mul_const (1+m^2))).add
    ((((hasDerivAt_id' _).const_mul 2).mul_const m).cosh.log ht)).congr_deriv ?_
  have hh := Real.tanh_artanh (wider hm)
  rw [←critical hm,Real.tanh_eq_sinh_div_cosh] at hh
  linear_combination 2*m*hh

theorem best (hm : m ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    logMG (penalty m) v ≤ logMG (penalty m) m := by
  let s := penalty m
  have hs : 0 < s := ppos hm
  have ht (x : ℝ) : Real.tanh (2*s*x) ∈ Ioo (-1:ℝ) 1 :=
    ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩
  have hc : Continuous (logMG s) := continuous_iff_continuousAt.mpr fun x => (argder s x).continuousAt
  have hl : MonotoneOn (logMG s) (Icc 0 m) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
      (fun x _ => (argder s x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    have hp : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans hm.2⟩
    rw [(argder s x).deriv]
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    rw [←Real.artanh_le_artanh_iff (wider hp) (ht x),Real.artanh_tanh,←critical hp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (penalty_mono hp hm hx.2).le (by norm_num)) hp.1.le
  have hu : AntitoneOn (logMG s) (Ici m) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn
      (fun x _ => (argder s x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro x hx
    rw [(argder s x).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ?_)
    by_cases h : x < 1
    · have hp : x ∈ Ioo (0:ℝ) 1 := ⟨hm.1.trans hx,h⟩
      rw [←Real.artanh_le_artanh_iff (ht x) (wider hp),Real.artanh_tanh,←critical hp]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (penalty_mono hm hp hx).le (by norm_num)) hp.1.le
    exact (ht x).2.le.trans (le_of_not_gt h)
  have he : logMG s v = logMG s |v| := by
    rcases le_total 0 v with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,logMG,logMG,mul_neg,Real.cosh_neg,neg_sq]
  refine he.trans_le ?_
  rcases le_total |v| m with h|h
  · exact hl ⟨abs_nonneg _,h⟩ ⟨hm.1.le,le_rfl⟩ h
  exact hu le_rfl h h

end Coin

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## RadResult -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
namespace Coin
open Set
variable {r m : ℝ}

theorem strict_slack (hm : m ∈ Ioo (0:ℝ) 1) (hr : 0 < r) (hg : info m < Real.log 2*r) :
    value (signLaw 1) r ≤ 1-m^2 := by
  let s := penalty m
  let f := fun t => logMG t m
  let d := 1-m^2
  have hs : 0 < s := ppos hm
  have hd : 0 < d := safe (wider hm)
  have hv : HasDerivAt f (-d) s := varder hm
  apply le_of_forall_pos_le_add
  intro ε he
  let l := d-(Real.log 2*r-info m)/(2*s)
  have hl : l < d := sub_lt_self _ (div_pos (sub_pos.mpr hg) (by positivity))
  have hp := hv.tendsto_slope_zero_right.eventually (gt_mem_nhds (neg_lt_neg hl))
  have h' : HasDerivAt (fun x => f (s-x)) d 0 := by
    have hh := (show HasDerivAt f (-d) (s-0) by simpa).comp (0:ℝ)
      ((hasDerivAt_id' 0).const_sub s)
    exact hh.congr_deriv (by ring)
  have hq := h'.tendsto_slope_zero_right.eventually (gt_mem_nhds (lt_add_of_pos_right d he))
  obtain ⟨h,hh,hu,h₁,h₂⟩ := ((show ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin) |>.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)).and (hp.and hq))).exists
  change 0 < h at hh
  change h < s at hu
  simp only [smul_eq_mul,zero_add,sub_zero,inv_mul_lt_iff₀ hh] at h₁ h₂
  refine achievability (signLaw 1) (signLaw m) second hr (D:=d+ε) (by positivity)
    (show MeasurableSet faces by unfold faces;measurability) support ?_ hs hh hu
    (A:=f s) (B:=f (s+h)) (C:=f (s-h)) (l:=l) (fun w hw => (reverse _ _ _ hw).symm.le)
    (fun w hw => (reverse _ _ _ hw).le) (fun w hw => (reverse _ _ _ hw).le) (by linarith)
    (by linarith) ?_
  · rintro w (rfl|h)
    · norm_num
    rw [Set.mem_singleton_iff] at h
    rw [h];norm_num
  have heq : f s = -(s*d+info m) := optimum hm
  rw [heq]
  have hm' : s*l=s*d-(Real.log 2*r-info m)/2 := by unfold l;field_simp
  linarith

theorem exact_value (hm : m ∈ Ioo (0:ℝ) 1) (hr : 0 < r) (hg : info m = Real.log 2*r) :
    value (signLaw 1) r = 1-m^2 := by
  apply le_antisymm
  · have hh : Tendsto (fun x : ℝ => 1-x^2) (𝓝[<] m) (𝓝 (1-m^2)) :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).continuousWithinAt
    refine ge_of_tendsto hh ?_
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds hm.1)] with x hx hp
    have ht : x ∈ Ioo (0:ℝ) 1 := ⟨hp,lt_trans hx hm.2⟩
    exact strict_slack ht hr ((info_mono (Ioo_subset_Icc_self ht)
      (Ioo_subset_Icc_self hm) hx).trans_eq hg)
  refine iid_lower _ second hr (ppos hm) ?_
  intro v
  rw [explicit,Real.exp_le_exp,←hg,←optimum hm]
  exact best hm v

def entropy (d : ℝ) := -(d*Real.log d+(1-d)*Real.log (1-d))/Real.log 2

theorem relation (hm : m ∈ Ioo (0:ℝ) 1) :
    entropy ((1-m)/2) = 1-info m/Real.log 2 := by
  have h := hm.1
  have h' := hm.2
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [entropy,show 1-(1-m)/2=(1+m)/2 by ring,
    Real.log_div (by linarith) (by norm_num),Real.log_div (by linarith) (by norm_num),info]
  field_simp;ring

theorem rademacher (hr : 0 < r) (hu : r < 1) :
    ∃! d : ℝ, d ∈ Ioo (0:ℝ) (1/2) ∧ entropy d = 1-r ∧
      value (signLaw 1) r = 4*d*(1-d) ∧ 4*d*(1-d) < (2:ℝ)^(-2*r) := by
  obtain ⟨m,⟨hm,he⟩,huniq⟩ := root hr hu
  have ht := hm.1
  have hv := hm.2
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 4*((1-m)/2)*(1-(1-m)/2)=1-m^2 := by ring
  refine ⟨(1-m)/2,⟨⟨by linarith,by linarith⟩,?_,?_,?_⟩,?_⟩
  · rw [relation hm,he,mul_div_cancel_left₀ _ hp.ne']
  · rw [hd,exact_value hm hr he]
  · rw [hd,Real.rpow_def_of_pos (by norm_num),show Real.log 2*(-2*r)=-2*info m by rw [he];ring]
    exact better hm
  rintro d ⟨⟨hd,hd'⟩,hg,_⟩
  have hs : 1-2*d ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hh := relation hs
  rw [show (1-(1-2*d))/2=d by ring,hg] at hh
  have hc : info (1-2*d)/Real.log 2=r := by linarith
  have := huniq (1-2*d) ⟨hs,(div_eq_iff hp.ne').mp hc |>.trans (mul_comm _ _)⟩
  linarith

end Coin

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Cube -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
namespace Coin
variable {n : ℕ} {r : ℝ}

def bits (z : Fin n → Bool) : Space n := toLp 2 fun i => if z i then 1 else -1
def cube (n : ℕ) : Finset (Space n) := by
  classical
  exact Finset.univ.image bits

theorem populated (n : ℕ) : (cube n).Nonempty := by
  classical
  exact Finset.univ_nonempty.image _

def sign (w : Vec n) (i : Fin n) : Bool := by classical exact decide (w i=1)

theorem all_metrics (hr : 1 ≤ r) (n : ℕ) :
    ((cube n).card:ℝ) ≤ (2:ℝ)^(n*r) ∧
    ∀ (x : Vec n), (∀ i, 0 ≤ x i) → ∀ U : Rotation n,
      (∫ w, nearest x U (populated n) (Block.frame U w)/n ∂source (signLaw 1) n) = 0 := by
  classical
  constructor
  · have hh : (cube n).card ≤ 2^n := Finset.card_image_le.trans_eq (by simp)
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (le_mul_of_one_le_right (Nat.cast_nonneg n) hr))
    rw [Real.rpow_natCast]
    exact_mod_cast hh
  intro x hx U
  have hh : ∀ᵐ w ∂source (signLaw 1) n, ∀ i, w i ∈ faces :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin n => signLaw 1) i).quasiMeasurePreserving.ae support
  apply integral_eq_zero_of_ae
  filter_upwards [hh] with w hw
  have hv : bits (sign w) = toLp 2 w := by
    ext i
    rcases hw i with h|h
    · simp [bits,sign,h]
    rw [Set.mem_singleton_iff] at h
    norm_num [bits,sign,h]
  have hm : toLp 2 w ∈ cube n :=
    hv ▸ (show bits (sign w) ∈ cube n from Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have ht := Finset.inf'_le (fun v => loss x (Block.frame U w) (U v)) hm
  rw [le_antisymm (show nearest x U (populated n) (Block.frame U w) ≤ 0 by
    exact ht.trans_eq (by simp [loss,Block.frame])) (min_nonneg hx U _ _),zero_div];rfl

theorem singleton (v : Space 1) :
    risk (source (signLaw 1) 1) 1 (unit 1) (Finset.singleton_nonempty v) = 1+(v 0)^2 := by
  have h (w : Vec 1) : nearest 1 (unit 1) (Finset.singleton_nonempty v) w/((1:ℕ):ℝ) =
      (w 0-v 0)^2 := by simp [nearest,loss,unit]
  rw [risk]
  simp_rw [h]
  have hm := measurePreserving_eval (fun _ : Fin 1 => signLaw 1) 0
  have he : (∫ z, (z-v 0)^2 ∂signLaw 1) = ∫ w, (w 0-v 0)^2 ∂source (signLaw 1) 1 := by
    conv => lhs; rw [←hm.map_eq,integral_map hm.measurable.aemeasurable
      (by fun_prop)]
    rfl
  rw [←he,eval];ring

theorem half : memoryless (signLaw 1) (1/2) 1 = 1 := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  apply le_antisymm
  · refine (oracle_upper (ν:=source (signLaw 1) 1) (x:=1) (r:=1/2) (fun _ => zero_le_one)
      (Finset.singleton_nonempty 0) ?_).trans_eq ?_
    · simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hp.le
    simp [singleton]
  refine le_csInf (Intrinsic.nonempty _ hp _) ?_
  rintro _ ⟨C,hC,hc,rfl⟩
  have hh : (C.card:ℝ) < 2 := hc.trans_lt (by
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (by norm_num : ((1:ℕ):ℝ)*(1/2)<1)).trans_eq (Real.rpow_one _))
  have hc' : C.card < 2 := by exact_mod_cast hh
  have hc'' := Finset.card_pos.mpr hC
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (show C.card=1 by omega)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (singleton v).symm

end Coin

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Box -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
open scoped ENNReal
namespace Box
open Set
variable {a s w γ : ℝ}

def uniform (a : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2*a))⁻¹ • volume.restrict (Ioc (-a) a)

theorem prob (ha : 0 < a) : IsProbabilityMeasure (uniform a) := by
  constructor
  simp [uniform,Real.volume_Ioc,show a- -a=2*a by ring]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

instance : IsProbabilityMeasure (uniform √3) := prob (by positivity)

theorem eval (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ z, f z ∂uniform a) = (∫ z in -a..a, f z)/(2*a) := by
  rw [uniform,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by linarith)]
  rw [smul_eq_mul,inv_mul_eq_div]

theorem supported : ∀ᵐ z ∂uniform √3, z ∈ Icc (-√3) √3 := by
  unfold uniform
  refine Measure.ae_smul_measure ?_ _
  exact (ae_restrict_mem measurableSet_Ioc).mono fun z hz => Ioc_subset_Icc_self hz

theorem bounded (z : ℝ) (hz : z ∈ Icc (-√3) √3) : z^2 ≤ 3 :=
  by nlinarith [hz.1,hz.2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem second : Integrable (fun z : ℝ => z^2) (uniform √3) := by
  refine (integrable_const (3:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [supported] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact bounded z hz

theorem rewrite (ha : 0 < a) (s w : ℝ) :
    mg (uniform a) s w =
      (∫ z in Ioc (w-a) (w+a), Real.exp (-s*z^2))/(2*a) := by
  rw [mg,eval ha,intervalIntegral.integral_comp_sub_left (fun z => Real.exp (-s*z^2)),
    sub_neg_eq_add,intervalIntegral.integral_of_le (by linarith)]

def full (a s : ℝ) := √(π/s)/(2*a)

theorem upper (ha : 0 < a) (hs : 0 < s) (w : ℝ) :
    mg (uniform a) s w ≤ full a s := by
  rw [rewrite ha,full,←integral_gaussian]
  exact div_le_div_of_nonneg_right (setIntegral_le_integral (integrable_exp_neg_mul_sq hs)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)) (by positivity)

theorem lower (ha : 0 < a) (hs : 0 < s) (hg : 0 < γ)
    (hw : w ∈ Icc (-a+γ) (a-γ)) :
    (1-√2*Real.exp (-(s/2)*γ^2))*full a s ≤ mg (uniform a) s w := by
  let E := Ioc (w-a) (w+a)
  let f := fun b z : ℝ => Real.exp (-b*z^2)
  let k := Real.exp (-(s/2)*γ^2)
  have h (z : ℝ) : f s z ≤ E.indicator (f s) z+k*f (s/2) z := by
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      exact le_add_of_nonneg_right (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    rw [Set.indicator_of_notMem hz,zero_add]
    have hl : γ^2 ≤ z^2 := by
      by_cases h : w-a < z
      · have : w+a < z := lt_of_not_ge fun h' => hz ⟨h,h'⟩
        nlinarith [hw.1]
      nlinarith [hw.2]
    unfold f k;rw [←Real.exp_add,Real.exp_le_exp];nlinarith
  have h₁ := integrable_exp_neg_mul_sq hs
  have h₂ := integrable_exp_neg_mul_sq (half_pos hs)
  have hv := integral_mono h₁ ((h₁.indicator (show MeasurableSet E from measurableSet_Ioc)).add
    (h₂.const_mul k)) h
  simp only [Pi.add_apply] at hv
  rw [integral_add (h₁.indicator measurableSet_Ioc) (h₂.const_mul k),integral_indicator measurableSet_Ioc,
    integral_const_mul,integral_gaussian,integral_gaussian,
    show π/(s/2)=2*(π/s) by ring,Real.sqrt_mul (by norm_num)] at hv
  rw [rewrite ha,full,←mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  unfold k at hv;linarith

end Box

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Density -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
namespace Box
variable {r q u : ℝ}

def param (r q : ℝ) := π/12 * Real.exp (1+2*Real.log 2*r-16*q)
def width (q : ℝ) := √3 * Real.exp (2*q)
def const : ℝ := 6/(π*Real.exp 1)
def unitCost (r : ℝ) := (2:ℝ)^(-2*r)
def variance (r q : ℝ) := 1/(2*param r q)
def center (r q : ℝ) := 6*q-1/2-Real.log 2*r

theorem param_pos (r q : ℝ) : 0 < param r q := by unfold param;positivity
theorem width_pos (q : ℝ) : 0 < width q := by unfold width;positivity

theorem normalize (r q : ℝ) :
    variance r q = const*unitCost r*Real.exp (16*q) := by
  rw [variance,param,const,unitCost,Real.rpow_def_of_pos (by norm_num)]
  field_simp
  ring_nf
  simp only [←Real.exp_add]
  ring_nf

theorem density (r q : ℝ) (hu : 0 < u) :
    full (width q) (param r q*u) = Real.exp (center r q-Real.log u/2) := by
  have hp := param_pos r q
  have hw := width_pos q
  rw [full,div_eq_iff (by positivity),Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
    mul_pow,mul_pow, width,mul_pow,Real.sq_sqrt (by norm_num),sq (Real.exp _),
    sq (Real.exp _),←Real.exp_add,←Real.exp_add,param,div_eq_iff (by positivity)]
  rw [show center r q-Real.log u/2+(center r q-Real.log u/2) =
    (-4*q+- (1+2*Real.log 2*r-16*q))-Real.log u by unfold center;ring,
    Real.exp_sub,Real.exp_log hu,Real.exp_add,Real.exp_neg,neg_mul,Real.exp_neg,
    show 2*q+2*q=4*q by ring]
  field_simp;ring

theorem normal (r q : ℝ) : full (width q) (param r q) = Real.exp (center r q) := by
  simpa using density r q (show (0:ℝ) < 1 by norm_num)

theorem shannon (hr : 0 < r) :
    const*unitCost r ≤ value (uniform √3) r := by
  have hh := normalize r 0
  simp at hh
  rw [←hh]
  refine iid_lower _ second hr (param_pos r 0) ?_
  intro v
  refine (upper (by positivity) (param_pos r 0) v).trans_eq ?_
  rw [show √(3:ℝ) = width 0 by simp [width], normal,variance]
  have hp := param_pos r 0
  rw [show param r 0 * (1/(2*param r 0))=1/2 by field_simp]
  unfold center;congr 1;ring

end Box

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## LargeRate -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
namespace Box
open Set
variable {q : ℝ}

theorem wall (hq : 0 < q) :
    ∀ᶠ r : ℝ in atTop, ∀ w ∈ Icc (-√3) √3,
      Real.exp (center r q-q^2) ≤ mg (uniform (width q)) (param r q) w := by
  let γ := width q-√3
  have hg : 0 < γ := sub_pos.mpr (lt_mul_of_one_lt_right (by positivity)
    (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2*q)))
  have hp : Tendsto (fun r => param r q) atTop atTop := by
    have hh : Tendsto (fun r => 1+2*Real.log 2*r-16*q) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop ((b-1+16*q)/(2*Real.log 2))] with r hr
      rw [div_le_iff₀ (by positivity)] at hr
      linarith
    exact (Real.tendsto_exp_atTop.comp hh).const_mul_atTop (by positivity : 0 < π/12)
  have ht : Tendsto (fun r => param r q/2*γ^2) atTop atTop :=
    (hp.atTop_div_const (by norm_num : (0:ℝ)<2)).atTop_mul_const (by positivity)
  have hv := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul (√2)
  have hl : 0 < 1-Real.exp (-(q^2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (by positivity)))
  filter_upwards [hv.eventually (gt_mem_nhds (by simpa using hl :
    √2*0 < 1-Real.exp (-(q^2))))] with r hr
  intro w hw
  refine le_trans ?_ (lower (width_pos q) (param_pos r q) hg (show w ∈ Icc _ _ by
    unfold γ;constructor <;> linarith [hw.1,hw.2]))
  rw [normal,sub_eq_add_neg,Real.exp_add,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  change √2*Real.exp (-(param r q/2*γ^2)) < _ at hr
  rw [neg_mul];linarith

theorem logs (hq : 0 < q) (hu : q < 1/2) :
    q-q^2 ≤ Real.log (1+q) ∧ -q-2*q^2 ≤ Real.log (1-q) := by
  have hp : 0 < 1-q := by linarith
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [show 0 < q^3 by positivity]
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hu.le (sq_nonneg q)]

theorem high (hq : 0 < q) (hu : q < 1/2) :
    ∀ᶠ r : ℝ in atTop,
    value (uniform √3) r ≤ (1+6*q)*variance r q := by
  filter_upwards [wall hq,eventually_gt_atTop (0:ℝ)] with r hw hr
  let s := param r q
  let h := s*q
  let d := variance r q
  have hs : 0 < s := param_pos _ _
  have hd : 0 < d := by change 0 < 1/(2*s);positivity
  have hh : 0 < h := mul_pos hs hq
  have hh' : h < s := by unfold h;nlinarith
  have ht : s*d=1/2 := by change s*(1/(2*s))=_;field_simp
  have hm : h*d=q/2 := by unfold h;linear_combination q*ht
  have hp := width_pos q
  have := prob hp
  refine achievability _ (uniform (width q)) second hr (by positivity)
    measurableSet_Icc supported bounded hs hh hh' hw
    (B:=center r q-Real.log (1+q)/2) (C:=center r q-Real.log (1-q)/2)
    (l:=(1-6*q)*d) ?_ ?_ ?_ ?_ ?_
  · intro w _
    refine (upper hp (add_pos hs hh) w).trans_eq ?_
    rw [show s+h=param r q*(1+q) by change s+s*q=s*(1+q);ring]
    exact density r q (by positivity)
  · intro w _
    refine (upper hp (sub_pos.mpr hh') w).trans_eq ?_
    rw [show s-h=param r q*(1-q) by change s-s*q=s*(1-q);ring]
    exact density r q (by linarith)
  · rw [mul_left_comm h,hm];nlinarith [(logs hq hu).1]
  · change _ - h*((1+6*q)*d) < _
    rw [mul_left_comm h,hm];nlinarith [(logs hq hu).2]
  · rw [mul_left_comm s,ht,center];nlinarith

theorem shaping :
    Tendsto (fun r => value (uniform √3) r / (2:ℝ)^(-2*r)) atTop (𝓝 (6/(π*Real.exp 1))) := by
  have hv : Tendsto (fun q : ℝ => (1+6*q)*const*Real.exp (16*q)) (𝓝[>] 0) (𝓝 const) := by
    have hh : Continuous (fun q : ℝ => (1+6*q)*const*Real.exp (16*q)) := by fun_prop
    simpa [ContinuousWithinAt] using (hh.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0))
  refine tendsto_order.2 ⟨fun a ha => ?_,fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact ha.trans_le ((le_div_iff₀ (by positivity)).mpr (shannon hr))
  obtain ⟨q,hq,hq',hq''⟩ := ((show ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (hv.eventually (gt_mem_nhds hb)))).exists
  filter_upwards [high hq hq'] with r hr
  apply lt_of_le_of_lt _ hq''
  rw [div_le_iff₀ (by positivity)]
  rw [normalize] at hr
  exact hr.trans_eq (by unfold unitCost;ring)

end Box

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Scalar -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
namespace Box
open Set
variable {t r : ℝ} {C : Finset (Space 1)}

def closest (h : C.Nonempty) (z : ℝ) := C.inf' h fun v => (z-v 0)^2

theorem closest_cont (h : C.Nonempty) : Continuous (closest h) := by
  unfold closest
  exact Continuous.finset_inf'_apply _ fun _ _ => by fun_prop

theorem reduce (h : C.Nonempty) :
    risk (source (uniform √3) 1) 1 (unit 1) h =
      (∫ z in -√3..√3, closest h z)/(2*√3) := by
  rw [←eval (by positivity),risk]
  have hm := measurePreserving_eval (fun _ : Fin 1 => uniform √3) 0
  conv => rhs; rw [←hm.map_eq,integral_map hm.measurable.aemeasurable (closest_cont h).aestronglyMeasurable]
  simp [closest,nearest,source,loss,unit]

theorem exact_cell (v t : ℝ) :
    (∫ z in v-t..v+t,(z-v)^2) = 2*t^3/3 := by
  rw [intervalIntegral.integral_comp_sub_right (fun z => z^2),integral_pow]
  norm_num;ring

def cap (t v : ℝ) := (Ioc (v-t) (v+t)).indicator fun z => t^2-(z-v)^2

theorem cap_bounds (ht : 0 < t) (v z : ℝ) :
    0 ≤ cap t v z ∧ t^2-(z-v)^2 ≤ cap t v z := by
  unfold cap
  by_cases h : z ∈ Ioc (v-t) (v+t)
  · rw [Set.indicator_of_mem h]
    exact ⟨by nlinarith [h.1,h.2],le_rfl⟩
  rw [Set.indicator_of_notMem h]
  refine ⟨le_rfl,?_⟩
  by_cases hx : v-t < z
  · have : v+t < z := lt_of_not_ge (fun he => h ⟨hx,he⟩)
    nlinarith
  nlinarith

theorem cap_mass (ht : 0 < t) (v : ℝ) :
    Integrable (cap t v) ∧ (∫ z, cap t v z) = 4*t^3/3 := by
  have hh : v-t ≤ v+t := by linarith
  have hv : IntervalIntegrable (fun z => (z-v)^2) volume (v-t) (v+t) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have he : (∫ z, cap t v z) = 4*t^3/3 := by
    rw [cap,integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le hh,
      intervalIntegral.integral_sub intervalIntegrable_const hv,
      intervalIntegral.integral_const,smul_eq_mul,exact_cell]
    ring
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (by positivity)),he⟩

theorem cap_lower (h : C.Nonempty) (ht : 0 < t) :
    2*√3*t^2-C.card*(4*t^3/3) ≤ ∫ z in -√3..√3, closest h z := by
  have hi := integrable_finsetSum C (fun v _ => (cap_mass ht (v 0)).1)
  have hh := setIntegral_le_integral (s:=Ioc (-√3) √3) hi (Eventually.of_forall fun z =>
    Finset.sum_nonneg fun v _ => (cap_bounds ht _ z).1)
  rw [integral_finsetSum C (fun v _ => (cap_mass ht (v 0)).1)] at hh
  simp_rw [fun v => (cap_mass ht v).2,Finset.sum_const,nsmul_eq_mul] at hh
  have hp : -√(3:ℝ) ≤ √3 := by linarith [Real.sqrt_nonneg (3:ℝ)]
  have hf : IntervalIntegrable (fun z => ∑ v ∈ C, cap t (v 0) z) volume (-√3) √3 :=
    hi.intervalIntegrable
  have he := intervalIntegral.integral_mono_on hp
    ((intervalIntegrable_const (c:=t^2)).sub hf) ((closest_cont h).intervalIntegrable _ _)
    (by
      intro z _
      obtain ⟨u,hu,he⟩ := Finset.exists_mem_eq_inf' h (fun v => (z-v 0)^2)
      rw [closest,he,sub_le_comm]
      exact (cap_bounds ht _ z).2.trans (Finset.single_le_sum
        (fun v _ => (cap_bounds ht (v 0) z).1) hu))
  erw [intervalIntegral.integral_sub intervalIntegrable_const hf,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_of_le hp] at he
  linarith

end Box

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Cells -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
namespace Box
variable {M : ℕ} {t : ℝ}

def midpoint (t : ℝ) (j : ℕ) : Space 1 := toLp 2 fun _ => -√3+(2*j+1)*t
def grid (t : ℝ) (M : ℕ) : Finset (Space 1) := by
  classical
  exact (Finset.range M).image (midpoint t)

theorem cells (h : (grid t M).Nonempty) (ht : 0 < t) (he : M*t=√3) :
    (∫ z in -√3..√3, closest h z) ≤ M*(2*t^3/3) := by
  classical
  let a := fun j : ℕ => -√3+2*j*t
  have hz : a 0 = -√3 := by simp [a]
  have hm : a M = √3 := by unfold a;linarith
  have hc := closest_cont h
  have hh := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=M) (μ:=volume)
    (fun _ _ => hc.intervalIntegrable _ _)
  rw [hz,hm] at hh
  rw [←hh]
  have hv (j : ℕ) (hj : j ∈ Finset.range M) :
      (∫ z in a j..a (j+1), closest h z) ≤ 2*t^3/3 := by
    let v := midpoint t j 0
    have hl : a j = v-t := by unfold a;change _=(-√3+(2*j+1)*t)-t;ring
    have hu : a (j+1) = v+t := by unfold a;change _=(-√3+(2*j+1)*t)+t;push_cast;ring
    rw [hl,hu]
    refine le_trans ?_ (exact_cell v t).le
    exact intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun z => (z-v)^2)).intervalIntegrable _ _)
      (fun z _ => Finset.inf'_le (fun x => (z-x 0)^2) (Finset.mem_image_of_mem (midpoint t) hj))
  simpa using Finset.sum_le_sum hv

theorem scalar (k : ℕ) : memoryless (uniform √3) k 1 = (2:ℝ)^(-2*(k:ℝ)) := by
  classical
  let M := 2^k
  have hm : 0 < (M:ℝ) := by unfold M;positivity
  let t := √3/M
  have ht : 0 < t := by unfold t;positivity
  have he : (M:ℝ)*t=√3 := mul_div_cancel₀ _ hm.ne'
  have hh : (2:ℝ)^(-2*(k:ℝ))=t^2/3 := by
    rw [show (-2*(k:ℝ)) = -((k:ℝ)*2) by ring,Real.rpow_neg (by norm_num),
      Real.rpow_mul (by norm_num),Real.rpow_natCast,Real.rpow_two]
    unfold t M
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    push_cast
    field_simp
  rw [hh]
  have ha : (2:ℝ)^(((1:ℕ):ℝ)*k:ℝ) = M := by
    rw [Nat.cast_one,one_mul,Real.rpow_natCast];simp [M]
  have hg : (grid t M).Nonempty :=
    (show (Finset.range M).Nonempty from ⟨0,Finset.mem_range.mpr (Nat.cast_pos.mp hm)⟩).image _
  have hz : ((grid t M).card:ℝ) ≤ (2:ℝ)^(((1:ℕ):ℝ)*k:ℝ) := by
    rw [ha]
    exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range M) : (grid t M).card ≤ M)
  apply le_antisymm
  · refine (oracle_upper (ν:=source (uniform √3) 1) (x:=1) (fun _ => zero_le_one) hg hz).trans ?_
    rw [reduce,div_le_iff₀ (by positivity)]
    refine (cells hg ht he).trans_eq ?_
    linear_combination 2*t^2/3*he
  have hn : (attainable (source (uniform √3) 1) k 1).Nonempty :=
    ⟨_,_,hg,hz,rfl⟩
  refine le_csInf hn ?_
  rintro _ ⟨C,hC,hc,rfl⟩
  rw [ha] at hc
  rw [reduce,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (cap_lower hC ht)
  have hp := mul_le_mul_of_nonneg_right hc (show 0 ≤ 4*t^3/3 by positivity)
  linear_combination hp + 4*t^2/3*he

end Box

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## Slab -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
open ProbabilityTheory
structure Slab (μ : Measure ℝ) : Prop where
  boxed : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2:ℝ) 2
  first : (∫ x, x ∂μ) = 0
  second : (∫ x, x^2 ∂μ) = 1
  third : (∫ x, x^3 ∂μ) = 0
  four : (∫ x, x^4 ∂μ) ≤ 3

namespace Slab
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} (h : Slab μ)

theorem coin : Slab (Coin.signLaw 1) := by
  constructor
  · filter_upwards [Coin.support] with x hx
    rcases hx with h|h
    · rw [h];norm_num
    rw [Set.mem_singleton_iff] at h
    rw [h];norm_num
  all_goals rw [Coin.eval];norm_num

theorem box : Slab (Box.uniform √3) := by
  have hh : 0 < √(3:ℝ) := by positivity
  have ht : √(3:ℝ)^2=3 := Real.sq_sqrt (by norm_num)
  constructor
  · filter_upwards [Box.supported] with x hx
    constructor <;> nlinarith [hx.1,hx.2]
  · rw [Box.eval hh,integral_id]
    ring
  · rw [Box.eval hh,integral_pow]
    norm_num
    field_simp
    linear_combination 2*ht
  · rw [Box.eval hh,integral_pow]
    norm_num;ring
  · rw [Box.eval hh,integral_pow]
    norm_num
    field_simp
    rw [show 4=2*2 from rfl,pow_mul,ht]
    norm_num

include h in
theorem finite {f : Vec n → ℝ} (hf : Continuous f) : Integrable f (source μ n) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(-2:Vec n)) (b:=2)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
  have hh : ∀ᵐ w ∂source μ n, ∀ i, w i ∈ Set.Icc (-2:ℝ) 2 :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae
      h.boxed
  filter_upwards [hh] with w hw
  exact hB w ⟨fun i => (hw i).1,fun i => (hw i).2⟩

def term (a : Vec n) (i : Fin n) (w : Vec n) := a i*w i
def partialSum (a : Vec n) (S : Finset (Fin n)) (w : Vec n) := ∑ i ∈ S, term a i w

theorem moments (a : Vec n) (i : Fin n) (k : ℕ) :
    (∫ w, (term a i w)^k ∂source μ n) = (a i)^k*(∫ x, x^k ∂μ) := by
  have hh := measurePreserving_eval (fun _ : Fin n => μ) i
  conv => rhs;rhs;rw [←hh.map_eq,integral_map hh.measurable.aemeasurable
    (by fun_prop)]
  simp_rw [term,mul_pow,integral_const_mul]
  rfl

theorem mix (a : Vec n) (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) (k l : ℕ) :
    (∫ w, (term a i w)^k*(partialSum a S w)^l ∂source μ n) =
      (a i)^k*(∫ x, x^k ∂μ)*(∫ w, (partialSum a S w)^l ∂source μ n) := by
  have hh : iIndepFun (term a) (source μ n) :=
    iIndepFun_pi (X:=fun i x => a i*x) (fun _ => by fun_prop)
  have hg : IndepFun (term a i) (partialSum a S) (source μ n) := by
    have hp := (hh.indepFun_finsetSum_of_notMem (fun _ => by unfold term;fun_prop) hi).symm
    rwa [show (∑ j ∈ S, term a j) = partialSum a S by ext;simp [partialSum]] at hp
  have he := hg.comp (show Measurable (fun z : ℝ => z^k) by fun_prop)
    (show Measurable (fun z : ℝ => z^l) by fun_prop)
  rw [←moments a i k]
  exact he.integral_mul_eq_mul_integral (by apply Measurable.aestronglyMeasurable;unfold term;fun_prop)
    (by apply Measurable.aestronglyMeasurable;unfold partialSum term;fun_prop)

end Slab

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks

/-! ## UnitRows -/

open MeasureTheory Real Filter WithLp
open scoped Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
open Stage.Pivot Intrinsic
namespace Slab
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} (h : Slab μ)
include h

theorem total (a : Vec n) (S : Finset (Fin n)) :
    (∫ w, (partialSum a S w)^2 ∂source μ n) = ∑ j ∈ S, (a j)^2 ∧
    (∫ w, (partialSum a S w)^4 ∂source μ n) ≤ 3*(∑ j ∈ S, (a j)^2)^2 := by
  induction S using Finset.induction_on with
  | empty => simp [partialSum]
  | @insert i S hi ih =>
    let x := term a i
    let y := partialSum a S
    have hf (k l : ℕ) : Integrable (fun w => (x w)^k*(y w)^l) (source μ n) :=
      h.finite (by unfold x y partialSum term;fun_prop)
    have hx (k : ℕ) : Integrable (fun w => (x w)^k) (source μ n) := h.finite
      (by unfold x term;fun_prop)
    have hy (k : ℕ) : Integrable (fun w => (y w)^k) (source μ n) := h.finite
      (by unfold y partialSum term;fun_prop)
    have he (w) : partialSum a (insert i S) w = x w+y w := by simp [x,y,partialSum,hi]
    simp_rw [he, Finset.sum_insert hi]
    constructor
    · have hs (w) : (x w+y w)^2 = x w^2+2*((x w)^1*(y w)^1)+y w^2 := by ring
      simp_rw [hs]
      erw [integral_add ((hx 2).add ((hf 1 1).const_mul 2)) (hy 2),
        integral_add (hx 2) ((hf 1 1).const_mul 2),integral_const_mul]
      unfold x y
      rw [mix a i S hi,moments,h.second,(show (∫ x, x^1 ∂μ) = 0 by simpa using h.first),ih.1]
      ring
    have hs (w) : (x w+y w)^4 = x w^4+
        (4*((x w)^3*(y w)^1)+(6*((x w)^2*(y w)^2)+(4*((x w)^1*(y w)^3)+y w^4))) := by ring
    have h₁ := ((hf 1 3).const_mul 4).add (hy 4)
    have h₂ := ((hf 2 2).const_mul 6).add h₁
    have h₃ := ((hf 3 1).const_mul 4).add h₂
    simp_rw [hs]
    erw [integral_add (hx 4) h₃,integral_add ((hf 3 1).const_mul 4) h₂,
      integral_add ((hf 2 2).const_mul 6) h₁,integral_add ((hf 1 3).const_mul 4) (hy 4),
      integral_const_mul,integral_const_mul,integral_const_mul]
    unfold x y
    rw [mix a i S hi,mix a i S hi,mix a i S hi,moments,(show (∫ x, x^1 ∂μ) = 0 by simpa using h.first),h.second,h.third,ih.1]
    linarith [ih.2,mul_le_mul_of_nonneg_left h.four (by positivity : 0 ≤ a i ^4)]

theorem isotropic (n : ℕ) : Isotropic (source μ n) 3 := by
  have hp (U : Rotation n) (i : Fin n) :
      (∫ w, (Block.frame U w i)^2 ∂source μ n) = 1 ∧
      (∫ w, (Block.frame U w i)^4 ∂source μ n) ≤ 3 := by
    let a := U.symm (EuclideanSpace.single i 1)
    have ha : ‖a‖ = 1 := by
      rw [show a=U.symm _ from rfl,LinearIsometryEquiv.norm_map,PiLp.norm_single,Real.norm_eq_abs,abs_one]
    have hs (w : Vec n) : Block.frame U w i = partialSum (ofLp a) Finset.univ w := by
      have hh := U.inner_map_map a (toLp 2 w)
      rw [show a=U.symm _ from rfl,U.apply_symm_apply,EuclideanSpace.inner_single_left] at hh
      simpa [a,Block.frame,partialSum,term,PiLp.inner_apply,Real.inner_apply,mul_comm] using hh
    simp_rw [hs]
    have ht := h.total (ofLp a) Finset.univ
    rwa [←EuclideanSpace.real_norm_sq_eq,ha,one_pow,one_pow,mul_one] at ht
  exact ⟨fun U i => (hp U i).1,fun U i => h.finite (by unfold Block.frame;fun_prop),
    fun U i => (hp U i).2⟩

end Slab

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Blocks
