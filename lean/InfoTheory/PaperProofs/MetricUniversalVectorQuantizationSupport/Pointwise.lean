module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Sections
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Direct
public import Mathlib.Probability.Independence.Basic

@[expose] public section
noncomputable section

/-! ## Pointwise -/

/-! ## Pointwise -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
namespace Finish
open Stage.Pivot
variable {k l B : ℕ} {n b p D e F m : ℝ} {a : Fin l → ℝ} {c : Vec k} {G : Mat k}
  {β y : Vec k} {Z : Fin l → Fin k → ℝ}

/-- A larger threshold gives the exponent needed with 800 copies per
unit of grid entropy. Even at this threshold the leakage bound is pointwise. -/
theorem uniform_strong (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2*p)
    (hp : 0 < p) (he : 0 < e) (hb : 0 < b)
    (ht : (∑ i, a i) ≤ 2*p*m) (hM : 4000*m ≤ b*e^3)
    (hk : (k:ℝ)*Real.log 9 ≤ e^3*b/10000) :
    (rows l k).real {Z | ¬ Uniform a Z (7*e^3*b/100*p)} ≤ Real.exp (-e^3*b/370) := by
  have hu : 0 < e^3*b := by positivity
  have hh := uniform_tail ha hp (show 0 < 1.9*e by positivity) hb ht
    (by linarith) (k:=k) (by linarith)
  refine le_trans (measureReal_mono ?_) (hh.trans (Real.exp_le_exp.mpr (by linarith)))
  intro Z h hz
  exact h fun x => (hz x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hp.le) (sq_nonneg _))

theorem young (x y t : ℝ) (ht : 0 < t) :
    (x-y)^2 ≤ (1+t)*x^2+(1+1/t)*y^2 := by
  field_simp; nlinarith [sq_nonneg (t*x+y)]

theorem perp (ha : ∀ i, 0 ≤ a i) (he : 0 < e) (hn : 0 < n)
    (r : Fin l → ℝ) (x : Space k) :
    quad a (fun i => r i - imageAt x Z i/Real.sqrt n)/n ≤
      (1+e/2)*(quad a r/n)+(1+2/e)*(energy a Z x/n^2) := by
  unfold energy quad
  rw [Finset.sum_div,Finset.sum_div,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (young (r i) (imageAt x Z i/Real.sqrt n) (e/2) (by positivity)) (ha i)) hn.le).trans_eq ?_
  rw [div_pow,Real.sq_sqrt hn.le];ring

theorem distortion (h : Params n e D b p c) (hs : Stable G n b)
    (hx : Loss c (G *ᵥ β-y) n ≤ e/64*D)
    (hf : 0 ≤ F) (hy : len y^2 ≤ 2*n/(e*p)*F)
    (ha : ∀ i, 0 ≤ a i) (r : Fin l → ℝ) (hr : quad a r/n ≤ (1+e)*F)
    (hu : Uniform a Z (e^3*b/12*p)) :
    Loss c (G *ᵥ β-y) n +
      quad a (fun i => r i-imageAt (toLp 2 β) Z i/Real.sqrt n)/n ≤
        (1+5*e/2)*F + e/32*D := by
  have hn := h.dim
  have hp := h.cost
  have he := h.eps
  have hd := h.target
  have hb := h.budget
  have hv := h.tiny
  have hh : energy a Z (toLp 2 β)/n^2 ≤ e^2/3*F + e^3/192*D := by
    have hl := hu (toLp 2 β)
    rw [← Block.len_v,show Block.v (toLp 2 β)=β from rfl] at hl
    refine (div_le_div_of_nonneg_right (hl.trans (mul_le_mul_of_nonneg_left
      ((beta_bound h hs hx).trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
        (by positivity))) (by positivity))) (sq_nonneg n)).trans_eq ?_
    field_simp;ring
  refine (add_le_add hx ((perp ha he hn r _).trans (add_le_add
    (mul_le_mul_of_nonneg_left hr (by positivity)) (mul_le_mul_of_nonneg_left hh
      (by positivity))))).trans ?_
  have h₁ : 0 ≤ e*F := by positivity
  have h₂ : 0 ≤ e*D := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hv h₁,mul_le_mul_of_nonneg_right hv h₂,
    mul_le_mul_of_nonneg_right (show e^2 ≤ 1/400 by nlinarith) h₂]

end Finish
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Perturbation -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Finish
open Stage.Pivot
variable {k l B : ℕ} {n b p D e F m d : ℝ} {a : Fin l → ℝ} {c : Vec k} {G : Mat k}
  {β y : Vec k} {Z Y : Fin l → Fin k → ℝ}

theorem norm2 (x : Space k) : (∑ i, (x i)^2) = ‖x‖^2 := by
  simpa [Real.norm_eq_abs,sq_abs] using (EuclideanSpace.norm_sq_eq x).symm

theorem stable_energy (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2*p) (hp : 0 < p)
    (hz : Uniform a Z (7*e^3*b/100*p))
    (hy : ∀ j, (∑ i, (Z i j-Y i j)^2) ≤ d^2)
    (hd : 4000*k*d^2 ≤ e^3*b) :
    Uniform a Y (e^3*b/12*p) := by
  intro x
  let A := fun i j => Z i j-Y i j
  have hh : energy a A x ≤ 2*p*(k*d^2)*‖x‖^2 := by
    let f := fun i => ∑ j, A i j^2
    have hs : (∑ i, f i) ≤ k*d^2 := by
      unfold f
      rw [Finset.sum_comm]
      simpa using (Finset.sum_le_sum (s:=Finset.univ) fun j _ => hy j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by positivity)) (sq_nonneg _))
    unfold energy quad
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc]
    have hx : (imageAt x A i)^2 ≤ f i * ‖x‖^2 := by
      rw [← norm2,mul_comm]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => x j) (A i)
    exact mul_le_mul (ha i).2 hx (sq_nonneg _) (by positivity)
  have hx : energy a Y x ≤ 11/10*energy a Z x + 11*energy a A x := by
    unfold energy quad
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi : imageAt x A i = imageAt x Z i-imageAt x Y i := by
      simp [imageAt,A,lin,mul_sub,Finset.sum_sub_distrib]
    rw [hi,mul_left_comm _ (a i),mul_left_comm (11:ℝ) (a i),← mul_add]
    exact mul_le_mul_of_nonneg_left (by
      nlinarith [sq_nonneg (11*imageAt x Z i-10*imageAt x Y i)]) (ha i).1
  have hε : 0 ≤ e^3*b := le_trans (by positivity) hd
  refine (hx.trans (add_le_add (mul_le_mul_of_nonneg_left (hz x) (by norm_num))
    (mul_le_mul_of_nonneg_left hh (by norm_num)))).trans ?_
  rw [←mul_assoc,←mul_assoc (11:ℝ),←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hd hp.le,mul_nonneg hε hp.le]

theorem op_perturbed {E H : Mat k} {t : ℝ} (ht : 0 < t)
    (he : small E (99/100*t)) (hh : ∀ i j, |H i j-E i j| ≤ d)
    (hd : (k:ℝ)*d ≤ t/800) :
    small H t := by
  intro z
  have hx : len ((H-E) *ᵥ z) ≤ t/800*len z := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (len_nonneg _))
    rw [mul_pow,len_sq]
    calc
      _ ≤ ∑ _ : Fin k, (k*d^2)*len z^2 := by
        apply Finset.sum_le_sum
        intro i _
        refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ((H-E) i) z).trans ?_
        rw [← len_sq z]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hu := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
          sq_le_sq.mpr ((hh i j).trans (le_abs_self _)))
        simpa using hu
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
          show (k:ℝ)*(k*d^2) = ((k:ℝ)*d)^2 by ring]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ hd _) (sq_nonneg _)
        by_cases hk : k=0
        · simp [hk]
        have i : Fin k := ⟨0,Nat.pos_of_ne_zero hk⟩
        exact mul_nonneg (by positivity) ((abs_nonneg _).trans (hh i i))
  have hsum : len (H *ᵥ z) ≤ len ((H-E) *ᵥ z)+len (E *ᵥ z) := by
    have ht := norm_add_le (toLp 2 ((H-E) *ᵥ z)) (toLp 2 (E *ᵥ z))
    rw [← Block.len_v,← Block.len_v,← Block.len_v] at ht
    change len ((H-E) *ᵥ z + E *ᵥ z) ≤ _ at ht
    rw [sub_mulVec,sub_add_cancel] at ht
    rw [sub_mulVec];exact ht
  linarith [he z]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Finish

/-! ## Tight -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block
open Stage.Pivot
variable {k B : ℕ} {b d : ℝ}

def strip (b d : ℝ) := {x : Row B | ∃ j, |x j 0-lo b| ≤ d ∨ |x j 0-hi b| ≤ d}

theorem strip_measurable (b d : ℝ) (B : ℕ) : MeasurableSet (strip (B:=B) b d) := by
  simp only [strip,ofPred_exists,ofPred_or]
  exact MeasurableSet.iUnion fun _ =>
    (measurableSet_le (by fun_prop) measurable_const).union
      (measurableSet_le (by fun_prop) measurable_const)

theorem strip_tail (hd : 0 ≤ d) (B : ℕ) : (columns 1 B).real (strip b d) ≤ 2*B*d := by
  let F (t : ℝ) (j : Fin B) := {x : Row B | |x j 0-t| ≤ d}
  have hh (j : Fin B) (t : ℝ) : (columns 1 B).real (F t j) ≤ d := by
    have hm : MeasurableSet {x : Fin 1 → ℝ | |x 0-t| ≤ d} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [show F t j = (fun x : Row B => x j) ⁻¹' {x | |x 0-t| ≤ d} from rfl,
      measureReal_def,columns,← Measure.map_apply (by fun_prop) hm,(measurePreserving_eval _ j).map_eq]
    simpa [lin,Fin.sum_univ_one,measureReal_def,law,iid] using
      window (fun _ : Fin 1 => (1:ℝ)) (by simp) t hd
  refine (union_bound _ Finset.univ (fun j => F (lo b) j ∪ F (hi b) j)
    (by rintro x ⟨j,hj⟩;exact ⟨j,Finset.mem_univ _,hj⟩)
    (fun j _ => (measureReal_union_le _ _).trans (add_le_add (hh j _) (hh j _)))).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_fin];ring

def safeDiag (b d : ℝ) (x : Diag k B) := ∀ i, x i ∉ Bad b ∪ strip b d

theorem diag_safe (hb : 10000 ≤ b) (hB : (B:ℝ) = Real.exp b) (hk : (k:ℝ) ≤ b/10)
    (hd : 0 ≤ d) :
    (copies k B).real {w | ¬safeDiag b d w.1} ≤ Real.exp (-b/200)+2*k*B*d := by
  let A := {x : Diag k B | ∃ i, x i ∈ Bad b}
  let C := {x : Diag k B | ∃ i, x i ∈ strip b d}
  have hA : MeasurableSet A := by
    simp only [A,ofPred_exists]
    exact MeasurableSet.iUnion fun i => (measurable_pi_apply i) (bad_measurable B b)
  have hC : MeasurableSet C := by
    simp only [C,ofPred_exists]
    exact MeasurableSet.iUnion fun i => (measurable_pi_apply i) (strip_measurable b d B)
  have hh : {w : Input k B | ¬safeDiag b d w.1} = Prod.fst ⁻¹' (A ∪ C) := by
    ext w; simp only [A,C,safeDiag,mem_ofPred_eq,mem_preimage,mem_union,not_forall,not_not,exists_or]
  rw [hh,measureReal_def,copies,← Measure.map_apply measurable_fst (hA.union hC),
    Measure.map_fst_prod,measure_univ,one_smul]
  refine (measureReal_union_le _ _).trans (add_le_add (diagonal_tail hb hB hk) ?_)
  let F := fun i : Fin k => (fun x : Diag k B => x i) ⁻¹' strip b d
  have hf (i : Fin k) (_ : i ∈ Finset.univ) :
      (diagonalLaw k B).real (F i) ≤ 2*B*d := by
    unfold F
    rw [measureReal_def,diagonalLaw,← Measure.map_apply (by fun_prop) (strip_measurable _ _ _),
      (measurePreserving_eval _ i).map_eq]
    exact strip_tail hd B
  refine (union_bound _ Finset.univ F (by rintro x ⟨i,h⟩;exact ⟨i,Finset.mem_univ _,h⟩) hf).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_fin];ring

variable [NeZero B]
def tight (b d : ℝ) (w : Input k B) :=
  safeDiag b d w.1 ∧ small (masked (selected w)) (99/100*Real.sqrt b)

theorem tight_tail (hb : 10000 ≤ b) (hB : (B:ℝ) = Real.exp b) (hk : (k:ℝ) ≤ b/10)
    (hu : (k:ℝ)*Real.log 65 ≤ b/2200) (hd : 0 ≤ d) :
    (copies k B).real {w | ¬tight b d w} ≤ 2*Real.exp (-b/210)+2*k*B*d := by
  let c := (99/100)^2*b
  have hp : 0 < c := by unfold c;linarith
  obtain ⟨S,hs,hn⟩ := net_miss hp (show (k:ℝ)*Real.log 65 ≤ c/2000 by unfold c;linarith)
  have hh := conditional (fun x : Diag k B => fun i => pick (x i))
    (Measurable.of_eval fun i => pick_measurable.comp (measurable_pi_apply i))
    (miss_measurable S c)
  have he : Real.sqrt c = 99/100*Real.sqrt b := by
    rw [show c = (99/100)^2*b from rfl,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add (diag_safe hb hB hk hd) (hh.trans_le hs)).trans ?_))
  · intro w hw
    by_contra hx
    rw [mem_union,not_or] at hx
    exact hw ⟨not_not.mp hx.1,he ▸ hn _ hx.2⟩
  linarith [Real.exp_le_exp.mpr (show -b/200 ≤ -b/210 by linarith),
    Real.exp_le_exp.mpr (show -c/200 ≤ -b/210 by unfold c;linarith)]

def passes (b : ℝ) (H : Mat k) :=
  (∀ i, H i i ∈ Icc (lo b) (hi b)) ∧
  small (H-Matrix.diagonal (fun i => H i i)) (Real.sqrt b) ∧
  (∀ i j, i ≠ j → |H i j| ≤ Real.sqrt b/4) ∧
  Stage.Pivot.Good H (Real.sqrt b)

theorem robust (hb : 0 < b) (hd : 0 ≤ d) (hk : (k:ℝ)*d ≤ Real.sqrt b/800)
    {w : Input k B} (hh : tight b d w) (H : Mat k)
    (hH : ∀ i j, |H i j-projectedMatrix w i j| ≤ d) : passes b H := by
  have hs := Real.sqrt_pos.mpr hb
  have ht (i : Fin k) : H i i ∈ Icc (lo b) (hi b) := by
    let j := pick (w.1 i)
    obtain ⟨hm,hq⟩ := not_or.mp (show ¬(w.1 i ∈ Bad b ∨ w.1 i ∈ strip b d) from hh.1 i)
    rw [Bad,mem_ofPred_eq,not_or] at hm
    have hj : Best (w.1 i) j := (first_max _).choose_spec
    have hlo : lo b ≤ w.1 i j 0 := le_of_not_gt (fun h => hm.1 fun r => lt_of_le_of_lt (hj.1 r) h)
    have hhi : w.1 i j 0 ≤ hi b := le_of_not_gt (fun h => hm.2 ⟨j,h⟩)
    have hs' : ¬(|w.1 i j 0-lo b| ≤ d ∨ |w.1 i j 0-hi b| ≤ d) := fun h => hq ⟨j,h⟩
    have hv := hH i i
    rw [show projectedMatrix w i i = w.1 i j 0 by simp [projectedMatrix,diagVal,j,masked],abs_le] at hv
    rw [abs_of_nonneg (sub_nonneg.mpr hlo),abs_of_nonpos (sub_nonpos.mpr hhi)] at hs'
    exact ⟨by linarith [(not_or.mp hs').1],by linarith [(not_or.mp hs').2]⟩
  have ho : small (H-Matrix.diagonal (fun i => H i i)) (Real.sqrt b) := by
    refine Finish.op_perturbed hs hh.2 (fun i j => ?_) hk
    by_cases hij : i=j
    · subst j;simp [masked,hd]
    simpa [projectedMatrix,hij] using hH i j
  have hg : Stage.Pivot.Good H (Real.sqrt b) := by
    refine ⟨hs,fun i => ⟨le_trans ?_ (ht i).1,le_trans (ht i).2 ?_⟩,ho⟩
    · unfold lo
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt (by positivity)];linarith
    unfold hi
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt (by positivity)];linarith
  exact ⟨ht,ho,fun i j hij => (off_diag hg i j hij).trans (by linarith),hg⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block

/-! ## SelectedRows -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block
variable {k l B : ℕ} {b e p m d : ℝ} {a : Fin l → ℝ}

instance : IsProbabilityMeasure (remaining l k B) := by unfold remaining;infer_instance

abbrev Rest (l k B : ℕ) := Fin l → Fin k → Fin B → ℝ
abbrev Split (l k B : ℕ) := Input k B × Rest l k B
def allLaw (l k B : ℕ) := (copies k B).prod (remaining l k B)
instance : IsProbabilityMeasure (allLaw l k B) := by unfold allLaw;infer_instance

variable [NeZero B]
def choose (w : Input k B) := fun i => pick (w.1 i)
def extra (z : Split l k B) := take (choose z.1) z.2

theorem extra_measurable : Measurable (extra (l:=l) (k:=k) (B:=B)) := by
  have hm : Measurable (fun x : (Fin k → Fin B) × Rest l k B => take x.1 x.2) :=
    measurable_from_prod_countable_right fun q => Measurable.of_eval fun i =>
      Measurable.of_eval fun j => (measurable_pi_apply (q j)).comp
        ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hq : Measurable (choose (k:=k) (B:=B)) := Measurable.of_eval fun i =>
    pick_measurable.comp ((measurable_pi_apply i).comp measurable_fst)
  exact hm.comp ((hq.comp measurable_fst).prodMk measurable_snd)

theorem extra_law : (allLaw l k B).map extra = rows l k := by
  have he := extra_measurable (l:=l) (k:=k) (B:=B)
  ext E hE
  rw [Measure.map_apply he hE,allLaw,Measure.prod_apply (he hE)]
  have hh (w : Input k B) :
      (remaining l k B) (Prod.mk w ⁻¹' (extra ⁻¹' E)) = rows l k E := by
    change remaining l k B (take (choose w) ⁻¹' E) = _
    rw [←Measure.map_apply (by unfold take;fun_prop) hE,take_law]
  simp_rw [hh]
  simp

theorem uniform_measurable (a : Fin l → ℝ) (M : ℝ) :
    MeasurableSet {Z : Fin l → Fin k → ℝ | Uniform a Z M} := by
  apply IsClosed.measurableSet
  simp only [Uniform,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le (by unfold energy quad imageAt lin;fun_prop)
    continuous_const

def jointly (a : Fin l → ℝ) (b e p d : ℝ) (z : Split l k B) :=
  tight b d z.1 ∧ Uniform a (extra z) (7*e^3*b/100*p)

theorem joint_tail (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2*p)
    (hp : 0 < p) (he : 0 < e) (hb : 10000 ≤ b)
    (ht : (∑ i, a i) ≤ 2*p*m) (hM : 4000*m ≤ b*e^3)
    (hm : (k:ℝ)*Real.log 9 ≤ e^3*b/10000)
    (hB : (B:ℝ) = Real.exp b) (hk : (k:ℝ) ≤ b/10)
    (hu : (k:ℝ)*Real.log 65 ≤ b/2200) (hd : 0 ≤ d) :
    (allLaw l k B).real {z | ¬jointly a b e p d z} ≤
      2*Real.exp (-b/210)+2*k*B*d + Real.exp (-e^3*b/370) := by
  let E := {w : Input k B | ¬tight b d w}
  let F := {Z : Fin l → Fin k → ℝ | ¬Uniform a Z (7*e^3*b/100*p)}
  have h₁ : (allLaw l k B).real (Prod.fst ⁻¹' E) ≤ (copies k B).real E := by
    rw [measureReal_def,measureReal_def,allLaw]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact (Measure.le_map_apply measurable_fst.aemeasurable E).trans_eq
      (by rw [Measure.map_fst_prod,measure_univ,one_smul])
  have h₂ : (allLaw l k B).real (extra ⁻¹' F) ≤ (rows l k).real F := by
    rw [measureReal_def,measureReal_def]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact (Measure.le_map_apply extra_measurable.aemeasurable F).trans_eq
      (by rw [extra_law])
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (h₁.trans (tight_tail hb hB hk hu hd))
      (h₂.trans (Finish.uniform_strong ha hp he (by linarith) ht hM hm))))
  intro z hz
  exact not_and_or.mp hz

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block

/-! ## Columns -/

/-! ## Reindex -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem restrict_law (f : I → J) (hf : Function.Injective f) :
    MeasurePreserving (fun z i => z (f i)) (iid J) (iid I) := by
  refine ⟨Measurable.of_eval (fun _ => measurable_pi_apply _),?_⟩
  have h : iIndepFun (fun j : J => fun z : J → ℝ => z j) (iid J) :=
    iIndepFun_pi (X:=fun _ => id) (μ:=fun _ => gaussianReal 0 1) (fun _ => aemeasurable_id)
  have hh := (h.precomp hf).map_fun_eq_pi_map (fun i => (measurable_pi_apply _).aemeasurable)
  refine hh.trans ?_
  have he (i : I) : (iid J).map (fun z => z (f i)) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ => gaussianReal 0 1) _).map_eq
  simp only [he];rfl

def curry (I J : Type) : (I × J → ℝ) ≃ᵐ (I → J → ℝ) where
  toFun z i j := z (i,j)
  invFun z ij := z ij.1 ij.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

theorem curry_law : MeasurePreserving (curry I J) (iid (I × J)) (Measure.pi fun _ : I => iid J) := by
  have hh : MeasurePreserving (curry I J).symm (Measure.pi fun _ : I => iid J) (iid (I × J)) := by
    refine ⟨(curry I J).symm.measurable,Eq.symm (Measure.pi_eq fun s _ => ?_)⟩
    rw [MeasurableEquiv.map_apply,show (curry I J).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun j => s (i,j))) by ext z;simp [curry,Set.mem_pi],
      Measure.pi_pi,Fintype.prod_prod_type]
    simp_rw [iid,Measure.pi_pi]
  exact hh.symm

theorem triple_law :
    MeasurePreserving (fun (z : I × J × K → ℝ) i j k => z (i,j,k)) (iid (I × J × K))
      (Measure.pi fun _ : I => Measure.pi fun _ : J => iid K) := by
  have hh : MeasurePreserving (fun z : I → J × K → ℝ => fun i => curry J K (z i))
      (Measure.pi fun _ : I => iid (J × K))
      (Measure.pi fun _ : I => Measure.pi fun _ : J => iid K) := by
    refine ⟨Measurable.of_eval fun _ => (curry J K).measurable.comp (measurable_pi_apply _),?_⟩
    rw [Measure.pi_map_pi (f:=fun _ => curry J K)
      (fun _ => (curry J K).measurable.aemeasurable)]
    simp only [curry_law.map_eq]
  exact hh.comp curry_law

theorem paired {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {f : (I → ℝ) → X} {g : (J → ℝ) → Y}
    (hf : MeasurePreserving f (iid I) μ) (hg : MeasurePreserving g (iid J) ν) :
    MeasurePreserving (fun z : I ⊕ J → ℝ => (f (fun i => z (.inl i)), g (fun j => z (.inr j))))
      (iid (I ⊕ J)) (μ.prod ν) := by
  have hp : MeasurePreserving (Prod.map f g) ((iid I).prod (iid J)) (μ.prod ν) := by
    refine ⟨hf.measurable.prodMap hg.measurable,?_⟩
    rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable,hf.map_eq,hg.map_eq]
  exact hp.comp (measurePreserving_sumPiEquivProdPi
    (X:=fun _ : I ⊕ J => ℝ) (fun _ => gaussianReal 0 1))

abbrev Index (l k B : ℕ) :=
  ((Fin k × Fin B × Fin 1) ⊕ ((Fin k × Fin k) × Fin B)) ⊕ (Fin l × Fin k × Fin B)
variable {l k B : ℕ}

def unpack (z : Index l k B → ℝ) : Split l k B :=
  ((fun i j t => z (.inl (.inl (i,j,t))),fun ij j => z (.inl (.inr (ij,j)))),
    fun i j t => z (.inr (i,j,t)))

theorem unpack_law : MeasurePreserving unpack (iid (Index l k B)) (allLaw l k B) :=
  paired (paired (triple_law (I:=Fin k) (J:=Fin B) (K:=Fin 1))
    (curry_law (I:=Fin k × Fin k) (J:=Fin B)))
    (triple_law (I:=Fin l) (J:=Fin k) (K:=Fin B))

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block

/-! ## Address -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block

variable {k n K B l : ℕ}
abbrev Place (K B n : ℕ) := Fin K × Fin B × (Fin n ⊕ Unit)
abbrev Basis (k l n : ℕ) := (Fin k ⊕ Fin l) ≃ Fin n

/-- One ancillary scalar per column fills the unused diagonal of the auxiliary
array. These scalars do not enter the selected matrix or the reconstruction. -/
def address (f : Fin k ↪ Fin K) (u : Basis k l n) : Index l k B → Place K B n
  | .inl (.inl (i,j,_)) => (f i,j,.inl (u (.inl i)))
  | .inl (.inr ((i,t),j)) => (f t,j,if i=t then .inr () else .inl (u (.inl i)))
  | .inr (i,t,j) => (f t,j,.inl (u (.inr i)))

theorem injective (f : Fin k ↪ Fin K) (u : Basis k l n) :
    Function.Injective (address (B:=B) f u) := by
  rintro ((⟨i,j,s⟩|⟨⟨i,t⟩,j⟩)|⟨i,t,j⟩) ((⟨i',j',s'⟩|⟨⟨i',t'⟩,j'⟩)|⟨i',t',j'⟩)
  all_goals
    simp only [address]
    (try split_ifs) <;> simp_all
  all_goals grind

def frame (U : Rotation n) (x : Fin n → ℝ) (i : Fin n) := U (toLp 2 x) i

theorem frame_law (U : Rotation n) : MeasurePreserving (frame U) (law n) (law n) := by
  have he : MeasurePreserving (toLp 2) (law n) (stdGaussian (Space n)) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have hf : MeasurePreserving U (stdGaussian (Space n)) (stdGaussian (Space n)) :=
    ⟨by fun_prop,stdGaussian_map U⟩
  have hg : MeasurePreserving (ofLp (p:=2)) (stdGaussian (Space n)) (law n) := by
    refine ⟨by fun_prop,?_⟩
    rw [← he.map_eq,Measure.map_map (by fun_prop) he.measurable,
      show ofLp (p:=2) ∘ toLp 2 = @id (Fin n → ℝ) from rfl,Measure.map_id]
  exact hg.comp (hf.comp he)

def rotate (U : Rotation n) (x : Fin n ⊕ Unit → ℝ) : Fin n ⊕ Unit → ℝ
  | .inl i => frame U (fun j => x (.inl j)) i
  | .inr t => x (.inr t)

theorem rotate_law (U : Rotation n) :
    MeasurePreserving (rotate U) (iid (Fin n ⊕ Unit)) (iid (Fin n ⊕ Unit)) := by
  have hh := paired (I:=Fin n) (J:=Unit) (frame_law U)
    (MeasurePreserving.id (iid Unit))
  have hm := (measurePreserving_sumPiEquivProdPi
    (X:=fun _ : Fin n ⊕ Unit => ℝ) (fun _ => gaussianReal 0 1)).symm
  convert hm.comp hh using 1
  funext x i
  cases i <;> rfl
  rfl

abbrev Source (K B n : ℕ) := Fin K → Fin B → (Fin n ⊕ Unit → ℝ)
def source (K B n : ℕ) := Measure.pi fun _ : Fin K =>
  Measure.pi fun _ : Fin B => iid (Fin n ⊕ Unit)
instance : IsProbabilityMeasure (source K B n) := by unfold source;infer_instance

def raw (U : Rotation n) (x : Source K B n) (p : Place K B n) :=
  rotate U (x p.1 p.2.1) p.2.2

theorem raw_law (U : Rotation n) : MeasurePreserving (raw (K:=K) (B:=B) U)
    (source K B n) (iid (Place K B n)) := by
  let F := fun (x : Fin B → Fin n ⊕ Unit → ℝ) j => rotate U (x j)
  have hf : Measurable F := Measurable.of_eval fun j =>
    (rotate_law U).measurable.comp (measurable_pi_apply j)
  have hg : MeasurePreserving (fun x : Source K B n => fun i => F (x i))
      (source K B n) (source K B n) := by
    refine ⟨Measurable.of_eval fun i => hf.comp (measurable_pi_apply i),?_⟩
    rw [source,Measure.pi_map_pi (f:=fun _ => F) (fun _ => hf.aemeasurable)]
    simp only [F,Measure.pi_map_pi (f:=fun _ => rotate U)
      (fun _ => (rotate_law U).measurable.aemeasurable),(rotate_law U).map_eq]
  let G := fun x : Source K B n => fun p : Place K B n => x p.1 p.2.1 p.2.2
  have hG : MeasurePreserving G (source K B n) (iid (Place K B n)) := by
    have h : Measurable G := Measurable.of_eval fun p => (measurable_pi_apply _).comp
      ((measurable_pi_apply _).comp (measurable_pi_apply _))
    refine ⟨h,?_⟩
    have hh := triple_law (I:=Fin K) (J:=Fin B) (K:=Fin n ⊕ Unit)
    rw [show source K B n = _ from hh.map_eq.symm,Measure.map_map h hh.measurable]
    exact Measure.map_id
  exact hG.comp hg

def view (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n)
    (x : Source K B n) : Split l k B :=
  unpack (fun i => raw U x (address f u i))

theorem view_law (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n) :
    MeasurePreserving (view (B:=B) f u U) (source K B n) (allLaw l k B) :=
  unpack_law.comp ((restrict_law _ (injective f u)).comp (raw_law U))

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block

/-! ## Columns -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block
variable {k n K B l : ℕ}

def axis (U : Rotation n) (i : Fin n) : Fin n → ℝ :=
  v (U.symm (toLp 2 (Pi.single i 1)))

theorem unit_axis (U : Rotation n) (i : Fin n) : ∑ j, axis U i j ^ 2 = 1 := by
  rw [axis,←Stage.Pivot.len_sq,len_v,U.symm.norm_map,EuclideanSpace.norm_sq_eq]
  simp [Pi.single_apply,ite_pow]

theorem row_value (U : Rotation n) (i : Fin n) (z : Fin n × Fin B → ℝ) (j : Fin B) :
    lin (col (axis U i) j) z = frame U (fun r => z (r,j)) i := by
  let x : Space n := toLp 2 (fun r => z (r,j))
  let a : Space n := toLp 2 (Pi.single i 1)
  have hx := U.inner_map_map (U.symm a) x
  rw [U.apply_symm_apply] at hx
  have hu : ⟪a,U x⟫ = (U x) i := by simp [a,PiLp.inner_apply]
  rw [hu] at hx
  change _ = U x i
  rw [hx]
  simp [lin,col,Fintype.sum_prod_type,PiLp.inner_apply,x,a,axis,v,mul_comm]

def sectionAt (i : Fin K) (x : Source K B n) (p : Fin n × Fin B) :=
  x i p.2 (.inl p.1)

theorem section_law (i : Fin K) :
    MeasurePreserving (sectionAt (B:=B) (n:=n) i) (source K B n) (iid (Fin n × Fin B)) := by
  have hh := restrict_law (fun j : Fin n => (Sum.inl j : Fin n ⊕ Unit)) Sum.inl_injective
  let F := fun (z : Fin B → Fin n ⊕ Unit → ℝ) j t => z j (.inl t)
  have hv : MeasurePreserving F (Measure.pi (fun _ : Fin B => iid (Fin n ⊕ Unit))) (columns n B) := by
    refine ⟨Measurable.of_eval (fun j => hh.measurable.comp (measurable_pi_apply j)),?_⟩
    unfold F
    rw [Measure.pi_map_pi (f:=fun _ => fun z : Fin n ⊕ Unit → ℝ => fun t : Fin n => z (.inl t))
      (fun _ => hh.measurable.aemeasurable)]
    simp only [hh.map_eq];rfl
  have ht : MeasurePreserving (Test.flatten n B) (columns n B) (iid (Fin n × Fin B)) :=
    ⟨(Test.flatten n B).measurable,Test.flatten_law _ _⟩
  exact ht.comp (hv.comp (measurePreserving_eval _ i))

def agrees (a : Fin n → ℝ) (z : Fin n × Fin B → ℝ) :=
  ∀ j t, best a z j → best a (quantize z) t → j=t

def clean (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n) (x : Source K B n) :=
  ∀ i, sectionAt (f i) x ∈ bounded n B ∧
    agrees (axis U (u (.inl i))) (sectionAt (f i) x)

theorem clean_tail (hn : 2 ≤ (n:ℝ)) (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n) (B : ℕ) :
    (source K B n).real {x | ¬clean f u U x} ≤ k*(B/(n:ℝ)^45+B^2*resolution n) := by
  let E := fun i => {z : Fin n × Fin B → ℝ | z ∉ bounded n B ∨ ¬agrees (axis U (u (.inl i))) z}
  let F := fun i => sectionAt (f i) ⁻¹' E i
  have hf (i) (_ : i ∈ Finset.univ) :
      (source K B n).real (F i) ≤ B/(n:ℝ)^45+B^2*resolution n := by
    have hh := section_law (B:=B) (n:=n) (f i)
    have ht : (source K B n).real (F i) ≤ (iid (Fin n × Fin B)).real (E i) := by
      rw [measureReal_def,measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        ((Measure.le_map_apply hh.measurable.aemeasurable (E i)).trans_eq (by rw [hh.map_eq]))
    refine ht.trans (le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      (add_le_add (truncated hn B) (argmax (B:=B) hn (unit_axis U (u (.inl i)))))))
    simp only [E,agrees,not_forall]
    rintro z (hz|⟨j,t,hj,ht,h⟩)
    · exact Or.inl hz
    exact Or.inr ⟨j,t,hj,ht,h⟩
  refine (union_bound _ Finset.univ F ?_ hf).trans_eq (by rw [Finset.card_univ,Fintype.card_fin])
  intro x hx
  obtain ⟨i,hi⟩ := not_forall.mp hx
  exact ⟨i,Finset.mem_univ i,not_and_or.mp hi⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block

/-! ## Physical -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block
open Stage.Pivot
variable {k n K B l : ℕ}

def store (mesh : Bool) (z : Fin n × Fin B → ℝ) :=
  if mesh then quantize z else z

def projected (mesh : Bool) (f : Fin k ↪ Fin K) (U : Rotation n) (x : Source K B n)
    (t : Fin n) (i : Fin k) (j : Fin B) :=
  frame U (fun r => store mesh (sectionAt (f i) x) (r,j)) t

def probes (mesh : Bool) (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n)
    (x : Source K B n) (i : Fin k) : Row B :=
  fun j _ => projected mesh f U x (u (.inl i)) i j

variable [NeZero B]
def winners (mesh : Bool) (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n)
    (x : Source K B n) (i : Fin k) := pick (probes mesh f u U x i)

def top (mesh : Bool) (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n)
    (x : Source K B n) : Mat k :=
  Matrix.of fun i j => projected mesh f U x (u (.inl i)) j (winners mesh f u U x j)
def bottom (mesh : Bool) (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n)
    (x : Source K B n) (i : Fin l) (j : Fin k) :=
  projected mesh f U x (u (.inr i)) j (winners mesh f u U x j)

variable {f : Fin k ↪ Fin K} {u : Basis k l n} {U : Rotation n} {x : Source K B n}

theorem winner_best (mesh : Bool) (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n)
    (x : Source K B n) (i : Fin k) :
    best (axis U (u (.inl i))) (store mesh (sectionAt (f i) x)) (winners mesh f u U x i) := by
  intro t
  rw [row_value,row_value]
  exact (first_max (probes mesh f u U x i)).choose_spec.1 t

theorem winner_stable (hc : clean f u U x) (mesh : Bool) (j : Fin k) :
    winners false f u U x j = winners mesh f u U x j := by
  cases mesh with
  | false => rfl
  | true => exact (hc j).2 _ _ (winner_best false f u U x j) (winner_best true f u U x j)

theorem top_eq (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n)
    (x : Source K B n) : top false f u U x = projectedMatrix (view f u U x).1 := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [projectedMatrix,Matrix.add_apply,diagonal_apply_eq,masked,of_apply,
      ite_true,add_zero]
    rfl
  simp only [projectedMatrix,Matrix.add_apply,diagonal_apply_ne _ hij,masked,of_apply,
    ite_eq_right hij,zero_add]
  simp only [top,of_apply,selected,select,view,unpack,address,ite_eq_right hij,raw]
  rfl

theorem bottom_eq (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n)
    (x : Source K B n) : bottom false f u U x = extra (view f u U x) := rfl

theorem column_error (hn : 0 < (n:ℝ)) (hc : clean f u U x) (mesh : Bool) (j : Fin k) :
    (∑ i, (projected false f U x i j (winners false f u U x j)-
      projected mesh f U x i j (winners mesh f u U x j))^2) ≤ (resolution n)^2 := by
  let z := sectionAt (f j) x
  let t := winners false f u U x j
  let A : Space n := toLp 2 (fun i => z (i,t))
  let C : Space n := toLp 2 (fun i => store mesh z (i,t))
  rw [←winner_stable hc mesh]
  change ∑ i, ((U A-U C) i)^2 ≤ _
  rw [Finish.norm2,←map_sub,U.norm_map,← Finish.norm2]
  cases mesh with
  | false => simpa [A,C,store] using sq_nonneg (resolution n)
  | true =>
    have hh := distance hn (hc j).1 t
    simp only [A,C,store,ite_true,PiLp.sub_apply,sub_sq_comm (z _)]
    change (∑ i, (quantize z (i,t)-z (i,t))^2) ≤ _
    exact hh.trans (by nlinarith [sq_nonneg (resolution n)])

variable {b e p : ℝ} {a : Fin l → ℝ}

def admissible (mesh : Bool) (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n)
    (a : Fin l → ℝ) (b e p : ℝ) (x : Source K B n) :=
  passes b (top mesh f u U x) ∧ Uniform a (bottom mesh f u U x) (e^3*b/12*p)

theorem physical (mesh : Bool) (hn : 0 < (n:ℝ)) (hb : 0 < b)
    (hd : (k:ℝ)*resolution n ≤ Real.sqrt b/800)
    (hd' : 4000*k*resolution n^2 ≤ e^3*b)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2*p) (hp : 0 < p)
    (hc : clean f u U x) (hj : jointly a b e p (resolution n) (view f u U x)) :
    admissible mesh f u U a b e p x := by
  have hr : 0 ≤ resolution n := by unfold resolution;positivity
  constructor
  · refine robust hb hr hd hj.1 _ ?_
    intro i j
    rw [←top_eq,abs_sub_comm]
    apply le_of_sq_le_sq _ hr
    rw [sq_abs]
    exact le_trans (Finset.single_le_sum (f:=fun i =>
      (projected false f U x i j (winners false f u U x j)-
        projected mesh f U x i j (winners mesh f u U x j))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (u (.inl i)))) (column_error hn hc mesh j)
  refine Finish.stable_energy ha hp hj.2 ?_ hd'
  intro j
  rw [←bottom_eq]
  apply le_trans _ (column_error hn hc mesh j)
  let g := fun i : Fin n => (projected false f U x i j (winners false f u U x j)-
    projected mesh f U x i j (winners mesh f u U x j))^2
  rw [← Equiv.sum_comp u g,Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem failure (mesh : Bool) (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n) (B : ℕ)
    [NeZero B] {m : ℝ}
    (hn : 2 ≤ (n:ℝ)) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2*p)
    (hp : 0 < p) (he : 0 < e) (hb : 10000 ≤ b)
    (ht : (∑ i, a i) ≤ 2*p*m) (hM : 4000*m ≤ b*e^3)
    (hm : (k:ℝ)*Real.log 9 ≤ e^3*b/10000)
    (hB : (B:ℝ) = Real.exp b) (hk : (k:ℝ) ≤ b/10)
    (hu : (k:ℝ)*Real.log 65 ≤ b/2200)
    (hd : (k:ℝ)*resolution n ≤ Real.sqrt b/800)
    (hd' : 4000*k*resolution n^2 ≤ e^3*b) :
    (source K B n).real {x | ¬admissible mesh f u U a b e p x} ≤
      k*(B/(n:ℝ)^45+B^2*resolution n) + (2*Real.exp (-b/210)+2*k*B*resolution n +
      Real.exp (-e^3*b/370)) := by
  let F := {z : Split l k B | ¬jointly a b e p (resolution n) z}
  have hh := view_law (B:=B) f u U
  have hv : (source K B n).real (view f u U ⁻¹' F) ≤ (allLaw l k B).real F := by
    rw [measureReal_def,measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      ((Measure.le_map_apply hh.measurable.aemeasurable F).trans_eq (by rw [hh.map_eq]))
  have hd'' : 0 ≤ resolution n := by unfold resolution;positivity
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (clean_tail hn f u U B) (hv.trans (joint_tail ha hp he hb ht hM hm hB hk hu hd''))))
  intro x hx
  by_contra hh'
  simp only [mem_union,mem_ofPred_eq,mem_preimage,F,not_or,not_not] at hh'
  exact hx (physical mesh (by linarith) (by linarith) hd hd' ha hp hh'.1 hh'.2)

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block

/-! ## CopyRate -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block
open Sections
variable {k n K B l : ℕ} {b e p : ℝ}

theorem rates (hn : 1000 ≤ (n:ℝ)) (hk : (k:ℝ) ≤ n) (hB : (B:ℝ) ≤ n)
    (he : 0 < e) (hu : e ≤ 1/20) (hb : 10000 ≤ b)
    (hm : 100000 ≤ e^3*b) (hv : b ≤ Real.log n) :
    (k:ℝ)*resolution n ≤ Real.sqrt b/800 ∧ 4000*k*resolution n^2 ≤ e^3*b ∧
    k*(B/(n:ℝ)^45+B^2*resolution n) + (2*Real.exp (-b/210)+2*k*B*resolution n +
        Real.exp (-e^3*b/370)) ≤ Real.exp (-e^3*b/400) := by
  have hn' : 1 ≤ (n:ℝ) := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  have hd : 0 ≤ resolution n := by unfold resolution;positivity
  have hr : resolution n ≤ 1/(n:ℝ)^5 := by
    have ht : Real.sqrt n ≤ n := by
      apply le_of_sq_le_sq _ hp.le
      rw [Real.sq_sqrt hp.le]
      nlinarith
    rw [resolution]
    refine (div_le_div_of_nonneg_right ht (by positivity)).trans ?_
    field_simp
    exact one_le_pow₀ hn'
  have hd' : resolution n ≤ 1 := hr.trans (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ hn') |>.trans_eq (by norm_num))
  have hh : 1 ≤ Real.sqrt b := Real.one_le_sqrt.mpr (by linarith)
  have hk' : (k:ℝ)*resolution n ≤ 1/n := by
    refine (mul_le_mul hk hr hd hp.le).trans ?_
    field_simp
    exact one_le_pow₀ hn'
  refine ⟨hk'.trans (by rw [div_le_div_iff₀ hp (by norm_num)];nlinarith),?_,?_⟩
  · have ht : (k:ℝ)*resolution n ≤ 1 := hk'.trans ((one_div_le_one_div_of_le zero_lt_one hn').trans_eq
      (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_left (show resolution n^2 ≤ resolution n by nlinarith)
      (Nat.cast_nonneg (α:=ℝ) k)]
  have hs : e^3*b ≤ b := mul_le_of_le_one_left (by linarith) (pow_le_one₀ he.le (by linarith))
  have hv' : 1/(n:ℝ) ≤ Real.exp (-e^3*b/400) := by
    rw [show 1/(n:ℝ) = Real.exp (-Real.log n) by rw [Real.exp_neg,Real.exp_log hp,one_div],Real.exp_le_exp];linarith
  have h₁ : Real.exp (-b/210) ≤ Real.exp (-e^3*b/400)/8 := by
    rw [le_div_iff₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_left (show (8:ℝ) ≤ Real.exp 7 by linarith [Real.add_one_le_exp 7])
      (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp];linarith
  have h₂ : Real.exp (-e^3*b/370) ≤ Real.exp (-e^3*b/400)/8 := by
    rw [le_div_iff₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_left (show (8:ℝ) ≤ Real.exp 7 by linarith [Real.add_one_le_exp 7])
      (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp];linarith
  have h₃ : (k:ℝ)*(B/(n:ℝ)^45+B^2*resolution n) + 2*k*B*resolution n ≤ 4/(n:ℝ)^2 := by
    have hh' : (n:ℝ)/(n:ℝ)^45 ≤ n/(n:ℝ)^5 :=
      div_le_div_of_nonneg_left hp.le (by positivity) (pow_le_pow_right₀ hn' (by decide))
    calc
      _ ≤ (n:ℝ)*(n/(n:ℝ)^5+n^2*(1/(n:ℝ)^5)) + 2*n*n*(1/(n:ℝ)^5) := by
        have hx : (B:ℝ)/(n:ℝ)^45 ≤ n/(n:ℝ)^5 := (div_le_div_of_nonneg_right hB (by positivity)).trans hh'
        gcongr
      _ ≤ _ := by field_simp;nlinarith
  have h₄ : 4/(n:ℝ)^2 ≤ (1/n)/2 := by field_simp;linarith
  linarith [Real.exp_pos (-e^3*b/400)]


theorem all_dimensions (he : 0 < e) (hu : e ≤ 1/20) :
    ∀ᶠ n : ℕ in atTop, ∀ {l k : ℕ} (mesh : Bool) (f : Fin k ↪ Fin (Sections.count e n))
      (u : Basis k l n) (U : Rotation n) (a : Fin l → ℝ) (p : ℝ),
      (∀ i, 0 ≤ a i ∧ a i ≤ 2*p) → 0 < p → (∑ i, a i) ≤ 2*p*rank e n →
      (source (Sections.count e n) (last n) n).real
        {x | ¬admissible mesh f u U a (Real.log (last n)) e p x} ≤
          Real.exp (-e^3*Real.log (last n)/400) := by
  filter_upwards [large 1000,Sections.margin he hu, rank_margin he hu 200000 (by norm_num),
    rank_margin he hu (100000/e^3) (by
      rw [le_div_iff₀ (by positivity)]
      linarith [pow_le_one₀ he.le (by linarith : e ≤ 1) (n:=3)])] with n hn h hs hh
  intro l k mesh f u U a p ha hp ht
  have hk : (k:ℝ) ≤ Sections.count e n := by
    exact_mod_cast (show k ≤ Sections.count e n by simpa using Fintype.card_le_of_injective f f.injective)
  have hb : 0 < (last n:ℝ) := by unfold last;positivity
  have hv : 100000 ≤ e^3*Real.log (last n) := by
    have hi := (le_mul_of_one_le_right (by positivity : 0 ≤ 100000/e^3)
      (by linarith [h.ranklow] : 1 ≤ (rank e n:ℝ))).trans hh.1
    linarith [(div_le_iff₀ (by positivity : 0 < e^3)).mp hi]
  obtain ⟨hd,hd',hm⟩ := rates hn (hk.trans h.tiny) h.small₂ he hu h.large hv (Real.log_le_log hb h.small₂)
  refine (failure mesh f u U _ h.dim ha hp he h.large ht h.rate
    ((mul_le_mul_of_nonneg_right hk (Real.log_nonneg (by norm_num))).trans h.uniform)
    (Real.exp_log hb).symm (hk.trans h.schur') ?_ hd hd').trans hm
  linarith [hs.2,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 65)) (Nat.cast_nonneg (α:=ℝ) k)]

structure Query (e : ℝ) (n : ℕ) where
  k : ℕ
  l : ℕ
  f : Fin k ↪ Fin (Sections.count e n)
  u : Basis k l n
  U : Rotation n
  a : Fin l → ℝ
  p : ℝ
  positive : 0 < p
  bounded : ∀ i, 0 ≤ a i ∧ a i ≤ 2*p
  total : (∑ i, a i) ≤ 2*p*rank e n

def Query.valid (q : Query e n) (mesh : Bool) (x : Source (Sections.count e n) (last n) n) :=
  admissible mesh q.f q.u q.U q.a (Real.log (last n)) e q.p x

theorem stage_two (he : 0 < e) (hu : e ≤ 1/20) :
    ∀ᶠ n : ℕ in atTop, ∀ (mesh : Bool) (M : ℕ) (X : ℝ) {I : Type} [Fintype I]
      (Q : I → Query e n), (Fintype.card I:ℝ) ≤ Real.exp X →
      800*X ≤ M*e^3*Real.log (last n) →
      (Pool.draws (source (Sections.count e n) (last n) n) M).real
        {Z | ¬∀ i, ∃ j, (Q i).valid mesh (Z j)} ≤ Real.exp (-X) := by
  filter_upwards [all_dimensions he hu] with n hn
  intro mesh M X I hI Q hq hM
  simp only [not_forall,not_exists]
  refine Pool.amplify _ M (fun i => {x | ¬(Q i).valid mesh x}) hq
    (a:=e^3*Real.log (last n)/400) (by linarith) (fun i => ?_)
  simpa only [Query.valid,neg_div,neg_mul] using
    hn mesh (Q i).f (Q i).u (Q i).U (Q i).a (Q i).p (Q i).bounded (Q i).positive (Q i).total

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block
