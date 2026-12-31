import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.StoppedTrace

/-! Separating the coarse label divergence from the output divergence. -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers
open Real MeasureTheory Filter
open scoped Classical

namespace Mass
variable (x : Mass)
def S := x.B + x.H
def coarse := log (1-x.U+x.h) + term x.U x.h
def coarseDensity := term x.M x.H - term x.T x.S

theorem coarse_eq : x.T*x.coarse = x.coarseDensity := by
  by_cases h : 0 < x.T
  · have et : 1 - x.U + x.h = x.S/x.T := by
      change 1-x.M/x.T+x.H/x.T = (x.B+x.H)/x.T
      field_simp
      rw [T]; ring
    rw [coarse,et,coarseDensity,mul_add,term,term,term]
    change x.T*log (x.S/x.T) + x.T*(x.U*log ((x.M/x.T)/(x.H/x.T))) = _
    rw [div_div_div_cancel_right₀ h.ne',← mul_assoc x.T x.U,mul_comm x.T x.U,
      x.mass_U,show x.S/x.T=(x.T/x.S)⁻¹ by rw [inv_div],log_inv]
    ring
  have ht : x.T=0 := le_antisymm (le_of_not_gt h) x.ht
  simp [coarseDensity,term,ht,(x.off h).2.2]

theorem coarse_add : x.coarseDensity = x.T*log (x.S/x.T) + term x.M x.H := by
  rw [coarseDensity,term,term,show x.S/x.T=(x.T/x.S)⁻¹ by rw [inv_div],log_inv]
  ring

theorem s_pos (sup : 0 < x.M → 0 < x.H) (ht : 0 < x.T) : 0 < x.S := by
  unfold S
  rcases x.bnonneg.eq_or_lt with e|e
  · rw [← e,zero_add]
    apply sup
    rwa [T,← e,zero_add] at ht
  exact add_pos_of_pos_of_nonneg e x.hh

end Mass
namespace Decoder
variable {Ω C ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, AddGroup (R i)]
  [Fintype C] [Fintype ι] (d : Decoder μ C R)

def limit (R : ι → Type*) [∀ i, Fintype (R i)] := 1 + ∑ i, (Fintype.card (R i) : ℝ)

theorem loss_dom (y : Ω) : (d.raw y).M ≤ limit R * (d.raw y).H := by
  change (∑ i, d.loss i y) ≤ _ * (∑ i, d.released i y)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (d.dominates i y).trans (mul_le_mul_of_nonneg_right ?_ (d.released_nonneg i y))
  exact (Finset.single_le_sum (f := fun i => (Fintype.card (R i) : ℝ))
    (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

theorem iS : Integrable (fun y => (d.raw y).S) μ := d.densities.iB.add d.densities.iH

theorem iLoss : Integrable (fun y => term (d.raw y).M (d.raw y).H) μ :=
  Prefix.Code.term_int d.densities.iM d.densities.iH (fun y => (d.raw y).hm)
    (fun y => (d.raw y).hh) (show 0 < limit R by unfold limit; positivity) d.loss_dom

theorem iOutput : Integrable (fun y => term (d.raw y).T (d.raw y).S) μ := by
  apply Prefix.Code.term_int d.densities.iT d.iS (fun y => (d.raw y).ht)
    (fun y => add_nonneg (d.raw y).bnonneg (d.raw y).hh) (show 0 < limit R by unfold limit; positivity)
  intro y
  rw [Mass.T,Mass.S,mul_add]
  refine add_le_add ?_ (d.loss_dom y)
  exact le_mul_of_one_le_left (d.raw y).bnonneg (le_add_of_nonneg_right (by positivity))

theorem iCoarse : Integrable (fun y => (d.raw y).coarseDensity) μ := d.iLoss.sub d.iOutput

theorem coarse_bound : (∫ y, (d.raw y).T*(d.raw y).coarse ∂μ) ≤
    ∫ y, term (d.raw y).M (d.raw y).H ∂μ := by
  have h := integral_mono (d.densities.iM.sub d.densities.iH) d.iOutput (fun y => by
    change (d.raw y).M - (d.raw y).H ≤ _
    have e := tangent (d.raw y).ht (add_nonneg (d.raw y).bnonneg (d.raw y).hh)
      ((d.raw y).s_pos (d.support y))
    rwa [add_sub_add_left_eq_sub] at e)
  have he : (∫ y, (d.raw y).M ∂μ) = ∫ y, (d.raw y).H ∂μ := by
    change (∫ y, ∑ i, d.loss i y ∂μ) = ∫ y, ∑ i, d.released i y ∂μ
    rw [integral_finsetSum _ (f:=d.loss) (fun i _ => d.loss_integrable i),
      integral_finsetSum _ (f:=d.released) (fun i _ => d.densities.ir i)]
    simp_rw [d.symmetry]
  erw [integral_sub d.densities.iM d.densities.iH] at h
  change (∫ y, (d.raw y).M ∂μ) - (∫ y, (d.raw y).H ∂μ) ≤ _ at h
  rw [he,sub_self] at h
  simp_rw [Mass.coarse_eq,Mass.coarseDensity]
  rw [integral_sub d.iLoss d.iOutput]
  exact sub_le_self _ h

end Decoder

namespace Bits

variable {C I : Type*} [Fintype C] [Fintype I]
def bucket (e : C → I → Bool) (w : C → ℝ) (i : I) (b : Bool) :=
  ∑ c, if e c i = b then w c else 0

def push (e : C → I → Bool) (w : C → ℝ) (x : I → Bool) :=
  ∑ c, if e c = x then w c else 0

omit [Fintype I] in
theorem bucket_sum (e : C → I → Bool) (w : C → ℝ) (i : I) :
    (∑ b, bucket e w i b) = ∑ c, w c := by
  unfold bucket
  rw [Finset.sum_comm]
  simp

omit [Fintype I] in
theorem bucket_nn (e : C → I → Bool) (w : C → ℝ) (hw : ∀ c, 0 ≤ w c) (i : I) (b : Bool) :
    0 ≤ bucket e w i b :=
  Finset.sum_nonneg fun _ _ => by split; exact hw _; exact le_rfl

theorem missed (e : C → I → Bool) (inj : Function.Injective e)
    (w v : C → ℝ) (h : ∀ c, v c ≤ w c) (hv : ∀ c, 0 ≤ v c)
    (q : I → Bool → ℝ) (hw : ∀ c, w c = prod q (e c)) (hq : ∀ i b, 0 ≤ q i b)
    {M : ℝ} (hm : 0 ≤ M) (mass : ∑ c, (w c-v c) = M) :
    ∃ p : (I → Bool) → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧ (∀ x, M*p x ≤ prod q x) ∧
      ∀ i b, bucket e w i b = bucket e v i b + M*marginal p i b := by
  let f (x : I → Bool) := push e (fun c => w c - v c) x
  have hf (x : I → Bool) : 0 ≤ f x :=
    Finset.sum_nonneg fun _ _ => by split; exact sub_nonneg.mpr (h _); exact le_rfl
  have s : ∑ x, f x = M := by
    unfold f push
    rw [Finset.sum_comm]
    simpa using mass
  have dom (x : I → Bool) : f x ≤ prod q x := by
    by_cases hx : ∃ c, e c = x
    · obtain ⟨c,rfl⟩ := hx
      simp only [f,push,inj.eq_iff, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      exact (sub_le_self _ (hv c)).trans_eq (hw c)
    push Not at hx
    simp only [f,push,hx,ite_false,Finset.sum_const_zero]
    exact Finset.prod_nonneg fun _ _ => hq _ _
  obtain ⟨p,hp,sp,ep⟩ : ∃ p : (I → Bool) → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
      ∀ x, M*p x = f x := by
    rcases hm.eq_or_lt with e|e
    · refine ⟨fun x => if x = (fun _ => false) then 1 else 0,fun _ => by dsimp; split <;> norm_num,
        by simp,?_⟩
      intro x
      rw [← e,zero_mul]
      exact le_antisymm (hf x) ((Finset.single_le_sum (f:=f) (fun _ _ => hf _)
        (Finset.mem_univ x)).trans_eq (s.trans e.symm))
    exact ⟨fun x => f x/M,fun x => div_nonneg (hf x) e.le,
      by rw [← Finset.sum_div,s,div_self e.ne'],fun _ => mul_div_cancel₀ _ e.ne'⟩
  refine ⟨p,hp,sp,fun x => (ep x).trans_le (dom x),?_⟩
  intro i b
  rw [marginal,← Finset.sum_filter,Finset.mul_sum]
  simp only [ep,f,push]
  rw [Finset.sum_comm]
  simp [bucket]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  split <;> ring

def risk (e : C → I → Bool) (w v : C → ℝ) (q : I → Bool → ℝ) (x : Mass) :=
  x.T * ∑ i, ∑ b, term (bucket e w i b / x.T) ((bucket e v i b + x.H*q i b) / x.S)

theorem risk_bounds (e : C → I → Bool) (inj : Function.Injective e)
    (w v : C → ℝ) (h : ∀ c, v c ≤ w c) (hv : ∀ c, 0 ≤ v c)
    (q : I → Bool → ℝ) (hw : ∀ c, w c = prod q (e c)) (hq : ∀ i b, 0 ≤ q i b)
    (sq : ∀ i, ∑ b, q i b = 1) (x : Mass) (sup : 0 < x.M → 0 < x.H)
    (ht : ∑ c, w c = x.T) (hs : ∑ c, v c = x.B) :
    0 ≤ risk e w v q x ∧ risk e w v q x ≤
      Fintype.card I*x.coarseDensity + x.M*log (1/x.M) := by
  by_cases t : 0 < x.T
  swap
  · have z := (x.off t).2.2
    have h0 : x.T = 0 := le_antisymm (le_of_not_gt t) x.ht
    simp [risk,h0,z,Mass.coarseDensity,term]
  have s := x.s_pos sup t
  obtain ⟨p,hp,sp,dom,m⟩ := missed e inj w v h hv q hw hq x.hm
    (by rw [Finset.sum_sub_distrib,ht,hs,Mass.T]; ring)
  constructor
  · apply mul_nonneg t.le
    apply Finset.sum_nonneg
    intro i _
    let P (b : Bool) := bucket e w i b/x.T
    let Q (b : Bool) := (bucket e v i b+x.H*q i b)/x.S
    have sn : ∑ b, P b = 1 := by
      unfold P
      rw [← Finset.sum_div,bucket_sum,ht,div_self t.ne']
    have sm : ∑ b, Q b = 1 := by
      unfold Q
      rw [← Finset.sum_div,Finset.sum_add_distrib,bucket_sum,hs,← Finset.mul_sum,sq,
        mul_one,← Mass.S,div_self s.ne']
    have pn (b : Bool) : 0 ≤ P b :=
      div_nonneg (bucket_nn _ _ (fun c => (hv c).trans (h c)) _ _) t.le
    have qn (b : Bool) : 0 ≤ Q b :=
      div_nonneg (add_nonneg (bucket_nn _ _ hv _ _) (mul_nonneg x.hh (hq _ _))) s.le
    have ss (b : Bool) (hb : 0 < P b) : 0 < Q b := by
      have he := (div_pos_iff_of_pos_right t).mp hb
      rw [m] at he
      apply div_pos _ s
      rcases (bucket_nn e v hv i b).eq_or_lt with h0|h0
      · rw [← h0,zero_add] at he ⊢
        have hm := pos_of_mul_pos_left he (pos p hp i b)
        have hg := pos_of_mul_pos_right he x.hm
        obtain ⟨z,hz⟩ : ∃ z : I → Bool, 0 < (if z i = b then p z else 0) := by
          by_contra! hn
          exact (not_le.mpr hg) (Finset.sum_nonpos fun z _ => hn z)
        split at hz
        · rename_i hz'
          rw [← hz']
          exact mul_pos (sup hm) (prod_pos q hq z ((mul_pos hm hz).trans_le (dom z)) i)
        exact False.elim (lt_irrefl _ hz)
      exact add_pos_of_pos_of_nonneg h0 (mul_nonneg x.hh (hq _ _))
    have l := log_sum P Q pn qn ss
    rw [sn,sm,term,div_self one_ne_zero,log_one,mul_zero] at l
    exact l
  rw [Mass.coarse_add,risk]
  simp_rw [m]
  exact pointwise (bucket e v) q p (bucket_nn e v hv) x.hm x.hh hp hq t s sup
    (fun i => by rw [bucket_sum,hs];rfl) sp dom

end Bits
end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers
