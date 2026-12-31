import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.ServiceRoot
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.MultiUser
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.GammaMeanField
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Mean-field convergence for collision ALOHA. Finite-N comparison inequalities
give matching limits without assuming convergence of maximizers. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.MeanField
open Filter Topology Real Set

/-- Pointwise consequence of the compact-uniform MGF expansion on [1,R).
For each evaluation point the MGF must eventually be finite. -/
def Expansion (A : ℕ → ArrivalLaw) (α R : ℝ) :=
  ∀ x : ℝ, 1 < x → x < R →
    (∀ᶠ N in atTop, ↑x < (A N).radius) ∧
    Tendsto (fun N : ℕ => (N:ℝ)*((A N).mgf x-1)) atTop (𝓝 (α*(x-1)))

def service (γ : ℝ) (N m : ℕ) := (γ/N)*(1-γ/N)^m
def atten (γ : ℝ) (N : ℕ) := (1-γ/N)^(N-1)

def feasible (B : ArrivalLaw) (γ : ℝ) (N : ℕ) := {s : ℝ | ∃ x y : ℝ,
  1 ≤ y ∧ y < x ∧ Summable (fun k => B.pmf k*x^k) ∧ Summable (fun k => B.pmf k*y^k) ∧
  (∀ m ≤ N-1, phi1mCapture B N m (service γ N m) x y < 1) ∧ s = log x}

variable {A : ℕ → ArrivalLaw} {γ α R : ℝ}

lemma slope_limit (h : Expansion A α R) {x : ℝ} (hx : 1 < x) (hxR : x < R) :
    Tendsto (fun N : ℕ => (N:ℝ)*(A N).slope x) atTop (𝓝 α) := by
  obtain ⟨he,ht⟩ := h x hx hxR
  have hh := ht.div_const (x-1)
  rw [mul_div_cancel_right₀ _ (sub_pos.mpr hx).ne'] at hh
  refine hh.congr' ?_
  filter_upwards [he] with N hN
  rw [← (A N).slope_mul hx.le hN,← mul_assoc,mul_div_cancel_right₀ _ (sub_pos.mpr hx).ne']

lemma sample_bound (B : ArrivalLaw) (h : ↑(2:ℝ) < B.radius) :
    4 * B.slope (3/2) - 3 * B.slope 2 ≤ B.mean := by
  have hh : ↑(3/2:ℝ) < B.radius :=
    (WithTop.coe_lt_coe.mpr (by norm_num : (3/2:ℝ) < 2)).trans h
  have hk (k : ℕ) : 4*(3/2:ℝ)^k ≤ (1:ℝ)^k+3*2^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      simp only [one_pow,pow_succ] at ih ⊢
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
  rw [sub_le_iff_le_add,← B.slope_one,ArrivalLaw.slope,ArrivalLaw.slope,ArrivalLaw.slope,
    ← tsum_mul_left,← tsum_mul_left,← Summable.tsum_add
      (B.slope_summable le_rfl B.one_lt_radius)
      ((B.slope_summable (by norm_num) h).mul_left 3)]
  refine Summable.tsum_le_tsum ?_ ((B.slope_summable (by norm_num) hh).mul_left _)
    ((B.slope_summable le_rfl B.one_lt_radius).add
      ((B.slope_summable (by norm_num) h).mul_left _))
  intro k
  have he := Finset.sum_le_sum (s := Finset.range k) (fun j _ => hk j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at he
  unfold ArrivalLaw.slopeTerm
  linarith [mul_le_mul_of_nonneg_left he (B.pmf_nonneg k)]

lemma mean_limit (h : Expansion A α R) (hR : 2 < R) :
    Tendsto (fun N : ℕ => (N:ℝ)*(A N).mean) atTop (𝓝 α) := by
  have h₂ := slope_limit h (by norm_num) hR
  have h₁ := slope_limit h (by norm_num : (1:ℝ) < 3/2) (by linarith)
  have hlo := (h₁.const_mul 4).sub (h₂.const_mul 3)
  rw [show 4*α-3*α = α by ring] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo h₂
  · filter_upwards [(h 2 (by norm_num) hR).1] with N hN
    linarith only [mul_le_mul_of_nonneg_left (sample_bound (A N) hN) (Nat.cast_nonneg N : 0 ≤ (N:ℝ))]
  filter_upwards [(h 2 (by norm_num) hR).1] with N hN
  have hw := (A N).slope_mono le_rfl (by norm_num) hN
  rw [ArrivalLaw.slope_one] at hw
  exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)

lemma atten_limit (γ : ℝ) : Tendsto (atten γ) atTop (𝓝 (exp (-γ))) := by
  have h := Real.tendsto_one_add_div_pow_exp (-γ)
  simp only [neg_div,← sub_eq_add_neg] at h
  have hg : Tendsto (fun N : ℕ => 1-γ/N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul γ)
      |>.congr (by intro n; simp [div_eq_mul_inv])
  have hh := h.div hg one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hg.eventually (lt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with N hN hn
  cases N with
  | zero => omega
  | succ n => simp only [Pi.div_apply,atten,Nat.add_sub_cancel,pow_succ,mul_div_cancel_right₀ _ hN.ne']


def cN (A : ℕ → ArrivalLaw) (γ : ℝ) (N : ℕ) :=
  (N:ℝ)*(A N).mean*(1-γ/N)

def cut (c γ D : ℝ) := γ/c - (D⁻¹-1)

lemma elimination {x t c D : ℝ} (hx : 1 < x) (hc : 0 < c) (hg : 0 < γ)
    (hd : 0 < D) (hcd : c < γ*D)
    (h₁ : c*(x-1+t) < γ*(1-x⁻¹))
    (h₂ : c*(x-1+t) < γ*D*(1-x⁻¹+t)) : x < cut c γ D := by
  have hx' := zero_lt_one.trans hx
  have ha := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
  have he : γ*D*c*(x-1) < (γ*D*γ-γ*c+γ*D*c)*(1-x⁻¹) := by
    linarith only [mul_lt_mul_of_pos_left h₁ (sub_pos.mpr hcd),mul_lt_mul_of_pos_left h₂ hc]
  have he' : γ*D*c*(1-x⁻¹)*x < γ*D*c*(1-x⁻¹)*cut c γ D := by
    convert he using 1
    · field_simp
    · unfold cut; field_simp; ring
  exact lt_of_mul_lt_mul_left he' (by positivity)

lemma mgf_ge_linear_finite {B : ArrivalLaw} {x : ℝ} (hx : 1 ≤ x)
    (hr : Summable (fun k => B.pmf k*x^k)) : 1-B.mean+B.mean*x ≤ B.mgf x := by
  have hs : Summable B.pmf := by simpa using B.summable_mgf 1 zero_le_one B.one_lt_radius
  have ht : Summable (fun k : ℕ => (k:ℝ)*B.pmf k) := by
    simpa using B.summable_mgfDeriv 1 zero_le_one B.one_lt_radius
  have he (k : ℕ) : B.pmf k + (k:ℝ)*B.pmf k*(x-1) ≤ B.pmf k*x^k := by
    have hh := one_add_mul_sub_le_pow (show -1 ≤ x by linarith) k
    linarith [mul_le_mul_of_nonneg_left hh (B.pmf_nonneg k)]
  have h := Summable.tsum_le_tsum he (hs.add (ht.mul_right (x-1))) hr
  rw [hs.tsum_add (ht.mul_right (x-1)),tsum_mul_right,B.pmf_tsum_one,B.mean_eq] at h
  unfold ArrivalLaw.mgf; linarith

lemma mgf_product_lower {B : ArrivalLaw} {x y : ℝ}
    (hx : 1 < x) (hy : 1 ≤ y) (hr : Summable (fun k => B.pmf k*x^k))
    (hRy : Summable (fun k => B.pmf k*y^k)) (m : ℕ) :
    B.mean * (x-1 + m * (1-y⁻¹)) ≤ B.mgf x * (B.mgf y)^m - 1 := by
  have hy₀ := zero_lt_one.trans_le hy
  have hm := mgf_ge_linear_finite hy hRy
  have hn : 1 < B.mgf x := by
    linarith [mgf_ge_linear_finite hx.le hr,mul_pos B.mean_pos (sub_pos.mpr hx)]
  have h₁ : B.mean*(1-y⁻¹) ≤ B.mgf y-1 := by
    have he : 1-y⁻¹ ≤ y-1 := by
      field_simp; nlinarith [sq_nonneg (y-1)]
    linarith [mul_le_mul_of_nonneg_left he B.mean_pos.le]
  have hm' : 1 ≤ B.mgf y := by linarith [mul_nonneg B.mean_pos.le (sub_nonneg.mpr hy)]
  have h₂ := one_add_mul_sub_le_pow (show -1 ≤ B.mgf y by linarith) m
  have h₃ : 1 ≤ (B.mgf y)^m := one_le_pow₀ hm'
  linarith [mgf_ge_linear_finite hx.le hr,
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m : (0:ℝ) ≤ m),
    mul_nonneg (sub_nonneg.mpr hn.le) (sub_nonneg.mpr h₃)]

lemma compare {N γ M u v w : ℝ} (hN : 0 < N) (hp : 0 < 1-γ/N)
    (hw : w ≤ M-1) (hw' : 0 ≤ w) (hm : M*(1-γ/N) < 1)
    (h : M*(1-γ/N*u*v) < 1) : N*w*(1-γ/N) < γ*u*v := by
  have hu : N*w < M*(γ*u*v) := by
    have he := mul_lt_mul_of_pos_left h hN
    field_simp at he
    linarith [mul_le_mul_of_nonneg_left hw hN.le]
  have hm' : 0 < M := by linarith
  have hs : 0 < γ*u*v :=
    pos_of_mul_pos_right ((mul_nonneg hN.le hw').trans_lt hu) hm'.le
  exact (mul_lt_mul_of_pos_right hu hp).trans_le (by
    linarith only [mul_lt_mul_of_pos_right hm hs])

lemma finite_bound {N : ℕ} (hN : 0 < (N:ℝ)) (hp : 0 < 1-γ/N)
    (hg : 0 < γ) (hcd : cN A γ N < γ*atten γ N) {s : ℝ}
    (h : s ∈ feasible (A N) γ N) : s ≤ log (cut (cN A γ N) γ (atten γ N)) := by
  obtain ⟨x,y,hy,hxy,hr,hyr,hf,rfl⟩ := h
  have hx := hy.trans_lt hxy
  have hn := (A N).mean_pos
  have hx' := zero_lt_one.trans hx
  have hc : 0 < cN A γ N := by unfold cN; positivity
  have hd : 0 < atten γ N := by unfold atten; positivity
  let M := (A N).mgf x * ((A N).mgf y)^(N-1)
  have hw := mgf_product_lower hx hy hr hyr (N-1)
  have hw' : 0 ≤ (A N).mean * (x-1+((N-1:ℕ):ℝ)*(1-y⁻¹)) :=
    mul_nonneg hn.le (add_nonneg (sub_nonneg.mpr hx.le)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hy))))
  have hm' : 0 < M := by unfold M; linarith
  have h₀ := hf 0 (Nat.zero_le _)
  have h₁ := hf (N-1) le_rfl
  simp only [phi1mCapture,service,Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one] at h₀ h₁
  have hm : M*(1-γ/N) < 1 := by
    have hu : 1-γ/N ≤ 1-γ/N*(1-x⁻¹) := by linarith [mul_pos (div_pos hg hN) (inv_pos.mpr hx')]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu hm'.le) h₀
  apply Real.log_le_log hx'
  apply le_of_lt
  apply elimination (t := ((N-1:ℕ):ℝ)*(1-y⁻¹)) hx hc hg hd hcd
  · have he := compare (u := 1) (v := 1-x⁻¹) hN hp hw hw' hm (by simpa using h₀)
    unfold cN
    linarith only [he]
  · have he := compare hN hp hw hw' hm h₁
    unfold cN atten
    linarith only [he]


lemma product_test {B : ArrivalLaw} {x y t u v : ℝ} {N : ℕ} (hN : 0 < (N:ℝ))
    (hy : 1 ≤ y) (hxy : y < x) (hr : ↑x < B.radius) (ht : ((N-1:ℕ):ℝ)*(y-1) = t)
    (h : (N:ℝ)*(B.mgf x-1) + t*(N*B.slope x) < B.mgf x*γ*u*v) :
    B.mgf x*(B.mgf y)^(N-1)*(1-γ/N*u*v) < 1 := by
  have hyr := (WithTop.coe_lt_coe.mpr hxy).trans hr
  have hm := B.mgf_pos (zero_lt_one.trans_le hy) hyr
  have hm' : 1 ≤ B.mgf y := by
    linarith [B.mgf_ge_linear hy hyr,mul_nonneg B.mean_pos.le (sub_nonneg.mpr hy)]
  have he : 1-t*B.slope x ≤ ((B.mgf y)⁻¹)^(N-1) := by
    have hu := mul_le_mul_of_nonneg_right (B.slope_mono hy hxy.le hr) (sub_nonneg.mpr hy)
    rw [B.slope_mul hy hyr] at hu
    have h' : 1-(B.mgf y)⁻¹ ≤ B.mgf y - 1 := by
      field_simp; nlinarith [sq_nonneg (B.mgf y-1)]
    apply le_trans _ (one_add_mul_sub_le_pow (show -1 ≤ (B.mgf y)⁻¹ by
      linarith [inv_pos.mpr hm]) (N-1))
    rw [← ht]
    linarith only [mul_le_mul_of_nonneg_left (h'.trans hu)
      (show 0 ≤ ((N-1:ℕ):ℝ) by positivity)]
  have h' : B.mgf x*(1-γ/N*u*v) < 1-t*B.slope x := by
    field_simp
    linarith only [h]
  rw [inv_pow] at he
  rw [mul_right_comm]
  rw [← one_div] at he
  exact (lt_div_iff₀ (pow_pos hm _)).mp (h'.trans_le he)

lemma all_endpoints {B : ArrivalLaw} {x y : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hg : 0 < γ) (hp : 0 < 1-γ/N) (hy : 1 ≤ y) (hxy : y < x) (hr : ↑x < B.radius)
    (h₁ : phi1mCapture B N 0 (service γ N 0) x y < 1)
    (h₂ : phi1mCapture B N (N-1) (service γ N (N-1)) x y < 1) :
    log x ∈ feasible B γ N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he (m : ℕ) (_ : m ≤ N-1) : 0 < service γ N m :=
    mul_pos (div_pos hg hn) (pow_pos hp _)
  have hl (m : ℕ) (_ : m+2 ≤ N-1) :
      service γ N m * service γ N (m+2) ≤ (service γ N (m+1))^2 := by
    unfold service
    apply le_of_eq
    ring
  refine ⟨x,y,hy,hxy,B.summable_mgf x (by linarith) hr,
    B.summable_mgf y (by linarith) ((WithTop.coe_lt_coe.mpr hxy).trans hr),?_,rfl⟩
  intro m hm
  exact (thm8_part1_logconcave_collapse B N hN _ he hl (hy.trans_lt hxy) hr hy
    ((WithTop.coe_lt_coe.mpr hxy).trans hr) m hm).trans_lt (max_lt h₁ h₂)

lemma mgf_limit (h : Expansion A α R) {x : ℝ} (hx : 1 < x) (hxR : x < R) :
    Tendsto (fun N => (A N).mgf x) atTop (𝓝 1) := by
  have ht := ((h x hx hxR).2.mul tendsto_natCast_atTop_atTop.inv_tendsto_atTop).add_const 1
  rw [mul_zero,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  change (N:ℝ)*((A N).mgf x - 1)*(N:ℝ)⁻¹+1 = _
  field_simp; ring

lemma small_limit (γ : ℝ) : Tendsto (fun N : ℕ => 1-γ/N) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul γ)
    |>.congr (by intro n; simp [div_eq_mul_inv])

lemma eventually_feasible (h : Expansion A α R) (ha : 0 < α) (hg : 0 < γ)
    (hR : 1+γ/α < R) {x : ℝ} (hx : 1 < x) (hxl : x < γ/α-(exp γ-1)) :
    ∀ᶠ N in atTop, log x ∈ feasible (A N) γ N := by
  have hxR : x < R := by linarith [exp_pos γ]
  have hxp := zero_lt_one.trans hx
  let d := 1-x⁻¹
  let t := (exp γ-1)*d
  have hd : 0 < d := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
  have ht : 0 < t := mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr hg)) hd
  have hslack : α*(x-1)+t*α < 1*γ*1*d := by
    have h₀ : x-1 = x*d := by unfold d; field_simp
    have hh := (lt_div_iff₀ ha).mp ((lt_sub_iff_add_lt).mp hxl)
    rw [h₀]
    unfold t
    linarith only [mul_lt_mul_of_pos_right hh hd]
  have he : 1*γ*exp (-γ)*(d+t/1) = 1*γ*1*d := by
    unfold t
    rw [exp_neg]
    field_simp
    ring
  let y := fun N : ℕ => 1+t/((N-1:ℕ):ℝ)
  have hy : Tendsto y atTop (𝓝 1) := by
    have hn : Tendsto (fun N : ℕ => ((N-1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
    simpa [y,div_eq_mul_inv] using (hn.inv_tendsto_atTop.const_mul t).const_add 1
  have hs := (h x hx hxR).2.add ((slope_limit h hx hxR).const_mul t)
  have hu := (mgf_limit h hx hxR).mul_const γ
  have hu₀ := (hu.mul_const 1).mul_const d
  have hu₁ := (hu.mul (atten_limit γ)).mul
    (((tendsto_const_nhds (x := t)).div hy one_ne_zero).const_add d)
  have h₀ := hs.eventually_lt hu₀ hslack
  have h₁ := hs.eventually_lt hu₁ (hslack.trans_eq he.symm)
  filter_upwards [h₀,h₁,(h x hx hxR).1,(small_limit γ).eventually (lt_mem_nhds zero_lt_one),
    hy.eventually (gt_mem_nhds hx),eventually_ge_atTop 2] with N h₀' h₁' hr hp hyx hn
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hr' : 0 < ((N-1:ℕ):ℝ) := by exact_mod_cast (show 0 < N-1 by omega)
  have hy' : 1 ≤ y N := le_add_of_nonneg_right (div_pos ht hr').le
  have hty : ((N-1:ℕ):ℝ)*(y N-1) = t := by unfold y; field_simp; ring
  have hy₀ := zero_lt_one.trans_le hy'
  have hty' : d+((N-1:ℕ):ℝ)*(1-(y N)⁻¹) = d+t/y N := by
    rw [← hty]
    field_simp
  apply all_endpoints hn hg hp hy' hyx hr
  · simpa only [phi1mCapture,service,Nat.cast_zero,zero_mul,add_zero,pow_zero,d] using
      product_test (γ := γ) (u := 1) (v := d) hn' hy' hyx hr hty h₀'
  · unfold phi1mCapture service
    rw [show 1-x⁻¹ = d by rfl,hty']
    exact product_test (γ := γ) (u := atten γ N) (v := d+t/y N) hn' hy' hyx hr hty h₁'

/-- The entire finite-N supremum converges. The domain includes finite PGF
values at a convergence radius, even when the law is non-steep. -/
theorem thm9_part2_limit (h : Expansion A α R) (ha : 0 < α) (hg : 0 < γ)
    (hs : α < γ*exp (-γ)) (hR : 1+γ/α < R) :
    Tendsto (fun N => sSup (feasible (A N) γ N)) atTop
      (𝓝 (log (γ/α-(exp γ-1)))) ∧
      log (γ*exp (-γ)/α) < log (γ/α-(exp γ-1)) := by
  obtain ⟨ha₁,ha₂,_,hlt,_⟩ := thm9_part2_mf_limit_opt hg ha hs
  let x := γ/α-(exp γ-1)
  have hx : 1 < x := ha₁.trans ha₂
  have hr : 2 < R := by
    unfold x at hx
    linarith [one_lt_exp_iff.mpr hg]
  have hc : Tendsto (cN A γ) atTop (𝓝 α) := by
    have ht := (mean_limit h hr).mul (small_limit γ)
    rw [mul_one] at ht
    exact ht
  have hd := atten_limit γ
  let U := fun N => cut (cN A γ N) γ (atten γ N)
  have hu : Tendsto U atTop (𝓝 x) := by
    have ht := ((tendsto_const_nhds (x := γ)).div hc ha.ne').sub
      ((hd.inv₀ (exp_pos _).ne').sub_const 1)
    rw [← exp_neg,neg_neg] at ht
    exact ht
  have hb : ∀ᶠ N in atTop, ∀ s ∈ feasible (A N) γ N, s ≤ log (U N) := by
    filter_upwards [hc.eventually_lt (hd.const_mul γ) hs,
      (small_limit γ).eventually (lt_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with N hcd hp hn
    exact fun s hs' => finite_bound (by exact_mod_cast hn) hp hg hcd hs'
  refine ⟨tendsto_order.mpr ⟨?_,?_⟩,hlt⟩
  · intro b hbx
    have he : exp b < x := (lt_log_iff_exp_lt (zero_lt_one.trans hx)).mp hbx
    obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hx he)
    have hx' := (le_max_left _ _).trans_lt ht
    filter_upwards [hb,eventually_feasible h ha hg hR hx' ht'] with N hN hm
    exact lt_of_lt_of_le ((lt_log_iff_exp_lt (zero_lt_one.trans hx')).mpr
      ((le_max_right _ _).trans_lt ht)) (le_csSup ⟨_,hN⟩ hm)
  intro b hxb
  obtain ⟨t,ht,ht'⟩ := exists_between hx
  filter_upwards [hb,eventually_feasible h ha hg hR ht ht',
    (hu.log (zero_lt_one.trans hx).ne').eventually (gt_mem_nhds hxb)] with N hN hm hu'
  exact lt_of_le_of_lt (csSup_le ⟨_,hm⟩ hN) hu'

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.MeanField
