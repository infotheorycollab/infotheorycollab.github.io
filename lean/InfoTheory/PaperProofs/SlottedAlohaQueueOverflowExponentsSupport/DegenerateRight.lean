import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Flux
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Drift
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.FinitePhase

/-! Slowly varying bounded phase weights for a queue with skip-free service.
The first K ratios are c, consecutive ratios differ by at most d, and the
weight eventually stops growing. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Taper
open Real Filter Topology Finset Set

variable {K : ℕ} {c d : ℝ}

def ratio (K : ℕ) (c d : ℝ) (n : ℕ) := max 1 (c-d*((n-K : ℕ):ℝ))
def H (K : ℕ) (c d : ℝ) (n : ℕ) := ∏ j ∈ range n, ratio K c d j

lemma one (K : ℕ) (c d : ℝ) (n : ℕ) : 1 ≤ ratio K c d n := le_max_left _ _
lemma bound (hc : 1 ≤ c) (hd : 0 < d) (K n : ℕ) : ratio K c d n ≤ c :=
  max_le hc (sub_le_self _ (by positivity))
lemma pos (K : ℕ) (c d : ℝ) (n : ℕ) : 0 < H K c d n :=
  prod_pos (fun j _ => zero_lt_one.trans_le (one K c d j))
lemma start (hc : 1 ≤ c) (K : ℕ) (d : ℝ) : ratio K c d K = c := by
  simp [ratio,max_eq_right hc]
lemma slower (hd : 0 < d) (K : ℕ) (c : ℝ) : Antitone (ratio K c d) := by
  intro i j hij
  exact max_le_max le_rfl (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_right hij K) hd.le) _)

lemma step (K : ℕ) (c d : ℝ) (n : ℕ) : H K c d (n+1) = H K c d n * ratio K c d n :=
  prod_range_succ _ n

lemma bounded (hc : 1 ≤ c) (hd : 0 < d) (K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, H K c d n ≤ M := by
  obtain ⟨m,hm⟩ := exists_nat_gt (c/d)
  rw [div_lt_iff₀ hd] at hm
  have hm' : ∀ n, m+K ≤ n → ratio K c d n = 1 := by
    intro n hn
    have ht : (m:ℝ) ≤ ((n-K:ℕ):ℝ) := by exact_mod_cast (show m ≤ n-K by omega)
    exact max_eq_left (by linarith [mul_le_mul_of_nonneg_left ht hd.le])
  refine ⟨c^(m+K),pow_pos (zero_lt_one.trans_le hc) _,?_⟩
  intro n
  induction n with
  | zero => simpa [H] using one_le_pow₀ hc (n:=m+K)
  | succ n ih =>
    rw [step]
    rcases le_or_gt (m+K) n with hn|hn
    · simpa [hm' n hn] using (show H K c d n * ratio K c d n ≤ c^(m+K)
        by rw [hm' n hn,mul_one]; exact ih)
    have hh : H K c d (n+1) ≤ ∏ _j ∈ range (n+1), c :=
      prod_le_prod₀ (fun i _ => zero_le_one.trans (one K c d i)) (fun i _ => bound hc hd K i)
    rw [prod_const,card_range,step] at hh
    exact hh.trans (pow_le_pow_right₀ hc hn)

lemma growth (hd : 0 < d) {i j k : ℕ} (hk : i+k ≤ j) :
    H K c d i * (ratio K c d j)^k ≤ H K c d (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← Nat.add_assoc,step]
    exact mul_le_mul (ih (by omega)) (slower hd K c (show i+k ≤ j by omega))
      (zero_le_one.trans (one _ _ _ _)) (pos _ _ _ _).le

lemma gap (hd : 0 < d) (K : ℕ) (c : ℝ) (n : ℕ) :
    ratio K c d n ≤ ratio K c d (n+1+K) + d*((K:ℝ)+1) := by
  have h₀ := one K c d (n+1+K)
  have h₁ : c-d*((n+1+K-K:ℕ):ℝ) ≤ ratio K c d (n+1+K) := le_max_right _ _
  have h₂ : (n:ℝ) ≤ ((n-K:ℕ):ℝ)+K := by exact_mod_cast (show n ≤ n-K+K by omega)
  rw [Nat.add_sub_cancel] at h₁
  push_cast at h₁
  refine max_le (h₀.trans (le_add_of_nonneg_right (by positivity))) ?_
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hd.le]

lemma back (hd : 0 < d) (K : ℕ) (c : ℝ) (n : ℕ) :
    H K c d (n+1)*((ratio K c d (n+1+K))⁻¹-d*((K:ℝ)+1)) ≤ H K c d n := by
  let r := ratio K c d (n+1+K)
  let s := ratio K c d n
  have hr : 1 ≤ r := one _ _ _ _
  have hs : 1 ≤ s := one _ _ _ _
  have hr₀ := zero_lt_one.trans_le hr
  have hsr : 1 ≤ s*r := one_le_mul_of_one_le_of_one_le hs hr
  have h₁ : s*(r⁻¹-d*((K:ℝ)+1)) ≤ 1 := by
    rw [mul_sub,← div_eq_mul_inv,sub_le_iff_le_add,div_le_iff₀ hr₀]
    have hh : s ≤ r + d*((K:ℝ)+1) := gap hd K c n
    linarith only [hh,mul_le_mul_of_nonneg_right hsr
      (show 0 ≤ d*((K:ℝ)+1) by positivity)]
  rw [step,mul_assoc]
  exact mul_le_of_le_one_right (pos _ _ _ _).le h₁

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Taper
end

/-! Uniform finite-arrival certificates from strict inequalities on [1,c]. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Taper
open Real Filter Topology Finset Set
variable (A B : ArrivalLaw) {x c μ ν y : ℝ}

def poly (K : ℕ) (x : ℝ) := ∑ j ∈ range K, A.pmf j*x^j

lemma poly_nonneg (K : ℕ) (hx : 0 < x) : 0 ≤ poly A K x :=
  sum_nonneg fun i _ => mul_nonneg (A.pmf_nonneg i) (pow_pos hx i).le
lemma poly_mono (hx : 0 < x) : Monotone (fun K => poly A K x) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun i _ _ => mul_nonneg (A.pmf_nonneg i) (pow_pos hx i).le)
lemma poly_limit (hx : 0 < x) (hr : ↑x < A.radius) :
    Tendsto (fun K => poly A K x) atTop (𝓝 (A.mgf x)) :=
  (A.summable_mgf x hx.le hr).hasSum.tendsto_sum_nat

def success (μ x : ℝ) := 1-μ+μ*x⁻¹
lemma success_pos (hμ : μ ∈ Icc (0:ℝ) 1) (hx : 0 < x) : 0 < success μ x := by
  unfold success
  rcases hμ.1.eq_or_lt with he|he
  · simp [← he]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hμ.2) (mul_pos he (inv_pos.mpr hx))

lemma finite_tests (hc : 1 ≤ c) (hr : ↑c < A.radius)
    (hy : 1 < y) (hyr : ↑y < B.radius) (hμ : μ ∈ Icc (0:ℝ) 1)
    (hi : ∀ x ∈ Icc 1 c, 1 < A.mgf x * B.mgf y * success μ x)
    (hf : 1 < A.mgf c * B.mgf y * success ν y) :
    ∃ K, (∀ x ∈ Icc 1 c, 1 < poly A K x * poly B K y * success μ x) ∧
      1 < poly A K c * poly B K y * success ν y := by
  let U := fun K => {x : ℝ | 0 < x ∧ x < poly A K x * poly B K y * ((1-μ)*x+μ)}
  have hp := zero_lt_one.trans hy
  have ht := poly_limit B hp hyr
  have he (K) (x : ℝ) (hx : 0 < x) :
      x ∈ U K ↔ 1 < poly A K x * poly B K y * success μ x := by
    unfold U
    rw [mem_ofPred_eq,and_iff_right hx]
    conv_rhs => rw [← mul_lt_mul_iff_left₀ hx,one_mul,mul_assoc _ (success μ x)]
    unfold success
    rw [add_mul,mul_assoc μ,inv_mul_cancel₀ hx.ne',mul_one]
  have hm (x : ℝ) (hx : 0 < x) : Monotone
      (fun K => poly A K x * poly B K y * success μ x) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (mul_le_mul (poly_mono A hx hij)
      (poly_mono B hp hij) (poly_nonneg B i hp) (poly_nonneg A j hx)) (success_pos hμ hx).le
  have ho (K) : IsOpen (U K) := by
    unfold U poly
    rw [Set.ofPred_and]
    apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
  have hd : Directed (· ⊆ ·) U := by
    have hs (i j : ℕ) (hij : i ≤ j) : U i ⊆ U j := by
      intro x hx
      exact (he j x hx.1).mpr (((he i x hx.1).mp hx).trans_le (hm x hx.1 hij))
    exact fun i j => ⟨max i j,hs _ _ (le_max_left _ _),hs _ _ (le_max_right _ _)⟩
  have hu : Icc 1 c ⊆ ⋃ K, U K := by
    intro x hx
    have hx₀ := zero_lt_one.trans_le hx.1
    have hs := poly_limit A hx₀ (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hx.2) hr)
    obtain ⟨K,hK⟩ := (((hs.mul ht).mul_const (success μ x)).eventually (lt_mem_nhds (hi x hx))).exists
    exact mem_iUnion.mpr ⟨K,(he K x hx₀).mpr hK⟩
  obtain ⟨K,hK⟩ := isCompact_Icc.elim_directed_cover U ho hu hd
  have hs := poly_limit A (zero_lt_one.trans_le hc) hr
  obtain ⟨L,hL,hL'⟩ := ((eventually_ge_atTop K).and
    (((hs.mul ht).mul_const (success ν y)).eventually (lt_mem_nhds hf))).exists
  refine ⟨L,fun x hx => ?_,hL'⟩
  have hx₀ := zero_lt_one.trans_le hx.1
  exact ((he K x hx₀).mp (hK hx)).trans_le (hm x hx₀ hL)

lemma poly_cont (K : ℕ) : Continuous (poly A K) := by
  unfold poly
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_id.pow i)

lemma slack (hc : 1 ≤ c) (K : ℕ) (_hy : 1 < y) (hμ : μ ∈ Icc (0:ℝ) 1)
    (hi : ∀ x ∈ Icc 1 c, 1 < poly A K x * poly B K y * success μ x) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Icc 1 c,
      1 < poly A K x * poly B K y * (1-μ+μ*(x⁻¹-d*((K:ℝ)+1))) := by
  let g := fun x => (success μ x - (poly A K x * poly B K y)⁻¹)/((K:ℝ)+1)
  have hk : 0 < (K:ℝ)+1 := by positivity
  have hp (x) (hx : x ∈ Icc 1 c) : 0 < poly A K x * poly B K y :=
    pos_of_mul_pos_left (zero_lt_one.trans (hi x hx))
      (success_pos hμ (zero_lt_one.trans_le hx.1)).le
  have hg : ContinuousOn g (Icc 1 c) := by
    have hm : ContinuousOn (fun x => (poly A K x * poly B K y)⁻¹) (Icc 1 c) :=
      ((poly_cont A K).mul (continuous_const (y:=poly B K y))).continuousOn.inv₀ (fun x hx => (hp x hx).ne')
    have hr : ContinuousOn (fun x : ℝ => x⁻¹) (Icc 1 c) :=
      ContinuousOn.inv₀ continuousOn_id (fun x hx => (zero_lt_one.trans_le hx.1).ne')
    exact ((continuousOn_const.add (continuousOn_const.mul hr)).sub hm).div_const _
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1,left_mem_Icc.mpr hc⟩ hg
  have hg₀ : 0 < g x := div_pos (sub_pos.mpr
    ((inv_lt_iff_one_lt_mul₀' (hp x hx)).mpr (hi x hx))) hk
  obtain ⟨d,hd,hd'⟩ := exists_between hg₀
  refine ⟨d,hd,fun r hr => ?_⟩
  have hh := (lt_div_iff₀ hk).mp (hd'.trans_le (hmin hr))
  apply (inv_lt_iff_one_lt_mul₀' (hp r hr)).mp
  unfold success at hh
  linarith only [hh,mul_le_of_le_one_left (mul_pos hd hk).le hμ.2]

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Taper
end

/-! Stationarity and the exponential drift upper bound when the second
user never departs in the interior. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
open Real Filter Topology Finset Set Taper

lemma product_sum {f g : ℕ → ℝ} {a b : ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (ha : HasSum f a) (hb : HasSum g b) :
    HasSum (fun r : ℕ × ℕ => f r.1*g r.2) (a*b) :=
  sum_back (fun _ => mul_nonneg (hf _) (hg _)) (ha.mul_right b) (fun _ => hb.mul_left _)

namespace ArrivalLaw
variable (A : ArrivalLaw) {x : ℝ}

lemma moment (hx : 1 ≤ x) (hr : ↑x < A.radius) (n : ℕ) :
    HasSum (fun j => arrivalTransition A n j * x^j) (A.mgf x*x^n) := by
  rw [← hasSum_nat_add_iff' n]
  have h₀ : ∑ j ∈ range n, arrivalTransition A n j*x^j = 0 :=
    sum_eq_zero fun j hj => by simp [arrivalTransition,not_le.mpr (mem_range.mp hj)]
  rw [h₀,sub_zero]
  convert (A.summable_mgf x (zero_le_one.trans hx) hr).hasSum.mul_right (x^n) using 1
  funext j
  simp [arrivalTransition,pow_add,mul_assoc]
  rfl

lemma tilt_single (hx : 1 ≤ x) (hr : ↑x < A.radius) (n : ℕ) (v : ℝ) :
    HasSum (fun j => A.single v n j * x^j)
      (A.mgf x*x^n*(if n = 0 then 1 else success v x)) := by
  convert ((A.moment hx hr n).mul_left (1-v)).add
    ((A.moment hx hr (n-1)).mul_left v) using 1
  · funext j
    unfold single; ring
  cases n with
  | zero => simp; ring
  | succ n =>
    simp [success,pow_succ]
    have hx₀ := zero_lt_one.trans_le hx
    field_simp

end ArrivalLaw
namespace StationaryQueues
variable {A B : ArrivalLaw} {C : TwoUserMprChannel} {p q x y : ℝ}
    (L : StationaryQueues A B C p q) (h₁ : 0 < C.mu1 p q)
    (h₂ : C.mu2 p q = 0) (h₃ : C.mu12 p q = 0)
include L h₁ h₂ h₃

lemma kernel_nonneg (s r : ℕ × ℕ) : 0 ≤ queueKernel A B C p q s r := by
  rw [priority_kernel h₂ h₃]
  have hl := L.left_service h₁ s.2
  have hr := L.right_service s.1
  exact mul_nonneg (A.single_nonneg (h₁.le.trans hl.2.1) hl.2.2 _ _)
    (B.single_nonneg hr.1 hr.2 _ _)

lemma kernel_total (s : ℕ × ℕ) : HasSum (queueKernel A B C p q s) 1 := by
  have hl := L.left_service h₁ s.2
  have hr := L.right_service s.1
  have ht := product_sum (A.single_nonneg (h₁.le.trans hl.2.1) hl.2.2 s.1)
    (B.single_nonneg hr.1 hr.2 s.2) (A.single_sum _ _) (B.single_sum _ _)
  rw [one_mul] at ht
  exact ht.congr_fun fun r => (priority_kernel h₂ h₃ _ _ s r)

def stationaryKernel : Drift.Stationary (ℕ × ℕ) (ℕ × ℕ) where
  mass := L.mass
  nonneg := L.nonneg
  total := L.total
  prob := queueKernel A B C p q
  pos := L.kernel_nonneg h₁ h₂ h₃
  row := L.kernel_total h₁ h₂ h₃
  next _ r := r
  invariant f M hf := by
    have hs : Summable (fun r => L.mass r*f r) :=
      Summable.of_nonneg_of_le (fun r => mul_nonneg (L.nonneg r) (hf r).1)
        (fun r => mul_le_mul_of_nonneg_left (hf r).2 (L.nonneg r)) (L.total.summable.mul_right M)
    refine sum_swap (f:=fun r s => L.mass s * (queueKernel A B C p q s r*f r))
      (fun r s => mul_nonneg (L.nonneg s)
        (mul_nonneg (L.kernel_nonneg h₁ h₂ h₃ s r) (hf r).1)) hs.hasSum ?_ ?_
    · intro r
      simpa only [mul_assoc] using (L.invariant r).mul_right (f r)
    intro s
    have ht := L.kernel_total h₁ h₂ h₃ s
    exact (Summable.of_nonneg_of_le
      (fun r => mul_nonneg (L.kernel_nonneg h₁ h₂ h₃ s r) (hf r).1)
      (fun r => mul_le_mul_of_nonneg_left (hf r).2 (L.kernel_nonneg h₁ h₂ h₃ s r))
      (ht.summable.mul_right M)).hasSum.mul_left (L.mass s)

lemma product_moment (hx : 1 ≤ x) (hr : ↑x < A.radius) (hy : 1 ≤ y)
    (hs : ↑y < B.radius) (s : ℕ × ℕ) :
    HasSum (fun r => queueKernel A B C p q s r * (x^r.1*y^r.2))
      (A.mgf x*x^s.1*(if s.1 = 0 then 1 else success (serviceLeft C p q s.2) x) *
       (B.mgf y*y^s.2*(if s.2 = 0 then 1 else success (serviceRight C q s.1) y))) := by
  have hl := L.left_service h₁ s.2
  have ht := L.right_service s.1
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := zero_lt_one.trans_le hy
  refine (product_sum (fun r => mul_nonneg
    (A.single_nonneg (h₁.le.trans hl.2.1) hl.2.2 s.1 r) (pow_pos hx₀ r).le)
    (fun r => mul_nonneg (B.single_nonneg ht.1 ht.2 s.2 r) (pow_pos hy₀ r).le)
    (A.tilt_single hx hr s.1 _) (B.tilt_single hy hs s.2 _)).congr_fun ?_
  intro r
  rw [priority_kernel h₂ h₃]
  ring

theorem second_upper (hx : 1 ≤ x) (hr : ↑x < A.radius) (hy : 1 < y)
    (hs : ↑y < B.radius)
    (hi : A.mgf x*B.mgf y*success (C.mu1 p q) x < 1)
    (hf : A.mgf x*B.mgf y*success (C.nu2 q) y < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, L.tail2 n ≤ M*y^(-(n:ℝ)) := by
  let R := A.mgf x*B.mgf y
  let ρ := max (R*success (C.mu1 p q) x) (R*success (C.nu2 q) y)
  let V := fun s : ℕ × ℕ => x^s.1*y^s.2
  let P := L.stationaryKernel h₁ h₂ h₃
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := zero_lt_one.trans hy
  have hR : 0 < R := mul_pos (A.mgf_pos hx₀ hr) (B.mgf_pos hy₀ hs)
  have hρ : ρ < 1 := max_lt hi hf
  have hc := L.left_service h₁ 0
  have hp : 0 ≤ ρ := (mul_pos hR (success_pos
    ⟨h₁.le,hc.2.1.trans hc.2.2⟩ hx₀)).le.trans (le_max_left _ _)
  have hv (s : ℕ × ℕ) : 0 ≤ V s := by unfold V; positivity
  have hd : P.DriftBound V ρ R := by
    refine ⟨hv,hp,hρ,hR.le,?_⟩
    intro s
    have hm := L.product_moment h₁ h₂ h₃ hx hr hy.le hs s
    refine ⟨hm.summable,hm.tsum_eq.trans_le ?_⟩
    by_cases h : s.1 = 0
    · rw [ite_eq_left h]
      by_cases h' : s.2 = 0
      · rw [ite_eq_left h',mul_one,mul_one,h,h',pow_zero,pow_zero,mul_one,mul_one]
        exact le_add_of_nonneg_left (mul_nonneg hp (hv s))
      rw [ite_eq_right h',show serviceRight C q s.1 = C.nu2 q by simp [serviceRight,h]]
      have hh := mul_le_mul_of_nonneg_right (le_max_right (R*success (C.mu1 p q) x)
        (R*success (C.nu2 q) y)) (hv s)
      refine le_trans ?_ (le_add_of_nonneg_right hR.le)
      convert hh using 1
      unfold V R; ring
    have he : (if s.2 = 0 then 1 else success (serviceRight C q s.1) y) = 1 := by
      simp [serviceRight,h,success]
    rw [ite_eq_right h,he]
    have hh : success (serviceLeft C p q s.2) x ≤ success (C.mu1 p q) x := by
      unfold success
      linarith only [mul_nonneg (sub_nonneg.mpr (L.left_service h₁ s.2).2.1)
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx))]
    have hk : R*success (serviceLeft C p q s.2) x ≤ ρ :=
      (mul_le_mul_of_nonneg_left hh hR.le).trans (le_max_left _ _)
    refine le_trans ?_ (le_add_of_nonneg_right hR.le)
    convert mul_le_mul_of_nonneg_right hk (hv s) using 1
    unfold V R; ring
  exact ⟨R/(1-ρ),div_nonneg hR.le (sub_nonneg.mpr hρ.le),fun n =>
    (P.markov hd hy Prod.snd (fun s => le_mul_of_one_le_left
      (pow_pos hy₀ _).le (one_le_pow₀ hx)) n).2⟩

end StationaryQueues
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
end

/-! Finite transition sums for the tapered test. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Taper
open Real Filter Topology Finset Set

variable (A : ArrivalLaw) {K n : ℕ} {μ c d y z : ℝ}

lemma transition_sum (K i l : ℕ) (hi : i ≤ l) {W : ℕ → ℝ} (hw : ∀ j, 0 ≤ W j) :
    ∑ j ∈ range K, A.pmf j*W (i+j) ≤
      ∑ j ∈ range (l+K), arrivalTransition A i j * W j := by
  have he : ∑ j ∈ range (i+K), arrivalTransition A i j * W j =
      ∑ j ∈ range K, A.pmf j*W (i+j) := by
    rw [sum_range_add,show ∑ j ∈ range i, arrivalTransition A i j * W j = 0 from
      sum_eq_zero fun j hj => by simp [arrivalTransition,not_le.mpr (mem_range.mp hj)],zero_add]
    simp [arrivalTransition]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ =>
    mul_nonneg (by unfold arrivalTransition; split; exact A.pmf_nonneg _; exact le_rfl) (hw _))

def partialMean (A : ArrivalLaw) (K : ℕ) (n : ℕ) (v : ℝ) (W : ℕ → ℝ) :=
  ∑ i ∈ range (n+K), A.single v n i*W i

lemma partial_nn {W : ℕ → ℝ} (hw : ∀ j, 0 ≤ W j) (hm : μ ∈ Icc (0:ℝ) 1) :
    0 ≤ partialMean A K n μ W :=
  sum_nonneg fun i _ => mul_nonneg (A.single_nonneg hm.1 hm.2 n i) (hw _)

lemma partial_bound (K n : ℕ) {W : ℕ → ℝ} (hw : ∀ j, 0 ≤ W j)
    (hm : μ ∈ Icc (0:ℝ) 1) (_hy : 0 < y)
    (h₀ : ∀ j < K, W n*y^j ≤ W (n+j))
    (h₁ : ∀ j < K, W n*z*y^j ≤ W (n-1+j)) :
    W n*poly A K y*(1-μ+μ*z) ≤ partialMean A K n μ W := by
  have he : W n*poly A K y ≤
      ∑ i ∈ range (n+K), arrivalTransition A n i * W i := by
    unfold poly
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (transition_sum A K n n le_rfl hw)
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h₀ i (mem_range.mp hi)) (A.pmf_nonneg _)
  have he' : W n*z*poly A K y ≤
      ∑ i ∈ range (n+K), arrivalTransition A (n-1) i * W i := by
    unfold poly
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (transition_sum A K (n-1) n (by omega) hw)
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h₁ i (mem_range.mp hi)) (A.pmf_nonneg _)
  unfold partialMean ArrivalLaw.single
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hm.2),
    mul_le_mul_of_nonneg_left he' hm.1]

lemma exponential (K : ℕ) (hn : 0 < n)
    (hm : μ ∈ Icc (0:ℝ) 1) (hy : 1 < y) :
    y^n*poly A K y*success μ y ≤ partialMean A K n μ (fun i => y^i) := by
  have hy₀ := zero_lt_one.trans hy
  refine partial_bound A K n (fun j => (pow_pos hy₀ j).le) hm hy₀ ?_ ?_
  · intro j _
    rw [pow_add]
  intro j _
  rw [pow_add,show y^n*y⁻¹ = y^(n-1) by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel hn,pow_succ]
    rw [mul_inv_cancel_right₀ hy₀.ne']]

lemma empty (hd : 0 < d) (hc : 1 ≤ c) (hm : μ ∈ Icc (0:ℝ) 1) :
    H K c d 0*poly A K c ≤ partialMean A K 0 μ (H K c d) := by
  have he (j : ℕ) (hj : j < K) : H K c d 0*c^j ≤ H K c d (0+j) := by
    have hh := growth (K:=K) (c:=c) hd (i:=0) (k:=j) (j:=K) (by omega)
    rw [start hc] at hh; exact hh
  simpa using partial_bound A K 0 (z:=1) (fun j => (pos K c d j).le)
    hm (zero_lt_one.trans_le hc) he (fun j hj => by simpa using he j hj)

lemma busy (hd : 0 < d) (hm : μ ∈ Icc (0:ℝ) 1) (n : ℕ) :
    let r := ratio K c d (n+1+K)
    H K c d (n+1)*poly A K r*(1-μ+μ*(r⁻¹-d*((K:ℝ)+1))) ≤
      partialMean A K (n+1) μ (H K c d) := by
  intro r
  have hr : 0 < r := zero_lt_one.trans_le (one _ _ _ _)
  refine partial_bound A K _ (fun j => (pos K c d j).le) hm hr
    (fun j hj => growth hd (by omega)) ?_
  intro j hj
  rw [Nat.add_sub_cancel]
  exact (mul_le_mul_of_nonneg_right (back hd K c n) (pow_pos hr j).le).trans
    (growth hd (by omega))

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Taper
end

/-! Geometric lower tail for the second queue when there is no feasible
first-coordinate tilt. Both laws can have unbounded support. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.StationaryQueues
open Real Filter Topology Finset Set Taper

variable {A B : ArrivalLaw} {C : TwoUserMprChannel} {p q c d y : ℝ}
    (L : StationaryQueues A B C p q) (h₁ : 0 < C.mu1 p q)
    (h₂ : C.mu2 p q = 0) (h₃ : C.mu12 p q = 0)

lemma positive_site {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (ht : HasSum f 1) :
    ∃ i, 0 < f i := by
  by_contra! hh
  have he : f = fun _ => 0 := funext fun i => le_antisymm (hh i) (hf i)
  rw [he] at ht
  exact one_ne_zero (ht.unique hasSum_zero)

include L h₁ h₂ h₃

lemma push (s : ℕ × ℕ) (hs : 0 < L.mass s) {j : ℕ}
    (hj : 0 < B.single (serviceRight C q s.1) s.2 j) :
    ∃ i > 0, 0 < L.mass (i,j) := by
  obtain ⟨k,hk,hk'⟩ := A.exists_pos_pmf
  have hl := L.left_service h₁ s.2
  let i := s.1-1+k
  have hh : 0 < A.single (serviceLeft C p q s.2) s.1 i := by
    unfold ArrivalLaw.single
    refine add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl.2.2) ?_)
      (mul_pos (h₁.trans_le hl.2.1) ?_)
    · unfold arrivalTransition; split <;> simp [A.pmf_nonneg]
    simp [i,arrivalTransition,hk']
  have ht := (L.invariant (i,j)).summable.le_tsum s
    (fun u _ => mul_nonneg (L.nonneg _) (L.kernel_nonneg h₁ h₂ h₃ u (i,j)))
  rw [(L.invariant _).tsum_eq,priority_kernel h₂ h₃] at ht
  exact ⟨i,by unfold i; omega,(mul_pos hs (mul_pos hh hj)).trans_le ht⟩

lemma large_right (n : ℕ) : ∃ s : ℕ × ℕ, 0 < L.mass s ∧ 0 < s.1 ∧ n ≤ s.2 := by
  induction n with
  | zero =>
    obtain ⟨s,hs⟩ := positive_site L.nonneg L.total
    have hr := L.right_service s.1
    obtain ⟨j,hj⟩ := positive_site (B.single_nonneg hr.1 hr.2 s.2) (B.single_sum _ _)
    obtain ⟨i,hi,hij⟩ := L.push h₁ h₂ h₃ s hs hj
    exact ⟨(i,j),hij,hi,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨s,hs,hi,hj⟩ := ih
    obtain ⟨k,hk,hk'⟩ := B.exists_pos_pmf
    obtain ⟨i,hi',hij⟩ := L.push h₁ h₂ h₃ s hs (j:=s.2+k)
      (by simp [serviceRight,hi.ne',ArrivalLaw.single,arrivalTransition,hk'])
    exact ⟨(i,s.2+k),hij,hi',by dsimp; omega⟩

omit L h₁ in
lemma product_partial (K : ℕ) (u : ℕ × ℕ) (W Z : ℕ → ℝ) :
    ∑ r ∈ range (u.1+K) ×ˢ range (u.2+K),
      queueKernel A B C p q u r * (W r.1*Z r.2) =
      partialMean A K u.1 (serviceLeft C p q u.2) W *
      partialMean B K u.2 (serviceRight C q u.1) Z := by
  unfold partialMean
  rw [sum_product,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [priority_kernel h₂ h₃]
  ring

lemma strict_rectangle {K : ℕ} (hc : 1 ≤ c) (hd : 0 < d) (hy : 1 < y)
    (hi : ∀ x ∈ Icc 1 c,
      1 < poly A K x * poly B K y * (1-C.mu1 p q+C.mu1 p q*(x⁻¹-d*((K:ℝ)+1))))
    (hf : 1 < poly A K c * poly B K y * success (C.nu2 q) y)
    (u : ℕ × ℕ) (hu : 0 < u.2) :
    H K c d u.1 * y^u.2 <
      ∑ r ∈ range (u.1+K) ×ˢ range (u.2+K),
        queueKernel A B C p q u r * (H K c d r.1*y^r.2) := by
  rw [product_partial (A:=A) (B:=B) h₂ h₃ K u (H K c d) (fun n => y^n)]
  have hl := L.left_service h₁ u.2
  have hr := L.right_service u.1
  have hy₀ := zero_lt_one.trans hy
  have hB := exponential B K hu (show serviceRight C q u.1 ∈ Icc (0:ℝ) 1 from hr) hy
  have hA := partial_nn A (K:=K) (n:=u.1) (fun j => (pos K c d j).le)
    (show serviceLeft C p q u.2 ∈ Icc (0:ℝ) 1 from ⟨h₁.le.trans hl.2.1,hl.2.2⟩)
  have hm : C.mu1 p q ∈ Icc (0:ℝ) 1 := ⟨h₁.le,hl.2.1.trans hl.2.2⟩
  simp only [serviceLeft,hu.ne',ite_false] at hA ⊢
  have h₀ := mul_pos (pos K c d u.1) (pow_pos hy₀ u.2)
  have hn := mul_nonneg (pow_pos hy₀ u.2).le (poly_nonneg B K hy₀)
  rcases Nat.eq_zero_or_pos u.1 with he|he
  · simp only [serviceRight,he,ite_true] at hB hA h₀ hr ⊢
    have hlt := lt_mul_of_one_lt_right h₀ hf
    refine lt_of_lt_of_le ?_ (mul_le_mul (empty A hd hc hm) hB
      (mul_nonneg hn (success_pos (show C.nu2 q ∈ Icc (0:ℝ) 1 from hr) hy₀).le) hA)
    convert hlt using 1
    ring
  simp only [serviceRight,he.ne',ite_false,success,sub_zero,zero_mul,add_zero,mul_one] at hB ⊢
  obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [hn'] at h₀ hA ⊢
  have hlt := lt_mul_of_one_lt_right h₀
    (hi _ ⟨one K c d (n+1+K),bound hc hd K _⟩)
  refine lt_of_lt_of_le ?_ (mul_le_mul (busy A (K:=K) (c:=c) hd hm n) hB hn hA)
  convert hlt using 1
  ring

theorem second_lower (hc : 1 ≤ c) (hr : ↑c < A.radius)
    (hy : 1 < y) (hyr : ↑y < B.radius)
    (hi : ∀ x ∈ Icc 1 c, 1 < A.mgf x * B.mgf y * success (C.mu1 p q) x)
    (hf : 1 < A.mgf c * B.mgf y * success (C.nu2 q) y) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, a ≤ L.tail2 n*y^n := by
  have hl := L.left_service h₁ 0
  have hμ : C.mu1 p q ∈ Icc (0:ℝ) 1 := ⟨h₁.le,hl.2.1.trans hl.2.2⟩
  obtain ⟨K,hK,hf'⟩ := finite_tests A B hc hr hy hyr hμ hi hf
  obtain ⟨d,hd,hi'⟩ := slack A B hc K hy hμ hK
  obtain ⟨M,hM,hb⟩ := bounded hc hd K
  have hy₀ := zero_lt_one.trans hy
  have hH (i : ℕ) : 1 ≤ H K c d i := Finset.one_le_prod₀ (fun j _ => one K c d j)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M hy
  obtain ⟨s,hs,_,hn'⟩ := L.large_right h₁ h₂ h₃ n
  let V := fun r : ℕ × ℕ => H K c d r.1*y^r.2
  have hv : M < V s := (hn.trans_le (pow_le_pow_right₀ hy.le hn')).trans_le
    (le_mul_of_one_le_left (pow_pos hy₀ _).le (hH _))
  let P := L.stationaryKernel h₁ h₂ h₃
  refine P.reverse_bound (Q:=Prod.snd) (V:=V) (s₀:=s) hy hM.le
    (mul_pos hM (pow_pos hy₀ K)) ?_ hs hv ?_
  · intro r hr'
    simpa [V,hr'] using hb r.1
  intro r hV
  have hp : 0 < r.2 := by
    by_contra! hh
    simp [V,Nat.eq_zero_of_le_zero hh] at hV
    exact hV.not_ge (hb _)
  refine ⟨range (r.1+K) ×ˢ range (r.2+K),L.strict_rectangle h₁ h₂ h₃ hc hd hy hi' hf' r hp,?_⟩
  intro i hi
  have hi' := mem_range.mp (mem_product.mp hi).2
  rw [mul_assoc,← pow_add,add_comm K]
  exact mul_le_mul (hb _) (pow_le_pow_right₀ hy.le hi'.le) (pow_pos hy₀ _).le hM.le

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.StationaryQueues
end

/-! Separation beyond the constrained ordinate, with no assumption about
the existence of an unconstrained optimizer. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
open Real Filter Topology Set Taper

lemma ArrivalLaw.mgf_cont (A : ArrivalLaw) {z : ℝ} (hz : 1 ≤ z) (hr : ↑z < A.radius) :
    ContinuousOn A.mgf (Icc 1 z) := by
  apply continuousOn_tsum (f := fun n x => A.pmf n*x^n)
    (fun n => by fun_prop) (A.summable_mgf z (zero_le_one.trans hz) hr)
  rintro n x ⟨hx,hxz⟩
  have h := zero_le_one.trans hx
  rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (A.pmf_nonneg _) (pow_nonneg h _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h hxz _) (A.pmf_nonneg _)

namespace Taper
variable (A B : ArrivalLaw) {μ ν y : ℝ}

def feasible (μ ν : ℝ) := {y : ℝ | 1 < y ∧ ↑y < B.radius ∧
  ∃ x : ℝ, 1 ≤ x ∧ ↑x < A.radius ∧ A.mgf x*B.mgf y*success μ x ≤ 1 ∧
    A.mgf x*B.mgf y*success ν y ≤ 1}

lemma separate (ha : A.IsSteep) (hν : ν ∈ Icc (0:ℝ) 1)
    (hy : 1 < y) (hr : ↑y < B.radius) (hn : y ∉ feasible A B μ ν) :
    ∃ c : ℝ, 1 ≤ c ∧ ↑c < A.radius ∧
      (∀ x ∈ Icc 1 c, 1 < A.mgf x*B.mgf y*success μ x) ∧
      1 < A.mgf c*B.mgf y*success ν y := by
  let f := fun x => A.mgf x*B.mgf y*success ν y
  let g := fun x => A.mgf x*B.mgf y*success μ x
  have hg₀ : 1 < g 1 := by simpa [g,success,A.mgf_one] using B.mgf_gt_one hy hr
  rcases lt_or_ge 1 (f 1) with h|h
  · refine ⟨1,le_rfl,A.one_lt_radius,fun x hx => ?_,h⟩
    rw [le_antisymm hx.2 hx.1]; exact hg₀
  have hp := mul_pos (B.mgf_pos (zero_lt_one.trans hy) hr) (success_pos hν (zero_lt_one.trans hy))
  obtain ⟨z,hz,hzr,hz'⟩ := A.steep_large ha (1/(B.mgf y*success ν y))
  have hfz : 1 < f z := by unfold f; rw [mul_assoc]; exact (div_lt_iff₀ hp).mp hz'
  let T := {x ∈ Icc 1 z | g x ≤ 1}
  have hT : IsCompact T := by
    have hg : ContinuousOn g (Icc 1 z) := by
      have ht : ContinuousOn (fun x : ℝ => x⁻¹) (Icc 1 z) :=
        continuousOn_id.inv₀ fun _ hx => (zero_lt_one.trans_le hx.1).ne'
      exact ((A.mgf_cont hz.le hzr).mul continuousOn_const).mul
        (continuousOn_const.add (continuousOn_const.mul ht))
    exact isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le hg continuousOn_const) (fun x (hx : x ∈ T) => hx.1)
  by_cases ht : T.Nonempty
  · obtain ⟨t,⟨⟨ht₁,ht₂⟩,hgt⟩,hm⟩ := hT.exists_isMinOn ht continuousOn_id
    have hft : 1 < f t := by
      by_contra! he
      exact hn ⟨hy,hr,t,ht₁,(WithTop.coe_le_coe.mpr ht₂).trans_lt hzr,hgt,he⟩
    obtain ⟨r,hr₁,hr₂⟩ := exists_between hft
    have hf : ContinuousOn f (Icc 1 t) :=
      ((A.mgf_cont ht₁ ((WithTop.coe_le_coe.mpr ht₂).trans_lt hzr)).mul
        continuousOn_const).mul continuousOn_const
    obtain ⟨c,⟨hc,htc⟩,he⟩ := intermediate_value_Icc ht₁ hf
      (show r ∈ Icc (f 1) (f t) from ⟨h.trans hr₁.le,hr₂.le⟩)
    have hct := htc.lt_of_ne (fun eq => hr₂.ne (he.symm.trans (congrArg f eq)))
    refine ⟨c,hc,(WithTop.coe_le_coe.mpr (htc.trans ht₂)).trans_lt hzr,?_,hr₁.trans_eq he.symm⟩
    intro x hx
    by_contra! he'
    exact (hx.2.trans_lt hct).not_ge (hm (show x ∈ T from ⟨⟨hx.1,hx.2.trans (htc.trans ht₂)⟩,he'⟩))
  exact ⟨z,hz.le,hzr,fun x hx => lt_of_not_ge (fun he => ht ⟨x,hx,he⟩),hfz⟩

end Taper
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
end
