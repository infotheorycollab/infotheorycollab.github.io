module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Concentration
public import Mathlib.Analysis.Fourier.AddCircle
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Dual

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}

open Filter Topology MeasureTheory
variable [Fintype α]

def NonArithmetic (Y : α → ℝ) :=
  ∀ m : ℤ, m ≠ 0 → ∃ a b, ¬ ∃ k : ℤ, m*(Y a-Y b) = (k:ℝ)

theorem nonlattice {P Y : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (h : NonArithmetic Y) {m : ℤ} (hm : m ≠ 0) : ‖char P Y (2*π*m)‖ < 1 := by
  obtain ⟨a,b,hab⟩ := h m hm
  let s : ℝ := 2*π*m
  let g (i j : α) := P i * P j * (1 - cos (s*(Y i - Y j)))
  have hn (i j : α) : 0 ≤ g i j := mul_nonneg (mul_pos (hp i) (hp j)).le
    (sub_nonneg.mpr (cos_le_one _))
  have hi : g a b ≤ ∑ i, ∑ j, g i j :=
    (single_le_sum (f := g a) (fun j _ => hn a j) (mem_univ b)).trans
      (single_le_sum (f := fun i => ∑ j, g i j)
        (fun i _ => sum_nonneg (fun j _ => hn i j)) (mem_univ a))
  have he : (∑ i, ∑ j, g i j) = 1 - ‖char P Y s‖^2 := by
    rw [norm_sq]
    simp only [g, mul_sub, mul_one, sum_sub_distrib, ← mul_sum, hs]
  have hneq : cos (s*(Y a-Y b)) ≠ 1 := by
    intro hc
    obtain ⟨l,hl⟩ := (cos_eq_one_iff _).mp hc
    apply hab
    refine ⟨l,?_⟩
    apply mul_left_cancel₀ Real.pi_ne_zero
    unfold s at hl
    linarith
  have hpos : 0 < g a b := mul_pos (mul_pos (hp _) (hp _))
    (sub_pos.mpr (lt_of_le_of_ne (cos_le_one _) hneq))
  change ‖char P Y s‖ < 1
  nlinarith

abbrev Loop := C(AddCircle (1:ℝ), ℂ)

def average (P Y : α → ℝ) (n : ℕ) (t : ℝ) (f : Loop) :=
  ∑ x, (joint P n x:ℂ) * f ((total Y n x - t : ℝ) : AddCircle (1:ℝ))

def mean (f : Loop) := fourierCoeff f 0

theorem average_fourier (P Y : α → ℝ) (n : ℕ) (t : ℝ) (m : ℤ) :
    average P Y n t (fourier m) = (char P Y (2*π*m))^n * cis (-(2*π*m)*t) := by
  rw [average,← char_joint,char,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_assoc,fourier_coe_apply,cis,cis,← Complex.exp_add]
  congr 2
  push_cast
  ring


omit [Fintype α] in
theorem mean_int (f : Loop) : mean f = ∫ x, f x ∂AddCircle.haarAddCircle := by
  simp only [mean,fourierCoeff,neg_zero,fourier_zero,one_smul]

theorem average_dist {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (Y : α → ℝ) (n : ℕ) (t : ℝ) (f g : Loop) :
    dist (average P Y n t f) (average P Y n t g) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm,average,average,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, joint P n x * ‖f-g‖ := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (joint_pos hp n x)]
      exact mul_le_mul_of_nonneg_left ((f-g).norm_coe_le_norm _) (joint_pos hp n x).le
    _ = _ := by rw [← sum_mul,joint_sum hs,one_mul]

theorem loop_integrable (f : Loop) : Integrable f AddCircle.haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_dist (f g : Loop) : dist (mean f) (mean g) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm,mean_int,mean_int,← integral_sub (loop_integrable f)
    (loop_integrable g)]
  have h := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
    (f := fun x => f x - g x) (ae_of_all _ fun x => (f-g).norm_coe_le_norm x)
  simpa using h

theorem poly_limit {P Y : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (h : NonArithmetic Y) (t : ℕ → ℝ) (f : Loop)
    (hf : f ∈ Submodule.span ℂ (Set.range (@fourier (1:ℝ)))) :
    Tendsto (fun n => average P Y n (t n) f) atTop (𝓝 (mean f)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m,rfl⟩ := hf
    rw [mean,fourierCoeff_fourier]
    by_cases hm : m = 0
    · subst m
      have he (n) : average P Y n (t n) (fourier 0) = 1 := by
        simp only [average,fourier_zero,mul_one,← Complex.ofReal_sum,joint_sum hs,
          Complex.ofReal_one]
      simp only [he,Pi.single_eq_same]
      exact tendsto_const_nhds
    rw [Pi.single_eq_of_ne (Ne.symm hm)]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [average_fourier,norm_mul,norm_pow,cis,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (nonlattice hp hs h hm)
  | zero =>
    simp [average,mean_int]
  | add f g _ _ h₁ h₂ =>
    have he (n) : average P Y n (t n) (f+g) = average P Y n (t n) f +
        average P Y n (t n) g := by simp [average,mul_add,sum_add_distrib]
    have he' : mean (f+g) = mean f + mean g := by
      rw [mean_int,mean_int,mean_int,← integral_add (loop_integrable f) (loop_integrable g)]
      rfl
    simp only [he,he']
    exact h₁.add h₂
  | smul a f _ h₁ =>
    have he (n) : average P Y n (t n) (a • f) = a * average P Y n (t n) f := by
      unfold average
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    have he' : mean (a • f) = a * mean f := fourierCoeff.const_smul f a 0
    simp only [he,he']
    exact tendsto_const_nhds.mul h₁

theorem weyl {P Y : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (h : NonArithmetic Y) (t : ℕ → ℝ) (f : Loop) :
    Tendsto (fun n => average P Y n (t n) f) atTop (𝓝 (mean f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hcl : f ∈ (Submodule.span ℂ (Set.range (@fourier (1:ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top];trivial
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp
    (show f ∈ closure ((Submodule.span ℂ (Set.range (@fourier (1:ℝ)))) : Set Loop) from hcl)
    (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (poly_limit hp hs h t g hg) (ε/3) (by positivity)]
    with n hn
  have h₁ := (average_dist hp hs Y n (t n) f g).trans_lt hd
  have h₂ := (mean_dist g f).trans_lt (by rwa [dist_comm] : dist g f < ε/3)
  apply lt_of_le_of_lt (dist_triangle _ (average P Y n (t n) g) _)
  linarith [dist_triangle (average P Y n (t n) g) (mean g) (mean f)]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Real Finset

variable {k n : ℕ} {α β : Type*}
open Filter Topology InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite

def shape (x : ℝ) := (2:ℝ)^x / 2 * (x-2)

theorem endpoints : shape 0 = shape 1 := by norm_num [shape]

def wave : Loop :=
  ⟨AddCircle.liftIco 1 0 (fun x => (shape x : ℂ)),AddCircle.liftIco_zero_continuous
    (congrArg Complex.ofReal endpoints) (by unfold shape;fun_prop)⟩

theorem wave_val {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1) :
    wave (x : AddCircle (1:ℝ)) = (shape x:ℂ) := by
  rcases hr.eq_or_lt with rfl|h
  · have he := AddCircle.coe_fract (1:ℝ)
    rw [← he,Int.fract_one]
    exact (AddCircle.liftIco_zero_coe_apply (f := fun x => (shape x:ℂ))
      (show (0:ℝ) ∈ Set.Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)).trans
        (congrArg Complex.ofReal endpoints)
  exact AddCircle.liftIco_zero_coe_apply (f := fun x => (shape x:ℂ))
    (show x ∈ Set.Ico 0 1 from ⟨hl,h⟩)

theorem phase_wave (x t : ℝ) :
    phi x (1+t) = (2:ℝ)^t * (wave ((x-t:ℝ) : AddCircle (1:ℝ))).re := by
  let y := Int.fract (x-t)
  have hp : Function.Periodic (fun x => phi x (1+t)) 1 := fun u => periodic u _
  have h := hp.zsmul (-(⌊x-t⌋ : ℤ)) x
  rw [zsmul_eq_mul,Int.cast_neg,mul_one] at h
  have hy : x + -(⌊x-t⌋:ℝ) = t + y := by unfold y Int.fract;ring
  rw [hy,phase_cost _ _ (Int.fract_nonneg _) (Int.fract_lt_one _)] at h
  rw [← h,← AddCircle.coe_fract (x-t),wave_val (Int.fract_nonneg _) (Int.fract_lt_one _).le,
    Complex.ofReal_re,shape]
  ring

theorem shape_integral : (∫ x in (0:ℝ)..1, shape x) = -1/(2*log 2^2) := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  let F (x : ℝ) := exp (log 2*x) / 2 * ((x-2)/log 2 - 1/log 2^2)
  have h (x : ℝ) : HasDerivAt F (shape x) x := by
    unfold F shape
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    convert ((((hasDerivAt_id' x).const_mul (log 2)).exp.div_const 2).mul
      ((((hasDerivAt_id' x).sub_const 2).div_const (log 2)).sub_const (1/log 2^2))) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (by apply Continuous.intervalIntegrable;unfold shape;fun_prop)]
  unfold F
  rw [mul_zero,exp_zero,mul_one,exp_log (by norm_num)]
  field_simp
  ring

theorem wave_mean : (mean wave).re = -1/(2*log 2^2) := by
  have h : mean wave = ∫ x in (0:ℝ)..1, (shape x:ℂ) := by
    rw [mean,fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add,div_one,one_smul,neg_zero,fourier_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact wave_val hx.1 hx.2
  rw [h,intervalIntegral.integral_ofReal,Complex.ofReal_re,shape_integral]


def crossing := 1+logb 2 (log 2)
def limitDual (t : ℝ) := 1+t+(2:ℝ)^t*(-1/(2*log 2^2))

theorem crossing_pow : (2:ℝ)^crossing = 2*log 2 := by
  rw [crossing,rpow_add (by norm_num : (0:ℝ)<2),rpow_one,
    rpow_logb (by norm_num) (by norm_num) (log_pos (by norm_num))]

theorem crossing_value : limitDual crossing = reverse := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  rw [limitDual,crossing_pow,show reverse = 3/2 - 1 / log 2 - forward by linarith only [dual_sum]]
  unfold crossing forward
  field_simp
  ring

theorem crossing_max (t : ℝ) : limitDual t ≤ reverse := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  have h := add_one_le_exp (log 2*(t-crossing))
  rw [← rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_sub (by norm_num : (0:ℝ)<2),
    crossing_pow,le_div_iff₀ (by positivity)] at h
  rw [← crossing_value,limitDual,limitDual,crossing_pow]
  field_simp
  linarith

variable [Fintype α]

theorem objective_wave {P : α → ℝ} (hp : ∀ x, 0 < P x) (n : ℕ) (t : ℝ) :
    objective (joint P n) t =
      1+t+(2:ℝ)^t*(average P (info P) n t wave).re := by
  rw [objective,average,Complex.re_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [phase_wave,phase,AddCircle.coe_sub,AddCircle.coe_fract,← AddCircle.coe_sub]
  rw [show -logb 2 (joint P n x) = total (info P) n x from info_joint hp n x]
  rw [Complex.re_ofReal_mul]
  ring

theorem objective_concentration {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (h : NonArithmetic (info P)) (t : ℕ → ℝ) (ht : ∀ n, t n ≤ 1) :
    Tendsto (fun n => objective (joint P n) (t n) - limitDual (t n)) atTop (𝓝 0) := by
  have h₁ := Complex.continuous_re.continuousAt.tendsto.comp (weyl hp hs h t wave)
  have h₂ : Tendsto (fun n => (average P (info P) n (t n) wave).re - (mean wave).re)
      atTop (𝓝 0) := by simpa using h₁.sub (tendsto_const_nhds (x := (mean wave).re))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) (show Tendsto (fun n => 2 * ‖(average P (info P) n (t n) wave).re -
      (mean wave).re‖) atTop (𝓝 0) by simpa using h₂.norm.const_mul 2)
  have he : (2:ℝ)^(t n) ≤ 2 := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (ht n)
  rw [objective_wave hp,limitDual,← wave_mean,add_sub_add_left_eq_sub,← mul_sub,
    norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem max_atom {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (h : NonArithmetic (info P)) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ n x, joint P n x ≤ p^n := by
  classical
  obtain ⟨a,b,hab⟩ := h 1 one_ne_zero
  obtain ⟨c,_,hc⟩ := univ.exists_max_image P ⟨a,mem_univ _⟩
  have : ∃ d, d ≠ c := by
    by_contra! hu
    exact hab ⟨0,by rw [hu a,hu b];simp⟩
  obtain ⟨d,hd⟩ := this
  have he : P c < 1 := by
    rw [← hs,← add_sum_erase _ _ (mem_univ c)]
    exact lt_add_of_pos_right _ (sum_pos (fun i _ => hp _) ⟨d,mem_erase.mpr ⟨hd,mem_univ _⟩⟩)
  refine ⟨P c,hp _,he,fun n x => ?_⟩
  simpa [joint] using Finset.prod_le_prod₀ (s := univ) (f := fun i => P (x i)) (g := fun _ => P c)
    (fun i _ => (hp _).le) (fun i _ => hc _ (mem_univ _))

theorem nonarithmetic_limit {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (h : NonArithmetic (info P)) :
    Tendsto (fun n => optimal (joint P n)) atTop (𝓝 reverse) := by
  obtain ⟨p,hp₀,hp₁,hm⟩ := max_atom hp hs h
  have hh (n) := sandwich (joint_pos hp n) (joint_sum hs n) (by positivity) (hm n)
  choose t ht hu using fun n => (hh n).2
  have he : crossing ≤ 1 := by
    have h₁ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have h₂ := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (log_pos (by norm_num)) h₁
    rw [logb_one] at h₂
    unfold crossing;linarith
  have hl := objective_concentration hp hs h (fun _ => crossing) (fun _ => he)
  have hu' := objective_concentration hp hs h t (fun n => (ht n).2)
  have hd := (tendsto_pow_atTop_nhds_zero_of_lt_one hp₀.le hp₁).const_mul (3:ℝ)
  have hl' : Tendsto (fun n => objective (joint P n) crossing) atTop (𝓝 reverse) := by
    simpa [crossing_value] using hl.add_const reverse
  have hu'' : Tendsto (fun n => objective (joint P n) (t n) - limitDual (t n) +
      reverse + 3*p^n) atTop (𝓝 reverse) := by
    simpa using (hu'.add_const reverse).add hd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl' hu''
    (fun n => (hh n).1 crossing) (fun n => by linarith [hu n,crossing_max (t n)])

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Real Finset

variable {k n : ℕ} {α β : Type*}

theorem mass_add (i j : ℕ) :
    mass (some (i+j)) = mass (some i) * mass (some j) := by
  rw [mass,mass,mass,Nat.cast_add,neg_add,rpow_add (by norm_num : (0:ℝ)<2)]

theorem mass_inv (l : ℕ) : (2:ℝ)^l * mass (some l) = 1 := by
  rw [mass,rpow_neg (by norm_num),rpow_natCast,mul_inv_cancel₀ (by positivity)]

theorem balance_tree (A : Finset α) (hA : A.Nonempty) {N : ℕ} (hn : A.card ≤ 2^N) :
    ∃ l : α → ℕ, (∀ i, l i ≤ N) ∧ ∑ i ∈ A, mass (some (l i)) = 1 := by
  classical
  let m := Nat.clog 2 A.card
  have hm : m ≤ N := Nat.clog_le_of_le_pow hn
  have hL : A.card ≤ 2^m := Nat.le_pow_clog (by decide) _
  by_cases hz : m = 0
  · rw [hz,pow_zero] at hL
    have h : A.card = 1 := le_antisymm hL (card_pos.mpr hA)
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp [h,mass]⟩
  have hU : 2^m ≤ 2*A.card := by
    have h := Nat.pow_lt_of_lt_clog (show m-1 < m by omega)
    have he : 2^m = 2*2^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    rw [he]
    omega
  obtain ⟨S,hs,hs'⟩ := exists_subset_card_eq (show 2^m-A.card ≤ A.card by omega)
  let l := fun i => if i ∈ S then m-1 else m
  have he (i) : mass (some (l i)) =
      mass (some m) + if i ∈ S then mass (some m) else 0 := by
    by_cases hi : i ∈ S
    · simp only [l,hi,ite_true]
      rw [dyadic_multiple (show m-1 ≤ m by omega),show m-(m-1)=1 by omega,pow_one,two_mul]
    simp [l,hi]
  refine ⟨l,fun i => by unfold l;split <;> omega,?_⟩
  simp_rw [he,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,
    sum_const,nsmul_eq_mul,hs',Nat.cast_sub hL,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [mass_inv m]

theorem short_leaf {S : Finset α} {N : ℕ} (hn : S.card ≤ 2^N)
    {l : α → ℕ} (hs : ∑ i ∈ S, mass (some (l i)) = 1) : ∃ i ∈ S, l i ≤ N := by
  by_contra! h
  have he : ∑ i ∈ S, mass (some (l i)) ≤ ∑ _i ∈ S, mass (some (N+1)) := by
    apply sum_le_sum
    intro i hi
    rw [mass,mass]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast h i hi))
  rw [hs,sum_const,nsmul_eq_mul] at he
  have h₁ : (S.card:ℝ) ≤ (2:ℝ)^N := by exact_mod_cast hn
  have h₂ := he.trans (mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ mass (some (N+1)) by rw [mass];positivity))
  have h₃ := mass_inv (N+1)
  rw [pow_succ] at h₃
  linarith

variable [Fintype α]

theorem fill {N : ℕ} (hn : Fintype.card α ≤ 2^N)
    {P : α → ℝ} (hp : ∀ i, 0 < P i)
    {δ : ℝ} (hm : ∀ i, P i ≤ δ) {l : α → ℕ}
    (hl : ∀ i, P i ≤ 2*mass (some (l i)))
    (hk : 1 ≤ ∑ i, mass (some (l i))) (hu : ∑ i, mass (some (l i)) ≤ 1+δ) :
    ∃ L : α → ℕ, ∑ i, mass (some (L i)) = 1 ∧
      ∑ i, P i * ((L i:ℝ)-l i) ≤ 6*N*δ := by
  classical
  obtain ⟨S,_,hs⟩ := prune univ l zero_le_one hk (fun i _ =>
    ⟨2^l i,by rw [Nat.cast_pow,Nat.cast_ofNat,mass_inv]⟩)
  obtain ⟨j,hj,hj'⟩ := short_leaf ((card_le_univ S).trans hn) hs
  let A := insert j Sᶜ
  have hA : A.Nonempty := ⟨j,mem_insert_self _ _⟩
  obtain ⟨d,hd,hd'⟩ := balance_tree A hA ((card_le_univ A).trans hn)
  let L := fun i => if i ∈ A then l j + d i else l i
  refine ⟨L,?_,?_⟩
  · have h₁ : ∑ i ∈ A, mass (some (L i)) = mass (some (l j)) := by
      have h' (i) (hi : i ∈ A) : mass (some (L i)) = mass (some (l j))*mass (some (d i)) := by
        rw [← mass_add];simp [L,hi]
      rw [sum_congr rfl h',← mul_sum,hd',mul_one]
    have h₂ : Aᶜ = S.erase j := by ext; simp [A]
    rw [← sum_add_sum_compl A,h₁,h₂]
    have h' (i) (hi : i ∈ S.erase j) : L i = l i := by
      obtain ⟨hij,hi'⟩ := mem_erase.mp hi
      simp [L,A,hij,hi']
    rw [sum_congr rfl (fun i hi => congrArg (fun u => mass (some u)) (h' i hi)),
      add_sum_erase S (fun i => mass (some (l i))) hj,hs]
  have h₁ : ∑ i ∈ Sᶜ, P i ≤ 2*δ := by
    have hh := sum_le_sum (s := Sᶜ) fun i _ => hl i
    rw [← mul_sum] at hh
    rw [← sum_add_sum_compl S,hs] at hu
    linarith
  have h₂ : ∑ i ∈ A, P i ≤ 3*δ := by
    unfold A
    rw [sum_insert (by simpa)]
    linarith [hm j]
  have h₃ : ∑ i, P i * ((L i:ℝ)-l i) ≤ ∑ i ∈ A, P i * (2*N) := by
    rw [← sum_subset (subset_univ A) (f := fun i => P i * ((L i:ℝ)-l i))
      (fun i _ hi => by simp [L,hi])]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i).le
    have h₄ : L i ≤ 2*N := by unfold L;rw [ite_eq_left hi];have := hd i;omega
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast h₄)
  rw [← sum_mul] at h₃
  linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg N)]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Real Finset

variable {k n : ℕ} {α β : Type*}
open Filter Topology InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite

def profile (y : ℝ) := (2:ℝ)^y - y
def fwCost (x t : ℝ) (l : ℤ) := l-x+(2:ℝ)^(1-t+x-l)
def fwMin (x t : ℝ) := 1-t + profile (Int.fract (x-t))

theorem fw_step (x t : ℝ) (l : ℤ) :
    fwCost x t l - fwCost x t (l+1) = (2:ℝ)^(x-t-l) - 1 := by
  rw [fwCost,fwCost,Int.cast_add,Int.cast_one,
    show 1-t+x-(l:ℝ) = 1+(x-t-l) by ring,show 1-t+x-((l:ℝ)+1) = x-t-l by ring,
    rpow_add (by norm_num : (0:ℝ)<2),rpow_one]
  ring

theorem fw_min (x t : ℝ) : fwMin x t = fwCost x t (⌊x-t⌋+1) := by
  rw [fwMin,fwCost,profile,Int.cast_add,Int.cast_one,Int.fract,
    show 1-t+x-((⌊x-t⌋:ℝ)+1) = x-t-⌊x-t⌋ by ring]
  ring

theorem fw_optimum (x t : ℝ) (l : ℤ) : fwMin x t ≤ fwCost x t l := by
  let k := ⌊x-t⌋+1
  have hk : x-t < (k:ℝ) := by unfold k;push_cast;exact Int.lt_floor_add_one _
  have hk' : (k:ℝ)-1 ≤ x-t := by unfold k;push_cast;linarith [Int.floor_le (x-t)]
  rw [fw_min]
  change fwCost x t k ≤ fwCost x t l
  rcases le_total k l with h|h
  · have mono : Monotone (fun i : ℕ => fwCost x t (k+i)) := by
      apply monotone_nat_of_le_succ
      intro i
      dsimp
      rw [← add_assoc,← sub_nonpos,fw_step,sub_nonpos]
      apply rpow_le_one_of_one_le_of_nonpos (by norm_num)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    have := mono (show 0 ≤ (l-k).toNat from Nat.zero_le _)
    simpa only [Nat.cast_zero,add_zero,show k+↑(l-k).toNat = l by omega] using this
  have mono : Monotone (fun i : ℕ => fwCost x t (k-i)) := by
    apply monotone_nat_of_le_succ
    intro i
    dsimp
    rw [show k-(i:ℤ) = k-((i:ℤ)+1)+1 by omega,← sub_nonneg,fw_step,sub_nonneg]
    apply one_le_rpow (by norm_num)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have := mono (show 0 ≤ (k-l).toNat from Nat.zero_le _)
  simpa only [Nat.cast_zero,sub_zero,show k-↑(k-l).toNat = l by omega] using this

theorem fw_tie {x t : ℝ} {l : ℤ} (hl : x-t ≤ l) (hu : l ≤ x-t+1) :
    fwMin x t = fwCost x t l := by
  rw [fw_min]
  rcases hl.eq_or_lt with h|h
  · rw [h,Int.floor_intCast]
    have he := fw_step x t l
    rw [h,sub_self,rpow_zero,sub_self] at he
    exact (sub_eq_zero.mp he).symm
  have he : ⌊x-t⌋ = l-1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [he,sub_add_cancel]

theorem short_tie {p t : ℝ} (hp : 0 < p) (hle : p ≤ 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (l : ℕ) (h : (l = length0 p ∧ phase p ≤ t) ∨ (l = length0 p + 1 ∧ t ≤ phase p)) :
    fwMin (-logb 2 p) t = fwCost (-logb 2 p) t l := by
  have hb := phase_bounds p
  rw [phase_eq hp hle] at hb h
  apply fw_tie <;> push_cast <;> rcases h with ⟨rfl,h⟩|⟨rfl,h⟩ <;>
    push_cast <;> linarith [ht.1,ht.2]

theorem fw_weight {p : ℝ} (hp : 0 < p) (t : ℝ) (l : ℕ) :
    p*fwCost (-logb 2 p) t l =
      p*((l:ℝ) - -logb 2 p) + (2:ℝ)^(1-t)*mass (some l) := by
  rw [fwCost,Int.cast_natCast,mul_add,mass,sub_eq_add_neg (_ + -logb 2 p) (l:ℝ),
    rpow_add (by norm_num : (0:ℝ)<2),rpow_add (by norm_num : (0:ℝ)<2),
    rpow_neg (by norm_num : (0:ℝ)≤2),rpow_logb (by norm_num) (by norm_num) hp]
  field_simp

variable [Fintype α]

def redundancy (P : α → ℝ) (l : α → ℕ) :=
  ∑ i, P i*((l i:ℝ)-info P i)

def fwDual (P : α → ℝ) (t : ℝ) :=
  (∑ i, P i*fwMin (info P i) t) - (2:ℝ)^(1-t)

def huffman (P : α → ℝ) :=
  sInf {D | ∃ l : α → ℕ, ∑ i, mass (some (l i)) = 1 ∧ redundancy P l = D}

theorem redundant_eq {P : α → ℝ} (hp : ∀ i, 0 < P i) (l : α → ℕ) :
    redundancy P l = divergence P (fun i => mass (some (l i))) := by
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [mass,info,logb_div (hp i).ne' (by positivity),logb_rpow (by norm_num) (by norm_num)]
  ring

theorem fw_identity {P : α → ℝ} (hp : ∀ i, 0 < P i) (t : ℝ) (l : α → ℕ) :
    ∑ i, P i*fwCost (info P i) t (l i) =
      redundancy P l + (2:ℝ)^(1-t)*∑ i, mass (some (l i)) := by
  simp only [info,fw_weight (hp _),sum_add_distrib,← mul_sum,redundancy]

theorem fw_lower {P : α → ℝ} (hp : ∀ i, 0 < P i) (t : ℝ) (l : α → ℕ)
    (hk : ∑ i, mass (some (l i)) = 1) : fwDual P t ≤ redundancy P l := by
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (fw_optimum (info P i) t (l i)) (hp i).le
  rw [fw_identity hp t l,hk,mul_one] at h
  rw [fwDual,sub_le_iff_le_add]
  exact h

theorem fw_sandwich {P : α → ℝ} (hp : ∀ i, 0 < P i) (hs : ∑ i, P i = 1)
    {N : ℕ} (hn : Fintype.card α ≤ 2^N) {δ : ℝ} (hd : 0 ≤ δ) (hm : ∀ i, P i ≤ δ) :
    (∀ t, fwDual P t ≤ huffman P) ∧
    ∃ t ∈ Set.Icc (0:ℝ) 1, huffman P ≤ fwDual P t + 6*N*δ := by
  obtain ⟨t,ht,l,hl,hu,h⟩ := threshold_round hp hs hd hm
  have hle (i) : P i ≤ 1 :=
    (single_le_sum (f := P) (fun j _ => (hp j).le) (mem_univ i)).trans_eq hs
  have he (i) : P i ≤ 2*mass (some (l i)) := by
    have h' := (low_bounds (hp i) (hle i)).1
    rcases h i with ⟨hi,_⟩|⟨hi,_⟩
    · rw [hi,short_low]
      linarith [hp i]
    rw [hi]
    exact h'
  obtain ⟨L,hL,h'⟩ := fill hn hp hm he hl hu
  have hf : redundancy P l ≤ fwDual P t := by
    have he' (i) : fwMin (info P i) t = fwCost (info P i) t (l i) :=
      short_tie (hp i) (hle i) ht _ (h i)
    unfold fwDual
    simp_rw [he']
    rw [fw_identity hp]
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^(1-t)) hl]
  have hL' : redundancy P L ≤ fwDual P t + 6*N*δ := by
    have h₁ : redundancy P L - redundancy P l = ∑ i, P i * ((L i:ℝ)-l i) := by
      rw [redundancy,redundancy,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith only [h₁,hf,h']
  let U := {D | ∃ l : α → ℕ, ∑ i, mass (some (l i)) = 1 ∧ redundancy P l = D}
  have h₁ : redundancy P L ∈ U := ⟨L,hL,rfl⟩
  have h₂ (u : ℝ) : fwDual P u ∈ lowerBounds U := by
    rintro D ⟨l,hl,rfl⟩
    exact fw_lower hp u l hl
  exact ⟨fun u => le_csInf ⟨_,h₁⟩ (h₂ u), t,ht,(csInf_le ⟨_,h₂ t⟩ h₁).trans hL'⟩

theorem profile_endpoints : profile 0 = profile 1 := by norm_num [profile]

def fwWave : Loop :=
  ⟨AddCircle.liftIco 1 0 (fun x => (profile x : ℂ)),AddCircle.liftIco_zero_continuous
    (congrArg Complex.ofReal profile_endpoints) (by unfold profile;fun_prop)⟩

theorem fw_wave_val {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1) :
    fwWave (x : AddCircle (1:ℝ)) = (profile x:ℂ) := by
  rcases hr.eq_or_lt with rfl|h
  · have he := AddCircle.coe_fract (1:ℝ)
    rw [← he,Int.fract_one]
    exact (AddCircle.liftIco_zero_coe_apply (f := fun x => (profile x:ℂ))
      (show (0:ℝ) ∈ Set.Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)).trans
        (congrArg Complex.ofReal profile_endpoints)
  exact AddCircle.liftIco_zero_coe_apply (f := fun x => (profile x:ℂ))
    (show x ∈ Set.Ico 0 1 from ⟨hl,h⟩)

theorem fw_wave_mean : (mean fwWave).re = 1/log 2 - 1/2 := by
  have h : mean fwWave = ∫ x in (0:ℝ)..1, (profile x:ℂ) := by
    rw [mean,fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add,div_one,one_smul,neg_zero,fourier_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact fw_wave_val hx.1 hx.2
  have hp : 0 < (2:ℝ) := by norm_num
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  have he : (∫ u in (0:ℝ)..1, (2:ℝ)^u) = 1 / Real.log 2 := by
    simp_rw [Real.rpow_def_of_pos hp]
    rw [intervalIntegral.integral_comp_mul_left Real.exp ht.ne', integral_exp]
    norm_num [Real.exp_log hp, one_div]
  rw [h,intervalIntegral.integral_ofReal,Complex.ofReal_re]
  unfold profile
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop),he,integral_id]
  norm_num

def fwLimit (t : ℝ) := 1-t+(1/log 2 - 1/2) - (2:ℝ)^(1-t)

theorem fw_crossing : fwLimit crossing = forward := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  rw [fwLimit,rpow_sub (by norm_num : (0:ℝ)<2),rpow_one,crossing_pow]
  unfold forward crossing
  field_simp
  ring

theorem fw_max (t : ℝ) : fwLimit t ≤ forward := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  have h := add_one_le_exp (log 2*(crossing-t))
  rw [← rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_sub (by norm_num : (0:ℝ)<2),
    crossing_pow,le_div_iff₀ (by positivity)] at h
  rw [← fw_crossing,fwLimit,fwLimit,rpow_sub (by norm_num : (0:ℝ)<2),
    rpow_sub (by norm_num : (0:ℝ)<2),rpow_one,crossing_pow]
  field_simp
  linarith

theorem fw_centered {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (t : ℝ) (n : ℕ) :
    fwDual (joint P n) t - fwLimit t =
      (average P (info P) n t fwWave).re - (mean fwWave).re := by
  have he (x) : fwMin (info (joint P n) x) t =
      1-t + (fwWave ((total (info P) n x-t:ℝ) : AddCircle (1:ℝ))).re := by
    rw [fwMin,info_joint hp n x,← AddCircle.coe_fract (total (info P) n x-t),
      fw_wave_val (Int.fract_nonneg _) (Int.fract_lt_one _).le,Complex.ofReal_re]
  rw [fwDual,fwLimit,average,fw_wave_mean,Complex.re_sum]
  simp_rw [he,mul_add,sum_add_distrib,← sum_mul,joint_sum hs,Complex.re_ofReal_mul]
  ring

theorem fw_concentration {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (h : NonArithmetic (info P)) (t : ℕ → ℝ) :
    Tendsto (fun n => fwDual (joint P n) (t n) - fwLimit (t n)) atTop (𝓝 0) := by
  simp_rw [fw_centered hp hs]
  have h₁ := Complex.continuous_re.continuousAt.tendsto.comp (weyl hp hs h t fwWave)
  simpa using h₁.sub (tendsto_const_nhds (x := (mean fwWave).re))

theorem huffman_limit {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (h : NonArithmetic (info P)) :
    Tendsto (fun n => huffman (joint P n)) atTop (𝓝 forward) := by
  obtain ⟨p,hp₀,hp₁,hm⟩ := max_atom hp hs h
  let B := Fintype.card α
  have hb (n : ℕ) : Fintype.card (Fin n → α) ≤ 2^(B*n) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hh (n) := fw_sandwich (joint_pos hp n) (joint_sum hs n) (hb n) (by positivity) (hm n)
  choose t ht hu using fun n => (hh n).2
  have hl := fw_concentration hp hs h (fun _ => crossing)
  have hu' := fw_concentration hp hs h t
  have hd : Tendsto (fun n : ℕ => 6*((B*n:ℕ):ℝ)*p^n) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_pow_const_mul_const_pow_of_lt_one 1 hp₀.le hp₁).const_mul
      (6*(B:ℝ))
  have hl' : Tendsto (fun n => fwDual (joint P n) crossing) atTop (𝓝 forward) := by
    simpa [fw_crossing] using hl.add_const forward
  have hu'' : Tendsto (fun n => fwDual (joint P n) (t n) - fwLimit (t n) +
      forward + 6*((B*n:ℕ):ℝ)*p^n) atTop (𝓝 forward) := by
    simpa using (hu'.add_const forward).add hd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl' hu''
    (fun n => (hh n).1 crossing) (fun n => by linarith [hu n,fw_max (t n)])

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end
