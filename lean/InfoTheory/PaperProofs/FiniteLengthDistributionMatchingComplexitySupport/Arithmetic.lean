module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Lattice
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Real Finset

variable {k n : ℕ} {α β : Type*}

open Polynomial InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite

theorem irreducible_radical {n : ℕ} (hn : 0 < n) :
    Irreducible ((X:ℚ[X])^n - C 2) := by
  let P := (X:ℤ[X])^n - C 2
  let I := Ideal.span ({2} : Set ℤ)
  have hm : P.Monic := monic_X_pow_sub_C _ hn.ne'
  have hp : I.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)
  have hd : P.degree = n := degree_X_pow_sub_C hn _
  have h : Irreducible P := by
    apply irreducible_of_eisenstein_criterion hp _ _ (by rw [hd];simpa) _ hm.isPrimitive
    · rw [hm]
      exact hp.one_notMem
    · intro i hi
      rw [hd] at hi
      have hi' : i < n := by simpa using hi
      unfold I P
      rw [Ideal.mem_span_singleton,coeff_sub,coeff_X_pow,coeff_C]
      by_cases h : i = 0 <;> simp [h,hi'.ne,hn.ne]
    unfold I P
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,coeff_sub,coeff_X_pow,coeff_C]
    norm_num [hn.ne]
  rw [show (C 2 : ℚ[X]) = 2 by rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one,one_add_one_eq_two]]
  simpa [P] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp h

theorem radical_minpoly {n : ℕ} (hn : 0 < n) :
    minpoly ℚ (ratio n) = (X:ℚ[X])^n - C 2 := by
  apply (minpoly.eq_of_irreducible_of_monic (irreducible_radical hn) _
    (monic_X_pow_sub_C _ hn.ne')).symm
  simp [(ratio_spec hn).2.1]


theorem dyadic_split (hn : 0 < n) (k : ℤ) :
    ∃ j : ℕ, ∃ c : ℚ, j < n ∧ 0 < c ∧ (2:ℝ)^((k:ℝ)/n) = c * ratio n^j ∧
      (j=0 → ∃ z : ℤ, (k:ℝ)/n = z) := by
  let j := (k%n).toNat
  let m : ℤ := k/n
  have hj : (j:ℤ) = k%n := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hu : j < n := by exact_mod_cast (hj.trans_lt (Int.emod_lt_of_pos _ (by positivity)))
  have he : (k:ℝ)/n = m+(j:ℝ)/n := by
    have h : (j:ℝ)+n*(m:ℝ) = k := by
      exact_mod_cast (by rw [hj,Int.emod_add_mul_ediv] : (j:ℤ)+n*m = k)
    field_simp
    linarith
  refine ⟨j,(2:ℚ)^m,hu,by positivity,?_,fun hz => ⟨m,by simpa [hz] using he⟩⟩
  rw [he,rpow_add (by norm_num : (0:ℝ)<2)]
  simp [(ratio_spec hn).2.2,rpow_intCast]

variable [Fintype α]

theorem radical_sum {m : α → ℕ} (hn : 0 < n) (hm : ∀ i, m i < n)
    {c : α → ℚ} (hc : ∀ i, 0 < c i)
    (hs : ∑ i, (c i:ℝ)*ratio n^(m i) = 1) : ∀ i, m i = 0 := by
  let F := ∑ i, (C (c i) * X^(m i):ℚ[X])
  have hdeg : F.natDegree ≤ n-1 := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := hm i;omega)
  have hzero : aeval (ratio n) (F-1) = 0 := by simp [F,hs]
  have he : F-1 = 0 := by
    by_contra h
    have h₁ := natDegree_le_of_dvd (minpoly.dvd ℚ _ hzero) h
    rw [radical_minpoly hn,natDegree_X_pow_sub_C] at h₁
    have h₂ := natDegree_sub_le F 1
    rw [natDegree_one] at h₂
    omega
  have h₀ := congrArg (fun p : ℚ[X] => eval 0 p) (sub_eq_zero.mp he)
  have h₁ := congrArg (fun p : ℚ[X] => eval 1 p) (sub_eq_zero.mp he)
  simp [F,eval_finsetSum] at h₀ h₁
  intro i
  by_contra hi
  have hlt : ∑ j, c j * (0:ℚ)^m j < ∑ j, c j := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,by simp [hi,hc]⟩
    by_cases h : m j = 0 <;> simp [h,(hc j).le]
  linarith

theorem rational_information {P : α → ℝ} (hp : ∀ i, 0 < P i) (hs : ∑ i, P i = 1)
    (hn : 0 < n) (hy : ∀ i, ∃ l : ℤ, (n:ℝ)*info P i = l) :
    ∀ i, ∃ l : ℤ, info P i = l := by
  choose l hl using hy
  choose m c hm hc he hz using fun i => dyadic_split hn (-(l i))
  have h₁ (i) : ((-(l i):ℤ):ℝ)/n = -info P i := by
    rw [Int.cast_neg,← hl]
    field_simp
  have h₂ (i) : (c i:ℝ)*ratio n^(m i) = P i := by
    rw [← he i,h₁,info,neg_neg,rpow_logb (by norm_num) (by norm_num) (hp i)]
  have h₃ := radical_sum hn hm hc (by simp_rw [h₂]; exact hs)
  intro i
  obtain ⟨r,hr⟩ := hz i (h₃ i)
  rw [h₁] at hr
  exact ⟨-r,by rw [Int.cast_neg,← hr,neg_neg]⟩


theorem span_irrational {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {q : ℕ} (hq : 2 ≤ q) {a ρ : ℝ} (hy : Lattice (info P) q a)
    (hρ : ρ < 1) (hr : Contract P (info P) q ρ) : Irrational (q*a) := by
  rintro ⟨r,he⟩
  have hd := r.pos
  have hq' : 0 < q := by omega
  have h₁ : ∀ i, ∃ l : ℤ, ((q*r.den:ℕ):ℝ)*info P i = l := by
    intro i
    obtain ⟨k,hk⟩ := hy i
    refine ⟨r.num + r.den*k,?_⟩
    push_cast
    rw [Rat.cast_def,div_eq_iff (by positivity)] at he
    linarith [congrArg (fun t : ℝ => r.den*t) hk]
  choose z hz using rational_information hp hs (Nat.mul_pos hq' hd) h₁
  have h₂ : char P (info P) (2*π*1) = 1 := by
    have h' (x) : cis (2*π*info P x) = 1 := by
      rw [hz,cis,show ((2*π*(z x:ℝ):ℝ):ℂ)*Complex.I = (z x:ℂ)*(2*π*Complex.I)
        by push_cast;ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp only [char,h',mul_one,← Complex.ofReal_sum,hs,Complex.ofReal_one]
  have h₃ := hr 1 one_pos hq
  rw [Nat.cast_one,h₂,norm_one] at h₃
  exact hρ.not_ge h₃

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Real Finset

variable {k n : ℕ} {α β : Type*}

open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite

theorem fine_grid {x ε : ℝ} (hx : Irrational x) (he : 0 < ε) :
    ∃ r : ℚ, |x-r| < 1/(r.den:ℝ)^2 ∧ 2/(r.den:ℝ) < ε := by
  let f := fun r : ℚ => (r.num,r.den)
  have hf : Function.Injective f := by
    intro a b h
    simp only [f,Prod.mk_inj] at h
    rw [← Rat.num_div_den a,← Rat.num_div_den b,h.1,h.2]
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  by_contra! hn
  apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx
  let A (j : ℕ) := Set.Icc (⌊x*j⌋-1) (⌊x*j⌋+2) ×ˢ ({j} : Set ℕ)
  have hfin : (⋃ j ∈ Set.Iic N, A j).Finite := Set.Finite.biUnion (Set.finite_Iic _)
    (fun j _ => (Set.finite_Icc _ _).prod (Set.finite_singleton _))
  refine (hfin.subset ?_).of_finite_image hf.injOn
  rintro _ ⟨r,hr,rfl⟩
  change |x-r| < 1/(r.den:ℝ)^2 at hr
  have hd : (1:ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hd' : (0:ℝ) < r.den := by linarith
  have h₁ := hn r hr
  rw [le_div_iff₀ hd'] at h₁
  have h₂ : (r.den:ℝ) ≤ N := ((le_div_iff₀' he).mpr h₁).trans hN.le
  refine Set.mem_iUnion₂.mpr ⟨r.den,show r.den ≤ N by exact_mod_cast h₂,?_,rfl⟩
  have h₃ : |x*(r.den:ℝ)-r.num| < 1 := by
    rw [Rat.cast_def] at hr
    have h₄ := mul_lt_mul_of_pos_right hr hd'
    have h₅ : |x*(r.den:ℝ)-r.num| = |x-r.num/(r.den:ℝ)| * r.den := by
      conv_rhs => rhs;rw [← abs_of_pos hd']
      rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hd'.ne']
    rw [h₅]
    exact h₄.trans_le (by field_simp;linarith)
  have h₄ := abs_lt.mp h₃
  have h₅ := Int.floor_le (x*r.den)
  have h₆ := Int.lt_floor_add_one (x*r.den)
  change r.num ∈ Set.Icc _ _
  constructor
  · exact_mod_cast (by linarith : (⌊x*r.den⌋:ℝ)-1 ≤ r.num)
  exact_mod_cast (by linarith : (r.num:ℝ) ≤ (⌊x*r.den⌋:ℝ)+2)

theorem rational_grid (r : ℚ) (k : ℤ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ r.den ∧ ∃ z : ℤ, (n:ℝ)*r = (k:ℝ)/r.den+z := by
  obtain ⟨a,b,h⟩ := r.isCoprime_num_den
  let m := -(k*a)
  let d := (r.den:ℤ)
  have hd : 0 < d := by unfold d;exact_mod_cast r.pos
  let n := (d-m%d).toNat
  have h₁ := Int.emod_lt_of_pos m hd
  have h₂ := Int.emod_nonneg m hd.ne'
  have h₃ : (n:ℤ) = d-m%d := Int.toNat_of_nonneg (by omega)
  refine ⟨n,by omega,by omega, (1+m/d)*r.num-k*b,?_⟩
  have h₄ : (n:ℤ)*r.num = k+d*((1+m/d)*r.num-k*b) := by
    rw [h₃,Int.emod_def]
    change a*r.num+b*d=1 at h
    have he : m*r.num = -k+k*b*d := by
      unfold m
      linarith only [congrArg (fun c => k*c) h]
    linarith only [he]
  have h₅ := congrArg (fun v : ℤ => (v:ℝ)) h₄
  unfold d at *
  have hd' := r.pos
  rw [Rat.cast_def]
  push_cast at h₅ ⊢
  field_simp
  linarith only [h₅]


theorem approximation {x ε : ℝ} (hx : Irrational x) (he : 0 < ε) (y : ℝ) :
    ∃ n : ℕ, 0 < n ∧ 0 < Int.fract (y-n*x) ∧ Int.fract (y-n*x) < ε ∧
      Int.fract (y-n*x) < 2/(n:ℝ) := by
  obtain ⟨r,hr,h₁⟩ := fine_grid hx (lt_min he zero_lt_one)
  let d := (r.den:ℝ)
  have hd : 0 < d := by unfold d;exact_mod_cast r.pos
  have hε : 2/d < ε := (lt_min_iff.mp h₁).1
  have hδ : 2/d < 1 := (lt_min_iff.mp h₁).2
  let k := if x < r then ⌊y*d⌋ else ⌊y*d⌋-1
  obtain ⟨n,hn,hn',z,hz⟩ := rational_grid r k
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hn₁ : (n:ℝ) ≤ d := by unfold d;exact_mod_cast hn'
  have ha : |(n:ℝ)*(x-r)| < 1/d := by
    rw [abs_mul,abs_of_pos hn₀]
    exact (mul_lt_mul_of_pos_left hr hn₀).trans_le
      ((mul_le_mul_of_nonneg_right hn₁ (by positivity)).trans_eq (by change d*(1/d^2)=1/d;field_simp))
  have hb := abs_lt.mp ha
  have hf := Int.floor_le (y*d)
  have hf' := Int.lt_floor_add_one (y*d)
  have h : 0 < y-k/d-n*(x-r) ∧ y-k/d-n*(x-r) < 2/d := by
    have ht : 2/d = 2*(1/d) := by ring
    have hf₁ := Int.floor_le (d*y)
    have hf₂ := Int.lt_floor_add_one (d*y)
    unfold k
    split
    · rename_i hl
      have h₀ : 0 ≤ y-(⌊y*d⌋:ℝ)/d := sub_nonneg.mpr ((div_le_iff₀ hd).mpr hf)
      have h₁ : y-(⌊y*d⌋:ℝ)/d < 1/d := by field_simp;linarith
      constructor <;> linarith [mul_neg_of_pos_of_neg hn₀ (sub_neg.mpr hl)]
    rename_i hl
    push_cast
    have h₀ : 1/d ≤ y-((⌊y*d⌋:ℝ)-1)/d := by field_simp;linarith
    have h₁ : y-((⌊y*d⌋:ℝ)-1)/d < 2/d := by field_simp;linarith
    constructor <;> linarith [mul_nonneg hn₀.le (sub_nonneg.mpr (not_lt.mp hl))]
  have heq : y-n*x = y-k/d-n*(x-r)-z := by unfold d;linarith
  refine ⟨n,hn,?_⟩
  rw [heq,Int.fract_sub_intCast,Int.fract_eq_self.mpr ⟨h.1.le,h.2.trans hδ⟩]
  exact ⟨h.1,h.2.trans hε,h.2.trans_le (div_le_div_of_nonneg_left (by norm_num) hn₀ hn₁)⟩

theorem directed {x : ℝ} (hx : Irrational x) (y : ℝ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ 0 < Int.fract (y-n*x) ∧ Int.fract (y-n*x) < 2/(n:ℝ) := by
  have h : ∃ ε : ℝ, 0 < ε ∧ ∀ i : ℕ, i ≤ N → 0 < Int.fract (y-i*x) →
      ε ≤ Int.fract (y-i*x) := by
    induction N with
    | zero =>
      by_cases h : 0 < Int.fract y
      · exact ⟨_,h,fun i hi _ => by simp [Nat.eq_zero_of_le_zero hi]⟩
      exact ⟨1,one_pos,fun i hi hu => False.elim (h (by simpa [Nat.eq_zero_of_le_zero hi] using hu))⟩
    | succ N ih =>
      obtain ⟨ε,he,h⟩ := ih
      by_cases hu : 0 < Int.fract (y-((N+1:ℕ):ℝ)*x)
      · refine ⟨_,lt_min he hu,fun i hi hi' => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with rfl|hl
        · exact min_le_right _ _
        exact (min_le_left _ _).trans (h _ (by omega) hi')
      refine ⟨ε,he,fun i hi hi' => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl|hl
      · exact absurd hi' hu
      exact h _ (by omega) hi'
  obtain ⟨ε,he,h⟩ := h
  obtain ⟨n,_,h₁,h₂,h₃⟩ := approximation hx he y
  exact ⟨n,lt_of_not_ge fun h' => h₂.not_ge (h _ h' h₁),h₁,h₃⟩

theorem boundary_recurrence [Fintype α] {P : α → ℝ} (hp : ∀ x, 0 < P x)
    (hs : ∑ x, P x = 1) {q : ℕ} (hq : 2 ≤ q) {a ρ : ℝ}
    (hy : Lattice (info P) q a) (hρ : ρ < 1) (hr : Contract P (info P) q ρ) (N : ℕ) :
    ∃ n > N, 0 < delta q (origin q n a) ∧ delta q (origin q n a) < 2/((q:ℝ)*n) ∧
      2/((q:ℝ)*n) ≤ 1/(n:ℝ) := by
  obtain ⟨n,hn,hl,hu⟩ := directed (span_irrational hp hs hq hy hρ hr) (q*theta q) N
  have hn' : 0 < n := by omega
  have hq' : 0 < q := by omega
  have he : q*(theta q-origin q n a) = q*theta q - n*(q*a) + ⌊q*n*a⌋ := by
    rw [origin,Int.fract]
    field_simp
    ring
  refine ⟨n,hn,?_⟩
  rw [delta,he,Int.fract_add_intCast]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_mul_eq_div_div_swap]
    exact div_lt_div_of_pos_right hu (by positivity)
  field_simp
  exact_mod_cast hq

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Real Finset

variable {k n : ℕ} {α β : Type*}
open MeasureTheory Filter Topology InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite

def orbit (x y : ℝ) (n : ℕ) (f : Loop) :=
  (∑ j ∈ range n, f ((j*x+y:ℝ) : AddCircle (1:ℝ)))/(n:ℂ)

theorem orbit_dist (x y : ℝ) (n : ℕ) (f g : Loop) :
    dist (orbit x y n f) (orbit x y n g) ≤ dist f g := by
  by_cases hn : n=0
  · simp [hn,orbit]
  rw [dist_eq_norm,dist_eq_norm,orbit,orbit,←sub_div,←sum_sub_distrib,norm_div,
    Complex.norm_natCast,div_le_iff₀ (by positivity)]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (sum_le_sum (s := range n) (fun j _ =>
    (f-g).norm_coe_le_norm ((j*x+y:ℝ) : AddCircle (1:ℝ))))
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem mode_orbit {x : ℝ} (hx : Irrational x) (y : ℝ) {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun n => orbit x y n (fourier m)) atTop (𝓝 0) := by
  let z := cis (2*π*m*x)
  have hz : z ≠ 1 := by
    intro he
    have h : cos (2*π*m*x) = 1 := by
      simpa only [z,cis,Complex.exp_ofReal_mul_I_re,Complex.one_re] using congrArg Complex.re he
    obtain ⟨k,hk⟩ := (cos_eq_one_iff _).mp h
    apply (hx.intCast_mul hm).ne_int k
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  have h₀ (j : ℕ) : fourier m ((j*x+y:ℝ) : AddCircle (1:ℝ)) =
      z^j*cis (2*π*m*y) := by
    rw [fourier_coe_apply]
    unfold z cis
    rw [←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1
    push_cast
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _)
    (show ∀ n : ℕ, ‖orbit x y n (fourier m)‖ ≤ (2/‖z-1‖)/(n:ℝ) from ?_)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  intro n
  unfold orbit
  simp_rw [h₀,←sum_mul,geom_sum_eq hz,norm_div,norm_mul,Complex.norm_natCast]
  rw [cis,Complex.norm_exp_ofReal_mul_I,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [norm_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (norm_sub_le _ _)
  simp only [norm_pow,norm_one,z,cis,Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem orbit_poly {x : ℝ} (hx : Irrational x) (y : ℝ) (f : Loop)
    (hf : f ∈ Submodule.span ℂ (Set.range (@fourier (1:ℝ)))) :
    Tendsto (fun n => orbit x y n f) atTop (𝓝 (mean f)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m,rfl⟩ := hf
    rw [mean,fourierCoeff_fourier]
    by_cases hm : m = 0
    · subst m
      rw [Pi.single_eq_same]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp [orbit,hn.ne']
    rw [Pi.single_eq_of_ne (Ne.symm hm)]
    exact mode_orbit hx y hm
  | zero => simp [orbit,mean_int]
  | add f g _ _ h₁ h₂ =>
    have he (n) : orbit x y n (f+g) = orbit x y n f + orbit x y n g := by
      simp [orbit,sum_add_distrib,add_div]
    have he' : mean (f+g) = mean f + mean g := by
      rw [mean_int,mean_int,mean_int,← integral_add (loop_integrable f) (loop_integrable g)]
      rfl
    simp only [he,he']
    exact h₁.add h₂
  | smul a f _ h₁ =>
    have he (n) : orbit x y n (a • f) = a * orbit x y n f := by
      simp [orbit,←mul_sum,mul_div_assoc]
    have he' : mean (a • f) = a * mean f := fourierCoeff.const_smul f a 0
    simp only [he,he']
    exact tendsto_const_nhds.mul h₁

theorem orbit_limit {x : ℝ} (hx : Irrational x) (y : ℝ) (f : Loop) :
    Tendsto (fun n => orbit x y n f) atTop (𝓝 (mean f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hcl : f ∈ (Submodule.span ℂ (Set.range (@fourier (1:ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top];trivial
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp
    (show f ∈ closure ((Submodule.span ℂ (Set.range (@fourier (1:ℝ)))) : Set Loop) from hcl)
    (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (orbit_poly hx y g hg) (ε/3) (by positivity)]
    with n hn
  have h₁ := (orbit_dist x y n f g).trans_lt hd
  have h₂ := (mean_dist g f).trans_lt (by rwa [dist_comm] : dist g f < ε/3)
  apply lt_of_le_of_lt (dist_triangle _ (orbit x y n g) _)
  linarith [dist_triangle (orbit x y n g) (mean g) (mean f)]
def cycleValue (q : ℕ) (x : ℝ) := reverse + deviation (halfStep q) x / log 2

theorem cycle_join {q : ℕ} (hq : 0 < q) : cycleValue q 0 = cycleValue q 1 := by
  rw [cycleValue,cycleValue,endpoints_deviation (halfStep_bounds hq).1 (halfStep_bounds hq).2]

def cycle {q : ℕ} (hq : 0 < q) : Loop :=
  ⟨AddCircle.liftIco 1 0 (fun x => (cycleValue q x : ℂ)),AddCircle.liftIco_zero_continuous
    (congrArg Complex.ofReal (cycle_join hq)) (by unfold cycleValue deviation;fun_prop)⟩

theorem cycle_val {q : ℕ} (hq : 0 < q) {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1) :
    cycle hq (x : AddCircle (1:ℝ)) = (cycleValue q x:ℂ) := by
  rcases hr.eq_or_lt with rfl|h
  · have he := AddCircle.coe_fract (1:ℝ)
    rw [← he,Int.fract_one]
    exact (AddCircle.liftIco_zero_coe_apply (f := fun x => (cycleValue q x:ℂ))
      (show (0:ℝ) ∈ Set.Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)).trans
        (congrArg Complex.ofReal (cycle_join hq))
  exact AddCircle.liftIco_zero_coe_apply (f := fun x => (cycleValue q x:ℂ))
    (show x ∈ Set.Ico 0 1 from ⟨hl,h⟩)

theorem cycle_mean {q : ℕ} (hq : 0 < q) :
    (mean (cycle hq)).re = logb 2 (4*q*(ratio q-1)/(exp 1*(2:ℝ)^(1/(2*q:ℝ)))) := by
  have h : mean (cycle hq) = ∫ x in (0:ℝ)..1, (cycleValue q x:ℂ) := by
    rw [mean,fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add,div_one,one_smul,neg_zero,fourier_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact cycle_val hq hx.1 hx.2
  rw [h,intervalIntegral.integral_ofReal,Complex.ofReal_re,← cesaro_mean hq]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  dsimp only
  rw [cycleValue,←curve_scaled_phase hq hx.1 hx.2,mul_div_cancel_right₀ _
    (log_pos (by norm_num : (1:ℝ)<2)).ne']
  ring

theorem cycle_origin {q : ℕ} (hq : 0 < q) (a : ℝ) (j : ℕ) :
    cycle hq ((j* -(q*a)+q*theta q:ℝ) : AddCircle (1:ℝ)) = (curve q (origin q j a):ℂ) := by
  let x := (j:ℝ)* -(q*a)+q*theta q
  have he : q*(theta q-origin q j a) = x + ⌊q*j*a⌋ := by
    rw [origin,Int.fract]
    unfold x
    field_simp
    ring
  have h₀ : Int.fract x = q*delta q (origin q j a) := by
    rw [delta,he,Int.fract_add_intCast,mul_div_cancel₀ _ (by positivity)]
  rw [←AddCircle.coe_fract x,cycle_val hq (Int.fract_nonneg _) (Int.fract_lt_one _).le,
    cycleValue,h₀,←scaled_curve hq,mul_div_cancel_right₀ _
      (log_pos (by norm_num : (1:ℝ)<2)).ne']
  congr 1
  ring

theorem phase_averages {q : ℕ} (hq : 0 < q) {a : ℝ} (h : Irrational (q*a)) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, curve q (origin q j a))/(n:ℝ)) atTop
      (𝓝 (logb 2 (4*q*(ratio q-1)/(exp 1*(2:ℝ)^(1/(2*q:ℝ)))))) := by
  have hh := Complex.continuous_re.continuousAt.tendsto.comp (orbit_limit h.neg (q*theta q) (cycle hq))
  rw [cycle_mean] at hh
  apply hh.congr'
  filter_upwards with n
  simp only [Function.comp_apply,orbit,cycle_origin hq,← Complex.ofReal_sum,←Complex.ofReal_natCast,
    ← Complex.ofReal_div,Complex.ofReal_re]


theorem orbit_geometric {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) (n : ℕ) :
    ∑ i ∈ range n, x^i ≤ 1/(1-x) := by
  rw [geom_sum_eq h₁.ne,show (x^n-1)/(x-1) = (1-x^n)/(1-x) by
    rw [←neg_div_neg_eq];ring_nf]
  exact div_le_div_of_nonneg_right (by have := pow_nonneg h₀ n;linarith) (by linarith)

/-- The time average equals the period average along irrational phase
rotations. For q ≥ 2 the contraction condition forces irrationality. -/
theorem time_mean [Fintype α] {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {p : ℝ} (hp' : 0 ≤ p) (hp₁ : p < 1) (hm : ∀ x, P x ≤ p)
    {q : ℕ} (hq : 0 < q) {a ρ : ℝ} (hy : Lattice (info P) q a)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hr : Contract P (info P) q ρ)
    (hi : Irrational (q*a)) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, optimal (joint P j))/(n:ℝ)) atTop
      (𝓝 (logb 2 (4*q*(ratio q-1)/(exp 1*(2:ℝ)^(1/(2*q:ℝ)))))) := by
  have h : Tendsto (fun n : ℕ =>
      (∑ j ∈ range n, optimal (joint P j))/(n:ℝ) -
      (∑ j ∈ range n, curve q (origin q j a))/(n:ℝ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _)
      (show ∀ n : ℕ, _ ≤ (4*q*(1/(1-ρ))+3*(1/(1-p)))/(n:ℝ) from ?_)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    intro n
    dsimp
    rw [←sub_div,abs_div,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [←sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (sum_le_sum (fun i _ => lattice_law hp hs hp' hm hq hy hρ hr i))
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (orbit_geometric hρ hρ' n) (by positivity))
      (mul_le_mul_of_nonneg_left (orbit_geometric hp' hp₁ n) (by positivity))
  simpa using h.add (phase_averages hq hi)

variable [Fintype α] {P : α → ℝ}

theorem nondyadic_phase (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {q : ℕ} (hq : 0 < q) {a : ℝ} (hy : Lattice (info P) q a)
    (h : ¬∀ i, ∃ j : ℤ, info P i = j) : Irrational (q*a) := by
  rintro ⟨r,he⟩
  have hd := r.pos
  apply h
  apply rational_information hp hs (Nat.mul_pos hq hd)
  intro i
  obtain ⟨k,hk⟩ := hy i
  refine ⟨r.num + r.den*k,?_⟩
  push_cast
  rw [Rat.cast_def,div_eq_iff (by positivity)] at he
  linarith [congrArg (fun t : ℝ => r.den*t) hk]

theorem dyadic_phase (_hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    {a : ℝ} (hy : Lattice (info P) 1 a)
    (h : ∀ i, ∃ j : ℤ, info P i = j) (n : ℕ) :
    curve 1 (origin 1 n a) = 0 := by
  have hu : Nonempty α := by
    by_contra! hh
    simp at hs
  obtain ⟨x⟩ := hu
  obtain ⟨j,hj⟩ := h x
  obtain ⟨k,hk⟩ := hy x
  rw [Nat.cast_one,one_mul] at hk
  have h₀ : (1:ℕ)*(n:ℝ)*a = ((n*(j-k):ℤ):ℝ) := by
    push_cast
    rw [show a=(j:ℝ)-k by linarith]
    ring
  rw [origin,h₀,Int.fract_intCast,zero_div,span_one le_rfl zero_lt_one]
  norm_num

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end
