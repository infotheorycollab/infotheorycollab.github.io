module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.SlopeGain

@[expose] public section

/-! Dimension-free tensor resolvent bound and explicit uniform one-body remainder estimates. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Slope
variable {ι : Type} [Fintype ι] {p z : ι → ℝ} {κ e c : ℝ}

def frac (u x : ℝ) := x/(x+u)

theorem frac_product {x y u : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    frac u (x*y) ≤ frac u x + x*(frac u y - frac u 1) := by
  have h1 : frac u x - frac u (x*y) = x*u*(1-y)/((x*y+u)*(x+u)) := by
    unfold frac;field_simp;ring
  have h2 : x*(frac u 1 - frac u y) = x*u*(1-y)/((y+u)*(1+u)) := by
    unfold frac;field_simp;ring
  have h3 : x*(frac u 1-frac u y) ≤ frac u x-frac u (x*y) := by
    rw [h1,h2]
    apply div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr hy'))
      (by positivity)
    exact mul_le_mul (add_le_add_left (mul_le_of_le_one_left hy hx') _)
      (by linarith) (by positivity) (by positivity)
  linarith

structure Constraints (p z : ι → ℝ) (κ e : ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  nn : ∀ i, 0 ≤ z i
  law : ∑ i, p i = 1
  mass : ∑ i, z i*p i = 1
  unshift : ∑ i, z i ≤ (1+e)/s κ e
  shift : ∑ i, z i*frac (e*s κ e) (p i) ≤ 1/((1+e)*s κ e)

theorem Constraints.cap (h : Constraints p z κ e) (i : ι) : p i ≤ 1 := by
  rw [← h.law]
  exact single_le_sum (fun j _ => h.pos j) (mem_univ _)

def wordsOf {k : ℕ} (p : ι → ℝ) (v : Fin k → ι) := ∏ j, p (v j)

def moment (p z : ι → ℝ) (u : ℝ) (k : ℕ) :=
  ∑ v : Fin k → ι, wordsOf z v * frac u (wordsOf p v)

def geom (Z : ℝ) (k : ℕ) := ∑ j ∈ range k, Z^j

theorem moment_step (h : Constraints p z κ e) {u : ℝ} (hu : 0 < u) (k : ℕ) :
    moment p z u (k+1) ≤ (∑ i, z i*frac u (p i)) * (∑ i, z i)^k +
      (moment p z u k-(∑ i, z i)^k*frac u 1) := by
  have hsum : ∑ v : Fin k → ι, wordsOf z v = (∑ i, z i)^k := by
    simpa [wordsOf] using (Fintype.prod_sum (κ := fun _ : Fin k => ι)
      (fun _ i => z i)).symm
  have hstep (i : ι) (v : Fin k → ι) :
      (z i * wordsOf z v)*frac u (p i*wordsOf p v) ≤
      z i*frac u (p i)*wordsOf z v +
        z i*p i*(wordsOf z v*frac u (wordsOf p v)-wordsOf z v*frac u 1) := by
    have hz : 0 ≤ wordsOf z v := prod_nonneg fun j _ => h.nn _
    have hv : 0 ≤ wordsOf p v := prod_nonneg fun j _ => h.pos _
    have ht : wordsOf p v ≤ 1 := by
      simpa [wordsOf] using (prod_le_prod₀ (s:=univ) (f:=fun j => p (v j)) (g:=fun _ => (1:ℝ))
        (fun j _ => h.pos _) (fun j _ => h.cap _))
    linarith [mul_le_mul_of_nonneg_left (frac_product hu (h.pos i) (h.cap i) hv ht)
      (mul_nonneg (h.nn i) hz)]
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ)
    fun v _ => hstep i v
  simp only [sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,← Finset.sum_mul,h.mass,one_mul,hsum]
    at hh
  unfold moment
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => ι)),Fintype.sum_prod_type]
  simpa only [wordsOf,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ] using hh

theorem moment_k (h : Constraints p z κ e) {u d : ℝ} (hu : 0 < u) (hd : 0 ≤ d)
    (_he : 0 < e) (_hs : 0 < s κ e)
    (h0 : ∑ i, z i*frac u (p i) ≤ frac u 1+d) (k : ℕ) :
    moment p z u k ≤ frac u 1 + geom ((1+e)/s κ e) k * d := by
  induction k with
  | zero => simp [moment,wordsOf,geom]
  | succ k ih =>
    have hz : 0 ≤ ∑ i, z i := sum_nonneg fun i _ => h.nn _
    have h1 := mul_le_mul_of_nonneg_right h0 (pow_nonneg hz k)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz h.unshift k) hd
    have h3 := moment_step h hu k
    unfold geom at ih ⊢
    rw [sum_range_succ]
    nlinarith

theorem Constraints.head (h : Constraints p z κ e) (he : 0 < e) (hs : 0 < s κ e) :
    ∃ i, s κ e ≤ p i := by
  by_contra! hneg
  obtain ⟨a,ha⟩ : ∃ i, 0 < z i*p i := by
    by_contra! hh
    linarith [sum_nonpos (s := univ) fun i _ => hh i,h.mass]
  have hd : ∑ i, (z i*p i)/((1+e)*s κ e) <
      ∑ i, z i*frac (e*s κ e) (p i) := by
    apply sum_lt_sum
    · intro i _
      have h0 := h.pos i
      rw [frac,← mul_div_assoc]
      exact div_le_div_of_nonneg_left (mul_nonneg (h.nn i) h0) (by positivity)
        (by linarith [hneg i])
    · have h0 := h.pos a
      refine ⟨a,mem_univ _,?_⟩
      rw [frac,← mul_div_assoc]
      exact div_lt_div_of_pos_left ha (by positivity) (by linarith [hneg a])
  rw [← sum_div,h.mass] at hd
  exact hd.not_ge h.shift

variable [DecidableEq ι] {a : ι}

theorem outside_bound (h : Constraints p z κ e) {i : ι} (hi : i ≠ a) :
    p i ≤ 1-p a := by
  have he := sum_erase_add (univ : Finset ι) p (mem_univ a)
  rw [h.law] at he
  have hi' : i ∈ (univ : Finset ι).erase a := by simp [hi]
  linarith [single_le_sum (fun j _ => h.pos j) hi']

theorem tail_weight (h : Constraints p z κ e) (he : 0 < e) (hk : 0 < κ)
    (hs : 0 < s κ e) (ha : s κ e ≤ p a) :
    1-z a*p a ≤ κ*(κ+1)*e^2/(s κ e)^2 := by
  let T := (univ : Finset ι).erase a
  have h1 : ∑ i ∈ T, z i*p i = 1-z a*p a := by
    have hh := sum_erase_add univ (fun i => z i*p i) (mem_univ a)
    rw [h.mass] at hh
    exact eq_sub_of_add_eq hh
  have h2 : ∑ i ∈ T, z i*(1-p i) ≤ (∑ i, z i)-1 := by
    have h3 := sum_erase_add univ (fun i => z i*(1-p i)) (mem_univ a)
    have h4 : ∑ i, z i*(1-p i) = (∑ i, z i)-1 := by
      simp_rw [mul_sub,mul_one]
      rw [sum_sub_distrib,h.mass]
    rw [h4] at h3
    exact (le_add_of_nonneg_right (mul_nonneg (h.nn a) (sub_nonneg.mpr (h.cap a)))).trans_eq h3
  have h3 : ∑ i ∈ T, z i*p i ≤ κ*e/s κ e * ∑ i ∈ T, z i*(1-p i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hp := outside_bound h (mem_erase.mp hi).1
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (h.nn i)
    rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    unfold s at ha ⊢
    linarith
  rw [h1] at h3
  refine h3.trans ((mul_le_mul_of_nonneg_left
    (h2.trans (sub_le_sub_right h.unshift 1)) (by positivity)).trans_eq ?_)
  have hu : 1+e-s κ e=(κ+1)*e := by unfold s;ring
  rw [div_sub_one hs.ne',hu]
  ring

def slack (κ e : ℝ) := (κ+1)^2*e/s κ e + κ*(κ+1)*e/(s κ e)^3

theorem lower_head (h : Constraints p z κ e) (he : 0 < e) (hk : 0 < κ)
    (hs : 0 < s κ e) (ha : s κ e ≤ p a) {u : ℝ} (hu : 0 ≤ u) :
    1+(1-p a-u)-κ*(κ+1)*e^2/(s κ e)^3 ≤ z a*frac u (p a) := by
  have hp := hs.trans_le ha
  have h1 : 1+(1-p a-u) ≤ 1/(p a+u) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1-p a-u)]
  have h2 := div_le_div₀ (by positivity : 0 ≤ κ*(κ+1)*e^2/(s κ e)^2) (tail_weight h he hk hs ha)
    hs (ha.trans (le_add_of_nonneg_right hu))
  rw [div_div,show s κ e^2*s κ e=s κ e^3 by ring] at h2
  rw [frac,← mul_div_assoc]
  linarith only [h1,h2,show (1-z a*p a)/(p a+u)=1/(p a+u)-z a*p a/(p a+u) by ring]

theorem expanded_bounds (he : 0 < e) (hk : 0 < κ) (hs : 0 < s κ e) :
    (1+e)/s κ e ≤ 1+(κ+1)*e+(κ+1)^2*e^2/s κ e ∧
    1/((1+e)*s κ e) ≤ 1+(κ-1)*e+(κ+1)^2*e^2/s κ e := by
  constructor
  · field_simp
    unfold s
    nlinarith [mul_pos (show 0 < κ+1 by positivity) (sq_pos_of_pos he)]
  · have h1 : 1/(1+e) ≤ 1-e+e^2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_pos he 3]
    rw [← div_div]
    refine (div_le_div_of_nonneg_right h1 hs.le).trans ?_
    field_simp
    unfold s
    nlinarith [mul_pos hk (sq_pos_of_pos he)]

omit [DecidableEq ι] in
theorem upper_head (h : Constraints p z κ e) (he : 0 < e) (hk : 0 < κ)
    (hs : 0 < s κ e) (ha : s κ e ≤ p a) (hc : 0 < c) (hu : c < 1) :
    z a*frac (c*e) (p a) ≤ 1+(1-p a-c*e)+(κ+1)^2*e^2/s κ e := by
  have hp := hs.trans_le ha
  have hz : z a*p a ≤ 1 := by
    rw [← h.mass]
    exact single_le_sum (fun i _ => mul_nonneg (h.nn i) (h.pos i)) (mem_univ _)
  rw [frac,← mul_div_assoc]
  have h1 : (1-p a-c*e)^2 ≤ (κ+1)^2*e^2 := by
    rw [← mul_pow]
    unfold s at ha
    nlinarith [sq_le_sq' (show -((κ+1)*e) ≤ 1-p a-c*e by
      nlinarith [h.cap a]) (show 1-p a-c*e ≤ (κ+1)*e by nlinarith)]
  have h2 := div_le_div₀ (by positivity) h1 hs
    (ha.trans (le_add_of_nonneg_right (mul_pos hc he).le))
  refine (div_le_div_of_nonneg_right hz (by positivity : 0 ≤ p a+c*e)).trans ?_
  rw [show 1/(p a+c*e)=1+(1-p a-c*e)+(1-p a-c*e)^2/(p a+c*e) by field_simp;ring]
  exact add_le_add_right h2 _

end Slope

open Lean in
run_cmd do
  for n in #[``Slope.moment_k, ``Slope.tail_weight, ``Slope.upper_head] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Uniform scalar majorant in arbitrary dimension for fixed additive ratio. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p z : ι → ℝ} {κ e c : ℝ}

def off (a : ι) (z : ι → ℝ) (e : ℝ) (i : ι) := if i=a then 0 else z i/e

theorem off_sum (a : ι) (z : ι → ℝ) (he : 0 < e) :
    (∑ i, off a z e i)*e = (∑ i, z i)-z a := by
  rw [sum_mul,← sum_erase_add univ z (mem_univ a),add_sub_cancel_right,
    ← sum_erase_add univ (fun i => off a z e i*e) (mem_univ a)]
  simp only [off,ite_true,zero_mul,add_zero]
  exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1,div_mul_cancel₀ _ he.ne']

theorem off_moment (a : ι) (p z : ι → ℝ) (he : 0 < e) (c : ℝ) :
    (∑ i, off a z e i * frac c (off a p e i))*e =
    (∑ i, z i*frac (c*e) (p i)) - z a*frac (c*e) (p a) := by
  rw [← off_sum a (fun i => z i*frac (c*e) (p i)) he]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : i=a
  · simp [off,hi]
  simp only [off,ite_eq_right hi,frac]
  rw [show p i/e+c=(p i+c*e)/e by field_simp,div_div_div_cancel_right₀ he.ne']
  ring

def err (κ c e : ℝ) :=
  (1+nu (κ/2) c*(1+κ))*slack κ e+(κ+1)^2*e/s κ e

def slopeCap (κ c : ℝ) := κ + κ*(1-c)/(κ+2*c)

theorem moment_one (h : Constraints p z κ e) (he : 0 < e) (hk : 0 < κ)
    (hs : 0 < s κ e) (hc : 0 < c) (hu : c < 1) :
    (∑ i, z i*frac (c*e) (p i)) ≤ frac (c*e) 1 + e*(slopeCap κ c+err κ c e) := by
  obtain ⟨a,ha⟩ := h.head he hs
  let R := (1-p a)/e
  have hr : R*e=1-p a := div_mul_cancel₀ _ he.ne'
  have hr0 : 0 ≤ R := div_nonneg (sub_nonneg.mpr (h.cap _)) he.le
  have hr1 : R ≤ κ := by unfold R;rw [div_le_iff₀ he];unfold s at ha;linarith
  have hb : ∀ i, off a p e i ≤ R := by
    intro i
    unfold off
    split
    · exact hr0
    next hi => exact div_le_div_of_nonneg_right (outside_bound h hi) he.le
  have hw : ∀ i, 0 ≤ off a z e i := by
    intro i
    unfold off
    split
    · exact le_rfl
    exact div_nonneg (h.nn _) he.le
  have hp : ∀ i, 0 ≤ off a p e i := by
    intro i
    unfold off
    split
    · exact le_rfl
    exact div_nonneg (h.pos _) he.le
  have hs0 : s κ e ≤ 1 := by unfold s;nlinarith
  have hs1 : slack κ e*e = (κ+1)^2*e^2/s κ e+κ*(κ+1)*e^2/(s κ e)^3 := by
    unfold slack;ring
  obtain ⟨hu1,hu2⟩ := expanded_bounds he hk hs
  have h1 : ∑ i, off a z e i ≤ 2*(κ/2)+1-R+slack κ e := by
    apply le_of_mul_le_mul_right _ he
    rw [off_sum a z he,add_mul,hs1]
    have h₁ := lower_head h he hk hs ha (u := 0) le_rfl
    rw [frac,add_zero,div_self (hs.trans_le ha).ne',mul_one] at h₁
    linarith [h.unshift]
  have h2 : ∑ i, off a z e i*frac 1 (off a p e i) ≤ 2*(κ/2)-R+slack κ e := by
    apply le_of_mul_le_mul_right _ he
    rw [off_moment a p z he,one_mul,add_mul,hs1]
    have h₁ := lower_head h he hk hs ha he.le
    have h₂ : ∑ i, z i*frac e (p i) ≤ 1/((1+e)*s κ e) := by
      apply le_trans _ h.shift
      apply sum_le_sum
      intro i _
      have hi := h.pos i
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hi (by positivity)
        (by nlinarith)) (h.nn i)
    linarith
  have h3 := moment_bound _ _ hw hp (by positivity : 0 < κ/2) hc hu hr0 hb h1 h2
  have h4 : 0 ≤ slack κ e := by unfold slack;positivity
  have h5 := nu_pos (by positivity : 0 < κ/2) hc hu
  rw [show 2*(κ/2)=κ by ring] at h3
  have h6 : R + ∑ i, off a z e i*frac c (off a p e i) ≤
      slopeCap κ c + (1+nu (κ/2) c*(1+κ))*slack κ e := by
    unfold slopeCap frac
    linarith [mul_nonneg h5.le (sq_nonneg (R-κ/2)),mul_nonneg (mul_nonneg h5.le h4)
      (sub_nonneg.mpr hr1)]
  have h7 := mul_le_mul_of_nonneg_right h6 he.le
  rw [add_mul,hr,off_moment a p z he c] at h7
  have h8 : 1-c*e ≤ frac (c*e) 1 := by
    rw [frac,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (c*e)]
  have h9 : (κ+1)^2*e/s κ e*e=(κ+1)^2*e^2/s κ e := by ring
  unfold err
  linarith [upper_head h he hk hs ha hc hu]

def major (κ c : ℝ) (k : ℕ) (e : ℝ) :=
  frac (c*e) 1 + geom ((1+e)/s κ e) k * (e*(slopeCap κ c+err κ c e))

theorem majorizes (h : Constraints p z κ e) (he : 0 < e) (hk : 0 < κ)
    (hs : 0 < s κ e) (hc : 0 < c) (hu : c < 1) (k : ℕ) :
    moment p z (c*e) k ≤ major κ c k e := by
  apply moment_k h (mul_pos hc he) _ he hs (moment_one h he hk hs hc hu)
  have h0 := nu_pos (by positivity : 0 < κ/2) hc hu
  have h1 := sub_pos.mpr hu
  unfold slopeCap err slack
  positivity

theorem err_limit (κ c : ℝ) : Near (err κ c) 0 := by
  have hs := (first_s κ).1
  have h0 := ((vanishes.const_mul ((κ+1)^2)).div hs one_ne_zero)
  have h1 := (vanishes.const_mul (κ*(κ+1))).div (hs.pow 3) (by norm_num)
  unfold err slack
  simpa [Near,Pi.div_def] using (((h0.add h1).const_mul (1+nu (κ/2) c*(1+κ))).add h0)

theorem major_first (κ c : ℝ) (k : ℕ) :
    First (major κ c k) 1 (k*slopeCap κ c-c) := by
  have hg : Near (fun e => geom ((1+e)/s κ e) k) k := by
    have hh := (vanishes.const_add 1).div (first_s κ).1 one_ne_zero
    have h1 : Near (fun e => geom ((1+e)/s κ e) k) (∑ j ∈ range k, ((1+0)/1 : ℝ)^j) :=
      tendsto_finsetSum _ fun i _ => hh.pow i
    simpa using h1
  have h0 := (err_limit κ c).const_add (slopeCap κ c)
  have h1 := ((First.const 1).div (threshold_first c) (by norm_num)).2
  norm_num at h1
  apply First.mk
  have hh := (hg.mul h0).add h1
  rw [add_zero,← sub_eq_add_neg] at hh
  apply hh.congr'
  filter_upwards [positive] with e he
  unfold major frac
  field_simp
  ring

theorem above_root {τ : ℝ} {k : ℕ} (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < k)
    (hc : root κ k τ < c) :
    ∀ᶠ e in Small, major κ c k e < target κ τ k e := by
  have hr := (root_properties hκ hτ hk).1
  have he := equation_lt hκ hτ hk hr.le hc
  rw [root_equation hκ hτ hk] at he
  apply first_positive (target_first κ τ k) (major_first κ c k)
  have h0 := hr.trans hc
  unfold equation at he
  unfold slopeCap
  field_simp
  linarith

end Slope

open Lean in
run_cmd do
  for n in #[``Slope.moment_one, ``Slope.majorizes, ``Slope.above_root] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! A shifted resolvent criterion including zero spectral weights and singular input states. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p w : ι → ℝ} {ψ : ι → ℂ} {u b a κ e : ℝ}

structure Weights (ψ : ι → ℂ) (w : ι → ℝ) : Prop where
  val : ∀ i, star (ψ i)*ψ i=(w i : ℂ)
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1

omit [DecidableEq ι] in
theorem Weights.state (h : Weights ψ w) : State (ket ψ) := by
  refine ⟨ket_psd _,?_⟩
  rw [ket,trace_vecMulVec,dotProduct_comm]
  simp only [dotProduct,Pi.star_apply,h.val,← Complex.ofReal_sum,h.mass,Complex.ofReal_one]

omit [Fintype ι] in
theorem law_psd (hp : ∀ i, 0 ≤ p i) : (lawDiag p).PosSemidef :=
  PosSemidef.diagonal (fun i => by change (0 : ℂ) ≤ p i;exact_mod_cast hp i)

omit [DecidableEq ι] in
theorem Weights.resolvent_pos (h : Weights ψ w) (hp : ∀ i, 0 ≤ p i) (hu : 0 < u) :
    0 < resolvent p w u := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! hh
    linarith [sum_nonpos (s := univ) fun i _ => hh i,h.mass]
  exact sum_pos' (fun j _ => div_nonneg (h.nn j) (add_pos_of_nonneg_of_pos (hp j) hu).le)
    ⟨i,mem_univ _,div_pos hi (add_pos_of_nonneg_of_pos (hp i) hu)⟩

theorem Weights.secular (h : Weights ψ w) (hp : ∀ i, 0 ≤ p i) (hu : 0 < u) :
    Optimum (((1/resolvent p w u : ℝ) : ℂ) • ket ψ - lawDiag p) u := by
  let v : ι → ℂ := fun i => ψ i / ((p i+u : ℝ) : ℂ)
  have ht := h.resolvent_pos hp hu
  have hr : (((1/resolvent p w u : ℝ) : ℂ)) * (star ψ ⬝ᵥ v)=1 := by
    have he : star ψ ⬝ᵥ v = (resolvent p w u : ℂ) := by
      unfold dotProduct resolvent
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun i _ => by
        rw [Pi.star_apply,show v i=_ from rfl,← mul_div_assoc,h.val,Complex.ofReal_div]
    rw [he,← Complex.ofReal_mul,one_div,inv_mul_cancel₀ ht.ne',Complex.ofReal_one]
  have hv : lawDiag p *ᵥ v + (u : ℂ) • v=ψ := by
    funext i
    have hn : (p i : ℂ)+u ≠ 0 := by exact_mod_cast (add_pos_of_nonneg_of_pos (hp i) hu).ne'
    simp only [Pi.add_apply,lawDiag,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,v,
      Complex.ofReal_add,← add_mul,mul_div_cancel₀ _ hn]
  have hn : v ≠ 0 := by intro hz;simp [hz] at hr
  have ho := reverse_optimum (secular_optimum (law_psd hp) hu.le hn hr hv)
  rwa [neg_sub,add_sub_cancel_left] at ho

theorem Weights.criterion (h : Weights ψ w) (hp : ∀ i, 0 ≤ p i)
    (hu : 0 < u) (ha : 0 < a) :
    (∀ T : Op ι, Effect T →
      b*(T*ket ψ).trace.re-a*(T*lawDiag p).trace.re ≤ a*u) ↔
      b*resolvent p w u ≤ a := by
  have ht := h.resolvent_pos hp hu
  have ho := h.secular hp hu
  constructor
  · intro hh
    by_contra! he
    obtain ⟨T,hT,heq⟩ := ho.2
    simp only [mul_sub,mul_smul_comm,trace_sub,trace_smul,smul_eq_mul,
      Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at heq
    field_simp at heq
    have h0 : 0 < b := pos_of_mul_pos_left (ha.trans he) ht.le
    have h1 := positivePairing hT.1 (law_psd hp)
    nlinarith [mul_pos (sub_pos.mpr he) (add_pos_of_pos_of_nonneg hu h1),
      congrArg (b*·) heq,hh _ hT]
  intro hh T hT
  have h1 := ho.1 T hT
  simp only [mul_sub,mul_smul_comm,trace_sub,trace_smul,smul_eq_mul,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h1
  have h2 : b ≤ a*(1/resolvent p w u) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ ht];exact hh
  linarith [mul_le_mul_of_nonneg_right h2 (positivePairing hT.1 (ket_psd ψ)),
    mul_le_mul_of_nonneg_left h1 ha.le]

def flaggedPure (p : ι → ℝ) (ψ : ι → ℂ) (s : ℝ) : Experiment (ι ⊕ Unit) :=
  ⟨joinOp (lawDiag p) 0,joinOp ((s : ℂ) • ket ψ) (((1-s : ℝ) : ℂ) • 1)⟩

theorem local_effects (h : Admissible (flaggedPure p ψ (s κ e)) (1+e) (κ*e))
    (T : Op ι) (hT : Effect T) :
    s κ e*(T*ket ψ).trace.re-(1+e)*(T*lawDiag p).trace.re ≤ 0 ∧
    ((1+e)*s κ e)*(T*ket ψ).trace.re-(T*lawDiag p).trace.re ≤ e*s κ e := by
  let A := flaggedPure p ψ (s κ e)
  let U := joinOp T (1 : Op Unit)
  have hu : Effect U := join_effect hT ⟨.one,by rw [sub_self];exact .zero⟩
  have hr : (U*diff A.swap (1+e)).trace.re ≤ κ*e := h.2.2 _ hu
  have hf : ((1-U)*diff A (1+e)).trace.re ≤ κ*e := h.2.1 _ (complement hu)
  have h1 : (U*A.r).trace.re=(T*lawDiag p).trace.re := by
    rw [show A.r=joinOp (lawDiag p) 0 from rfl,trace_join]
    change ((T*lawDiag p).trace+((1 : Op Unit)*0).trace).re=_
    simp
  have h2 : (U*A.s).trace.re=s κ e*(T*ket ψ).trace.re+(1-s κ e) := by
    rw [show A.s=joinOp ((s κ e : ℂ) • ket ψ) (((1-s κ e : ℝ) : ℂ) • 1) from rfl,trace_join]
    change ((T*((s κ e : ℂ) • ket ψ)).trace+((1 : Op Unit)*(((1-s κ e : ℝ) : ℂ) • 1)).trace).re=_
    simp [trace_smul]
  rw [diff_value] at hr
  rw [diff_value,sub_mul,sub_mul,one_mul,one_mul,trace_sub,trace_sub,h.1.1.2,h.1.2.2] at hf
  change (U*A.s).trace.re-(1+e)*(U*A.r).trace.re ≤ κ*e at hr
  simp only [Complex.sub_re,Complex.one_re,h1,h2] at hf hr
  unfold s at hf hr ⊢
  constructor <;> linarith

theorem local_moments (h : Admissible (flaggedPure p ψ (s κ e)) (1+e) (κ*e))
    (hw : Weights ψ w) (hp : ∀ i, 0 ≤ p i) (he : 0 < e) (hs : 0 < s κ e) :
    (∀ u > 0, resolvent p w u ≤ (1+e)/s κ e) ∧
    resolvent p w (e*s κ e) ≤ 1/((1+e)*s κ e) := by
  have hg : 0 < 1+e := by positivity
  constructor
  · intro u hu
    rw [le_div_iff₀ hs,mul_comm,← hw.criterion hp hu hg]
    exact fun T hT => (local_effects h T hT).1.trans (mul_pos hg hu).le
  rw [le_div_iff₀ (mul_pos hg hs),mul_comm,← hw.criterion hp (mul_pos he hs) zero_lt_one]
  intro T hT
  rw [one_mul,one_mul]
  exact (local_effects h T hT).2

theorem constraints (h : Admissible (flaggedPure p ψ (s κ e)) (1+e) (κ*e))
    (hw : Weights ψ w) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i=1)
    (he : 0 < e) (hs : 0 < s κ e) :
    ∃ z, Constraints p z κ e ∧ ∀ i, z i*p i=w i := by
  obtain ⟨h1,h2⟩ := local_moments h hw hp he hs
  have hg : 0 < 1+e := by positivity
  have hz (i : ι) (hi : p i=0) : w i=0 := by
    by_contra hn
    have hi' := lt_of_le_of_ne (hw.nn i) (Ne.symm hn)
    let u := w i*s κ e/(2*(1+e))
    have hu : 0 < u := by unfold u;positivity
    have hh : w i/(p i+u) ≤ resolvent p w u := single_le_sum
      (fun j _ => div_nonneg (hw.nn j) (add_pos_of_nonneg_of_pos (hp j) hu).le) (mem_univ i)
    rw [hi,zero_add,show w i/u = 2*(1+e)/s κ e by unfold u;field_simp] at hh
    have h3 := (div_le_div_iff_of_pos_right hs).mp (hh.trans (h1 u hu))
    linarith
  let z := fun i => w i/p i
  have hm : ∀ i, z i*p i=w i := by
    intro i
    rcases (hp i).eq_or_lt with hi|hi
    · simp [z,hz i hi.symm]
    exact div_mul_cancel₀ _ hi.ne'
  have h0 : Near (resolvent p w) (∑ i, z i) := by
    apply tendsto_finsetSum
    intro i _
    rcases (hp i).eq_or_lt with hi|hi
    · simp [z,hz i hi.symm]
    simpa [z,Pi.div_def] using (tendsto_const_nhds (x := w i)).div
      (vanishes.const_add (p i)) (by linarith)
  refine ⟨z,⟨hp,fun i => div_nonneg (hw.nn i) (hp i),ht,?_,?_,?_⟩,hm⟩
  · simp_rw [hm];exact hw.mass
  · exact le_of_tendsto h0 (positive.mono h1)
  · simp_rw [frac,← mul_div_assoc,hm]
    exact h2
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.Weights.criterion, ``Slope.local_moments, ``Slope.constraints] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
