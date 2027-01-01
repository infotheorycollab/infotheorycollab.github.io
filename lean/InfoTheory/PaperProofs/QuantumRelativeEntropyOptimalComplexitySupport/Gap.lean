module
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Lobatto
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
/-! The log gap at a = 32 k² used in Theorem 6(b).
Take 16 times the endpoint derivative measure compressed by 16,
minus the original measure. All moments through order k vanish.
Pairing alternating terms gives a gap from the first two nodes.
This finite construction avoids the semi-infinite linear program. -/
@[expose] public section
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Lobatto

lemma ratio_mono {x y a : ℝ} (hx : 0 < x) (h : x ≤ y) (ha : 0 ≤ a) :
    log (1+a*y)/y ≤ log (1+a*x)/x := by
  have hy := hx.trans_le h
  have hh := sub_nonneg.mpr h
  have h₁ := log_le_sub_one_of_pos (show 0 < (1+a*y)/(1+a*x) by positivity)
  have h₂ := log_le_sub_one_of_pos (show 0 < (1+a*x)⁻¹ by positivity)
  rw [log_div (by positivity) (by positivity)] at h₁
  rw [log_inv] at h₂
  field_simp at h₁ h₂ ⊢
  apply le_of_mul_le_mul_left _ (show 0 < 1 + a*x by positivity)
  linear_combination x * h₁ + (y-x)*h₂

lemma alternating_bounds {n : ℕ} (f : ℕ → ℝ)
    (hp : ∀ i < n, 0 ≤ f i) (hm : ∀ i j, i < j → j < n → f j ≤ f i) :
    (∑ i ∈ range n, (-1:ℝ)^i * f i) ∈ Set.Icc 0 (f 0) ∨ n = 0 := by
  induction n generalizing f with
  | zero => exact .inr rfl
  | succ n ih =>
    left
    rw [sum_range_succ']
    simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,pow_zero,one_mul]
    have h₀ := hp 0 (by omega)
    by_cases h : n = 0
    · subst n
      simpa using h₀
    rcases ih (fun i => f (i+1)) (fun i hi => hp _ (by omega))
      (fun i j hij hj => hm _ _ (by omega) (by omega)) with ⟨h₁,h₂⟩|h
    · have h₃ := hm 0 1 (by omega) (by omega)
      constructor <;> linarith
    · subst n
      simpa using h₀

def loc (n i : ℕ) := 1 + node n (n-1-i)
def term (n : ℕ) (a : ℝ) (i : ℕ) :=
  |weight n (n-1-i)| * log (1+a*(n:ℝ)^2*loc n i)
def logResponse (n : ℕ) (a : ℝ) :=
  ∑ j ∈ range (n+1), weight n j * log (1+a*(n:ℝ)^2*(1+node n j))

lemma loc_pos {n i : ℕ} (hi : i < n) : 0 < loc n i := by
  have h := node_lt (show 0 < n by omega) (show n-1-i < n by omega) le_rfl
  rw [node_end (by omega)] at h
  unfold loc
  linarith

lemma term_pos {n i : ℕ} (hi : i < n) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ term n a i :=
  mul_nonneg (abs_nonneg _) (log_nonneg (le_add_of_nonneg_right (by have := loc_pos hi; positivity)))

lemma term_eq {n i : ℕ} (hi : i < n) (a : ℝ) :
    term n a i = (if n-1-i=0 then 1 else 2) * (log (1+a*(n:ℝ)^2*loc n i) / loc n i) := by
  have h := coefficient_abs (show 0 < n by omega) (show n-1-i<n by omega)
  change |weight n (n-1-i)| * ((if n-1-i=0 then 2 else 1)*loc n i) = 2 at h
  unfold term
  have := loc_pos hi
  field_simp
  by_cases hb : n-1-i=0 <;> simp only [hb,↓reduceIte] at h ⊢
  · linear_combination (log (1+a*(n:ℝ)^2*loc n i)) / 2 * h
  · linear_combination (log (1+a*(n:ℝ)^2*loc n i)) * h

lemma term_mono {n i j : ℕ} (hij : i < j) (hj : j < n) {a : ℝ} (ha : 0 ≤ a) :
    term n a j ≤ term n a i := by
  have hi := hij.trans hj
  rw [term_eq hj,term_eq hi,ite_eq_right (show n-1-i ≠ 0 by omega)]
  have hl : loc n i ≤ loc n j := add_le_add_right
    (node_lt (show 0 < n by omega) (show n-1-j < n-1-i by omega) (by omega)).le _
  exact mul_le_mul (by split <;> norm_num) (ratio_mono (loc_pos hi) hl (by positivity))
    (div_nonneg (log_nonneg (le_add_of_nonneg_right (by have := loc_pos hj; positivity))) (loc_pos hj).le)
    (by norm_num)

lemma logResponse_eq {n : ℕ} (hn : 0 < n) (a : ℝ) :
    logResponse n a = ∑ i ∈ range n, (-1:ℝ)^i * term n a i := by
  unfold logResponse
  rw [sum_range_succ,node_end hn, ← sum_range_reflect (fun j =>
    weight n j * log (1+a*(n:ℝ)^2*(1+node n j))) n]
  norm_num
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  have hj : n-1-i < n := by omega
  have he := coefficient hn hj
  have ha := coefficient_abs hn hj
  have hp : 0 < (if n-1-i=0 then (2:ℝ) else 1)*(1+node n (n-1-i)) :=
    mul_pos (by split <;> norm_num) (loc_pos hi)
  have hw := mul_right_cancel₀ hp.ne' (he.trans ha.symm)
  have hs : (-1:ℝ)^i * (-1:ℝ)^(n-1-i) * (-(-1:ℝ)^n) = 1 := by
    rw [← pow_add,show i+(n-1-i)=n-1 by omega]
    have he : (-1:ℝ)^n = (-1:ℝ)^(n-1)*(-1) := by rw [← pow_succ,Nat.sub_add_cancel hn]
    rw [he]
    linear_combination pm_sq (n-1)
  unfold term loc
  rw [← hw]
  linear_combination -weight n (n-1-i) * log (1+a*(n:ℝ)^2*(1+node n (n-1-i))) * hs

lemma loc_cos {n i : ℕ} (hi : i < n) :
    loc n i = 1 - cos (((i:ℝ)+1)*π/n) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold loc node
  rw [Nat.cast_sub (show i ≤ n-1 by omega),Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,
    show ((n:ℝ)-1-i)*π/n = π-((i:ℝ)+1)*π/n by field_simp;ring,cos_pi_sub,sub_eq_add_neg]

lemma loc_bounds {n : ℕ} (hn : 0 < n) :
    2 ≤ (n:ℝ)^2 * loc n 0 ∧ (n:ℝ)^2 * loc n 0 ≤ 5 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [loc_cos hn,Nat.cast_zero,zero_add,one_mul]
  have hp : |π/(n:ℝ)| ≤ π := by
    rw [abs_of_pos (by positivity)]
    exact div_le_self pi_pos.le hn'
  have hb := cos_le_one_sub_mul_cos_sq hp
  have hu := one_sub_sq_div_two_le_cos (x:=π/(n:ℝ))
  have h₀ : 0 < (n:ℝ) := by positivity
  have hπ := pi_pos
  field_simp at hb hu
  constructor
  · linarith only [hb]
  · nlinarith only [hu,pi_lt_d2,pi_pos]

lemma loc_double {n : ℕ} (hn : 1 < n) : 2 * loc n 0 ≤ loc n 1 := by
  rw [loc_cos (show 0 < n by omega),loc_cos hn,Nat.cast_zero,Nat.cast_one,zero_add,one_mul,
    show ((1:ℝ)+1)*π/n=2*(π/n) by ring,cos_two_mul]
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : π/n ≤ π/2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hn'
  have hp := cos_nonneg_of_mem_Icc (show π/n ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos,show 0 ≤ π/n by positivity],h⟩)
  nlinarith [cos_le_one (π/n)]

lemma log_pair {z : ℝ} (hz : 2 ≤ z) :
    1/2 ≤ log (1+2*z) - log (1+4*z)/2 := by
  have hz' : 0 < z := by linarith
  have h : exp 1 ≤ (1+2*z)^2/(1+4*z) := by
    apply exp_one_lt_d9.le.trans
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have he := log_le_log (exp_pos _) h
  rw [log_exp,log_div (by positivity) (by positivity),log_pow] at he
  push_cast at he
  linarith

lemma log_top {z : ℝ} (hz : z ≤ 5) (hp : 0 < z) : log (1+32*z) ≤ 21/4 := by
  have h := log_le_sub_one_of_pos (show 0 < (1+32*z)/2^7 by positivity)
  rw [log_div (by positivity) (by norm_num),log_pow] at h
  push_cast at h
  linarith only [hz,h,log_two_lt_d9]

lemma first_two {n : ℕ} (hn : 1 < n) :
    |weight n (n-1)|/2 ≤ term n 2 0 - term n 2 1 := by
  have hp := loc_pos (show 0 < n by omega)
  have hw : |weight n (n-1)| * loc n 0 = 2 := by
    simpa [loc,ite_eq_right (show n-1 ≠ 0 by omega)] using coefficient_abs (show 0 < n by omega)
      (show n-1<n by omega)
  have h₁ : term n 2 1 ≤ |weight n (n-1)| * log (1+4*((n:ℝ)^2*loc n 0))/2 := by
    rw [term_eq hn]
    have h := ratio_mono (show 0 < 2 * loc n 0 by positivity) (loc_double hn)
      (show 0 ≤ 2 * (n:ℝ)^2 by positivity)
    apply (mul_le_mul (show (if n-1-1=0 then (1:ℝ) else 2) ≤ 2 by split <;> norm_num) h
      (div_nonneg (log_nonneg (le_add_of_nonneg_right (by have := loc_pos hn;positivity))) (loc_pos hn).le)
      (by norm_num)).trans_eq
    rw [show 2 * (n:ℝ)^2 * (2 * loc n 0) = 4*((n:ℝ)^2*loc n 0) by ring]
    field_simp
    linear_combination -log (1+4*(n:ℝ)^2*loc n 0)*hw
  have h₂ := mul_le_mul_of_nonneg_left (log_pair (loc_bounds (show 0 < n by omega)).1)
    (abs_nonneg (weight n (n-1)))
  simp only [term,Nat.sub_zero,mul_assoc]
  unfold term at h₁
  simp only [mul_assoc] at h₁ h₂
  linarith only [h₁,h₂]

lemma lower_response {n : ℕ} (hn : 0 < n) :
    |weight n (n-1)|/2 ≤ logResponse n 2 := by
  rw [logResponse_eq hn]
  by_cases hu : n = 1
  · subst n
    have h : 1/2 ≤ log (1+2*((1:ℝ)^2 * loc 1 0)) := by
      have hl := (loc_bounds (n:=1) (by decide)).1
      push_cast at hl
      exact (log_pair hl).trans (sub_le_self _ (div_nonneg (log_nonneg (by linarith)) (by norm_num)))
    simpa [term,mul_assoc,div_eq_mul_inv] using mul_le_mul_of_nonneg_left h (abs_nonneg (weight 1 0))
  have hn' : 1 < n := by omega
  have htail := (alternating_bounds (n:=n-1) (fun i => term n 2 (i+1))
    (fun i hi => term_pos (by omega) (by norm_num))
    (fun i j hij hj => term_mono (by omega) (by omega) (by norm_num))).resolve_right (by omega)
  have he := sum_range_succ' (fun i => (-1:ℝ)^i * term n 2 i) (n-1)
  rw [Nat.sub_add_cancel hn] at he
  simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,pow_zero,one_mul] at he
  linarith only [htail.2,first_two hn',he]

lemma first_abs {n : ℕ} (hn : 0 < n) : 2 * (n:ℝ)^2 / 5 ≤ |weight n (n-1)| := by
  have he := coefficient_abs hn (show n-1<n by omega)
  by_cases h : n=1
  · subst n
    norm_num [node] at he ⊢
    linarith
  rw [ite_eq_right (show n-1 ≠ 0 by omega),one_mul] at he
  have hu := (loc_bounds hn).2
  simp only [loc,Nat.sub_zero] at hu
  linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg (weight n (n-1))),
    congrArg (fun x => (n:ℝ)^2*x) he]

lemma rescaled_gap {n : ℕ} (hn : 0 < n) :
    17 * (n:ℝ)^2 * (1/(6*exp 1)) ≤ 16 * logResponse n 2 - logResponse n 32 := by
  have hu := (alternating_bounds (n:=n) (term n 32)
    (fun i hi => term_pos hi (by norm_num))
    (fun i j hij hj => term_mono hij hj (by norm_num))).resolve_right hn.ne'
  rw [← logResponse_eq hn] at hu
  obtain ⟨hz,hz'⟩ := loc_bounds hn
  have h := mul_le_mul_of_nonneg_left (log_top hz' (by linarith)) (abs_nonneg (weight n (n-1)))
  have he : 17 * (1/(6*exp 1)) ≤ 11/10 := by
    field_simp
    linarith [exp_one_gt_d9]
  have ht := hu.2
  simp only [term,Nat.sub_zero,mul_assoc] at ht h
  linarith only [ht,h,lower_response hn,first_abs hn,mul_le_mul_of_nonneg_left he (sq_nonneg (n:ℝ))]

/-- Positive finite sums of atoms in the interval [0,2]. The mass of
a functional is obtained by testing on the constant one. -/
inductive Atoms : ((ℝ → ℝ) → ℝ) → Prop where
  | point (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 2) : Atoms (fun f => f x)
  | add {μ ν} : Atoms μ → Atoms ν → Atoms (fun f => μ f + ν f)
  | scale {μ} (c : ℝ) : 0 ≤ c → Atoms μ → Atoms (fun f => c * μ f)

lemma Atoms.bounds {μ} (h : Atoms μ) : μ id ∈ Set.Icc 0 (2*μ (fun _ => 1)) := by
  induction h with
  | point x hx => simpa using hx
  | add _ _ ih₁ ih₂ =>
    exact ⟨add_nonneg ih₁.1 ih₂.1, by rw [mul_add]; exact add_le_add ih₁.2 ih₂.2⟩
  | scale c hc _ ih => exact ⟨mul_nonneg hc ih.1,by
      rw [mul_left_comm];exact mul_le_mul_of_nonneg_left ih.2 hc⟩

def signed (n : ℕ) (f : ℝ → ℝ) :=
  ∑ j ∈ range (n+1), weight n j * f (1+node n j)
def part (n : ℕ) (b c : ℝ) (f : ℝ → ℝ) :=
  ∑ j ∈ range (n+1), (|weight n j| + b * weight n j) * f (c*(1+node n j))
def raw (n : ℕ) (b : ℝ) (f : ℝ → ℝ) :=
  16 * part n b (1/16) f + part n (-b) 1 f

lemma part_atoms (n : ℕ) {b c : ℝ} (hb : |b| ≤ 1) (hc : c ∈ Set.Icc (0:ℝ) 1) :
    Atoms (part n b c) := by
  unfold part
  generalize n+1 = k
  induction k with
  | zero =>
    simpa using Atoms.scale 0 le_rfl (Atoms.point 0 (by constructor <;> norm_num))
  | succ k ih =>
    have hw : 0 ≤ |weight n k| + b * weight n k := by
      have h := neg_le_abs (b * weight n k)
      rw [abs_mul] at h
      linarith only [h,mul_le_mul_of_nonneg_right hb (abs_nonneg (weight n k))]
    have hx : c*(1+node n k) ∈ Set.Icc (0:ℝ) 2 := by
      unfold node
      constructor
      · exact mul_nonneg hc.1 (by linarith [neg_one_le_cos (k*π/n)])
      · exact (mul_le_mul_of_nonneg_right hc.2 (by linarith [neg_one_le_cos (k*π/n)])).trans
          (by linarith [cos_le_one (k*π/n)])
    simp only [sum_range_succ]
    exact ih.add (Atoms.scale _ hw (Atoms.point _ hx))

lemma raw_atoms (n : ℕ) {b : ℝ} (hb : |b| ≤ 1) : Atoms (raw n b) :=
  (Atoms.scale 16 (by norm_num) (part_atoms n hb (by constructor <;> norm_num))).add
    (part_atoms n (by rwa [abs_neg]) (by constructor <;> norm_num))

lemma raw_mass {n : ℕ} (hn : 0 < n) (b : ℝ) :
    raw n b (fun _ => 1) = 17*(n:ℝ)^2 := by
  simp only [raw,part,mul_one,sum_add_distrib,← mul_sum,moment_zero hn,weight_sum hn]
  ring

lemma raw_diff (n : ℕ) (f : ℝ → ℝ) :
    raw n 1 f - raw n (-1) f = 2 * (16 * signed n (fun x => f (x/16)) - signed n f) := by
  unfold raw signed part
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [show (1:ℝ)/16*(1+node n j)=(1+node n j)/16 by ring,one_mul]
  ring

open Polynomial
lemma gap_moments {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : i ≤ n) :
    raw n 1 (fun x => x^i) = raw n (-1) (fun x => x^i) := by
  rw [← sub_eq_zero,raw_diff]
  cases i with
  | zero => simp [signed,moment_zero hn]
  | succ i =>
    cases i with
    | zero =>
      simp only [Nat.zero_add,pow_one,signed,← mul_div_assoc,← sum_div]
      ring
    | succ i =>
      have hdeg : ((1+X:ℝ[X])^(i+2)).natDegree ≤ n := by
        apply natDegree_pow_le.trans
        have hx : (1+X:ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
        exact (Nat.mul_le_mul_left _ hx).trans (by simpa using (show i+2 ≤ n by omega))
      have h := exactness hn _ hdeg
      rw [derivative_pow_succ,eval_mul,eval_mul,eval_pow,eval_add,eval_X,eval_one,
        add_neg_cancel,zero_pow (by omega),mul_zero,zero_mul] at h
      simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X] at h
      simp only [signed,div_pow,← mul_div_assoc,← sum_div,← h]
      ring

def gapLaw (n : ℕ) (b : ℝ) (f : ℝ → ℝ) :=
  (34*(n:ℝ)^2)⁻¹ * (raw n b f + 17*(n:ℝ)^2 * f (2 - raw n 1 id / (17*(n:ℝ)^2)))

lemma gap_probability {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : |b| = 1) :
    Atoms (gapLaw n b) ∧ gapLaw n b (fun _ => 1) = 1 ∧ gapLaw n b id = 1 := by
  have hp : 0 < 17*(n:ℝ)^2 := by positivity
  have hx := (raw_atoms n (b:=1) (by norm_num)).bounds
  rw [raw_mass hn] at hx
  have h : 2 - raw n 1 id / (17*(n:ℝ)^2) ∈ Set.Icc (0:ℝ) 2 := by
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr hx.2),sub_le_self _ (div_nonneg hx.1 hp.le)⟩
  refine ⟨Atoms.scale _ (by positivity)
    ((raw_atoms n hb.le).add (Atoms.scale _ hp.le (Atoms.point _ h))),?_,?_⟩
  · unfold gapLaw
    rw [raw_mass hn]
    field_simp
    ring
  · have he : raw n b id = raw n 1 id := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with h|h
      · rw [h]
      · rw [h]
        have hy := (gap_moments hn 1 hn).symm
        simp only [pow_one] at hy
        exact hy
    unfold gapLaw
    rw [he,id_eq]
    field_simp
    ring

/-- The finite moment-matching pair needed for the large-rank
hybrid at a = 32 n². All tests here are ordinary finite expectations. -/
theorem finite_log_gap {n : ℕ} (hn : 0 < n) :
    ∃ μ ν, Atoms μ ∧ Atoms ν ∧ μ (fun _ => 1) = 1 ∧ ν (fun _ => 1) = 1 ∧
      μ id = 1 ∧ ν id = 1 ∧ (∀ i : ℕ, i ≤ n → μ (fun x => x^i) = ν (fun x => x^i)) ∧
      1/(6*exp 1) ≤ μ (fun x => log (1+32*(n:ℝ)^2*x)) - ν (fun x => log (1+32*(n:ℝ)^2*x)) := by
  obtain ⟨ha,h₀,h₁⟩ := gap_probability hn (b:=1) (by norm_num)
  obtain ⟨hb,h₂,h₃⟩ := gap_probability hn (b:=-1) (by norm_num)
  refine ⟨_,_,ha,hb,h₀,h₂,h₁,h₃,fun i hi => ?_,?_⟩
  · unfold gapLaw
    rw [gap_moments hn i hi]
  · unfold gapLaw
    rw [← mul_sub,add_sub_add_right_eq_sub,raw_diff]
    simp only [show (fun x : ℝ => log (1+32*(n:ℝ)^2*(x/16))) =
      (fun x : ℝ => log (1+2*(n:ℝ)^2*x)) by funext x;congr 1;ring]
    rw [le_inv_mul_iff₀ (by positivity)]
    change _ ≤ 2*(16*logResponse n 2 - logResponse n 32)
    linarith only [rescaled_gap hn]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Lobatto
end
