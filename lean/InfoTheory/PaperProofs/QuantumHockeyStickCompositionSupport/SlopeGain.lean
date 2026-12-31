module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.SlopeFirst
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Spin

@[expose] public section
/-! Expansion of the exact secular moment for a fixed slope parameter. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {p q w z : ℝ → ℝ} {r h c : ℝ}

theorem quadratic (hz : Near (fun e => z e/e^2) h) : First z 0 0 := by
  apply First.mk
  have hh := hz.mul vanishes
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [positive] with e he
  field_simp; ring

theorem tail_term (hp : Near p 1) (hq : Near (fun e => q e/e) r) (hw : Near w 1)
    (hz : Near (fun e => z e/e^2) h) (hc : 0 < c) (i j : ℕ) :
    Near (fun e => (w e ^ i * z e ^ (j+2) / (p e ^ i * q e ^ (j+2) + c*e))/e) 0 := by
  have hq' := First.mk (f := q) (a := 0) (b := r) (by simpa using hq)
  have hz' := quadratic hz
  have h0 := (((hp.pow i).mul (hq'.1.pow (j+1))).mul hq).add_const c
  simp only [zero_pow (Nat.succ_ne_zero j),mul_zero,zero_mul,zero_add] at h0
  have hh := ((((hw.pow i).mul (hz'.1.pow j)).mul (hz.pow 2)).mul (vanishes.pow 2)).div h0 hc.ne'
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards [positive] with e he
  dsimp
  rw [pow_succ (q e) (j+1),pow_add (z e) j 2]
  field_simp

theorem one_small (hp : Near p 1) (hq : Near (fun e => q e/e) r) (hw : Near w 1)
    (hz : Near (fun e => z e/e^2) h) (hc : 0 < c) (hr : 0 < r) (k : ℕ) :
    Near (fun e => (w e ^ k * z e / (p e ^ k * q e + c*e))/e) (h/(r+c)) := by
  have h0 := ((hp.pow k).mul hq).add_const c
  rw [one_pow,one_mul] at h0
  have hh := ((hw.pow k).mul hz).div h0 (by positivity)
  rw [one_pow,one_mul] at hh
  apply hh.congr'
  filter_upwards [positive] with e he
  dsimp
  field_simp

theorem binomial_first (hp : First p 1 (-r)) (hq : Near (fun e => q e/e) r)
    (hw : First w 1 0) (hz : Near (fun e => z e/e^2) h) (hc : 0 < c) (hr : 0 < r)
    (k : ℕ) :
    First (fun e => binomialS (k+2) (p e) (q e) (w e) (z e) (c*e)) 1
      (((k : ℝ)+2)*r-c+((k : ℝ)+2)*(h/(r+c))) := by
  have h0 := (hw.pow (k+2)).div ((hp.pow (k+2)).add ((First.const c).mul First.id))
    (by simp)
  have hmain : First (fun e => w e^(k+2)/(p e^(k+2)+c*e)) 1 (((k : ℝ)+2)*r-c) := by
    convert h0 using 1 <;> simp; ring
  have hsingle := (one_small hp.1 hq hw.1 hz hc hr (k+1)).const_mul ((k : ℝ)+2)
  have ht : Near (fun e => ∑ i ∈ range (k+1), ((k+2).choose i : ℝ) *
      ((w e^i*z e^(k+2-i)/(p e^i*q e^(k+2-i)+c*e))/e)) 0 := by
    have hh : Near (fun e => ∑ i ∈ range (k+1), ((k+2).choose i : ℝ) *
        ((w e^i*z e^(k+2-i)/(p e^i*q e^(k+2-i)+c*e))/e))
        (∑ i ∈ range (k+1), ((k+2).choose i : ℝ) * 0) := by
      apply tendsto_finsetSum
      intro i hi
      rw [show k+2-i = (k-i)+2 by have := mem_range.mp hi;omega]
      exact (tail_term hp.1 hq hw.1 hz hc i (k-i)).const_mul _
    simpa using hh
  apply First.mk
  have hh := (hmain.2.add hsingle).add ht
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards with e
  conv_rhs => rw [binomialS,sum_range_succ,sum_range_succ,Nat.choose_self,show (k+2).choose (k+1) = k+2 from Nat.choose_succ_self_right (k+1)]
  simp only [Nat.cast_one,Nat.cast_add,Nat.sub_self,show k+2-(k+1)=1 by omega,
    pow_zero,one_mul,mul_one,pow_one,sub_div,add_div,sum_div,mul_div_assoc]
  ring
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.binomial_first] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Limits of the canonical qutrit parameters at fixed additive-to-multiplicative ratio. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope

def s (κ e : ℝ) := 1-κ*e
def p (κ e : ℝ) := (1+Real.sqrt (1-4*((1-s κ e)*s κ e/(1+e+1))))/2
def q (κ e : ℝ) := 1-p κ e
def a (κ e : ℝ) := (1+e)*(1-s κ e)/(1+e+1)
def w (κ e : ℝ) := (p κ e-a κ e)/(p κ e-q κ e)
def z (κ e : ℝ) := (a κ e-q κ e)/(p κ e-q κ e)

variable {κ c τ : ℝ}

theorem canonical (hk : 0 < κ) :
    ∀ᶠ e in Small, Family (1+e) (s κ e) (p κ e) (q κ e) (w κ e) (z κ e) := by
  filter_upwards [positive,vanishes.eventually (gt_mem_nhds (by positivity : 0 < 1/κ))]
    with e he hu
  have he' := (lt_div_iff₀ hk).mp hu
  exact canonical_family (by linarith : 1 < 1+e) (by unfold s;linarith : 0 < s κ e)
    (by unfold s;nlinarith)

theorem first_s (κ : ℝ) : First (s κ) 1 (-κ) := by
  simpa [s,show s κ = fun e => 1-κ*e from rfl] using
    ((First.const 1).sub ((First.const κ).mul First.id))

theorem limit_p (κ : ℝ) : Near (p κ) 1 := by
  have hg := (tendsto_const_nhds (f := Small) (x := (1 : ℝ))).add vanishes
  have h0 := (first_s κ).1
  have hm := (((h0.const_sub 1).mul h0).div (hg.add_const 1) (by norm_num))
  have hh := ((((hm.const_mul 4).const_sub 1).sqrt).const_add 1).div_const 2
  norm_num at hh
  exact hh

theorem limit_q (hk : 0 < κ) : Near (fun e => q κ e/e) (κ/2) := by
  have hg := (vanishes.const_add 1).add_const 1
  have hh := ((first_s κ).1.const_mul κ).div (hg.mul (limit_p κ)) (by norm_num)
  norm_num at hh
  apply hh.congr'
  filter_upwards [positive,canonical hk] with e he h
  have hp := h.hp
  have hq := h.hm
  change κ*s κ e/((1+e+1)*p κ e) = q κ e/e
  unfold s at hq ⊢
  field_simp at hq ⊢
  linarith

theorem first_p (hk : 0 < κ) : First (p κ) 1 (-(κ/2)) := by
  apply First.mk
  apply (limit_q hk).neg.congr'
  filter_upwards with e
  unfold q
  ring

theorem limit_z (hk : 0 < κ) :
    Near (fun e => z κ e/e^2) ((κ/2)*(1+κ/2)) := by
  have hp := limit_p κ
  have hq := limit_q hk
  have hn : Near (q κ) 0 := by simpa [show q κ = (fun e => 1-p κ e) from rfl] using hp.const_sub 1
  have hd := (first_s κ).1.mul (hp.sub hn)
  have hh := (hq.mul (hp.add ((hq.neg).add_const κ))).div hd (by norm_num)
  rw [show κ/2*(1+κ/2) = κ/2*(1+(- (κ/2)+κ))/(1*(1-0)) by ring]
  apply hh.congr'
  filter_upwards [canonical hk,positive,(hp.sub hn).eventually_ne (by norm_num : (1 : ℝ)-0 ≠ 0)]
    with e h he hne
  have h0 : p κ e-q κ e ≠ 0 := hne
  have hs := h.hs
  have h1 := h.hm
  have h2 := h.ha
  have h3 := h.hwz
  have heq : (p κ e-q κ e)*z κ e*(s κ e) = q κ e*((1+e)*p κ e-s κ e) := by
    have h4 : (p κ e-q κ e)*z κ e+q κ e = (1+e)*(1-s κ e)/(1+e+1) := by
      linarith [congrArg (q κ e*·) h3]
    rw [eq_div_iff (by positivity : 1+e+1 ≠ 0)] at h1 h4
    apply mul_right_cancel₀ (by positivity : 1+e+1 ≠ 0)
    linarith [congrArg (s κ e*·) h4,congrArg ((1+e)*·) h1]
  dsimp
  field_simp
  have h4 : p κ e+q κ e=1 := h.hpq
  unfold s at heq ⊢
  linarith [congrArg (q κ e*·) h4]

theorem first_w (hk : 0 < κ) : First (w κ) 1 0 := by
  have h := (First.const 1).sub (quadratic (limit_z hk))
  rw [sub_zero,sub_zero] at h
  apply h.congr
  filter_upwards [canonical hk] with e he
  exact sub_eq_iff_eq_add.mpr he.hwz.symm

theorem fixed_moment (hk : 0 < κ) (hc : 0 < c) (k : ℕ) :
    First (fun e => binomialS (k+2) (p κ e) (q κ e) (w κ e) (z κ e) (c*e)) 1
      (((k : ℝ)+2)*κ-c+((k : ℝ)+2)*κ*(1-c)/(κ+2*c)) := by
  have hh := binomial_first (first_p hk) (limit_q hk) (first_w hk) (limit_z hk) hc
    (by positivity) k
  convert hh using 1
  field_simp
  ring
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.limit_z, ``Slope.fixed_moment] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! The exact limiting root of the reverse-direction secular equation. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {κ τ c : ℝ} {k : ℕ}

def target (κ τ : ℝ) (k : ℕ) (e : ℝ) := (1+τ*e)/(s κ e)^k
def atRoot (κ τ : ℝ) (k : ℕ) (e u : ℝ) :=
  0 < u ∧ binomialS k (p κ e) (q κ e) (w κ e) (z κ e) u = target κ τ k e

open Classical in
def selected (κ τ : ℝ) (k : ℕ) (e : ℝ) :=
  if h : ∃ u, atRoot κ τ k e u then h.choose else 0

theorem threshold_first (τ : ℝ) : First (fun e => 1+τ*e) 1 τ := by
  simpa using (First.const 1).add ((First.const τ).mul First.id)

theorem target_first (κ τ : ℝ) (k : ℕ) : First (target κ τ k) 1 (τ+k*κ) := by
  convert (threshold_first τ).div ((first_s κ).pow k) (by simp) using 1 <;>
    first | rfl | simp

theorem below_top (hτ : 0 ≤ τ) (hk : τ < k) :
    ∀ᶠ e in Small, 0 < 1+τ*e ∧ 1+τ*e < (1+e)^k := by
  have h : First (fun e => 1+e) 1 1 := by simpa using threshold_first 1
  have h' : First (fun e => (1+e)^k) 1 k := by simpa using h.pow k
  filter_upwards [positive,first_positive h' (threshold_first τ) hk] with e he hl
  exact ⟨by positivity,hl⟩

theorem selected_spec (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < k) :
    ∀ᶠ e in Small, atRoot κ τ k e (selected κ τ k e) := by
  filter_upwards [canonical hκ,below_top hτ hk] with e h he
  obtain ⟨u,⟨hu,hr,_⟩,_⟩ := h.above k (one_div_lt_one_div_of_lt he.1 he.2)
  have hs := h.hs
  have ht := he.1
  rw [show 1/(1/(1+τ*e)*(s κ e)^k) = target κ τ k e by unfold target;field_simp] at hr
  have h0 : ∃ u, atRoot κ τ k e u := ⟨u,hu,hr⟩
  rw [selected,dite_eq_left h0]
  exact h0.choose_spec

theorem selected_limit (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < (k+2 : ℕ)) :
    Near (fun e => selected κ τ (k+2) e/e) (root κ (k+2) τ) := by
  have hk' : τ < (k : ℝ)+2 := by exact_mod_cast hk
  obtain ⟨h0,h1,h2⟩ := root_properties hκ hτ hk'
  have hr := root_equation hκ hτ hk'
  have hroot := selected_spec hκ hτ hk
  have he := target_first κ τ (k+2)
  push_cast at he
  apply tendsto_order.2
  constructor
  · intro b hb
    by_cases hb0 : 0 < b
    · have h3 := equation_lt hκ hτ hk' hb0.le hb
      rw [hr] at h3
      unfold equation at h3
      have h4 := first_positive (fixed_moment hκ hb0 k) he (by field_simp;linarith)
      filter_upwards [hroot,positive,canonical hκ,h4] with e hu he' h hsmall
      rw [lt_div_iff₀ he']
      rw [← hu.2,← copies_resolvent,← copies_resolvent] at hsmall
      exact (resolvent_decreases (copies_pos _ h.hp h.hq)
        (copies_pos _ h.hw h.hz)).lt_iff_gt hu.1.le (mul_pos hb0 he').le |>.mp hsmall
    filter_upwards [hroot,positive] with e hu he'
    exact lt_of_le_of_lt (le_of_not_gt hb0) (div_pos hu.1 he')
  · intro b hb
    have hb0 := h0.trans hb
    have h3 := equation_lt hκ hτ hk' h0.le hb
    rw [hr] at h3
    unfold equation at h3
    have h4 := first_positive he (fixed_moment hκ hb0 k) (by field_simp;linarith)
    filter_upwards [hroot,positive,canonical hκ,h4] with e hu he' h hlarge
    rw [div_lt_iff₀ he']
    rw [← hu.2,← copies_resolvent,← copies_resolvent] at hlarge
    exact (resolvent_decreases (copies_pos _ h.hp h.hq)
      (copies_pos _ h.hw h.hz)).lt_iff_gt (mul_pos hb0 he').le hu.1.le |>.mp hlarge
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.selected_spec, ``Slope.selected_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact normalized gain for arbitrary fixed heterogeneous budgets at fixed slope parameter. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {κ τ : ℝ} {k : ℕ}

def liftWeights (κ e : ℝ) (D : Fin k → ℝ) (i : Fin k) := (1-D i)/s κ e
def shared (D : Fin k → ℝ) := ∏ i, (1-D i)
def fixedGain (κ τ : ℝ) (k : ℕ) (e : ℝ) :=
  target κ τ k e * (selected κ τ k e / e)

def fixedSeries (κ e : ℝ) (D : Fin k → ℝ) :=
  fourSeries (s κ e) (p κ e) (q κ e) (w κ e) (z κ e) (liftWeights κ e D)

theorem fixedGain_limit (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < (k+2 : ℕ)) :
    Near (fixedGain κ τ (k+2)) (root κ (k+2) τ) := by
  unfold fixedGain
  simpa only [one_mul,Near] using (target_first κ τ (k+2)).1.mul (selected_limit hκ hτ hk)

theorem fixedSeries_score (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < k)
    {D : Fin k → ℝ} (hd : ∀ i, 0 < D i ∧ D i < 1) :
    ∀ᶠ e in Small,
      (∀ i, Admissible (four (s κ e) (p κ e) (q κ e) (w κ e) (z κ e)
        (liftWeights κ e D i)) (1+e) (D i)) ∧
      (fixedSeries κ e D).swap.Score 1 (1+τ*e)
        (1-shared D+shared D * e * fixedGain κ τ k e) := by
  have hs : ∀ᶠ e in Small, ∀ i, 1-D i < s κ e := by
    apply eventually_all.2
    intro i
    exact (first_s κ).1.eventually (lt_mem_nhds (by linarith [(hd i).1]))
  filter_upwards [canonical hκ,positive,selected_spec hκ hτ hk,below_top hτ hk,hs]
    with e h he hu ht hle
  let a := liftWeights κ e D
  have h1 (i : Fin k) : 0 < a i ∧ a i ≤ 1 :=
    ⟨div_pos (sub_pos.mpr (hd i).2) h.hs,(div_le_one h.hs).mpr (hle i).le⟩
  have h2 (i : Fin k) : a i*s κ e = 1-D i := div_mul_cancel₀ _ h.hs.ne'
  constructor
  · intro i
    obtain ⟨hv,hf,hr⟩ := h.four_local (h1 i).1 (h1 i).2
    have hr' := hr (1+e) le_rfl
    rw [h2,sub_sub_cancel] at hf hr'
    simp only [Score,H,Complex.ofReal_one,one_smul] at hf hr'
    exact ⟨hv,hf.1,hr'.1⟩
  obtain ⟨u,⟨hu0,hr,ho⟩,_⟩ := h.reverse_series a h1 ht.1 ht.2
  have h3 : selected κ τ k e = u := by
    have h4 := hu.2
    unfold target at h4
    rw [← copies_resolvent] at h4 hr
    exact (resolvent_decreases (copies_pos k h.hp h.hq) (copies_pos k h.hw h.hz)).injOn
      hu.1.le hu0.le (h4.trans hr.symm)
  have h5 : ∏ i, a i*s κ e = shared D := prod_congr rfl (fun i _ => h2 i)
  rw [h5] at ho
  have h6 := h.hs
  rw [fixedGain,h3,target,show shared D * e * ((1+τ*e)/s κ e^k * (u/e)) =
    shared D/s κ e^k*(1+τ*e)*u by field_simp]
  exact ho
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.fixedGain_limit, ``Slope.fixedSeries_score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact classical slopes, including the corner of the top segment. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {k : ℕ} {τ : ℝ}

def normalClassical (k : ℕ) (τ e : ℝ) :=
  (∑ j ∈ range (k+1), (k.choose j : ℝ) *
    max (((1+e)^j - (1+τ*e)*(1+e)^(k-j))/e) 0)/(2+e)^k

def classicalDerivative (k : ℕ) (τ : ℝ) :=
  (∑ j ∈ range (k+1), (k.choose j : ℝ) * max (j-(τ+(k-j : ℕ))) 0)/2^k

theorem classical_limit (k : ℕ) (τ : ℝ) :
    Near (normalClassical k τ) (classicalDerivative k τ) := by
  have hg : First (fun e => 1+e) 1 1 := by simpa using (First.const 1).add First.id
  have ht : First (fun e => 1+τ*e) 1 τ := by
    simpa using (First.const 1).add ((First.const τ).mul First.id)
  unfold normalClassical classicalDerivative Near
  apply Tendsto.div _ (by simpa using (vanishes.const_add 2).pow k) (by positivity)
  apply tendsto_finsetSum
  intro j _
  have h := ((hg.pow j).sub (ht.mul (hg.pow (k-j)))).2
  simp only [one_mul,mul_one,sub_self,sub_zero] at h
  exact (h.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul _

theorem classical_top (hl : (k : ℝ)-2 ≤ τ) (hu : τ < k) :
    classicalDerivative k τ = (k-τ)/2^k := by
  unfold classicalDerivative
  rw [sum_range_succ]
  have he : ∑ j ∈ range k, (k.choose j : ℝ) * max (j-(τ+(k-j : ℕ))) 0 = 0 := by
    apply sum_eq_zero
    intro j hj
    have h := mem_range.mp hj
    have h1 : (j : ℝ)+1 ≤ k := by exact_mod_cast h
    rw [Nat.cast_sub h.le,max_eq_right (by linarith),mul_zero]
  rw [he,zero_add,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,Nat.cast_zero,add_zero,
    max_eq_left (sub_pos.mpr hu).le]

theorem classical_k4 : classicalDerivative 4 0 = 3/4 := by
  norm_num [classicalDerivative,sum_range_succ,Nat.choose]

theorem exponential_gain (hk : 2 ≤ k) (hτ : τ < k) :
    ((k : ℝ)-τ)/2^k < (k-τ)/(k+1) := by
  have h : (k : ℝ)+1 < 2^k := by
    clear hτ
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ,Nat.cast_succ]
      have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
  exact div_lt_div_of_pos_left (sub_pos.mpr hτ) (by positivity) h
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.classical_limit, ``Slope.classical_top, ``Slope.exponential_gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Arbitrary strict lower slopes below the limiting ceiling and eventual four-dimensional separation. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {k : ℕ} {τ c : ℝ}

theorem lower_slope (hτ : 0 ≤ τ) (hk : τ < (k+2 : ℕ))
    (hc : c < ((k : ℝ)+2-τ)/((k : ℝ)+2+1)) {D : Fin (k+2) → ℝ}
    (hd : ∀ i, 0 < D i ∧ D i < 1) :
    ∃ κ, 0 < κ ∧ ∀ᶠ e in Small,
      (∀ i, Admissible (four (s κ e) (p κ e) (q κ e) (w κ e) (z κ e)
        (liftWeights κ e D i)) (1+e) (D i)) ∧
      ∃ x, (fixedSeries κ e D).swap.Score 1 (1+τ*e) x ∧
        1-shared D+shared D*e*c < x := by
  have hk' : τ < (k : ℝ)+2 := by exact_mod_cast hk
  obtain ⟨κ,hκ,hκ'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((root_limit hτ hk').eventually (lt_mem_nhds hc))).exists
  refine ⟨κ,hκ,?_⟩
  filter_upwards [fixedSeries_score hκ hτ hk hd,positive,
    (fixedGain_limit hκ hτ hk).eventually (lt_mem_nhds hκ')] with e he he0 hg
  have hs : 0 < shared D := prod_pos fun i _ => sub_pos.mpr (hd i).2
  exact ⟨he.1,_,he.2,add_lt_add_right (mul_lt_mul_of_pos_left hg (mul_pos hs he0)) _⟩

theorem separation (hτ : 0 ≤ τ) (hk : τ < (k+2 : ℕ))
    (hc : classicalDerivative (k+2) τ < ((k : ℝ)+2-τ)/((k : ℝ)+2+1))
    {D : Fin (k+2) → ℝ} (hd : ∀ i, 0 < D i ∧ D i < 1) :
    ∃ κ, 0 < κ ∧ ∀ᶠ e in Small,
      (∀ i, Admissible (four (s κ e) (p κ e) (q κ e) (w κ e) (z κ e)
        (liftWeights κ e D i)) (1+e) (D i)) ∧
      ∃ x, (fixedSeries κ e D).swap.Score 1 (1+τ*e) x ∧
        1-shared D+shared D*e*normalClassical (k+2) τ e < x := by
  obtain ⟨c,h1,h2⟩ := exists_between hc
  obtain ⟨κ,hκ,h⟩ := lower_slope hτ hk h2 hd
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h,positive,(classical_limit (k+2) τ).eventually (gt_mem_nhds h1)]
    with e h he hc'
  obtain ⟨hv,x,hx,hy⟩ := h
  have hs : 0 < shared D := prod_pos fun i _ => sub_pos.mpr (hd i).2
  exact ⟨hv,x,hx,lt_trans (add_lt_add_right
    (mul_lt_mul_of_pos_left hc' (mul_pos hs he)) _) hy⟩
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.lower_slope, ``Slope.separation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
