module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.QubitIteration
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.SlopeGain
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.SlopeHigh

@[expose] public section

/-! Four-letter product reduction to the classical binomial expression. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Qubit
namespace Slope
variable {k : ℕ} {g τ e : ℝ} {D : Fin k → ℝ}

def middle (v : Fin k → Fin 2) (i : Fin k) : Fin 4 :=
  ![1,2] (v i)

theorem middle_injective : Function.Injective (middle (k := k)) := by
  intro x y h
  funext i
  have he := congrFun h i
  unfold middle at he
  generalize x i=a at he ⊢
  generalize y i=b at he ⊢
  fin_cases a <;> fin_cases b <;> simp_all

theorem interior_support (P Q : (Fin k → Fin 4) → ℝ)
    (hn : ∀ v, 0 ≤ P v ∧ 0 ≤ Q v)
    (hp : ∀ v, ∀ i : Fin k, v i=3 → P v=0)
    (hq : ∀ v, ∀ i : Fin k, v i=0 → Q v=0) :
    ∑ v, (max (P v-Q v) 0-P v) = ∑ v, (max (P (middle v)-Q (middle v)) 0-P (middle v)) := by
  classical
  rw [← sum_image (f := fun v => max (P v-Q v) 0-P v) middle_injective.injOn]
  symm
  apply sum_subset (subset_univ _)
  intro v _ hv
  by_cases hh : ∃ i, v i=3
  · obtain ⟨i,hi⟩ := hh
    rw [hp v i hi,zero_sub,max_eq_right (neg_nonpos.mpr (hn v).2),sub_self]
  by_cases hh' : ∃ i, v i=0
  · obtain ⟨i,hi⟩ := hh'
    rw [hq v i hi,sub_zero,max_eq_left (hn v).1,sub_self]
  push Not at hh hh'
  exfalso
  apply hv
  refine mem_image.mpr ⟨fun i => if v i=1 then 0 else 1,mem_univ _,?_⟩
  funext i
  simp only [middle]
  have h1 := hh i
  have h2 := hh' i
  generalize v i=a at h1 h2 ⊢
  fin_cases a <;> simp_all

theorem prior_sum (D : Fin k → ℝ) (hg : 1 < g) :
    ∑ v, prior (fun _ => g) D 1 v = 1 := by
  have hh (i : Fin k) : ∑ j, canon g (D i) j = 1 := by
    simp [canon,Fin.sum_univ_four]
    field_simp
    ring
  simp only [prior,one_mul]
  rw [← Fintype.prod_sum (fun i j => canon g (D i) j)]
  simp [hh]

theorem prior_middle (D : Fin k → ℝ) (t : ℝ) (v : Fin k → Fin 2) :
    prior (fun _ => g) D 1 (middle v) = shared D/(1+g)^k * words k g 1 v ∧
    revPrior (fun _ => g) D t (middle v) = t*(shared D/(1+g)^k * words k 1 g v) := by
  have h (i : Fin k) : canon g (D i) (middle v i) =
      (1-D i)/(1+g) * ![g,(1 : ℝ)] (v i) ∧
      canon g (D i) (middle v i).rev = (1-D i)/(1+g) * ![(1 : ℝ),g] (v i) := by
    unfold middle
    generalize v i=a
    fin_cases a <;> norm_num [canon,Fin.rev] <;> ring
  simp only [prior,revPrior,fun i => (h i).1,fun i => (h i).2,prod_mul_distrib,
    prod_div_distrib,prod_const,card_univ,Fintype.card_fin,shared,words,one_mul,and_self]

theorem normal_words (k : ℕ) (τ e : ℝ) :
    normalClassical k τ e =
      (∑ i, max ((words k (1+e) 1 i - (1+τ*e)*words k 1 (1+e) i)/e) 0)/(2+e)^k := by
  unfold normalClassical
  congr 1
  simp_rw [word_eq]
  rw [Equiv.sum_comp (zeroSet k) (fun s =>
    max ((copies k (1+e) 1 s - (1+τ*e)*copies k 1 (1+e) s)/e) 0)]
  have h := sum_powerset_apply_card (x := (univ : Finset (Fin k)))
    (fun j => max (((1+e)^j - (1+τ*e)*(1+e)^(k-j))/e) 0)
  simpa only [powerset_univ,card_univ,Fintype.card_fin,nsmul_eq_mul,
    copies,one_pow,mul_one,one_mul] using h.symm

theorem canonical_classical (hd : ∀ i, 0 < D i ∧ D i < 1)
    (he : 0 < e) (hτ : 0 ≤ τ) :
    benchmarkK (fun _ => 1+e) D (1+τ*e) =
      1-shared D+shared D*e*normalClassical k τ e := by
  let G : Fin k → ℝ := fun _ => 1+e
  let P := prior G D 1
  let Q := revPrior G D (1+τ*e)
  have hg : Legal G D := fun i => ⟨by unfold G;linarith,(hd i).1.le,(hd i).2⟩
  have hh : ∑ v, (max (P v-Q v) 0-P v) =
      ∑ v, (max (P (middle v)-Q (middle v)) 0-P (middle v)) := by
    apply interior_support P Q (hg.nonneg zero_le_one (by positivity))
    · intro v i hi
      unfold P prior
      rw [prod_eq_zero (mem_univ i) (by rw [hi];rfl),mul_zero]
    · intro v i hi
      unfold Q revPrior
      rw [prod_eq_zero (mem_univ i) (by rw [hi];rfl),mul_zero]
  let c := shared D/(2+e)^k
  have hs : 0 < shared D := prod_pos fun i _ => sub_pos.mpr (hd i).2
  have hc : 0 < c := by unfold c;positivity
  have hp (v : Fin k → Fin 2) : P (middle v)=c*words k (1+e) 1 v := by
    simpa [P,G,c,show (1 : ℝ)+(1+e)=2+e by ring] using
      (prior_middle (g := 1+e) D (1+τ*e) v).1
  have hq (v : Fin k → Fin 2) : Q (middle v)=(1+τ*e)*(c*words k 1 (1+e) v) := by
    simpa [Q,G,c,show (1 : ℝ)+(1+e)=2+e by ring] using
      (prior_middle (g := 1+e) D (1+τ*e) v).2
  have hw : ∑ v, words k (1+e) 1 v = (2+e)^k := by
    simp_rw [word_eq]
    rw [Equiv.sum_comp (zeroSet k),copies_sum,show 1+e+1=2+e by ring]
  have ht (a b : ℝ) : max (c*a-(1+τ*e)*(c*b)) 0 =
      c*e*max ((a-(1+τ*e)*b)/e) 0 := by
    rw [mul_max_of_nonneg _ _ (mul_pos hc he).le,mul_zero,mul_assoc,
      mul_div_cancel₀ _ he.ne',mul_sub,mul_left_comm c (1+τ*e)]
  rw [sum_sub_distrib,sum_sub_distrib,show ∑ v, P v=1 from prior_sum D (by linarith)] at hh
  simp_rw [hp,hq,ht] at hh
  rw [← mul_sum,← mul_sum,hw,show c*(2+e)^k=shared D from div_mul_cancel₀ _ (by positivity)] at hh
  rw [normal_words,show shared D*e*((∑ i, max ((words k (1+e) 1 i -
      (1+τ*e)*words k 1 (1+e) i)/e) 0)/(2+e)^k) =
      c*e*(∑ i, max ((words k (1+e) 1 i - (1+τ*e)*words k 1 (1+e) i)/e) 0) by unfold c;ring]
  change (∑ v, max (P v-Q v) 0) = _
  linarith

end Slope

open Lean in
run_cmd do
  for n in #[``Slope.canonical_classical] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact central binomial derivative and four-copy separation. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope

def clipped (n j : ℕ) := (n.choose (max j (n/2)) : ℝ)

theorem clipped_term (n j : ℕ) (hj : j ≤ n) :
    ((n+1).choose (j+1) : ℝ)*max (((j+1 : ℕ) : ℝ)-(0+((n+1-(j+1) : ℕ) : ℝ))) 0 =
      (n+1 : ℝ)*(clipped n j-clipped n (j+1)) := by
  rw [Nat.add_sub_add_right,Nat.cast_sub hj,Nat.cast_add,Nat.cast_one,zero_add]
  by_cases h : j < n/2
  · have h0 : (j : ℝ)+1 ≤ n-j := by
      have ht : j+1+j ≤ n := by omega
      have ht' : (j : ℝ)+1+j ≤ n := by exact_mod_cast ht
      linarith
    rw [max_eq_right (sub_nonpos.mpr h0)]
    simp [clipped,max_eq_right h.le,max_eq_right (Nat.succ_le_of_lt h)]
  have hj' : n/2 ≤ j := le_of_not_gt h
  have hh : (n : ℝ)-j ≤ j+1 := by
    have ht : n ≤ j+1+j := by omega
    have ht' : (n : ℝ) ≤ j+1+j := by exact_mod_cast ht
    linarith
  rw [max_eq_left (sub_nonneg.mpr hh),clipped,clipped,max_eq_left hj',
    max_eq_left (hj'.trans (Nat.le_succ _))]
  have he : ((n : ℝ)+1)*n.choose j=((n+1).choose (j+1) : ℝ)*(j+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  rw [Nat.choose_succ_succ',Nat.cast_add] at he ⊢
  linarith

theorem binomial_zero (n : ℕ) :
    classicalDerivative (n+1) 0=(n+1 : ℝ)/2^(n+1)*n.choose (n/2) := by
  have ht (m : ℕ) : ∑ i ∈ range m, (clipped n i-clipped n (i+1)) =
      clipped n 0-clipped n m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih];ring
  unfold classicalDerivative
  rw [sum_range_succ']
  have h0 : max (((0 : ℕ) : ℝ)-(0+((n+1-0 : ℕ) : ℝ))) 0=0 :=
    max_eq_right (by simp;linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [h0,mul_zero,add_zero]
  rw [sum_congr rfl (fun j hj => clipped_term n j (Nat.le_of_lt_succ (mem_range.mp hj))),
    ← mul_sum,ht,clipped,clipped,max_eq_right (Nat.zero_le _),max_eq_left (by omega : n/2 ≤ n+1),
    Nat.choose_succ_self,Nat.cast_zero,sub_zero]
  ring

theorem pair_equal (n : ℕ) : classicalDerivative (2*n+2) 0 = classicalDerivative (2*n+1) 0 := by
  rw [binomial_zero,binomial_zero,show (2*n+1)/2=n by omega,show 2*n/2=n by omega]
  have he : ((2*n : ℕ) : ℝ)+1 ≠ 0 := by positivity
  have hh : (((2*n : ℕ) : ℝ)+1)*(2*n).choose n=((2*n+1).choose (n+1) : ℝ)*(n+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (2*n) n
  rw [Nat.choose_symm_of_eq_add (show 2*n+1=n+(n+1) by omega),pow_succ _ (2*n+1),
    Nat.cast_add,Nat.cast_one]
  field_simp
  push_cast at hh ⊢
  linarith

theorem next_odd (n : ℕ) : classicalDerivative (2*n+2) 0 ≤ classicalDerivative (2*n+3) 0 := by
  rw [binomial_zero,binomial_zero,show (2*n+1)/2=n by omega,show (2*n+2)/2=n+1 by omega,
    Nat.choose_succ_succ',Nat.choose_symm_of_eq_add (show 2*n+1=n+(n+1) by omega),
    pow_succ _ (2*n+2),Nat.cast_add]
  push_cast
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) ((2*n+1).choose (n+1))]

theorem classical_nondec (k : ℕ) (hk : 1 ≤ k) :
    classicalDerivative k 0 ≤ classicalDerivative (k+1) 0 := by
  by_cases h : k%2=1
  · obtain ⟨n,rfl⟩ : ∃ n, k=2*n+1 := ⟨k/2,by omega⟩
    exact (pair_equal n).symm.le
  obtain ⟨n,rfl⟩ : ∃ n, k=2*n+2 := ⟨(k-2)/2,by omega⟩
  exact next_odd n

theorem high_k : classicalDerivative 5 0=15/16 ∧ classicalDerivative 6 0=15/16 ∧
    (∀ k : ℕ, 7 ≤ k → 1 < classicalDerivative k 0) ∧
    (∀ k : ℕ, 5 ≤ k → (k : ℝ)/(k+1) < classicalDerivative k 0) := by
  have h1 : classicalDerivative 5 0=15/16 := by norm_num [binomial_zero,Nat.choose]
  have h2 : classicalDerivative 6 0=15/16 := (pair_equal 2).trans h1
  have h3 : ∀ k : ℕ, 7 ≤ k → 1 < classicalDerivative k 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num [binomial_zero,Nat.choose]
    | succ n hn ih => exact ih.trans_le (classical_nondec n (by omega))
  refine ⟨h1,h2,h3,?_⟩
  intro k hk
  rcases (show k=5 ∨ k=6 ∨ 7≤k by omega) with rfl|rfl|hh
  · norm_num [h1]
  · norm_num [h2]
  exact lt_trans ((div_lt_one (by positivity : 0 < (k : ℝ)+1)).mpr (by linarith)) (h3 k hh)

theorem four_separation {D : Fin 4 → ℝ} (hd : ∀ i, 0 < D i ∧ D i < 1) :
    ∃ κ, 0 < κ ∧ ∀ᶠ e in Small,
      (∀ i, Admissible (four (s κ e) (p κ e) (q κ e) (w κ e) (z κ e)
        (liftWeights κ e D i)) (1+e) (D i)) ∧
      ∃ x, (fixedSeries κ e D).swap.Score 1 1 x ∧ Qubit.benchmarkK (fun _ => 1+e) D 1 < x := by
  obtain ⟨κ,hκ,h⟩ := separation (k := 2) (τ := 0) le_rfl (by norm_num)
    (by norm_num [classical_k4]) hd
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h,positive] with e h he
  have h1 := canonical_classical hd he (le_refl (0 : ℝ))
  rw [zero_mul,add_zero] at h1 h
  rwa [h1]

end Slope

open Lean in
run_cmd do
  for n in #[``Slope.binomial_zero, ``Slope.high_k, ``Slope.four_separation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Actual qutrit gap, both power regimes, square-root crossover and a finite third-order remainder limit. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {α β d : ℝ} {x : ℝ → ℝ}

def ActualGap (d x : ℝ → ℝ) :=
  ∀ᶠ e in Small, ∃ p q w z, Family (1+e) (1-d e) p q w z ∧
    Optimum (difference 2 (1-d e) p q w z 1) (classicalTwo (1+e) (d e)+x e)

theorem gap_exists {d : ℝ → ℝ} (h : ∀ᶠ e in Small, 0 < d e ∧ d e < 1) :
    ∃ x, ActualGap d x := by
  classical
  let f (e y : ℝ) := ∃ p q w z, Family (1+e) (1-d e) p q w z ∧
    Optimum (difference 2 (1-d e) p q w z 1) (classicalTwo (1+e) (d e)+y)
  refine ⟨fun e => if hh : ∃ y, f e y then hh.choose else 0,?_⟩
  filter_upwards [h,positive] with e he he'
  obtain ⟨p,q,w,z,hf⟩ := family_exists (by linarith : 1 < 1+e) (sub_pos.mpr he.2)
    (by linarith [he.1])
  obtain ⟨a,ha,_⟩ := hf.threshold
  have hh : ∃ y, f e y :=
    ⟨a-classicalTwo (1+e) (d e),p,q,w,z,hf,by rw [add_sub_cancel];exact ha⟩
  rw [dite_eq_left hh]
  exact hh.choose_spec

theorem ActualGap.excess {d : ℝ → ℝ} (h : ActualGap d x) : Excess d x := by
  filter_upwards [h,positive] with e h he
  obtain ⟨p,q,w,z,hf,ho⟩ := h
  obtain ⟨l,⟨hl,hr,hu⟩,_⟩ := hf.above 2 (t := 1)
    ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
  have hc := classical_formula hf.hg hf.hs hf.hu
  rw [sub_sub_cancel] at hc
  rw [one_mul] at hr
  refine ⟨p,q,w,z,l,hf,hl,hr,?_⟩
  unfold excessRoot
  linarith [ho.unique hu]

theorem powers_small (ha : 0 < α) : Near (fun e => e^α) 0 := by
  simpa [Real.zero_rpow ha.ne',Near,Function.comp_def] using (Real.continuousAt_rpow_const 0 α
    (Or.inr ha.le)).tendsto.comp vanishes

theorem near_ratio (ha : α < 1) : Near (fun e => e/e^α) 0 := by
  apply (powers_small (sub_pos.mpr ha)).congr'
  filter_upwards [positive] with e he
  rw [Real.rpow_sub he,Real.rpow_one]

theorem power_above (ha : 1/2 < α) (hb : α < 1) (hx : ActualGap (fun e => e^α) x) :
    Near (fun e => x e/e) (1/6) := by
  rw [← cross_examples.1]
  apply cross_limit hx.excess (powers_small (by linarith)) (near_ratio hb) _ le_rfl
  apply (powers_small (show 0 < α*2-1 by linarith)).congr'
  filter_upwards [positive] with e he
  rw [Real.rpow_sub he,Real.rpow_one,show α*2=α*((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_mul_natCast he.le]

theorem sqrt_cross (hβ : 0 < β) (hx : ActualGap (fun e => β*Real.sqrt e) x) :
    Near (fun e => x e/e) (cross (β^2)) ∧ cross (β^2) ∈ Set.Ioo (0 : ℝ) (1/6) := by
  have h1 : Near (fun e => β*Real.sqrt e) 0 := by simpa using vanishes.sqrt.const_mul β
  have h2 : Near (fun e => e/(β*Real.sqrt e)) 0 := by
    have h0 := vanishes.sqrt.div_const β
    rw [Real.sqrt_zero,zero_div] at h0
    apply h0.congr'
    filter_upwards [positive] with e he
    have hp := Real.sqrt_pos.mpr he
    field_simp
    exact Real.sq_sqrt he.le
  have h3 : Near (fun e => (β*Real.sqrt e)^2/e) (β^2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [positive] with e he
    rw [mul_pow,Real.sq_sqrt he.le,mul_div_cancel_right₀ _ he.ne']
  exact ⟨cross_limit hx.excess h1 h2 h3 (sq_nonneg _),(cross_facts (sq_nonneg _)).1,
    (cross_strict le_rfl (sq_pos_of_pos hβ)).trans_eq cross_examples.1⟩

theorem power_below (ha : 0 < α) (hb : α < 1/2) (hx : ActualGap (fun e => e^α) x) :
    Near (fun e => x e/e/e^(1-2*α)) (1/4) ∧ Near (fun e => x e/e) 0 := by
  have h0 := powers_small (show 0 < 1-2*α by linarith)
  have heq : (fun e => e^(1-2*α)) =ᶠ[Small] (fun e => e/(e^α)^2) := by
    filter_upwards [positive] with e he
    rw [Real.rpow_sub he,Real.rpow_one,show 2*α=α*((2 : ℕ) : ℝ) by push_cast;ring,
      Real.rpow_mul_natCast he.le]
  have h := high_limit hx.excess (powers_small ha) zero_lt_one (h0.congr' heq)
  norm_num at h
  have h' : Near (fun e => x e/e/e^(1-2*α)) (1/4) := by
    apply h.congr'
    filter_upwards [heq] with e hh
    rw [hh]
  refine ⟨h',?_⟩
  have h2 := h'.mul h0
  rw [mul_zero] at h2
  apply h2.congr'
  filter_upwards [positive] with e he
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos he _).ne']

def fixedRest (d e y : ℝ) :=
  -(1-d)^6/d+(-4*(1-2*d+2*d^2-d^3)+e/d*linearRest e d)*y+
    (-12+4*d+e/d*quadRest e d)*e*y^2-(e/d)*(2+e)^3*e^2*y^3

theorem fixed_remainder (hd : 0 < d) (hu : d < 1) (hx : ActualGap (fun _ => d) x) :
    ∃ b, Near (fun e => (x e - (1-d)^4/(4*d^2)*e^2)/e^3) b := by
  have hr : Near (fun e => e/d^2) 0 := by simpa using vanishes.div_const (d^2)
  have hh := high_limit hx.excess (d := fun _ => d) tendsto_const_nhds hu hr
  let y := fun e => x e/e^2
  let a := (1-d)^4/(4*d^2)
  have hy : Near y a := by
    convert (hh.div_const (d^2)).congr' _ using 1
    · unfold a;ring
    filter_upwards [positive] with e he
    unfold y;field_simp
  have hc : Continuous (fun t : ℝ × ℝ => fixedRest d t.1 t.2/(4*d^2*(1-d))) := by
    unfold fixedRest linearRest quadRest
    fun_prop
  refine ⟨_,(hc.continuousAt.tendsto.comp (vanishes.prodMk_nhds hy)).congr' ?_⟩
  filter_upwards [positive,hx.excess,hy.eventually (lt_mem_nhds
    (show 0 < a by unfold a;have := sub_pos.mpr hu;positivity))] with e he hx hy
  obtain ⟨p,q,w,z,l,hf,hl,hr,hx⟩ := hx
  have hxy : e*(e*y e)=x e := by unfold y;field_simp
  have hcmp := cubic_compare he hf hl hr (show 0 ≤ e*(e*y e) by positivity)
  rw [scaled_identity he hd,← hx,mul_pos_iff_of_pos_left (by positivity : 0 < e^2*d)] at hcmp
  have hzero : scaled e d (e/d) (e*y e) (e*y e*d^2/e)=0 := by
    rcases lt_trichotomy (scaled e d (e/d) (e*y e) (e*y e*d^2/e)) 0 with h|h|h
    · have hn := hcmp.2.mp (mul_neg_of_pos_of_neg (by positivity) h)
      linarith
    · exact h
    · linarith [hcmp.1.mp h]
  have hid : scaled e d (e/d) (e*y e) (e*y e*d^2/e) =
      (1-d)^5-4*d^2*(1-d)*y e+e*fixedRest d e (y e) := by
    unfold scaled fixedRest
    field_simp
    ring
  rw [hid] at hzero
  change fixedRest d e (y e)/(4*d^2*(1-d)) = _
  have h₁ := sub_pos.mpr hu
  rw [← hxy]
  field_simp
  linear_combination hzero
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.power_above, ``Slope.sqrt_cross, ``Slope.power_below, ``Slope.fixed_remainder] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
