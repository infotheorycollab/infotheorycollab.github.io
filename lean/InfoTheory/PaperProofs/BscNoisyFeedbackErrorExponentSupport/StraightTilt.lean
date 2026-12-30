import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.FiniteStraight
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.FairComparison
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.OptimizedConverse
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.AchievableLimit
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.GVCenter

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology
variable {p q S : ℝ}

theorem suffix_asymptotic (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (hS : couplingUpper p q (1/2) < S) :
    ∃ C : ℝ, ∀ l : ℕ, -log (noisyMinError p q l (l+2)) ≤ l*S+C := by
  let f := fun l => -log (noisyMinError p q l (l+2)) - l*S
  have hm : Tendsto (fun l : ℕ => l+2) atTop atTop := by
    apply tendsto_atTop_mono (fun n => Nat.le_add_right n 2 : ∀ n : ℕ, id n ≤ n+2) tendsto_id
  have hu := (growing_message_converse hp hq _ hm).trans_lt hS
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun l => blockExponent p q l (l+2)) :=
    isBoundedUnder_of_eventually_le (a:=log 2-log (p*q))
      ((eventually_gt_atTop 0).mono fun _ hn => (block_bounds hp hq hn (by omega)).2.2.1)
  have he : ∀ᶠ l in atTop, blockExponent p q l (l+2) < S :=
    eventually_lt_of_limsup_lt hu hb
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and (eventually_gt_atTop 0))
  obtain ⟨C,hC⟩ := ((Set.finite_Iio N).image f).bddAbove
  refine ⟨max C 0,fun l => ?_⟩
  rcases lt_or_ge l N with h|h
  · have hf : f l ≤ C := hC ⟨_,h,rfl⟩
    unfold f at hf
    linarith [le_max_left C 0]
  · obtain ⟨hh,h₀⟩ := hN l h
    unfold blockExponent at hh
    rw [div_lt_iff₀ (by positivity)] at hh
    linarith [le_max_right C 0]

theorem straight_prefix_count {a R C : ℝ} (ha : 0 < a ∧ a ≤ 1)
    (hc : 0 ≤ C) (hr : a*C < R) :
    ∀ᶠ n : ℕ in atTop, let m := ⌊(n:ℝ)*a⌋₊
      exp (m*C) * (((n-m:ℕ):ℝ)+2) ≤ (rateMessages R n:ℝ)/4 := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_exp_iff.mpr (sub_pos.mpr hr))
  filter_upwards [eventually_ge_atTop 1,ht.eventually
    (ge_mem_nhds (show 0 < (1:ℝ)/12 by norm_num))] with n hn hh
  intro m
  have ha₀ := ha.1
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm : (m:ℝ) ≤ n*a := Nat.floor_le (by positivity)
  have h : (n:ℝ)^1 / exp (R-a*C)^n ≤ 1/12 := hh
  rw [pow_one,← exp_nat_mul,div_le_iff₀ (exp_pos _)] at h
  have h₁ : ((n-m:ℕ):ℝ)+2 ≤ exp (n*(R-a*C))/4 := by
    linarith [Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le n m)]
  refine (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm hc)) h₁
    (by positivity) (exp_pos _).le).trans ?_
  rw [← mul_div_assoc,← exp_add,show n*a*C+n*(R-a*C) = n*R by ring]
  exact div_le_div_of_nonneg_right (Nat.le_ceil _) (by norm_num)

theorem straight_prefix_tail {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (-(⌊(n:ℝ)*a⌋₊:ℝ)*(2*ε^2)) ≤ 1/8 := by
  have hm := tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const ha)
  have ht := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hm).atTop_mul_const
    (show 0 < 2*ε^2 by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (log 8))] with n hn
  rw [neg_mul,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((log_le_iff_le_exp (by norm_num)).mp hn)

end
open Lean Elab Command in
run_cmd do
  for result in #[``suffix_asymptotic,``straight_prefix_count,``straight_prefix_tail] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology
variable {p q t ε a R S : ℝ}

theorem straight_block_log (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    {M : ℕ} (_hM : 2 ≤ M) {m l : ℕ} {C D : ℝ}
    (hs : -log (noisyMinError p q l (l+2)) ≤ l*S+C)
    (he : noisyMinError p q l (l+2)/2 * exp (-(m:ℝ)*D) ≤ noisyMinError p q (m+l) M) :
    -log (noisyMinError p q (m+l) M) ≤ m*D + l*S + C + log 2 := by
  have hp' := hp.1
  have hq' := hq.1
  have hh : 0 < noisyMinError p q l (l+2) :=
    lt_of_lt_of_le (by positivity) (noisy_error_lower hp hq (by omega))
  have h := log_le_log (by positivity) he
  rw [log_mul (by positivity) (exp_pos _).ne',log_div hh.ne' (by norm_num),log_exp] at h
  linarith

theorem straight_rounding {m n : ℕ} (ha : 0 < a ∧ a ≤ 1) (hm : m = ⌊(n:ℝ)*a⌋₊) (D S : ℝ) :
    m ≤ n ∧ (m:ℝ)*D+((n-m:ℕ):ℝ)*S ≤ n*(a*D+(1-a)*S)+|D-S| := by
  have h₀ := ha.1
  have hl : (m:ℝ) ≤ n*a := by rw [hm]; exact Nat.floor_le (by positivity)
  have hu : (n:ℝ)*a < m+1 := by rw [hm]; exact Nat.lt_floor_add_one _
  have hn : m ≤ n := Nat.cast_le (α:=ℝ) |>.mp (hl.trans (mul_le_of_le_one_right (by positivity) ha.2))
  refine ⟨hn,?_⟩
  rw [Nat.cast_sub hn]
  have h : |(m:ℝ)-n*a| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hh : ((m:ℝ)-n*a)*(D-S) ≤ |D-S| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h
  linarith only [hh]

theorem tilted_line (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (ha : 0 < a ∧ a ≤ 1) (hR : 0 < R) (ht : 0 < t ∧ t < 1)
    (he : 0 < ε) (hl : 0 < t-ε) (hu : t+ε < 1)
    (hc : a*likelihoodBudget t (1/2) ε < R)
    (hS : couplingUpper p q (1/2) < S) :
    upperExponent p q (rateMessages R) ≤ a*likelihoodBudget t p ε+(1-a)*S := by
  let D := likelihoodBudget t p ε
  let U := a*D+(1-a)*S
  obtain ⟨C,hC⟩ := suffix_asymptotic hp hq hS
  have hc₀ : 0 ≤ likelihoodBudget t (1/2) ε :=
    add_nonneg (le_trans (by positivity)
      (bern_pinsker ⟨ht.1.le,ht.2.le⟩ (by norm_num : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1)))
      (mul_nonneg he.le (abs_nonneg _))
  let V := C+log 2+|D-S|
  let f := fun n : ℕ => blockExponent p q n (rateMessages R n)
  have hb : ∀ᶠ n in atTop, 0 ≤ f n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨h₁,h₂,_⟩ := block_bounds hp hq hn (rate_count hR hn).1
    exact h₁.trans h₂
  have hv : Tendsto (fun n : ℕ => U+V/n) atTop (𝓝 U) := by
    simpa using (tendsto_const_nhds (x:=U)).add
      ((tendsto_const_nhds (x:=V)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have h : ∀ᶠ n in atTop, f n ≤ U+V/n := by
    filter_upwards [eventually_gt_atTop 0,straight_prefix_count ha hc₀ hc,
      straight_prefix_tail ha.1 he] with n hn h₁ h₂
    let m := ⌊(n:ℝ)*a⌋₊
    obtain ⟨hm,h₃⟩ := straight_rounding (m:=m) (n:=n) ha rfl D S
    have hM := (rate_count hR hn).1
    have h₄ := finite_straight (m:=m) (l:=n-m) (M:=rateMessages R n) hp ht hq he hl hu
      (by omega) h₁ h₂
    have h₅ := straight_block_log hp hq hM (hC _) h₄
    rw [Nat.add_sub_of_le hm] at h₅
    have hn' : 0 < (n:ℝ) := by positivity
    unfold f blockExponent
    rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
    unfold V U D at *
    linarith only [h₃,h₅]
  exact (limsup_le_limsup h (IsCoboundedUnder.of_frequently_ge hb.frequently)
    hv.isBoundedUnder_le).trans_eq hv.limsup_eq

end
open Lean Elab Command in
run_cmd do
  for result in #[``straight_block_log,``straight_rounding,``tilted_line] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology
variable {p q t a R d : ℝ}

theorem cost_fair (t : ℝ) : bernCost t (1/2) = gvRate t := by
  unfold bernCost gvRate binEntropy
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
  simp only [one_div,log_inv]
  ring

theorem cost_continuous (p : ℝ) : Continuous (fun d => bernCost d p) := by
  have he (u : ℝ) : bernCost u p =
      -binEntropy u-u*log p-(1-u)*log (1-p) := by
    unfold bernCost binEntropy
    simp only [log_inv]
    ring
  simp_rw [he]
  fun_prop

theorem straight_inside (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (ha : 0 < a ∧ a ≤ 1) (hR : 0 < R) (ht : 0 < t ∧ t < 1)
    (hc : a*gvRate t < R) :
    upperExponent p q (rateMessages R) ≤ a*bernCost t p+(1-a)*couplingUpper p q (1/2) := by
  let U := couplingUpper p q (1/2)
  have hf (v : ℝ) : Continuous (fun ε => a*likelihoodBudget t v ε) := by
    unfold likelihoodBudget
    fun_prop
  have hh : Tendsto (fun ε => a*likelihoodBudget t (1/2) ε) (𝓝[>] 0) (𝓝 (a*gvRate t)) := by
    simpa only [likelihoodBudget,cost_fair,zero_mul,add_zero] using
      ((hf (1/2)).continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).tendsto
  have he : Tendsto (fun ε => a*likelihoodBudget t p ε+(1-a)*(U+ε))
      (𝓝[>] 0) (𝓝 (a*bernCost t p+(1-a)*U)) := by
    have h : Continuous (fun ε => a*likelihoodBudget t p ε+(1-a)*(U+ε)) :=
      (hf p).add (by fun_prop)
    simpa [likelihoodBudget] using (h.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).tendsto
  apply ge_of_tendsto he
  have hi : Set.Iio (min t (1-t)) ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds
    (Iio_mem_nhds (lt_min ht.1 (sub_pos.mpr ht.2)))
  filter_upwards [self_mem_nhdsWithin,hi,hh.eventually (gt_mem_nhds hc)] with ε hε he' hε'
  obtain ⟨hl,hu⟩ := lt_min_iff.mp (show ε < min t (1-t) from he')
  exact tilted_line hp hq ha hR ht hε (sub_pos.mpr hl) (by linarith) hε'
    (lt_add_of_pos_right U hε)

theorem gv_strict {d t : ℝ} (hd : 0 < d) (hlt : d < t) (ht : t ≤ 1/2) :
    gvRate t < gvRate d := by
  have h := binEntropy_strictMonoOn
    (show d ∈ Set.Icc (0:ℝ) 2⁻¹ by rw [← one_div]; exact ⟨hd.le,hlt.le.trans ht⟩)
    (show t ∈ Set.Icc (0:ℝ) 2⁻¹ by rw [← one_div]; exact ⟨(hd.trans hlt).le,ht⟩) hlt
  exact sub_lt_sub_left h _

theorem straight_at_root (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (ha : 0 < a ∧ a ≤ 1) (hR : 0 < R) (hd : 0 < d ∧ d < 1/2)
    (hc : gvRate d = R/a) :
    upperExponent p q (rateMessages R) ≤ a*bernCost d p+(1-a)*couplingUpper p q (1/2) := by
  have h : Continuous (fun t => a*bernCost t p+(1-a)*couplingUpper p q (1/2)) :=
    (continuous_const.mul (cost_continuous p)).add continuous_const
  apply ge_of_tendsto (h.continuousWithinAt (s:=Set.Ioi d) (x:=d)).tendsto
  have hi : Set.Iio ((1:ℝ)/2) ∈ 𝓝[>] d := nhdsWithin_le_nhds (Iio_mem_nhds hd.2)
  filter_upwards [self_mem_nhdsWithin,hi] with t ht ht'
  have ht₀ : d < t := ht
  have ht₁ : t < 1/2 := ht'
  have hh := gv_strict hd.1 ht₀ ht₁.le
  rw [hc,lt_div_iff₀ ha.1,mul_comm] at hh
  exact straight_inside hp hq ha hR ⟨hd.1.trans ht₀,by linarith⟩ hh

end
open Lean Elab Command in
run_cmd do
  for result in #[``cost_fair,``cost_continuous,``straight_inside,``gv_strict,
    ``straight_at_root] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
