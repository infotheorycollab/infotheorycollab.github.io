import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.LongList

/-! The straight-line converse with an arbitrary positive-rate suffix. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Filter Topology
noncomputable section

variable {p q T S a R t ε : ℝ}

theorem long_count (ha : 0 < a ∧ a < 1) (hT : 0 < T)
    {C : ℝ} (hr : a*C+(1-a)*T < R) :
    ∀ᶠ n : ℕ in atTop, let m := ⌊(n:ℝ)*a⌋₊
      2 ≤ rateMessages T (n-m) ∧
      exp (m*C) * (rateMessages T (n-m):ℝ) ≤ (rateMessages R n:ℝ)/4 := by
  have hu := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (sub_pos.mpr hr)
  filter_upwards [hu.eventually (eventually_ge_atTop (log 8+|C-T|)),eventually_gt_atTop 0]
    with n hn hn'
  intro m
  have ha₀ := ha.1
  have hm : (m:ℝ) ≤ n*a := Nat.floor_le (by positivity)
  have hm' : m < n := Nat.cast_lt (α:=ℝ) |>.mp
    (hm.trans_lt (mul_lt_of_lt_one_right (by positivity) ha.2))
  obtain ⟨hl,hl'⟩ := rate_count hT (Nat.sub_pos_of_lt hm')
  refine ⟨hl,(mul_le_mul_of_nonneg_left hl' (exp_pos _).le).trans ?_⟩
  have hf := (straight_rounding (m:=m) (n:=n) ⟨ha.1,ha.2.le⟩ rfl C T).2
  have he : exp (log 8 + (m*C+(n-m:ℕ)*T)) ≤ exp (n*R) := by
    apply exp_le_exp.mpr
    change log 8+|C-T| ≤ (n:ℝ)*(R-(a*C+(1-a)*T)) at hn
    linarith only [hn,hf]
  rw [exp_add,exp_log (by norm_num),exp_add] at he
  have hx : exp (n*R) ≤ (rateMessages R n:ℝ) := Nat.le_ceil _
  linarith only [he,hx]

theorem long_suffix (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q ≤ 1/2)
    (hT : 0 < T) (hS : upperExponent p q (rateMessages T) < S) :
    ∃ C : ℝ, ∀ l : ℕ, -log (noisyMinError p q l (rateMessages T l)) ≤ l*S+C := by
  let f := fun l => -log (noisyMinError p q l (rateMessages T l)) - l*S
  have hb := (closed_bounded hp ⟨hq.1.le,hq.2⟩ (eventually_rate_two hT)).2
  have he : ∀ᶠ l in atTop, blockExponent p q l (rateMessages T l) < S :=
    eventually_lt_of_limsup_lt hS hb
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

theorem long_block_log (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q ≤ 1/2) {L : ℕ} (hL : 2 ≤ L)
    {M : ℕ} (_hM : 2 ≤ M) {m l : ℕ} {C D : ℝ}
    (hs : -log (noisyMinError p q l L) ≤ l*S+C)
    (he : noisyMinError p q l L/2 * exp (-(m:ℝ)*D) ≤ noisyMinError p q (m+l) M) :
    -log (noisyMinError p q (m+l) M) ≤ m*D + l*S + C + log 2 := by
  have hp' := hp.1
  have hq' := hq.1
  have hh : 0 < noisyMinError p q l L :=
    lt_of_lt_of_le (by positivity) (closed_path hp ⟨hq.1.le,hq.2⟩ hL)
  have h := log_le_log (by positivity) he
  rw [log_mul (by positivity) (exp_pos _).ne',log_div hh.ne' (by norm_num),log_exp] at h
  linarith

theorem long_tilt (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q ≤ 1/2) (hT : 0 < T)
    (ha : 0 < a ∧ a < 1) (hR : 0 < R) (ht : 0 < t ∧ t < 1)
    (he : 0 < ε) (hl : 0 < t-ε) (hu : t+ε < 1)
    (hc : a*likelihoodBudget t (1/2) ε+(1-a)*T < R)
    (hS : upperExponent p q (rateMessages T) < S) :
    upperExponent p q (rateMessages R) ≤ a*likelihoodBudget t p ε+(1-a)*S := by
  let D := likelihoodBudget t p ε
  let U := a*D+(1-a)*S
  obtain ⟨C,hC⟩ := long_suffix hp hq hT hS
  let V := C+log 2+|D-S|
  let f := fun n : ℕ => blockExponent p q n (rateMessages R n)
  have hb : ∀ᶠ n in atTop, 0 ≤ f n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (closed_block hp ⟨hq.1.le,hq.2⟩ (rate_count hR hn).1 hn).1
  have hv : Tendsto (fun n : ℕ => U+V/n) atTop (𝓝 U) := by
    simpa using (tendsto_const_nhds (x:=U)).add
      ((tendsto_const_nhds (x:=V)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have h : ∀ᶠ n in atTop, f n ≤ U+V/n := by
    filter_upwards [eventually_gt_atTop 0,long_count ha hT hc,
      straight_prefix_tail ha.1 he] with n hn h₁ h₂
    let m := ⌊(n:ℝ)*a⌋₊
    obtain ⟨hm,h₃⟩ := straight_rounding (m:=m) (n:=n) ⟨ha.1,ha.2.le⟩ rfl D S
    have hM := (rate_count hR hn).1
    have h₄ := long_list_straight (m:=m) (l:=n-m) (M:=rateMessages R n) hp ht hq h₁.1 he hl hu
      (by omega) h₁.2 h₂
    have h₅ := long_block_log hp hq h₁.1 hM (hC _) h₄
    rw [Nat.add_sub_of_le hm] at h₅
    have hn' : 0 < (n:ℝ) := by positivity
    unfold f blockExponent
    rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
    unfold V U D at *
    linarith only [h₃,h₅]
  exact (limsup_le_limsup h (IsCoboundedUnder.of_frequently_ge hb.frequently)
    hv.isBoundedUnder_le).trans_eq hv.limsup_eq

theorem long_inside (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q ≤ 1/2) (hT : 0 < T)
    (ha : 0 < a ∧ a < 1) (hR : 0 < R) (ht : 0 < t ∧ t < 1)
    (hc : a*gvRate t+(1-a)*T < R) :
    upperExponent p q (rateMessages R) ≤ a*bernCost t p+(1-a)*upperExponent p q (rateMessages T) := by
  let U := upperExponent p q (rateMessages T)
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
  filter_upwards [self_mem_nhdsWithin,hi,hh.eventually (gt_mem_nhds (show a*gvRate t < R-(1-a)*T by linarith))] with ε hε he' hε'
  obtain ⟨hl,hu⟩ := lt_min_iff.mp (show ε < min t (1-t) from he')
  exact long_tilt hp hq hT ha hR ht hε (sub_pos.mpr hl) (by linarith) (lt_sub_iff_add_lt.mp hε')
    (lt_add_of_pos_right U hε)

end
open Lean Elab Command in
run_cmd do
  for result in #[``long_count,``long_suffix,``long_block_log,``long_tilt,``long_inside] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
