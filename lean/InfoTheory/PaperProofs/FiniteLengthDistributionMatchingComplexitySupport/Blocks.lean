module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.RateLaws

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.HSPMComplete
open Finset Real Filter Topology
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open scoped Classical

variable {M n k m l : ℕ} {P : Fin M → ℝ}

def concat (α : Type) (n m : ℕ) : ((Fin n → α) × (Fin m → α)) ≃ (Fin (n+m) → α) :=
  { toFun := fun p => Fin.append p.1 p.2
    invFun := fun z => (fun i => z (Fin.castAdd m i), fun i => z (Fin.natAdd n i))
    left_inv := by rintro ⟨x,y⟩; simp
    right_inv := by
      intro z
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }

def tensor (Q : (Fin n → Fin M) → ℝ) (R : (Fin m → Fin M) → ℝ)
    (x : Fin (n+m) → Fin M) :=
  let z := (concat _ n m).symm x
  Q z.1 * R z.2

variable {Q : (Fin n → Fin M) → ℝ} {R : (Fin m → Fin M) → ℝ}

theorem tensor_sum (hq : ∑ x, Q x = 1) (hr : ∑ y, R y = 1) :
    ∑ z, tensor Q R z = 1 := by
  rw [← Equiv.sum_comp (concat _ n m), Fintype.sum_prod_type]
  simp only [tensor, Equiv.symm_apply_apply,← mul_sum,hr,mul_one,hq]

theorem tensor_decode (hq : Decodes Q k) (hr : Decodes R l) :
    Decodes (tensor Q R) (k+l) := by
  obtain ⟨f,hf⟩ := hq
  obtain ⟨g,hg⟩ := hr
  let dec (z : Fin (n+m) → Fin M) :=
    let p := (concat _ n m).symm z
    concat Bool k l (f p.1, g p.2)
  refine ⟨dec,fun u => ?_⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := (concat Bool k l).surjective u
  rw [← Equiv.sum_comp (concat _ n m), Fintype.sum_prod_type]
  calc
    _ = (∑ x, if f x=a then Q x else 0) * (∑ y, if g y=b then R y else 0) := by
      rw [sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : f x = a <;> by_cases h' : g y = b <;> simp [dec,tensor,h,h']
    _ = _ := by rw [hf,hg,pow_add,div_mul_div_comm,one_mul]

theorem tensor_kl (hp : ∀ a, 0 < P a) (hq : ∑ x, Q x = 1) (hr : ∑ y, R y = 1) :
    kl (tensor Q R) (joint P (n+m)) = kl Q (joint P n) + kl R (joint P m) := by
  have hj (x : Fin n → Fin M) (y : Fin m → Fin M) :
      joint P (n+m) (concat _ n m (x,y)) = joint P n x * joint P m y := by
    change joint P (n+m) (Fin.append x y) = _
    unfold joint
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  unfold kl
  rw [← Equiv.sum_comp (concat _ n m), Fintype.sum_prod_type]
  calc
    _ = ∑ x, ∑ y, ((Q x * logb 2 (Q x / joint P n x))*R y +
        Q x * (R y * logb 2 (R y / joint P m y))) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [tensor,Equiv.symm_apply_apply,hj]
      by_cases h : Q x = 0
      · simp [h]
      by_cases h' : R y = 0
      · simp [h']
      rw [← div_mul_div_comm, logb_mul (div_ne_zero h (joint_pos hp _ _).ne')
        (div_ne_zero h' (joint_pos hp _ _).ne')]
      ring
    _ = _ := by
      simp only [sum_add_distrib,← mul_sum,← sum_mul,hq,hr,mul_one,one_mul]

def Performance (P : Fin M → ℝ) (n : ℕ) (D L : ℝ) :=
  ∃ (k : ℕ) (Q : (Fin n → Fin M) → ℝ),
    BitLaw Q k ∧ (∀ x, 0 ≤ Q x) ∧ ∑ x, Q x = 1 ∧
    kl Q (joint P n) ≤ D ∧ n*entropy P-k ≤ L

theorem Performance.add (hp : ∀ a, 0 < P a) {D E L K : ℝ}
    (h : Performance P n D L) (g : Performance P m E K) :
    Performance P (n+m) (D+E) (L+K) := by
  obtain ⟨k,Q,hq,hq₀,hqs,hqk,hql⟩ := h
  obtain ⟨l,R,hr,hr₀,hrs,hrk,hrl⟩ := g
  refine ⟨k+l,tensor Q R,⟨tensor_decode hq.1 hr.1,fun _ => (hq.2 _).mul (hr.2 _)⟩,
    fun _ => mul_nonneg (hq₀ _) (hr₀ _),
    tensor_sum hqs hrs, ?_, ?_⟩
  · rw [tensor_kl hp hqs hrs]
    exact add_le_add hqk hrk
  · push_cast
    linarith

theorem Performance.mono {D E L K : ℝ}
    (h : Performance P n D L) (hd : D ≤ E) (hl : L ≤ K) : Performance P n E K := by
  obtain ⟨k,Q,hq,hq₀,hqs,hqk,hql⟩ := h
  exact ⟨k,Q,hq,hq₀,hqs,hqk.trans hd,hql.trans hl⟩

theorem concatenate (hp : ∀ a, 0 < P a) {b : ℕ} (hb : 0 < b) (hbn : b ≤ n)
    {D L : ℝ} (h : ∀ m : ℕ, b ≤ m → m < 2*b → m ≤ n → Performance P m D L) :
    Performance P n (((n/b : ℕ):ℝ)*D) (((n/b : ℕ):ℝ)*L) := by
  have hn : 1 ≤ n/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa)
  have hn' := Nat.div_add_mod n b
  have hr := Nat.mod_lt n hb
  have he : (n/b - 1)*b+(b+n%b) = n := by
    rw [Nat.sub_mul,one_mul, mul_comm (n/b) b]
    have h₀ := Nat.mul_le_mul_left b hn
    omega
  have ht : b+n%b ≤ n := by omega
  have h₁ := h b le_rfl (by omega) hbn
  have h₂ := h (b+n%b) (by omega) (by omega) ht
  have hh (r : ℕ) : Performance P (r*b+(b+n%b)) ((r+1:ℝ)*D) ((r+1:ℝ)*L) := by
    induction r with
    | zero => simpa
    | succ r ih =>
      rw [Nat.succ_mul, add_right_comm]
      simpa only [Nat.cast_succ, add_mul, one_mul, add_assoc] using ih.add hp h₁
  have hh' := hh (n/b-1)
  rw [he,← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at hh'
  exact hh'

theorem block_tail (hp : ∀ a, 0 < P a) (hs : ∑ a, P a = 1) :
    ∃ W : ℝ, 0 < W ∧ ∀ n m : ℕ, 1 ≤ n → 0 < m → log n ≤ m →
    lowProb P m (m*entropy P-W*√(m*log n)) ≤ (n:ℝ)^(-(2:ℝ)) := by
  let D := (∑ i, |entropy P-info P i|)+1
  have hD : 0 < D := by unfold D; positivity
  let Y (i) := (entropy P-info P i)/D
  have hy (i) : |Y i| ≤ 1 := by
    unfold Y
    rw [abs_div,abs_of_pos hD,div_le_one hD]
    exact (single_le_sum (f := fun a => |entropy P-info P a|) (fun _ _ => abs_nonneg _)
      (mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  have hm : ∑ i, P i*Y i = 0 := by
    simp only [Y,← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,← sum_mul,hs]
    simp [entropy]
  refine ⟨3*D,by positivity,?_⟩
  intro n m hn hm' hl
  have hl' := log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let t := √(log n/m)
  have ht : 0 ≤ t := sqrt_nonneg _
  have ht' : t ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num, by
    rw [one_pow]; exact (div_le_one (by positivity)).mpr hl⟩
  have he : √(m*log n) = t*m := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    unfold t
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    field_simp
  have htail := HSPM.tail hp hs hy hm ht ht' m (3*√(m*log n))
  have hr : (m:ℝ)*t^2 = log n := by
    unfold t
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  have ha : (m:ℝ)*t^2-t*(3*√(m*log n)) = log n*(-2) := by
    rw [he]
    linarith
  rw [ha, ← rpow_def_of_pos hn'] at htail
  apply le_trans _ htail
  unfold lowProb
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => (joint_pos hp _ _).le)
  intro x hx
  have hx' := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [total,Y,← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  rw [lt_div_iff₀ hD]
  unfold total at hx'
  linarith

def blockSize (n : ℕ) := 2 ^ ⌊√(logb 2 n)⌋₊

theorem block_size : ∀ᶠ n : ℕ in atTop, blockSize n ≤ n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 1 ≤ logb 2 n := by
    rw [logb, le_div_iff₀ (log_pos (by norm_num)),one_mul]
    exact log_le_log (by norm_num) hn'
  have he := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    ((Nat.floor_le (sqrt_nonneg (logb 2 n))).trans (sqrt_le_self_iff.mpr (Or.inr h)))
  rw [rpow_natCast, rpow_logb (by norm_num) (by norm_num) (by positivity)] at he
  unfold blockSize
  exact_mod_cast he

theorem block_large (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C*log n < blockSize n := by
  let j (n : ℕ) := ⌊√(logb 2 n)⌋₊
  have hj : Tendsto j atTop atTop := tendsto_nat_floor_atTop.comp
    (tendsto_sqrt_atTop.comp log_n_large)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).comp hj
  filter_upwards [hj.eventually (eventually_ge_atTop 1),
    (ht.const_mul (4*C*log 2)).eventually
      (gt_mem_nhds (by norm_num : 4*C*log 2*0 < 1))] with n hn hh
  have h₁ : 1 ≤ (j n:ℝ) := by exact_mod_cast hn
  have h₂ : √(logb 2 n) < j n + (1:ℝ) := Nat.lt_floor_add_one _
  have h₃ : logb 2 n ≤ 4*(j n:ℝ)^2 := by
    have h₄ := Real.sq_sqrt' (x := logb 2 n)
    nlinarith [le_max_left (logb 2 n) 0,sqrt_nonneg (logb 2 n)]
  rw [logb,div_le_iff₀ (log_pos (by norm_num))] at h₃
  change 4*C*log 2*((j n:ℝ)^2/2^j n) < 1 at hh
  rw [← mul_div_assoc, div_lt_one (by positivity)] at hh
  change C * log n < ((2^j n:ℕ):ℝ)
  push_cast
  linarith [mul_le_mul_of_nonneg_left h₃ hC.le]

/-- For a global length n and local length m use α = 2 log n / log m.
Then m^(-α) = n^(-2) exactly, while the total precision overhead is
only logarithmic in the global length. -/
theorem global_precision (M : ℕ) (hm : 4 ≤ m) (hmn : m ≤ n) :
    let α := 2*log n/log m
    0 < α ∧ (m:ℝ)^(-α) = (n:ℝ)^(-(2:ℝ)) ∧
    α*log m = 2*log n ∧
    slack M α * logb 2 m ≤ ((12*M+6)/log 2)*log n := by
  intro α
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hl := log_pos (by linarith : 1 < (m:ℝ))
  have hle := log_le_log (by linarith) hmn'
  have hn' : (0:ℝ) < n := by linarith
  have h : α*log m = 2*log n := div_mul_cancel₀ _ hl.ne'
  refine ⟨div_pos (by linarith) hl,?_,h,?_⟩
  · rw [rpow_def_of_pos (by positivity),rpow_def_of_pos hn']
    congr 1
    linarith
  · rw [logb,← mul_div_assoc,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (log_pos (by norm_num)).le
    unfold slack
    linarith [congrArg (fun x : ℝ => x*M) h,mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg M)]

set_option maxHeartbeats 2800000 in
theorem per_block (hp : ∀ a, 0 < P a) (hs : ∑ a, P a = 1) (hv : 0 < dispersion P) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, blockSize n ≤ m → m ≤ n →
      Performance P m (K/(n:ℝ)^2) (L*√(m*log n)) := by
  obtain ⟨C,p,hC,hp₀,hspec⟩ := spectral_uniform hp hs
  obtain ⟨W,hW,hW'⟩ := block_tail hp hs
  let B : ℝ := 2*M+2
  have hb : 0 < B := by unfold B;positivity
  let H := entropy P
  have hH : 0 < H := entropy_pos hp hs hv
  let S : ℝ := (12*M+6)/log 2
  have hS : 0 < S := by unfold S; positivity
  have hsum : 0 < W+S := by positivity
  obtain ⟨K,hK,hkl⟩ := vanishing_charge (by norm_num : (0:ℝ)<2) hb hC M
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨K,W+S+1,hK,by positivity,?_⟩
  filter_upwards [hkl,large_log,eventually_ge_atTop 1,block_large 4 (by norm_num),
    block_large (8/p^2) (by positivity),block_large (2*M/p+1) (by positivity),
    block_large ((W+S)^2/H^2) (by positivity),
    (ht.const_mul B).eventually (gt_mem_nhds (by norm_num : B*0 < 1))]
      with n hkl' hl hn h₁ h₂ h₃ h₄ h₅
  intro m hm hmn
  have hh : (blockSize n:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : 4 ≤ m := by exact_mod_cast (show (4:ℝ) ≤ m by linarith)
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨ha,he,hα,hw⟩ := global_precision M hm' hmn
  let α := 2*log n/log m
  have hj : log n ≤ m := by linarith
  have hl₀ : 0 < log n := by linarith
  have hq : 4*α*(log m/m) < p^2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hm₀, mul_assoc, hα]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at h₂
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg p)]
  have ht' : α*(log m/m) < 1 := by
    rw [← mul_div_assoc,hα,div_lt_iff₀ hm₀]
    linarith
  have hu : 2*M/p ≤ (m:ℝ) := by
    linarith [le_mul_of_one_le_right (show 0 ≤ 2*M/p+1 by positivity) hl]
  let r := √(m*log n)
  have hr₀ : 0 ≤ r := sqrt_nonneg _
  have hr : log n ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hpos : 0 ≤ m*H-(W+S)*r := by
    rw [sub_nonneg]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,show r^2 = m*log n from sq_sqrt (by positivity)]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at h₄
    have h₆ : (W+S)^2*log n ≤ m*H^2 := by
      linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg H)]
    linarith [mul_le_mul_of_nonneg_right h₆ hm₀.le]
  let k := ⌊m*H-(W+S)*r⌋₊
  let T := m*H-W*r
  have hk : k+slack M α*logb 2 m ≤ T := by
    change slack M α*logb 2 m ≤ S*log n at hw
    have h₆ : (k:ℝ) ≤ m*H-(W+S)*r := Nat.floor_le hpos
    unfold T
    linarith [mul_le_mul_of_nonneg_left hr hS.le]
  let A := 1-B*(n:ℝ)^(-(2:ℝ))
  have hA : 0 < A := sub_pos.mpr h₅
  have htail : A+lowProb P m T+(2*M+1)*(m:ℝ)^(-α) ≤ 1 := by
    have h₆ : lowProb P m T ≤ (n:ℝ)^(-(2:ℝ)) := hW' n m hn (by omega) hj
    rw [he]
    unfold A B
    linarith
  obtain ⟨Q,hd,hp',hs',hk',_⟩ := hspec m α ha hq ht' hu hm' T A k 2 hk hA htail
  refine ⟨k,Q,hd,hp',hs',?_,?_⟩
  · have hu' := hkl' m hmn _ (by positivity) he.le
    rw [show K*(n:ℝ)^(-(2:ℝ)) = K/(n:ℝ)^2 by rw [rpow_neg (by positivity),rpow_two,div_eq_mul_inv]] at hu'
    exact hk'.trans hu'
  · have h₆ : m*H-(W+S)*r < (k:ℝ)+1 := Nat.lt_floor_add_one _
    change m*H-k ≤ (W+S+1)*r
    linarith

theorem block_loss {b : ℕ} (hb : 0 < b) (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) :
    ((n/b:ℕ):ℝ)*(C*√(2*b*log n)) ≤ n*(2*C)*√(log n/b) := by
  have hl := log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ))
  have hb' : (0:ℝ) < b := by positivity
  have he : √(2*b*log n) ≤ 2*b*√(log n/b) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    field_simp
    nlinarith
  have h := Nat.div_mul_le_self n b
  have hm : ((n/b:ℕ):ℝ)*b ≤ n := by exact_mod_cast h
  calc
    _ ≤ ((n/b:ℕ):ℝ)*(C*(2*b*√(log n/b))) := by gcongr
    _ = (((n/b:ℕ):ℝ)*b)*(2*C)*√(log n/b) := by ring
    _ ≤ _ := by gcongr

/-- Statistical Block-HSPM result. Tensor the laws of all actual block
lengths, including the longer last block. The decoder outputs are exactly
uniform on the concatenated bit space. -/
theorem block_rate (hp : ∀ a, 0 < P a) (hs : ∑ a, P a = 1) (hv : 0 < dispersion P) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      Performance P n (K/(n*blockSize n:ℝ))
        (n * (L * √(log n) * (2:ℝ)^(-√(logb 2 n)/2))) := by
  obtain ⟨K,C,hK,hC,h⟩ := per_block hp hs hv
  refine ⟨K,√2*(2*C),hK,by positivity,?_⟩
  filter_upwards [h,block_size,eventually_ge_atTop 2] with n h₀ h₁ hn
  have hb : 0 < blockSize n := by unfold blockSize; positivity
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ht : Performance P n (((n/blockSize n:ℕ):ℝ)*(K/(n:ℝ)^2))
      (((n/blockSize n:ℕ):ℝ)*(C*√(2*blockSize n*log n))) := by
    apply concatenate hp hb h₁
    intro m hm hm' hmn
    apply (h₀ m hm hmn).mono le_rfl
    have h₂ : (m:ℝ) ≤ 2*blockSize n := by exact_mod_cast hm'.le
    gcongr
  apply ht.mono (block_hspm_kl_rate (by omega) hb hK.le)
  apply (block_loss hb (by omega : 1 ≤ n) hC).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (block_hspm_rate_loss_scaling hn (by positivity : 0 ≤ 2*C)) (by positivity)

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.HSPMComplete
