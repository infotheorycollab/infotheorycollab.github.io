module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Huffman
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Real Finset

variable {k n : ℕ} {α β : Type*}
open Filter Topology InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite

theorem tangency (x : ℝ) :
    0 ≤ 1/log 2+(2:ℝ)^x*(x-1/log 2) ∧
    (x ≠ 0 → 0 < 1/log 2+(2:ℝ)^x*(x-1/log 2)) := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have he : (1/log 2+(2:ℝ)^x*(x-1/log 2))*(log 2*exp (-(log 2*x))) =
      exp (-(log 2*x)) - (-(log 2*x)+1) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_neg]
    field_simp
    ring
  constructor
  · have h₁ := add_one_le_exp (-(log 2*x))
    exact nonneg_of_mul_nonneg_left (he.symm ▸ sub_nonneg.mpr h₁) (by positivity)
  intro hx
  have h₁ := add_one_lt_exp (by exact neg_ne_zero.mpr (mul_ne_zero h.ne' hx) :
    -(log 2*x) ≠ 0)
  exact pos_of_mul_pos_left (he.symm ▸ sub_pos.mpr h₁) (by positivity)

theorem strict_optimal {α : Type*} [Fintype α] {P : α → ℝ}
    (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (h : NonArithmetic (info P)) (hn : 0 < n) : 0 < optimal (joint P n) := by
  obtain ⟨p,hp₀,_,hm⟩ := max_atom hp hs h
  apply lt_of_lt_of_le _ ((sandwich (joint_pos hp n) (joint_sum hs n)
    (by positivity : (0:ℝ) ≤ p^n) (hm n)).1 (1/log 2-1))
  let Q := joint P n
  let d (x : Fin n → α) := phase (Q x)-best (phase (Q x)) (1/log 2)
  have he : objective Q (1/log 2-1) =
      ∑ x, Q x*(1/log 2+(2:ℝ)^d x*(d x-1/log 2)) := by
    simp only [objective,show 1+(1/log 2-1)=1/log 2 by ring,phi,cost,d,mul_add,
      sum_add_distrib,← sum_mul,show ∑ x, Q x = 1 from joint_sum hs n,one_mul]
  rw [he]
  apply sum_pos'
  · exact fun i _ => mul_nonneg (joint_pos hp n i).le (tangency _).1
  have hh : ∃ x, d x ≠ 0 := by
    by_contra! hv
    obtain ⟨i,j,hij⟩ := h n (by exact_mod_cast hn.ne')
    have h₀ (y : α) : ∃ k : ℤ, n*info P y = (k:ℝ) := by
      let x : Fin n → α := fun _ => y
      refine ⟨best (phase (Q x)) (1/log 2) + ⌊-logb 2 (Q x)⌋,?_⟩
      have h₁ := hv x
      unfold d at h₁
      have h₂ : -logb 2 (Q x) = n*info P y := by
        rw [show -logb 2 (Q x) = total (info P) n x from info_joint hp n x]
        simp [total,x]
      rw [Int.cast_add]
      unfold phase Int.fract at *
      linarith
    obtain ⟨a,ha⟩ := h₀ i
    obtain ⟨b,hb⟩ := h₀ j
    exact hij ⟨a-b,by push_cast;linarith⟩
  obtain ⟨x,hx⟩ := hh
  exact ⟨x,mem_univ _,mul_pos (joint_pos hp n x) ((tangency _).2 hx)⟩

theorem reverse_pos : 0 < reverse := by
  unfold reverse
  apply logb_pos (by norm_num)
  rw [one_lt_div (exp_pos _)]
  linarith [log_two_gt_d9,exp_one_lt_d9]

theorem floor_cost {n b : ℕ} {d B : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (h : (n/b:ℕ)*d ≤ B) : d*n ≤ b*(B+d) := by
  have ht : (n:ℝ) ≤ b*(((n/b:ℕ):ℝ)+1) := by
    exact_mod_cast (by
      rw [mul_add,mul_one]
      have := Nat.mod_lt n hb
      have := Nat.mod_add_div n b
      omega : n ≤ b*(n/b+1))
  apply le_trans (mul_le_mul_of_nonneg_left ht hd)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_left h d) (by positivity))
  exact le_of_eq (by ring)

theorem grow {D : ℕ → ℝ} (hD : ∀ n, 0 < n → 0 < D n)
    (b : ℕ → ℕ) (c : ℝ)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ (n/b n:ℕ)*D (b n) ≤ c*logb 2 n) :
    Tendsto b atTop atTop := by
  have he (k : ℕ) : ∀ᶠ n in atTop, b n ≠ k := by
    by_cases h : k=0
    · filter_upwards [hb] with n hn
      exact h.symm ▸ hn.1.ne'
    have ht : Tendsto (fun n : ℕ => (k:ℝ)*(c*logb 2 n+D k)/n) atTop (𝓝 0) := by
      have h₁ := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (c/log 2)
      have h₂ := tendsto_const_nhds (x := D k) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      convert (h₁.add h₂).const_mul (k:ℝ) using 1
      · ext n
        simp only [Function.comp_apply,id_eq,logb]
        ring
      simp
    filter_upwards [hb,ht.eventually (gt_mem_nhds (hD k (by omega))),eventually_gt_atTop 0]
      with n hn he hn'
    intro hh
    rw [hh] at hn
    exact (not_lt_of_ge (floor_cost hn.1 (hD k hn.1).le hn.2))
      ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp he)
  rw [tendsto_atTop]
  intro k
  induction k with
  | zero => exact Eventually.of_forall (fun _ => Nat.zero_le _)
  | succ k ih =>
    filter_upwards [ih,he k] with n hn hne
    omega

/-- Any strict relaxation of the leading constant holds eventually, even for
irregular blocklength schedules. The hypothesis charges only complete blocks. -/
theorem block_barrier [Fintype α] {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (h : NonArithmetic (info P)) (b : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ (n/b n:ℕ)*optimal (joint P (b n)) ≤ c*logb 2 n)
    {d : ℝ} (hd : d < reverse) : ∀ᶠ n in atTop, d*n ≤ b n*(c*logb 2 n) := by
  have hg := grow (D := fun n => optimal (joint P n)) (fun _ => strict_optimal hp hs h) b c hb
  obtain ⟨e,he,he'⟩ := exists_between (max_lt hd reverse_pos)
  have he₀ : 0 < e := lt_of_le_of_lt (le_max_right _ _) he
  have he₁ : d < e := lt_of_le_of_lt (le_max_left _ _) he
  have ht := ((nonarithmetic_limit hp hs h).comp hg).eventually (lt_mem_nhds he')
  have ht' := ((tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  filter_upwards [hb,ht,ht'.eventually (eventually_ge_atTop (max 1 (d*e/(e-d))))]
    with n hn he₂ he₃
  let B := c*logb 2 n
  have hB : 1 ≤ B := le_trans (le_max_left _ _) he₃
  have hD : d*e ≤ B*(e-d) := (div_le_iff₀ (by linarith)).mp ((le_max_right _ _).trans he₃)
  have hj := floor_cost hn.1 he₀.le
    ((mul_le_mul_of_nonneg_left he₂.le (by positivity)).trans hn.2)
  change e*n ≤ b n*(B+e) at hj
  apply le_of_mul_le_mul_right _ (by linarith : 0 < B+e)
  calc
    _ = (n:ℝ)*(d*(B+e)) := by ring
    _ ≤ n*(B*e) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = B*(e*n) := by ring
    _ ≤ B*((b n:ℝ)*(B+e)) := mul_le_mul_of_nonneg_left hj (by linarith)
    _ = b n*(c*logb 2 n)*(B+e) := by unfold B;ring

theorem additive [Fintype α] {P Q : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, Q x = 1)
    (n : ℕ) : divergence (joint Q n) (joint P n) = n*divergence Q P := by
  let g x := logb 2 (Q x / P x)
  have he (x : Fin n → α) : joint Q n x*logb 2 (joint Q n x/joint P n x) =
      ∑ i, joint Q n x * g (x i) := by
    rw [← mul_sum]
    by_cases h : joint Q n x = 0
    · rw [h,zero_mul,zero_mul]
    have hq : ∀ i ∈ univ, Q (x i) ≠ 0 := fun i hi hz =>
      h (prod_eq_zero hi hz)
    rw [joint,joint,← prod_div_distrib, logb_prod _ _
      (fun i hi => div_ne_zero (hq i hi) (hp _).ne')]
  have h₀ (i : Fin n) : ∑ x, joint Q n x * g (x i) = divergence Q P := by
    let f (j : Fin n) (x : α) := Q x * (if j=i then g x else 1)
    have h₁ (x : Fin n → α) : joint Q n x*g (x i) = ∏ j, f j (x j) := by
      unfold joint f;rw [prod_mul_distrib];simp
    simp_rw [h₁]
    rw [← Fintype.prod_sum]
    rw [prod_eq_single i]
    · simp [divergence,f,g]
    · intro j _ h
      simp [f,h,hs]
    simp
  rw [divergence]
  simp_rw [he]
  rw [sum_comm]
  simp [h₀]

theorem optimal_le [Fintype α] {P : α → ℝ} (hp : ∀ x, 0 < P x)
    (l : α → Option ℕ) (hl : ∑ x, mass (l x) = 1) :
    optimal P ≤ divergence (mass ∘ l) P := by
  unfold optimal;refine csInf_le ?_ ⟨l,hl,rfl⟩
  refine ⟨objective P 0,?_⟩
  rintro d ⟨m,hm,rfl⟩
  exact kraft_dual P hp m hm (1+0)

theorem independent_blocks [Fintype α] {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ x, P x = 1)
    (h : NonArithmetic (info P)) (b : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (l : ∀ n, (Fin (b n) → α) → Option ℕ)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ ∑ x, mass (l n x) = 1 ∧
      divergence (joint (mass ∘ l n) (n/b n)) (joint (joint P (b n)) (n/b n)) ≤ c*logb 2 n)
    {d : ℝ} (hd : d < reverse) : ∀ᶠ n in atTop, d*n ≤ b n*(c*logb 2 n) := by
  apply block_barrier hp hs h b c hc _ hd
  filter_upwards [hb] with n hn
  obtain ⟨h₀,h₁,h₂⟩ := hn
  rw [additive (joint_pos hp _) (show ∑ x, (mass ∘ l n) x = 1 from h₁)] at h₂
  exact ⟨h₀,(mul_le_mul_of_nonneg_left (optimal_le (joint_pos hp _) _ h₁)
    (by positivity)).trans h₂⟩

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
open Real Finset

variable {k n : ℕ} {α β : Type*}
open Filter Topology InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite

/-- One leaf labelled x at depth d when the corresponding binary digit is one. -/
def digit (L a d : ℕ) := a/2^(L-d)%2
def meanDepth [Fintype α] (L : ℕ) (w : α → ℕ) :=
  ∑ i ∈ range L, (i+1:ℝ)*(∑ x, (digit L (w x) (i+1):ℝ))/2^(i+1)
def InjectiveTree (L : ℕ) (w : α → ℕ) :=
  ∀ x i j, i ∈ Icc 1 L → j ∈ Icc 1 L → digit L (w x) i = 1 → digit L (w x) j = 1 → i=j

theorem digits {a b L d : ℕ} (he : a+b=2^L) (ha : a%2=1) (hd : 1 ≤ d) (hu : d < L) :
    digit L a d + digit L b d = 1 := by
  let t := 2^(L-d)
  have ht : 0 < t := by unfold t;positivity
  have hm : 0 < a%t := by
    by_contra! h
    have hh := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero h)
    have h₂ : 2 ∣ t := dvd_pow_self 2 (by omega)
    have := Nat.mod_eq_zero_of_dvd (h₂.trans hh)
    omega
  have h₁ : a+b=2^d*t := by rw [he,show t=2^(L-d) from rfl,←pow_add,Nat.add_sub_of_le hu.le]
  have h₂ : a/t+b/t+1=2^d := by
    have hv : t*(a/t+b/t)+(a%t+b%t)=2^d*t := by
      rw [mul_add,←h₁]
      linarith [Nat.div_add_mod a t,Nat.div_add_mod b t]
    have hx := Nat.mod_lt a ht
    have hy := Nat.mod_lt b ht
    apply le_antisymm
    · by_contra! h
      have hh := Nat.mul_le_mul_left t (show 2^d ≤ a/t+b/t by omega)
      rw [mul_comm t (2^d)] at hh;omega
    by_contra! h
    have hh := Nat.mul_le_mul_left t (show a/t+b/t+2 ≤ 2^d by omega)
    nlinarith
  have h₃ := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : d ≠ 0))
  change a/t%2 + b/t%2 = 1
  omega

theorem depth_sum (L : ℕ) :
    (∑ i ∈ range L, (i+1:ℝ)/2^(i+1)) = 2-((L:ℝ)+2)/2^L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring

theorem binary_ddg {a b L : ℕ} (hL : 2 ≤ L) (he : a+b=2^L) (ha : a%2=1) :
    meanDepth L (fun i : Bool => if i then a else b) = 2-1/(2:ℝ)^(L-1) ∧
    1 < meanDepth L (fun i : Bool => if i then a else b) ∧
    ¬ InjectiveTree L (fun i : Bool => if i then a else b) := by
  have hb : b%2=1 := by
    have := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : L ≠ 0))
    omega
  have hd (x : ℕ) : digit L x L = x%2 := by simp [digit]
  let w (i : Bool) := if i then a else b
  have h : meanDepth L w = 2-1/(2:ℝ)^(L-1) := by
    unfold meanDepth
    conv_lhs => arg 1;rw [← Nat.sub_add_cancel (by omega : 1 ≤ L)]
    rw [sum_range_succ]
    have he' : (∑ i ∈ range (L-1), (i+1:ℝ)*(∑ x, (digit L (w x) (i+1):ℝ))/2^(i+1)) =
        2-(((L-1:ℕ):ℝ)+2)/2^(L-1) := by
      rw [← depth_sum]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      have ht := digits he ha (by omega : 1 ≤ i+1) (by omega)
      have hv : (digit L a (i+1):ℝ)+digit L b (i+1) = 1 := by exact_mod_cast ht
      simp [w,hv]
    rw [he']
    simp only [Fintype.sum_bool,w,↓reduceIte,Bool.false_eq_true,Nat.sub_add_cancel (by omega : 1 ≤ L),
      hd,ha,hb,Nat.cast_one]
    rw [show (2:ℝ)^L=2^(L-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
    field_simp
    ring
  refine ⟨h,?_,?_⟩
  · rw [h]
    have ht : (1:ℝ) < 2^(L-1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith [one_div_lt_one_div_of_lt (by norm_num) ht]
  intro hinj
  have h₁ := digits he ha le_rfl (by omega : 1 < L)
  have h₂ : 1 ∈ Icc 1 L := by simp;omega
  have h₃ : L ∈ Icc 1 L := by simp;omega
  by_cases h₄ : digit L a 1 = 1
  · exact (by omega : 1 ≠ L) (hinj true _ _ h₂ h₃ h₄ (by simpa [hd]))
  exact (by omega : 1 ≠ L) (hinj false _ _ h₂ h₃ (show digit L b 1 = 1 by omega) (by simpa [hd]))

theorem reconstruction {a L : ℕ} (h : a < 2^L) (d : ℕ) (hd : d ≤ L) :
    (∑ i ∈ range d, (digit L a (i+1):ℝ)/2^(i+1)) = (↑(a/2^(L-d)):ℝ)/2^d := by
  induction d with
  | zero => simp [Nat.div_eq_of_lt h]
  | succ d ih =>
    rw [sum_range_succ,ih (by omega),digit,pow_succ (2:ℝ)]
    have he : a/2^(L-d) = a/2^(L-(d+1))/2 := by
      rw [Nat.div_div_eq_div_mul,←pow_succ,show L-(d+1)+1 = L-d by omega]
    rw [he]
    let k := a/2^(L-(d+1))
    have h₁ : (2:ℝ)*(↑(k/2):ℝ)+↑(k%2)=(k:ℝ) := by exact_mod_cast Nat.div_add_mod k 2
    field_simp
    unfold k at h₁
    linarith

theorem noninjective {L : ℕ} {w : α → ℕ} {x : α} (hp : 0 < w x) (hu : w x < 2^L)
    (h : ∀ d : ℕ, (w x:ℝ)/2^L ≠ 1/2^d) : ¬InjectiveTree L w := by
  intro hinj
  have he := reconstruction hu L le_rfl
  simp only [Nat.sub_self,pow_zero,Nat.div_one] at he
  have hv : ∃ i ∈ range L, digit L (w x) (i+1) ≠ 0 := by
    by_contra! ht
    rw [sum_eq_zero (fun i hi => by rw [ht i hi];simp)] at he
    exact (by positivity : (0:ℝ)<w x/2^L).ne he
  obtain ⟨i,hi,hi'⟩ := hv
  have h₀ {j : ℕ} (hj : digit L (w x) j ≠ 0) : digit L (w x) j=1 := by unfold digit at *;omega
  rw [sum_eq_single_of_mem i hi] at he
  · rw [h₀ hi',Nat.cast_one] at he
    exact h _ he.symm
  intro j hj hne
  have h₁ : digit L (w x) (j+1) = 0 := by
    by_contra hn
    have ht := hinj x _ _ (mem_Icc.mpr ⟨by omega,mem_range.mp hj⟩)
      (mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩) (h₀ hn) (h₀ hi')
    omega
  simp [h₁]

def exampleFour (i : Fin 4) : ℕ := if i=0 then 5 else 1

theorem four_depth : meanDepth 3 exampleFour = 2 ∧ ¬ InjectiveTree 3 exampleFour := by
  constructor
  · norm_num [meanDepth,Fin.sum_univ_four,exampleFour,digit,sum_range_succ]
  exact fun h => (by decide : 1 ≠ 3) (h 0 1 3 (by decide) (by decide) (by decide) (by decide))

theorem four_nonarithmetic : NonArithmetic (info (fun i => (exampleFour i:ℝ)/8)) := by
  intro m hm
  refine ⟨1,0,?_⟩
  rintro ⟨k,hk⟩
  have he : info (fun i => (exampleFour i:ℝ)/8) 1 - info (fun i => (exampleFour i:ℝ)/8) 0 =
      logb 2 5 := by
    norm_num [info,exampleFour,logb_div]
  rw [he] at hk
  have h : 0 < logb 2 5 := logb_pos (by norm_num) (by norm_num)
  have hh : (m.natAbs:ℝ)*logb 2 5 = k.natAbs := by
    simpa [abs_mul,abs_of_pos h] using congrArg (fun x : ℝ => |x|) hk
  have hn : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hx : 0 < k.natAbs := by
    exact_mod_cast (show (0:ℝ) < k.natAbs by rw [←hh]; positivity)
  have hp : (5:ℝ)^m.natAbs = 2^k.natAbs := by
    rw [←rpow_natCast (2:ℝ),←hh,mul_comm, rpow_mul_natCast (by norm_num),
      rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  have h₀ : (5:ℕ)^m.natAbs = 2^k.natAbs := by exact_mod_cast hp
  have h₂ : 2 ∣ 5^m.natAbs := h₀.symm ▸ dvd_pow_self 2 hx.ne'
  exact (by decide : ¬ 2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow h₂)

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Dual
end
