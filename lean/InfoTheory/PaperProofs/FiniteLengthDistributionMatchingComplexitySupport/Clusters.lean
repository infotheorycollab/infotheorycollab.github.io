module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Concentration

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}

theorem avg_add (f g : Bits k → ℝ) :
    avg (fun z => f z + g z) = avg f + avg g := by rw [avg, avg, avg, sum_add_distrib, add_div]

theorem avg_sub (f g : Bits k → ℝ) :
    avg (fun z => f z - g z) = avg f - avg g := by rw [avg, avg, avg, sum_sub_distrib, sub_div]

theorem avg_mul (a : ℝ) (f : Bits k → ℝ) :
    avg (fun z => a * f z) = a * avg f := by rw [avg, avg, ← mul_sum, mul_div_assoc]

theorem avg_sum (I : Finset β) (f : β → Bits k → ℝ) :
    avg (fun z => ∑ i ∈ I, f i z) = ∑ i ∈ I, avg (f i) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem avg_mono {f g : Bits k → ℝ} (h : ∀ u, f u ≤ g u) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

theorem avg_nonneg {f : Bits k → ℝ} (h : ∀ u, 0 ≤ f u) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg (fun x _ => h x)) (by positivity)

theorem avg_congr {f g : Bits k → ℝ} (h : ∀ u, f u = g u) : avg f = avg g := congrArg avg (funext h)

theorem avg_abs (f : Bits k → ℝ) : |avg f| ≤ avg (fun x => |f x|) := by
  rw [avg, avg, abs_div, abs_of_pos (by positivity : (0:ℝ)<2^k)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

def splice (S : Finset (Fin n)) (u v : Fin n → α) (i : Fin n) := if i ∈ S then v i else u i

def swap (S : Finset (Fin n)) : ((Fin n → α) × (Fin n → α)) ≃ ((Fin n → α) × (Fin n → α)) where
  toFun p := (splice S p.1 p.2, splice S p.2 p.1)
  invFun p := (splice S p.1 p.2, splice S p.2 p.1)
  left_inv p := by ext i <;> by_cases hi : i ∈ S <;> simp [splice,hi]
  right_inv p := by ext i <;> by_cases hi : i ∈ S <;> simp [splice,hi]

theorem swap_avg (S : Finset (Fin k)) (F : Bits k → Bits k → ℝ) :
    avg (fun u => avg (fun v => F (splice S u v) (splice S v u))) =
      avg (fun u => avg (F u)) := by
  have h := Equiv.sum_comp (swap (α := Bool) S) (fun p => F p.1 p.2)
  simp only [Fintype.sum_prod_type, swap, Equiv.coe_fn_mk] at h
  unfold avg
  simp_rw [← sum_div, h]

theorem splice_avg (S : Finset (Fin k)) (f : Bits k → ℝ) :
    avg (fun u => avg (fun v => f (splice S u v))) = avg f := by
  simpa only [avg_const] using swap_avg S (fun u _ => f u)

def On (S : Finset (Fin n)) (f : (Fin n → α) → β) :=
  ∀ u v, (∀ j ∈ S, u j = v j) → f u = f v

theorem On.comp {γ : Type*} {S : Finset (Fin n)} {f : (Fin n → α) → β}
    (h : On S f) (g : β → γ) : On S (fun u => g (f u)) :=
  fun u v he => congrArg g (h u v he)

theorem independent {S T : Finset (Fin k)} {f g : Bits k → ℝ}
    (hf : On S f) (hg : On T g) (hd : Disjoint S T) :
    avg (fun u => f u * g u) = avg f * avg g := by
  have h := swap_avg S (fun u v => g u * f v)
  simp_rw [avg_mul] at h
  have eq (u v : Bits k) : g (splice S u v) * f (splice S v u) = f u * g u := by
    rw [hg _ u (fun i hi => by simp [splice, disjoint_right.mp hd hi]),
      hf _ u (fun i hi => by simp [splice, hi]), mul_comm]
  simp_rw [eq, avg_const] at h
  rw [h, avg, ← sum_mul, mul_div_right_comm, ← avg, mul_comm]

theorem joint_swap (P : α → ℝ) (S : Finset (Fin n)) (x y : Fin n → α) :
    joint P n (splice S x y) * joint P n (splice S y x) = joint P n x * joint P n y := by
  rw [joint,joint,joint,joint, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [splice, hi, mul_comm]

variable [Fintype α]

def expect (P : α → ℝ) (f : α → ℝ) := ∑ x, P x * f x

theorem expect_add (P f g : α → ℝ) :
    expect P (fun x => f x + g x) = expect P f + expect P g := by
  simp [expect, mul_add, sum_add_distrib]

theorem expect_mono {P f g : α → ℝ} (hp : ∀ x, 0 ≤ P x) (h : ∀ x, f x ≤ g x) :
    expect P f ≤ expect P g := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x)

theorem expect_mul (P f : α → ℝ) (a : ℝ) : expect P (fun x => a * f x) = a * expect P f := by
  unfold expect
  simp_rw [mul_left_comm (P _) a, ← mul_sum]

theorem expect_one {P : α → ℝ} (hs : ∑ a, P a = 1) :
    expect P (fun _ => 1) = 1 := by simp [expect,hs]

theorem joint_independent {P : α → ℝ} (hs : ∑ x, P x = 1)
    {S T : Finset (Fin n)} {f g : (Fin n → α) → ℝ}
    (hf : On S f) (hg : On T g) (hd : Disjoint S T) :
    expect (joint P n) (fun x => f x * g x) = expect (joint P n) f * expect (joint P n) g := by
  let R := joint P n
  have h := Equiv.sum_comp (swap (α := α) S) (fun p => R p.1 * f p.1 * (R p.2 * g p.2))
  simp only [Fintype.sum_prod_type, swap, Equiv.coe_fn_mk] at h
  have he (x y : Fin n → α) :
      R (splice S x y) * f (splice S x y) * (R (splice S y x) * g (splice S y x)) =
        R x * (R y * (f y * g y)) := by
    rw [hf _ y (fun i hi => by simp [splice, hi]),
      hg _ y (fun i hi => by simp [splice,disjoint_right.mp hd hi]), mul_mul_mul_comm,
      show R (splice S x y) * R (splice S y x) = R x * R y from joint_swap P S x y, mul_assoc]
  have hr : ∑ x, R x = 1 := joint_sum hs n
  simp_rw [he, ← mul_sum, ← sum_mul, hr, one_mul] at h
  exact h

theorem expect_product {P : α → ℝ} (hs : ∑ x, P x = 1) (I : Finset β)
    (S : β → Finset (Fin n)) (f : β → (Fin n → α) → ℝ)
    (hon : ∀ i ∈ I, On (S i) (f i)) (hd : (I : Set β).PairwiseDisjoint S) :
    expect (joint P n) (fun x => ∏ i ∈ I, f i x) =
      ∏ i ∈ I, expect (joint P n) (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [expect_one (joint_sum hs n)]
  | @insert i I hi ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simpa using hi)] at hd
    have hrest (j) (hj : j ∈ I) := hon j (mem_insert_of_mem hj)
    have hprod : On (I.biUnion S) (fun x => ∏ j ∈ I, f j x) := by
      intro x y he
      exact prod_congr rfl fun j hj =>
        hrest j hj x y (fun i hi => he i (mem_biUnion.mpr ⟨j,hj,hi⟩))
    have hdis : Disjoint (S i) (I.biUnion S) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      obtain ⟨r,hr,hjr⟩ := mem_biUnion.mp hj'
      exact Finset.disjoint_left.mp (hd.2 r hr) hj hjr
    simp_rw [prod_insert hi]
    rw [joint_independent hs (hon i (mem_insert_self _ _)) hprod hdis, ih hrest hd.1]

/-- A score allowed to depend on input bits as well as output symbols.
Compensating by A pays for the number of possible heavy assignments. -/
theorem variational {P : α → ℝ} (hp : ∀ x, 0 < P x)
    {f : Bits k → Fin n → α} (hf : Function.Injective f) (G : Bits k → ℝ)
    {A B : ℝ} (h : (∑ u, joint P n (f u) * exp (G u)) ≤ exp A * B) :
    avg G ≤ log 2 * kl (out f) (joint P n) + A + B - 1 := by
  let L (u : Bits k) := (k:ℝ)*log 2 + log (joint P n (f u)) + G u - A
  have he (u : Bits k) : exp (L u) =
      ((2:ℝ)^k / exp A) * (joint P n (f u) * exp (G u)) := by
    unfold L
    rw [exp_sub, exp_add, exp_add, exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2),
      exp_log (joint_pos hp _ _)]
    ring
  have hb : avg (fun u => exp (L u)) ≤ B := by
    unfold avg
    simp_rw [he, ← mul_sum]
    apply (div_le_iff₀ (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^k / exp A)).trans_eq ?_
    field_simp
  have hl := (avg_mono (fun u => add_one_le_exp (L u))).trans hb
  have ha (u : Bits k) : L u =
      (k:ℝ)*log 2 - log 2 * total (info P) n (f u) + G u - A := by
    unfold L
    rw [← info_joint hp, info, logb]
    have hh := (log_pos (by norm_num : (1:ℝ)<2)).ne'
    field_simp
    ring
  simp only [ha, avg_add, avg_sub, avg_mul, avg_const] at hl
  rw [kl_identity hp hf]
  linarith

theorem image_bound {P : α → ℝ} (hp : ∀ x, 0 < P x)
    {f : Bits k → Fin n → α} (hf : Function.Injective f)
    (F : (Fin n → α) → ℝ) (hn : ∀ x, 0 ≤ F x) :
    (∑ u, joint P n (f u) * F (f u)) ≤ expect (joint P n) F := by
  classical
  unfold expect
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun x => joint P n x * F x)
    (subset_univ (univ.image f)) (fun x _ _ => mul_nonneg (joint_pos hp n x).le (hn x))
  rwa [sum_image hf.injOn] at hh

theorem scored {P : α → ℝ} (hp : ∀ x, 0 < P x)
    {f : Bits k → Fin n → α} (hf : Function.Injective f)
    (F : (Fin n → α) → ℝ) {B : ℝ} (h : expect (joint P n) (fun x => exp (F x)) ≤ B) :
    avg (fun u => F (f u)) ≤ log 2 * kl (out f) (joint P n) + B - 1 := by
  have hb := (image_bound hp hf _ (fun x => (exp_pos (F x)).le)).trans h
  simpa using variational hp hf (fun u => F (f u)) (A := 0) (B := B) (by simpa using hb)

theorem scored_labels {P : α → ℝ} (hp : ∀ x, 0 < P x)
    {f : Bits k → Fin n → α} (hf : Function.Injective f)
    [Fintype β] [Nonempty β] (label : Bits k → β)
    (F : β → (Fin n → α) → ℝ)
    (h : ∀ b, expect (joint P n) (fun x => exp (F b x)) ≤ 1) :
    avg (fun u => F (label u) (f u)) ≤ log 2 * kl (out f) (joint P n) + log (Fintype.card β) := by
  have hpos := Fintype.card_pos (α := β)
  have hh : ∑ u, joint P n (f u) * exp (F (label u) (f u)) ≤ exp (log (Fintype.card β)) * 1 := by
    rw [exp_log (by positivity), mul_one]
    apply le_trans (sum_le_sum fun u _ => single_le_sum
      (f := fun b => joint P n (f u) * exp (F b (f u)))
      (fun _ _ => mul_nonneg (joint_pos hp n _).le (exp_pos _).le) (mem_univ (label u)))
    rw [sum_comm]
    have hb (b : β) := (image_bound hp hf _ (fun x => (exp_pos (F b x)).le)).trans (h b)
    simpa using sum_le_sum (s := univ) fun b _ => hb b
  have := variational hp hf (fun u => F (label u) (f u)) hh
  rwa [add_sub_cancel_right] at this

theorem score_product {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ a, P a = 1)
    (I : Finset β) (S : β → Finset (Fin n)) (f : β → (Fin n → α) → ℝ)
    (hon : ∀ i ∈ I, On (S i) (f i)) (hd : (I : Set β).PairwiseDisjoint S)
    (hf : ∀ i ∈ I, ∀ x, f i x = 0 ∨ f i x = 1)
    {p : ℝ} (hm : ∀ i ∈ I, p ≤ expect (joint P n) (f i)) :
    expect (joint P n) (fun x => exp (I.card * (p/2) - ∑ i ∈ I, f i x)) ≤ 1 := by
  let g (i : β) (x : Fin n → α) := exp (p/2 - f i x)
  have h (i : β) (hi : i ∈ I) : expect (joint P n) (g i) ≤ 1 := by
    have he : expect (joint P n) (g i) ≤
        exp (p/2) * expect (joint P n) (fun x => 1 - f i x / 2) := by
      rw [← expect_mul]
      apply expect_mono (fun x => (joint_pos hp _ x).le)
      intro x
      unfold g
      rw [sub_eq_add_neg, exp_add]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rcases hf i hi x with he|he
      · simp [he]
      · rw [he, exp_neg, inv_eq_one_div]
        have h1 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
        have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h1
        linarith
    have hh : expect (joint P n) (fun x => 1 - f i x / 2) ≤ exp (-(p/2)) := by
      unfold expect
      simp_rw [mul_sub, mul_one, ← mul_div_assoc, sum_sub_distrib, ← sum_div, joint_sum hs]
      have hm' := hm i hi
      unfold expect at hm'
      linarith [add_one_le_exp (-(p/2))]
    refine he.trans ((mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_)
    rw [← exp_add, add_neg_cancel, exp_zero]
  have he (x : Fin n → α) :
      exp (I.card * (p/2) - ∑ i ∈ I, f i x) = ∏ i ∈ I, g i x := by
    unfold g
    rw [← Real.exp_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  simp_rw [he]
  rw [expect_product hs I S g (fun i hi => (hon i hi).comp (fun a => exp (p/2-a))) hd]
  exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (joint_pos hp _ _).le (exp_pos _).le) h

theorem count_truncated {P : α → ℝ} (hp : ∀ x, 0 < P x) (hs : ∑ a, P a = 1)
    {f : Bits k → Fin n → α} (hf : Function.Injective f)
    (I : Finset β) (S : β → Finset (Fin n)) (e : β → (Fin n → α) → ℝ)
    (hon : ∀ i ∈ I, On (S i) (e i)) (hd : (I : Set β).PairwiseDisjoint S)
    (he : ∀ i ∈ I, ∀ x, e i x = 0 ∨ e i x = 1)
    {p : ℝ} (hm : ∀ i ∈ I, p ≤ expect (joint P n) (e i)) :
    let m := I.card * (p/2)
    m - log 2 * kl (out f) (joint P n) - 1 ≤
      avg (fun u => min m (∑ i ∈ I, e i (f u))) := by
  intro m
  let F (x : Fin n → α) := ∑ i ∈ I, e i x
  have h : expect (joint P n) (fun x => exp (m - min m (F x))) ≤ 2 := by
    have hb (x : Fin n → α) : exp (m - min m (F x)) ≤ 1 + exp (m-F x) := by
      rcases le_total m (F x) with h|h
      · rw [min_eq_left h, sub_self, exp_zero]; linarith [exp_pos (m-F x)]
      · rw [min_eq_right h]; linarith
    apply (expect_mono (fun x => (joint_pos hp n x).le) hb).trans
    rw [expect_add, expect_one (joint_sum hs n)]
    have hle : expect (joint P n) (fun x => exp (m-F x)) ≤ 1 :=
      score_product hp hs I S e hon hd he hm
    linarith
  have hh := scored hp hf (fun x => m - min m (F x)) h
  rw [avg_sub, avg_const] at hh
  unfold F at hh
  linarith

theorem expect_coord {P : α → ℝ} (hs : ∑ a, P a = 1) (g : α → ℝ) (i : Fin n) :
    expect (joint P n) (fun x => g (x i)) = expect P g := by
  let G (j : Fin n) (a : α) := if i = j then P a * g a else P a
  have he (x : Fin n → α) : joint P n x * g (x i) = ∏ j, G j (x j) := by
    unfold G
    have h (j) : (if i = j then P (x j) * g (x j) else P (x j)) =
        P (x j) * (if i = j then g (x j) else 1) := by rw [mul_ite, mul_one]
    simp only [h, prod_mul_distrib, prod_ite_eq, mem_univ, ite_true, joint]
  unfold expect
  simp_rw [he]
  rw [← Fintype.prod_sum G, prod_eq_single i]
  · simp [G]
  · intro j _ hj
    simp [G,Ne.symm hj,hs]
  · simp

def allHit (g : α → ℝ) (S : Finset (Fin n)) (x : Fin n → α) := ∏ i ∈ S, g (x i)

omit [Fintype α] in
theorem allHit_on (g : α → ℝ) (S : Finset (Fin n)) : On S (allHit g S) :=
  fun _ _ he => prod_congr rfl fun i hi => congrArg g (he i hi)

omit [Fintype α] in
theorem allHit_binary {g : α → ℝ} (hg : ∀ a, g a = 0 ∨ g a = 1) (S : Finset (Fin n))
    (x : Fin n → α) : allHit g S x = 0 ∨ allHit g S x = 1 := by
  by_cases h : ∃ i ∈ S, g (x i) = 0
  · obtain ⟨i,hi,hz⟩ := h
    exact Or.inl (prod_eq_zero hi hz)
  push Not at h
  exact Or.inr (prod_eq_one fun i hi => (hg _).resolve_left (h i hi))

theorem allHit_expect {P : α → ℝ} (hs : ∑ a, P a = 1) (g : α → ℝ) (S : Finset (Fin n)) :
    expect (joint P n) (allHit g S) = (expect P g)^S.card := by
  have hd : (S : Set (Fin n)).PairwiseDisjoint (fun i => ({i} : Finset (Fin n))) := by
    intro i _ j _ h
    simpa using h
  have hon : ∀ i ∈ S, On ({i} : Finset (Fin n)) (fun x : Fin n → α => g (x i)) :=
    fun i _ u v he => congrArg g (he i (mem_singleton_self i))
  rw [show allHit g S = (fun x => ∏ i ∈ S, g (x i)) from rfl,
    expect_product hs S _ _ hon hd]
  simp [expect_coord hs]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k : ℕ} {β : Type*}

def moment (f : Bits k → ℝ) (p : ℕ) := avg fun v => f v ^ p
def var (f : Bits k → ℝ) := moment (fun v => f v - avg f) 2

theorem moment_nonneg (f : Bits k → ℝ) : 0 ≤ moment f 2 :=
  avg_nonneg fun _ => sq_nonneg _

theorem var_nonneg (f : Bits k → ℝ) : 0 ≤ var f := moment_nonneg _

theorem moment_add {S T : Finset (Fin k)} {f g : Bits k → ℝ}
    (hf : On S f) (hg : On T g) (hd : Disjoint S T)
    (h0 : avg f = 0) (h1 : avg g = 0) :
    moment (fun v => f v + g v) 2 = moment f 2 + moment g 2 ∧
    moment (fun v => f v + g v) 4 = moment f 4 + moment g 4 + 6*moment f 2*moment g 2 := by
  have h₁ := independent hf (hg.comp (fun x => x^3)) hd
  have h₂ := independent (hf.comp (fun x => x^2)) (hg.comp (fun x => x^2)) hd
  have h₃ := independent (hf.comp (fun x => x^3)) hg hd
  have h₀ := independent hf hg hd
  constructor
  · have he (v) : (f v + g v)^2 = f v^2 + g v^2 + 2*(f v*g v) := by ring
    simp only [moment, he, avg_add, avg_mul, h₀, h0, h1]
    ring
  · have he (v) : (f v + g v)^4 = f v^4 + g v^4 + 4*(f v*g v^3) +
        4*(f v^3*g v) + 6*(f v^2*g v^2) := by ring
    simp only [moment, he, avg_add, avg_mul, h₁, h₂, h₃, h0, h1]
    ring

theorem moment_sum (I : Finset β) (W : β → Finset (Fin k)) (f : β → Bits k → ℝ)
    (hd : (I : Set β).PairwiseDisjoint W) (hon : ∀ i ∈ I, On (W i) (f i))
    (hz : ∀ i ∈ I, avg (f i) = 0) {M : ℝ} (hb : ∀ i ∈ I,
      moment (f i) 4 ≤ M^2 * moment (f i) 2 + 3 * moment (f i) 2 ^ 2) :
    let F := fun u => ∑ i ∈ I, f i u
    moment F 2 = ∑ i ∈ I, moment (f i) 2 ∧
      moment F 4 ≤ M^2 * moment F 2 + 3 * (moment F 2)^2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [moment, avg_const]
  | @insert i I hi ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simpa using hi)] at hd
    have hon' (j) (hj : j ∈ I) := hon j (mem_insert_of_mem hj)
    have hz' (j) (hj : j ∈ I) := hz j (mem_insert_of_mem hj)
    have hdis : Disjoint (W i) (I.biUnion W) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      obtain ⟨r,hr,hjr⟩ := mem_biUnion.mp hj'
      exact Finset.disjoint_left.mp (hd.2 r hr) hj hjr
    let g := fun u => ∑ j ∈ I, f j u
    have hg : On (I.biUnion W) g := by
      intro u v h
      exact sum_congr rfl fun j hj => hon' j hj u v (fun r hr => h r (mem_biUnion.mpr ⟨j,hj,hr⟩))
    have hg0 : avg g = 0 := (avg_sum I f).trans (sum_eq_zero hz')
    obtain ⟨h2, h4⟩ := moment_add (hon i (mem_insert_self _ _)) hg hdis
      (hz i (mem_insert_self _ _)) hg0
    obtain ⟨ih2,ih4⟩ := ih hd.1 hon' hz' (fun j hj => hb j (mem_insert_of_mem hj))
    have hb4 := hb i (mem_insert_self _ _)
    dsimp only
    simp_rw [sum_insert hi]
    rw [h2, h4]
    change moment g 4 ≤ M^2 * moment g 2 + 3 * (moment g 2)^2 at ih4
    exact ⟨congrArg (moment (f i) 2 + ·) ih2,
      by nlinarith only [ih4, hb4, sq_nonneg (moment (f i) 2)]⟩

theorem moment_interpolate {f : Bits k → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h4 : moment f 4 ≤ M^2 * moment f 2 + 3 * (moment f 2)^2) :
    moment f 2 ≤ 2 * (M + √(moment f 2)) * avg (fun v => |f v|) := by
  let v := moment f 2
  have hv := moment_nonneg f
  let A := 2*(M + √v)
  have hA : 0 ≤ A := by unfold A; positivity
  have ht (x : ℝ) : 3*A^2*x^2 ≤ 2*A^3*|x| + x^4 := by
    have hp : 0 ≤ |x| * (|x| + 2*A) * (|x| - A)^2 := by positivity
    rw [← sq_abs x, show x^4 = |x|^4 by rw [show 4 = 2*2 from rfl, pow_mul, pow_mul, sq_abs]]
    linarith only [hp]
  have hi := avg_mono fun u => ht (f u)
  rw [avg_mul, avg_add, avg_mul] at hi
  change 3*A^2*v ≤ 2*A^3 * avg (fun u => |f u|) + moment f 4 at hi
  have hv' : 0 ≤ v := hv
  have hu : M^2 + 3*v ≤ A^2 := by
    unfold A
    nlinarith [Real.sq_sqrt hv', mul_nonneg hM (Real.sqrt_nonneg v)]
  have hL : 0 ≤ avg (fun u => |f u|) := avg_nonneg fun _ => abs_nonneg _
  change v ≤ A * _
  rcases hv'.eq_or_lt with h|h
  · exact h.ge.trans (mul_nonneg hA hL)
  have hp : 0 < A := by unfold A; positivity
  change moment f 4 ≤ M^2*v + 3*v^2 at h4
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hi,h4,mul_le_mul_of_nonneg_right hu hv']

theorem clipped {v m M L : ℝ} (hv : 0 ≤ v) (hm : 0 ≤ m) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (h : v ≤ 2*(M+√v)*L) : min m v ≤ 2*(M+√m)*L := by
  rcases le_total v m with hv'|hv'
  · rw [min_eq_right hv']
    exact h.trans (by gcongr)
  rw [min_eq_left hv']
  rcases hv.eq_or_lt with he|he
  · exact (hv'.trans he.ge).trans (by positivity)
  have hvp := Real.sqrt_pos_of_pos he
  have hu := Real.sqrt_le_sqrt hv'
  apply le_of_mul_le_mul_left _ hvp
  calc
    _ = √m*v + √m*√v*(√m-√v) := by
      linarith only [
congrArg (· * √m) (Real.sq_sqrt hv), congrArg (· * √v) (Real.sq_sqrt hm)]
    _ ≤ √m*v := by
      linarith [mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ √m*√v by positivity) (sub_nonpos.mpr hu)]
    _ ≤ √m*(2*(M+√v)*L) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ M*L by positivity)]

def Fourth (M : ℝ) (g : Bits k → ℝ) :=
  moment (fun u => g u - avg g) 4 ≤ M^2 * var g + 3 * var g ^ 2

theorem fourth_range {M : ℝ} (g : Bits k → ℝ) (hb : ∀ u v, |g u - g v| ≤ M) :
    Fourth M g := by
  have hu (u : Bits k) : |g u - avg g| ≤ M := by
    have h := (avg_abs (fun v => g u - g v)).trans (avg_mono (hb u))
    rw [avg_sub, avg_const, avg_const] at h
    exact h
  unfold Fourth
  apply le_add_of_le_of_nonneg _ (by positivity)
  unfold var moment
  rw [← avg_mul]
  apply avg_mono
  intro u
  rw [show (g u - avg g)^4 = (g u - avg g)^2 * (g u - avg g)^2 by ring]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hu u).trans (le_abs_self _))) (sq_nonneg _)

theorem clipped_sum (I : Finset β) (W : β → Finset (Fin k)) (g : β → Bits k → ℝ)
    (hd : (I : Set β).PairwiseDisjoint W) (hon : ∀ i ∈ I, On (W i) (g i))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ∈ I, Fourth M (g i))
    {m : ℝ} (hm : 0 ≤ m) (c : ℝ) :
    min m (∑ i ∈ I, var (g i)) ≤
      4*(M+√m)*avg (fun v => |c + ∑ i ∈ I, g i v|) := by
  let f (i : β) (u : Bits k) := g i u - avg (g i)
  have hf (i) (hi : i ∈ I) : On (W i) (f i) := (hon i hi).comp (fun x => x - avg (g i))
  have hz (i) (_ : i ∈ I) : avg (f i) = 0 := by
    unfold f
    rw [avg_sub, avg_const, sub_self]
  obtain ⟨h₂,h₄⟩ := moment_sum I W f hd hf hz (M := M) hb
  let F (u : Bits k) := ∑ i ∈ I, f i u
  let G (u : Bits k) := c + ∑ i ∈ I, g i u
  have he (u) : F u = G u - avg G := by
    unfold F G f
    rw [avg_add, avg_const, avg_sum I g, sum_sub_distrib]
    ring
  have hl : avg (fun u => |F u|) ≤ 2*avg (fun u => |G u|) := by
    have h := avg_mono fun u => (congrArg (|·|) (he u)).trans_le (abs_sub _ _)
    rw [avg_add, avg_const] at h
    linarith [avg_abs G]
  change min m (∑ i ∈ I, moment (f i) 2) ≤ _
  rw [← h₂]
  refine (clipped (moment_nonneg F) hm hM (avg_nonneg fun _ => abs_nonneg _)
    (moment_interpolate hM h₄)).trans ?_
  change 2*(M+√m)*avg (fun u => |F u|) ≤ 4*(M+√m)*avg (fun u => |G u|)
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ M+√m by positivity)]

theorem variance_event (g e b : Bits k → ℝ) {a γ p : ℝ} (hγ : 0 < γ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : p ≤ avg b)
    (he : ∀ u, e u = 0 ∨ (e u = 1 ∧ g u ≤ a))
    (hh : ∀ u, b u = 0 ∨ (b u = 1 ∧ a + γ ≤ g u)) :
    (γ^2/4*p)*avg e ≤ var g := by
  have h₁ : avg e ≤ 1 := (avg_mono (g := fun _ => (1:ℝ)) (fun u => by
    rcases he u with h|⟨h,_⟩ <;> simp [h])).trans_eq (avg_const _ _)
  have h₀ : 0 ≤ avg e := avg_nonneg fun u => by
    rcases he u with h|⟨h,_⟩ <;> simp [h]
  rcases le_total (avg g) (a+γ/2) with h|h
  · apply le_trans (mul_le_of_le_one_right (by positivity) h₁)
    apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ γ^2/4))
    rw [← avg_mul]
    apply avg_mono
    intro u
    rcases hh u with hu|⟨hu,hg⟩
    · rw [hu, mul_zero]; exact sq_nonneg _
    · rw [hu, mul_one]
      nlinarith [sq_nonneg (g u - avg g - γ/2)]
  · rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h₀ hp')
      (by positivity : 0 ≤ γ^2/4))
    rw [← avg_mul]
    apply avg_mono
    intro u
    rcases he u with hu|⟨hu,hg⟩
    · rw [hu, mul_zero]; exact sq_nonneg _
    · rw [hu, mul_one]
      nlinarith [sq_nonneg (avg g - g u - γ/2)]

/-- For a two-point distribution generated by a single fair bit the
fourth moment equals the squared variance, irrespective of the jump. -/
theorem fourth_bit (i : Fin k) (g : Bits k → ℝ) (h : On {i} g) :
    Fourth 0 g := by
  let a := g (fun _ => false)
  let b := g (fun _ => true)
  let e : Bits k ≃ Bits k := Equiv.ofBijective
    (fun u j => if j = i then !(u j) else u j)
    (Function.Involutive.bijective (by
      intro u
      funext j
      by_cases hj : j = i <;> simp [hj]))
  have ht (u : Bits k) : g u = if u i then b else a := by
    split
    · rename_i ht; exact h _ _ (by simpa using ht)
    · rename_i ht; exact h _ _ (by simpa using ht)
  have he (u : Bits k) : g u + g (e u) = a+b := by
    rw [ht,ht (e u)]
    simp [e]
    cases hu : u i <;> simp [add_comm]
  have hav : avg (fun u => g (e u)) = avg g := by
    unfold avg
    rw [Equiv.sum_comp e g]
  have hav' : 2*avg g = a+b := by
    have hh := avg_congr he
    rw [avg_add,hav,avg_const] at hh
    linarith
  have hc (u) : (g u-avg g)^2 = (a-avg g)^2 := by
    rw [ht]
    split
    · rw [show b - avg g = -(a-avg g) by linarith, neg_sq]
    · rfl
  have h4 (u) : (g u-avg g)^4 = ((a-avg g)^2)^2 := by
    rw [show 4 = 2*2 from rfl, pow_mul, hc]
  simp only [Fourth, var, moment, h4, hc, avg_const]
  nlinarith [sq_nonneg ((a-avg g)^2)]

theorem fluctuation (I : Finset β) (W : β → Finset (Fin k)) (g : β → Bits k → Bits k → ℝ)
    (hd : (I : Set β).PairwiseDisjoint W) (hon : ∀ i ∈ I, ∀ u, On (W i) (g i u))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ∈ I, ∀ u, Fourth M (g i u))
    (H E B : Bits k → ℝ) (F : Finset (Fin k))
    (hc : ∀ u, ∃ c, ∀ v, H (splice F u v) = c + ∑ i ∈ I, g i u v)
    {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (hv : ∀ u, a * (avg (fun v => E (splice F u v)) - B u) ≤ ∑ i ∈ I, var (g i u))
    (hB : ∀ u, 0 ≤ B u) :
    let L := avg (fun u => |H u|)
    a * (avg (fun u => min m (E u)) - avg B) ≤ 4*(M+√(a*m))*L := by
  have h (u : Bits k) : a*(avg (fun v => min m (E (splice F u v))) - B u) ≤
      4*(M+√(a*m))*avg (fun v => |H (splice F u v)|) := by
    obtain ⟨c,he⟩ := hc u
    simp_rw [he]
    apply le_trans _ (clipped_sum I W (fun i => g i u) hd (fun i hi => hon i hi u) hM
      (fun i hi => hb i hi u) (mul_nonneg ha.le hm) c)
    apply le_min
    · apply mul_le_mul_of_nonneg_left _ ha.le
      exact (sub_le_self _ (hB u)).trans ((avg_mono (fun v =>
        min_le_left m (E (splice F u v)))).trans_eq (avg_const _ _))
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub
        (avg_mono (fun v => min_le_right m (E (splice F u v)))) (le_refl (B u))) ha.le).trans (hv u)
  have hh := avg_mono h
  rw [avg_mul, avg_sub, splice_avg F (fun u => min m (E u)), avg_mul _ (fun u =>
    avg (fun v => |H (splice F u v)|)), splice_avg F (fun u => |H u|)] at hh
  exact hh

theorem solve_fluctuation {a m L M K B E : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (hf : a * (E - B) ≤ 4*(M+√(a*m))*L) (he : m-K ≤ E) :
    m ≤ 2*(K+B) + (8*M*L + 16*L^2)/a := by
  rw [← sub_le_iff_le_add', le_div_iff₀ ha]
  nlinarith only [hf, mul_le_mul_of_nonneg_left he ha.le,
    Real.sq_sqrt (mul_nonneg ha.le hm), sq_nonneg (√(a*m)-4*L)]

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end

noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open Real Finset

variable {k n : ℕ} {α β : Type*}

def clusterSum (Y : α → ℝ) (C : Finset (Fin n)) (x : Fin n → α) := ∑ i ∈ C, Y (x i)

def trial (f : Bits k → Fin n → α) (Y : α → ℝ)
    (C : Finset (Fin n)) (W : Finset (Fin k)) (u v : Bits k) :=
  clusterSum Y C (f (splice W u v))

theorem trial_on (f : Bits k → Fin n → α) (Y : α → ℝ)
    (C : Finset (Fin n)) (W : Finset (Fin k)) (u : Bits k) : On W (trial f Y C W u) := by
  intro v w h
  have he : splice W u v = splice W u w := by
    funext i
    by_cases hi : i ∈ W <;> simp [splice,hi,h]
  rw [trial,trial,he]

def Shield (S : Fin n → Finset (Fin k)) (W : Finset (Fin k)) (C : Finset (Fin n)) :=
  ∀ t, ∀ j ∈ S t, j ∈ W → t ∈ C

theorem outside {f : Bits k → Fin n → α} {S : Fin n → Finset (Fin k)}
    (hs : ∀ i, On (S i) (fun u => f u i))
    {W : Finset (Fin k)} {C : Finset (Fin n)} (hc : Shield S W C)
    {t : Fin n} (ht : t ∉ C) (u v : Bits k) : f (splice W u v) t = f u t :=
  hs t _ _ fun j hj => ite_eq_right fun hw => ht (hc t j hj hw)

theorem inside {f : Bits k → Fin n → α} {S : Fin n → Finset (Fin k)}
    (hs : ∀ i, On (S i) (fun u => f u i))
    {I : Finset β} {W : β → Finset (Fin k)} {C : β → Finset (Fin n)}
    (hd : (I : Set β).PairwiseDisjoint C) (hc : ∀ i ∈ I, Shield S (W i) (C i))
    {i : β} (hi : i ∈ I) {t : Fin n} (ht : t ∈ C i) (u v : Bits k) :
    f (splice (I.biUnion W) u v) t = f (splice (W i) u v) t := by
  apply hs
  intro j hj
  have h : j ∈ I.biUnion W ↔ j ∈ W i := by
    refine ⟨fun h => ?_, fun h => mem_biUnion.mpr ⟨i,hi,h⟩⟩
    obtain ⟨r,hr,hjr⟩ := mem_biUnion.mp h
    by_cases he : i = r
    · rwa [he]
    exact False.elim (disjoint_left.mp (hd hi hr he) ht (hc r hr t j hj hjr))
  simp [splice,h]

theorem decompose {f : Bits k → Fin n → α} {S : Fin n → Finset (Fin k)}
    (hs : ∀ i, On (S i) (fun u => f u i))
    {I : Finset β} {W : β → Finset (Fin k)} {C : β → Finset (Fin n)}
    (hd : (I : Set β).PairwiseDisjoint C) (hc : ∀ i ∈ I, Shield S (W i) (C i))
    (Y : α → ℝ) (μ : ℝ) (u : Bits k) :
    ∃ c, ∀ v, total Y n (f (splice (I.biUnion W) u v)) - μ =
      c + ∑ i ∈ I, trial f Y (C i) (W i) u v := by
  let D := I.biUnion C
  have sh : Shield S (I.biUnion W) D := by
    intro t j hj h
    obtain ⟨r,hr,hjr⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨r,hr,hc r hr t j hj hjr⟩
  refine ⟨clusterSum Y (univ \ D) (f u) - μ, fun v => ?_⟩
  let x := f (splice (I.biUnion W) u v)
  have ho : clusterSum Y (univ \ D) x = clusterSum Y (univ \ D) (f u) :=
    sum_congr rfl fun _ ht => congrArg Y (outside hs sh (mem_sdiff.mp ht).2 u v)
  have hi : clusterSum Y D x = ∑ i ∈ I, trial f Y (C i) (W i) u v := by
    rw [clusterSum,show D = I.biUnion C from rfl,sum_biUnion hd]
    exact sum_congr rfl fun _ hr => sum_congr rfl fun _ ht =>
      congrArg Y (inside hs hd hc hr ht u v)
  have h : clusterSum Y (univ \ D) x + clusterSum Y D x = total Y n x :=
    sum_sdiff (subset_univ D)
  rw [ho,hi] at h
  change total Y n x - μ = _
  rw [← h]; ring

theorem packed [Fintype α] {P : α → ℝ} (hp : ∀ x, 0 < P x) (hP : ∑ a, P a = 1)
    {f : Bits k → Fin n → α} (hf : Function.Injective f) {S : Fin n → Finset (Fin k)}
    (hs : ∀ i, On (S i) (fun u => f u i))
    {I : Finset β} {W : β → Finset (Fin k)} {C : β → Finset (Fin n)}
    (hd : (I : Set β).PairwiseDisjoint C) (hc : ∀ i ∈ I, Shield S (W i) (C i))
    (hw : (I : Set β).PairwiseDisjoint W)
    {Y χ : α → ℝ} (hx : ∀ x, χ x = 0 ∨ χ x = 1)
    {p a M : ℝ} (hpos : 0 ≤ p) (hm : ∀ i ∈ I, p ≤ expect P χ ^ (C i).card)
    (ha : 0 < a) (hM : 0 ≤ M)
    (hb : ∀ i ∈ I, ∀ u, Fourth M (trial f Y (C i) (W i) u))
    (B : β → Bits k → ℝ) (hB : ∀ i ∈ I, ∀ u, 0 ≤ B i u)
    (hv : ∀ i ∈ I, ∀ u,
      a * (avg (fun v => allHit χ (C i) (f (splice (W i) u v))) - B i u) ≤
        var (trial f Y (C i) (W i) u))
    (μ : ℝ) :
    let L := avg (fun u => |total Y n (f u) - μ|)
    I.card * (p/2) ≤ 2*(log 2 * kl (out f) (joint P n) + 1 + avg (fun u => ∑ i ∈ I, B i u)) +
      (8*M*L + 16*L^2)/a := by
  let m := (I.card : ℝ) * (p/2)
  have hn : 0 ≤ m := by unfold m; positivity
  let e := fun i => allHit χ (C i)
  have h := count_truncated hp hP hf I C e (fun i _ => allHit_on _ _) hd
    (fun i _ => allHit_binary hx _) (p := p) (fun i hi => by
      unfold e; rw [allHit_expect hP]; exact hm i hi)
  dsimp only at h ⊢
  rw [← sub_add_eq_sub_sub] at h
  refine solve_fluctuation ha hn ?_ h
  refine fluctuation I W (fun i => trial f Y (C i) (W i)) hw (fun i _ => trial_on _ _ _ _)
    hM hb (fun u => total Y n (f u) - μ) (fun u => ∑ i ∈ I, e i (f u))
    (fun u => ∑ i ∈ I, B i u) (I.biUnion W) (decompose hs hd hc Y μ) ha hn ?_
    (fun u => sum_nonneg fun i hi => hB i hi u)
  intro u
  rw [avg_sum I (fun i v => e i (f (splice (I.biUnion W) u v))),← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have he (v) : e i (f (splice (I.biUnion W) u v)) = e i (f (splice (W i) u v)) :=
    allHit_on χ (C i) _ _ fun t ht => inside hs hd hc hi ht u v
  simp_rw [he]
  exact hv i hi u


theorem pack (A : Finset β) (C : β → Finset (Fin n)) {d r : ℕ}
    (hh : ∀ i ∈ A, (C i).Nonempty)
    (hc : ∀ i ∈ A, (C i).card ≤ r)
    (hm : ∀ t, (A.filter fun i => t ∈ C i).card ≤ d) :
    ∃ I ⊆ A, (I : Set β).PairwiseDisjoint C ∧ A.card ≤ I.card*r*d := by
  classical
  let U := A.powerset.filter fun (I : Finset β) => (I : Set β).PairwiseDisjoint C
  have hU : U.Nonempty := ⟨∅, by simp [U]⟩
  obtain ⟨I,hi,hmax⟩ := U.exists_max_image card hU
  obtain ⟨his,hd⟩ := mem_filter.mp hi
  have hs := mem_powerset.mp his
  refine ⟨I,hs,hd,?_⟩
  let B := fun t => A.filter fun i => t ∈ C i
  have cover : A ⊆ (I.biUnion C).biUnion B := by
    intro i hi
    by_cases he : i ∈ I
    · obtain ⟨t,ht⟩ := hh i hi
      exact mem_biUnion.mpr ⟨t,mem_biUnion.mpr ⟨i,he,ht⟩,mem_filter.mpr ⟨hi,ht⟩⟩
    by_contra h
    have hd' (j : β) (hj : j ∈ I) : Disjoint (C i) (C j) :=
      disjoint_left.mpr fun t hit hjt =>
        h (mem_biUnion.mpr ⟨t,mem_biUnion.mpr ⟨j,hj,hjt⟩,mem_filter.mpr ⟨hi,hit⟩⟩)
    have hm := hmax (insert i I) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hi hs),by
        intro x hx y hy hn
        rcases mem_insert.mp hx with rfl|hx0 <;> rcases mem_insert.mp hy with rfl|hy0
        · exact absurd rfl hn
        · exact hd' y hy0
        · exact (hd' x hx0).symm
        · exact hd hx0 hy0 hn⟩)
    rw [card_insert_of_notMem he] at hm
    omega
  have h₁ : (I.biUnion C).card ≤ I.card*r := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := I) (fun i hi => hc i (hs hi))
  exact (card_le_card cover).trans (card_biUnion_le.trans
    ((sum_le_sum (fun i _ => hm i)).trans (by simpa using Nat.mul_le_mul_right d h₁)))

def neighbors (S : Fin n → Finset (Fin k)) (j : Fin k) := univ.filter fun i => j ∈ S i

@[simp] theorem mem_neighbors {S : Fin n → Finset (Fin k)} {j : Fin k} {i : Fin n} :
    i ∈ neighbors S j ↔ j ∈ S i := by simp [neighbors]

theorem neighbors_nonempty {f : Bits k → Fin n → α} {S : Fin n → Finset (Fin k)}
    (hf : Function.Injective f) (hs : ∀ i, On (S i) (fun u => f u i)) (j : Fin k) :
    (neighbors S j).Nonempty := by
  by_contra h
  have he : f (fun _ => false) = f (fun i => decide (i = j)) := by
    funext t
    apply hs
    intro i hi
    have hne : i ≠ j := fun e => h ⟨t,mem_neighbors.mpr (e ▸ hi)⟩
    simp [hne]
  simpa using congrFun (hf he) j

theorem total_degree {S : Fin n → Finset (Fin k)} {s : ℕ} (hh : ∀ i, (S i).card ≤ s) :
    ∑ j, (neighbors S j).card ≤ n*s := by
  have h : ∑ j, (neighbors S j).card = ∑ i, (S i).card := by
    simp_rw [neighbors,card_filter]
    rw [sum_comm]
    simp
  rw [h]
  simpa using sum_le_sum (s := univ) (fun i _ => hh i)

theorem pack_bits {f : Bits k → Fin n → α} {S : Fin n → Finset (Fin k)}
    (hf : Function.Injective f) (hs : ∀ i, On (S i) (fun u => f u i))
    {s T : ℕ} (hh : ∀ i, (S i).card ≤ s)
    (A : Finset (Fin k)) (ht : ∀ j ∈ A, (neighbors S j).card ≤ T) :
    ∃ I ⊆ A, (I : Set (Fin k)).PairwiseDisjoint (neighbors S) ∧ A.card ≤ I.card*T*s := by
  refine pack A (neighbors S) (fun i _ => neighbors_nonempty hf hs i) ht ?_
  intro t
  exact (card_le_card fun j hj => mem_neighbors.mp (mem_filter.mp hj).2).trans (hh t)

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
end
