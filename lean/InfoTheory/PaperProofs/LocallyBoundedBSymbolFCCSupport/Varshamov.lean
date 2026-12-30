module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Packing
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Hamming
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Projective

/-! Counting through one coordinate and systematic parity construction. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Anchored

variable {k r t b m l : ℕ} {A Y : Type}

variable {s n ρ : ℕ}

def through (ρ s : ℕ) (i : Fin n) :=
  univ.filter fun w : Fin s → Fin n => i ∈ envelope ρ w

theorem forward_count (_h : ρ < n) (i : Fin n) :
    (univ.filter fun a : Fin n => i ∈ smear ρ a).card ≤ ρ := by
  refine le_trans ?_ (card_range ρ).le
  refine card_le_card_of_injOn (fun a : Fin n => offset n i a) ?_ ?_
  · intro a ha
    exact mem_range.mpr (mem_filter.mp (mem_filter.mp ha).2).2
  intro a _ c _ he
  change offset n i a = offset n i c at he
  apply Fin.ext
  unfold offset at he
  split_ifs at he <;> omega

theorem through_count (h : ρ < n) (s : ℕ) (i : Fin n) :
    (through ρ s i).card ≤ s*ρ*n^(s-1) := by
  let T := univ.filter fun a : Fin n => i ∈ smear ρ a
  let E (j : Fin s) := Fintype.piFinset (fun a => if a = j then T else univ)
  have h1 : through ρ s i ⊆ univ.biUnion E := by
    intro w hw
    obtain ⟨j,hj,hi⟩ := mem_biUnion.mp (mem_filter.mp hw).2
    refine mem_biUnion.mpr ⟨j,hj,Fintype.mem_piFinset.mpr ?_⟩
    intro a
    split
    · subst a; exact mem_filter.mpr ⟨mem_univ _,hi⟩
    · exact mem_univ _
  have h2 (j : Fin s) : (E j).card ≤ ρ*n^(s-1) := by
    unfold E
    rw [Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ j),ite_eq_left rfl]
    refine Nat.mul_le_mul (forward_count h i) ?_
    have e (a : Fin s) (ha : a ∈ univ.erase j) :
        (if a = j then T else univ).card = n := by simp [(mem_erase.mp ha).1]
    rw [prod_congr rfl e,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_sum (fun j _ => h2 j)).trans ?_))
  simp [mul_assoc]

variable [Fintype A] [Nontrivial A]

def anchored (u : Fin n → A) (b ρ : ℕ) (i : Fin n) :=
  (ball u b ρ).filter fun v => u i ≠ v i

theorem anchored_count (hb : 1 ≤ b) (hr : ρ < n) (u : Fin n → A) (i : Fin n) :
    let s := ρ/b
    (anchored u b ρ i).card ≤ s*ρ*Fintype.card A^(s*ρ) * n^(s-1) := by
  intro s
  let B (w : Fin s → Fin n) := slab u (envelope ρ w)
  have h : anchored u b ρ i ⊆ (through ρ s i).biUnion B := by
    intro v hv
    obtain ⟨hd,hi⟩ := mem_filter.mp hv
    obtain ⟨w,hw⟩ := contained hb hr u v (mem_filter.mp hd).2
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw i hi⟩,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have he (w : Fin s → Fin n) : (B w).card ≤ Fintype.card A^(s*ρ) :=
    (slab_count u _).trans (Nat.pow_le_pow_right Fintype.card_pos (envelope_count hr w))
  refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_sum (fun j _ => he j)).trans ?_))
  rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (through_count hr s i)).trans ?_
  exact le_of_eq (by ring)

end Anchored

section Varshamov

variable {k r t b m l : ℕ} {A Y : Type}

variable {n ρ : ℕ} [Field A]

def first (r : ℕ) (i : Fin k) : Fin (k+r) := ⟨i,by omega⟩
def last (k : ℕ) (j : Fin r) : Fin (k+r) := ⟨k+j.val,by omega⟩

def checkValue (w : Fin k → Fin r → A) (u : Fin k → A) (j : Fin r) :=
  ∑ i, u i * w i j

def prefixVec (k r : ℕ) (x : Fin (k+r) → A) (i : Fin k) := x (first r i)
def suffixVec (k r : ℕ) (x : Fin (k+r) → A) (j : Fin r) := x (last k j)

/-- If coordinate i is active, a word forbids at most one new parity column. -/
theorem column_injective (w : Fin k → Fin r → A) (u : Fin k → A) (i : Fin k)
    (hi : u i ≠ 0) : Function.Injective (fun a => checkValue (Function.update w i a) u) := by
  intro a c e
  funext j
  have h := congrFun e j
  change checkValue (Function.update w i a) u j = checkValue (Function.update w i c) u j at h
  unfold checkValue at h
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun d =>
    u d * Function.update w i c d j) (mem_univ i)] at h
  have he : (∑ d ∈ univ.erase i,u d * Function.update w i a d j) =
      ∑ d ∈ univ.erase i,u d * Function.update w i c d j := by
    refine sum_congr rfl fun d hd => ?_
    simp [(mem_erase.mp hd).1]
  rw [he,add_left_inj,Function.update_self,Function.update_self] at h
  exact mul_left_cancel₀ hi h

theorem column_unchanged (w : Fin k → Fin r → A) (u : Fin k → A) (i : Fin k)
    (hi : u i = 0) (a : Fin r → A) : checkValue (Function.update w i a) u = checkValue w u := by
  funext j
  refine sum_congr rfl fun d hd => ?_
  by_cases e : d = i
  · simp [e,hi]
  · simp [e]

theorem check_sub (w : Fin k → Fin r → A) (u v : Fin k → A) :
    checkValue w (u-v) = checkValue w u - checkValue w v := by
  funext j; simp [checkValue,sub_mul,sum_sub_distrib]

omit [Field A] in
theorem prefix_cat (u : Fin k → A) (z : Fin r → A) : prefixVec k r (cat u z) = u := by
  funext j; simp [prefixVec,first,cat]

omit [Field A] in
theorem suffix_cat (u : Fin k → A) (z : Fin r → A) : suffixVec k r (cat u z) = z := by
  funext j; simp [suffixVec,last,cat]

theorem dist_sub (b : ℕ) (u v : Fin n → A) : dist b 0 (u-v) = dist b u v := by
  have h : neqAt 0 (u-v) = neqAt u v := by
    ext j; simp [neqAt,eq_comm,sub_eq_zero]
  unfold dist; rw [h]

variable [Fintype A]

def Safe (S : Finset (Fin k)) (w : Fin k → Fin r → A) (b ρ : ℕ) :=
  ∀ x ∈ ball (0 : Fin (k+r) → A) b ρ, prefixVec k r x ≠ 0 →
    (∀ i ∉ S, x (first r i) = 0) → checkValue w (prefixVec k r x) ≠ suffixVec k r x

theorem safe_weights (hb : 1 ≤ b) (hr : ρ < k+r)
    (h : (ρ/b)*ρ*Fintype.card A^((ρ/b)*ρ) * (k+r)^(ρ/b-1) < Fintype.card A^r)
    (S : Finset (Fin k)) : ∃ w : Fin k → Fin r → A, Safe S w b ρ := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0,fun x _ hne he => (hne (funext fun i => he i (notMem_empty _))).elim⟩
  | @insert i S _ ih =>
    obtain ⟨w,hw⟩ := ih
    let T := anchored (0 : Fin (k+r) → A) b ρ (first r i)
    let F (x : Fin (k+r) → A) := univ.filter fun a : Fin r → A =>
      checkValue (Function.update w i a) (prefixVec k r x) = suffixVec k r x
    have h1 (x) (hx : x ∈ T) : (F x).card ≤ 1 := by
      have hi : prefixVec k r x i ≠ 0 := (mem_filter.mp hx).2.symm
      exact card_le_one.mpr fun _ ha _ hc =>
        column_injective w _ i hi (((mem_filter.mp ha).2).trans (mem_filter.mp hc).2.symm)
    have h2 : (T.biUnion F).card < (univ : Finset (Fin r → A)).card := by
      refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum h1)) ?_
      rw [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fun,Fintype.card_fin]
      exact lt_of_le_of_lt (anchored_count hb hr _ _) h
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card h2
    refine ⟨Function.update w i a,?_⟩
    intro x hx hne he eq
    by_cases hi : x (first r i) = 0
    · rw [column_unchanged w (prefixVec k r x) i hi] at eq
      refine hw x hx hne ?_ eq
      intro j hj
      by_cases hj' : j = i
      · rwa [hj']
      exact he j (by simp [hj,hj'])
    · exact ha (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,Ne.symm hi⟩,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)

theorem varshamov (hb : 1 ≤ b) (hr : 2*t < k+r)
    (h : (2*t/b)*(2*t)*Fintype.card A^((2*t/b)*(2*t)) * (k+r)^(2*t/b-1) <
      Fintype.card A^r) :
    red (id : (Fin k → A) → (Fin k → A)) b t ≤ r := by
  obtain ⟨w,hw⟩ := safe_weights hb hr h univ
  refine red_le (p := checkValue w) ?_
  intro u v hne
  by_contra! h1
  let x := cat u (checkValue w u) - cat v (checkValue w v)
  have hx : x ∈ ball 0 b (2*t) :=
    mem_filter.mpr ⟨mem_univ _,(dist_sub b _ _).trans_le (by omega)⟩
  have h2 : prefixVec k r x = u-v := by
    change prefixVec k r (cat u (checkValue w u)) - prefixVec k r (cat v (checkValue w v)) = _
    rw [prefix_cat,prefix_cat]
  have h3 : suffixVec k r x = checkValue w u - checkValue w v := by
    change suffixVec k r (cat u (checkValue w u)) - suffixVec k r (cat v (checkValue w v)) = _
    rw [suffix_cat,suffix_cat]
  apply hw x hx (by rw [h2]; exact sub_ne_zero.mpr hne) (by simp)
  rw [h2,h3,check_sub]

end Varshamov

section Scaling

variable {k r t b m l : ℕ} {A Y : Type}

open Filter Real
variable {q s : ℕ}

/-- The parity budget is logarithmic even though the bad-event count depends
on the final block length k+r. -/
theorem linear_budget (hq : 2 ≤ q) (s C t : ℕ) :
    ∃ D : ℝ, ∀ᶠ k : ℕ in atTop, ∃ r : ℕ,
    2*t < k+r ∧ C*(k+r)^s < q^r ∧ (r:ℝ) ≤ s * logb q k + D := by
  let d := 2*t+C*2^s
  refine ⟨d+1,?_⟩
  filter_upwards [eventually_ge_atTop (2*d+2),eventually_ge_atTop (64*s^2)] with k hk h
  have hk' : 0 < k := by omega
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk'
  have hk2 : 64*(s:ℝ)^2 ≤ k := by exact_mod_cast h
  have hk3 : 2*(d:ℝ)+2 ≤ k := by exact_mod_cast hk
  have hk4 : 0 < (k:ℝ) := by positivity
  have he : logb q (k:ℝ) ≤ 4*√(k:ℝ) := by
    have hh := logq_control hq (sqrt_pos.mpr hk4)
    rw [logb,log_sqrt hk4.le,div_right_comm] at hh
    rw [logb]; linarith
  have h1 : 4*s*√(k:ℝ) ≤ (k:ℝ)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hk4.le]
    nlinarith [mul_le_mul_of_nonneg_right hk2 hk4.le]
  let a := (s:ℝ) * logb q k
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (logb_nonneg hq' hk1)
  let z := ⌈a⌉₊
  have hz : (z:ℝ) < a+1 := Nat.ceil_lt_add_one ha
  have h2 : z+d ≤ k := by
    have h' : (z:ℝ)+d ≤ k := by
      unfold a at hz
      linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) s)]
    exact_mod_cast h'
  have h3 : k^s ≤ q^z := by
    have h' : logb q ((k:ℝ)^s) ≤ z := by rw [logb_pow]; exact Nat.le_ceil _
    rw [logb_le_iff_le_rpow hq' (by positivity),rpow_natCast] at h'
    exact_mod_cast h'
  have h4 : C*2^s < q^d := by
    refine lt_of_le_of_lt (by unfold d; omega : C*2^s ≤ d) ?_
    exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hq _)
  refine ⟨z+d,by unfold d; omega,?_,?_⟩
  · calc
      _ ≤ C*(2*k)^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = C*2^s*k^s := by ring
      _ < q^d*k^s := Nat.mul_lt_mul_of_pos_right h4 (by positivity)
      _ ≤ q^d*q^z := Nat.mul_le_mul_left _ h3
      _ = _ := by rw [← pow_add,Nat.add_comm d]
  · rw [Nat.cast_add]; unfold a at hz; linarith

variable [Field A] [Fintype A]

omit [Field A] in
theorem identity_upper (hb : 1 ≤ b) (k t l : ℕ) :
    R A k b t l ≤ red (id : (Fin k → A) → (Fin k → A)) b t := by
  obtain ⟨p,hp⟩ := red_attain hb (id : (Fin k → A) → (Fin k → A)) t
  exact R_le fun _ f _ => red_le (p := p) fun u v he => hp u v (mt (congrArg f) he)

theorem varshamov_growth (hb : 1 ≤ b) (t : ℕ) :
    ∃ D : ℝ, ∀ k : ℕ, b ≤ k →
      (red (id : (Fin k → A) → (Fin k → A)) b t:ℝ) ≤
      ((2*t/b-1:ℕ):ℝ) * logb (Fintype.card A) k + D := by
  let q := Fintype.card A
  have hq : 2 ≤ q := Fintype.one_lt_card
  let s := 2*t/b
  obtain ⟨D,h⟩ := linear_budget hq (s-1) (s*(2*t)*q^(s*(2*t))) t
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  refine ⟨max D (↑(K*(2*t+1):ℕ)),?_⟩
  intro k hk
  by_cases he : K ≤ k
  · obtain ⟨r,hr,h1,h2⟩ := hK k he
    refine le_trans ?_ (h2.trans (add_le_add_right (le_max_left _ _) _))
    exact_mod_cast varshamov (A := A) hb hr h1
  obtain ⟨p,hp⟩ := repeat_code hb (id : (Fin k → A) → (Fin k → A)) t
  have h1 := (red_le hp).trans (Nat.mul_le_mul_right (2*t+1) (le_of_not_ge he))
  have h2 : 0 ≤ logb (Fintype.card A) k := logb_nonneg
    (by exact_mod_cast hq) (by exact_mod_cast hb.trans hk)
  exact (Nat.cast_le.mpr h1).trans ((le_max_right _ _).trans (le_add_of_nonneg_left (by positivity)))

theorem length_log (hb : 1 ≤ b) (ht : 1 ≤ t) (hl : 2 ≤ l) :
    logb (Fintype.card A) l ≤ N A l b (2*t) := by
  obtain ⟨_,c,hc⟩ := N_attain (A := A) l hb (2*t)
  have hi : Function.Injective c := by
    intro i j e
    by_contra hn
    have h := hc i j hn
    rw [e,refl_dist] at h
    omega
  refine log_pow_nat Fintype.one_lt_card (by positivity) (Nat.cast_le.mpr ?_)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hi

theorem varshamov_saving (hb : 1 ≤ b) (ht : b ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ l : ℕ, 2 ≤ l → (k:ℝ)^(((2*t/b-1:ℕ):ℝ)+ε) ≤ l →
      R A k b t l < N A l b (2*t) := by
  obtain ⟨D,hD⟩ := varshamov_growth (A := A) hb t
  have hq : 1 < (Fintype.card A:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := A))
  have h := (tendsto_logb_atTop hq).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_gt_atTop (D/ε)),eventually_ge_atTop b] with k h1 hk
  intro l hl h2
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (hb.trans hk : 1 ≤ k)
  have h3 := (logb_le_logb_of_le hq (by positivity) h2).trans (length_log hb (hb.trans ht) hl)
  rw [logb_rpow_eq_mul_logb_of_pos hk'] at h3
  change D/ε < logb (Fintype.card A) k at h1
  rw [div_lt_iff₀ he] at h1
  have h4 := (Nat.cast_le.mpr (identity_upper hb k t l (A := A))).trans (hD k hk)
  exact Nat.cast_lt.mp (by linarith : (R A k b t l : ℝ) < N A l b (2*t))

end Scaling

section Drops

variable {k r t b m l : ℕ} {A Y : Type}

open Filter Real

theorem choose_leading (hk : 2*m ≤ k) :
    (k:ℝ)^m ≤ (2:ℝ)^m * m.factorial * k.choose m := by
  have h1 : (k:ℝ) ≤ 2*(↑(k+1-m:ℕ):ℝ) := by exact_mod_cast (by omega : k ≤ 2*(k+1-m))
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 m
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h3 := (div_le_iff₀ hf).mp (Nat.pow_le_choose m k (α := ℝ))
  rw [mul_pow] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
  exact le_of_eq (by ring)

variable [Fintype A] [Nontrivial A]

theorem multi_growth (hb : 1 ≤ b) (t : ℕ) (hm : m ≤ t/b) {c : ℝ} (hc : 0 < c) :
    let q := Fintype.card A
    ∃ D : ℝ, ∀ᶠ k : ℕ in atTop, ∀ l : ℕ, c*(k:ℝ)^m ≤ l →
      (m:ℝ)*logb q k ≤ (R A k b t l:ℝ) + D := by
  intro q
  let B := (2:ℝ)^m * m.factorial
  let C := max (1/c) B
  have hp : 0 < C := lt_of_lt_of_le (by positivity : 0 < 1/c) (le_max_left _ _)
  have hq : 2 ≤ q := Fintype.one_lt_card
  refine ⟨logb q C,?_⟩
  filter_upwards [eventually_ge_atTop (2*m+1)] with k hk
  intro l hl
  let M := ∑ i ∈ range (t/b+1), k.choose i * (q-1)^i
  have h1 : k.choose m ≤ M := by
    refine le_trans ?_ (single_le_sum (f := fun i => k.choose i * (q-1)^i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : m < t/b+1)))
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have h2 : (k:ℝ)^m ≤ C * (min l M:ℕ) := by
    rcases le_total l M with h|h
    · rw [min_eq_left h]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left (1/c) B) (Nat.cast_nonneg l))
      rw [one_div,le_inv_mul_iff₀ hc]
      exact hl
    rw [min_eq_right h]
    exact (choose_leading (by omega : 2*m ≤ k)).trans
      (mul_le_mul (le_max_right _ _) (Nat.cast_le.mpr h1) (Nat.cast_nonneg _) hp.le)
  have h3 : (min l M:ℝ) ≤ (q:ℝ)^R A k b t l := by
    exact_mod_cast (multi_burst (A := A) hb k t l).2
  have h4 : (k:ℝ)^m ≤ C*(q:ℝ)^R A k b t l := h2.trans
    (mul_le_mul_of_nonneg_left (by simpa using h3) hp.le)
  have hk' : 0 < k := by omega
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have h5 := logb_le_logb_of_le hq' (by positivity) h4
  rw [logb_pow,logb_mul hp.ne' (by positivity),logb_pow,logb_self_eq_one hq',mul_one,add_comm] at h5
  exact h5

omit [Nontrivial A] in
theorem width_growth [Field A] (hb : 1 ≤ b) (ht : b < t) (hg : 2*t/(b+1) ≤ t/b)
    {c : ℝ} (hc : 0 < c) :
    let q := Fintype.card A
    let z := t/b - (2*t/(b+1)-1)
    ∃ D : ℝ, (∀ᶠ k : ℕ in atTop, ∀ l : ℕ, c*(k:ℝ)^(t/b) ≤ l →
      (z:ℝ)*logb q k - D ≤ (R A k b t l:ℝ) - R A k (b+1) t l) ∧
      Tendsto (fun k : ℕ => (z:ℝ)*logb q k - D) atTop atTop := by
  intro q z
  have hpos : 1 ≤ 2*t/(b+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hz : 0 < z := by unfold z; omega
  have hq : 1 < (q:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := A))
  obtain ⟨D,h1⟩ := multi_growth (A := A) hb t le_rfl hc
  obtain ⟨E,h2⟩ := varshamov_growth (A := A) (by omega : 1 ≤ b+1) t
  refine ⟨D+E,?_,?_⟩
  · filter_upwards [h1,eventually_ge_atTop (b+1)] with k hk hk'
    intro l hl
    have h3 := hk l hl
    have h4 := (Nat.cast_le.mpr (identity_upper (by omega : 1 ≤ b+1) k t l (A := A))).trans (h2 k hk')
    unfold z q
    rw [Nat.cast_sub (by omega : 2*t/(b+1)-1 ≤ t/b)]
    linarith
  · have h := (tendsto_logb_atTop hq).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    apply tendsto_atTop.2
    intro a
    have hz' : 0 < (z:ℝ) := by positivity
    filter_upwards [h.eventually (eventually_ge_atTop ((a+(D+E))/z))] with k hk
    change (a+(D+E))/z ≤ logb q k at hk
    rw [div_le_iff₀ hz'] at hk
    linarith

end Drops

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
