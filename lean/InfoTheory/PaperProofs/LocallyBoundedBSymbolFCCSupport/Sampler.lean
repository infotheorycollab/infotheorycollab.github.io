module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Fan

/-! Finite independent sampling with degree and rectangle removal. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Coin

variable {k r t b m l : ℕ} {A Y : Type}

namespace Thin

variable {C M n d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

def wt (p : ℝ) (S : Finset I) : ℝ := (∏ _i ∈ S, p) * ∏ _i ∈ Sᶜ, (1-p)

def avg (p : ℝ) (f : Finset I → ℝ) := ∑ S, wt p S * f S

theorem wt_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (S : Finset I) : 0 ≤ wt p S :=
  mul_nonneg (prod_nonneg fun _ _ => hp) (prod_nonneg fun _ _ => sub_nonneg.mpr hp')

theorem avg_const (p c : ℝ) : avg p (fun _ : Finset I => c) = c := by
  unfold avg wt
  rw [← sum_mul,← Fintype.prod_add]
  simp

theorem avg_add (p : ℝ) (f g : Finset I → ℝ) :
    avg p (fun S => f S + g S) = avg p f + avg p g := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_sub (p : ℝ) (f g : Finset I → ℝ) :
    avg p (fun S => f S - g S) = avg p f - avg p g := by
  simp [avg,mul_sub,sum_sub_distrib]

theorem avg_scale (p c : ℝ) (f : Finset I → ℝ) :
    avg p (fun S => c * f S) = c * avg p f := by
  unfold avg;rw [mul_sum];exact sum_congr rfl (fun _ _ => by ring)

theorem avg_sum {J : Type} (p : ℝ) (T : Finset J) (f : Finset I → J → ℝ) :
    avg p (fun S => ∑ j ∈ T, f S j) = ∑ j ∈ T, avg p (fun S => f S j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem avg_le (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Finset I → ℝ} (h : ∀ S, f S ≤ g S) :
    avg p f ≤ avg p g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (wt_nonneg hp hp' S)

theorem avg_exists (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Finset I → ℝ) :
    ∃ S, f S ≤ avg p f := by
  obtain ⟨S,_,h⟩ := exists_min_image univ f univ_nonempty
  exact ⟨S,(avg_const (I := I) p (f S)).symm.trans_le (avg_le hp hp' fun T => h T (mem_univ _))⟩

theorem avg_prod (p : ℝ) (f g : I → ℝ) :
    avg p (fun S => (∏ i ∈ S, f i) * ∏ i ∈ Sᶜ, g i) =
      ∏ i, (p * f i + (1-p) * g i) := by
  rw [Fintype.prod_add]
  unfold avg wt
  apply sum_congr rfl
  intro S _
  rw [prod_mul_distrib,prod_mul_distrib]
  ring

omit [Fintype I] in
theorem restricted (S T : Finset I) (a : ℝ) :
    (∏ i ∈ S, if i ∈ T then a else 1) = a^(S ∩ T).card := by
  rw [← prod_filter,show S.filter (· ∈ T) = S ∩ T by ext; simp,prod_const]

theorem avg_gen (p a : ℝ) (T : Finset I) :
    avg p (fun S => a^(S ∩ T).card) = (1 - p + p*a)^T.card := by
  have h := avg_prod p (fun i => if i ∈ T then a else 1) (fun _ => 1)
  simp only [restricted,prod_const_one,mul_one] at h
  rw [h,← inter_univ T,inter_comm,← restricted]
  apply prod_congr rfl
  intro i _
  simp only [univ_inter]
  split_ifs <;> ring

theorem avg_contains (p : ℝ) (T : Finset I) :
    avg p (fun S => if T ⊆ S then 1 else 0) = p^T.card := by
  have h := avg_prod p (fun _ : I => 1) (fun i => if i ∈ T then 0 else 1)
  simp only [restricted,prod_const_one,one_mul,mul_one] at h
  have he (S : Finset I) : (0:ℝ)^(Sᶜ ∩ T).card = if T ⊆ S then 1 else 0 := by
    split
    next hh =>
      rw [show Sᶜ ∩ T = ∅ by
        ext i;simp;intro h';exact fun hi => h' (hh hi),card_empty,pow_zero]
    next hh =>
      obtain ⟨i,h1,h2⟩ := not_subset.mp hh
      exact zero_pow (card_pos.mpr ⟨i,mem_inter.mpr ⟨mem_compl.mpr h2,h1⟩⟩).ne'
  simp only [he] at h
  rw [h,← inter_univ T,inter_comm,← restricted]
  apply prod_congr rfl
  intro i _
  simp only [univ_inter]
  split_ifs <;> ring

theorem avg_indicator (p : ℝ) (i : I) :
    avg p (fun S => if i ∈ S then 1 else 0) = p := by
  simpa using avg_contains p ({i} : Finset I)

theorem avg_pair (p : ℝ) (i j : I) :
    avg p (fun S => (if i ∈ S then 1 else 0)*(if j ∈ S then 1 else 0)) =
      if i = j then p else p^2 := by
  have h (S : Finset I) : (if i ∈ S then (1:ℝ) else 0)*(if j ∈ S then 1 else 0) =
      if ({i,j} : Finset I) ⊆ S then 1 else 0 := by
    simp only [insert_subset_iff,singleton_subset_iff];split_ifs <;> simp_all
  simp only [h,avg_contains]
  by_cases e : i = j <;> simp [e]

end Thin

end Coin

section Moments

variable {k r t b m l : ℕ} {A Y : Type}

namespace Thin

variable {C M n d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

omit [Fintype I] in
theorem count_sum (S T : Finset I) :
    ((S ∩ T).card:ℝ) = ∑ i ∈ T, if i ∈ S then (1:ℝ) else 0 := by
  rw [← sum_filter,show T.filter (· ∈ S) = S ∩ T by ext; simp [and_comm]]
  simp

theorem mean (p : ℝ) (T : Finset I) :
    avg p (fun S => ((S ∩ T).card:ℝ)) = T.card*p := by
  simp only [count_sum,avg_sum,avg_indicator,sum_const,nsmul_eq_mul]

theorem second (p : ℝ) (T : Finset I) :
    avg p (fun S => ((S ∩ T).card:ℝ)^2) = T.card*p*(1-p)+(T.card*p)^2 := by
  simp only [count_sum,sq,sum_mul,mul_sum,avg_sum,avg_pair]
  have h (i : I) (hi : i ∈ T) :
      (∑ j ∈ T, if j = i then p else p*p) = p*(1-p)+T.card*(p*p) := by
    have e (j : I) : (if j = i then p else p*p) = (if j = i then p*(1-p) else 0)+p*p := by
      split <;> ring
    simp [e,sum_add_distrib,hi]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  ring

theorem dev (p : ℝ) (T : Finset I) :
    avg p (fun S => ((S ∩ T).card - (T.card*p:ℝ))^2) = T.card*p*(1-p) := by
  have h (S : Finset I) : ((S ∩ T).card - (T.card*p:ℝ))^2 =
      ((S ∩ T).card:ℝ)^2 - (2*(T.card*p))*(S ∩ T).card + (T.card*p)^2 := by ring
  simp only [h,avg_add,avg_sub,avg_scale,avg_const,mean,second]
  ring

def excess (d : ℕ) (S T : Finset I) := if 3*d < (S ∩ T).card then (S ∩ T).card else 0

theorem excess_cost (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : 0 < d) (T : Finset I)
    (he : (T.card:ℝ)*p = d) : avg p (fun S => (excess d S T:ℝ)) ≤ 1 := by
  have h (S : Finset I) : (d:ℝ)*excess d S T ≤ ((S ∩ T).card - (T.card*p:ℝ))^2 := by
    rw [he,excess]
    split
    next hh =>
      have h1 : (3:ℝ)*d < (S ∩ T).card := by exact_mod_cast hh
      nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (Nat.cast_nonneg (α:=ℝ) (S ∩ T).card)]
    next => simp [sq_nonneg]
  have hh := avg_le hp hp' h
  rw [avg_scale,dev,he] at hh
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hd : (0:ℝ) < d)).mp
  nlinarith

abbrev Pairs (M : ℕ) := Fin M × Fin M
abbrev Board (M : ℕ) := Finset (Pairs M)

def rows (x : Fin M) : Board M := {x} ×ˢ univ
def cols (x : Fin M) : Board M := univ ×ˢ {x}
def light (d : ℕ) (S : Board M) := S.filter fun e =>
  (S ∩ rows e.1).card ≤ 3*d ∧ (S ∩ cols e.2).card ≤ 3*d

def cost (d : ℕ) (S : Board M) :=
  ∑ x : Fin M, (excess d S (rows x)+excess d S (cols x))

theorem mean_cost (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : 0 < d)
    (he : (M:ℝ)*p = d) : avg p (fun S : Board M => (cost d S:ℝ)) ≤ 2*M := by
  simp only [cost,Nat.cast_sum,Nat.cast_add,avg_sum,avg_add]
  refine le_trans (b := ∑ _x : Fin M, ((1:ℝ)+1)) (sum_le_sum fun x _ =>
    add_le_add (excess_cost hp hp' hd (rows x) (by simp [rows,he]))
      (excess_cost hp hp' hd (cols x) (by simp [cols,he]))) ?_
  simp [mul_comm];linarith

def heavy (d : ℕ) (S T : Board M) := if 3*d < (S ∩ T).card then S ∩ T else ∅

theorem heavy_count (d : ℕ) (S T : Board M) :
    (heavy d S T).card = excess d S T := by unfold heavy excess;split <;> simp

theorem cost_bound (d : ℕ) (S : Board M) : (S \ light d S).card ≤ cost d S := by
  let f (x : Fin M) := heavy d S (rows x) ∪ heavy d S (cols x)
  refine le_trans (card_le_card (t := univ.biUnion f) ?_)
    (card_biUnion_le.trans (sum_le_sum fun i _ =>
      (card_union_le _ _).trans (by rw [heavy_count,heavy_count])))
  rintro ⟨a,b⟩ h
  obtain ⟨hs,hn⟩ := mem_sdiff.mp h
  by_cases h1 : 3*d < (S ∩ rows a).card
  · exact mem_biUnion.mpr ⟨a,mem_univ _,mem_union_left _ (by rw [heavy,ite_eq_left h1];simp [rows,hs])⟩
  have h2 : 3*d < (S ∩ cols b).card := by
    by_contra! h2
    exact hn (mem_filter.mpr ⟨hs,le_of_not_gt h1,h2⟩)
  exact mem_biUnion.mpr ⟨b,mem_univ _,mem_union_right _ (by rw [heavy,ite_eq_left h2];simp [cols,hs])⟩

def BoundedBoard (d : ℕ) (S : Board M) :=
  ∀ x, (S ∩ rows x).card ≤ 3*d ∧ (S ∩ cols x).card ≤ 3*d

theorem bounded (S : Board M) {T : Board M} (hT : T ⊆ light d S) :
    BoundedBoard d T := by
  have h : T ⊆ S := hT.trans (filter_subset _ _)
  intro x
  constructor
  · rcases (T ∩ rows x).eq_empty_or_nonempty with he|⟨⟨a,b⟩,he⟩
    · simp [he]
    obtain ⟨ht,hx⟩ := mem_inter.mp he
    have : x = a := by simpa [rows] using hx
    subst x
    exact (card_le_card (inter_subset_inter_right h)).trans (mem_filter.mp (hT ht)).2.1
  rcases (T ∩ cols x).eq_empty_or_nonempty with he|⟨⟨a,b⟩,he⟩
  · simp [he]
  obtain ⟨ht,hx⟩ := mem_inter.mp he
  have : x = b := by simpa [cols] using hx
  subst x
  exact (card_le_card (inter_subset_inter_right h)).trans (mem_filter.mp (hT ht)).2.2

end Thin

end Moments

section Rectangles

variable {k r t b m l : ℕ} {A Y : Type}

namespace Thin

variable {C M n d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

abbrev Index (M : ℕ) := Pairs M × Pairs M

def legal (M : ℕ) := univ.filter fun i : Index M => i.1.1 ≠ i.2.1 ∧ i.1.2 ≠ i.2.2

def rect (i : Index M) : Board M :=
  {i.1,(i.1.1,i.2.2),(i.2.1,i.1.2),i.2}

theorem rect_card (i : Index M) (hi : i ∈ legal M) : (rect i).card = 4 := by
  rcases i with ⟨⟨a,b⟩,c,d⟩
  obtain ⟨hac,hbd⟩ := (mem_filter.mp hi).2
  change a ≠ c at hac
  change b ≠ d at hbd
  simp [rect,hac,hbd,hbd.symm]

def squares (S : Board M) := (legal M).filter fun i => rect i ⊆ S

theorem square_cost (he : (M:ℝ)*p = d) :
    avg p (fun S : Board M => ((squares S).card:ℝ)) ≤ (d:ℝ)^4 := by
  have e (S : Board M) :
      ((squares S).card:ℝ) = ∑ i ∈ legal M, if rect i ⊆ S then (1:ℝ) else 0 := by
    rw [← sum_filter];simp [squares]
  simp only [e,avg_sum,avg_contains]
  rw [sum_congr rfl (g := fun _ => p^4) (fun i hi => by rw [rect_card i hi]),
    sum_const,nsmul_eq_mul,← he,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : Fintype.card (Index M) = M^4 := by simp [Index,Pairs];ring
  exact_mod_cast (card_le_univ (legal M)).trans_eq h

def sparse (d : ℕ) (S : Board M) := light d S \ (squares S).image Prod.fst

def NoSquare (S : Board M) := ∀ a b c d,
    (a,b) ∈ S → (a,d) ∈ S → (c,b) ∈ S → (c,d) ∈ S → a = c ∨ b = d

theorem sparse_free (d : ℕ) (S : Board M) : NoSquare (sparse d S) := by
  have hs : sparse d S ⊆ S := sdiff_subset.trans (filter_subset _ _)
  intro a b c z h1 h2 h3 h4
  by_contra! h
  apply (mem_sdiff.mp h1).2
  have he : ((a,b),(c,z)) ∈ squares S := by
    rw [squares,mem_filter]
    exact ⟨mem_filter.mpr ⟨mem_univ _,h⟩,by simp [rect,insert_subset_iff,singleton_subset_iff,hs h1,hs h2,hs h3,hs h4]⟩
  exact mem_image.mpr ⟨_,he,rfl⟩

theorem sparse_budget (d : ℕ) (S : Board M) :
    (S \ sparse d S).card ≤ cost d S + (squares S).card := by
  let Z := (squares S).image Prod.fst
  refine le_trans (card_le_card (t := (S \ light d S) ∪ Z) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add (cost_bound d S) card_image_le))
  intro e he
  obtain ⟨h1,h2⟩ := mem_sdiff.mp he
  by_cases hx : e ∈ Z
  · exact mem_union_right _ hx
  exact mem_union_left _ (mem_sdiff.mpr ⟨h1,fun h => h2 (mem_sdiff.mpr ⟨h,hx⟩)⟩)

theorem sparse_hit (d : ℕ) (S T : Board M) (h : Disjoint (sparse d S) T) :
    (S ∩ T).card ≤ cost d S + (squares S).card := by
  apply le_trans _ (sparse_budget d S)
  exact card_le_card fun _ he => mem_sdiff.mpr
    ⟨(mem_inter.mp he).1,fun hx => disjoint_left.mp h hx (mem_inter.mp he).2⟩

end Thin

end Rectangles

section Sampler

variable {k r t b m l : ℕ} {A Y : Type}

namespace Thin

variable {C M n d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

open Real

abbrev Test (M C : ℕ) := (Fin M → Fin C) × (Fin M → Fin C)

def equalPairs (g : Test M C) : Board M := univ.filter fun x => g.1 x.1 = g.2 x.2

def heavyTests (M C n : ℕ) := univ.filter fun g : Test M C => n ≤ (equalPairs g).card

def charge (T : Board M) (S : Board M) : ℝ :=
  exp (16*M) * (1/2:ℝ)^(S ∩ T).card

theorem charge_nonneg (T S : Board M) : 0 ≤ charge T S := by unfold charge;positivity

theorem charge_high {T S : Board M} (h : (S ∩ T).card ≤ 4*M) :
    4*(M:ℝ) < charge T S := by
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h1 : (2:ℝ)^(S ∩ T).card ≤ exp (4*M) := by
    refine le_trans (pow_le_pow_left₀ (by norm_num) he _) ?_
    rw [← exp_nat_mul,mul_one,exp_le_exp]
    exact_mod_cast h
  unfold charge
  rw [one_div,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
  have h2 : 4*(M:ℝ) < exp (12*M) := by linarith [add_one_le_exp (12*M),Nat.cast_nonneg (α:=ℝ) M]
  rw [show (16:ℝ)*M = 12*M+4*M by ring,exp_add]
  exact mul_lt_mul_of_pos_right h2 (exp_pos _)

theorem mean_charge (hp' : p ≤ 1) (T : Board M)
    (ht : (16+2*log C)*(M:ℝ) ≤ p/2*T.card) :
    avg p (charge T) ≤ exp (-(2*log C*(M:ℝ))) := by
  unfold charge
  rw [avg_scale,avg_gen]
  have h1 : 1-p+p*(1/2) ≤ exp (-p/2) := by linarith [add_one_le_exp (-p/2)]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ 1-p+p*(1/2) by linarith) h1 _) (exp_pos _).le) ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith

theorem test_count (M : ℕ) (hc : 0 < C) :
    (Fintype.card (Test M C):ℝ) * exp (-(2*log C*(M:ℝ))) = 1 := by
  have h : (C:ℝ)^M = exp ((M:ℝ)*log C) := by rw [exp_nat_mul,exp_log (by positivity)]
  simp only [Test,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,h,
    ← exp_add]
  rw [show (M:ℝ)*log C + M*log C + -(2*log C*M) = 0 by ring,exp_zero]

def budget (C n d : ℕ) (S : Board M) : ℝ :=
  cost d S + ((squares S).card:ℝ) + ∑ g ∈ heavyTests M C n, charge (equalPairs g) S

theorem mean_budget (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 0 < C) (hd : 0 < d)
    (he : (M:ℝ)*p = d) (hm : d^4 ≤ M) (hn : (16+2*log C)*(M:ℝ) ≤ p/2*n) :
    avg p (fun S : Board M => budget C n d S) ≤ 4*M := by
  unfold budget
  rw [avg_add,avg_add,avg_sum]
  have hsum : (∑ g ∈ heavyTests M C n, avg p (charge (equalPairs g))) ≤ 1 := by
    refine le_trans (b := ∑ _g ∈ heavyTests M C n, exp (-(2*log C*(M:ℝ))))
      (sum_le_sum (fun g hg => mean_charge hp' _ (hn.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (mem_filter.mp hg).2) (by positivity))))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
      (exp_pos _).le).trans_eq (test_count M hc)
  have h1 : (d:ℝ)^4 ≤ M := by exact_mod_cast hm
  have h2 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from (Nat.pow_pos hd).trans_le hm)
  linarith [mean_cost hp hp' hd he,square_cost he]

def Hits (C n : ℕ) (S : Board M) :=
  ∀ g : Test M C, n ≤ (equalPairs g).card → ¬Disjoint S (equalPairs g)

theorem sampler (hc : 0 < C) (hd : 0 < d) (hm : d^4 ≤ M)
    (hn : (16+2*log C)*(M:ℝ) ≤ ((d:ℝ)/M)/2*n) :
    ∃ S : Board M, BoundedBoard d S ∧ NoSquare S ∧ Hits C n S := by
  let p := (d:ℝ)/M
  have hm' : 0 < M := (Nat.pow_pos hd).trans_le hm
  have hp : 0 ≤ p := by unfold p;positivity
  have hp' : p ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (M:ℝ))).mpr
    exact_mod_cast (Nat.le_self_pow (by decide : 4 ≠ 0) d).trans hm
  have he : M*p = (d:ℝ) := by unfold p;field_simp
  obtain ⟨S,hS⟩ := avg_exists hp hp' (fun S : Board M => budget C n d S)
  have h := hS.trans (mean_budget hp hp' hc hd he hm hn)
  refine ⟨sparse d S,bounded S sdiff_subset,sparse_free _ _,?_⟩
  intro g hg hdis
  have hg' : g ∈ heavyTests M C n := mem_filter.mpr ⟨mem_univ _,hg⟩
  have hh : charge (equalPairs g) S ≤ ∑ u ∈ heavyTests M C n, charge (equalPairs u) S :=
    single_le_sum (f := fun u => charge (equalPairs u) S) (fun _ _ => charge_nonneg _ _) hg'
  unfold budget at h
  have hc' : cost d S + (squares S).card ≤ 4*M := by
    have : ((cost d S:ℝ)+(squares S).card) ≤ 4*M := by linarith [charge_nonneg (equalPairs g) S]
    exact_mod_cast this
  linarith [charge_high ((sparse_hit d S (equalPairs g) hdis).trans hc'),
    Nat.cast_nonneg (α:=ℝ) (cost d S),Nat.cast_nonneg (α:=ℝ) (squares S).card]

end Thin

end Sampler

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
