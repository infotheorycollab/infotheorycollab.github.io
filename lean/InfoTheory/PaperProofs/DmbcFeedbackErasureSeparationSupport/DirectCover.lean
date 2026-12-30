import InfoTheory.Bridge.RateDistortion

/-! Conditional random covering, with one deterministic codebook per side information value.
The test set may enforce several receiver-specific likelihood thresholds simultaneously. -/
open InfoTheory.Bridge Finset
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]

def avg (p : ProbDist A) (f : A → ℝ) := ∑ a, p.pmf a * f a

def flag (P : Prop) : ℝ := if P then 1 else 0

lemma flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

lemma avg_le (p : ProbDist A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    avg p f ≤ avg p g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

@[simp] lemma avg_const (p : ProbDist A) (x : ℝ) : avg p (fun _ => x) = x := by
  rw [avg, ← sum_mul, p.sum_one, one_mul]

lemma avg_comm (p : ProbDist A) (q : ProbDist B) (f : A → B → ℝ) :
    avg p (fun a => avg q (f a)) = avg q (fun b => avg p (fun a => f a b)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_min (p : ProbDist A) (f : A → ℝ) : ∃ a, f a ≤ avg p f := by
  by_contra! h
  obtain ⟨a,ha⟩ : ∃ a, 0 < p.pmf a := by
    by_contra! h'
    have := sum_nonpos (s := univ) fun a _ => h' a
    rw [p.sum_one] at this
    norm_num at this
  have t : avg p (fun _ => avg p f) < avg p f :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (p.nonneg i))
      ⟨a, mem_univ _, mul_lt_mul_of_pos_left (h a) ha⟩
  simp at t

lemma miss (q p : ProbDist B) (G : B → Prop) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : ∀ b, G b → p.pmf b * y ≤ q.pmf b) (M : ℕ) :
    avg (iidDist q M) (fun c => flag (∀ j, ¬G (c j))) ≤
      avg p (fun b => flag (¬G b)) + Real.exp (-(M * y)) := by
  let a := avg p (fun b => flag (G b))
  have ha : 0 ≤ a := sum_nonneg fun b _ => mul_nonneg (p.nonneg b) (flag_nn _)
  have ha' : a ≤ 1 := by
    apply le_trans (b := avg p (fun _ => 1)) _ (avg_const _ _).le
    apply avg_le
    intro b
    unfold flag
    split <;> norm_num
  have compl (r : ProbDist B) :
      avg r (fun b => flag (¬G b)) = 1 - avg r (fun b => flag (G b)) := by
    rw [eq_sub_iff_add_eq, avg, avg, ← sum_add_distrib, ← r.sum_one]
    exact sum_congr rfl fun b _ => by by_cases t : G b <;> simp [flag, t]
  have eq : avg (iidDist q M) (fun c => flag (∀ j, ¬G (c j))) =
      (avg q (fun b => flag (¬G b))) ^ M := by
    have fac (c : Fin M → B) : flag (∀ j, ¬G (c j)) = ∏ j, flag (¬G (c j)) := by
      by_cases t : ∀ j, ¬G (c j)
      · simp [flag, t]
      · rw [flag, ite_eq_right t]
        push Not at t
        obtain ⟨j,hj⟩ := t
        exact (prod_eq_zero (mem_univ j) (by simp [flag, hj])).symm
    simp only [avg, iidDist, fac, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin M) b => q.pmf b * flag (¬G b))]
    simp
  rw [eq, compl p]
  apply le_trans _ (one_sub_mul_pow_le_add_exp ha ha' hy hy' M)
  apply pow_le_pow_left₀ (sum_nonneg fun b _ => mul_nonneg (q.nonneg b) (flag_nn _))
  change avg q (fun b => flag (¬G b)) ≤ 1 - a * y
  rw [compl q]
  apply sub_le_sub_left
  unfold a avg
  rw [sum_mul]
  exact sum_le_sum fun b _ => by by_cases t : G b <;> simp [flag, t, h b]


lemma avg_add (p : ProbDist A) (f g : A → ℝ) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp [avg, mul_add, sum_add_distrib]

lemma avg_sum {I : Type} [Fintype I] (p : ProbDist A) (f : I → A → ℝ) :
    avg p (fun x => ∑ i, f i x) = ∑ i, avg p (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

lemma select_book {C : Type} [Fintype C] (P : ProbDist A) (s : A → S)
    (q : S → ProbDist C) (F : A → C → ℝ) :
    ∃ c : S → C, avg P (fun x => F x (c (s x))) ≤
      avg P (fun x => avg (q (s x)) (F x)) := by
  let cost (t : S) (b : C) := avg P (fun x => if s x = t then F x b else 0)
  choose c hc using fun t => avg_min (q t) (cost t)
  refine ⟨c, ?_⟩
  have hh := sum_le_sum (s := univ) (fun t _ => hc t)
  unfold cost at hh
  have eq (t : S) : avg (q t) (fun b => avg P (fun x => if s x = t then F x b else 0)) =
      avg P (fun x => if s x = t then avg (q t) (F x) else 0) := by
    rw [avg_comm]
    congr 1
    funext x
    by_cases ht : s x = t <;> simp [ht]
  simp_rw [eq, ← avg_sum] at hh
  simpa using hh

theorem conditional_cover (P : ProbDist A) (s : A → S) (p : A → ProbDist B)
    (q : S → ProbDist B) (G : A → B → Prop) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : ∀ a b, G a b → (p a).pmf b * y ≤ (q (s a)).pmf b) (M : ℕ) (hM : 0 < M) :
    ∃ (enc : A → Fin M) (dec : S → Fin M → B),
      avg P (fun a => flag (¬G a (dec (s a) (enc a)))) ≤
        avg P (fun a => avg (p a) (fun b => flag (¬G a b))) + Real.exp (-(M * y)) := by
  obtain ⟨c,hc⟩ := select_book P s (fun t => iidDist (q t) M)
    (fun a b => flag (∀ j, ¬G a (b j)))
  let enc (a : A) := if h : ∃ j, G a (c (s a) j) then h.choose else (⟨0,hM⟩ : Fin M)
  refine ⟨enc,c,le_trans (avg_le P ?_) (le_trans hc ?_)⟩
  · intro a
    unfold enc
    split
    next ht => simpa [flag, ht.choose_spec] using flag_nn (∀ j, ¬G a (c (s a) j))
    next ht =>
      push Not at ht
      simp [flag, ht]
  · have hh := avg_le P fun a => miss (q (s a)) (p a) (G a) hy hy' (h a) M
    rwa [avg_add, avg_const] at hh

end
end InfoTheory.PaperProofs.Dmbc.Direct
