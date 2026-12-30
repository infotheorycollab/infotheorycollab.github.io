module
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Sign columns, punctured tensors, and deterministic quadratic filler -/
@[expose] public section
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Signs
def Sign (x : ℝ) := x = 1 ∨ x = -1
def Corr {ι : Type} [Fintype ι] (p : ℕ → ι → ℝ) (i j : ℕ) :=
  ∑ c, p i c * p j c
def Code (n : ℕ) (F : ℕ → ℕ → ℝ) :=
  ∃ p : ℕ → Fin n → ℝ, (∀ i c, Sign (p i c)) ∧ ∀ i j, Corr p i j = F i j
def Had (q : ℕ) :=
  0 < q ∧ ∃ H : Fin q → Fin q → ℝ, (∀ i j, Sign (H i j)) ∧
    ∀ i j, (∑ c, H i c * H j c) = if i = j then (q:ℝ) else 0

variable {k m n q B K t : ℕ} {F G : ℕ → ℕ → ℝ}

theorem Sign.mul {x y : ℝ} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with h|h <;> rcases hy with e|e <;> simp [h,e,Sign]
theorem Sign.sq {x : ℝ} (hx : Sign x) : x*x = 1 := by
  rcases hx with h|h <;> simp [h]

theorem Code.pack {ι : Type} [Fintype ι] (p : ℕ → ι → ℝ)
    (hp : ∀ i c, Sign (p i c)) (hc : Fintype.card ι = n) : Code n (Corr p) := by
  let e := Fintype.equivFinOfCardEq hc
  exact ⟨fun i c => p i (e.symm c), fun i c => hp _ _,
    fun i j => e.symm.sum_comp (fun c => p i c * p j c)⟩

theorem Code.add (h : Code m F) (g : Code n G) :
    Code (m+n) (fun i j => F i j + G i j) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨v,hv,hh⟩ := g
  let w := fun i => Sum.elim (p i) (v i)
  have hw : ∀ i c, Sign (w i c) := fun i c => by cases c <;> [apply hp; apply hv]
  have heq : Corr w = fun i j => F i j + G i j := by
    funext i j
    rw [← he,← hh]
    simp [Corr,w,Fintype.sum_sum_type]
  rw [← heq]
  exact Code.pack w hw (by simp)

theorem Code.repeat (h : Code m F) (k : ℕ) :
    Code (k*m) (fun i j => (k:ℝ)*F i j) := by
  induction k with
  | zero =>
    simp only [zero_mul,Nat.cast_zero]
    exact ⟨fun _ => Fin.elim0,fun _ c => Fin.elim0 c,fun _ _ => by simp [Corr]⟩
  | succ k ih =>
    simp only [Nat.cast_succ,add_mul,one_mul]
    exact ih.add h

theorem Code.trivial (n : ℕ) : Code n (fun _ _ => (n:ℝ)) :=
  ⟨fun _ _ => 1,fun _ _ => Or.inl rfl, fun _ _ => by simp [Corr]⟩

theorem Code.same (h : Code m F) (i : ℕ) : F i i = m := by
  obtain ⟨p,hp,he⟩ := h
  rw [← he,Corr]
  simp [(hp i _).sq]

theorem Code.le (h : Code m F) (i j : ℕ) : F i j ≤ m := by
  obtain ⟨p,hp,he⟩ := h
  rw [← he,Corr]
  apply le_trans (b := ∑ _ : Fin m, (1:ℝ)) _ (by simp)
  exact sum_le_sum fun c _ => by rcases (hp i c).mul (hp j c) with h|h <;> linarith

def idx {q : ℕ} (h : 0 < q) (i : ℕ) : Fin q := ⟨i%q,Nat.mod_lt _ h⟩
theorem idx_ne {i j : ℕ} (h : 0 < q) (hi : i < j) (hj : j < i+q) :
    idx h i ≠ idx h j := by
  intro he
  have hh : i%q = j%q := congrArg Fin.val he
  have h1 := Nat.mod_add_div i q
  have h2 := Nat.mod_add_div j q
  by_cases hl : j/q ≤ i/q
  · have := Nat.mul_le_mul_left q hl; omega
  · have := Nat.mul_le_mul_left q (show i/q+1 ≤ j/q by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega

theorem puncture (hb : Had B) : ∃ v : Fin B → Fin (B-1) → ℝ,
    (∀ i c, Sign (v i c)) ∧ ∀ i j, i ≠ j → (∑ c, v i c*v j c) = -1 := by
  cases B with
  | zero => exact (lt_irrefl _ hb.1).elim
  | succ b =>
    obtain ⟨_,V,hV,he⟩ := hb
    refine ⟨fun i c => V i 0 * V i c.succ,fun i c => (hV _ _).mul (hV _ _),?_⟩
    intro i j hij
    have h := he i j
    rw [ite_eq_right hij,Fin.sum_univ_succ] at h
    have hh : ∀ c : Fin b, V i 0 * V i c.succ * (V j 0 * V j c.succ) =
        V i 0 * V j 0 * (V i c.succ * V j c.succ) := by intro;ring
    simp only [hh,← mul_sum]
    change V i 0 * V j 0 * (∑ c : Fin b, V i c.succ * V j c.succ) = -1
    linarith [congrArg (fun x => (V i 0 * V j 0)*x) h, ((hV i 0).mul (hV j 0)).sq]

theorem tensor (hb : Had B) (hk : Had K) (ht : 2*t+B < K*B) :
    ∃ F, Code (K*(B-1)) F ∧ ∀ i j : ℕ, i < j → j-i ≤ 2*t →
      F i j = if i/B = j/B then -(K:ℝ) else 0 := by
  obtain ⟨v,hv,hv'⟩ := puncture hb
  obtain ⟨hp,U,hU,hU'⟩ := hk
  let p (i : ℕ) (c : Fin K × Fin (B-1)) :=
    U (idx hp (i/B)) c.1 * v (idx hb.1 i) c.2
  refine ⟨_,Code.pack p (fun _ _ => (hU _ _).mul (hv _ _)) (by simp),?_⟩
  intro i j hij hj
  have he : Corr p i j = (∑ c, U (idx hp (i/B)) c * U (idx hp (j/B)) c) *
      (∑ c, v (idx hb.1 i) c * v (idx hb.1 j) c) := by
    unfold Corr p
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun _ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,hU']
  have h1 := Nat.mod_add_div i B
  have h2 := Nat.mod_add_div j B
  have h3 := Nat.mod_lt i hb.1
  split_ifs with hu hh hh
  · have hn : idx hb.1 i ≠ idx hb.1 j := by
      intro heq
      have : i%B = j%B := congrArg Fin.val heq
      rw [hh] at h1
      omega
    rw [hv' _ _ hn,mul_neg_one]
  · have hl : i/B < j/B := lt_of_le_of_ne (Nat.div_le_div_right hij.le) hh
    have hu' : j/B < i/B + K := by
      by_contra! h
      have := Nat.mul_le_mul_left B h
      rw [Nat.mul_add,Nat.mul_comm B K] at this
      omega
    exact (idx_ne hp hl hu' hu).elim
  · exact (hu (by rw [hh])).elim
  · rw [zero_mul]

section Field
variable {A : Type} [Field A]

def eval (w : A × A × A) (x : A) := w.1*x^2 + w.2.1*x + w.2.2

theorem few_roots [DecidableEq A] {u v : A × A × A} (hne : u ≠ v) (f : Fin n ↪ A) :
    (univ.filter (fun i => eval u (f i) = eval v (f i))).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp h
  have H (l) (he : eval u (f l) = eval v (f l)) (hn : i ≠ l) :
      (u.1-v.1)*(f i+f l)+(u.2.1-v.2.1) = 0 := by
    have hh : eval u (f i) = eval v (f i) := (mem_filter.mp hi).2
    unfold eval at hh he
    apply (mul_eq_zero.mp (show (f i - f l)*((u.1-v.1)*(f i+f l)+(u.2.1-v.2.1)) = 0
      by linear_combination hh-he)).resolve_left
    exact sub_ne_zero.mpr (f.injective.ne hn)
  have hj' := H _ (mem_filter.mp hj).2 hij
  have hk' := H _ (mem_filter.mp hk).2 hik
  have ha := (mul_eq_zero.mp (show (f j-f k)*(u.1-v.1) = 0
    by linear_combination hj'-hk')).resolve_left (sub_ne_zero.mpr (f.injective.ne hjk))
  have hb : u.2.1-v.2.1 = 0 := by simpa [ha] using hj'
  have he : eval u (f i) = eval v (f i) := (mem_filter.mp hi).2
  unfold eval at he
  rw [sub_eq_zero.mp ha,sub_eq_zero.mp hb] at he
  exact hne (Prod.ext (sub_eq_zero.mp ha) (Prod.ext (sub_eq_zero.mp hb) (add_left_cancel he)))
end Field

theorem filler (hq : Had q) (hp : ∃ k : ℕ, 0 < k ∧ q = 2^k)
    (hn : n ≤ q^2) (ht : 2*t < q^3) :
    ∃ F, Code n F ∧ ∀ i j : ℕ, i < j → j-i ≤ 2*t → F i j ≤ 3*q := by
  classical
  obtain ⟨k,hk,he⟩ := hp
  let A := GaloisField 2 k
  let : Fintype A := Fintype.ofFinite _
  have hc : Fintype.card A = q := by rw [he,← Nat.card_eq_fintype_card];exact GaloisField.card 2 k hk.ne'
  let e := Fintype.equivFinOfCardEq hc
  have hv : Fintype.card (A × A × A) = q^3 := by rw [Fintype.card_prod,Fintype.card_prod,hc];ring
  let v := (Fintype.equivFinOfCardEq hv).symm
  obtain ⟨h,H,hH,hH'⟩ := hq
  have hn' : n/q ≤ q := by
    apply Nat.le_of_mul_le_mul_right _ h
    exact (Nat.div_mul_le_self n q).trans (by simpa [sq] using hn)
  let f : Fin (n/q) ↪ A :=
    (Fin.castLEEmb hn').trans e.symm.toEmbedding
  have hp : 0 < q^3 := by positivity
  let p (i : ℕ) (c : Fin (n/q) × Fin q) :=
    H (e (eval (v (idx hp i)) (f c.1))) c.2
  have hP := Code.pack p (fun i c => hH _ _) (show Fintype.card (Fin (n/q) × Fin q) = n/q*q by simp)
  have hC := hP.add (Code.trivial (n%q))
  rw [Nat.div_add_mod'] at hC
  refine ⟨_,hC,?_⟩
  intro i j hij hj
  have he' : Corr p i j = ((univ.filter fun l =>
      eval (v (idx hp i)) (f l) = eval (v (idx hp j)) (f l)).card:ℝ)*q := by
    simp only [Corr,p,Fintype.sum_prod_type,hH',Equiv.apply_eq_iff_eq,← sum_filter,
      sum_const,nsmul_eq_mul]
  have hneq := v.injective.ne (idx_ne hp hij (by omega))
  have hh : ((univ.filter fun l =>
      eval (v (idx hp i)) (f l) = eval (v (idx hp j)) (f l)).card:ℝ) ≤ 2 :=
    by exact_mod_cast few_roots hneq f
  have hm : ((n%q:ℕ):ℝ) ≤ q := Nat.cast_le.mpr (Nat.mod_lt n h).le
  rw [he']
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg q)]
