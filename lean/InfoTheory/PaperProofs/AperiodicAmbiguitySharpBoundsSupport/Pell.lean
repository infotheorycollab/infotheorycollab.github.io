module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Pell tail as a potential on the nearest-residue tree. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real Filter

def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => 2 * pell (n+1) + pell n

def toll (q : ℕ) := 1/√q
def stepTerm (q a n : ℕ) := toll (pell (n+1)*q + pell n*a)
def tailP (q a : ℕ) := ∑' k, stepTerm q a k

variable {q a b d : ℕ}

theorem pell_lower (n : ℕ) : 2^n ≤ pell (n+1) := by
  induction n with
  | zero => simp [pell]
  | succ k ih =>
    rw [pell,pow_succ]
    omega

theorem toll_nonneg (n : ℕ) : 0 ≤ toll n := by unfold toll; positivity

theorem toll_anti (hq : 1 ≤ q) (ha : q ≤ a) : toll a ≤ toll q := by
  unfold toll
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  gcongr

theorem term_shift (q a n : ℕ) : stepTerm q a (n+1) = stepTerm (2*q+a) q n := by
  unfold stepTerm
  rw [pell]
  congr 1
  ring

theorem root_pow (n : ℕ) : √((2 : ℝ)^n) = (√2)^n := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [← pow_mul, Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem tail_summable (hq : 1 ≤ q) (a : ℕ) : Summable (stepTerm q a) := by
  have ht : 1 / √2 < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),sqrt_nonneg 2]
  refine Summable.of_nonneg_of_le (fun _ => toll_nonneg _) ?_
    (summable_geometric_of_lt_one (by positivity) ht)
  intro n
  have h : 2^n ≤ pell (n+1)*q + pell n*a := calc
    _ ≤ pell (n+1) := pell_lower n
    _ ≤ pell (n+1)*q := Nat.le_mul_of_pos_right _ hq
    _ ≤ _ := Nat.le_add_right _ _
  refine le_trans (toll_anti (show 0 < 2^n by positivity) h) ?_
  unfold toll
  push_cast
  rw [root_pow,div_pow,one_pow]

theorem tail_nonneg (q a : ℕ) : 0 ≤ tailP q a := tsum_nonneg fun _ => toll_nonneg _

theorem tail_recur (hq : 1 ≤ q) (a : ℕ) :
    tailP q a = toll q + tailP (2*q+a) q := by
  unfold tailP
  rw [(tail_summable hq a).tsum_eq_zero_add]
  simp only [term_shift,show stepTerm q a 0 = toll q by simp [stepTerm,pell]]

theorem tail_anti (hq : 1 ≤ q) (hd : q ≤ d) (a : ℕ) :
    tailP d a ≤ tailP q a := by
  apply Summable.tsum_le_tsum _ (tail_summable (by omega) a) (tail_summable hq a)
  intro n
  apply toll_anti
  · have hh := Nat.le_mul_of_pos_right (pell (n+1)) hq
    have hp := pell_lower n
    have hv : 0 < 2^n := by positivity
    omega
  gcongr

def valid (q a : ℕ) := (q = 1 ∧ a = 0) ∨ 1 ≤ a ∧ 2*a ≤ q ∧ Nat.Coprime q a

def edge (q a b : ℕ) := valid a b ∧ (b = q % a ∨ b = a - q % a)

theorem edge_growth (ha : 1 ≤ a) (hq : 2*a ≤ q) (he : edge q a b) : 2*a+b ≤ q := by
  have hb : 2*b ≤ a := by unfold edge valid at he;omega
  have hm := Nat.mod_lt q ha
  have hd := Nat.mod_add_div q a
  have h : 2 ≤ q/a := (Nat.le_div_iff_mul_le ha).mpr hq
  rcases eq_or_lt_of_le h with h|h
  · rw [← h,mul_comm a] at hd
    rcases he.2 with h'|h' <;> omega
  have hh := Nat.mul_le_mul_left a h
  rw [Nat.mul_succ] at hh
  omega

theorem valid_parent (ha : 1 ≤ a) (hc : Nat.Coprime q a) :
    ∃ b, edge q a b := by
  by_cases h : a = 1
  · subst a
    exact ⟨0,Or.inl ⟨rfl,rfl⟩,Or.inl (Nat.mod_one q).symm⟩
  have hm := Nat.mod_lt q ha
  have hd : Nat.Coprime (q%a) a := by rw [Nat.Coprime, ← Nat.gcd_rec]; exact hc.symm
  have hr : 0 < q%a := by
    by_contra! hn
    rw [show q%a = 0 by omega] at hd
    simp [h] at hd
  by_cases hh : 2*(q%a) ≤ a
  · exact ⟨q%a,Or.inr ⟨hr,hh,hd.symm⟩,Or.inl rfl⟩
  exact ⟨a-q%a,Or.inr ⟨by omega,by omega,by
    rw [Nat.coprime_self_sub_right hm.le]
    exact hd.symm⟩,Or.inr rfl⟩

def Recurs (F : ℕ → ℕ → ℝ) :=
  ∀ q a b, 1 ≤ a → valid q a → edge q a b → F q a ≤ F a b + toll a

def Certification (F : ℕ → ℕ → ℝ) (T : ℕ → ℕ → Prop) (C : ℝ) :=
  T 1 0 ∧
  (∀ q a, valid q a → T q a → F q a ≤ C) ∧
    ∀ q a b, 1 ≤ a → valid q a → edge q a b → ¬T q a → T a b →
      F a b + toll a + tailP q a ≤ C

theorem tree_bound {F : ℕ → ℕ → ℝ} {T : ℕ → ℕ → Prop} {C : ℝ}
    (hr : Recurs F) (hc : Certification F T C) (hv : valid q a) : F q a ≤ C := by
  have h (q a : ℕ) (hv : valid q a) (ht : ¬ T q a) :
      F q a + tailP q a ≤ C := by
    induction q using Nat.strong_induction_on generalizing a with
    | ind q ih =>
      have hv' := hv
      rcases hv' with ⟨rfl,rfl⟩|⟨ha,hq,hd⟩
      · exact (ht hc.1).elim
      obtain ⟨b,he⟩ := valid_parent ha hd
      have hu := hr q a b ha hv he
      by_cases ht' : T a b
      · exact le_trans (add_le_add hu le_rfl) (hc.2.2 q a b ha hv he ht ht')
      have hw := ih a (by omega) b he.1 ht'
      rw [tail_recur ha] at hw
      have hh := tail_anti (by omega : 1 ≤ 2*a+b) (edge_growth ha hq he) a
      linarith
  by_cases ht : T q a
  · exact hc.2.1 q a hv ht
  have hu := h q a hv ht
  linarith [tail_nonneg q a]

theorem cutoff_bound {F : ℕ → ℕ → ℝ} {Q : ℕ} {C : ℝ} (hr : Recurs F) (hQ : 2 ≤ Q)
    (hb : ∀ q a, valid q a → q ≤ Q →
      F q a + toll q + tailP (max (Q+1) (2*q+1)) q ≤ C)
    (hv : valid q a) : F q a ≤ C := by
  apply tree_bound (T := fun n _ => n ≤ Q) hr _ hv
  refine ⟨by omega,?_,?_⟩
  · intro q a hq ht
    linarith [hb q a hq ht,toll_nonneg q,tail_nonneg (max (Q+1) (2*q+1)) q]
  intro q a b ha hq he hq' ha'
  have hh : max (Q+1) (2*a+1) ≤ q := by
    have hg := edge_growth ha (by unfold valid at hq;omega) he
    have hh := he.1
    unfold valid at hh
    omega
  apply le_trans _ (hb a b he.1 ha')
  exact add_le_add le_rfl (tail_anti (by omega) hh a)

theorem geometric_tail (hq : 1 ≤ q) (a : ℕ) :
    tailP q a ≤ 7/2 * toll q := by
  have ht : 1 / √2 < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),sqrt_nonneg 2]
  have hg := summable_geometric_of_lt_one (by positivity) ht
  have hu (n : ℕ) : stepTerm q a n ≤ (1/√2)^n * toll q := by
    have he := Nat.mul_le_mul_right q (pell_lower n)
    have hh : 0 < 2^n*q := Nat.mul_pos (by positivity) hq
    apply le_trans (toll_anti hh (he.trans (Nat.le_add_right _ (pell n*a))))
    unfold toll
    push_cast
    rw [Real.sqrt_mul (by positivity),root_pow,
      div_pow,one_pow,div_mul_div_comm,one_mul]
  refine le_trans ((tail_summable hq a).tsum_le_tsum hu (hg.mul_right (toll q))) ?_
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by positivity) ht]
  apply mul_le_mul_of_nonneg_right _ (toll_nonneg q)
  rw [← one_div,div_le_iff₀ (by linarith)]
  have hs := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  field_simp
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
