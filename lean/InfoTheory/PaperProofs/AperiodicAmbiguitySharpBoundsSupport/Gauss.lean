module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Pell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Order.Monotone

/-! Incomplete Gauss sums, sign and residue normalization, and reduction of
the tree recursion to a sharp pairwise estimate. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real Finset
open scoped ComplexConjugate
open Complex (I)

def ph (t : ℝ) := Complex.exp ((2*π*t : ℝ)*I)

theorem ph_norm (t : ℝ) : ‖ph t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ph_add (s t : ℝ) : ph (s+t) = ph s * ph t := by
  unfold ph
  rw [mul_add,Complex.ofReal_add,add_mul, Complex.exp_add]

theorem ph_neg (s : ℝ) : ph (-s) = conj (ph s) := by
  unfold ph
  rw [mul_neg, Complex.ofReal_neg, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal,Complex.conj_I,neg_mul,mul_neg]

theorem ph_scalar (n : ℕ) (t : ℝ) : ph (n*t) = (ph t)^n := by
  induction n with
  | zero => simp [ph]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,ph_add,ih,pow_succ]

theorem ph_integer (k : ℤ) : ph k = 1 := by
  unfold ph
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

def gaussian (M : ℕ) (x b : ℝ) := ∑ n ∈ range M, ph (x*n^2/2+b*n)

theorem gaussian_neg (M : ℕ) (x b : ℝ) : ‖gaussian M (-x) b‖ = ‖gaussian M x (-b)‖ := by
  have he : gaussian M (-x) b = conj (gaussian M x (-b)) := by
    rw [gaussian,gaussian,map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← ph_neg]
    congr 1
    ring
  rw [he, Complex.norm_conj]

theorem gaussian_translate (M : ℕ) (x b : ℝ) (k : ℤ) :
    gaussian M (x+k) b = gaussian M x (b+k/2) := by
  refine sum_congr rfl fun n _ => ?_
  have h (m : ℕ) : ∃ d : ℤ, (m : ℝ)^2-m = 2*d := by
    rcases m with _|m
    · exact ⟨0,by norm_num⟩
    obtain ⟨d,hd⟩ := (Nat.even_mul_pred_self (m+1)).two_dvd
    simp only [Nat.add_sub_cancel] at hd
    refine ⟨d,?_⟩
    push_cast
    have hh : ((m : ℝ)+1)*m = 2*d := by exact_mod_cast hd
    linarith
  obtain ⟨d,hd⟩ := h n
  rw [show (x+k)*n^2/2+b*n = x*n^2/2+(b+k/2)*n+((k*d : ℤ) : ℝ) by
    push_cast; linarith [congrArg (fun y : ℝ => (k:ℝ)*y) hd],ph_add,ph_integer,mul_one]

def values (q a : ℕ) : Set ℝ :=
    {v | ∃ (M : ℕ) (b : ℝ), M ≤ q ∧ v = ‖gaussian M (a/q) b‖ / √q}

def gauss (q a : ℕ) := sSup (values q a)

theorem values_nonempty (q a : ℕ) : 0 ∈ values q a :=
  ⟨0,0,Nat.zero_le _,by simp [gaussian]⟩

theorem gaussian_trivial (M : ℕ) (x b : ℝ) : ‖gaussian M x b‖ ≤ M := by
  unfold gaussian
  apply le_trans (norm_sum_le _ _)
  simp [ph_norm]

theorem values_le {q a : ℕ} {v : ℝ} (hv : v ∈ values q a) : v ≤ √q := by
  rcases hv with ⟨M,b,hM,rfl⟩
  by_cases h : q = 0
  · simp [h]
  have hq : 0 < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h)
  rw [div_le_iff₀ (sqrt_pos.mpr hq),mul_self_sqrt hq.le]
  exact le_trans (gaussian_trivial _ _ _) (by exact_mod_cast hM)

theorem gauss_trivial (q a : ℕ) : gauss q a ≤ √q :=
  csSup_le ⟨_,values_nonempty q a⟩ fun _ h => values_le h

theorem to_gauss {M q : ℕ} (h : M ≤ q) (a : ℕ) (b : ℝ) :
    ‖gaussian M (a/q) b‖ / √q ≤ gauss q a :=
  le_csSup ⟨√q,fun _ hv => values_le hv⟩ ⟨M,b,h,rfl⟩

theorem reduce_sign {q a d M : ℕ} (ha : 1 ≤ a) (hd : d = q%a ∨ d = a-q%a)
    (b : ℝ) (hM : M ≤ a) : ‖gaussian M (-(q:ℝ)/a) b‖ / √a ≤ gauss a d := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have he : ((q%a : ℕ) : ℝ) + a * ((q/a : ℕ) : ℝ) = q := by exact_mod_cast Nat.mod_add_div q a
  rw [neg_div, gaussian_neg]
  rcases hd with rfl|rfl
  · rw [show (q:ℝ)/a = ((q%a : ℕ):ℝ)/a + ((↑(q/a : ℕ) : ℤ) : ℝ) by
      rw [Int.cast_natCast]; field_simp; linarith, gaussian_translate]
    exact to_gauss hM _ _
  · rw [show (q:ℝ)/a = -(((a-q%a : ℕ):ℝ)/a) + ((↑(q/a : ℕ)+1 : ℤ) : ℝ) by
      rw [Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_sub (Nat.mod_lt q ha).le]; field_simp; linarith,
      gaussian_translate,gaussian_neg]
    exact to_gauss hM _ _

def PairBound := ∀ q a : ℕ, 1 ≤ a → valid q a → ∀ M ≤ q, ∀ b : ℝ,
    ∃ d ≤ a, ∃ c : ℝ, ‖gaussian M (a/q) b‖ / √q ≤
      ‖gaussian d (-(q:ℝ)/a) c‖ / √a + toll a

theorem gauss_recurs (hp : PairBound) : Recurs gauss := by
  intro q a d ha hv he
  apply csSup_le ⟨_,values_nonempty q a⟩
  rintro _ ⟨M,b,hM,rfl⟩
  obtain ⟨m,hm,c,h⟩ := hp q a ha hv M hM b
  exact h.trans (add_le_add (reduce_sign ha he.2 c hm) le_rfl)

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
